/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Centralizer
public import TauCeti.Algebra.Lie.Sl2.Principal
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.Data.Multiset.Count.LE
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases

/-!
# The exponents of a semisimple Lie algebra

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, with a splitting Cartan subalgebra `H`, a base `b` of its root system and a
principal `sl₂` triple `(2ρ^∨, e, f)`, whose neutral element
`2ρ^∨ = TauCeti.twoWeylVector (rootSystem H).flip b.flip` is the sum of the positive coroots. The
**exponents** `d₁, …, dᵣ` of `L` are the eigenvalues of `ad ρ^∨` on the centralizer `ker (ad e)`,
with multiplicity. This file defines them as a multiset of natural numbers, `t.exponents`, and
proves Kostant's description of them by the heights of the roots.

**Multiplicities.** The operator `ad e` maps the part of principal degree `k ≥ 0` of `L` onto the
part of degree `k + 1`. For `k ≥ 1` the part of degree `k` is the sum of the root spaces of the
roots of height `k`, which are lines, so the exponent `k` has multiplicity
`#{α : ht α = k} - #{α : ht α = k + 1}` (`IsSl2Triple.count_exponents_add_natCard_height`). In
degree `0` the map goes from `H` to the span of the simple root spaces, which has the same
dimension, so `0` is not an exponent (`IsSl2Triple.zero_notMem_exponents`).

**Heights.** Summing the multiplicities, for every `j ≥ 1` the number of exponents `≥ j` is the
number of roots of height `j` (`IsSl2Triple.natCard_height_eq_countP_exponents`). This determines
the multiset of exponents (`IsSl2Triple.eq_exponents_iff`). So the exponents depend only on the root
system: not on the principal triple, and not on the base, since two bases are related by the Weyl
group (`IsSl2Triple.exponents_eq`).

**Homogeneous bases.** The centralizer `ker (ad e)` lies in the positive nilradical `𝔫` and has a
basis `pᵢ` with `[2ρ^∨, pᵢ] = 2 dᵢ pᵢ` (`IsSl2Triple.exists_basis_ker_ad_e`). These are the
directions of the slice `f + ker (ad e)`; coordinates in such a basis are the coefficients of the
Drinfeld–Sokolov normal form
(`IsSl2Triple.existsUnique_mem_positiveNilradical_expGauge_eq_sliceConnection`).

The exponents are also attached to a Dynkin type, as the explicit lists
`TauCeti.DynkinType.exponents`. For type `A` the agreement of the two is
`IsSl2Triple.exponents_specialLinear`; it is not proved here for the other types.

## Main definitions

* `IsSl2Triple.exponents`: the multiset of exponents, computed from a principal triple.

## Main results

* `IsSl2Triple.mem_exponents_iff` and `IsSl2Triple.count_exponents`: the exponents as eigenvalues of
  `ad ρ^∨` on `ker (ad e)`, with multiplicity.
* `IsSl2Triple.natCard_height_eq_countP_exponents`: for `j ≥ 1` there are as many roots of height
  `j` as exponents `≥ j`.
* `IsSl2Triple.exponents_eq`: independence of the triple and of the base.
* `IsSl2Triple.card_exponents`, `IsSl2Triple.sum_exponents_eq_ncard_posRoots` and
  `IsSl2Triple.sum_map_two_mul_add_one_exponents`: there are `dim H` exponents, their sum is the
  number of positive roots, and `∑ᵢ (2 dᵢ + 1) = dim L`.
* `IsSl2Triple.one_mem_exponents` and `IsSl2Triple.count_exponents_height_highestRoot`: `1` is an
  exponent, and for an irreducible root system the height of the highest root is the largest
  exponent, of multiplicity one.
* `IsSl2Triple.map_univ_eq_exponents` and `IsSl2Triple.exists_basis_ker_ad_e`: homogeneous bases of
  `ker (ad e)`, whose degrees are the exponents.
* `IsSl2Triple.exists_basis_ker_ad_e_of_finrank_eq_one`: in rank one `e` is a basis of `ker (ad e)`.
* `IsSl2Triple.ker_ad_e_le_positiveNilradical`: the centralizer of `e` lies in `𝔫`.

## References

* B. Kostant, *The principal three-dimensional subgroup and the Betti numbers of a complex simple
  Lie group*, Amer. J. Math. **81** (1959), 973–1032.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.4.
-/

public section

open LieAlgebra LieModule LieAlgebra.IsKilling Module

namespace IsSl2Triple

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b b' : (rootSystem H).Base} {e f e' f' : L}

/-! ### Definition and multiplicities -/

/-- **The exponents of a semisimple Lie algebra**, computed from a principal `sl₂` triple
`(2ρ^∨, e, f)`: the multiset of the eigenvalues of `ad ρ^∨` on the kernel of `ad e`, that is, of
the halves of the highest weights of the adjoint module. These weights are even
(`IsSl2Triple.map_two_mul_exponents`), and the multiset depends neither on the triple nor on the
base `b` (`IsSl2Triple.exponents_eq`). -/
noncomputable def exponents
    (t : IsSl2Triple ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L) e f) :
    Multiset ℕ :=
  (t.highestWeights K L).map (· / 2)

variable (b) in
/-- The dimension of the principal degree `k ≥ 1`, with the eigenvalue `2k` cast from `ℕ` as in
`IsSl2Triple.count_highestWeights_add_finrank_eigenspace`. -/
private theorem _root_.RootPairing.Base.finrank_eigenspace_ad_twoWeylVector_flip_natCast_two_mul
    {k : ℕ} (hk : 1 ≤ k) :
    finrank K ((ad K L ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L)).eigenspace
      ((2 * k : ℕ) : K)) = Nat.card {γ : H.root // b.height γ = k} := by
  have h : ((2 * k : ℕ) : K) = ((2 * k : ℤ) : K) := by norm_cast
  rw [h, b.finrank_eigenspace_ad_twoWeylVector_flip_two_mul (by omega)]

variable (t : IsSl2Triple ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L) e f)

include t

/-- **The highest weights of the adjoint module are twice the exponents.** -/
theorem map_two_mul_exponents : t.exponents.map (2 * ·) = t.highestWeights K L := by
  rw [exponents, Multiset.map_map]
  refine (Multiset.map_congr rfl fun n hn ↦ ?_).trans (Multiset.map_id _)
  -- an odd weight would be an eigenvalue of `ad (2ρ^∨)` that is not an even integer
  obtain ⟨x, hx⟩ := t.mem_highestWeights_iff.1 hn
  by_contra hodd
  have hbot := TauCeti.eigenspace_ad_twoWeylVector_flip_eq_bot b (μ := (n : K)) fun m hm ↦ by
    have : (n : ℤ) = 2 * m := by exact_mod_cast hm
    simp only [Function.comp_apply, id_eq] at hodd
    omega
  exact hx.ne_zero <| (Submodule.eq_bot_iff _).1 hbot x <| by
    rw [Module.End.mem_eigenspace_iff, ad_apply, hx.lie_h]

/-- The exponent `k` has the multiplicity of the highest weight `2k`. -/
theorem count_highestWeights_two_mul (k : ℕ) :
    (t.highestWeights K L).count (2 * k) = t.exponents.count k := by
  rw [← t.map_two_mul_exponents]
  exact Multiset.count_map_eq_count' _ _ (mul_right_injective₀ two_ne_zero) k

/-- **The exponents are the eigenvalues of `ad ρ^∨` on `ker (ad e)`**: `k` is an exponent exactly
when `ad (2ρ^∨)` has an eigenvector with eigenvalue `2k` killed by `ad e`. -/
theorem mem_exponents_iff {k : ℕ} :
    k ∈ t.exponents ↔ ∃ x : L, t.HasPrimitiveVectorWith x (2 * k : K) := by
  rw [← Multiset.count_ne_zero, ← t.count_highestWeights_two_mul, Multiset.count_ne_zero,
    t.mem_highestWeights_iff, Nat.cast_mul, Nat.cast_ofNat]

/-- The multiplicity of the exponent `k` is the dimension of the `2k`-eigenspace of `ad (2ρ^∨)` on
the kernel of `ad e`. -/
theorem count_exponents (k : ℕ) :
    t.exponents.count k = finrank K (LinearMap.ker (ad K L e) ⊓
      (ad K L ((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L)).eigenspace
        ((2 * k : ℕ) : K) : Submodule K L) := by
  rw [← t.count_highestWeights_two_mul, count_highestWeights, ad_eq_toEnd]

/-- **The multiplicity of the exponent `k ≥ 1`** is the number of roots of height `k` minus the
number of roots of height `k + 1`. -/
theorem count_exponents_add_natCard_height {k : ℕ} (hk : 1 ≤ k) :
    t.exponents.count k + Nat.card {γ : H.root // b.height γ = (k + 1 : ℕ)} =
      Nat.card {γ : H.root // b.height γ = k} := by
  have h := t.count_highestWeights_add_finrank_eigenspace (K := K) (M := L) (2 * k)
  rwa [t.count_highestWeights_two_mul, ← ad_eq_toEnd, ← mul_add_one,
    b.finrank_eigenspace_ad_twoWeylVector_flip_natCast_two_mul hk,
    b.finrank_eigenspace_ad_twoWeylVector_flip_natCast_two_mul (by omega)] at h

/-- **The exponents are positive.** The degree-zero part of `ker (ad e)` vanishes, because `ad e`
maps `H`, of dimension the number of simple roots, onto the span of the simple root spaces. -/
theorem zero_notMem_exponents : 0 ∉ t.exponents := by
  -- the principal degree `1` has dimension the number of simple roots, which is `dim H`
  have hsimple := b.finrank_eigenspace_ad_twoWeylVector_flip_natCast_two_mul le_rfl
  simp only [Nat.cast_one, b.height_eq_one_iff] at hsimple
  rw [mul_one, Nat.card_eq_fintype_card, ← finrank_eq_card_basis b.toWeightBasis,
    Subspace.dual_finrank_eq] at hsimple
  have hcount := t.count_highestWeights_two_mul 0
  rw [mul_zero] at hcount
  have h := t.count_highestWeights_add_finrank_eigenspace (K := K) (M := L) 0
  rw [hcount, ← ad_eq_toEnd, zero_add, Nat.cast_zero,
    b.eigenspace_ad_twoWeylVector_flip_zero, LieSubalgebra.finrank_toSubmodule] at h
  rw [← Multiset.count_eq_zero]
  omega

/-- Every exponent is at least `1`. -/
theorem one_le_of_mem_exponents {k : ℕ} (hk : k ∈ t.exponents) : 1 ≤ k :=
  Nat.one_le_iff_ne_zero.2 fun h ↦ t.zero_notMem_exponents (h ▸ hk)

/-! ### The heights of the roots -/

/-- **Kostant's theorem on the heights of the roots.** For `j ≥ 1`, the number of roots of height
`j` is the number of exponents that are at least `j`. In other words, the partition of the number of
positive roots given by the numbers of roots of each height is dual to the one given by the
exponents. -/
theorem natCard_height_eq_countP_exponents {j : ℕ} (hj : 1 ≤ j) :
    Nat.card {γ : H.root // b.height γ = j} = t.exponents.countP (j ≤ ·) := by
  -- a bound for the heights and for the exponents
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (∀ γ, b.height γ < N) ∧ ∀ k ∈ t.exponents, k < N := by
    obtain ⟨A, hA⟩ := (Set.finite_range b.height).bddAbove
    refine ⟨A.toNat + t.exponents.sum + 1, fun γ ↦ ?_, fun k hk ↦ ?_⟩
    · have := hA ⟨γ, rfl⟩
      omega
    · have := Multiset.le_sum_of_mem hk
      omega
  -- descending induction from the bound
  suffices ∀ d j : ℕ, 1 ≤ j → N ≤ j + d →
      Nat.card {γ : H.root // b.height γ = j} = t.exponents.countP (j ≤ ·) from
    this N j hj (by omega)
  intro d
  induction d with
  | zero =>
    intro j _ hd
    have : IsEmpty {γ : H.root // b.height γ = j} := ⟨fun γ ↦ by
      have := hN.1 γ
      have := γ.property
      omega⟩
    rw [Nat.card_of_isEmpty, eq_comm, Multiset.countP_eq_zero]
    intro k hk
    have := hN.2 k hk
    omega
  | succ d ih =>
    intro j hj hd
    rw [← t.count_exponents_add_natCard_height hj, ih (j + 1) (by omega) (by omega),
      Multiset.countP_ge_eq_count_add_countP_gt _ j]
    simp only [Nat.add_one_le_iff]

/-- **The heights of the roots characterize the exponents.** A multiset of positive integers is
the multiset of exponents exactly when, for every `j ≥ 1`, it has as many members `≥ j` as there
are roots of height `j`. -/
theorem eq_exponents_iff {s : Multiset ℕ} : s = t.exponents ↔
    0 ∉ s ∧ ∀ j : ℕ, 1 ≤ j → Nat.card {γ : H.root // b.height γ = j} = s.countP (j ≤ ·) := by
  refine ⟨?_, fun ⟨h0, hs⟩ ↦ Multiset.eq_of_forall_mem_countP_ge_eq fun j hj ↦ ?_⟩
  · rintro rfl
    exact ⟨t.zero_notMem_exponents, fun j ↦ t.natCard_height_eq_countP_exponents⟩
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 <| by
      rintro rfl
      exact (Multiset.mem_add.1 hj).elim h0 t.zero_notMem_exponents
    rw [← hs j hj1, t.natCard_height_eq_countP_exponents hj1]

/-- **The exponents do not depend on the principal triple or on the base.** Two bases are related
by an element of the Weyl group, which preserves the numbers of roots of each height. -/
theorem exponents_eq
    (t' : IsSl2Triple ((TauCeti.twoWeylVector (rootSystem H).flip b'.flip : H) : L) e' f') :
    t.exponents = t'.exponents := by
  refine t'.eq_exponents_iff.2 ⟨t.zero_notMem_exponents, fun j hj ↦ ?_⟩
  rw [← t.natCard_height_eq_countP_exponents hj, b.natCard_height_eq_natCard_height b']

/-! ### Counting -/

/-- **The number of exponents, with multiplicity, is the dimension of `H`**, the rank of `L`. -/
@[simp]
theorem card_exponents : t.exponents.card = finrank K H := by
  rw [exponents, Multiset.card_map, t.card_highestWeights, ← ad_eq_toEnd,
    t.finrank_ker_ad_e_eq_finrank_cartan]

/-- **The sum of the exponents is the number of positive roots.** -/
theorem sum_exponents_eq_ncard_posRoots :
    t.exponents.sum = (TauCeti.posRoots (rootSystem H) b).ncard := by
  classical
  have := Fintype.ofFinite H.root
  obtain ⟨A, hA⟩ := (Set.finite_range b.height).bddAbove
  set N := A.toNat + t.exponents.sum
  rw [Multiset.sum_eq_sum_range_countP_lt (B := N) fun k hk ↦
      (Multiset.le_sum_of_mem hk).trans (Nat.le_add_left _ _),
    ← TauCeti.card_posRootsFinset, Finset.card_eq_sum_card_fiberwise
      (f := fun γ ↦ (b.height γ).toNat - 1) (t := Finset.range N) fun γ hγ ↦ ?_]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← Nat.succ_le_iff]
    rw [← t.natCard_height_eq_countP_exponents (by omega), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    congr 1
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.mem_posRootsFinset,
      TauCeti.mem_posRoots, b.isPos_iff]
    omega
  · have h1 := hA ⟨γ, rfl⟩
    have h2 : 0 < b.height γ := by simpa [b.isPos_iff] using hγ
    simp only [Finset.coe_range, Set.mem_Iio]
    omega

/-- **The dimension formula `dim L = ∑ᵢ (2 dᵢ + 1)`**, over the exponents `dᵢ`. The summand
`2 dᵢ + 1` is the dimension of the irreducible `sl₂`-module of highest weight `2 dᵢ`. -/
theorem sum_map_two_mul_add_one_exponents :
    (t.exponents.map (2 * · + 1)).sum = finrank K L := by
  rw [← t.sum_map_add_one_highestWeights (K := K) (M := L), ← t.map_two_mul_exponents]
  simp only [Multiset.map_map, Function.comp_apply]

/-! ### The smallest and the largest exponent -/

/-- **`1` is an exponent**: the nilpositive element `e` itself lies in `ker (ad e)` and has
principal degree `1`. -/
theorem one_mem_exponents : 1 ∈ t.exponents :=
  t.mem_exponents_iff.2 ⟨e, t.e_ne_zero, by simpa using t.lie_h_e_smul K, lie_self e⟩

variable [Nonempty H.root]

/-- **The exponents are bounded by the height of the highest root.** -/
theorem le_height_highestRoot_of_mem_exponents {k : ℕ} (hk : k ∈ t.exponents) :
    (k : ℤ) ≤ b.height b.highestRoot := by
  have h : 0 < t.exponents.countP (k ≤ ·) := Multiset.countP_pos.2 ⟨k, hk, le_rfl⟩
  rw [← t.natCard_height_eq_countP_exponents (t.one_le_of_mem_exponents hk)] at h
  obtain ⟨γ, hγ⟩ := (Nat.card_pos_iff.1 h).1
  exact hγ ▸ b.height_le_height_highestRoot γ

/-- **The largest exponent.** When the root system is irreducible, the height of the highest root
is an exponent, of multiplicity one. -/
theorem count_exponents_height_highestRoot [(rootSystem H).IsIrreducible] :
    t.exponents.count (b.height b.highestRoot).toNat = 1 := by
  have hpos : 1 ≤ b.height b.highestRoot := b.isPos_highestRoot
  have hcast : ((b.height b.highestRoot).toNat : ℤ) = b.height b.highestRoot :=
    Int.toNat_of_nonneg (by omega)
  have h := t.count_exponents_add_natCard_height (k := (b.height b.highestRoot).toNat) (by omega)
  -- the highest root is the only root of its height, and no root is higher
  have h1 : Nat.card {γ : H.root // b.height γ = (b.height b.highestRoot).toNat} = 1 := by
    rw [hcast]
    have : Unique {γ : H.root // b.height γ = b.height b.highestRoot} :=
      { default := ⟨b.highestRoot, rfl⟩
        uniq := fun γ ↦ Subtype.ext <| by
          by_contra hne
          exact (b.height_lt_height_highestRoot hne).ne γ.property }
    exact Nat.card_unique
  have h2 : IsEmpty {γ : H.root // b.height γ = ((b.height b.highestRoot).toNat + 1 : ℕ)} :=
    ⟨fun γ ↦ by
      have := b.height_le_height_highestRoot γ
      have := γ.property
      omega⟩
  rwa [Nat.card_of_isEmpty, add_zero, h1] at h

omit [Nonempty H.root]

/-! ### Homogeneous bases of `ker (ad e)` -/

/-- **The degrees of every homogeneous basis are the exponents.** -/
theorem map_univ_eq_exponents {ι : Type*} [Fintype ι]
    (p : Basis ι K (LinearMap.ker (ad K L e))) {d : ι → ℕ}
    (hp : ∀ i, ⁅((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L), (p i : L)⁆ =
      (2 * d i : K) • (p i : L)) :
    Finset.univ.val.map d = t.exponents := by
  refine Multiset.map_injective (mul_right_injective₀ (two_ne_zero (α := ℕ))) ?_
  have h := t.map_univ_eq_highestWeights (K := K) (M := L) (ι := ι)
  rw [← ad_eq_toEnd] at h
  rw [t.map_two_mul_exponents, Multiset.map_map]
  exact h p fun i ↦ by rw [hp, Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]

/-- **Homogeneous basis of `ker (ad e)`.** The kernel of `ad e` has a basis `pᵢ` of eigenvectors
of `ad (2ρ^∨)`, with eigenvalues `2 dᵢ` for the exponents `dᵢ`. -/
theorem exists_basis_ker_ad_e :
    ∃ (p : Basis (Fin (finrank K H)) K (LinearMap.ker (ad K L e))) (d : Fin (finrank K H) → ℕ),
      (∀ i, ⁅((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L), (p i : L)⁆ =
        (2 * d i : K) • (p i : L)) ∧ Finset.univ.val.map d = t.exponents := by
  have h := t.exists_basis_ker_toEnd_e K L
  have hw := t.map_univ_eq_highestWeights (K := K) (M := L)
    (ι := Fin (finrank K (LinearMap.ker (toEnd K L L e))))
  rw [← ad_eq_toEnd, t.finrank_ker_ad_e_eq_finrank_cartan] at h hw
  obtain ⟨p, n, hp⟩ := h
  have hn (i) : ∃ d : ℕ, 2 * d = n i := by
    have hi := Multiset.mem_map_of_mem n (Finset.mem_univ_val i)
    rw [hw p hp, ← t.map_two_mul_exponents] at hi
    obtain ⟨d, -, hd⟩ := Multiset.mem_map.1 hi
    exact ⟨d, hd⟩
  choose d hd using hn
  have hp' (i) : ⁅((TauCeti.twoWeylVector (rootSystem H).flip b.flip : H) : L), (p i : L)⁆ =
      (2 * d i : K) • (p i : L) := by
    rw [hp, ← hd, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨p, d, hp', t.map_univ_eq_exponents p hp'⟩

/-- **Rank one**: if the Cartan subalgebra has dimension one, `e` is a basis of `ker (ad e)`. -/
theorem exists_basis_ker_ad_e_of_finrank_eq_one (hH : finrank K H = 1) :
    ∃ p : Basis Unit K (LinearMap.ker (ad K L e)), (p () : L) = e :=
  ⟨FiniteDimensional.basisSingleton Unit
    (by rw [t.finrank_ker_ad_e_eq_finrank_cartan, hH]) ⟨e, by simp⟩
    (by simpa [Subtype.ext_iff] using t.e_ne_zero), by simp⟩

/-- **The centralizer of a principal nilpotent element lies in the positive nilradical**, because
the exponents are positive. -/
theorem ker_ad_e_le_positiveNilradical :
    LinearMap.ker (ad K L e) ≤ (TauCeti.positiveNilradical H b).toSubmodule := by
  obtain ⟨p, d, hp, hd⟩ := t.exists_basis_ker_ad_e
  intro x hx
  rw [← TauCeti.iSup_eigenspace_ad_twoWeylVector_flip_pos_eq_positiveNilradical]
  have hsum : ∑ i, p.repr ⟨x, hx⟩ i • (p i : L) = x := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (p.sum_repr ⟨x, hx⟩)
  rw [← hsum]
  refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ ?_
  have hi : 1 ≤ d i := t.one_le_of_mem_exponents <| hd ▸
    Multiset.mem_map_of_mem d (Finset.mem_univ_val i)
  refine Submodule.mem_iSup_of_mem (2 * d i : ℤ) (Submodule.mem_iSup_of_mem (by omega) ?_)
  rw [Module.End.mem_eigenspace_iff, ad_apply, hp]
  norm_cast

end IsSl2Triple
