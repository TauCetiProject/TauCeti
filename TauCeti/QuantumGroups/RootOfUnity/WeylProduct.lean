/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl
import TauCeti.Algebra.BigOperators.ZPow

/-!
# The quantum Weyl product at a root of unity

Let `P` be a finite reduced crystallographic root pairing with a base `b`, weights `M` and a
symmetrizer `d`, such as the half square lengths `d_β = (β, β)/2`, and let `q` be a unit of a
commutative ring. For a weight `x` that is integral on every coroot, the **quantum Weyl product** is

`N_q(x) = ∏_{β > 0} [d_β ⟨x, β^∨⟩]_q`

(`TauCeti.quantumWeylProduct`), where `[n]_q` is the value at `q` of the Laurent polynomial `[n]_v`.
Here `d_β ⟨x, β^∨⟩ = (x, β)`, and `N_v(λ + ρ)` is the numerator of the quantum Weyl dimension
`N_v(λ + ρ) / N_v(ρ)`.

The product is alternating under the Weyl group for every `q`. Let now `q` lie in a domain, and let
`q²` be a primitive `ℓ`-th root of unity with `ℓ ≠ 1`. Then the product is alternating under the
level-`ℓ` affine Weyl group `W_ℓ`, and it vanishes exactly on the walls `⟨x, β^∨⟩ ∈ ℓ_β ℤ` of `W_ℓ`,
where `ℓ_β = ℓ / gcd(ℓ, d_β)`.

With `q_β = q ^ d_β`, the product is `∏_{β > 0} [d_β]_q` times `∏_{β > 0} [⟨x, β^∨⟩]_{q_β}`
(`TauCeti.quantumWeylProduct_eq_mul_prod`). The second product has the same zeros when every `ℓ_β`
is at least `2`, but not in general. For the root system `B₂` at `ℓ = 2` the long roots have
`d_β = 2` and `ℓ_β = 1`, so every integral weight lies on a wall, while `q_β = -1` and
`[n]_{q_β} = ±n` does not vanish for `n ≠ 0`.

These statements are about the product `N_q` only, and need no lower bound on `ℓ` beyond `ℓ ≠ 1`.
The corresponding statements for the value at `q` of the quantum Weyl dimension, which is a
quotient, can fail when `N_q(ρ) = 0`.

## Main definitions

* `TauCeti.quantumWeylProduct`: the product `N_q(x)`.

## Main results

* `TauCeti.quantumWeylProduct_eq_mul_prod`: the factor `∏_{β > 0} [d_β]_q`.
* `TauCeti.quantumWeylProduct_smul`: `N_q(w x) = ε(w) N_q(x)` for `w` in the Weyl group.
* `TauCeti.quantumWeylProduct_apply_of_mem_affineWeylGroup`: `N_q(f x) = ε(w) N_q(x)` for `f ∈ W_ℓ`
  with linear part `w`.
* `TauCeti.quantumWeylProduct_eq_zero_iff`: `N_q(x) = 0` if and only if `x` lies on a wall of `W_ℓ`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), Lemma 9.
-/

public section

open Set LaurentPolynomial RootPairing

namespace TauCeti

/-! ### Quantum integers at a root of unity -/

section QuantumInteger

variable {A : Type*} [CommRing A]

private theorem sub_inv_ne_zero_of_sq_ne_one {u : Aˣ} (hu : u ^ 2 ≠ 1) :
    (u : A) - (u⁻¹ : Aˣ) ≠ 0 := fun h ↦ hu <| by
  rw [pow_two, mul_eq_one_iff_eq_inv]
  exact Units.ext (sub_eq_zero.mp h)

/-- `[m n]_u = [m]_u [n]_{u^m}`. -/
private theorem laurentEval_laurentQuantumInteger_natCast_mul (u : Aˣ) (m : ℕ) (n : ℤ) :
    laurentEval (R := ℤ) u (laurentQuantumInteger (m * n)) =
      laurentEval (R := ℤ) u (laurentQuantumInteger m) *
        laurentEval (R := ℤ) (u ^ m) (laurentQuantumInteger n) := by
  -- It is enough to prove this for `u = T` in `ℤ[T;T⁻¹]`, where `T - T⁻¹` can be cancelled.
  have hu (p : ℤ[T;T⁻¹]) : laurentEval (R := ℤ) u (laurentEval (genericUnit ℤ ^ m) p) =
      laurentEval (u ^ m) p :=
    DFunLike.congr_fun (laurentEval_unique (u ^ m)
      ((laurentEval (R := ℤ) u).comp (laurentEval (genericUnit ℤ ^ m))) (by simp)) p
  have h : laurentQuantumInteger (m * n) =
      laurentQuantumInteger m * laurentEval (genericUnit ℤ ^ m) (laurentQuantumInteger n) := by
    refine mul_left_cancel₀ (T_sub_T_ne_zero (R := ℤ) (show (1 : ℤ) ≠ -1 by decide)) ?_
    have h1 := sub_inv_mul_laurentEval_laurentQuantumInteger (genericUnit ℤ ^ m) n
    rw [← mul_assoc, T_sub_T_neg_mul_laurentQuantumInteger, T_sub_T_neg_mul_laurentQuantumInteger]
    simpa [← zpow_natCast, ← zpow_mul, ← zpow_neg] using h1.symm
  rw [h, map_mul, hu]

variable [IsDomain A]

private theorem laurentEval_laurentQuantumInteger_eq_zero_iff {u : Aˣ} (hu : u ^ 2 ≠ 1) (n : ℤ) :
    laurentEval (R := ℤ) u (laurentQuantumInteger n) = 0 ↔ (u ^ 2) ^ n = 1 := by
  rw [← mul_eq_zero_iff_left (sub_inv_ne_zero_of_sq_ne_one hu),
    sub_inv_mul_laurentEval_laurentQuantumInteger, sub_eq_zero, Units.val_inj, zpow_neg,
    ← mul_eq_one_iff_eq_inv, ← zpow_add, ← two_mul, zpow_mul, zpow_ofNat]

private theorem laurentEval_laurentQuantumInteger_add {u : Aˣ} (hu : u ^ 2 ≠ 1) (n : ℤ) {m : ℤ}
    (hm : (u ^ 2) ^ m = 1) :
    laurentEval (R := ℤ) u (laurentQuantumInteger (n + m)) =
      ((u ^ m : Aˣ) : A) * laurentEval (R := ℤ) u (laurentQuantumInteger n) := by
  have h : u ^ (-m) = u ^ m := by
    rw [zpow_neg, eq_comm, ← mul_eq_one_iff_eq_inv, ← zpow_add, ← two_mul, zpow_mul, zpow_ofNat, hm]
  rw [laurentQuantumInteger_add, map_add, map_mul, map_mul, laurentEval_T, laurentEval_T,
    (laurentEval_laurentQuantumInteger_eq_zero_iff hu m).mpr hm, mul_zero, zero_add, h]

end QuantumInteger

/-! ### The product and the Weyl group -/

private theorem coroot'_weylGroup_smul {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (w : P.weylGroup) (i : ι)
    (x : M) : P.coroot' i (w • x) = P.coroot' (P.weylGroupToPerm w⁻¹ i) x := by
  rw [← coroot'_weylGroupToPerm_smul P w (P.weylGroupToPerm w⁻¹ i) x, ← Equiv.Perm.mul_apply,
    ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]

section Product

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base) (d : ι → ℕ)
  {A : Type*} [CommRing A]

/-- The **quantum Weyl product** `N_u(x) = ∏_{β > 0} [d_β ⟨x, β^∨⟩]_u` of a weight `x` that is
integral on every coroot. The integer `⟨x, β^∨⟩` is chosen among the preimages
of `P.coroot' β x`; use `TauCeti.quantumWeylProduct_eq` for its value. -/
noncomputable def quantumWeylProduct (u : Aˣ) (x : M) : A :=
  ∏ i ∈ posRootsFinset P b, laurentEval (R := ℤ) u
    (laurentQuantumInteger (d i * Function.invFun (Int.cast : ℤ → R) (P.coroot' i x)))

variable {P} in
/-- The quantum Weyl product of a weight with the integer coordinates `n i = ⟨x, αᵢ^∨⟩`. -/
theorem quantumWeylProduct_eq (u : Aˣ) {x : M} {n : ι → ℤ} (hn : ∀ i, P.coroot' i x = n i) :
    quantumWeylProduct P b d u x = ∏ i ∈ posRootsFinset P b,
      laurentEval (R := ℤ) u (laurentQuantumInteger (d i * n i)) := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hn i, Function.leftInverse_invFun Int.cast_injective]

/-- The factor `∏_{β > 0} [d_β]_u` of the quantum Weyl product: the remaining factor is
`∏_{β > 0} [⟨x, β^∨⟩]_{u_β}` with `u_β = u ^ d_β`. -/
theorem quantumWeylProduct_eq_mul_prod (u : Aˣ) {x : M} {n : ι → ℤ}
    (hn : ∀ i, P.coroot' i x = n i) :
    quantumWeylProduct P b d u x =
      (∏ i ∈ posRootsFinset P b, laurentEval (R := ℤ) u (laurentQuantumInteger (d i))) *
        ∏ i ∈ posRootsFinset P b, laurentEval (R := ℤ) (u ^ d i) (laurentQuantumInteger (n i)) := by
  rw [quantumWeylProduct_eq b d u hn, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ laurentEval_laurentQuantumInteger_natCast_mul u (d i) (n i)

/-- Ring homomorphisms commute with the quantum Weyl product. -/
theorem map_quantumWeylProduct {B : Type*} [CommRing B] (f : A →+* B) (u : Aˣ) (x : M) :
    f (quantumWeylProduct P b d u x) = quantumWeylProduct P b d (Units.map (f : A →* B) u) x := by
  rw [quantumWeylProduct, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h : (f.toIntAlgHom.comp (laurentEval u) : ℤ[T;T⁻¹] →ₐ[ℤ] B) =
      laurentEval (Units.map (f : A →* B) u) := laurentEval_unique _ _ (by simp)
  exact DFunLike.congr_fun h _

variable {P d} [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **The quantum Weyl product is alternating**: `N_u(w x) = ε(w) N_u(x)` for `w` in the Weyl
group and a weight `x` that is integral on every coroot. -/
theorem quantumWeylProduct_smul (hd : P.IsSymmetrizer d) (u : Aˣ) (w : P.weylGroup) {x : M}
    (hx : ∀ i, ∃ n : ℤ, P.coroot' i x = n) :
    quantumWeylProduct P b d u (w • x) =
      ((weylSign P b w : ℤ) : A) * quantumWeylProduct P b d u x := by
  classical
  choose n hn using hx
  -- `F i` is the factor of `x` at the root `i`; it is odd in the root.
  set F : ι → A := fun i ↦ laurentEval (R := ℤ) u (laurentQuantumInteger (d i * n i)) with hF
  have hd' (v : P.weylGroup) (i : ι) : d (P.weylGroupToPerm v i) = d i := by
    obtain ⟨v, hv⟩ := v
    induction hv using weylGroup.induction generalizing i with
    | mem j => exact hd.apply_reflectionPerm j i
    | one => rfl
    | mul g₁ g₂ _ _ e₁ e₂ => exact (e₁ _).trans (e₂ i)
  let := P.indexNeg
  have hneg (i : ι) : F (-i) = -F i := by
    have h1 : n (-i) = -n i := Int.cast_injective (α := R) (by
      rw [← hn, Int.cast_neg, ← hn, indexNeg_neg, coroot'_reflectionPerm_self]; rfl)
    have h2 : d (-i) = d i := hd.apply_reflectionPerm i i
    simp only [hF, h1, h2, mul_neg, laurentQuantumInteger_neg, map_neg]
  have hwx (i : ι) : P.coroot' i (w • x) = n (P.weylGroupToPerm w⁻¹ i) := by
    rw [coroot'_weylGroup_smul, hn]
  rw [quantumWeylProduct_eq b d u hwx, quantumWeylProduct_eq b d u hn,
    ← Finset.prod_sdiff (inversionsFinset_subset_posRootsFinset P b w⁻¹),
    ← Finset.prod_sdiff (inversionsFinset_subset_posRootsFinset P b w)]
  have h1 := prod_posRootsFinset_sdiff_inversionsFinset_comp_weylGroupToPerm P b w⁻¹ F
  have h2 := prod_inversionsFinset_comp_neg_weylGroupToPerm P b w⁻¹ F
  rw [inv_inv] at h1 h2
  simp only [hneg, Finset.prod_neg, card_inversionsFinset] at h2
  simp only [hF, hd'] at h1 h2
  have hs : ((weylSign P b w : ℤ) : A) = (-1) ^ (inversions P b w⁻¹).ncard := by
    rw [← Int.units_inv_eq_self (weylSign P b w), ← map_inv, weylSign_apply]
    simp
  rw [h1, ← h2, hs, mul_left_comm, ← mul_assoc ((-1 : A) ^ _), ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

end Product

/-! ### The level-`ℓ` affine Weyl group -/

section Level

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] {P : RootPairing ι K M N} [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base) {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ]
  {A : Type*} [CommRing A] [IsDomain A] {u : Aˣ}

omit [Finite ι] in
private theorem intCast_rootLevel_dvd_iff (i : ι) (n : ℤ) :
    (rootLevel d ℓ i : ℤ) ∣ n ↔ (ℓ : ℤ) ∣ d i * n := by
  have hg : 0 < ℓ.gcd (d i) := Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ)
  rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast,
    Int.natAbs_natCast, Int.natAbs_natCast, rootLevel_def,
    ← (Nat.coprime_div_gcd_div_gcd hg).dvd_mul_left, ← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

omit [Finite ι] [IsDomain A] in
private theorem sq_pow_zpow_eq_one_iff (hu : IsPrimitiveRoot (u ^ 2) ℓ) (i : ι) (n : ℤ) :
    (u ^ 2) ^ (d i * n) = 1 ↔ (rootLevel d ℓ i : ℤ) ∣ n := by
  rw [intCast_rootLevel_dvd_iff, hu.zpow_eq_one_iff_dvd]

omit [IsDomain A] [NeZero ℓ] in
private theorem sq_ne_one (hu : IsPrimitiveRoot (u ^ 2) ℓ) (hl : ℓ ≠ 1) : u ^ 2 ≠ 1 := fun h ↦
  hl (hu.unique (h ▸ IsPrimitiveRoot.one))

omit [P.IsReduced] in
include hd in
/-- **The quantum Weyl product vanishes exactly on the walls of the level-`ℓ` affine Weyl group**:
if `u²` is a primitive `ℓ`-th root of unity and `ℓ ≠ 1`, then `N_u(x) = 0` if and only if
`⟨x, β^∨⟩ ∈ ℓ_β ℤ` for some root `β`. -/
theorem quantumWeylProduct_eq_zero_iff (hu : IsPrimitiveRoot (u ^ 2) ℓ)
    (hl : ℓ ≠ 1) {x : M} (hx : ∀ i, ∃ n : ℤ, P.coroot' i x = n) :
    quantumWeylProduct P b d u x = 0 ↔ ∃ (i : ι) (n : ℤ), P.coroot' i x = n * rootLevel d ℓ i := by
  choose n hn using hx
  have key (i : ι) : laurentEval (R := ℤ) u (laurentQuantumInteger (d i * n i)) = 0 ↔
      ∃ m : ℤ, P.coroot' i x = m * rootLevel d ℓ i := by
    rw [laurentEval_laurentQuantumInteger_eq_zero_iff (sq_ne_one hu hl),
      sq_pow_zpow_eq_one_iff hu, dvd_def]
    refine exists_congr fun m ↦ ?_
    rw [hn, mul_comm]
    exact_mod_cast Iff.rfl
  simp only [quantumWeylProduct_eq b d u hn, Finset.prod_eq_zero_iff, mem_posRootsFinset, key]
  refine ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, m, h⟩ ↦ ?_⟩
  by_cases hi : b.IsPos i
  · exact ⟨i, (mem_posRoots P b i).mpr hi, m, h⟩
  -- if `β` is negative, use the wall of `-β`
  · refine ⟨P.reflectionPerm i i,
      (mem_posRoots P b _).mpr ((isPos_reflectionPerm_self_iff_mem_negRoots P b i).mpr
        ((mem_negRoots P b i).mpr hi)), -m, ?_⟩
    rw [coroot'_reflectionPerm_self, LinearMap.neg_apply, h, hd.rootLevel_reflectionPerm,
      Int.cast_neg, neg_mul]

include hd in
/-- The quantum Weyl product is invariant under the translation by `ℓ_β β`. -/
private theorem quantumWeylProduct_add_rootLevel_smul_root (hu : IsPrimitiveRoot (u ^ 2) ℓ)
    (hl : ℓ ≠ 1) {x : M} (hx : ∀ i, ∃ n : ℤ, P.coroot' i x = n) (j : ι) :
    quantumWeylProduct P b d u (x + (rootLevel d ℓ j : K) • P.root j) =
      quantumWeylProduct P b d u x := by
  choose n hn using hx
  have hn' (i : ι) : P.coroot' i (x + (rootLevel d ℓ j : K) • P.root j) =
      ((n i + rootLevel d ℓ j * P.pairingIn ℤ j i : ℤ) : K) := by
    rw [map_add, map_smul, hn, root_coroot'_eq_pairing, smul_eq_mul, ← P.algebraMap_pairingIn ℤ]
    push_cast
    rfl
  -- The factor at `β'` is multiplied by `e ^ ⟨β', β^∨⟩` for the sign `e = u ^ (ℓ_β d_β)`.
  set e : Aˣ := u ^ ((d j : ℤ) * rootLevel d ℓ j) with he
  have he2 : e ^ 2 = 1 := by
    rw [he, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact (hu.zpow_eq_one_iff_dvd _).mpr ((intCast_rootLevel_dvd_iff j _).mp dvd_rfl)
  have hexp (i : ι) : u ^ ((d i : ℤ) * (rootLevel d ℓ j * P.pairingIn ℤ j i)) =
      e ^ P.pairingIn ℤ i j := by
    rw [he, ← zpow_mul]
    congr 1
    linear_combination (rootLevel d ℓ j : ℤ) * hd.mul_pairingIn i j
  have hfac (i : ι) : laurentEval (R := ℤ) u
      (laurentQuantumInteger (d i * (n i + rootLevel d ℓ j * P.pairingIn ℤ j i))) =
        ((e ^ P.pairingIn ℤ i j : Aˣ) : A) *
          laurentEval (R := ℤ) u (laurentQuantumInteger (d i * n i)) := by
    rw [mul_add, laurentEval_laurentQuantumInteger_add (sq_ne_one hu hl), hexp]
    rw [← zpow_natCast, zpow_comm, hexp, zpow_comm, zpow_natCast, he2, one_zpow]
  -- The signs multiply to `e ^ ⟨2ρ, β^∨⟩`, and `⟨2ρ, β^∨⟩` is even.
  have hsum : ∑ i ∈ posRootsFinset P b, P.pairingIn ℤ i j = 2 * b.flip.height j := by
    have h := coroot'_twoWeylVector_eq_two_mul_height_flip P b j
    simp only [twoWeylVector_def, map_sum, root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ,
      algebraMap_int_eq, eq_intCast] at h
    exact_mod_cast h
  have hone : ∏ i ∈ posRootsFinset P b, ((e ^ P.pairingIn ℤ i j : Aˣ) : A) = 1 := by
    rw [← Units.coe_prod, Finset.prod_zpow_eq_zpow_sum, hsum, zpow_mul, zpow_ofNat, he2,
      one_zpow, Units.val_one]
  rw [quantumWeylProduct_eq b d u hn', quantumWeylProduct_eq b d u hn]
  simp only [hfac, Finset.prod_mul_distrib, hone, one_mul]

include hd in
/-- **The quantum Weyl product is invariant under the translations of `W_ℓ`**, the lattice spanned
by the `ℓ_β β`: if `u²` is a primitive `ℓ`-th root of unity and `ℓ ≠ 1`, then
`N_u(x + t) = N_u(x)`. -/
theorem quantumWeylProduct_add_of_mem_span (hu : IsPrimitiveRoot (u ^ 2) ℓ)
    (hl : ℓ ≠ 1) {x t : M} (hx : ∀ i, ∃ n : ℤ, P.coroot' i x = n)
    (ht : t ∈ Submodule.span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)) :
    quantumWeylProduct P b d u (x + t) = quantumWeylProduct P b d u x := by
  suffices h : t ∈ P.flip.coweightLattice ∧ ∀ x ∈ P.flip.coweightLattice,
      quantumWeylProduct P b d u (x + t) = quantumWeylProduct P b d u x from
    h.2 x (P.flip.mem_coweightLattice.mpr hx)
  rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure] at ht
  induction ht using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨i, rfl⟩ := ht
    refine ⟨?_, fun x hx ↦ quantumWeylProduct_add_rootLevel_smul_root b hd hu hl
      (P.flip.mem_coweightLattice.mp hx) i⟩
    dsimp only
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (P.flip.coroot_mem_coweightLattice i) _
  | zero => exact ⟨zero_mem _, fun x _ ↦ by rw [add_zero]⟩
  | add t t' _ _ h h' =>
    exact ⟨add_mem h.1 h'.1, fun x hx ↦ by rw [← add_assoc, h'.2 _ (add_mem hx h.1), h.2 x hx]⟩
  | neg t _ h =>
    exact ⟨neg_mem h.1, fun x hx ↦ by
      rw [← h.2 _ (add_mem hx (neg_mem h.1)), neg_add_cancel_right]⟩

/-- **The quantum Weyl product is alternating under the level-`ℓ` affine Weyl group**: if `u²` is a
primitive `ℓ`-th root of unity and `ℓ ≠ 1`, then `N_u(f x) = ε(w) N_u(x)` for `f ∈ W_ℓ`
with linear part `w ∈ W`. -/
theorem quantumWeylProduct_apply_of_mem_affineWeylGroup (hu : IsPrimitiveRoot (u ^ 2) ℓ)
    (hl : ℓ ≠ 1) {f : M ≃ᵃ[K] M}
    (hf : f ∈ (P.levelPairing hd ℓ).affineWeylGroup) {w : P.weylGroup}
    (hw : f.linear = Equiv.weightHom P w) {x : M} (hx : ∀ i, ∃ n : ℤ, P.coroot' i x = n) :
    quantumWeylProduct P b d u (f x) =
      ((weylSign P b w : ℤ) : A) * quantumWeylProduct P b d u x := by
  have hlin : f.linear x = w • x := by
    rw [hw, Equiv.weightHom_apply_eq_smul, Subgroup.smul_def]
  have hwx (i : ι) : ∃ n : ℤ, P.coroot' i (w • x) = n :=
    coroot'_weylGroup_smul P w i x ▸ hx _
  rw [AffineEquiv.apply_eq_linear_add f x, hlin, quantumWeylProduct_add_of_mem_span b hd hu hl hwx
    ((P.mem_affineWeylGroup_levelPairing_iff hd ℓ).mp hf).2, quantumWeylProduct_smul b hd u w hx]

end Level

end TauCeti
