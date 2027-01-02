/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Algebra.BigOperators.Module
import TauCeti.Algebra.Lie.Sl2.WeightMultiplicity
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Eigenspace.Trace

/-!
# The centralizer of the raising element of an `sl₂` triple

Let `t : IsSl2Triple h e f` be an `sl₂` triple in a Lie algebra `L` over a field `K` of
characteristic zero, and let `M` be a finite-dimensional `L`-module. Write `M(μ)` for the
`μ`-eigenspace of `h`. This file describes the kernel of the raising operator `e` through the
grading of `M` by `h`.

* The kernel of `e` is spanned by the vectors it contains of weight `n`, `n : ℕ`
  (`IsSl2Triple.ker_toEnd_e_eq_iSup_inf_eigenspace`, in
  `TauCeti.Algebra.Lie.Sl2.EigenspaceMap`).
* Its weight-`n` part has dimension `dim M(n) - dim M(n + 2)`, because `e` maps `M(n)` onto
  `M(n + 2)` (`IsSl2Triple.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two`).
  Summing over `n` telescopes, so `dim ker e = dim M(0) + dim M(1)`
  (`IsSl2Triple.finrank_ker_toEnd_e_eq_finrank_eigenspace_zero_add_finrank_eigenspace_one`).
* A vector killed by `h` and by `e` is killed by `f`
  (`IsSl2Triple.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f`): its image under `f` would be
  a vector of weight `-2` killed by `e`. So the weight-zero part of the kernel of `e` consists of
  the invariants of the triple, and the kernel of `e` is the sum of these invariants and of its
  part of positive weight (`IsSl2Triple.ker_toEnd_e_eq_sup`).
* The weights `n` of `h` on the kernel of `e`, with multiplicity, form a multiset
  `t.highestWeights K M` of natural numbers.

In a decomposition of `M` into irreducible modules `V(n)`, the kernel of `e` is spanned by the
highest weight vectors, one for each summand, and a summand has a weight `0` or a weight `1`
according to the parity of `n`. So `t.highestWeights K M` lists the highest weights of the summands.
The definitions and the proofs here use no such decomposition.

For the adjoint module `M = 𝔤`, write `𝔤(j)` for the eigenspaces of `ad h`. The specializations
with `M := 𝔤` say that the centralizer `𝔤ᵉ = ker (ad e)` lies in the sum of the `𝔤(n)` with
`n : ℕ`, that `dim 𝔤ᵉ = dim 𝔤(0) + dim 𝔤(1)`, and that `𝔤ᵉ` is the sum of the centralizer
`𝔤ʰ ∩ 𝔤ᵉ ∩ 𝔤ᶠ` of the whole triple, which is its grade-zero part, and of its part of positive
grade. Consequently `dim [𝔤, e] = dim 𝔤 - dim 𝔤(0) - dim 𝔤(1)`
(`IsSl2Triple.finrank_range_ad_e_add_finrank_eigenspace_zero_add_finrank_eigenspace_one`).

These are subspace and rank identities in `𝔤`. If moreover `𝔤` is the Lie algebra of a connected
reductive algebraic group `G` over an algebraically closed field of characteristic zero, the sum of
the `𝔤(n)` with `n : ℕ` is the Lie algebra of the parabolic subgroup of `G` attached to the triple,
`[𝔤, e]` is the tangent space at `e` to the orbit `G • e`, and the decomposition of `𝔤ᵉ` is the Lie
algebra counterpart of writing the centralizer of `e` in `G` as the centralizer of the triple times
a unipotent normal subgroup. None of these group-level statements is formalized here.

The statement that a vector killed by `h` and `e` is killed by `f` needs no field: it holds in a
Noetherian torsion-free module over a domain of characteristic zero.

## Main definitions

* `IsSl2Triple.highestWeights`: the multiset of the weights of `h` on the kernel of `e`.

## Main results

* `IsSl2Triple.lie_h_mem_ker_toEnd_e`: the kernel of `e` is stable under `h`, over every
  commutative ring, and `IsSl2Triple.lie_inv_two_smul_h_mem_ker_ad_e`: the centralizer of `e` is
  stable under `ad (h / 2)`.
* `IsSl2Triple.finrank_ker_toEnd_e_eq_finrank_eigenspace_zero_add_finrank_eigenspace_one`:
  `dim ker e = dim M(0) + dim M(1)`.
* `IsSl2Triple.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f`: a vector killed by `h` and `e` is
  killed by `f`.
* `IsSl2Triple.lie_f_eq_neg_smul_of_lie_e_eq_smul`: an element of the Lie algebra that commutes with
  `h` and acts on `e` by the scalar `c` acts on `f` by `-c`.
* `IsSl2Triple.ker_toEnd_e_eq_sup` and `IsSl2Triple.finrank_ker_toEnd_e_eq_add`: the kernel of
  `e` is the direct sum of the invariants of the triple and of its part of positive weight.
* `IsSl2Triple.exists_basis_ker_toEnd_e`: the kernel of `e` has a basis of eigenvectors of `h`
  whose weights are natural numbers.
* `IsSl2Triple.count_highestWeights` and `IsSl2Triple.count_highestWeights_add_finrank_eigenspace`:
  the multiplicity of a highest weight.
* `IsSl2Triple.sum_map_add_one_highestWeights`: `dim M = ∑ (n + 1)` over the highest weights `n`.
* `IsSl2Triple.map_univ_eq_highestWeights`: the weights of every such basis are
  `t.highestWeights K M`.
* `IsSl2Triple.mem_highestWeights_iff`: `n` is a highest weight exactly when there is a primitive
  vector of weight `n`.
* `IsSl2Triple.card_highestWeights`: there are `dim ker e` highest weights.
* `IsSl2Triple.exists_basis_ker_ad_f`: the kernel of `ad f` has a basis of eigenvectors of `ad h`
  with eigenvalues `-nᵢ`, `nᵢ : ℕ`, and `∑ᵢ (nᵢ + 1) = dim 𝔤`.
* `IsSl2Triple.finrank_range_ad_e_add_finrank_eigenspace_zero_add_finrank_eigenspace_one`:
  `dim [𝔤, e] + dim 𝔤(0) + dim 𝔤(1) = dim 𝔤`.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §3.4 and §3.7.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §7.2.
-/

public section

open LieModule LieAlgebra Module

namespace IsSl2Triple

section Stable

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {h e f : L}

/-- The kernel of `e` on a module is stable under `h`. -/
theorem lie_h_mem_ker_toEnd_e (t : IsSl2Triple h e f) {m : M}
    (hm : m ∈ LinearMap.ker (toEnd K L M e)) : ⁅h, m⁆ ∈ LinearMap.ker (toEnd K L M e) := by
  rw [LinearMap.mem_ker, toEnd_apply_apply] at hm ⊢
  rw [leibniz_lie, ← lie_skew e h, t.lie_h_e_nsmul]
  simp [hm]

/-- The centralizer of `e` is stable under `ad (h / 2)`. -/
theorem lie_inv_two_smul_h_mem_ker_ad_e {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {h e f : L} (t : IsSl2Triple h e f) {x : L} (hx : x ∈ (ad K L e).ker) :
    ⁅(2 : K)⁻¹ • h, x⁆ ∈ (ad K L e).ker := by
  rw [ad_eq_toEnd] at hx ⊢
  rw [smul_lie]
  exact Submodule.smul_mem _ _ (t.lie_h_mem_ker_toEnd_e hx)

end Stable

/-! ### The invariants of the triple -/

section Domain

variable {K L M : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [IsNoetherian K M] [IsTorsionFree K M] {h e f : L}

/-- **A vector killed by `h` and `e` is killed by `f`.** This holds in a Noetherian torsion-free
module over a domain of characteristic zero. So the vectors of weight zero killed by `e` are
exactly the invariants of the triple. -/
theorem ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f (t : IsSl2Triple h e f) :
    LinearMap.ker (toEnd K L M h) ⊓ LinearMap.ker (toEnd K L M e) ≤
      LinearMap.ker (toEnd K L M f) := by
  intro m hm
  obtain ⟨hh, he⟩ := Submodule.mem_inf.1 hm
  rw [LinearMap.mem_ker, toEnd_apply_apply] at hh he
  have hm : m ∈ (toEnd K L M h).eigenspace 0 := by simpa using hh
  have hfm : ⁅f, m⁆ ∈ (toEnd K L M h).eigenspace (0 - 2) :=
    t.isSl2TripleOrZero.lie_mem_eigenspace_sub_two hm
  have hefm : ⁅f, m⁆ ∈ LinearMap.ker (toEnd K L M e) := by
    rw [LinearMap.mem_ker, toEnd_apply_apply, leibniz_lie, t.lie_e_f, hh, he, lie_zero, add_zero]
  refine Submodule.disjoint_def.1 (t.disjoint_ker_toEnd_e_eigenspace (μ := 0 - 2) fun n hn ↦ ?_)
    _ hefm hfm
  have : (n : ℤ) = -2 := by exact_mod_cast hn.symm.trans (zero_sub (2 : K))
  omega

omit [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [IsNoetherian K M]
  [IsTorsionFree K M] in
/-- **The action on `f` of an element that commutes with `h`.** In a Noetherian torsion-free Lie
algebra over a domain of characteristic zero, if `y` commutes with `h` and acts on `e` by the scalar
`c`, then it acts on `f` by `-c`. -/
theorem lie_f_eq_neg_smul_of_lie_e_eq_smul [IsNoetherian K L] [IsTorsionFree K L]
    (t : IsSl2Triple h e f) {y : L} {c : K} (hyh : ⁅y, h⁆ = 0) (hye : ⁅y, e⁆ = c • e) :
    ⁅y, f⁆ = -(c • f) := by
  -- The vector `2 • y - c • h` is killed by `h` and `e`, hence also by `f`.
  have h0 : ⁅f, (2 : K) • y - c • h⁆ = 0 :=
    t.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f (K := K) <| Submodule.mem_inf.mpr <| by
      simp only [LinearMap.mem_ker, toEnd_apply_apply, lie_sub, lie_smul, ← lie_skew _ y, hyh, hye,
        ← lie_skew e h, t.lie_h_e_smul K, lie_self]
      constructor <;> module
  rw [lie_sub, lie_smul, lie_smul, ← lie_skew f y, ← lie_skew f h, t.lie_lie_smul_f K] at h0
  have h2 : (2 : K) • (⁅y, f⁆ + c • f) = 0 := by
    rw [← neg_eq_zero, ← h0]
    module
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

end Domain

/-! ### The weights of `h` on the kernel of the raising operator -/

section Field

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
  {h e f : L}

/-- **The weight-`μ` part of the kernel of `e`.** When `e` maps `M(μ)` onto `M(μ + 2)`, which is
the case unless `μ + 2` is of the form `-n` with `n : ℕ`, the vectors of weight `μ` killed by `e`
form a subspace of dimension `dim M(μ) - dim M(μ + 2)`. -/
theorem finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two
    (t : IsSl2Triple h e f) {μ : K} (hμ : ∀ n : ℕ, μ + 2 ≠ -n) :
    finrank K (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace μ : Submodule K M) +
        finrank K ((toEnd K L M h).eigenspace (μ + 2)) =
      finrank K ((toEnd K L M h).eigenspace μ) := by
  set p := (toEnd K L M h).eigenspace μ
  have hrange : LinearMap.range ((toEnd K L M e).domRestrict p) =
      (toEnd K L M h).eigenspace (μ + 2) := by
    rw [LinearMap.range_domRestrict, t.map_toEnd_e_eigenspace hμ]
  have hker : finrank K (LinearMap.ker ((toEnd K L M e).domRestrict p)) =
      finrank K (LinearMap.ker (toEnd K L M e) ⊓ p : Submodule K M) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype, inf_comm]
  rw [← hker, ← hrange, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- **The dimension of the kernel of the raising operator.** For an `sl₂` triple `(h, e, f)` acting
on a finite-dimensional module `M` over a field of characteristic zero,
`dim ker e = dim M(0) + dim M(1)`. In a decomposition of `M` into irreducible modules both sides
count the summands. -/
theorem finrank_ker_toEnd_e_eq_finrank_eigenspace_zero_add_finrank_eigenspace_one
    (t : IsSl2Triple h e f) :
    finrank K (LinearMap.ker (toEnd K L M e)) =
      finrank K ((toEnd K L M h).eigenspace 0) + finrank K ((toEnd K L M h).eigenspace 1) := by
  -- Only finitely many natural numbers are weights of `h`; let `N` exceed them all.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n, N ≤ n → (toEnd K L M h).eigenspace (n : K) = ⊥ := by
    obtain ⟨N, hN⟩ := ((toEnd K L M h).finite_hasEigenvalue.preimage
      (Nat.cast_injective (R := K)).injOn).bddAbove
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hne
    have : n ≤ N := hN (Module.End.hasEigenvalue_iff.2 hne)
    omega
  set d : ℕ → ℕ := fun n ↦ finrank K ((toEnd K L M h).eigenspace (n : K))
  set k : ℕ → Submodule K M :=
    fun n ↦ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K)
  -- Only the weights below `N` contribute to the kernel.
  have hker : LinearMap.ker (toEnd K L M e) = ⨆ n : Fin N, k n := by
    refine (t.ker_toEnd_e_eq_iSup_inf_eigenspace).trans (le_antisymm (iSup_le fun n ↦ ?_)
      (iSup_le fun n ↦ le_iSup k (n : ℕ)))
    by_cases hn : n < N
    · exact le_iSup_of_le ⟨n, hn⟩ le_rfl
    · simp [k, hN n (not_lt.1 hn)]
  have hindep : iSupIndep fun n : Fin N ↦ k n :=
    (((toEnd K L M h).eigenspaces_iSupIndep.comp
      (Nat.cast_injective.comp Fin.val_injective)).mono fun _ ↦ inf_le_right)
  -- On weight `n`, the raising operator is onto weight `n + 2`.
  have hstep (n : ℕ) : finrank K (k n) + d (n + 2) = d n := by
    have := t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two (M := M)
      (μ := (n : K)) fun m hm ↦ by
        have : ((n + 2 : ℕ) : ℤ) = -m := by exact_mod_cast hm
        omega
    rwa [← Nat.cast_two, ← Nat.cast_add] at this
  have hsum :
      finrank K (LinearMap.ker (toEnd K L M e)) = ∑ n ∈ Finset.range N, finrank K (k n) := by
    rw [hker, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep,
      Finset.sum_range (fun n ↦ finrank K (k n))]
  -- Telescope `∑ₙ (d n - d (n + 2))` over `n < N`, using `d N = d (N + 1) = 0`.
  have htel : ∑ n ∈ Finset.range N, finrank K (k n) + ∑ n ∈ Finset.range N, d (n + 2) =
      ∑ n ∈ Finset.range N, d n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ hstep n
  have hshift : ∑ n ∈ Finset.range (N + 2), d n = ∑ n ∈ Finset.range N, d (n + 2) + d 1 + d 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have htop : ∑ n ∈ Finset.range (N + 2), d n = ∑ n ∈ Finset.range N, d n := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [d]
    rw [hN N le_rfl, hN (N + 1) (Nat.le_succ N)]
    simp
  have h0 : d 0 = finrank K ((toEnd K L M h).eigenspace 0) := by
    simp only [d]
    rw [Nat.cast_zero]
  have h1 : d 1 = finrank K ((toEnd K L M h).eigenspace 1) := by
    simp only [d]
    rw [Nat.cast_one]
  omega

/-- **The kernel of `e` is spanned by invariants and positive weights.** The kernel of the raising
operator is the sum of the vectors killed by the whole triple, which form its weight-zero part, and
of its part of positive weight. -/
theorem ker_toEnd_e_eq_sup (t : IsSl2Triple h e f) :
    LinearMap.ker (toEnd K L M e) =
      (LinearMap.ker (toEnd K L M h) ⊓ LinearMap.ker (toEnd K L M e) ⊓
          LinearMap.ker (toEnd K L M f)) ⊔
        LinearMap.ker (toEnd K L M e) ⊓ ⨆ n : ℕ, (toEnd K L M h).eigenspace ((n + 1 : ℕ) : K) := by
  have hker := t.ker_toEnd_e_eq_iSup_inf_eigenspace (K := K) (M := M)
  rw [← sup_iSup_nat_succ] at hker
  refine le_antisymm (hker.le.trans (sup_le_sup (fun m hm ↦ ?_) (iSup_le fun n ↦ ?_)))
    (sup_le (inf_le_left.trans inf_le_right) inf_le_left)
  · obtain ⟨hme, hmh⟩ := Submodule.mem_inf.1 hm
    have hmh' : m ∈ LinearMap.ker (toEnd K L M h) := by simpa using hmh
    exact ⟨⟨hmh', hme⟩, t.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f ⟨hmh', hme⟩⟩
  · exact inf_le_inf_left _ (le_iSup (fun n : ℕ ↦ (toEnd K L M h).eigenspace ((n + 1 : ℕ) : K)) n)

/-- **The dimension of the kernel of `e`, split by weight.** The invariants of the triple and the
part of positive weight of the kernel of the raising operator meet trivially, so their dimensions
add up to `dim ker e`. -/
theorem finrank_ker_toEnd_e_eq_add (t : IsSl2Triple h e f) :
    finrank K (LinearMap.ker (toEnd K L M e)) =
      finrank K ↥(LinearMap.ker (toEnd K L M h) ⊓ LinearMap.ker (toEnd K L M e) ⊓
          LinearMap.ker (toEnd K L M f)) +
        finrank K ↥(LinearMap.ker (toEnd K L M e) ⊓
          ⨆ n : ℕ, (toEnd K L M h).eigenspace ((n + 1 : ℕ) : K)) := by
  -- The invariants have weight `0`, which is independent of the positive weights.
  have hdisj : Disjoint (LinearMap.ker (toEnd K L M h) ⊓ LinearMap.ker (toEnd K L M e) ⊓
      LinearMap.ker (toEnd K L M f)) (LinearMap.ker (toEnd K L M e) ⊓
        ⨆ n : ℕ, (toEnd K L M h).eigenspace ((n + 1 : ℕ) : K)) := by
    refine Disjoint.mono (inf_le_left.trans inf_le_left) inf_le_right ?_
    rw [← Module.End.eigenspace_zero]
    refine (Module.End.eigenspaces_iSupIndep (toEnd K L M h) 0).mono_right (iSup_le fun n ↦ ?_)
    exact le_iSup₂_of_le ((n + 1 : ℕ) : K) (Nat.cast_ne_zero.mpr n.succ_ne_zero) le_rfl
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, hdisj.eq_bot, finrank_bot, add_zero,
    ← t.ker_toEnd_e_eq_sup]

/-! ### The multiset of highest weights -/

variable (K M) in
/-- Only finitely many natural numbers are weights of `h` on the kernel of `e`. -/
private theorem finite_support_finrank_ker_toEnd_e_inf_eigenspace (h e : L) :
    (Function.support fun n : ℕ ↦ finrank K (LinearMap.ker (toEnd K L M e) ⊓
      (toEnd K L M h).eigenspace (n : K) : Submodule K M)).Finite := by
  refine ((toEnd K L M h).finite_hasEigenvalue.preimage
    (Nat.cast_injective (R := K)).injOn).subset fun n hn ↦ ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff]
  rintro h0
  simp [h0] at hn

variable (K M) in
/-- **The highest weights of a module over an `sl₂` triple.** The multiset of the weights of `h` on
the kernel of `e`: the multiplicity of `n : ℕ` is the dimension of the space of vectors `m` with
`⁅h, m⁆ = n • m` and `⁅e, m⁆ = 0`. -/
noncomputable def highestWeights (_t : IsSl2Triple h e f) : Multiset ℕ :=
  (Finsupp.ofSupportFinite _
    (finite_support_finrank_ker_toEnd_e_inf_eigenspace K M h e)).toMultiset

/-- The multiplicity of the highest weight `n` is the dimension of the weight-`n` part of the
kernel of `e`. -/
theorem count_highestWeights (t : IsSl2Triple h e f) (n : ℕ) :
    (t.highestWeights K M).count n = finrank K
      (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) : Submodule K M) := by
  rw [highestWeights, Finsupp.count_toMultiset, Finsupp.ofSupportFinite_coe]

/-- **The multiplicity of `n` as a highest weight is `dim M(n) - dim M(n + 2)`**, where `M(j)` is
the `j`-eigenspace of `h`. -/
theorem count_highestWeights_add_finrank_eigenspace (t : IsSl2Triple h e f) (n : ℕ) :
    (t.highestWeights K M).count n + finrank K ((toEnd K L M h).eigenspace ((n + 2 : ℕ) : K)) =
      finrank K ((toEnd K L M h).eigenspace (n : K)) := by
  rw [count_highestWeights, Nat.cast_add, Nat.cast_ofNat]
  refine t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two fun m hm ↦ ?_
  have : ((n + 2 : ℕ) : ℤ) = -m := by exact_mod_cast hm
  omega

/-- A natural number `n` is a highest weight of `M` exactly when `M` has a primitive vector of
weight `n`. -/
theorem mem_highestWeights_iff (t : IsSl2Triple h e f) {n : ℕ} :
    n ∈ t.highestWeights K M ↔ ∃ m : M, t.HasPrimitiveVectorWith m (n : K) := by
  rw [← Multiset.count_ne_zero, count_highestWeights, Submodule.finrank_eq_zero.ne,
    Submodule.ne_bot_iff]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Module.End.mem_eigenspace_iff, toEnd_apply_apply]
  exact exists_congr fun m ↦ ⟨fun ⟨⟨he, hh⟩, h0⟩ ↦ ⟨h0, hh, he⟩,
    fun hm ↦ ⟨⟨hm.lie_e, hm.lie_h⟩, hm.ne_zero⟩⟩

omit [CharZero K] [FiniteDimensional K M] in
/-- The neutral element preserves the kernel of the raising operator. -/
private theorem toEnd_h_mem_ker_toEnd_e (t : IsSl2Triple h e f) :
    ∀ m ∈ LinearMap.ker (toEnd K L M e), toEnd K L M h m ∈ LinearMap.ker (toEnd K L M e) := by
  intro m hm
  rw [LinearMap.mem_ker, toEnd_apply_apply] at hm ⊢
  rw [toEnd_apply_apply, leibniz_lie, hm, lie_zero, add_zero, ← lie_skew, t.lie_h_e_nsmul,
    neg_lie, nsmul_lie, hm, smul_zero, neg_zero]

/-- **The weights of every homogeneous basis are the highest weights.** If a basis of the kernel of
`e` consists of eigenvectors of `h` with eigenvalues `n i : ℕ`, then the multiset of the `n i` is
the multiset of highest weights. In particular it does not depend on the basis. -/
theorem map_univ_eq_highestWeights (t : IsSl2Triple h e f) {ι : Type*} [Fintype ι]
    (p : Basis ι K (LinearMap.ker (toEnd K L M e))) {n : ι → ℕ}
    (hp : ∀ i, ⁅h, (p i : M)⁆ = (n i : K) • (p i : M)) :
    Finset.univ.val.map n = t.highestWeights K M := by
  classical
  ext k
  rw [count_highestWeights, ← Module.End.finrank_eigenspace_restrict t.toEnd_h_mem_ker_toEnd_e,
    p.finrank_eigenspace_eq_card (a := fun i ↦ (n i : K)) fun i ↦ Subtype.ext <| by
      rw [LinearMap.coe_restrict_apply, toEnd_apply_apply, hp, Submodule.coe_smul],
    Multiset.count_map]
  simp [← Finset.filter_val, Fintype.card_subtype, eq_comm]

variable (K M) in
/-- **Homogeneous basis of the kernel of the raising operator.** The kernel of `e` has a basis of
eigenvectors of `h`, and their eigenvalues are natural numbers. -/
theorem exists_basis_ker_toEnd_e (t : IsSl2Triple h e f) :
    ∃ (p : Basis (Fin (finrank K (LinearMap.ker (toEnd K L M e)))) K
        (LinearMap.ker (toEnd K L M e)))
      (n : Fin (finrank K (LinearMap.ker (toEnd K L M e))) → ℕ),
      ∀ i, ⁅h, (p i : M)⁆ = (n i : K) • (p i : M) := by
  set V := LinearMap.ker (toEnd K L M e)
  let g : Module.End K V := (toEnd K L M h).restrict t.toEnd_h_mem_ker_toEnd_e
  have htop : ⨆ μ : K, g.eigenspace μ = ⊤ := by
    refine eq_top_iff.2 ((Submodule.map_le_map_iff_of_injective V.injective_subtype _ _).1 ?_)
    rw [Submodule.map_subtype_top, Submodule.map_iSup]
    refine t.ker_toEnd_e_eq_iSup_inf_eigenspace.le.trans (iSup_le fun n ↦ ?_)
    rw [Submodule.inf_genEigenspace _ _ t.toEnd_h_mem_ker_toEnd_e]
    exact le_iSup (fun μ : K ↦ (g.eigenspace μ).map V.subtype) (n : K)
  obtain ⟨p, d, hp⟩ := Module.End.exists_basis_apply_eq_smul htop
  have hp' (i) : ⁅h, (p i : M)⁆ = d i • (p i : M) := by
    simpa only [g, LinearMap.coe_restrict_apply, toEnd_apply_apply, Submodule.coe_smul] using
      congrArg Subtype.val (hp i)
  have he (i) : ⁅e, (p i : M)⁆ = 0 := by
    simpa only [V, LinearMap.mem_ker, toEnd_apply_apply] using (p i).property
  have hd (i) : ∃ n : ℕ, d i = n :=
    HasPrimitiveVectorWith.exists_nat (t := t) ⟨by simpa using p.ne_zero i, hp' i, he i⟩
  choose n hn using hd
  exact ⟨p, n, fun i ↦ by rw [hp', hn]⟩

/-- There are `dim ker e` highest weights, counted with multiplicity. -/
@[simp]
theorem card_highestWeights (t : IsSl2Triple h e f) :
    (t.highestWeights K M).card = finrank K (LinearMap.ker (toEnd K L M e)) := by
  obtain ⟨p, n, hp⟩ := t.exists_basis_ker_toEnd_e K M
  rw [← t.map_univ_eq_highestWeights p hp, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin]

/-- **The dimension of `M` from its highest weights**: `dim M = ∑ (n + 1)` over the highest weights
`n` of `M`, a highest weight `n` accounting for the weights `n, n - 2, …, -n`. -/
theorem sum_map_add_one_highestWeights (t : IsSl2Triple h e f) :
    ((t.highestWeights K M).map (· + 1)).sum = finrank K M := by
  classical
  let d (j : ℤ) : ℤ := finrank K ((toEnd K L M h).eigenspace (j : K))
  let c (n : ℕ) : ℤ := (t.highestWeights K M).count n
  have hc (n : ℕ) : c n = d n - d (n + 2) := by
    have := t.count_highestWeights_add_finrank_eigenspace (K := K) (M := M) n
    rw [Nat.cast_add, Nat.cast_ofNat] at this
    simp only [c, d, eq_sub_iff_add_eq]
    rw [Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
    exact_mod_cast this
  have hint := TauCeti.isInternal_eigenspace_toEnd_intCast (K := K) (M := M) t
  have hfin := Submodule.finite_ne_bot_of_iSupIndep hint.submodule_iSupIndep
  -- All weights lie in a bounded interval `[-N, N]`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → d j = 0 := by
    obtain ⟨N, hN⟩ := (hfin.image Int.natAbs).bddAbove
    refine ⟨N, fun j hj ↦ by_contra fun hne ↦ hj.not_ge (hN ⟨j, fun h0 ↦ hne ?_, rfl⟩)⟩
    simp only [d]
    rw [h0, finrank_bot, Nat.cast_zero]
  have hdim : (finrank K M : ℤ) = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, d j := by
    rw [← TauCeti.finsum_finrank_eq_finrank_of_isInternal hint,
      finsum_eq_sum_of_support_subset (s := Finset.Icc (-(N : ℤ)) N), Nat.cast_sum]
    refine fun j hj ↦ by_contra fun hjN ↦ hj (Nat.cast_injective (R := ℤ) (hN j ?_))
    rw [Finset.coe_Icc, Set.mem_Icc] at hjN
    omega
  have heven : d.Even := fun j ↦ by
    simp only [d]
    rw [Int.cast_neg, ← TauCeti.finrank_eigenspace_toEnd_neg t]
  have hsum : ((((t.highestWeights K M).map (· + 1)).sum : ℕ) : ℤ) =
      ∑ n ∈ Finset.range (N + 1), c n * (n + 1) := by
    rw [Finset.sum_multiset_map_count, Finset.sum_subset (s₂ := Finset.range (N + 1))]
    · simp [c]
    · intro n hn
      by_contra hnN
      rw [Finset.mem_range] at hnN
      have := hc n
      rw [hN _ (by omega), hN _ (by omega), sub_zero, Nat.cast_eq_zero] at this
      exact Multiset.count_ne_zero.2 (Multiset.mem_toFinset.1 hn) this
    · intro n _ hn
      rw [Multiset.count_eq_zero.2 (by simpa using hn), zero_smul]
  have hparts := Finset.sum_range_add_one_nsmul_sub_add_two (fun n : ℕ ↦ d n) (N + 1)
  rw [hN (N + 1 : ℕ) (by omega), hN (N + 1 + 1 : ℕ) (by omega), add_zero, add_zero, smul_zero,
    sub_zero, Nat.cast_zero] at hparts
  rw [← Nat.cast_inj (R := ℤ), hsum, hdim, Finset.sum_Icc_of_even_eq_range heven, ← hparts]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [hc, mul_comm]

/-! ### The adjoint action -/

variable [FiniteDimensional K L]

variable (K) in
/-- **Homogeneous basis of the kernel of `ad f`.** The kernel of `ad f` has a basis of
eigenvectors of `ad h` with eigenvalues `-nᵢ` for natural numbers `nᵢ`, and
`∑ᵢ (nᵢ + 1) = dim L`. -/
theorem exists_basis_ker_ad_f (t : IsSl2Triple h e f) :
    ∃ (b : Basis (Fin (finrank K (LinearMap.ker (ad K L f)))) K (LinearMap.ker (ad K L f)))
      (n : Fin (finrank K (LinearMap.ker (ad K L f))) → ℕ),
      (∀ i, ⁅h, (b i : L)⁆ = -(n i : K) • (b i : L)) ∧ ∑ i, (n i + 1) = finrank K L := by
  have hbasis := t.symm.exists_basis_ker_toEnd_e K L
  have hw := t.symm.map_univ_eq_highestWeights (K := K) (M := L)
    (ι := Fin (finrank K (LinearMap.ker (LieModule.toEnd K L L f))))
  rw [← ad_eq_toEnd] at hbasis hw
  obtain ⟨b, n, hb⟩ := hbasis
  refine ⟨b, n, fun i ↦ ?_, ?_⟩
  · rw [neg_smul, ← hb i, neg_lie, neg_neg]
  · have h := t.symm.sum_map_add_one_highestWeights (K := K) (M := L)
    rwa [← hw b hb, Multiset.map_map, Finset.sum_map_val] at h

/-- **The rank of `ad e`.** For an `sl₂` triple `(h, e, f)` in a finite-dimensional Lie algebra
`𝔤` over a field of characteristic zero, the range `[𝔤, e]` of `ad e` has dimension
`dim 𝔤 - dim 𝔤(0) - dim 𝔤(1)`, where `𝔤(j)` is the `j`-eigenspace of `ad h`. When `𝔤` is the Lie
algebra of a connected reductive algebraic group `G`, this range is the tangent space at `e` to the
orbit `G • e`, so the formula computes the dimension of that orbit; that interpretation is not
formalized here. -/
theorem finrank_range_ad_e_add_finrank_eigenspace_zero_add_finrank_eigenspace_one
    (t : IsSl2Triple h e f) :
    finrank K (LinearMap.range (ad K L e)) + finrank K ((ad K L h).eigenspace 0) +
        finrank K ((ad K L h).eigenspace 1) = finrank K L := by
  -- `ad K L` is by definition the action `toEnd K L L` of `L` on itself.
  have hker : finrank K (LinearMap.ker (ad K L e)) =
      finrank K ((ad K L h).eigenspace 0) + finrank K ((ad K L h).eigenspace 1) :=
    t.finrank_ker_toEnd_e_eq_finrank_eigenspace_zero_add_finrank_eigenspace_one (M := L)
  rw [add_assoc, ← hker]
  exact LinearMap.finrank_range_add_finrank_ker _

end Field

end IsSl2Triple
