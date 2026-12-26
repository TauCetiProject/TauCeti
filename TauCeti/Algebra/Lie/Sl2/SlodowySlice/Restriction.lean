/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.SlodowySlice.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.AffineRestriction
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Lie.Sl2.Centralizer
import TauCeti.Algebra.Lie.Sl2.SlodowySlice.Invariant
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Transversal

/-!
# Restriction of invariant polynomial functions to a Slodowy slice

Let `(h, e, f)` be an `sl₂` triple in a finite-dimensional Lie algebra `L` over a field `K` of
characteristic zero, and let `S = e + ker (ad f)` be its Slodowy slice, parametrized by
`V = ker (ad f)`. Restricting the invariant polynomial functions `S(L*)^L` on `L` to the slice is an
algebra map to `S(V*)`, the coordinate form of the restriction of the adjoint quotient to `S`. This
file proves two of its properties that hold for every triple.

* It is injective (`IsSl2Triple.restrictAffine_injOn_lieInvariants`), since the slice is transversal
  to the adjoint orbits at each of its points (`IsSl2Triple.codisjoint_range_ad_ker_ad_f`).
* It is graded up to doubling the degree. The space `V` has a basis of eigenvectors of `ad h` with
  eigenvalues `-nᵢ`, `nᵢ : ℕ` (`IsSl2Triple.exists_basis_ker_ad_f`). Give the corresponding
  coordinate the weight `nᵢ + 2`, the weight of the contracting action of the slice. Then an
  invariant that is homogeneous of degree `d` restricts to a polynomial in the coordinates that is
  weighted homogeneous of weight `2 * d`
  (`IsSl2Triple.isWeightedHomogeneous_equivMvPolynomial_restrictAffine`), and conversely an
  invariant whose restriction is weighted homogeneous is homogeneous
  (`IsSl2Triple.exists_mem_homogeneousSubmodule_of_isWeightedHomogeneous`).

For a triple with `e` regular the restriction is an isomorphism, which is proved in
`TauCeti.Algebra.Lie.Sl2.SlodowySlice.Regular`.

## Main results

* `IsSl2Triple.restrictAffine_injOn_lieInvariants`: invariants are determined on the slice.
* `IsSl2Triple.exists_basis_ker_ad_f`: a basis of `ker (ad f)` of eigenvectors of `ad h`.
* `IsSl2Triple.isWeightedHomogeneous_equivMvPolynomial_restrictAffine` and
  `IsSl2Triple.equivMvPolynomial_restrictAffine_decompose`: the restriction is graded.
* `IsSl2Triple.exists_mem_homogeneousSubmodule_of_isWeightedHomogeneous`: an invariant with
  weighted homogeneous restriction is homogeneous.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. **85** (1963),
  327–404.
* P. Slodowy, *Simple Singularities and Simple Algebraic Groups*, Lecture Notes in Mathematics
  815, Springer, 1980, §7.4.
-/

public section

open LieAlgebra Module _root_.SymmetricAlgebra TauCeti TauCeti.SymmetricAlgebra

namespace IsSl2Triple

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {h e f : L}

/-- **Invariant polynomial functions are determined on the Slodowy slice** `e + ker (ad f)` of any
`sl₂` triple. -/
theorem restrictAffine_injOn_lieInvariants (t : IsSl2Triple h e f) :
    Set.InjOn (restrictAffine e (LinearMap.ker (ad K L f))) (lieInvariants K L (Dual K L)) := by
  refine TauCeti.SymmetricAlgebra.restrictAffine_injOn_lieInvariants fun v hv u ↦ ?_
  have hx : e + v ∈ slodowySlice K e f := by simpa using hv
  obtain ⟨_, ⟨y, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1
    ((t.codisjoint_range_ad_ker_ad_f hx).eq_top.symm ▸ Submodule.mem_top : u ∈ _)
  exact ⟨-y, by rwa [ad_apply, neg_lie, lie_skew, add_sub_cancel_left]⟩

variable (K) in
/-- **Homogeneous basis of the direction of the slice.** The kernel of `ad f` has a basis of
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

/-- **The restriction to the slice is graded.** Let `b` be a basis of `ker (ad f)` of eigenvectors
of `ad h`, with eigenvalues `-nᵢ`. If `p` is homogeneous of degree `d` and killed by the coadjoint
action of `h`, for example a homogeneous invariant, then its restriction to `e + ker (ad f)`, as a
polynomial in the coordinates of `b`, is weighted homogeneous of weight `2 * d` for the weights
`nᵢ + 2`. -/
theorem isWeightedHomogeneous_equivMvPolynomial_restrictAffine (t : IsSl2Triple h e f)
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι K (LinearMap.ker (ad K L f))) {n : ι → ℕ}
    (hb : ∀ i, ⁅h, (b i : L)⁆ = -(n i : K) • (b i : L)) {d : ℕ}
    {p : _root_.SymmetricAlgebra K (Dual K L)} (hp : p ∈ homogeneousSubmodule K (Dual K L) d)
    (hph : lieModuleDerivation K L (Dual K L) h p = 0) :
    (equivMvPolynomial b.dualBasis
      (restrictAffine e (LinearMap.ker (ad K L f)) p)).IsWeightedHomogeneous
        (fun i ↦ n i + 2) (2 * d) := by
  have := Fintype.ofFinite ι
  have heval (x : ι → K) : MvPolynomial.eval x (equivMvPolynomial b.dualBasis
      (restrictAffine e (LinearMap.ker (ad K L f)) p)) =
        lift (Dual.eval K L (e + ∑ i, x i • (b i : L))) p := by
    have h := b.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis (b.equivFun.symm x)
      (restrictAffine e (LinearMap.ker (ad K L f)) p)
    rw [LinearEquiv.apply_symm_apply, lift_eval_restrictAffine, b.equivFun_symm_apply] at h
    simpa using h.symm
  refine MvPolynomial.isWeightedHomogeneous_of_aeval_C_pow_mul_X_eq (t := (2 : K))
    (fun a b hab ↦ Nat.pow_right_injective le_rfl <|
      Nat.cast_injective (R := K) (by simpa using hab))
    (MvPolynomial.funext fun x ↦ ?_)
  -- The point of the slice with coordinates `x`, written as a sum of `ad h`-weight vectors.
  let v : ℕ →₀ L := ∑ i, Finsupp.single (n i) (x i • (b i : L))
  have hv (k : ℕ) : v k ∈ (ad K L h).eigenspace (-(k : K)) := by
    rw [sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs with hk
    · rw [Module.End.mem_eigenspace_iff, map_smul, ad_apply, hb, hk, smul_comm]
    · exact Submodule.zero_mem _
  have hsum (g : ℕ → K) : v.sum (fun k w ↦ g k • w) = ∑ i, (g (n i) * x i) • (b i : L) := by
    rw [← Finsupp.sum_finsetSum_index (by simp) (by simp)]
    simp [mul_smul]
  have h := t.lift_eval_add_sum_pow_smul hv hp hph 2
  have h1 := hsum fun _ ↦ 1
  simp only [one_smul, one_mul] at h1
  rw [hsum, h1, ← heval, ← heval] at h
  rw [map_mul, MvPolynomial.eval_C, ← h, ← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval,
    MvPolynomial.comp_aeval_apply]
  simp

/-- **The restriction to the slice respects homogeneous components**: for `p` killed by the
coadjoint action of `h`, the component of `p` of degree `d` restricts to the component of weight
`2 * d` of the restriction of `p`, for the weights `nᵢ + 2` of the coordinates. -/
theorem equivMvPolynomial_restrictAffine_decompose (t : IsSl2Triple h e f)
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι K (LinearMap.ker (ad K L f))) {n : ι → ℕ}
    (hb : ∀ i, ⁅h, (b i : L)⁆ = -(n i : K) • (b i : L)) {p : _root_.SymmetricAlgebra K (Dual K L)}
    (hph : lieModuleDerivation K L (Dual K L) h p = 0) (d : ℕ) :
    equivMvPolynomial b.dualBasis (restrictAffine e (LinearMap.ker (ad K L f))
        (DirectSum.decompose (homogeneousSubmodule K (Dual K L)) p d)) =
      MvPolynomial.weightedHomogeneousComponent (fun i ↦ n i + 2) (2 * d)
        (equivMvPolynomial b.dualBasis (restrictAffine e (LinearMap.ker (ad K L f)) p)) := by
  classical
  have hm (m : ℕ) := t.isWeightedHomogeneous_equivMvPolynomial_restrictAffine b hb
    (SetLike.coe_mem (DirectSum.decompose (homogeneousSubmodule K (Dual K L)) p m))
    (by rw [lieModuleDerivation_decompose, hph]; simp)
  conv_rhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule K (Dual K L)) p]
  simp only [map_sum]
  rw [Finset.sum_eq_single d (fun m _ hmd ↦ (hm m).weightedHomogeneousComponent_ne _ (by omega))
    fun hd ↦ ?_, (hm d).weightedHomogeneousComponent_same]
  rw [DFinsupp.notMem_support_iff.1 hd]
  simp

/-- **An invariant with weighted homogeneous restriction is homogeneous.** If the restriction of a
nonzero invariant `p` to the slice is weighted homogeneous of weight `N`, for the weights `nᵢ + 2`
of the coordinates, then `N = 2 * d` is even and `p` is homogeneous of degree `d`. -/
theorem exists_mem_homogeneousSubmodule_of_isWeightedHomogeneous (t : IsSl2Triple h e f)
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι K (LinearMap.ker (ad K L f))) {n : ι → ℕ}
    (hb : ∀ i, ⁅h, (b i : L)⁆ = -(n i : K) • (b i : L)) {p : _root_.SymmetricAlgebra K (Dual K L)}
    (hp : p ∈ lieInvariants K L (Dual K L)) (hp0 : p ≠ 0) {N : ℕ}
    (hN : (equivMvPolynomial b.dualBasis
      (restrictAffine e (LinearMap.ker (ad K L f)) p)).IsWeightedHomogeneous
        (fun i ↦ n i + 2) N) :
    ∃ d, 2 * d = N ∧ p ∈ homogeneousSubmodule K (Dual K L) d := by
  classical
  -- The component of degree `d` restricts to that of weight `2 * d`, so it vanishes unless
  -- `2 * d = N`.
  have hzero (d : ℕ) (hd : 2 * d ≠ N) :
      (DirectSum.decompose (homogeneousSubmodule K (Dual K L)) p d :
        _root_.SymmetricAlgebra K (Dual K L)) = 0 := by
    refine t.restrictAffine_injOn_lieInvariants (decompose_mem_lieInvariants hp d) (zero_mem _) ?_
    rw [map_zero, ← EmbeddingLike.map_eq_zero_iff (f := equivMvPolynomial b.dualBasis),
      t.equivMvPolynomial_restrictAffine_decompose b hb (mem_lieInvariants.1 hp h),
      hN.weightedHomogeneousComponent_ne _ hd]
  have hsum := DirectSum.sum_support_decompose (homogeneousSubmodule K (Dual K L)) p
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne hp0)
  have hdN : 2 * d = N := not_imp_comm.1 (hzero d) hd
  refine ⟨d, hdN, ?_⟩
  rw [← hsum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rcases eq_or_ne m d with rfl | hmd
  · exact SetLike.coe_mem _
  · rw [hzero m (by omega)]
    exact Submodule.zero_mem _

end IsSl2Triple
