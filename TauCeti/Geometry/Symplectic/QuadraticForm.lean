/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Finrank
public import TauCeti.LinearAlgebra.TotallyReal.QuadraticForm
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Compact
import TauCeti.Analysis.Normed.Module.QuadraticMap

/-!
# Bounds on the negative index of a quadratic form by half the dimension

This file bounds the negative index of inertia of a real quadratic form by half the dimension of the
space, from an almost complex structure or from an endomorphism contracting a nondegenerate bilinear
form.

Let `Q` be a real quadratic form and `J` an almost complex structure. If
`Q(v) + Q(Jv)` is positive for every nonzero `v`, then every subspace on which `Q` is nonpositive
is totally real. It therefore has dimension at most the complex dimension determined by
`J`. Applying this to the maximal negative-definite subspace provided by Mathlib's
`QuadraticForm.exists_finrank_eq_sigNeg_and_negDef` bounds the negative index of inertia of `Q`.

This is the linear-algebraic index estimate behind the Morse-theoretic consequence of strict Levi
positivity. No compatibility between `J` and an inner product is required. The totally-real
criterion and the half-dimension bounds for an arbitrary linear endomorphism are in
`TauCeti.LinearAlgebra.TotallyReal.QuadraticForm`.

The second bound uses a nondegenerate bilinear form `B` instead of `J`. Let `L` be an endomorphism
which multiplies `B` by a constant `c` with `|c| < 1` and does not increase `Q`. Then the negative
index of `Q` is at most half the dimension: the powers of `L` stay injective on a maximal
negative-definite subspace `N` and make `B` arbitrarily small on orthonormal bases of the images
`L ^ j N`, so by compactness of the set of orthonormal tuples `B` vanishes on some subspace of
dimension `dim N`. When `B` is a symplectic form, `Q` the Hessian of a function at a zero of a
Liouville field, and `L` the derivative of the backward Liouville flow there, this bounds the
Morse index of the function. The usual proof instead decomposes the space into generalized
eigenspaces of the linearized field.

## Main declarations

* `QuadraticForm.finrank_le_complexFinrank_of_add_comp_posDef`: every such nonpositive subspace has
  at most the complex dimension of the ambient space.
* `QuadraticForm.sigNeg_le_complexFinrank_of_add_comp_posDef`: the negative index of inertia has
  the same bound.
* `QuadraticForm.two_mul_sigNeg_le_finrank_of_apply_apply_eq_mul`: the negative index of inertia of
  `Q` is at most half the dimension when an endomorphism contracts a nondegenerate bilinear form
  and does not increase `Q`.

## References

* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Chapter 11 (the index bound at the zeros of a Liouville field).
* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Section 7.
* R. Hain, *Notes on the Morse theory of complex manifolds*, Section 2.
-/

public section

open Filter Module Topology

namespace QuadraticForm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (Q : QuadraticForm ℝ E)
variable {W : Submodule ℝ E}

section FiniteDimensional

variable [FiniteDimensional ℝ E] (J : TauCeti.AlmostComplexStructure E)

/-- Every subspace on which `Q` is nonpositive has dimension at most the complex dimension defined
by `J` when `Q(v) + Q(Jv)` is positive away from zero. -/
theorem finrank_le_complexFinrank_of_add_comp_posDef
    (hQJ : (Q + Q.comp J.toLinearMap).PosDef)
    (hW : ∀ v ∈ W, Q v ≤ 0) :
    finrank ℝ W ≤ J.complexFinrank := by
  have hdim := Q.two_mul_finrank_le_of_add_comp_posDef J.toLinearMap hQJ hW
  rw [J.finrank_real_eq_two_mul_complexFinrank] at hdim
  omega

omit [FiniteDimensional ℝ E] in
/-- If `Q(v) + Q(Jv)` is positive for every nonzero `v`, then the negative index of inertia of
`Q` is at most the complex dimension defined by `J`. -/
theorem sigNeg_le_complexFinrank_of_add_comp_posDef
    (hQJ : (Q + Q.comp J.toLinearMap).PosDef) :
    sigNeg Q ≤ J.complexFinrank := by
  have hdim := Q.two_mul_sigNeg_le_finrank_of_add_comp_posDef J.toLinearMap hQJ
  rw [J.finrank_real_eq_two_mul_complexFinrank] at hdim
  omega

end FiniteDimensional

/-- If `Q` is negative definite on `N`, the vectors of `N` at which `Q` is at least its value at
some unit vector are uniformly bounded. -/
private theorem exists_forall_norm_sq_le_of_negDef {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {Q : QuadraticForm ℝ W} {N : Submodule ℝ W}
    (hN : ((-Q).restrict N).PosDef) :
    ∃ R : ℝ, ∀ v ∈ N, ∀ w, ‖w‖ = 1 → Q w ≤ Q v → ‖v‖ ^ 2 ≤ R := by
  have : IsModuleTopology ℝ W := isModuleTopologyOfFiniteDimensional
  obtain ⟨a, ha, haN⟩ := hN.anisotropic.exists_pos_mul_norm_sq_le (QuadraticMap.continuous _)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : W) 1).bddAbove_image Q.continuous.neg.continuousOn
  refine ⟨C / a, fun v hv w hw hwv ↦ ?_⟩
  have h := haN ⟨v, hv⟩
  rw [Real.norm_of_nonneg (hN.nonneg _)] at h
  rw [le_div_iff₀' ha]
  exact h.trans ((neg_le_neg hwv).trans (hC ⟨w, by simpa using hw, rfl⟩))

/-- `QuadraticForm.two_mul_sigNeg_le_finrank_of_apply_apply_eq_mul` on an inner product space. -/
private theorem two_mul_sigNeg_le_finrank_of_innerProductSpace {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ W)
    {B : LinearMap.BilinForm ℝ W} (hB : B.Nondegenerate) {L : Module.End ℝ W} {c : ℝ}
    (hc : |c| < 1) (hL : ∀ v w, B (L v) (L w) = c * B v w) (hQL : ∀ v, Q (L v) ≤ Q v) :
    2 * sigNeg Q ≤ finrank ℝ W := by
  obtain ⟨N, hN, hQN⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  have hiter (j : ℕ) : (∀ v w, B ((L ^ j) v) ((L ^ j) w) = c ^ j * B v w) ∧
      ∀ v, Q ((L ^ j) v) ≤ Q v := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [pow_succ', mul_apply_eq_comp]
      exact ⟨fun v w ↦ by rw [hL, ih.1, mul_assoc], fun v ↦ (hQL _).trans (ih.2 v)⟩
  have hinj (j : ℕ) : Function.Injective ((L ^ j) ∘ₗ N.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun h0 ↦ ?_
    have h1 : Q ((L ^ j) v) ≤ Q v := (hiter j).2 v
    have h2 : 0 < -Q v := by simpa using hQN v h0
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at hv
    rw [hv, QuadraticMap.map_zero] at h1
    linarith
  obtain ⟨R, hR⟩ := exists_forall_norm_sq_le_of_negDef hQN
  set D := ‖B.toContinuousBilinearMap‖ * R with hD
  rw [← Fintype.card_fin (sigNeg Q)]
  refine hB.two_mul_card_le_finrank_of_forall_exists_orthonormal fun ε hε ↦ ?_
  have hlim : Tendsto (fun j ↦ |c| ^ j * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg c) hc).mul_const D
  obtain ⟨j, hj⟩ := (hlim.eventually_le_const hε).exists
  -- An orthonormal basis of `L ^ j N`, and preimages in `N` of its elements.
  let b := (stdOrthonormalBasis ℝ ((L ^ j) ∘ₗ N.subtype).range).reindex
    (finCongr ((LinearMap.finrank_range_of_inj (hinj j)).trans hN))
  choose v hv using fun i ↦ (b i).property
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hv
  have hvR (i) : ‖(v i : W)‖ ^ 2 ≤ R :=
    hR _ (v i).property _ (by rw [hv]; exact b.norm_eq_one i) ((hiter j).2 _)
  refine ⟨fun i ↦ b i, b.orthonormal.comp_linearIsometry (Submodule.subtypeₗᵢ _), fun i i' ↦ ?_⟩
  calc |B (b i) (b i')| = |c| ^ j * |B (v i) (v i')| := by
        rw [← hv, ← hv, (hiter j).1, abs_mul, abs_pow]
    _ ≤ |c| ^ j * (‖B.toContinuousBilinearMap‖ * ‖(v i : W)‖ * ‖(v i' : W)‖) := by
        gcongr
        exact B.toContinuousBilinearMap.le_opNorm₂ (v i : W) (v i')
    _ ≤ |c| ^ j * D := by
        rw [hD, mul_assoc]
        gcongr
        nlinarith [sq_nonneg (‖(v i : W)‖ - ‖(v i' : W)‖), hvR i, hvR i']
    _ ≤ ε := hj

/-- **The negative index of a quadratic form not increased by an endomorphism contracting a
nondegenerate bilinear form is at most half the dimension.** Let `B` be a nondegenerate bilinear
form and `L` an endomorphism with `B (L v) (L w) = c * B v w`, `|c| < 1`. If `Q (L v) ≤ Q v` for
every `v`, then the negative index of inertia of `Q` is at most half the dimension. In infinite
dimension both sides are zero. -/
theorem two_mul_sigNeg_le_finrank_of_apply_apply_eq_mul {B : LinearMap.BilinForm ℝ E}
    (hB : B.Nondegenerate) {L : Module.End ℝ E} {c : ℝ} (hc : |c| < 1)
    (hL : ∀ v w, B (L v) (L w) = c * B v w) (hQL : ∀ v, Q (L v) ≤ Q v) :
    2 * sigNeg Q ≤ finrank ℝ E := by
  by_cases hE : Module.Finite ℝ E
  swap
  · have h : sigNeg Q ≤ finrank ℝ E := sigPos_neg (Q := Q) ▸ sigPos_le_finrank (-Q)
    rw [Module.finrank_of_not_finite hE] at h ⊢
    omega
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin.symm
  have h := two_mul_sigNeg_le_finrank_of_innerProductSpace (Q.comp e.symm.toLinearMap)
    ((LinearMap.BilinForm.nondegenerate_congr_iff e).2 hB) (L := e.conj L) hc (by simp [hL])
    (by simp [hQL])
  rwa [QuadraticMap.Equivalent.sigNeg_eq (Q' := Q) ⟨⟨e.symm, fun _ ↦ by simp⟩⟩,
    finrank_euclideanSpace_fin] at h

end QuadraticForm
