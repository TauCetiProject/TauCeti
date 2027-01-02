/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform derivative bounds for positive matrix powers

Let `A` be a `C^m` field of matrices with a positive Loewner lower bound `c • 1 ≤ A x`, whose
values and derivatives of order at most `m` are bounded by `C`. Then the values and the derivatives
of order at most `m` of each real power `x ↦ A x ^ s` are bounded by a constant which depends only
on the index type, the scalars, `c`, `C`, `s` and `m`: the same constant serves every such field, on
every normed space. This gives uniform derivative bounds on the square root and the inverse square
root used to normalize the positive time coefficient of a symmetric hyperbolic system.

The constant is a bound for the derivatives of `Q ↦ ((Q + Qᴴ) / 2) ^ s` on the compact set of
matrices `Q` with `c • 1 ≤ Q` and `‖Q‖ ≤ C`, combined with the bounds on the derivatives of `A` by
the chain rule. This map is smooth on a neighbourhood of the compact set in the space of all
matrices, and it agrees with `Q ↦ Q ^ s` on Hermitian matrices. The dependence on the lower bound
`c` cannot be dropped: `√(sin² x + ε)` has second derivative `ε ^ (-1 / 2)` at `0`.

## Main results

* `TauCeti.exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm` and
  `TauCeti.exists_bound_iteratedFDeriv_rpow_comp`: uniform bounds on the values and derivatives
  of a real power of a matrix field with a positive Loewner lower bound, with matrices in the
  Euclidean operator norm and in the entrywise norm;
* `TauCeti.exists_bound_iteratedFDeriv_sqrt_comp_l2_opNorm` and
  `TauCeti.exists_bound_iteratedFDeriv_sqrt_comp`: the same bounds for its square root and
  inverse square root.
-/

public section

open Function Matrix Set
open scoped ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator

universe w

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {𝕜 : Type*} [RCLike 𝕜]
attribute [local instance] Matrix.l2OpNormedAlgebraReal
private abbrev Mat (ι 𝕜 : Type*) := Matrix ι ι 𝕜

private noncomputable def rootBoundSet (c C : ℝ) : Set (Mat ι 𝕜) :=
  Metric.closedBall 0 C ∩ {Q | c • (1 : Mat ι 𝕜) ≤ Q}

private theorem isCompact_rootBoundSet (c C : ℝ) :
    IsCompact (rootBoundSet (ι := ι) (𝕜 := 𝕜) c C) :=
  (isCompact_closedBall 0 C).inter_right (isClosed_le continuous_const continuous_id)

omit [Fintype ι] in
/-- A matrix with a positive Loewner lower bound `c • 1 ≤ Q` is positive definite. -/
private theorem posDef_of_smul_one_le {c : ℝ} {Q : Mat ι 𝕜} (hc : 0 < c)
    (hQ : c • (1 : Mat ι 𝕜) ≤ Q) : Q.PosDef :=
  (Matrix.PosDef.one.smul hc).of_le hQ

/-- Uniform bounds for all real powers of a matrix field, read through a map `φ` out of the
matrices, give uniform bounds for its square root and inverse square root, the powers `±(1 / 2)`. -/
private theorem exists_bound_iteratedFDeriv_sqrt_of_rpow {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : Matrix ι ι 𝕜 → F) {c C : ℝ} (hc : 0 < c) {m : ℕ}
    (h : ∀ s : ℝ, ∃ C' : ℝ, ∀ {X : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {A : X → Matrix ι ι 𝕜}, ContDiff ℝ m (fun x ↦ φ (A x)) →
      (∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x) →
      (∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ φ (A y)) x‖ ≤ C) →
      ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ φ (A y ^ s)) x‖ ≤ C') :
    ∃ C' : ℝ, ∀ {X : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Matrix ι ι 𝕜},
      ContDiff ℝ m (fun x ↦ φ (A x)) → (∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x) →
      (∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ φ (A y)) x‖ ≤ C) →
      ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ φ (CFC.sqrt (A y))) x‖ ≤ C' ∧
        ‖iteratedFDeriv ℝ i (fun y ↦ φ ((CFC.sqrt (A y))⁻¹)) x‖ ≤ C' := by
  obtain ⟨B, hB⟩ := h (1 / 2)
  obtain ⟨D, hD⟩ := h (-(1 / 2))
  refine ⟨max B D, fun {X} _ _ {A} hA hlower hC i hi x ↦ ⟨?_, ?_⟩⟩
  · simpa only [CFC.sqrt_eq_rpow] using (hB hA hlower hC i hi x).trans (le_max_left B D)
  · simpa only [(posDef_of_smul_one_le hc (hlower _)).rpow_neg_one_half_eq_inv_sqrt] using
      (hD hA hlower hC i hi x).trans (le_max_right B D)

variable (ι 𝕜)

/-- **Uniform derivative bounds for real powers of a positive matrix field.** For `0 < c`, `C`,
`s` and `m` there is one constant `C'` such that, for every `C^m` matrix field `A` on a normed
space with Loewner lower bound `c • 1 ≤ A x` whose values and derivatives of every order `i ≤ m`
(order `0` included) are bounded by `C`, the values and derivatives up to order `m` of
`x ↦ A x ^ s` are bounded by `C'`. Matrix values carry the Euclidean operator norm, and the
iterated derivatives the induced operator norm of multilinear maps from `X` to these matrices. -/
theorem exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm {c : ℝ} (hc : 0 < c) (C s : ℝ) (m : ℕ) :
    ∃ C' : ℝ, ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Matrix ι ι 𝕜},
      ContDiff ℝ m A → (∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x) →
      (∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ C) →
      ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ A y ^ s) x‖ ≤ C' := by
  -- `P` is the Hermitian part in the ambient matrices. The power `g` of `P` is smooth on the
  -- open set `U` where `P` is positive definite, and agrees with `Q ^ s` on Hermitian `Q`.
  let P : Mat ι 𝕜 →L[ℝ] Mat ι 𝕜 :=
    (selfAdjoint.submodule ℝ (Mat ι 𝕜)).subtypeL ∘L selfAdjointPartL ℝ (Mat ι 𝕜)
  have hPapply (Q : Mat ι 𝕜) : P Q = (selfAdjointPartL ℝ (Mat ι 𝕜) Q : Mat ι 𝕜) :=
    Submodule.subtypeL_apply _ _
  have hPherm {Q : Mat ι 𝕜} (hQ : Q.IsHermitian) : P Q = Q := by
    rw [hPapply, selfAdjointPartL_apply_coe, (isHermitian_iff_isSelfAdjoint.mp hQ).star_eq,
      invOf_two_smul_add_invOf_two_smul]
  let U : Set (Mat ι 𝕜) :=
    selfAdjointPartL ℝ (Mat ι 𝕜) ⁻¹' {Q : selfAdjoint (Mat ι 𝕜) | (Q : Mat ι 𝕜).PosDef}
  have hmemU {Q : Mat ι 𝕜} : Q ∈ U ↔ (P Q).PosDef := by
    rw [Set.mem_preimage, Set.mem_ofPred_eq, hPapply]
  let g : Mat ι 𝕜 → Mat ι 𝕜 := fun Q ↦ P Q ^ s
  have hU : IsOpen U :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage (selfAdjointPartL ℝ (Mat ι 𝕜)).continuous
  have hg : ContDiffOn ℝ m g U :=
    ((Matrix.contDiffOn_rpow s (𝕜 := 𝕜) (n := ι)).restrict_scalars ℝ).comp P.contDiff.contDiffOn
      fun _ hQ ↦ by rw [Set.mem_ofPred_eq, ← hmemU]; exact hQ
  have hKU : rootBoundSet (ι := ι) (𝕜 := 𝕜) c C ⊆ U := fun Q hQ ↦ by
    have hp := posDef_of_smul_one_le hc hQ.2
    rwa [hmemU, hPherm hp.isHermitian]
  -- The bound for `g` on the compact set `rootBoundSet c C ⊆ U` depends on no field.
  obtain ⟨C', hC'⟩ :=
    (isCompact_rootBoundSet c C).exists_bound_iteratedFDeriv_comp hU hKU hg C
  refine ⟨C', fun {X} _ _ {A} hA hlower hC i hi x ↦ ?_⟩
  have hfg : g ∘ A = fun y ↦ A y ^ s :=
    funext fun y ↦ congrArg (fun Q : Mat ι 𝕜 ↦ Q ^ s)
      (hPherm (posDef_of_smul_one_le hc (hlower y)).isHermitian)
  have hAK : A x ∈ rootBoundSet c C := by
    refine ⟨?_, hlower x⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := A)]
    exact hC 0 (Nat.zero_le _) x
  exact hfg ▸ hC' hAK hA.contDiffAt (fun j _ hj ↦ hC j hj x) i hi

/-- **Uniform derivative bounds for the square root and the inverse square root of a positive
matrix field.** For `0 < c`, `C` and `m` there is one constant `C'` such that, for every `C^m`
matrix field `A` on a normed space with Loewner lower bound `c • 1 ≤ A x` whose values and
derivatives of every order `i ≤ m` (order `0` included) are bounded by `C`, the values and
derivatives up to order `m` of `x ↦ CFC.sqrt (A x)` and of `x ↦ (CFC.sqrt (A x))⁻¹` are bounded by
`C'`. Matrix values carry the Euclidean operator norm, and the iterated derivatives the induced
operator norm of multilinear maps from `X` to these matrices. -/
theorem exists_bound_iteratedFDeriv_sqrt_comp_l2_opNorm {c : ℝ} (hc : 0 < c) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Matrix ι ι 𝕜},
      ContDiff ℝ m A → (∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x) →
      (∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ C) →
      ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ CFC.sqrt (A y)) x‖ ≤ C' ∧
        ‖iteratedFDeriv ℝ i (fun y ↦ (CFC.sqrt (A y))⁻¹) x‖ ≤ C' :=
  exists_bound_iteratedFDeriv_sqrt_of_rpow (fun Q ↦ Q) hc fun s ↦
    exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm ι 𝕜 hc C s m

/-- The entrywise form of `TauCeti.exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm`: for `0 < c`,
`C`, `s` and `m` there is one constant `C'` such that, for every matrix field `A` with Loewner
lower bound `c • 1 ≤ A x` whose entries are `C^m` with values and derivatives of every order
`i ≤ m` (order `0` included) bounded by `C`, the entries of `x ↦ A x ^ s` have values and
derivatives up to order `m` bounded by `C'`. -/
theorem exists_bound_iteratedFDeriv_rpow_comp {c : ℝ} (hc : 0 < c) (C s : ℝ) (m : ℕ) :
    ∃ C' : ℝ, ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Matrix ι ι 𝕜},
      ContDiff ℝ m (fun x ↦ Matrix.of.symm (A x)) → (∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x) →
      (∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (A y)) x‖ ≤ C) →
      ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (A y ^ s)) x‖ ≤ C' := by
  -- Move the hypotheses to the operator norm along `Matrix.of`, and the bound on the power back
  -- along `Matrix.of.symm`; the norms of these two maps enter the constant.
  let e : Matrix ι ι 𝕜 ≃L[ℝ] (ι → ι → 𝕜) := (ofLinearEquiv ℝ).symm.toContinuousLinearEquiv
  have he : ⇑e = Matrix.of.symm := by
    simp only [e, LinearEquiv.coe_toContinuousLinearEquiv', coe_ofLinearEquiv_symm]
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm ι 𝕜 hc
    (‖(e.symm : (ι → ι → 𝕜) →L[ℝ] Matrix ι ι 𝕜)‖ * C) s m
  refine ⟨‖(e : Matrix ι ι 𝕜 →L[ℝ] (ι → ι → 𝕜))‖ * B, fun {X} _ _ {A} hA hlower hC ↦ ?_⟩
  have hA' : ContDiff ℝ m A := e.comp_contDiff_iff.mp (by rwa [he])
  have hC' :=
    (e.symm : (ι → ι → 𝕜) →L[ℝ] Matrix ι ι 𝕜).norm_iteratedFDeriv_comp_left_le_of_forall_le hA hC
  simp only [ContinuousLinearEquiv.coe_coe, ← he, Function.comp_def,
    ContinuousLinearEquiv.symm_apply_apply] at hC'
  have hs : ContDiff ℝ m (fun y ↦ A y ^ s) :=
    ((Matrix.contDiffOn_rpow s (𝕜 := 𝕜) (n := ι)).restrict_scalars ℝ).comp_contDiff hA'
      fun x ↦ posDef_of_smul_one_le hc (hlower x)
  simpa only [ContinuousLinearEquiv.coe_coe, he, Function.comp_def] using
    (e : Matrix ι ι 𝕜 →L[ℝ] (ι → ι → 𝕜)).norm_iteratedFDeriv_comp_left_le_of_forall_le hs
      (hB hA' hlower hC')

/-- The entrywise form of `TauCeti.exists_bound_iteratedFDeriv_sqrt_comp_l2_opNorm`: for `0 < c`,
`C` and `m` there is one constant `C'` such that, for every matrix field `A` with Loewner lower
bound `c • 1 ≤ A x` whose entries are `C^m` with values and derivatives of every order `i ≤ m`
(order `0` included) bounded by `C`, the entries of `x ↦ CFC.sqrt (A x)` and of
`x ↦ (CFC.sqrt (A x))⁻¹` have values and derivatives up to order `m` bounded by `C'`. -/
theorem exists_bound_iteratedFDeriv_sqrt_comp {c : ℝ} (hc : 0 < c) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Matrix ι ι 𝕜},
      ContDiff ℝ m (fun x ↦ Matrix.of.symm (A x)) → (∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x) →
      (∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (A y)) x‖ ≤ C) →
      ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (CFC.sqrt (A y))) x‖ ≤ C' ∧
        ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm ((CFC.sqrt (A y))⁻¹)) x‖ ≤ C' :=
  exists_bound_iteratedFDeriv_sqrt_of_rpow Matrix.of.symm hc fun s ↦
    exists_bound_iteratedFDeriv_rpow_comp ι 𝕜 hc C s m

end TauCeti
