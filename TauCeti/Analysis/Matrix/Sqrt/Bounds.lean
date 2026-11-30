/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.UniformJets
import TauCeti.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform derivative bounds for positive matrix powers

Real powers of a smooth uniformly positive matrix field have bounded values and derivatives
whenever the field does. Here the bounds always include order zero, so the field values are
bounded too. This gives uniform derivative bounds on the square root and inverse square root
used to normalize the positive time coefficient of a symmetric hyperbolic system.

## Main results

* `ContDiff.exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm` and
  `ContDiff.exists_bound_iteratedFDeriv_rpow_comp` — uniform bounds on the values and derivatives
  of a real power of a matrix field with a positive Loewner lower bound, with matrices in the
  Euclidean operator norm and in the entrywise norm;
* `ContDiff.exists_bound_iteratedFDeriv_sqrt_comp_l2_opNorm` and
  `ContDiff.exists_bound_iteratedFDeriv_sqrt_comp` — the same bounds for its square root and
  inverse square root.
-/

public section

open Function Matrix Set TauCeti
open scoped ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ContDiff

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

/-- The square-root and inverse-square-root bounds follow from bounds on the powers `1 / 2` and
`-(1 / 2)`, after applying any map `φ` to the matrix values. -/
private theorem exists_bound_iteratedFDeriv_sqrt_of_rpow {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} (φ : Matrix ι ι 𝕜 → F) (hP : ∀ x, (A x).PosDef)
    (h : ∀ s : ℝ, ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ φ (A y ^ s)) x‖ ≤ C') :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ φ (CFC.sqrt (A y))) x‖ ≤ C' ∧
      ‖iteratedFDeriv ℝ i (fun y ↦ φ ((CFC.sqrt (A y))⁻¹)) x‖ ≤ C' := by
  obtain ⟨B, hB⟩ := h (1 / 2)
  obtain ⟨D, hD⟩ := h (-(1 / 2))
  have hinv (y : X) : A y ^ (-(1 / 2) : ℝ) = (CFC.sqrt (A y))⁻¹ := by
    rw [CFC.sqrt_eq_rpow, nonsing_inv_eq_ringInverse,
      CFC.inverse_rpow _ _ (hP y).isStrictlyPositive]
  refine ⟨max B D, fun i hi x ↦ ⟨?_, ?_⟩⟩
  · simpa only [CFC.sqrt_eq_rpow] using (hB i hi x).trans (le_max_left B D)
  · simpa only [hinv] using (hD i hi x).trans (le_max_right B D)

/-- If a `C^m` matrix field `A` has a positive Loewner lower bound `c • 1 ≤ A x` and `C` bounds
its values and its derivatives of every order `i ≤ m` (order `0` included), then each real power
of it also has uniformly bounded values and derivatives up to order `m`. Matrix values carry the
Euclidean operator norm, and the iterated derivatives carry the induced operator norm of
multilinear maps from `X` to these matrices. -/
theorem exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m A) (hc : 0 < c)
    (hlower : ∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ C) (s : ℝ) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ A y ^ s) x‖ ≤ C' := by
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
  have hgAt {Q : Mat ι 𝕜} (hQ : Q ∈ U) : ContDiffAt ℝ m g Q := hg.contDiffAt (hU.mem_nhds hQ)
  -- The field takes values in the compact set `K = rootBoundSet c C ⊆ U`.
  have hKU : rootBoundSet (ι := ι) (𝕜 := 𝕜) c C ⊆ U := fun Q hQ ↦ by
    have hp := posDef_of_smul_one_le hc hQ.2
    rwa [hmemU, hPherm hp.isHermitian]
  have hAK (x : X) : A x ∈ rootBoundSet c C := by
    refine ⟨?_, hlower x⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := A)]
    exact hC 0 (Nat.zero_le _) x
  have hfg : g ∘ A = fun y ↦ A y ^ s :=
    funext fun y ↦ congrArg (fun Q : Mat ι 𝕜 ↦ Q ^ s)
      (hPherm (posDef_of_smul_one_le hc (hlower y)).isHermitian)
  -- The jets of `g` are bounded on `K`, and compose with the bounded jets of `A`.
  have hgK : HasUniformJetBoundsOn ℝ m (rootBoundSet c C) (fun _ : Unit ↦ g) :=
    (isCompact_rootBoundSet c C).hasUniformJetBoundsOn fun Q hQ ↦ hgAt (hKU hQ)
  have hAJ : HasUniformJetBoundsOn ℝ m univ (fun _ : Unit ↦ A) :=
    hasUniformJetBoundsOn_iff.mpr fun j hj ↦ ⟨C, fun _ x _ ↦ hC j hj x⟩
  obtain ⟨C', -, hC'⟩ := (hAJ.comp hgK (fun _ _ _ ↦ hA.contDiffAt)
    (fun _ _ hQ ↦ hgAt (hKU hQ)) fun _ x _ ↦ hAK x).bound_all le_rfl
  exact ⟨C', fun i hi x ↦ hfg ▸ hC' i hi () x (mem_univ x)⟩

/-- If a `C^m` matrix field `A` has a positive Loewner lower bound `c • 1 ≤ A x` and `C` bounds
its values and its derivatives of every order `i ≤ m` (order `0` included), then its square root
and its inverse square root also have uniformly bounded values and derivatives up to order `m`.
Matrix values carry the Euclidean operator norm, and the iterated derivatives carry the induced
operator norm of multilinear maps from `X` to these matrices. -/
theorem exists_bound_iteratedFDeriv_sqrt_comp_l2_opNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m A) (hc : 0 < c)
    (hlower : ∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ C) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ CFC.sqrt (A y)) x‖ ≤ C' ∧
      ‖iteratedFDeriv ℝ i (fun y ↦ (CFC.sqrt (A y))⁻¹) x‖ ≤ C' :=
  exists_bound_iteratedFDeriv_sqrt_of_rpow (fun Q ↦ Q)
    (fun x ↦ posDef_of_smul_one_le hc (hlower x))
    (exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm hA hc hlower hC)

/-- The entrywise form of `ContDiff.exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm`: if a matrix
field `A` has a positive Loewner lower bound `c • 1 ≤ A x`, its entries are `C^m`, and `C` bounds
their values and their derivatives of every order `i ≤ m` (order `0` included), then the entries
of each real power of `A` have uniformly bounded values and derivatives up to order `m`. -/
theorem exists_bound_iteratedFDeriv_rpow_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m (fun x ↦ Matrix.of.symm (A x))) (hc : 0 < c)
    (hlower : ∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (A y)) x‖ ≤ C) (s : ℝ) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (A y ^ s)) x‖ ≤ C' := by
  -- Move the hypotheses to the operator norm along `Matrix.of`, and the bound on the power back
  -- along `Matrix.of.symm`.
  let e : Matrix ι ι 𝕜 ≃L[ℝ] (ι → ι → 𝕜) := (ofLinearEquiv ℝ).symm.toContinuousLinearEquiv
  have he : ⇑e = Matrix.of.symm := by
    simp only [e, LinearEquiv.coe_toContinuousLinearEquiv', coe_ofLinearEquiv_symm]
  have hA' : ContDiff ℝ m A := e.comp_contDiff_iff.mp (by rwa [he])
  have hC' :=
    (e.symm : (ι → ι → 𝕜) →L[ℝ] Matrix ι ι 𝕜).norm_iteratedFDeriv_comp_left_le_of_forall_le hA hC
  simp only [ContinuousLinearEquiv.coe_coe, ← he, Function.comp_def,
    ContinuousLinearEquiv.symm_apply_apply] at hC'
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm hA' hc hlower hC' s
  have hs : ContDiff ℝ m (fun y ↦ A y ^ s) :=
    ((Matrix.contDiffOn_rpow s (𝕜 := 𝕜) (n := ι)).restrict_scalars ℝ).comp_contDiff hA'
      fun x ↦ posDef_of_smul_one_le hc (hlower x)
  refine ⟨‖(e : Matrix ι ι 𝕜 →L[ℝ] (ι → ι → 𝕜))‖ * B, ?_⟩
  simpa only [ContinuousLinearEquiv.coe_coe, he, Function.comp_def] using
    (e : Matrix ι ι 𝕜 →L[ℝ] (ι → ι → 𝕜)).norm_iteratedFDeriv_comp_left_le_of_forall_le hs hB

/-- If a matrix field `A` has a positive Loewner lower bound `c • 1 ≤ A x`, its entries are `C^m`,
and `C` bounds their values and their derivatives of every order `i ≤ m` (order `0` included),
then the entries of its square root and of its inverse square root have uniformly bounded values
and derivatives up to order `m`. -/
theorem exists_bound_iteratedFDeriv_sqrt_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m (fun x ↦ Matrix.of.symm (A x))) (hc : 0 < c)
    (hlower : ∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (A y)) x‖ ≤ C) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (CFC.sqrt (A y))) x‖ ≤ C' ∧
      ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm ((CFC.sqrt (A y))⁻¹)) x‖ ≤ C' :=
  exists_bound_iteratedFDeriv_sqrt_of_rpow Matrix.of.symm
    (fun x ↦ posDef_of_smul_one_le hc (hlower x))
    (exists_bound_iteratedFDeriv_rpow_comp hA hc hlower hC)

end ContDiff
