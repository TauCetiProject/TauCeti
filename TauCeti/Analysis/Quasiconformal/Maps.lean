/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.Euclidean

/-!
# Global quasiconformal maps and affine quasiconformal examples

This file starts the global quasiconformal interface on top of the Euclidean quasiregular theory
`TauCeti.IsQuasiregularOn`. A map `f : E → E` between open subsets `Ω, Ω'` of a finite-dimensional
real inner product space is `K`-quasiconformal when it is `K`-quasiregular on `Ω`, maps `Ω`
bijectively onto `Ω'`, and has a continuous inverse on `Ω'`.

The basic closure properties are proved (identity, monotonicity in `K`), together with the affine
examples: a continuous linear map `A` with `‖A‖ⁿ ≤ K det A` is `K`-quasiregular on all of `E`
(`isQuasiregularOn_affine`), and an invertible affine map `x ↦ A x + b` with the same bound at
`A : E ≃L[ℝ] E` is `K`-quasiconformal on `E` (`isQuasiconformalOn_affine`). This is the global
homeomorphism layer; the local Beltrami/isothermal constructions and the measurable Riemann
mapping live in `TauCeti.Analysis.Complex.Beltrami`.

## Main definitions

* `TauCeti.IsQuasiconformalOn`: `K`-quasiconformal maps between open subsets of `E`.

## Main results

* `TauCeti.IsQuasiconformalOn.isQuasiregularOn`, `TauCeti.IsQuasiconformalOn.mono` and
  `TauCeti.isQuasiconformalOn_id`: accessor, monotonicity in `K`, and the identity.
* `TauCeti.isQuasiregularOn_affine`: affine maps with the outer distortion bound are
  quasiregular.
* `TauCeti.isQuasiconformalOn_affine`: invertible affine maps are quasiconformal, with the
  explicit inverse `y ↦ A.symm (y - b)`.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace

namespace TauCeti

private lemma fderiv_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : F →L[ℝ] F) (b x : F) :
    fderiv ℝ (fun y : F => A y + b) x = A :=
  (A.hasFDerivAt.add_const b).fderiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A map `f : E → E` is `K`-quasiconformal from `Ω` onto `Ω'` when it is `K`-quasiregular on
`Ω`, maps `Ω` bijectively onto `Ω'`, and admits a continuous inverse on `Ω'`. -/
def IsQuasiconformalOn (K : ℝ) (Ω Ω' : Opens E) (f : E → E) : Prop :=
  IsQuasiregularOn K Ω f ∧
    Set.BijOn f (Ω : Set E) (Ω' : Set E) ∧
      ∃ g : E → E, ContinuousOn g (Ω' : Set E) ∧
        Set.LeftInvOn g f (Ω : Set E) ∧ Set.RightInvOn g f (Ω' : Set E)

/-- A quasiconformal map is quasiregular. -/
theorem IsQuasiconformalOn.isQuasiregularOn {K : ℝ} {Ω Ω' : Opens E} {f : E → E}
    (h : IsQuasiconformalOn K Ω Ω' f) : IsQuasiregularOn K Ω f :=
  h.1

/-- `K`-quasiconformality is monotone in `K`. -/
theorem IsQuasiconformalOn.mono {K K' : ℝ} {Ω Ω' : Opens E} {f : E → E}
    (h : IsQuasiconformalOn K Ω Ω' f) (hKK' : K ≤ K') :
    IsQuasiconformalOn K' Ω Ω' f := by
  obtain ⟨hf, hbij, g, hg, hl, hr⟩ := h
  exact ⟨hf.weaken hKK', hbij, g, hg, hl, hr⟩

/-- The identity map is `1`-quasiconformal on every open set. -/
theorem isQuasiconformalOn_id (Ω : Opens E) : IsQuasiconformalOn 1 Ω Ω (id : E → E) := by
  refine ⟨isQuasiregularOn_id Ω, Set.bijOn_id (Ω : Set E), id, continuousOn_id, ?_, ?_⟩
  · intro x _; rfl
  · intro x _; rfl

/-- An affine map `x ↦ A x + b` with `‖A‖ⁿ ≤ K det A` is `K`-quasiregular on all of `E`. -/
theorem isQuasiregularOn_affine (A : E →L[ℝ] E) (b : E) {K : ℝ} (hK : 1 ≤ K)
    (hineq : ‖A‖ ^ finrank ℝ E ≤ K * LinearMap.det (A : E →ₗ[ℝ] E)) :
    IsQuasiregularOn K (⊤ : Opens E) (fun x : E => A x + b) := by
  have hd : ∀ x ∈ ((⊤ : Opens E) : Set E),
      DifferentiableAt ℝ (fun y : E => A y + b) x :=
    fun x _ => (A.hasFDerivAt.add_const b).differentiableAt
  have hDf : LocallyIntegrableOn (fderiv ℝ (fun y : E => A y + b)) (⊤ : Opens E) volume := by
    have h : fderiv ℝ (fun y : E => A y + b) = fun _ => A :=
      funext (fderiv_affine A b)
    rw [h]
    exact locallyIntegrableOn_const _
  refine (isQuasiregularOn_iff_of_differentiableAt hd hDf).2 ⟨hK, ?_, ?_⟩
  · have h : fderiv ℝ (fun y : E => A y + b) = fun _ => A :=
      funext (fderiv_affine A b)
    rw [h]
    exact locallyIntegrableOn_const _
  · filter_upwards with x
    simpa only [fderiv_affine] using hineq

/-- An invertible affine map `x ↦ A x + b` with `‖A‖ⁿ ≤ K det A` is `K`-quasiconformal on all
of `E`; its inverse is `y ↦ A.symm (y - b)`. -/
theorem isQuasiconformalOn_affine (A : E ≃L[ℝ] E) (b : E) {K : ℝ} (hK : 1 ≤ K)
    (hineq : ‖(A : E →L[ℝ] E)‖ ^ finrank ℝ E ≤ K * LinearMap.det (A : E →ₗ[ℝ] E)) :
    IsQuasiconformalOn K (⊤ : Opens E) (⊤ : Opens E) (fun x : E => A x + b) := by
  refine ⟨isQuasiregularOn_affine (A : E →L[ℝ] E) b hK hineq, ?_, ?_⟩
  · refine And.intro (fun x _ => mem_univ _) (And.intro ?_ ?_)
    · intro x _ y _ hxy
      exact A.injective (add_right_cancel hxy)
    · intro y _
      exact ⟨A.symm (y - b), mem_univ _, by simp⟩
  · refine ⟨fun y : E => A.symm (y - b), ?_, ?_, ?_⟩
    · exact ((A.symm : E →L[ℝ] E).continuous.comp
        (continuous_id.sub continuous_const)).continuousOn
    · intro x _; simp
    · intro y _; simp

end TauCeti

end

end
