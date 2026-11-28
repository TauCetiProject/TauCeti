/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Differential forms under an involution

This file defines, for an arbitrary self-map `τ`, the two averaging operators
`φ ↦ (φ + τ⁎φ) / 2` and `φ ↦ (φ - τ⁎φ) / 2` on fixed-coefficient rough differential forms.
These are linear for every `τ`, and their sum is the identity.  When `τ` is a differentiable
involution, they are complementary projectors onto the `+1` and `-1` eigenspaces of pullback:
the first lands in the forms fixed by pullback, the second in the forms negated by it.  Proper
self-maps preserve compact topological support under both operators.  These facts hold for
coefficients in any real topological vector space.

For coefficients in a normed real vector space, both operators preserve `C^m` forms under a
`C^(m+1)` self-map (`TauCeti.IsSmoothForm.invariantPart`,
`TauCeti.IsSmoothForm.antiInvariantPart`).  For a `C²` self-map of a `C²` manifold and
differentiable forms, in particular `C¹` forms, both operators commute with the exterior
derivative (`TauCeti.mextDeriv_invariantPart`, `TauCeti.mextDeriv_antiInvariantPart`), whether or
not `τ` is an involution, with pointwise versions under pointwise regularity hypotheses.

These projectors give the descent decomposition used for differential forms on a two-sheeted
cover.  The construction is the usual averaging by a finite group action; see Bott and Tu,
*Differential Forms in Algebraic Topology*, Chapter I, Section 6.
-/

public section

noncomputable section

open Set
open scoped Manifold Topology

namespace TauCeti

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] {k : ℕ}

section TopologicalCoefficients

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℝ F]

/-- The average `(φ + τ⁎φ) / 2` of a rough form with its pullback by a self-map `τ`.  When `τ`
is a differentiable involution, this is the part of `φ` fixed by pullback
(`mpullback_invariantPart`). -/
def invariantPart (τ : X → X) (φ : RoughForm I X F k) : RoughForm I X F k :=
  (2 : ℝ)⁻¹ • (φ + mpullback I I τ φ)

/-- The half-difference `(φ - τ⁎φ) / 2` of a rough form and its pullback by a self-map `τ`.
When `τ` is a differentiable involution, this is the part of `φ` negated by pullback
(`mpullback_antiInvariantPart`). -/
def antiInvariantPart (τ : X → X) (φ : RoughForm I X F k) : RoughForm I X F k :=
  (2 : ℝ)⁻¹ • (φ - mpullback I I τ φ)

/-- The defining formula of the invariant part. -/
theorem invariantPart_def (τ : X → X) (φ : RoughForm I X F k) :
    invariantPart τ φ = (2 : ℝ)⁻¹ • (φ + mpullback I I τ φ) := by
  rw [invariantPart]

/-- The defining formula of the anti-invariant part. -/
theorem antiInvariantPart_def (τ : X → X) (φ : RoughForm I X F k) :
    antiInvariantPart τ φ = (2 : ℝ)⁻¹ • (φ - mpullback I I τ φ) := by
  rw [antiInvariantPart]

/-- The invariant part of the zero form is zero. -/
@[simp]
theorem invariantPart_zero (τ : X → X) : invariantPart τ (0 : RoughForm I X F k) = 0 := by
  rw [invariantPart, mpullback_zero, add_zero, smul_zero]

/-- The anti-invariant part of the zero form is zero. -/
@[simp]
theorem antiInvariantPart_zero (τ : X → X) :
    antiInvariantPart τ (0 : RoughForm I X F k) = 0 := by
  rw [antiInvariantPart, mpullback_zero, sub_zero, smul_zero]

/-- The invariant part is additive. -/
@[simp]
theorem invariantPart_add (τ : X → X) (φ ψ : RoughForm I X F k) :
    invariantPart τ (φ + ψ) = invariantPart τ φ + invariantPart τ ψ := by
  rw [invariantPart, invariantPart, invariantPart, mpullback_add]
  module

/-- The anti-invariant part is additive. -/
@[simp]
theorem antiInvariantPart_add (τ : X → X) (φ ψ : RoughForm I X F k) :
    antiInvariantPart τ (φ + ψ) = antiInvariantPart τ φ + antiInvariantPart τ ψ := by
  rw [antiInvariantPart, antiInvariantPart, antiInvariantPart, mpullback_add]
  module

/-- The invariant part commutes with real scalar multiplication. -/
@[simp]
theorem invariantPart_smul (τ : X → X) (c : ℝ) (φ : RoughForm I X F k) :
    invariantPart τ (c • φ) = c • invariantPart τ φ := by
  rw [invariantPart, invariantPart, mpullback_smul]
  module

/-- The anti-invariant part commutes with real scalar multiplication. -/
@[simp]
theorem antiInvariantPart_smul (τ : X → X) (c : ℝ) (φ : RoughForm I X F k) :
    antiInvariantPart τ (c • φ) = c • antiInvariantPart τ φ := by
  rw [antiInvariantPart, antiInvariantPart, mpullback_smul]
  module

/-- Evaluation of the invariant part at a point. -/
@[simp]
theorem invariantPart_apply (τ : X → X) (φ : RoughForm I X F k) (x : X) :
    invariantPart τ φ x =
      (2 : ℝ)⁻¹ • (φ x + (φ (τ x)).compContinuousLinearMap (mfderiv I I τ x)) := by
  ext v
  simp only [invariantPart, Pi.smul_apply, Pi.add_apply, mpullback_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2

/-- Evaluation of the anti-invariant part at a point. -/
@[simp]
theorem antiInvariantPart_apply (τ : X → X) (φ : RoughForm I X F k) (x : X) :
    antiInvariantPart τ φ x =
      (2 : ℝ)⁻¹ • (φ x - (φ (τ x)).compContinuousLinearMap (mfderiv I I τ x)) := by
  ext v
  simp only [antiInvariantPart, Pi.smul_apply, Pi.sub_apply, mpullback_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2

/-- Every rough form is the sum of its invariant and anti-invariant parts. -/
theorem invariantPart_add_antiInvariantPart (τ : X → X) (φ : RoughForm I X F k) :
    invariantPart τ φ + antiInvariantPart τ φ = φ := by
  rw [invariantPart, antiInvariantPart]
  module

/-- The invariant part is the original form exactly when the form is fixed by pullback. -/
@[simp]
theorem invariantPart_eq_self_iff (τ : X → X) (φ : RoughForm I X F k) :
    invariantPart τ φ = φ ↔ mpullback I I τ φ = φ := by
  rw [invariantPart]
  constructor <;> intro h
  · linear_combination (norm := module) (2 : ℝ) • h
  · rw [h]
    module

/-- The anti-invariant part is the original form exactly when pullback negates the form. -/
@[simp]
theorem antiInvariantPart_eq_self_iff (τ : X → X) (φ : RoughForm I X F k) :
    antiInvariantPart τ φ = φ ↔ mpullback I I τ φ = -φ := by
  rw [antiInvariantPart]
  constructor <;> intro h
  · linear_combination (norm := module) (-2 : ℝ) • h
  · rw [h]
    module

/-- The invariant part vanishes exactly when pullback negates the form. -/
@[simp]
theorem invariantPart_eq_zero_iff (τ : X → X) (φ : RoughForm I X F k) :
    invariantPart τ φ = 0 ↔ mpullback I I τ φ = -φ := by
  rw [invariantPart]
  constructor <;> intro h
  · linear_combination (norm := module) (2 : ℝ) • h
  · rw [h]
    module

/-- The anti-invariant part vanishes exactly when the form is fixed by pullback. -/
@[simp]
theorem antiInvariantPart_eq_zero_iff (τ : X → X) (φ : RoughForm I X F k) :
    antiInvariantPart τ φ = 0 ↔ mpullback I I τ φ = φ := by
  rw [antiInvariantPart]
  constructor <;> intro h
  · linear_combination (norm := module) (-2 : ℝ) • h
  · rw [h]
    module

section Involution

variable {τ : X → X}

omit [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] in
/-- Pulling a form back twice by a differentiable involution fixes it. -/
@[simp]
theorem mpullback_mpullback_of_involutive (hτ : Function.Involutive τ)
    (hτd : MDifferentiable I I τ) (φ : RoughForm I X F k) :
    mpullback I I τ (mpullback I I τ φ) = φ := by
  rw [← mpullback_comp hτd hτd]
  have hcomp : τ ∘ τ = id := funext hτ
  rw [hcomp, mpullback_id]

/-- Pullback fixes the invariant part of a form. -/
@[simp]
theorem mpullback_invariantPart (hτ : Function.Involutive τ)
    (hτd : MDifferentiable I I τ) (φ : RoughForm I X F k) :
    mpullback I I τ (invariantPart τ φ) = invariantPart τ φ := by
  rw [invariantPart, mpullback_smul, mpullback_add,
    mpullback_mpullback_of_involutive hτ hτd]
  module

/-- Pullback negates the anti-invariant part of a form. -/
@[simp]
theorem mpullback_antiInvariantPart (hτ : Function.Involutive τ)
    (hτd : MDifferentiable I I τ) (φ : RoughForm I X F k) :
    mpullback I I τ (antiInvariantPart τ φ) = -antiInvariantPart τ φ := by
  rw [antiInvariantPart, mpullback_smul]
  have hneg (ψ : RoughForm I X F k) : mpullback I I τ (-ψ) = -mpullback I I τ ψ := by
    rw [← neg_one_smul ℝ ψ, mpullback_smul, neg_one_smul]
  rw [sub_eq_add_neg, mpullback_add, hneg,
    mpullback_mpullback_of_involutive hτ hτd]
  module

/-- Taking the invariant part twice has no further effect. -/
@[simp]
theorem invariantPart_invariantPart (hτ : Function.Involutive τ)
    (hτd : MDifferentiable I I τ) (φ : RoughForm I X F k) :
    invariantPart τ (invariantPart τ φ) = invariantPart τ φ :=
  (invariantPart_eq_self_iff τ _).2 (mpullback_invariantPart hτ hτd φ)

/-- Taking the anti-invariant part twice has no further effect. -/
@[simp]
theorem antiInvariantPart_antiInvariantPart (hτ : Function.Involutive τ)
    (hτd : MDifferentiable I I τ) (φ : RoughForm I X F k) :
    antiInvariantPart τ (antiInvariantPart τ φ) = antiInvariantPart τ φ :=
  (antiInvariantPart_eq_self_iff τ _).2 (mpullback_antiInvariantPart hτ hτd φ)

/-- The anti-invariant part of an invariant form vanishes. -/
@[simp]
theorem antiInvariantPart_invariantPart (hτ : Function.Involutive τ)
    (hτd : MDifferentiable I I τ) (φ : RoughForm I X F k) :
    antiInvariantPart τ (invariantPart τ φ) = 0 :=
  (antiInvariantPart_eq_zero_iff τ _).2 (mpullback_invariantPart hτ hτd φ)

/-- The invariant part of an anti-invariant form vanishes. -/
@[simp]
theorem invariantPart_antiInvariantPart (hτ : Function.Involutive τ)
    (hτd : MDifferentiable I I τ) (φ : RoughForm I X F k) :
    invariantPart τ (antiInvariantPart τ φ) = 0 :=
  (invariantPart_eq_zero_iff τ _).2 (mpullback_antiInvariantPart hτ hτd φ)

end Involution

/-- The invariant part of a compactly supported form has compact support under a proper map. -/
theorem isCompact_tsupport_invariantPart {τ : X → X} (hτ : IsProperMap τ)
    {φ : RoughForm I X F k}
    (hφ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (invariantPart τ φ)) := by
  rw [invariantPart]
  exact (hφ.union (RoughForm.isCompact_tsupport_mpullback hτ hφ)).of_isClosed_subset
    (_root_.isClosed_tsupport (α := E [⋀^Fin k]→L[ℝ] F) _)
    ((RoughForm.tsupport_smul_subset _ _).trans
      (tsupport_add (α := E [⋀^Fin k]→L[ℝ] F) _ _))

/-- The anti-invariant part of a compactly supported form has compact support under a proper map. -/
theorem isCompact_tsupport_antiInvariantPart {τ : X → X} (hτ : IsProperMap τ)
    {φ : RoughForm I X F k}
    (hφ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (antiInvariantPart τ φ)) := by
  rw [antiInvariantPart]
  exact (hφ.union (RoughForm.isCompact_tsupport_mpullback hτ hφ)).of_isClosed_subset
    (_root_.isClosed_tsupport (α := E [⋀^Fin k]→L[ℝ] F) _)
    ((RoughForm.tsupport_smul_subset _ _).trans
      (tsupport_sub (α := E [⋀^Fin k]→L[ℝ] F) _ _))

end TopologicalCoefficients

section NormedCoefficients

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : X → X} {φ : RoughForm I X F k}

/-- The invariant part of a `C^m` form, with coefficients in a normed real vector space, under a
`C^(m+1)` self-map is `C^m`. -/
theorem IsSmoothForm.invariantPart [IsManifold I 1 X] {m : WithTop ℕ∞} (hφ : IsSmoothForm I m φ)
    (hτ : ContMDiff I I (m + 1) τ) : IsSmoothForm I m (TauCeti.invariantPart τ φ) :=
  (hφ.add (hφ.mpullback hτ)).smul _

/-- The anti-invariant part of a `C^m` form, with coefficients in a normed real vector space,
under a `C^(m+1)` self-map is `C^m`. -/
theorem IsSmoothForm.antiInvariantPart [IsManifold I 1 X] {m : WithTop ℕ∞}
    (hφ : IsSmoothForm I m φ) (hτ : ContMDiff I I (m + 1) τ) :
    IsSmoothForm I m (TauCeti.antiInvariantPart τ φ) := by
  rw [TauCeti.antiInvariantPart, sub_eq_add_neg]
  exact (hφ.add (hφ.mpullback hτ).neg).smul _

variable [IsManifold I 2 X]

/-- On a `C²` manifold, at a point `x` where the self-map `τ` is `C²` and the form `φ`, with
coefficients in a normed real vector space, is differentiable at `x` and at `τ x`, the exterior
derivative of the invariant part of `φ` is the invariant part of `dφ`. -/
theorem mextDeriv_invariantPart_apply {x : X} (hτ : ContMDiffAt I I 2 τ x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x)
    (hφτ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) (τ x)) :
    mextDeriv (invariantPart τ φ) x = invariantPart τ (mextDeriv φ) x := by
  -- Both summands have differentiable coordinate expressions at `x`.
  have hφd := φ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hφ
  have hpulld := (mpullback I I τ φ).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
    (hφτ.mpullback_form hτ)
  -- So `d` is linear on their average, and commutes with the pullback.
  simp only [invariantPart, mextDeriv_smul, Pi.smul_apply, mextDeriv_add hφd hpulld, Pi.add_apply,
    mpullback_mextDeriv_at hτ hφτ]

/-- On a `C²` manifold, at a point `x` where the self-map `τ` is `C²` and the form `φ`, with
coefficients in a normed real vector space, is differentiable at `x` and at `τ x`, the exterior
derivative of the anti-invariant part of `φ` is the anti-invariant part of `dφ`. -/
theorem mextDeriv_antiInvariantPart_apply {x : X} (hτ : ContMDiffAt I I 2 τ x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x)
    (hφτ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) (τ x)) :
    mextDeriv (antiInvariantPart τ φ) x = antiInvariantPart τ (mextDeriv φ) x := by
  -- Both terms have differentiable coordinate expressions at `x`.
  have hφd := φ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hφ
  have hpulld := (mpullback I I τ φ).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
    (hφτ.mpullback_form hτ)
  -- So `d` is linear on their half-difference, and commutes with the pullback.
  have hsub : mextDeriv (φ - mpullback I I τ φ) x =
      mextDeriv φ x - mextDeriv (mpullback I I τ φ) x := by
    simpa only [mextDerivWithin_univ] using mextDerivWithin_sub (s := univ)
      (uniqueMDiffWithinAt_univ I) (by simpa using hφd) (by simpa using hpulld)
  simp only [antiInvariantPart, mextDeriv_smul, Pi.smul_apply, hsub, Pi.sub_apply,
    mpullback_mextDeriv_at hτ hφτ]

/-- On a `C²` manifold, for a `C²` self-map `τ`, the exterior derivative of the invariant part
`(φ + τ⁎φ) / 2` of a differentiable form `φ` with coefficients in a normed real vector space is
the invariant part of `dφ`. -/
theorem mextDeriv_invariantPart (hτ : ContMDiff I I 2 τ)
    (hφ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y))) :
    mextDeriv (invariantPart τ φ) = invariantPart τ (mextDeriv φ) :=
  funext fun x ↦ mextDeriv_invariantPart_apply (hτ x) (hφ x) (hφ (τ x))

/-- On a `C²` manifold, for a `C²` self-map `τ`, the exterior derivative of the anti-invariant
part `(φ - τ⁎φ) / 2` of a differentiable form `φ` with coefficients in a normed real vector space
is the anti-invariant part of `dφ`. -/
theorem mextDeriv_antiInvariantPart (hτ : ContMDiff I I 2 τ)
    (hφ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y))) :
    mextDeriv (antiInvariantPart τ φ) = antiInvariantPart τ (mextDeriv φ) :=
  funext fun x ↦ mextDeriv_antiInvariantPart_apply (hτ x) (hφ x) (hφ (τ x))

end NormedCoefficients

end TauCeti
