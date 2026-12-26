/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField
public import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField.UpperHalfPlane

/-!
# The second modular invariant on the compactified modular curve of level Γ₀

Conjugation by the positive scaling matrix takes the level subgroup into the modular
group. Pulling back the invariant on the compactified level-one curve along the resulting
map defines the second coordinate at interior points and cusps alike. On the upper half-plane
it is the function `τ ↦ j(nτ)`.

The meromorphic functions on this compactified curve have characteristic zero, so they form a
`ℚ`-algebra.

## Provenance

The comparison with the two coordinates in Xiangmiao Yin's
[modular-polynomial plane model](https://github.com/SmwYin/XYin/tree/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Test/ModularPolynomialCurve)
motivates this construction.
-/

public noncomputable section

open Matrix Matrix.ProjectiveSpecialLinearGroup UpperHalfPlane Subgroup CongruenceSubgroup
open Subgroup.CompactifiedQuotient
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularGroup

open TauCeti.RiemannSurface

variable (n : ℕ) [NeZero n]

private abbrev projectiveScale : PSL(2, ℝ) :=
  GLPos.toPSL ⟨scaleGL n, (mem_glpos _).2 val_det_scaleGL_pos⟩

private abbrev gamma := (Gamma0 n).map sl2zToPSL2R
private abbrev scaledGamma := ConjAct.toConjAct (projectiveScale n) • gamma n

private theorem scaledGamma_le : scaledGamma n ≤ psl2zToPSL2R.range := by
  intro x hx
  obtain ⟨y, ⟨γ, hγ, rfl⟩, rfl⟩ :=
    (Subgroup.mem_smul_pointwise_iff_exists x _ (gamma n)).mp hx
  obtain ⟨c, hc⟩ := mem_Gamma0_iff_dvd.mp hγ
  rw [← range_sl2zToPSL2R_eq_range_psl2zToPSL2R]
  refine ⟨conjScale n γ c hc, ?_⟩
  rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
  rw [eq_mul_inv_iff_mul_eq]
  apply eq_of_smul_eq_smul (α := ℍ)
  intro τ
  simp only [mul_smul, UpperHalfPlane.sl2zToPSL2R_smul, GLPos.toPSL_smul, Subgroup.mk_smul]
  exact conjScale_smul_scaleGL_smul γ c hc τ

private instance : DiscreteTopology (scaledGamma n) :=
  DiscreteTopology.of_subset (inferInstance : DiscreteTopology psl2zToPSL2R.range)
    (scaledGamma_le n)

-- Stated for this quotient only, like `MeromorphicFunction.instCharZeroUnits` for `ℂˣ`.
/-- Meromorphic functions on the compactified Γ₀(n) quotient have characteristic zero, since the
constants `ℂ` embed into them. This makes them a `ℚ`-algebra. -/
instance instCharZeroMeromorphicFunctionGamma0 :
    CharZero (MeromorphicFunction ((Gamma0 n).map sl2zToPSL2R).CompactifiedQuotient) :=
  charZero_of_injective_algebraMap (algebraMap ℂ _).injective

/-- The meromorphic function on the compactification of Γ₀(n) given by the second
degeneracy map to the level-one curve. -/
def scaledJMeromorphicFunction :
    MeromorphicFunction ((Gamma0 n).map sl2zToPSL2R).CompactifiedQuotient :=
  compactifiedQuotientConjComap (rfl : ConjAct.toConjAct (projectiveScale n) • gamma n =
    scaledGamma n) (compactifiedQuotientComap (scaledGamma_le n) jMeromorphicFunction)

/-- At the orbit of an upper-half-plane point, the second coordinate has value j(nτ). -/
@[simp]
theorem scaledJMeromorphicFunction_ofQuotient_mk (τ : ℍ) :
    scaledJMeromorphicFunction n (ofQuotient (Quotient.mk _ τ)) =
      (ModularForm.j (scaleGL n • τ) : OnePoint ℂ) := by
  simp [scaledJMeromorphicFunction, projectiveScale, GLPos.toPSL_smul]

/-- The pullback of the second modular invariant to the upper half-plane is `j(nτ)`. -/
@[simp]
theorem compactifiedQuotientUpperHalfPlaneComap_scaledJMeromorphicFunction :
    compactifiedQuotientUpperHalfPlaneComap ((Gamma0 n).map sl2zToPSL2R)
      (scaledJMeromorphicFunction n) =
      Matrix.GeneralLinearGroup.meromorphicJTransform (scaleGL n) val_det_scaleGL_pos := by
  ext τ
  simp

end TauCeti.ModularGroup
