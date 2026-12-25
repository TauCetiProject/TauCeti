/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Space
public import TauCeti.AlgebraicGeometry.Curves.Image.Basic
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage

/-!
# Intersection numbers of formal real combinations

`formalIntersectionNumber` extends the degree along a morphism by linearity. This lets us
compute degrees term by term without assuming additivity on the Picard group. On proper
integral schemes of dimension at most one it depends only on the real Picard class.
On integral closed curves it agrees with the real numerical pairing.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable (k : Type u) [Field k] {C X Y : Scheme.{u}}

section Degree

variable [C.Over (Spec (.of k))] (i : C ⟶ X)

/-- The real-linear extension of the degree along `i` to formal combinations. -/
def formalIntersectionNumber : (LineBundleClass X →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun a ↦ (intersectionNumber k i a : ℝ)

/-- Compute the degree by summing over the support. -/
theorem formalIntersectionNumber_apply (ω : LineBundleClass X →₀ ℝ) :
    formalIntersectionNumber k i ω = ω.sum fun a t ↦ t * (intersectionNumber k i a : ℝ) := by
  simp [formalIntersectionNumber, Finsupp.linearCombination_apply]

@[simp]
theorem formalIntersectionNumber_single (a : LineBundleClass X) (t : ℝ) :
    formalIntersectionNumber k i (Finsupp.single a t) = t * (intersectionNumber k i a : ℝ) := by
  simp [formalIntersectionNumber]

/-- Pulling back a combination amounts to composing the test morphism. -/
@[simp]
theorem formalIntersectionNumber_mapDomain_pullback (f : X ⟶ Y) (ω : LineBundleClass Y →₀ ℝ) :
    formalIntersectionNumber k i (ω.mapDomain (pullback f)) =
      formalIntersectionNumber k (i ≫ f) ω := by
  simp [formalIntersectionNumber, Finsupp.linearCombination_mapDomain, Function.comp_def]

/-- A contracted curve has degree zero for every real combination. -/
theorem formalIntersectionNumber_eq_zero_of_subsingleton_image (hi : Subsingleton i.image)
    (ω : LineBundleClass X →₀ ℝ) : formalIntersectionNumber k i ω = 0 := by
  simp [formalIntersectionNumber_apply, intersectionNumber_eq_zero_of_subsingleton_image k i hi]

/-- For a nonconstant map from a proper integral curve, the degree is the degree on
the image multiplied by the full function-field degree, including inseparability. -/
theorem formalIntersectionNumber_eq_finrank_mul_of_not_subsingleton_image [C.IsCurveOver k]
    [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [i.IsOver (Spec (.of k))]
    (hi : ¬ Subsingleton i.image) (ω : LineBundleClass X →₀ ℝ) :
    formalIntersectionNumber k i ω =
      Module.finrank i.toImage.functionFieldMap.hom.fieldRange C.functionField *
        formalIntersectionNumber k i.imageι ω := by
  rw [formalIntersectionNumber, formalIntersectionNumber, ← LinearMap.mulLeft_apply ℝ,
    Finsupp.apply_linearCombination]
  simp [Function.comp_def, intersectionNumber_eq_finrank_mul_of_not_subsingleton_image k i hi]

/-- On a proper integral scheme of dimension at most one, the degree along any map
depends only on the real Picard class of the combination. -/
theorem formalIntersectionNumber_eq_of_formalToRealPicard_eq [IsIntegral C]
    [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
    {ω η : LineBundleClass X →₀ ℝ} (h : X.formalToRealPicard ω = X.formalToRealPicard η) :
    formalIntersectionNumber k i ω = formalIntersectionNumber k i η := by
  let d := Module.Dual.baseChange ℝ (intersectionNumberHom k i).toIntLinearMap
  have hd : formalIntersectionNumber k i = d ∘ₗ X.formalToRealPicard := by
    apply Finsupp.lhom_ext
    intro a t
    simp [d, zsmul_eq_mul, mul_comm]
  rw [hd, LinearMap.comp_apply, LinearMap.comp_apply, h]

end Degree

variable (x : X ⟶ Spec (.of k)) [IsProper x]

/-- The numerical pairing with an integral closed curve computes the degree of any
formal representative. -/
@[simp]
theorem numericalIntersectionNumberBaseChange_formalToRealNumericalClasses
    [IsIntegral C] [C.Over (Spec (.of k))] {i : C ⟶ X} [IsClosedImmersion i]
    (hi : C ↘ Spec (.of k) = i ≫ x) (hC : topologicalKrullDim C = 1)
    (ω : LineBundleClass X →₀ ℝ) :
    numericalIntersectionNumberBaseChange x hi hC ℝ (formalToRealNumericalClasses k x ω) =
      formalIntersectionNumber k i ω := by
  have h : numericalIntersectionNumberBaseChange x hi hC ℝ ∘ₗ formalToRealNumericalClasses k x =
      formalIntersectionNumber k i := by
    apply Finsupp.lhom_ext
    intro a t
    simp
  exact LinearMap.congr_fun h ω

end TauCeti.AlgebraicGeometry.LineBundleClass
