/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Presentation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Point
public import TauCeti.NumberTheory.Height.LineBundle.ProjectiveSpace

/-!
# Tests of Weil heights of line bundles

* Over `ℚ`, the Weil height of `𝒪(2)` on the projective line has a representative whose value at
  `[1 : 2]` is `2 log 2`.
* On points of projective space with coordinates in `K`, the height is the height of `K`.
* Scaling the coordinates by `2` does not change the height of a point.
* The line bundle `𝒪(-1)` on projective space has a presentation as a quotient of globally generated
  line bundles, and its Weil height is minus the class of the height.
* The structure sheaf has Weil height zero, and on `Spec K` every line bundle has.
* Adding the section `X + Y` to `X`, `Y` changes the largest value at an absolute value by a factor
  at most two, and not at all if the absolute value is nonarchimedean.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Height

universe u

namespace TauCeti.Examples.LineBundleHeight

attribute [local instance] MvPolynomial.gradedAlgebra

section ProjectiveSpace

variable (K : Type u) [Field K] [GeneralizedGlobalField K] (Ω : Type u) [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {ι : Type u} [Finite ι]

local notation "ℙ" => Proj (MvPolynomial.homogeneousSubmodule ι K)

/-- **Check.** On points with coordinates in `K`, the height is the logarithmic height of `K`. -/
theorem projectiveSpaceHeight_algebraMap (v : ι → K) (hv : algebraMap K Ω ∘ v ≠ 0) :
    projectiveSpaceHeight K Ω (projectiveSpacePoint K Ω (algebraMap K Ω ∘ v) hv) = logHeight v := by
  simp

/-- **Check.** Scaling the coordinates by `2` does not change the height. -/
example [CharZero Ω] (v : ι → Ω) (hv : v ≠ 0) (hv' : (2 : Ω) • v ≠ 0) :
    projectiveSpaceHeight K Ω (projectiveSpacePoint K Ω ((2 : Ω) • v) hv') =
      projectiveSpaceHeight K Ω (projectiveSpacePoint K Ω v hv) := by
  simp

/-- **Check.** The class of `𝒪(-1)` is a quotient of globally generated classes. -/
example : ∃ b c : LineBundleClass ℙ, b.IsGloballyGenerated ∧ c.IsGloballyGenerated ∧
    LineBundleClass.mk
      ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) (-1), inferInstance⟩ = b / c :=
  LineBundleClass.exists_isGloballyGenerated_eq_div K _

/-- **Check.** The Weil height of `𝒪(-1)` is minus the class of the height. -/
example : weilHeight K Ω (Additive.ofMul (LineBundleClass.mk
      ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) (-1), inferInstance⟩)) =
    -HeightClass.mk (projectiveSpaceHeight K Ω (ι := ι)) := by
  rw [weilHeight_twistingSheaf, neg_one_zsmul]

/-- **Check.** Over `ℚ`, the Weil height of `𝒪(2)` on the projective line has a representative whose
value at the point `[1 : 2]` is `2 log 2`. -/
example :
    ∃ h : SpecPoints ℚ (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) (AlgebraicClosure ℚ) →
        ℝ,
      HeightClass.mk h = weilHeight ℚ (AlgebraicClosure ℚ) (Additive.ofMul (LineBundleClass.mk
        ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) 2, inferInstance⟩)) ∧
      h (projectiveSpacePoint ℚ (AlgebraicClosure ℚ) ![1, 2]
        fun h ↦ one_ne_zero (congrFun h 0)) = 2 * Real.log 2 := by
  refine ⟨(2 : ℝ) • projectiveSpaceHeight ℚ (AlgebraicClosure ℚ), ?_, ?_⟩
  · rw [weilHeight_twistingSheaf, ← Int.cast_smul_eq_zsmul ℝ, ← Submodule.Quotient.mk_smul,
      Int.cast_ofNat]
  · have h : (![1, 2] : Fin 2 → AlgebraicClosure ℚ) =
        algebraMap ℚ (AlgebraicClosure ℚ) ∘ ((↑) : ℤ → ℚ) ∘ ![1, 2] := by
      ext i
      fin_cases i <;> simp
    have hmax : ⨆ i, |(![1, 2] : Fin 2 → ℤ) i| = 2 :=
      le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp) (Finite.le_ciSup_of_le 1 (by simp))
    rw [Pi.smul_apply, projectiveSpaceHeight_projectiveSpacePoint, h,
      GeneralizedGlobalField.normalizedHeight_algebraMap_comp,
      Rat.logHeight_eq_max_abs_of_gcd_eq_one (by decide), hmax]
    simp

end ProjectiveSpace

section Trivial

variable (K : Type u) [Field K]

/-- The structure morphism of `Spec K` over `K` is the identity. -/
theorem spec_over_self : (Spec (.of K) ↘ Spec (.of K)) = 𝟙 _ :=
  Spec.map_id _

/-- `Spec K` is projective over `K`: it is a coordinate point of a projective space. -/
instance isProjectiveOver_spec : (Spec (.of K)).IsProjectiveOver K :=
  have : (Proj.coordinatePoint (R := K) (PUnit.unit : PUnit.{u + 1})).IsOver (Spec (.of K)) :=
    ⟨(Proj.coordinatePoint_toSpecCoeff _).trans (spec_over_self K).symm⟩
  .of_isClosedImmersion K (Proj.coordinatePoint (R := K) (PUnit.unit : PUnit.{u + 1}))

variable [GeneralizedGlobalField K] (Ω : Type u) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Check.** The structure sheaf has Weil height zero. -/
example (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsProjectiveOver K] :
    weilHeight K Ω (Additive.ofMul (1 : LineBundleClass X)) = 0 := by
  simp

/-- **Check.** On `Spec K` every line bundle has Weil height zero. -/
example (a : LineBundleClass (Spec (.of K))) : weilHeight K Ω (Additive.ofMul a) = 0 := by
  have : Subsingleton (SpecPoints K (Spec (.of K)) Ω) := ⟨fun x y ↦ by
    have h : x.toHom = y.toHom := by
      simpa [spec_over_self] using x.toHom_over.trans y.toHom_over.symm
    exact Over.OverMorphism.ext h⟩
  exact Subsingleton.elim _ _

end Trivial

section AddSection

variable {F : Type*} [Field F] (w : AbsoluteValue F ℝ) (x y : F)

/-- **Check.** Adding the section `X + Y` to `X`, `Y` changes the largest absolute value by a factor
at most two. -/
example : max (w x) (w y) ≤ max (max (w x) (w y)) (w (x + y)) ∧
    max (max (w x) (w y)) (w (x + y)) ≤ 2 * max (w x) (w y) := by
  refine ⟨le_max_left _ _, max_le ?_ ?_⟩
  · linarith [(w.nonneg x).trans (le_max_left (w x) (w y))]
  · linarith [w.add_le x y, le_max_left (w x) (w y), le_max_right (w x) (w y)]

/-- **Check.** Adding the section `X + Y` to `X`, `Y` does not change the largest nonarchimedean
absolute value. -/
example (hw : IsNonarchimedean w) : max (max (w x) (w y)) (w (x + y)) = max (w x) (w y) :=
  max_eq_left (hw x y)

end AddSection

end TauCeti.Examples.LineBundleHeight
