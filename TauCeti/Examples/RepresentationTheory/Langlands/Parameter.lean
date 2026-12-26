/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Semisimple
public import TauCeti.RepresentationTheory.Langlands.Parameter.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Coproducts
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semisimple
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.BoundedParameter
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Reciprocity
import TauCeti.RepresentationTheory.Langlands.Parameter.LanglandsGroup
import TauCeti.RepresentationTheory.Langlands.Parameter.Inertia
import TauCeti.RepresentationTheory.Langlands.Parameter.Torus

/-!
# Checks for Langlands parameters

* For `GL₁` over a nonarchimedean local field `F` of characteristic zero, the classes of Langlands
  parameters are the continuous characters of `Fˣ`, by the reciprocity isomorphism.
* For `GL₁` over `ℝ`, they are the continuous characters of `ℝˣ`, by the norm of the Weil group.
* The parameter `(w, g) ↦ (g, w)` for `G = SL₂`, the dual group of `PGL₂`, is trivial on the Weil
  group and is the identity on `SL₂`.
* The condition of semisimplicity is not automatic. The unramified homomorphism to `GL₂(ℂ)` that
  sends Frobenius elements to `!![1, 1; 0, 1]` is not the restriction of a Langlands parameter. Nor
  is the unipotent homomorphism `WeilGroupReal.logNormUnipotent` of the Weil group of `ℝ`.
-/

public section

namespace TauCeti.Langlands.ParameterChecks

open CategoryTheory SemidirectProduct TauCeti.ClassFieldTheory Matrix.GeneralLinearGroup
open scoped LaurentPolynomial

variable {Q : Type*} [Group Q] [TopologicalSpace Q]

section Discrete

variable [DiscreteTopology Q]

/-! ### Characters -/

/-- Over a nonarchimedean local field `F` of characteristic zero, the classes of Langlands
parameters of `GL₁` are the continuous characters of `Fˣ`. -/
noncomputable example {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {η : WeilGroup F →ₜ* Q}
    {ρ : Q →* Aut (CommHopfAlgCat.of ℂ ℂ[T;T⁻¹])} [Finite ρ.range] (hρ : ∀ w, ρ (η w) = 1) :
    ParameterClass ρ η (SpecialLinear.coordinateHopfAlgebra ℂ 2) ≃ (Fˣ →ₜ* ℂˣ) :=
  ParameterClass.multiplicativeGroupEquivOfAbelianization (localWeilArtinEquiv F) hρ

/-- Over `ℝ`, the classes of Langlands parameters of `GL₁` are the continuous characters of `ℝˣ`,
pulled back along the norm of the Weil group. -/
noncomputable example {ρ : Q →* Aut (CommHopfAlgCat.of ℂ ℂ[T;T⁻¹])} [Finite ρ.range]
    {η : WeilGroupReal →ₜ* Q} (hρ : ∀ w, ρ (η w) = 1) :
    ParameterClass ρ η (.of ℂ ℂ) ≃ (ℝˣ →ₜ* ℂˣ) :=
  ParameterClass.multiplicativeGroupEquivOfAbelianization
    WeilGroupReal.topologicalAbelianizationEquiv.symm hρ

/-! ### The principal parameter of `PGL₂` -/

/-- Let `W` act trivially on `SL₂`, the dual group of `PGL₂`. Then `(w, g) ↦ (g, w)` is a Langlands
parameter. Its homomorphism `SL₂ → SL₂` is the identity. -/
example {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] {η : W →ₜ* Q}
    {ρ : Q →* Aut (SpecialLinear.coordinateHopfAlgebra ℂ 2)} [Finite ρ.range]
    (hρ : ∀ w, ρ (η w) = 1) :
    ∃ φ : Parameter ρ η (SpecialLinear.coordinateHopfAlgebra ℂ 2),
      (∀ x, φ x = ⟨x.2, x.1⟩) ∧ φ.algebraicHom = 𝟙 _ := by
  have h (w : W) : CommHopfAlgCat.pointsAction ρ ℂ (η w) = 1 :=
    MonoidHom.mem_ker.mp (CommHopfAlgCat.ker_le_ker_pointsAction ρ ℂ (hρ w))
  refine ⟨.ofCommute ⟨inr, continuous_inr⟩ (fun _ ↦ right_inr _) (fun w ↦ ?_) (𝟙 _) fun w g ↦ ?_,
    fun x ↦ ?_, Parameter.algebraicHom_ofCommute ..⟩
  · exact LGroup.isSemisimple_inr w
  · refine SemidirectProduct.ext ?_ (by simp)
    simp [CommHopfAlgCat.pointsAction_comp, h]
  · refine (Parameter.ofCommute_apply ..).trans (SemidirectProduct.ext ?_ (by simp))
    simp [CommHopfAlgCat.pointsAction_comp, h]

end Discrete

/-! ### Semisimplicity -/

/-- If `w` acts trivially on `GL₂` and a Langlands parameter sends `w` to `!![1, t; 0, 1]`, then
`t = 0`. -/
theorem eq_zero_of_apply_eq_upperRightHom {W : Type*} [Group W] [TopologicalSpace W]
    {η : W →ₜ* Q} {ρ : Q →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ 2)} [Finite ρ.range]
    {S : CommHopfAlgCat ℂ} (φ : Parameter ρ η S) {w : W} (hw : ρ (η w) = 1) {t : ℂ}
    (h : GeneralLinear.pointToGeneralLinear 2 (φ (w, 1)).left = upperRightHom t) : t = 0 := by
  have hs := φ.isSemisimple w
  rw [LGroup.isSemisimple_iff_of_map_right_eq_one (by simpa using hw),
    GeneralLinear.isSemisimplePoint_iff_isSemisimple_toLin', h] at hs
  have hu : (toLin (upperRightHom t)).IsUnipotent :=
    UpperUnitriangularGroup.isUnipotent_toLin
      ⟨_, UpperUnitriangularGroup.upperRightHom_mem_upperUnitriangularGroup t⟩
  have h1 : upperRightHom t = 1 := toLin.injective <| by
    rw [((isSemisimple_toLin_iff _).mpr hs).eq_one_of_isUnipotent hu, map_one]
  exact injective_upperRightHom (h1.trans (AddChar.map_zero_eq_one _).symm)

/-- The unramified homomorphism `w ↦ !![1, deg w; 0, 1]` is not the restriction to the Weil group of
a Langlands parameter with values in `GL₂(ℂ)`. -/
example {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {η : WeilGroup F →ₜ* Q}
    {ρ : Q →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ 2)} [Finite ρ.range]
    (hρ : ∀ w, ρ (η w) = 1) {S : CommHopfAlgCat ℂ} :
    ¬ ∃ φ : Parameter ρ η S, ∀ w, GeneralLinear.pointToGeneralLinear 2 (φ (w, 1)).left =
      upperRightHom ((weilDegree F w).toAdd : ℂ) := by
  rintro ⟨φ, h⟩
  obtain ⟨w, hw⟩ := surjective_weilDegree F (.ofAdd 1)
  simpa [hw] using eq_zero_of_apply_eq_upperRightHom φ (hρ w) (h w)

/-- The unipotent homomorphism `w ↦ !![1, log |N w|; 0, 1]` of the Weil group of `ℝ` is not the
restriction of a Langlands parameter with values in `GL₂(ℂ)`. -/
example {η : WeilGroupReal →ₜ* Q} {ρ : Q →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ 2)}
    [Finite ρ.range] (hρ : ∀ w, ρ (η w) = 1) {S : CommHopfAlgCat ℂ} :
    ¬ ∃ φ : Parameter ρ η S, ∀ w, GeneralLinear.pointToGeneralLinear 2 (φ (w, 1)).left =
      WeilGroupReal.logNormUnipotent w := by
  rintro ⟨φ, h⟩
  obtain ⟨w, hw⟩ := WeilGroupReal.norm_surjective (Units.mk0 (Real.exp 1) (Real.exp_ne_zero 1))
  have := eq_zero_of_apply_eq_upperRightHom φ (hρ w)
    ((h w).trans (WeilGroupReal.logNormUnipotent_apply w))
  simp [hw] at this

end TauCeti.Langlands.ParameterChecks
