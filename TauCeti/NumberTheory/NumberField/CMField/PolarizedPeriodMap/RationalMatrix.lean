/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.SignedFrame
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.PosDef

/-!
# Rational matrices between polarized period maps

Let `Y` and `Y'` be polarized period maps for `(g, ℓ)` on `V` and `(g', ℓ')` on `V'`, with period
maps `Q` and `Q'`. A matrix `z ∈ GL_n(E)` with `φ₀(z) ℓ φ₀(z)⁻¹ = ℓ'` gives a complex linear map
`F : V → V'` with `F (Q w) = Q' (z w)`. If `g'⁻¹ z g` is integral, `F` maps the period lattice of
`Y` into that of `Y'`; if `(g'⁻¹ z g)⁻¹` is a frame for the scalar `μ > 0`, then `zᴴ β_Y' z = μ β_Y`
and `F` pulls the Riemann form of `Y'` back to `μ` times that of `Y`. Any such `F` commutes with
multiplication by `E`. These are the linear algebra of
`ShortGRH/AbelianSchemesWithThetaStructuresAndTheirCohomology/README.md` §6.2 (e).

## Main results

* `TauCeti.PolarizedPeriodMap.exists_continuousLinearMap_of_smul_eq`
* `TauCeti.PolarizedPeriodMap.mapsTo_periodLattice`
* `TauCeti.PolarizedPeriodMap.riemannForm_map_eq_smul`
* `TauCeti.PolarizedPeriodMap.conjTranspose_mul_formMatrix_mul_eq`
* `TauCeti.PolarizedPeriodMap.map_scalarAction_of_forall_periodMap`

## References

The private `New.ThetaObject.TorusModel.exists_continuousLinearMap_of_isPeriodMap` and the proofs
of `New.ThetaObject.TorusModel.exists_isIsogenyOfMatrix` and of the private
`New.ThetaObject.TorusModel.exists_hasThetaCoords_of_isScalarFrame` in
`src/Lib/Shimura/Uniformisation/TorusModel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix

open scoped NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g g' : GL n 𝔸ᶠ[E]}
  {ℓ ℓ' : Matrix n n ℂ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V']

/-- **Rational matrices give complex linear maps.** For `z ∈ GL_n(E)` with
`φ₀(z) ℓ φ₀(z)⁻¹ = ℓ'`, the map `Q w ↦ Q' (z w)` is complex linear. -/
theorem exists_continuousLinearMap_of_smul_eq (Y : PolarizedPeriodMap D g ℓ V)
    (Y' : PolarizedPeriodMap D g' ℓ' V') {z : GL n E}
    (hz : ConjAct.toConjAct (Matrix.GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • ℓ = ℓ') :
    ∃ F : V →L[ℂ] V', ∀ w, F (Y.periodMap w) = Y'.periodMap (Φ.matrixAction z w) := by
  have := Y.finiteDimensional
  obtain ⟨G, hG⟩ := (Y.isPeriodMap.exists_restrictScalars_eq_iff Y'.isPeriodMap
    ((Φ.matrixAction z).restrictScalars ℝ)).2 fun y ↦ by
      simp only [LinearMap.coe_restrictScalars, CMType.matrixAction_periodStructure, hz]
  refine ⟨G.toContinuousLinearMap, fun w ↦ ?_⟩
  simpa using LinearMap.congr_fun hG (Y.periodMap w)

/-- **Integral matrices map period lattices.** If `g'⁻¹ z g` is integral, a map with
`F (Q w) = Q' (z w)` maps the period lattice `Λ_0` of `Y` into that of `Y'`. -/
theorem mapsTo_periodLattice (Y : PolarizedPeriodMap D g ℓ V)
    (Y' : PolarizedPeriodMap D g' ℓ' V') {z : GL n E}
    (hk : ∀ i j, ((g'⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * g :
      GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E)
    {F : V → V'} (hF : ∀ w, F (Y.periodMap w) = Y'.periodMap (Φ.matrixAction z w)) :
    Set.MapsTo F Y.periodLattice Y'.periodLattice := by
  intro l hl
  obtain ⟨y, hy, rfl⟩ := mem_latticeOver.1 hl
  rw [SetLike.mem_coe, periodPoint_apply, hF, CMType.matrixAction_vecEmbedding, ← periodPoint_apply,
    periodPoint_mem_latticeOver, AddSubgroup.mem_bot]
  have hy' : ∀ i, ((↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun j ↦ algebraMap E _ (y j)) i ∈
      integralAdeles (𝓞 E) E := fun i ↦ by
    have := congrFun (AddSubgroup.mem_bot.1 hy) i
    rw [Matrix.GeneralLinearGroup.torsionClass_apply] at this
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  funext i
  rw [Matrix.GeneralLinearGroup.torsionClass_apply, Pi.zero_apply,
    Submodule.Quotient.mk_eq_zero]
  -- `g'⁻¹ (z y) = (g'⁻¹ z g) (g⁻¹ y)`
  have h : ((↑g'⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun j ↦ algebraMap E _ ((↑z *ᵥ y) j)) =
      ((g'⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * g : GL n 𝔸ᶠ[E]) :
        Matrix n n 𝔸ᶠ[E]) *ᵥ ((↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun j ↦ algebraMap E _ (y j)) := by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right, Units.val_mul, ← mulVec_mulVec]
    congr 1
    funext j
    exact RingHom.map_mulVec (algebraMap E 𝔸ᶠ[E]) _ y j
  rw [h]
  exact Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.mul_mem _ (hk i j) (hy' j)

/-- **Rational matrices with a similitude pull back the Riemann form.** If `zᴴ β_Y' z = μ β_Y` for
`μ ∈ ℚ`, a real linear map `F` with `F (Q w) = Q' (z w)` pulls the Riemann form of `Y'` back to `μ`
times that of `Y`. -/
theorem riemannForm_map_eq_smul (Y : PolarizedPeriodMap D g ℓ V)
    (Y' : PolarizedPeriodMap D g' ℓ' V') {z : Matrix n n E} {μ : ℚ}
    (hz : zᴴ * Y'.formMatrix * z = (μ : E) • Y.formMatrix) (F : V →ₗ[ℝ] V')
    (hF : ∀ w, F (Y.periodMap w) = Y'.periodMap (Φ.matrixAction z w)) (u v : V) :
    Y'.form.riemannForm (F u) (F v) = μ * Y.form.riemannForm u v := by
  have hspan : Submodule.span ℝ (Set.range fun y : n → E ↦ Y.periodMap (Φ.vecEmbedding y)) = ⊤ := by
    have h : (Submodule.span ℝ (Set.range Φ.vecEmbedding)).map
        (Y.periodMap : (Φ → n → ℂ) →ₗ[ℝ] V) = ⊤ := by
      rw [CMType.span_range_vecEmbedding, Submodule.map_top, LinearEquiv.range]
    simpa [Submodule.map_span, ← Set.range_comp, Function.comp_def] using h
  have key (y y' : n → E) :
      Y'.form.riemannForm (F (Y.periodMap (Φ.vecEmbedding y)))
          (F (Y.periodMap (Φ.vecEmbedding y'))) =
        μ * Y.form.riemannForm (Y.periodMap (Φ.vecEmbedding y))
          (Y.periodMap (Φ.vecEmbedding y')) := by
    rw [hF, hF, CMType.matrixAction_vecEmbedding, CMType.matrixAction_vecEmbedding,
      Y'.riemannForm_periodMap_vecEmbedding, Y.riemannForm_periodMap_vecEmbedding, star_mulVec,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hz, smul_mulVec, dotProduct_smul,
      smul_eq_mul, mul_left_comm, ← Rat.smul_def, map_smul, smul_eq_mul, Rat.cast_mul]
  have h : (Y'.form.riemannForm.compl₁₂ F F : LinearMap.BilinForm ℝ V) =
      (μ : ℝ) • Y.form.riemannForm :=
    LinearMap.ext_on_range hspan fun y ↦ LinearMap.ext_on_range hspan fun y' ↦ by
      simpa using key y y'
  simpa using LinearMap.congr_fun₂ h u v

/-- **The frame condition gives a similitude.** Let `z ∈ GL_n(E)` carry `ℓ` to `ℓ'` at `φ₀`, and
let `(g'⁻¹ z g)⁻¹` be a frame for `μ·1` with `μ > 0` rational. Then `zᴴ β_Y' z = μ β_Y`. -/
theorem conjTranspose_mul_formMatrix_mul_eq (Y : PolarizedPeriodMap D g ℓ V)
    (Y' : PolarizedPeriodMap D g' ℓ' V') {z : GL n E}
    (hz : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • ℓ = ℓ') {μ : ℚ}
    (hμ : 0 < μ)
    (hk : IsFrameFor E ((μ : E) • 1) (g'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * g)⁻¹) :
    (z : Matrix n n E)ᴴ * Y'.formMatrix * z = (μ : E) • Y.formMatrix := by
  obtain ⟨ε, hε⟩ := isFrameFor_iff.1 hk
  have hsmul : ((μ : E) • (1 : Matrix n n E)).map (algebraMap E 𝔸ᶠ[E]) =
      algebraMap E 𝔸ᶠ[E] μ • 1 := by
    rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _)]
  -- `(g'⁻¹ z g)⁻¹ = g⁻¹ z⁻¹ g'`, and `z⁻¹` carries `ℓ'` to `ℓ`
  have hg : (g'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * g)⁻¹ =
      g⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z⁻¹ * g' := by
    simp only [map_inv]
    group
  rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hg] at hε
  have hzJ : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z⁻¹) • ℓ' = ℓ := by
    rw [map_inv, ConjAct.toConjAct_inv, inv_smul_eq_iff, hz]
  have h := Y'.isFrameFor.neg.smul_conjTranspose_mul_mul_eq Y'.posDef_map_neg_formMatrix_mul
    Y.isFrameFor.neg Y.posDef_map_neg_formMatrix_mul hzJ hμ hε
  calc (z : Matrix n n E)ᴴ * Y'.formMatrix * z
      = (z : Matrix n n E)ᴴ * -((μ : E) • ((↑z⁻¹ : Matrix n n E)ᴴ * -Y.formMatrix * ↑z⁻¹)) *
          z := by rw [h, neg_neg]
    _ = (μ : E) • ((↑z⁻¹ * (z : Matrix n n E))ᴴ * Y.formMatrix * (↑z⁻¹ * (z : Matrix n n E))) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul, Matrix.mul_assoc,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg, smul_neg]
    _ = (μ : E) • Y.formMatrix := by simp

/-- A map with `F (Q w) = Q' (z w)` for a matrix `z` over `E` commutes with multiplication by
elements of `E`. -/
theorem map_scalarAction_of_forall_periodMap (Y : PolarizedPeriodMap D g ℓ V)
    (Y' : PolarizedPeriodMap D g' ℓ' V') {z : Matrix n n E} {F : V →L[ℂ] V'}
    (hF : ∀ w, F (Y.periodMap w) = Y'.periodMap (Φ.matrixAction z w)) (c : E) (v : V) :
    F (Y.scalarAction c v) = Y'.scalarAction c (F v) := by
  obtain ⟨w, rfl⟩ := Y.periodMap.surjective v
  rw [Y.scalarAction_periodMap, hF, hF, Y'.scalarAction_periodMap,
    ← CMType.matrixAction_mul_apply, ← CMType.matrixAction_mul_apply,
    (Matrix.scalar_commute c (fun _ ↦ Commute.all _ _) z).eq]

end TauCeti.PolarizedPeriodMap
