/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar

/-!
# Change of variables on adelic vector spaces

For an adelic linear automorphism of `𝔸[K] ⊗[K] V`, the multiplier on the pushforward of
additive Haar measure is the inverse idele norm of its determinant. This is the intrinsic
form of the matrix change of variables, e.g. for computing the Fourier transform of a dilation.
-/

public section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing TensorProduct NNReal ENNReal

namespace MeasureTheory.Measure

variable {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [TopologicalSpace (𝔸[K] ⊗[K] V)]
  [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)] [MeasurableSpace (𝔸[K] ⊗[K] V)]
  [BorelSpace (𝔸[K] ⊗[K] V)]

/-- Pushing additive Haar measure on an adelic vector space through an adelic linear
isomorphism divides it by the idele norm of the determinant. -/
theorem map_linearEquiv_addHaar_adeleTensor (μ : Measure (𝔸[K] ⊗[K] V)) [μ.IsAddHaarMeasure]
    (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) :
    μ.map g = (TauCeti.GlobalNumberFields.ideleNorm (LinearEquiv.det g) : ℝ≥0)⁻¹ • μ := by
  classical
  let ι := Fin (Module.finrank K V)
  let b : Module.Basis ι 𝔸[K] (𝔸[K] ⊗[K] V) := (Module.finBasis K V).baseChange 𝔸[K]
  let e := b.equivFun
  let E := TauCeti.ModuleTopology.equivFunHomeomorph b
  let G := (e.symm.trans g).trans e
  let M := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv G)
  have hM : ∀ x, (M : Matrix ι ι 𝔸[K]) *ᵥ x = G x := by
    intro x
    rw [← Matrix.mulVecLin_apply, ← Matrix.GeneralLinearGroup.toLin_apply,
      MulEquiv.apply_symm_apply, LinearMap.GeneralLinearGroup.coe_ofLinearEquiv]
  have hdet : Matrix.GeneralLinearGroup.det M = LinearEquiv.det g := by
    -- The value field of the bundled matrix determinant is the ordinary determinant.
    have hval : (GeneralLinearGroup.det M : 𝔸[K]) = (M : Matrix ι ι 𝔸[K]).det := rfl
    rw [← Units.val_inj, LinearEquiv.coe_det, hval, ← LinearMap.det_toLin']
    have hlin : Matrix.toLin' (M : Matrix ι ι 𝔸[K]) = G.toLinearMap := LinearMap.ext hM
    rw [hlin, ← LinearEquiv.coe_det, LinearEquiv.det_conj, LinearEquiv.coe_det]
  let ν := μ.map E
  have hE : ⇑E = e := funext (TauCeti.ModuleTopology.equivFunHomeomorph_apply b)
  have : ν.IsAddHaarMeasure := by
    dsimp only [ν]
    rw [hE]
    exact AddEquiv.isAddHaarMeasure_map μ e.toAddEquiv
      (TauCeti.ModuleTopology.continuous_equivFun b)
      (TauCeti.ModuleTopology.continuous_equivFun_symm b)
  have hg : Measurable g := (IsModuleTopology.continuous_of_linearMap g.toLinearMap).measurable
  have hcomp : ((M : Matrix ι ι 𝔸[K]) *ᵥ ·) ∘ E = E ∘ g := by
    funext x
    simp only [hE, Function.comp_apply, hM, G, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
  have hM_meas : Measurable ((M : Matrix ι ι 𝔸[K]) *ᵥ ·) := by
    simp only [hM]
    exact (IsModuleTopology.continuous_of_linearMap G.toLinearMap).measurable
  -- Compare after pushing both measures into the same coordinates.
  have hscale := map_mulVec_addHaar_adeleRing ν M
  dsimp only [ν] at hscale
  rw [hdet, Measure.map_map hM_meas E.continuous.measurable, hcomp,
    ← Measure.map_map E.continuous.measurable hg,
    ← Measure.map_smul _ E.continuous.measurable.aemeasurable] at hscale
  exact E.measurableEmbedding.map_injective hscale

end MeasureTheory.Measure
