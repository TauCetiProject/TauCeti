/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.LinearAlgebra.Dual.Contragredient.Pairing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.ChangeOfVariables

/-!
# Fourier transforms of adelic linear dilations

Precomposition by an adelic linear automorphism `g` on `𝔸[K] ⊗[K] V` acts in the Fourier transform
by the inverse adjoint of `g` for the pairing, together with the inverse idele norm of `det g`
from the pushforward of Haar measure. This change of variables gives dilated Poisson summation
from its undilated form.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

open Function MeasureTheory NumberField
open scoped NumberField.AdeleRing TensorProduct NNReal

namespace TauCeti.GlobalNumberFields

variable {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

/-- For an adelic linear automorphism `g`, the transform of `f ∘ g` is the transform of `f`
evaluated at the contragredient of `g` for the pairing `L` with bijective flip, multiplied by
`|det g|_𝔸⁻¹`. The identity holds for any additive Haar normalization and any additive character,
without an integrability hypothesis. -/
theorem fourierIntegral_comp_linearEquiv
    {W E : Type*} [AddCommGroup W] [Module 𝔸[K] W] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ψ : AddChar 𝔸[K] Circle) (μ : Measure (𝔸[K] ⊗[K] V)) [μ.IsAddHaarMeasure]
    (L : (𝔸[K] ⊗[K] V) →ₗ[𝔸[K]] W →ₗ[𝔸[K]] 𝔸[K]) (hL : Function.Bijective L.flip)
    (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (f : 𝔸[K] ⊗[K] V → E) (y : W) :
    VectorFourier.fourierIntegral ψ μ L (f ∘ g) y =
      ((ideleNorm (LinearEquiv.det g) : ℝ≥0) : ℝ)⁻¹ •
        VectorFourier.fourierIntegral ψ μ L f (L.pairingContragredient hL g y) := by
  let g' := L.pairingContragredient hL g
  let H (x : 𝔸[K] ⊗[K] V) := ψ (-L x (g' y)) • f x
  have hg : MeasurableEmbedding g := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph,
      LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology] using
        g.toContinuousLinearEquivOfIsModuleTopology.toHomeomorph.measurableEmbedding
  have h := hg.integral_map (μ := μ) H
  rw [μ.map_linearEquiv_addHaar_adeleTensor g, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.coe_inv] at h
  have hpair (x : 𝔸[K] ⊗[K] V) : L (g x) (g' y) = L x y :=
    L.apply_pairingContragredient hL g x y
  simpa only [H, hpair, g', comp_apply, VectorFourier.fourierIntegral] using h.symm

end TauCeti.GlobalNumberFields
