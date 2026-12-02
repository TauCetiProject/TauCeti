/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.Contragredient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.ChangeOfVariables

/-!
# Fourier transforms of adelic linear dilations

Precomposing a Schwartz–Bruhat function on `𝔸[K] ⊗[K] V` with an adelic linear automorphism `g`
keeps it in the Schwartz–Bruhat space. In the Fourier transform, `g` acts on the frequency by
its inverse adjoint for the pairing, and the pushforward of Haar measure contributes the inverse
idele norm of `det g`. The transform identity is the change of variables used to deduce dilated
Poisson summation from its undilated form.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

open Function MeasureTheory NumberField
open scoped NumberField.AdeleRing TensorProduct NNReal

namespace TauCeti.GlobalNumberFields

variable {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The Schwartz–Bruhat space on `V_𝔸` is stable under every adelic linear automorphism. -/
theorem comp_linearEquiv_mem_adeleTensorSchwartzBruhat
    (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V))
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    f ∘ g ∈ adeleTensorSchwartzBruhat K V := by
  let b := Module.finBasis K V
  let e := (b.baseChange 𝔸[K]).equivFun
  rw [mem_adeleTensorSchwartzBruhat_iff b]
  convert comp_linearEquiv_mem_adelePiSchwartzBruhat ((e.symm.trans g).trans e)
    ((mem_adeleTensorSchwartzBruhat_iff b).1 hf) using 1
  funext x
  simp only [comp_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, e]

variable [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

/-- For an adelic linear automorphism `g`, the transform of `f ∘ g` is the transform of `f`
evaluated at the contragredient of `g` for the base-changed pairing, multiplied by
`|det g|_𝔸⁻¹`. The identity holds for any additive Haar normalization and any additive character,
without an integrability hypothesis. -/
theorem fourierIntegral_baseChange_comp_linearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (ψ : AddChar 𝔸[K] Circle)
    (μ : Measure (𝔸[K] ⊗[K] V)) [μ.IsAddHaarMeasure] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V))
    (f : 𝔸[K] ⊗[K] V → E) (y : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral ψ μ (B.baseChange 𝔸[K]) (f ∘ g) y =
      ((ideleNorm (LinearEquiv.det g) : ℝ≥0) : ℝ)⁻¹ •
        VectorFourier.fourierIntegral ψ μ (B.baseChange 𝔸[K]) f
          ((B.baseChange 𝔸[K]).pairingContragredient (B.bijective_flip_baseChange hB) g y) := by
  let B𝔸 := B.baseChange 𝔸[K]
  let g' := B𝔸.pairingContragredient (B.bijective_flip_baseChange hB) g
  let H (x : 𝔸[K] ⊗[K] V) := ψ (-B𝔸 x (g' y)) • f x
  have hg : MeasurableEmbedding g := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph,
      LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology] using
        g.toContinuousLinearEquivOfIsModuleTopology.toHomeomorph.measurableEmbedding
  have h := hg.integral_map (μ := μ) H
  rw [μ.map_linearEquiv_addHaar_adeleTensor g, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.coe_inv] at h
  have hpair (x : 𝔸[K] ⊗[K] V) : B𝔸 (g x) (g' y) = B𝔸 x y :=
    B𝔸.apply_pairingContragredient (B.bijective_flip_baseChange hB) g x y
  simpa only [H, hpair, g', B𝔸, comp_apply, VectorFourier.fourierIntegral] using h.symm

end TauCeti.GlobalNumberFields
