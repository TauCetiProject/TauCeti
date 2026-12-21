/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Haar
import TauCeti.MeasureTheory.Measure.Haar.Iterate
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact

/-!
# Field automorphisms preserve the Haar measures on the ideles

Let `L` be a number field and `σ` an automorphism of `L` over a subfield `K`. The maps `x ↦ σ • x`
and `x ↦ (σ • x)⁻¹` of the idele group `𝔸_L^×` preserve every Haar measure. In particular, in the
variable `(σ • x)⁻¹` as in `x`, the normalized measure `d^×x` is the product of its archimedean and
its finite factor. For the complex conjugation of a CM field, `(σ • x)⁻¹` is `(conj x)⁻¹`, the
variable on the dual side of Poisson's formula in Tate's integral.

## Main results

* `TauCeti.GlobalNumberFields.measurePreserving_idele_smul`,
  `TauCeti.GlobalNumberFields.measurePreserving_idele_smul_inv`: `x ↦ σ • x` and `x ↦ (σ • x)⁻¹`
  preserve every Haar measure on the ideles.
* `TauCeti.GlobalNumberFields.measurePreserving_prodUnits_ideleHaar`,
  `TauCeti.GlobalNumberFields.measurePreserving_prodUnits_smul_inv_ideleHaar`: the infinite and
  finite parts of `x`, and those of `(σ • x)⁻¹`, carry `d^×x` to `d^×x_∞ × d^×x_f`. These are the
  measure hypotheses of the unfolding theorems
  `TauCeti.GlobalNumberFields.integral_cutoffMeasure_tsum_unitEmbedding_mul` and
  `TauCeti.GlobalNumberFields.integral_cutoffMeasure_tsum_unitEmbedding_mul_smul_inv`.

## References

Adapted from `New.Exchange.measurePreserving_poissonVariable` and
`New.Exchange.exists_haar_ideleParts` in `src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of the
community Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis,
commit `bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There the
variable is `x` or `(conj x)⁻¹` for a CM field, and the measure on the finite ideles is only shown
to exist; here `σ` is any field automorphism and the two factors are the normalized measures.
-/

public section

open IsDedekindDomain MeasureTheory Measure NumberField
open scoped AdeleGaloisAction NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- **Field automorphisms preserve the Haar measures on the ideles**: for an automorphism `σ` of a
number field `L` over a subfield `K`, the map `x ↦ σ • x` preserves every Haar measure on
`𝔸_L^×`. -/
theorem measurePreserving_idele_smul (σ : L ≃ₐ[K] L) (μ : Measure (IdeleGroup (𝓞 L) L))
    [μ.IsHaarMeasure] : MeasurePreserving (fun x : IdeleGroup (𝓞 L) L ↦ σ • x) μ μ := by
  let D : IdeleGroup (𝓞 L) L ≃ₜ* IdeleGroup (𝓞 L) L :=
    { MulDistribMulAction.toMulEquiv _ σ with
      continuous_toFun := continuous_idele_smul σ
      continuous_invFun := continuous_idele_smul σ⁻¹ }
  have : CharZero K := (algebraMap K L).charZero_iff (algebraMap K L).injective |>.2 inferInstance
  have : FiniteDimensional K L := .right ℚ K L
  have : μ.Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have hσ : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  refine measurePreserving_mulEquiv_of_iterate_eq_id μ D hσ.orderOf_pos.ne' ?_
  -- `D` is the action of `σ` by definition.
  refine (smul_iterate σ (orderOf σ)).trans ?_
  rw [pow_orderOf_eq_one]
  exact funext (one_smul _)

/-- For an automorphism `σ` of a number field `L` over a subfield `K`, the map `x ↦ (σ • x)⁻¹`
preserves every Haar measure on `𝔸_L^×`. For the complex conjugation of a CM field it is
`x ↦ (conj x)⁻¹`. -/
theorem measurePreserving_idele_smul_inv (σ : L ≃ₐ[K] L) (μ : Measure (IdeleGroup (𝓞 L) L))
    [μ.IsHaarMeasure] : MeasurePreserving (fun x : IdeleGroup (𝓞 L) L ↦ (σ • x)⁻¹) μ μ :=
  have : μ.Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  (measurePreserving_inv μ).comp (measurePreserving_idele_smul σ μ)

variable (L) in
/-- The infinite and finite parts of an idele carry `d^×x` to the product of `d^×x_∞` and the Haar
measure `d^×x_f` giving `Ôˣ` mass one. -/
theorem measurePreserving_prodUnits_ideleHaar :
    MeasurePreserving (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing L) 𝔸ᶠ[L]) (ideleHaar L)
      ((infiniteIdeleHaar L).prod
        (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 L) L))) :=
  ⟨(map_continuous _).measurable, map_ideleHaar L⟩

/-- For an automorphism `σ` of a number field `L` over a subfield `K`, the infinite and finite
parts of `(σ • x)⁻¹` carry `d^×x` to the product of `d^×x_∞` and the Haar measure `d^×x_f` giving
`Ôˣ` mass one. For the complex conjugation of a CM field, `(σ • x)⁻¹` is `(conj x)⁻¹`. -/
theorem measurePreserving_prodUnits_smul_inv_ideleHaar (σ : L ≃ₐ[K] L) :
    MeasurePreserving
      (fun x : IdeleGroup (𝓞 L) L ↦
        ContinuousMulEquiv.prodUnits (InfiniteAdeleRing L) 𝔸ᶠ[L] (σ • x)⁻¹) (ideleHaar L)
      ((infiniteIdeleHaar L).prod
        (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 L) L))) :=
  (measurePreserving_prodUnits_ideleHaar L).comp (measurePreserving_idele_smul_inv σ (ideleHaar L))

end TauCeti.GlobalNumberFields
