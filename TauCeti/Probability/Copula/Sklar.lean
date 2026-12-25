/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Copula.Basic
import TauCeti.MeasureTheory.Constructions.Pi.Iic
import TauCeti.Probability.Cdf.DistributionalTransform

/-!
# Sklar's theorem

A copula of a law `ν` on `ι → ℝ`, for a finite index type `ι`, is a copula `C` with
`H(x) = C(F₁(x₁), …, F_d(x_d))`, where `H` is the joint distribution function of `ν` and the `F i`
are its marginal distribution functions (`TauCeti.IsCopulaOf`). Sklar's theorem says that copulas
separate the dependence between the coordinates from their margins: every law has a copula, every
copula and every choice of margins come from a law, and the copula is unique when the margins are
continuous.

A law with a copula `C` is recovered from `C` and its margins: it is the image of `C` under the
quantile functions of the margins (`TauCeti.IsCopulaOf.map_quantile_eq`). For continuous margins
the distribution functions invert the quantile functions, and uniqueness follows.

## Main statements

* `TauCeti.exists_isCopulaOf`: every law on `ι → ℝ` has a copula;
* `TauCeti.IsCopula.map_eval_map_quantile` and `TauCeti.IsCopula.isCopulaOf_map_quantile`: for a
  copula `C` and laws `μ i` on `ℝ`, the image of `C` under `u ↦ ((μ i).quantile (u i))ᵢ` has
  margins `μ i`, and `C` is a copula of it;
* `TauCeti.IsCopulaOf.map_quantile_eq`: a law is the image of any of its copulas under the quantile
  functions of its margins;
* `TauCeti.isCopulaOf_iff_eq_map_cdf`: when the marginal distribution functions `F i` of `ν` are
  continuous, the law of `(F i (y i))ᵢ` under `ν` is the only copula of `ν`.

## References

* P. Embrechts, F. Lindskog and A. McNeil, *Modelling dependence with copulas and applications
  to risk management*, preprint, ETH Zürich, 10 September 2001
  (people.math.ethz.ch/~embrecht/ftp/copchapter.pdf), Thm 2.2, p. 4.
* L. Rüschendorf, *On the distributional transform, Sklar's theorem, and the empirical copula
  process*, J. Statist. Plann. Inference 139 (2009), 3921-3927, doi:10.1016/j.jspi.2009.05.030,
  for the proof of existence by the distributional transform.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {ι : Type*} [Finite ι] {C ν : Measure (ι → ℝ)}

/-! ### Existence -/

/-- **Sklar's theorem, existence.** Every law `ν` on `ι → ℝ` has a copula, whether or not its
margins have atoms. -/
theorem exists_isCopulaOf (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] :
    ∃ C : Measure (ι → ℝ), IsCopulaOf C ν := by
  set U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hmargin (i : ι) : IsProbabilityMeasure (ν.map fun y ↦ y i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  -- One uniform variable serves the distributional transforms of all coordinates.
  let T (p : (ι → ℝ) × ℝ) (i : ι) : ℝ := (ν.map fun y ↦ y i).distributionalTransform (p.1 i, p.2)
  have hpair (i : ι) : MeasurePreserving (fun p : (ι → ℝ) × ℝ ↦ (p.1 i, p.2)) (ν.prod U)
      ((ν.map fun y ↦ y i).prod U) :=
    ((measurable_pi_apply i).measurePreserving ν).prod (.id U)
  have hT : Measurable T := Measurable.of_eval fun i ↦
    (Measure.measurable_distributionalTransform _).comp (hpair i).measurable
  refine ⟨(ν.prod U).map T, isCopulaOf_iff.2 ⟨isCopula_iff.2
    ⟨(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance, fun i ↦ ?_⟩,
      fun x ↦ ?_⟩⟩
  · rw [Measure.map_map (measurable_pi_apply i) hT]
    exact ((Measure.measurePreserving_distributionalTransform _).comp (hpair i)).map_eq
  · have hae : T ⁻¹' Iic (fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) =ᵐ[ν.prod U]
        Iic x ×ˢ univ := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [ae_all_iff.2 fun i ↦ (hpair i).quasiMeasurePreserving.ae
        (Measure.ae_distributionalTransform_le_cdf_iff (ν.map fun y ↦ y i) (x i))] with p hp
      simp only [mem_preimage, mem_Iic, Pi.le_def, mem_prod, mem_univ, and_true]
      exact forall_congr' hp
    rw [map_measureReal_apply hT measurableSet_Iic, measureReal_congr hae, measureReal_prod_prod,
      probReal_univ, mul_one]

/-! ### The converse -/

/-- Almost every point for a copula has all its coordinates strictly between `0` and `1`. -/
theorem IsCopula.ae_mem_Ioo (hC : IsCopula C) : ∀ᵐ u ∂C, ∀ i, u i ∈ Ioo (0 : ℝ) 1 := by
  refine ae_all_iff.2 fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable ?_
  rw [hC.map_eval i, ← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

/-- The image of a copula under the quantile functions of laws `μ i` has `i`-th margin `μ i`. -/
theorem IsCopula.map_eval_map_quantile (hC : IsCopula C) (μ : ι → Measure ℝ) (i : ι)
    [IsProbabilityMeasure (μ i)] :
    (C.map fun u i ↦ (μ i).quantile (u i)).map (fun y ↦ y i) = μ i := by
  rw [Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  exact ((μ i).measurePreserving_quantile.comp ⟨measurable_pi_apply i,
    (hC.map_eval i).trans restrict_Ioo_eq_restrict_Icc.symm⟩).map_eq

/-- The joint distribution function of the image of a copula `C` under the quantile functions of
laws `μ i` is `x ↦ C(cdf (μ i) (x i))ᵢ`. -/
theorem IsCopula.measureReal_map_quantile_Iic (hC : IsCopula C) (μ : ι → Measure ℝ) (x : ι → ℝ) :
    (C.map fun u i ↦ (μ i).quantile (u i)).real (Iic x) =
      C.real (Iic fun i ↦ cdf (μ i) (x i)) := by
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hC.ae_mem_Ioo] with u hu
  exact forall_congr' fun i ↦ Measure.quantile_le_iff _ (hu i).1 (hu i).2

/-- **Sklar's theorem, converse.** For a copula `C` and laws `μ i` on `ℝ`, `C` is a copula of its
image under the quantile functions of the `μ i`, a law with margins `μ i`
(`TauCeti.IsCopula.map_eval_map_quantile`). -/
theorem IsCopula.isCopulaOf_map_quantile (hC : IsCopula C) (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsCopulaOf C (C.map fun u i ↦ (μ i).quantile (u i)) := by
  refine isCopulaOf_iff.2 ⟨hC, fun x ↦ ?_⟩
  simp only [hC.map_eval_map_quantile, hC.measureReal_map_quantile_Iic]

/-! ### Uniqueness -/

/-- A law is the image of any of its copulas under the quantile functions of its margins. -/
theorem IsCopulaOf.map_quantile_eq [IsFiniteMeasure ν] (h : IsCopulaOf C ν) :
    C.map (fun u i ↦ (ν.map fun y ↦ y i).quantile (u i)) = ν := by
  have := h.isCopula.isProbabilityMeasure
  refine Measure.ext_pi_of_Iic fun x ↦ (measureReal_eq_measureReal_iff).1 ?_
  rw [h.isCopula.measureReal_map_quantile_Iic, h.measureReal_Iic]

/-- **Sklar's theorem, uniqueness.** If the marginal distribution functions `F i` of a law `ν` are
continuous, then `C` is a copula of `ν` exactly when it is the law of `(F i (y i))ᵢ` under `ν`. -/
theorem isCopulaOf_iff_eq_map_cdf [IsProbabilityMeasure ν]
    (hF : ∀ i, Continuous (cdf (ν.map fun y ↦ y i))) :
    IsCopulaOf C ν ↔ C = ν.map fun y i ↦ cdf (ν.map fun z ↦ z i) (y i) := by
  have key {D : Measure (ι → ℝ)} (hD : IsCopulaOf D ν) :
      D = ν.map fun y i ↦ cdf (ν.map fun z ↦ z i) (y i) := by
    have hcdf : Measurable fun (y : ι → ℝ) i ↦ cdf (ν.map fun z ↦ z i) (y i) :=
      Measurable.of_eval fun i ↦ (hF i).measurable.comp (measurable_pi_apply i)
    have hid : (D.map fun u i ↦ (ν.map fun y ↦ y i).quantile (u i)).map
        (fun y i ↦ cdf (ν.map fun z ↦ z i) (y i)) = D := by
      rw [Measure.map_map hcdf (by fun_prop)]
      refine (Measure.map_congr ?_).trans Measure.map_id
      filter_upwards [hD.isCopula.ae_mem_Ioo] with u hu
      exact funext fun i ↦ Measure.cdf_quantile _ (hF i) (hu i).1 (hu i).2
    rw [hD.map_quantile_eq] at hid
    exact hid.symm
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨D, hD⟩ := exists_isCopulaOf ν
  exact key hD ▸ hD

end TauCeti
