/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Disintegration.Continuous
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Conditioning on the value of a vector at every point

The conditional law of `D` given `U = u` is determined only for almost every `u`. This file
computes it at every `u`, in a situation where two continuous versions are available.

Let `ξ` be a random vector with a bounded continuous density `p`, independent of `V`, and let the
random vector `U` solve `a U = ξ + y V`, with `a` a linear automorphism. Given `V`, the vector `U`
has density `u ↦ |det a| p(a u - y V)`, so for `D = Ψ U V` with `Ψ` continuous in its first
argument, the weighted conditional law of `D` at `u` is given by
`h ↦ E[|det a| p(a u - y V) h(Ψ u V)]`. If on the other hand `U` has a continuous density `q`
and `D - R U` is independent of `U` for a continuous function `R` (a regression of `D` on `U`),
it is given by `h ↦ q(u) E[h(D - R U + R u)]`. Both depend continuously on `u`, so they agree for
every `u` and not only for almost every one.

For Gaussian vectors, `R` is the linear regression. The identity then evaluates the integrand of
the Kac–Rice formula at a fixed level, where a statement for almost every level is of no use.

## Main results

* `TauCeti.lintegral_abs_det_mul_comp_sub_mul_eq_mul_lintegral`: the two versions agree at
  every point.
-/

public section

open Function MeasureTheory ProbabilityTheory
open scoped CompactlySupported ENNReal NNReal

namespace TauCeti

variable {Ω 𝓧 E F : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The substitution `x = a u - c` in a lower integral. -/
private theorem lintegral_eq_lintegral_abs_det_mul_comp_sub (μ : Measure E) [μ.IsAddHaarMeasure]
    (a : E ≃L[ℝ] E) (c : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ u, ENNReal.ofReal |(a : E →L[ℝ] E).det| * f (a u - c) ∂μ := by
  have hdet : (a : E →L[ℝ] E).det ≠ 0 := a.toLinearEquiv.isUnit_det'.ne_zero
  have hm : Measurable fun u ↦ -c + a u := by fun_prop
  have hmap : μ.map (fun u ↦ -c + a u) =
      ENNReal.ofReal |((a : E →L[ℝ] E).det)⁻¹| • μ := Measure.map_affine_addHaar_eq_smul μ a (-c)
  have h : ∫⁻ u, f (a u - c) ∂μ = ENNReal.ofReal |((a : E →L[ℝ] E).det)⁻¹| * ∫⁻ x, f x ∂μ := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap, lintegral_map hf hm]
    simp only [neg_add_eq_sub]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hdet, abs_one,
    ENNReal.ofReal_one, one_mul]

/-- A bounded parametric lower integral over a finite measure is continuous when its integrand is.
-/
private theorem continuous_lintegral_of_le {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {P : Measure Ω} [IsFiniteMeasure P] {G : X → Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hG : ∀ x, AEMeasurable (G x) P) (hGC : ∀ x ω, G x ω ≤ C)
    (hGc : ∀ ω, Continuous (G · ω)) : Continuous fun x ↦ ∫⁻ ω, G x ω ∂P :=
  continuous_iff_continuousAt.2 fun x ↦ tendsto_lintegral_filter_of_dominated_convergence'
    (fun _ ↦ C) (.of_forall hG) (.of_forall fun x ↦ .of_forall (hGC x))
    (by simpa using ENNReal.mul_ne_top hC (measure_ne_top P _))
    (.of_forall fun ω ↦ (hGc ω).tendsto x)

/-- Bounded weights `W u`, measurable in `ω` and continuous in `u`. -/
private structure IsWeight (P : Measure Ω) (W : E → Ω → ℝ≥0∞) (C : ℝ≥0∞) : Prop where
  ne_top : C ≠ ∞
  aemeasurable (u : E) : AEMeasurable (W u) P
  le (u : E) (ω : Ω) : W u ω ≤ C
  continuous (ω : Ω) : Continuous (W · ω)

section Fiber

variable [NormedAddCommGroup F] [MeasurableSpace F] {P : Measure Ω} {W : E → Ω → ℝ≥0∞}
  {Φ : E → Ω → F} {C : ℝ≥0∞}

/-- The image of `W u • P` under `Φ u`, on the fibre `{u} × F` of `E × F`. -/
private noncomputable def fiberMeasure (P : Measure Ω) (W : E → Ω → ℝ≥0∞) (Φ : E → Ω → F) (u : E) :
    Measure (E × F) :=
  (P.withDensity (W u)).map fun ω ↦ (u, Φ u ω)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] in
private theorem lintegral_fiberMeasure (hW : IsWeight P W C) (hΦ : ∀ u, AEMeasurable (Φ u) P)
    (u : E) {H : E × F → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z ∂fiberMeasure P W Φ u = ∫⁻ ω, W u ω * H (u, Φ u ω) ∂P := by
  have h : AEMeasurable (fun ω ↦ (u, Φ u ω)) P := aemeasurable_const.prodMk (hΦ u)
  rw [fiberMeasure,
    lintegral_map' hH.aemeasurable (h.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ (hW.aemeasurable u) (hH.comp_aemeasurable h)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] in
private theorem isFiniteMeasure_fiberMeasure [IsFiniteMeasure P] (hW : IsWeight P W C) (u : E) :
    IsFiniteMeasure (fiberMeasure P W Φ u) := by
  have : IsFiniteMeasure (P.withDensity (W u)) := isFiniteMeasure_withDensity
    ((lintegral_mono (hW.le u)).trans_lt
      (by simpa using ENNReal.mul_lt_top hW.ne_top.lt_top (measure_lt_top P _))).ne
  unfold fiberMeasure
  infer_instance

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem continuous_lintegral_fiberMeasure [SecondCountableTopology E] [BorelSpace F]
    [IsFiniteMeasure P] (hW : IsWeight P W C) (hΦ : ∀ u, AEMeasurable (Φ u) P)
    (hΦc : ∀ ω, Continuous (Φ · ω)) (f : C_c(E × F, ℝ≥0)) :
    Continuous fun u ↦ ∫⁻ z, f z ∂fiberMeasure P W Φ u := by
  have hf : Measurable fun z ↦ (f z : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  simp only [lintegral_fiberMeasure hW hΦ _ hf]
  have hb (z : E × F) : (f z : ℝ≥0∞) ≤ nnDist f.toBoundedContinuousFunction 0 :=
    ENNReal.coe_le_coe.2
      (BoundedContinuousFunction.NNReal.upper_bound f.toBoundedContinuousFunction z)
  refine continuous_lintegral_of_le (ENNReal.mul_ne_top hW.ne_top ENNReal.coe_ne_top)
    (fun u ↦ (hW.aemeasurable u).mul (hf.comp_aemeasurable (aemeasurable_const.prodMk (hΦ u))))
    (fun u ω ↦ mul_le_mul' (hW.le u ω) (hb _)) fun ω ↦ ?_
  refine continuous_iff_continuousAt.2 fun u ↦ ENNReal.Tendsto.mul ((hW.continuous ω).tendsto u)
    (.inr ENNReal.coe_ne_top) ?_ (.inr ((hW.le u ω).trans_lt hW.ne_top.lt_top).ne)
  exact (ENNReal.continuous_coe.comp
    (f.continuous.comp (continuous_id.prodMk (hΦc ω)))).tendsto u

/-- Two continuous families of weighted laws which disintegrate the same measure on `E × F` agree
at every point. -/
private theorem lintegral_mul_comp_eq_of_disintegration [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [BorelSpace F] [IsFiniteMeasure P] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : Measure (E × F)}
    {W' : E → Ω → ℝ≥0∞} {Φ' : E → Ω → F} {C' : ℝ≥0∞} (hW : IsWeight P W C)
    (hW' : IsWeight P W' C') (hΦ : ∀ u, AEMeasurable (Φ u) P) (hΦ' : ∀ u, AEMeasurable (Φ' u) P)
    (hΦc : ∀ ω, Continuous (Φ · ω)) (hΦc' : ∀ ω, Continuous (Φ' · ω))
    (hρ : ∀ H : E × F → ℝ≥0∞, Measurable H →
      ∫⁻ z, H z ∂ρ = ∫⁻ u, ∫⁻ ω, W u ω * H (u, Φ u ω) ∂P ∂μ)
    (hρ' : ∀ H : E × F → ℝ≥0∞, Measurable H →
      ∫⁻ z, H z ∂ρ = ∫⁻ u, ∫⁻ ω, W' u ω * H (u, Φ' u ω) ∂P ∂μ)
    (u : E) {h : F → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, W u ω * h (Φ u ω) ∂P = ∫⁻ ω, W' u ω * h (Φ' u ω) ∂P := by
  have := FiniteDimensional.proper ℝ E
  have := FiniteDimensional.proper ℝ F
  have := isFiniteMeasure_fiberMeasure (Φ := Φ) hW
  have := isFiniteMeasure_fiberMeasure (Φ := Φ') hW'
  have key : fiberMeasure P W Φ = fiberMeasure P W' Φ' := by
    refine eq_of_continuous_lintegral_of_disintegration (μ := ρ) (ν := μ) (π := Prod.fst)
      (continuous_lintegral_fiberMeasure hW hΦ hΦc)
      (continuous_lintegral_fiberMeasure hW' hΦ' hΦc') (fun H hH ↦ ?_) fun H hH ↦ ?_
    · have hH' : Measurable fun z : E × F ↦ H (z.1, z) := by fun_prop
      rw [hρ _ hH']
      refine lintegral_congr fun u ↦ ?_
      exact (lintegral_fiberMeasure hW hΦ u (H := fun z ↦ H (u, z)) (by fun_prop)).symm
    · have hH' : Measurable fun z : E × F ↦ H (z.1, z) := by fun_prop
      rw [hρ' _ hH']
      refine lintegral_congr fun u ↦ ?_
      exact (lintegral_fiberMeasure hW' hΦ' u (H := fun z ↦ H (u, z)) (by fun_prop)).symm
  rw [← lintegral_fiberMeasure hW hΦ u (H := fun z ↦ h z.2) (by fun_prop), key,
    lintegral_fiberMeasure hW' hΦ' u (H := fun z ↦ h z.2) (by fun_prop)]

end Fiber

section Families

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] in
/-- The joint law of `U` and `D = Ψ U V`, when `a U = ξ + y V` for `ξ` of density `p`
independent of `V`: given `V`, the vector `U` has density `u ↦ |det a| p(a u - y V)`. -/
private theorem lintegral_comp_prodMk_eq_lintegral_level {P : Measure Ω} [IsFiniteMeasure P]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ξ U : Ω → E} {V : Ω → 𝓧} {D : Ω → F}
    (hV : AEMeasurable V P) {p : E → ℝ≥0∞} (hp : Measurable p)
    (hξ : HasLaw ξ (μ.withDensity p) P) (hind : IndepFun V ξ P) {a : E ≃L[ℝ] E} {y : 𝓧 → E}
    (hy : Measurable y) (hU : ∀ᵐ ω ∂P, a (U ω) = ξ ω + y (V ω)) {Ψ : E → 𝓧 → F}
    (hΨ : Measurable (uncurry Ψ)) (hD : ∀ᵐ ω ∂P, D ω = Ψ (U ω) (V ω)) {H : E × F → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ ω, H (U ω, D ω) ∂P = ∫⁻ u, ∫⁻ ω, ENNReal.ofReal |(a : E →L[ℝ] E).det| *
      p (a u - y (V ω)) * H (u, Ψ u (V ω)) ∂P ∂μ := by
  have := FiniteDimensional.proper ℝ E
  -- `(U, D)` as a function of `(V, ξ)`.
  let T : 𝓧 × E → E × F := fun z ↦ (a.symm (z.2 + y z.1), Ψ (a.symm (z.2 + y z.1)) z.1)
  have hT : Measurable T := by
    have h : Measurable fun z : 𝓧 × E ↦ a.symm (z.2 + y z.1) :=
      a.symm.continuous.measurable.comp (by fun_prop)
    exact h.prodMk (hΨ.comp (h.prodMk measurable_fst))
  have hUD : ∀ᵐ ω ∂P, H (U ω, D ω) = H (T (V ω, ξ ω)) := by
    filter_upwards [hU, hD] with ω h₁ h₂
    simp only [T, h₂, ← h₁, a.symm_apply_apply]
  have hL := hind.hasLaw_prod ⟨hV, rfl⟩ hξ
  have : IsFiniteMeasure (μ.withDensity p) := hξ.map_eq ▸ inferInstance
  have hW : Measurable fun z : E × 𝓧 ↦ ENNReal.ofReal |(a : E →L[ℝ] E).det| *
      p (a z.1 - y z.2) * H (z.1, Ψ z.1 z.2) :=
    (measurable_const.mul (hp.comp (by fun_prop))).mul
      (hH.comp (measurable_fst.prodMk (hΨ.comp (measurable_fst.prodMk measurable_snd))))
  calc
    _ = ∫⁻ z, H (T z) ∂(P.map V).prod (μ.withDensity p) := by
      rw [lintegral_congr_ae hUD]
      exact hL.lintegral_comp (hH.comp hT).aemeasurable
    _ = ∫⁻ v, ∫⁻ x, p x * H (T (v, x)) ∂μ ∂P.map V := by
      rw [lintegral_prod (fun z ↦ H (T z)) (hH.comp hT).aemeasurable]
      refine lintegral_congr fun v ↦ ?_
      exact lintegral_withDensity_eq_lintegral_mul _ hp ((hH.comp hT).comp measurable_prodMk_left)
    _ = ∫⁻ v, ∫⁻ u, ENNReal.ofReal |(a : E →L[ℝ] E).det| * p (a u - y v) *
          H (u, Ψ u v) ∂μ ∂P.map V := by
      refine lintegral_congr fun v ↦ ?_
      rw [lintegral_eq_lintegral_abs_det_mul_comp_sub μ a (y v)
        (f := fun x ↦ p x * H (T (v, x))) (hp.mul ((hH.comp hT).comp measurable_prodMk_left))]
      simp only [T, sub_add_cancel, a.symm_apply_apply, mul_assoc]
    _ = ∫⁻ u, ∫⁻ v, ENNReal.ofReal |(a : E →L[ℝ] E).det| * p (a u - y v) *
          H (u, Ψ u v) ∂P.map V ∂μ :=
      lintegral_lintegral_swap (hW.comp measurable_swap).aemeasurable
    _ = _ := lintegral_congr fun u ↦
      lintegral_map' (hW.comp measurable_prodMk_left).aemeasurable hV

omit [BorelSpace E] in
/-- The joint law of `U` and `D`, when `U` has density `q` and is independent of `D - R U`. -/
private theorem lintegral_comp_prodMk_eq_lintegral_residual
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure E} {U : Ω → E} {D : Ω → F}
    (hD : AEMeasurable D P) {q : E → ℝ≥0∞} (hq : Measurable q)
    (hU : HasLaw U (μ.withDensity q) P) {R : E → F} (hR : Measurable R)
    (hres : IndepFun (fun ω ↦ D ω - R (U ω)) U P) {H : E × F → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H (U ω, D ω) ∂P = ∫⁻ u, q u * ∫⁻ ω, H (u, D ω - R (U ω) + R u) ∂P ∂μ := by
  have := FiniteDimensional.proper ℝ E
  have := FiniteDimensional.proper ℝ F
  have hZ : AEMeasurable (fun ω ↦ D ω - R (U ω)) P :=
    hD.sub (hR.comp_aemeasurable hU.aemeasurable)
  have hL := hres.symm.hasLaw_prod hU ⟨hZ, rfl⟩
  have hG : Measurable fun z : E × F ↦ H (z.1, z.2 + R z.1) := hH.comp (by fun_prop)
  calc
    _ = ∫⁻ ω, H (U ω, D ω - R (U ω) + R (U ω)) ∂P := by simp only [sub_add_cancel]
    _ = ∫⁻ z, H (z.1, z.2 + R z.1) ∂(μ.withDensity q).prod (P.map fun ω ↦ D ω - R (U ω)) :=
      hL.lintegral_comp (f := fun z ↦ H (z.1, z.2 + R z.1)) hG.aemeasurable
    _ = ∫⁻ u, q u * ∫⁻ z, H (u, z + R u) ∂(P.map fun ω ↦ D ω - R (U ω)) ∂μ := by
      rw [lintegral_prod _ hG.aemeasurable]
      exact lintegral_withDensity_eq_lintegral_mul _ hq hG.lintegral_prod_right'
    _ = _ := by
      refine lintegral_congr fun u ↦ ?_
      rw [lintegral_map' (f := fun z ↦ H (u, z + R u))
        (hH.comp (by fun_prop)).aemeasurable hZ]

/-- **Conditioning on the value of a vector at every point.** Let `ξ` have a bounded continuous
density `p` and be independent of `V`, let `a U = ξ + y V` for a linear automorphism `a`, and let
`D = Ψ U V` with `Ψ` continuous in its first argument. If `U` has a continuous density `q` and
`D - R U` is independent of `U` for a continuous function `R`, then at every point `u`, and for
every measurable `h ≥ 0`,
`E[|det a| p(a u - y V) h(Ψ u V)] = q(u) E[h(D - R U + R u)]`.
Both sides are the density of `U` at `u` times the conditional mean of `h D` given `U = u`. -/
theorem lintegral_abs_det_mul_comp_sub_mul_eq_mul_lintegral {P : Measure Ω} [IsFiniteMeasure P]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ξ U : Ω → E} {V : Ω → 𝓧} {D : Ω → F}
    (hV : AEMeasurable V P) {p : E → ℝ≥0∞} (hp : Continuous p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hpC : ∀ x, p x ≤ C) (hξ : HasLaw ξ (μ.withDensity p) P) (hind : IndepFun V ξ P)
    {a : E ≃L[ℝ] E} {y : 𝓧 → E} (hy : Measurable y) (hU : ∀ᵐ ω ∂P, a (U ω) = ξ ω + y (V ω))
    {Ψ : E → 𝓧 → F} (hΨ : ∀ u, Measurable (Ψ u)) (hΨc : ∀ v, Continuous (Ψ · v))
    (hD : ∀ᵐ ω ∂P, D ω = Ψ (U ω) (V ω)) {q : E → ℝ≥0∞} (hq : Continuous q)
    (hUq : HasLaw U (μ.withDensity q) P) {R : E → F} (hR : Continuous R)
    (hres : IndepFun (fun ω ↦ D ω - R (U ω)) U P) (u : E) {h : F → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ENNReal.ofReal |(a : E →L[ℝ] E).det| * p (a u - y (V ω)) * h (Ψ u (V ω)) ∂P =
      q u * ∫⁻ ω, h (D ω - R (U ω) + R u) ∂P := by
  have := FiniteDimensional.proper ℝ E
  have := FiniteDimensional.proper ℝ F
  have hΨm : Measurable (uncurry Ψ) := measurable_uncurry_of_continuous_of_measurable hΨc hΨ
  have hDm : AEMeasurable D P := AEMeasurable.congr
    (hΨm.comp_aemeasurable (hUq.aemeasurable.prodMk hV)) (hD.mono fun ω hω ↦ hω.symm)
  have hZ : AEMeasurable (fun ω ↦ D ω - R (U ω)) P :=
    hDm.sub (hR.measurable.comp_aemeasurable hUq.aemeasurable)
  let W : E → Ω → ℝ≥0∞ := fun u ω ↦ ENNReal.ofReal |(a : E →L[ℝ] E).det| * p (a u - y (V ω))
  have hW : IsWeight P W (ENNReal.ofReal |(a : E →L[ℝ] E).det| * C) :=
    { ne_top := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
      aemeasurable u := (hp.measurable.comp_aemeasurable (by fun_prop)).const_mul _
      le u ω := mul_le_mul_right (hpC _) _
      continuous ω :=
        (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (hp.comp (by fun_prop)) }
  have hlevel {H : E × F → ℝ≥0∞} (hH : Measurable H) :=
    lintegral_comp_prodMk_eq_lintegral_level (μ := μ) hV hp.measurable hξ hind hy hU hΨm hD hH
  -- The density of `U` is the mean of the weights: the continuous versions agree.
  have hqW : q = fun u ↦ ∫⁻ ω, W u ω ∂P := by
    have hWcont := continuous_lintegral_of_le hW.ne_top hW.aemeasurable hW.le hW.continuous
    refine Measure.eq_of_ae_eq (μ := μ) (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      hq.measurable hWcont.measurable fun s hs _ ↦ ?_) hq hWcont
    have h₂ : ∫⁻ ω, s.indicator (1 : E → ℝ≥0∞) (U ω) ∂P = ∫⁻ u in s, q u ∂μ := by
      rw [hUq.lintegral_comp (by fun_prop), lintegral_indicator_one hs, withDensity_apply _ hs]
    rw [← h₂, hlevel (H := fun z ↦ s.indicator 1 z.1) (by fun_prop), ← lintegral_indicator hs]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ s <;> simp [hu, W]
  have hq' : IsWeight P (fun u _ ↦ q u) (ENNReal.ofReal |(a : E →L[ℝ] E).det| * C * P Set.univ) :=
    { ne_top := ENNReal.mul_ne_top hW.ne_top (measure_ne_top P _)
      aemeasurable u := aemeasurable_const
      le u _ := by
        rw [hqW, ← lintegral_const]
        exact lintegral_mono (hW.le u)
      continuous _ := hq }
  have hUD := hUq.aemeasurable.prodMk hDm
  have hconst (u : E) (g : Ω → ℝ≥0∞) : ∫⁻ ω, q u * g ω ∂P = q u * ∫⁻ ω, g ω ∂P :=
    lintegral_const_mul' _ _ (ne_top_of_le_ne_top hq'.ne_top
      (hqW ▸ (lintegral_mono (hW.le u)).trans_eq (lintegral_const _)))
  rw [← hconst]
  refine lintegral_mul_comp_eq_of_disintegration (μ := μ) (ρ := P.map fun ω ↦ (U ω, D ω)) hW hq'
    (Φ := fun u ω ↦ Ψ u (V ω)) (Φ' := fun u ω ↦ D ω - R (U ω) + R u)
    (fun u ↦ (hΨ u).comp_aemeasurable hV) (fun u ↦ hZ.add_const _) (fun ω ↦ hΨc _)
    (fun ω ↦ by fun_prop) (fun H hH ↦ ?_) (fun H hH ↦ ?_) u hh
  · rw [lintegral_map' hH.aemeasurable hUD, hlevel hH]
  · rw [lintegral_map' hH.aemeasurable hUD,
      lintegral_comp_prodMk_eq_lintegral_residual hDm hq.measurable hUq hR.measurable hres hH]
    simp only [hconst]

end Families

end TauCeti
