/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Translate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# Gluing a Floer cylinder at the output end of the input-exchange family

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Far out on the output end, `K_c` is `H_∞(t) dt` in the end chart
`ζ ↦ φ'_∞(ζ) + (c, 0)` recentred at `c`. Let `u` solve the Floer equation of `K_c` on `S`,
converging along the recentred output end to an orbit `x`, and let `v` be a Floer cylinder breaking
off there. Gluing the broken configuration corrects the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end
(`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the height `R - 1` of the recentred end and
the translate `v(s - 2R, t)` beyond `R + 1`, to an actual solution of the Floer equation of `K_c`,
by the Newton iteration along a family of approximate solutions
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`) for the
cylindrical metric `ρ (ds² + dt²)` of `S` and `2 < p < ∞`. This file supplies its inputs at the
recentred output end, uniformly in `R`, and the resulting gluing theorems.

* **The recentred end as a band chart.** The band chart of the output end translated by `(c, 0)`
  (`TauCeti.ConformalBandChart.translate`) is the recentred end chart
  (`TauCeti.Floer.positiveEndBandChart_translate_chart`), with the conformal scale `r` of the
  output end chart. On the part `s ≥ 0` of the recentred end, `π ≤ r √ρ`
  (`TauCeti.Floer.pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight`) and
  `ρ r² ≤ 160π²`
  (`TauCeti.Floer.cylindricalWeight_positiveEndBandChart_translate_chart_mul_sq_scale_le`), in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction`.
* **A bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded on `S` independently of
  `R` (in the namespace `TauCeti.Floer`,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le`).
  Below the neck `w_R` is `u`; beyond it, read in the recentred chart, `w_R` is the pre-glued map of
  `u` read there and `v` (`TauCeti.Floer.preglue`), whose derivative is bounded uniformly in `R`
  (`TauCeti.Floer.exists_eventually_forall_norm_fderiv_preglue_le`), and `π ≤ r √ρ` converts the
  bound back to the metric.
* **A small defect**: `ρ^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)` for every `p`, by
  the theorem in the namespace `TauCeti.SymplecticForm`
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange`.
  Translated by `(c, 0)`, the data and `w_R` beyond the height `2` of the recentred end are the
  pair-of-pants data and the pre-glued pair of pants of `z ↦ u(z + (c, 0))` at the output end, so
  the Floer operator there is the scaled end error of the fixed end
  (`TauCeti.SymplecticForm.scaledEndError`, `TauCeti.SymplecticForm.norm_scaledEndError_le`),
  which vanishes off the neck `[R - 1, R + 1] × [0, 1]` and is `O(e^{-κ R})` on it. The change of
  variables along the translated band chart
  (`TauCeti.ConformalBandChart.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator`)
  then gives the bound.
* **Gluing.** Given right inverses of the linearized operator
  `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` (`TauCeti.SymplecticForm.floerConformalW1pOperator`)
  of norm at most `C₁` for every large `R`, some `ξ ∈ W^{1,p}_0(S)` of norm at most `C' e^{-κ R}`
  makes `w_R + ξ` a solution of the Floer equation of `K_c` in jet form almost everywhere on `S`
  (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_exchange`), and for
  `C^ℓ` data, `1 ≤ ℓ ≤ ∞`, a classical `C^ℓ` solution of it lies within `C'' e^{-κ R}` of `w_R` at
  every point (`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange`, in
  the same namespace). These are the counterparts for the input-exchange family of the gluing
  theorems at a fixed end of the pair of pants,
  `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add` and
  `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`.

**Regular pieces.** The uniformly bounded right inverses on `W^{1,p}_0(S)`, `p > 2`, hold when `u`
and `v` are regular: if `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have
bounded right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R`
(in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd`). So gluing a
Floer cylinder at the output end of a regular member of the input-exchange family gives classical
solutions near the pre-glued maps
(`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange_of_regular`, in the
same namespace).

The target is a symplectic vector space.

## Main results

In the namespace `TauCeti.Floer`:

* `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le`: the
  `t`-derivative of the map pre-glued at the recentred output end in the cylindrical metric is
  bounded uniformly in the gluing parameter.

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange`:
  its pre-gluing error for the input-exchange datum is `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)`.
* `exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_exchange`: given
  uniformly bounded right inverses, it is within `C' e^{-κ R}` of a weak solution.
* `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange`: for `C^ℓ` data,
  it is within `C' e^{-κ R}` of a classical `C^ℓ` solution.
* `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange_of_regular`: the
  same conclusion when `u` and `v` are regular, their linearized operators on `W^{1,p}` having
  bounded right inverses.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

open Real

/-! ### The derivative of the map pre-glued at the recentred output end -/

/-- A map differentiable on `S` with derivative at most `B` in the cylindrical metric is, read in
the output end chart recentred at `c ∈ [0, 1]` at a point `ζ` with `ζ.1 > 0`, differentiable with
derivative at most `26π B`. -/
private theorem differentiableAt_and_norm_fderiv_comp_positiveEndChart_inf_add_le {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {u : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) {B : ℝ}
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    DifferentiableAt ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) ζ ∧
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) ζ‖ ≤ 26 * π * B := by
  have hS : positiveEndChart inf ζ + (c, 0) ∈ thricePuncturedSphereReal :=
    positiveEndChart_inf_add_mem_thricePuncturedSphereReal ((abs_of_nonneg hc₀).trans_le hc₁) hζ
  have hdu : DifferentiableAt ℝ u (positiveEndChart inf ζ + (c, 0)) :=
    hu.differentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)
  exact ⟨hdu.comp ζ (((contDiff_positiveEndChart inf 1).differentiable one_ne_zero ζ).add_const
    (c, 0)), norm_fderiv_comp_positiveEndChart_inf_add_le hc₀ hc₁ hζ.le hdu (huB _ hS)⟩

/-- **The `t`-derivative of the map pre-glued at the recentred output end is bounded uniformly in
the gluing parameter.** Let `0 ≤ c ≤ 1`, let `u` be differentiable on `S` with derivative at most
`B` in the cylindrical metric `ρ (ds² + dt²)`, let `v` be differentiable with derivative at most
`B`, of period one in `t`, and let `x` be a loop of period one with derivative `X`. Suppose that `u`
read in the output end chart recentred at `c`, `ζ ↦ u(φ'_∞(ζ) + (c, 0))`, converges to `x` in `C¹`
as `s → ∞`, and `v` to `x` in `C⁰` as `s → -∞`, at an exponential rate, uniformly for
`t ∈ [0, 1]`. Then the `t`-derivative of the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued
at the recentred output end, measured in the cylindrical metric, is bounded on `S` by a constant
independent of every large gluing parameter `R`. This is the counterpart at the recentred output
end of `TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`. -/
theorem exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : DifferentiableOn ℝ u thricePuncturedSphereReal)
    (hv : Differentiable ℝ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ}
    (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (0, 1)‖ ≤
        B' := by
  set Φ := (positiveEndBandChart inf).translate (c, 0)
  have hΦ : Φ.chart = fun ζ ↦ positiveEndChart inf ζ + (c, 0) :=
    positiveEndBandChart_translate_chart inf (c, 0)
  -- Beyond the height `R - 1` of the recentred end, the pre-glued map read in the recentred chart
  -- is the pre-glued map of `u` read there, whose derivative is at most `26π B`.
  have hUφ {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :=
    differentiableAt_and_norm_fderiv_comp_positiveEndChart_inf_add_le hc₀ hc₁ hu huB hζ
  obtain ⟨D', hD'⟩ := exists_eventually_forall_norm_fderiv_preglue_le hx
    (fun _ hζ ↦ (hUφ hζ).1) hv hκ (fun _ hζ ↦ (hUφ hζ).2) hvB hux hdux hvx
  refine ⟨max B (D' / π), ?_⟩
  filter_upwards [hD', eventually_ge_atTop 2] with R hR hR2 z hz
  set z' := z - ((c, 0) : ℝ × ℝ)
  rcases lt_or_ge (positiveEndCoord inf z').1 (R - 1) with hlt | hge
  · -- Below the neck the pre-glued map is `u`.
    refine le_max_of_le_left ?_
    rw [(preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt (x := x) (u := u) (v := v)
      (by linarith) hlt).fderiv_eq, ← smul_apply]
    refine (le_opNorm _ _).trans ?_
    simpa using huB z hz
  · -- Beyond it, read `z` in the recentred end chart at a point `ζ` with angular coordinate in
    -- `[0, 1)`.
    refine le_max_of_le_right ?_
    have hz' : Complex.equivRealProdCLM.symm z' ≠ inf.endCenter :=
      inf.ne_endCenter_of_endSign_mul_re_endCoord_pos (by rw [← fst_positiveEndCoord]; linarith)
    set ζ := endBandCoord inf z' with hζ
    have hζz : Φ.chart ζ = z := by
      rw [hΦ]
      beta_reduce
      rw [positiveEndChart_endBandCoord inf hz', sub_add_cancel]
    have hπ : π ≤ Φ.scale ζ * √(cylindricalWeight (Φ.chart ζ)) :=
      pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight
        ((abs_of_nonneg hc₀).trans_le hc₁) (by rw [hζ, endBandCoord_apply]; linarith)
    rw [← hζz]
    refine (Φ.norm_inv_smul_fderiv_apply_le_norm_fderiv_comp_chart_div _ ζ
      (Real.sqrt_nonneg _)).trans ?_
    -- In the recentred chart the pre-glued map is the pre-glued map of `u` read there and `v`.
    have hW : preglueAffineEnd c 1 inf x u v R ∘ Φ.chart = fun y ↦
        preglue x (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) v R (y - (R, 0)) := by
      have h := preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart (c := (c : ℂ))
        (q := inf) (u := u) one_ne_zero hxp hvp (by linarith : (1 : ℝ) ≤ R)
      simpa only [comp_def, TauCeti.Complex.realChart_ofReal_add_one_mul, hΦ] using h
    rw [hW, fderiv_comp_sub]
    have hDζ := hR ζ (by rw [hζ, endBandCoord_apply]; exact hge)
      (Ico_subset_Icc_self (endBandCoord_mem inf z').2)
    exact div_le_div₀ ((norm_nonneg _).trans hDζ) hDζ pi_pos hπ

end Floer


namespace SymplecticForm

open Floer Real

variable [FiniteDimensional ℝ V] {H : Puncture → ℝ → V → ℝ} {c : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-! ### The pre-gluing error -/

/-- **The Floer operator on the recentred output end, read in the recentred chart.** For
`0 ≤ c ≤ 1`, beyond the height `max R₁ 2` of the output end recentred at `c`, where the structures
are `J_e(t)` and the input-exchange datum is the translated pair-of-pants datum, the Floer operator
`F'` of the end data along `w` read in the recentred chart is `a F - b J_e F` for the Floer operator
`F` of the input-exchange datum along `w` and `(a, b) = dφ'_∞ (1, 0)`. -/
private theorem floerOperator_comp_positiveEndChart_inf_add_eq_of_le (ω : SymplecticForm V)
    (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1)
    (hw : DifferentiableAt ℝ w (positiveEndChart inf ζ + (c, 0))) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) ((fun z ↦ w (z + (c, 0))) ∘ positiveEndChart inf)
        ζ =
      (fderiv ℝ (positiveEndChart inf) ζ (1, 0)).1 •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) w
            (positiveEndChart inf ζ + (c, 0)) -
        (fderiv ℝ (positiveEndChart inf) ζ (1, 0)).2 • Je ζ.2 (w (positiveEndChart inf ζ + (c, 0)))
          (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) w
            (positiveEndChart inf ζ + (c, 0))) := by
  -- Translated by `(c, 0)`, the data are the pair-of-pants data beyond the height `max R₁ 2` of
  -- the output end, where the transformation law of the end chart applies.
  have hK : ∀ z ∈ thricePuncturedSphereReal, max R₁ 2 ≤ (positiveEndCoord inf z).1 →
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm (z + (c, 0))) x 1) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm (z + (c, 0))) x
            Complex.I) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I :=
    fun _ _ hz ↦ exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁
      (by linarith [le_max_right R₁ 2])
  have h := ω.floerOperator_comp_positiveEndChart_eq_of_le (q := inf)
    (J := fun z ↦ J (z + (c, 0))) hH hHs (fun ζ' hζ' ↦ hJeq ζ' ((le_max_left _ _).trans hζ')) hK
    ((max_eq_left (le_max_right R₁ 2)).le.trans hζ) (w := fun z ↦ w (z + (c, 0)))
    (hw.comp (positiveEndChart inf ζ) (differentiableAt_id.add_const ((c, 0) : ℝ × ℝ)))
  rwa [ω.floerOperator_comp_add_right (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) w (c, 0)
    (positiveEndChart inf ζ)] at h

/-- Beyond the height `max R₁ 2` of the output end recentred at `c ∈ [0, 1]`, a `C¹` solution `u`
of the Floer equation of the input-exchange datum, read in the recentred chart, solves the
cylindrical equation of the end. -/
private theorem floerOperator_comp_positiveEndChart_inf_add_eq_zero_of_le (ω : SymplecticForm V)
    (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H inf p.2) ((fun z ↦ u (z + (c, 0))) ∘ positiveEndChart inf)
      ζ = 0 := by
  have hS := positiveEndChart_inf_add_mem_thricePuncturedSphereReal
    ((abs_of_nonneg hc₀).trans_le hc₁) (by linarith [le_max_right R₁ 2] : 0 < ζ.1)
  have hud := (hu.differentiableOn one_ne_zero _ hS).differentiableAt
    (isOpen_thricePuncturedSphereReal.mem_nhds hS)
  rw [floerOperator_comp_positiveEndChart_inf_add_eq_of_le ω hH hHs hc₀ hc₁ hJeq hζ hud, huF _ hS]
  simp

/-- At the point `φ'_∞(ζ) + (c, 0)` beyond the height `max R₁ 2` of the output end recentred at
`c ∈ [0, 1]`, the conformal scale `λ` of the end chart times the Floer operator of the
input-exchange datum along the map `w_R` pre-glued at the recentred output end is the scaled end
error of `w_R` read in the recentred chart, which is the pre-glued pair of pants of the translate
`z ↦ u(z + (c, 0))` read in the end chart. -/
private theorem positiveEndChartScale_smul_floerOperator_preglueAffineEnd_eq_scaledEndError
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {R : ℝ} (hR1 : 1 ≤ R) {ζ : ℝ × ℝ}
    (hζ : max R₁ 2 ≤ ζ.1) :
    positiveEndChartScale inf ζ •
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R) (positiveEndChart inf ζ + (c, 0)) =
      scaledEndError ω inf (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
        (positiveEndHamiltonian H inf)
        (preglueEnd inf x (fun z ↦ u (z + (c, 0))) v R ∘ positiveEndChart inf) ζ := by
  have hS := positiveEndChart_inf_add_mem_thricePuncturedSphereReal
    ((abs_of_nonneg hc₀).trans_le hc₁) (by linarith [le_max_right R₁ 2] : 0 < ζ.1)
  have hwd : DifferentiableAt ℝ (preglueAffineEnd c 1 inf x u v R)
      (positiveEndChart inf ζ + (c, 0)) :=
    ((contDiffOn_preglueAffineEnd_inf one_ne_zero hx hxp hv hvp hR1
      isOpen_thricePuncturedSphereReal hu).contDiffAt
        (isOpen_thricePuncturedSphereReal.mem_nhds hS)).differentiableAt one_ne_zero
  have hwc : (fun y ↦ preglueAffineEnd c 1 inf x u v R (y + (c, 0))) =
      preglueEnd inf x (fun z ↦ u (z + (c, 0))) v R :=
    funext fun y ↦ by rw [preglueAffineEnd_eq_preglueEnd_sub c, add_sub_cancel_right]
  have h := positiveEndChartScale_smul_eq_scaledEndError ω inf
    (floerOperator_comp_positiveEndChart_inf_add_eq_of_le ω hH hHs hc₀ hc₁ hJeq hζ hwd)
  rwa [hwc] at h

/-- **The pre-gluing error on `S`, read in the recentred chart.** For `R ≥ max R₁ 2 + 2`, at every
point `z` of `S` the Floer operator of the input-exchange datum along the map `w_R` pre-glued at
the output end recentred at `c` is `λ⁻¹ 1_N Φ` read in the band coordinates of the recentred end,
where `N = [R - 1, R + 1] × [0, 1]` is the neck and `Φ` is the scaled end error of `w_R` read in
the recentred chart: below the neck `w_R` agrees with `u`, and beyond it the end error vanishes. -/
private theorem floerOperator_exchangePerturbation_preglueAffineEnd_eq_inv_smul_indicator
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {R : ℝ} (hR : max R₁ 2 + 2 ≤ R) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R) z =
      (positiveEndChartScale inf (endBandCoord inf (z - (c, 0))))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
          (scaledEndError ω inf (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian H inf)
            (preglueEnd inf x (fun z ↦ u (z + (c, 0))) v R ∘ positiveEndChart inf))
          (endBandCoord inf (z - (c, 0))) := by
  have hR1 : 1 ≤ R := by linarith [le_max_right R₁ 2]
  set ζ := endBandCoord inf (z - (c, 0)) with hζ
  have hζ1 : ζ.1 = (positiveEndCoord inf (z - (c, 0))).1 := by rw [hζ, endBandCoord_apply]
  have hζ2 : ζ.2 ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (endBandCoord_mem inf _).2
  have hsc := positiveEndChartScale_pos inf ζ
  rcases lt_or_ge ζ.1 (R - 1) with hlt | hge
  · -- Below the neck `w_R` agrees with `u` near `z`, and `F(u) = 0`.
    have hN : ζ ∉ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.1.1]
    rw [indicator_of_notMem hN, smul_zero, ω.floerOperator_congr_of_eventuallyEq _ _ _
      (preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt hR1 (by rwa [← hζ1]))]
    exact huF z hz
  -- Beyond it, `z` is the point `φ'_∞(ζ) + (c, 0)` of the recentred end, where `λ F(w_R)` is `Φ ζ`.
  have hz' : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ inf.endCenter :=
    inf.ne_endCenter_of_endSign_mul_re_endCoord_pos
      (by rw [← fst_positiveEndCoord, ← hζ1]; linarith [le_max_right R₁ 2])
  have hφ : positiveEndChart inf ζ + (c, 0) = z := by
    rw [positiveEndChart_endBandCoord inf hz', sub_add_cancel]
  have hΦ := positiveEndChartScale_smul_floerOperator_preglueAffineEnd_eq_scaledEndError ω hH hHs
    hc₀ hc₁ hJeq hx hxp hu hv hvp hR1 (ζ := ζ) (by linarith [le_max_right R₁ 2])
  rw [hφ] at hΦ
  by_cases hζN : ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hζN, ← hΦ, smul_smul, inv_mul_cancel₀ hsc.ne', one_smul]
  rw [indicator_of_notMem hζN, smul_zero]
  -- Beyond the neck the Floer operator of the end data along `w_R` read in the recentred chart
  -- is that of the translate of `v`, which vanishes; so does `λ F(w_R)`.
  have h' : R + 1 < ζ.1 := lt_of_not_ge fun h' ↦ hζN ⟨⟨hge, h'⟩, hζ2⟩
  have hFc : ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2)
      (preglueEnd inf x (fun z ↦ u (z + (c, 0))) v R ∘ positiveEndChart inf) ζ = 0 := by
    rw [preglueEnd_eq_preglueEndChart]
    exact ω.floerOperator_preglueEndChart_comp_eq_zero (isEndChart_positiveEndChart inf)
      (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (positiveEndHamiltonian H inf) hR1
      hxp hvp
      (fun _ hζ' _ ↦
        floerOperator_comp_positiveEndChart_inf_add_eq_zero_of_le ω hH hHs hc₀ hc₁ hJeq hu huF hζ')
      hvF (by linarith) hζ2 fun h ↦ by linarith [h.2]
  simpa [scaledEndError_def, hFc, hsc.ne'] using hΦ

/-- **The pre-gluing error on `S`, read back from the neck of the recentred end.** There is a
constant `c'` such that for every large `R` the scaled end error `Φ_R` of the map `w_R` pre-glued at
the output end recentred at `c` is continuous on the neck `N = [R - 1, R + 1] × [0, 1]` and bounded
there by `c' e^{-κ R}`, and `F(w_R)` is almost everywhere `λ⁻¹ 1_N Φ_R` read in the band coordinates
of the recentred end. -/
private theorem exists_eventually_floerOperator_exchangePerturbation_preglueAffineEnd_ae_eq
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s)) :
    ∃ c', ∀ᶠ R in atTop,
      ContinuousOn (scaledEndError ω inf (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
          (positiveEndHamiltonian H inf)
          (preglueEnd inf x (fun z ↦ u (z + (c, 0))) v R ∘ positiveEndChart inf))
          (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
          ‖scaledEndError ω inf (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian H inf)
            (preglueEnd inf x (fun z ↦ u (z + (c, 0))) v R ∘ positiveEndChart inf) ζ‖ ≤
              c' * exp (-(κ * R))) ∧
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v R) =ᵐ[volume.restrict thricePuncturedSphereReal]
          fun z ↦ (positiveEndChartScale inf (endBandCoord inf (z - (c, 0))))⁻¹ •
            (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
              (scaledEndError ω inf (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
                (positiveEndHamiltonian H inf)
                (preglueEnd inf x (fun z ↦ u (z + (c, 0))) v R ∘ positiveEndChart inf))
              (endBandCoord inf (z - (c, 0))) := by
  set Je' : ℝ → V → V →L[ℝ] V := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap
  have hH' := contDiff_uncurry_positiveEndHamiltonian hHs
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH'.of_le (by norm_num)) hx
  -- On the part `s > 0` of the recentred chart, the translate of `u` read in the end chart is `C¹`.
  have hU (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) :
      ContDiffAt ℝ 1 ((fun z ↦ u (z + (c, 0))) ∘ positiveEndChart inf) ζ := by
    have hS := positiveEndChart_inf_add_mem_thricePuncturedSphereReal
      ((abs_of_nonneg hc₀).trans_le hc₁) hζ
    exact ((hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).comp
      (positiveEndChart inf ζ) (contDiffAt_id.add (contDiffAt_const (c := ((c, 0) : ℝ × ℝ))))).comp
      ζ (contDiff_positiveEndChart inf 1).contDiffAt
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_le inf (J := Je')
    (T := max R₁ 2) (u := fun z ↦ u (z + (c, 0))) hH' hJe hx hxp hκ
    ((eventually_gt_atTop 0).mono fun s hs t _ ↦ (hU (s, t) hs).differentiableAt one_ne_zero)
    hux hdux
    (fun _ hζ ↦ floerOperator_comp_positiveEndChart_inf_add_eq_zero_of_le ω hH hHs hc₀ hc₁ hJeq
      hu huF hζ.1.out.le)
    (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero (s, t)) hvx hdvx hvp fun z _ ↦ hvF z
  obtain ⟨M, hM⟩ := exists_eventually_norm_le_preglueEnd_comp (q := inf)
    (u := fun z ↦ u (z + (c, 0))) hJe hx₁.continuous hxp hvp hκ hux hvx
  refine ⟨(1 + max M 0) * C', ?_⟩
  filter_upwards [hC', hM, eventually_ge_atTop (max R₁ 2 + 2)] with R hR hMR hRT
  have hR1 : 1 ≤ R := by linarith [le_max_right R₁ 2]
  -- The pre-glued map of the translate of `u`, read in the end chart, is `C¹` on `s > 0`.
  have hWC : ContDiffOn ℝ 1
      (preglueEnd inf x (fun z ↦ u (z + (c, 0))) v R ∘ positiveEndChart inf) {ζ | 0 < ζ.1} :=
    fun ζ hζ ↦ by
    rw [preglueEnd_comp_positiveEndChart hxp hvp hR1]
    refine ((contDiffAt_preglue hx₁.contDiffAt ?_ hv.contDiffAt).comp ζ
      (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
    rw [sub_add_cancel]
    exact hU ζ hζ
  refine ⟨(continuousOn_scaledEndError ω inf hJe (hH'.of_le (by norm_num))
      (isOpen_lt continuous_const continuous_fst) hWC).mono fun ζ hζ ↦
        (by linarith [hζ.1.1, le_max_right R₁ 2] : (0 : ℝ) < ζ.1),
    fun ζ hζ ↦ (norm_scaledEndError_le ω inf Je' _ _ ((hMR ζ hζ).trans (le_max_left M 0))).trans ?_,
    ae_restrict_of_forall_mem isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦
      floerOperator_exchangePerturbation_preglueAffineEnd_eq_inv_smul_indicator ω hH hHs hc₀ hc₁
        hJeq hx₁ hxp hu huF hv hvp hvF hRT hz⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hR ζ ⟨by simp only [mem_Ioi]; linarith [hζ.1.1], hζ.2⟩)
    (by positivity)

/-- **The pre-gluing error at the output end of the input-exchange family in `Lᵖ` of the
cylindrical metric.** For `0 ≤ c ≤ 1`, let `H_∞` be a `C²` Hamiltonian of period one, and let `J` be
almost complex structures equal to a continuous family `J_e(t)` beyond the height `R₁` of the output
end recentred at `c`, read in the chart `ζ ↦ φ'_∞(ζ) + (c, 0)`. Let `u` be `C¹` on `S` and solve
there the Floer equation of the member `c` of the input-exchange family
`TauCeti.Floer.exchangePerturbation H c`, with `u` read in the recentred chart converging to a
one-periodic orbit `x` of the end Hamiltonian `H'_∞` in `C¹` at the exponential rate `κ > 0`, and
let `v` be a `C¹` Floer cylinder of period one in `t` for `(J_e, H'_∞)` converging to `x` at the
same rate as `s → -∞`. Then for every exponent `p` and every large `R` the Floer operator of the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end, measured in the
cylindrical metric `ρ (ds² + dt²)` of `S`, is exponentially small: `ρ^(-1/2) F(w_R)` lies in
`Lᵖ(S, ρ ds dt)` with norm at most `C' e^{-κ R}`. This is the counterpart at the recentred output
end of the estimate at a fixed end of the pair of pants, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`. -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    (p : ℝ≥0∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          C' * exp (-(κ * R)) := by
  obtain ⟨c', hc'⟩ := exists_eventually_floerOperator_exchangePerturbation_preglueAffineEnd_ae_eq ω
    hH hHs hc₀ hc₁ hJe hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx
  refine ⟨(320 * π ^ 2) ^ p.toReal⁻¹ * (c' / π), ?_⟩
  filter_upwards [hc', eventually_ge_atTop 2] with R ⟨hcont, hbd, hae⟩ hR
  set N := Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  have hN : MeasurableSet N := measurableSet_Icc.prod measurableSet_Icc
  have hN2 : StripSobolev.stripMeasure N = ENNReal.ofReal 2 := by
    rw [StripSobolev.stripMeasure_Icc_prod_Icc]
    ring_nf
  have hc0 : 0 ≤ c' * exp (-(κ * R)) :=
    (norm_nonneg _).trans (hbd (R, 0) ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩)
  -- On the neck, `π ≤ λ √ρ` and `ρ λ² ≤ 160π²` for the band chart of the recentred end.
  obtain ⟨h₁, h₂⟩ :=
    ConformalBandChart.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator
    ((positiveEndBandChart inf).translate (c, 0)) measurable_cylindricalWeight.aemeasurable hN
    (by rw [hN2]; exact ENNReal.ofReal_ne_top)
    (a := π) (b := 160 * π ^ 2) pi_pos
    (fun ζ hζ ↦ pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight
      ((abs_of_nonneg hc₀).trans_le hc₁) (by linarith [hζ.1.1]))
    (fun ζ hζ ↦ cylindricalWeight_positiveEndBandChart_translate_chart_mul_sq_scale_le hc₀ hc₁
      (by linarith [hζ.1.1]))
    (hcont.aestronglyMeasurable hN) hbd
    (by simpa only [ConformalBandChart.translate_scale, ConformalBandChart.translate_bandCoord,
      positiveEndBandChart_scale, positiveEndBandChart_bandCoord] using hae) p
  have he : (320 * π ^ 2) ^ p.toReal⁻¹ * (c' / π) * exp (-(κ * R)) =
      (320 * π ^ 2) ^ p.toReal⁻¹ * (c' * exp (-(κ * R)) / π) := by
    ring
  have hK : 0 ≤ (320 * π ^ 2) ^ p.toReal⁻¹ := by positivity
  refine ⟨h₁, ENNReal.toReal_le_of_le_ofReal
    (he ▸ mul_nonneg hK (div_nonneg hc0 pi_pos.le)) (h₂.trans_eq ?_)⟩
  rw [hN2, ← ENNReal.ofReal_mul (by positivity),
    show 160 * π ^ 2 * 2 = 320 * π ^ 2 by ring,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul hK, he]

/-! ### Gluing -/

/-- **Gluing a Floer cylinder at the output end of the input-exchange family, given uniformly
bounded right inverses.** For `0 ≤ c ≤ 1`, let `u` be a `C¹` solution on `S` of the Floer equation
of the member `c` of the input-exchange family `TauCeti.Floer.exchangePerturbation H c`, for
structures `J` equal to `J_e(t)` beyond the height `R₁` of the output end recentred at `c`, with `u`
read in the recentred chart `ζ ↦ φ'_∞(ζ) + (c, 0)` converging in `C¹` at the exponential rate
`κ > 0` to a one-periodic orbit `x` of the end Hamiltonian `H'_∞`, and let `v` be a `C¹` Floer
cylinder of the end data, of period one in `t`, converging to `x` at the same rate as `s → -∞`; let
the derivatives of `u` in the cylindrical metric `ρ (ds² + dt²)` and of `v` be bounded. Let
`2 < p < ∞`, and let the data satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`. Suppose that for every
large `R` the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end has a right inverse of
norm at most `C₁`. Then for every large `R` there is `ξ ∈ W^{1,p}_0(S)` of norm at most
`C' e^{-κ R}` such that `w_R + ξ` solves the Floer equation of the member `c` in jet form, read in
the orthonormal frame of the cylindrical metric, almost everywhere on `S`. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_exchange
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          (J z (preglueAffineEnd c 1 inf x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z
            (preglueAffineEnd c 1 inf x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 := by
  -- The `t`-derivative of `w_R` in the cylindrical metric is bounded uniformly in `R`, and its
  -- defect is `O(e^{-κ R})`.
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le
    hc₀ hc₁ hx hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB
    hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange
      ω hH hHs hc₀ hc₁ hJe hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ω.exists_eventually_exists_norm_le_ae_floerConformal_add (G' := fun _ ↦ G') hκ ?_ hB' hp
    hpt hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K)
    (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact (contDiffOn_preglueAffineEnd_inf (n := 0) one_ne_zero (contDiff_zero.2 hxc) hxp
    (hv.of_le (by norm_num)) hvp hR1 isOpen_thricePuncturedSphereReal
    (hu.of_le (by norm_num))).continuousOn

/-- **Gluing a Floer cylinder at the output end of the input-exchange family gives classical
solutions.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_exchange`,
with `1 ≤ ℓ ≤ ∞`, let moreover `u` and `v` be of class `C^ℓ`, the Hamiltonians `H_q` of class
`C^(ℓ+1)` and of period one, and the structures `J` of class `C^ℓ` on `S × V`. Suppose that for
every large `R` the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end has a right inverse of
norm at most `C₁`. Then for every large `R` there is a map `w`, of class `C^ℓ` on `S`, which solves
the Floer equation of the member `c` of the input-exchange family at every point of `S` and lies
within `C' e^{-κ R}` of `w_R` at every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ (ℓ + 1) (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) w z =
            0) ∧
      ∀ z, ‖w z - preglueAffineEnd c 1 inf x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  have hHs2 : ContDiff ℝ 2 (uncurry (H inf)) := (hHs inf).of_le (WithTop.coe_le_coe.2 h2)
  -- The input-exchange datum is of class `C^(ℓ+1)` on `S`.
  have hKℓ (w : ℂ) : ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x w)
      (thricePuncturedSphereReal ×ˢ univ) :=
    contDiffOn_uncurry_exchangePerturbation (n := ℓ + 1) hH hHs c w
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le
    hc₀ hc₁ hx hxp ((hu.of_le hℓ').differentiableOn one_ne_zero)
    ((hv.of_le hℓ').differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange
      ω (hH inf) hHs2 hc₀ hc₁ hJe hJeq hx hxp (hu.of_le hℓ') huF (hv.of_le hℓ') hvp hvF hκ hux
      hdux hvx hdvx p
  -- The orbit `x` is as regular as the end Hamiltonian, so `w_R` is `C^ℓ` on `S`.
  have hxℓ : ContDiff ℝ ℓ x := (ω.contDiff_of_hasDerivAt_hamiltonianVectorField
    (contDiff_uncurry_positiveEndHamiltonian (hHs inf)) hx).of_le le_self_add
  refine ω.exists_eventually_exists_floerOperator_eq_zero (G' := fun _ ↦ G') hℓ hκ ?_ hB' hp hpt
    hCF hJℓ (fun _ ↦ hKℓ 1) (fun _ ↦ hKℓ Complex.I) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L
    (fun _ ↦ hG) (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact contDiffOn_preglueAffineEnd_inf one_ne_zero hxℓ hxp hv hvp hR1
    isOpen_thricePuncturedSphereReal hu


/-- **Gluing a Floer cylinder at the output end of the input-exchange family from regular pieces.**
Under the hypotheses of
`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange`, with the end
structures `J_e(t)` of class `C¹` and of period one, and essentially bounded coefficients of the
linearized operators along `u` and `v`, suppose instead of uniformly bounded right inverses along
the pre-glued maps that `u` and `v` are regular: the linearized operators
`D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ`
have bounded right inverses. Then for every large `R` there is a map `w`, of class `C^ℓ` on `S`,
which solves the Floer equation of the member `c` of the input-exchange family at every point of
`S` and lies within `C' e^{-κ R}` of the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the
recentred output end at every point of the plane. The right inverses along `w_R` are those of
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd`. This is the
counterpart at the recentred output end of the input-exchange family of
`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ (ℓ + 1) (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {Qu : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) w z =
            0) ∧
      ∀ z, ‖w z - preglueAffineEnd c 1 inf x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 := by
    have : (2 : ℕ∞) ≤ ℓ + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ ℓ + 1 := by gcongr
    exact_mod_cast this
  have hS (z) (hz : z ∈ thricePuncturedSphereReal) (y : V) :
      thricePuncturedSphereReal ×ˢ univ ∈ 𝓝 (z, y) :=
    prod_mem_nhds (isOpen_thricePuncturedSphereReal.mem_nhds hz) univ_mem
  have hKℓ (w : ℂ) : ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x w)
      (thricePuncturedSphereReal ×ˢ univ) :=
    contDiffOn_uncurry_exchangePerturbation (n := ℓ + 1) hH hHs c w
  -- Beyond the height `max R₁ 2` of the recentred output end, the recentred chart stays in `S`,
  -- where `u` solves the Floer equation, and the data are the translated pair-of-pants data.
  have hmem {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) :
      positiveEndChart inf ζ + (c, 0) ∈ thricePuncturedSphereReal :=
    positiveEndChart_inf_add_mem_thricePuncturedSphereReal ((abs_of_nonneg hc₀).trans_le hc₁)
      (by linarith [le_max_right R₁ 2])
  -- The regular pieces give uniformly bounded right inverses along the pre-glued maps.
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd ω hH
      ((hHs inf).of_le h2) hc₀ hc₁ hJe hJep
      (fun z hz y ↦ (hJℓ.contDiffAt (hS z hz y)).of_le hℓ') (le_max_right R₁ 2)
      (fun ζ hζ ↦ hJeq ζ ((le_max_left R₁ 2).trans hζ))
      (fun z hz y ↦ ((hKℓ 1).contDiffAt (hS z hz y)).of_le h2)
      (fun z hz y ↦ ((hKℓ Complex.I).contDiffAt (hS z hz y)).of_le h2)
      (fun ζ hζ ↦ exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁
        (by rw [fst_positiveEndCoord_positiveEndChart]; linarith [le_max_right R₁ 2]))
      hx hxp (hu.of_le hℓ')
      (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _ (hmem hζ))) (hv.of_le hℓ')
      hvp hvF hvBv hκ hux hdux hvx hdvx hM hp.le hpt hQu hQv
  exact exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange ω hℓ hH hHs
    hc₀ hc₁ hJe.continuous hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hp hpt hJℓ
    hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

end SymplecticForm

end TauCeti
