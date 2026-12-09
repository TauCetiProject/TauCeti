/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Error
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Newton
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# Gluing a Floer cylinder to the end of a Floer pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
end `q` converges exponentially to a one-periodic orbit `x`, and let `v` be a Floer cylinder
breaking off that end at `x`. Gluing the broken configuration `(u, v)` corrects the pre-glued pair
of pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`), which is `u` up to the height
`R - 1` of the end `q` and the translate `v(s - 2R, t)` beyond `R + 1`, to an actual solution, by
the Newton iteration for the cylindrical metric `ρ (ds² + dt²)` of `S`
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`, for the cylindrical
weight `ρ = TauCeti.Floer.cylindricalWeight` and `2 < p < ∞`). Its inputs must be uniform in `R`:

* **a small defect**: `ρ^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)` (in the namespace
  `TauCeti.SymplecticForm`,
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`);
* **a bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded independently of `R`
  (`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`), which
  this file proves;
* **uniformly bounded right inverses** of the linearized operator
  `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`
  (`TauCeti.SymplecticForm.floerConformalW1pOperator`), which is a hypothesis here. They exist,
  under the hypotheses of the `W^{1,2}` result (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`), when the
  operators of the pieces `u` and `v` on `W^{1,p}` have bounded right inverses (in the namespace
  `TauCeti.SymplecticForm`,
  `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`).

The main result, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, is the resulting conditional
gluing theorem: if `D_{w_R}` has right inverses of norm at most `C₁` for every large `R`, then for
every large `R` some `ξ ∈ W^{1,p}_0(S)` of norm at most `C' e^{-κ R}` makes `w_R + ξ` a solution
of the Floer equation in jet form, read in the orthonormal frame of the cylindrical metric, almost
everywhere on `S`. The uniform right inverses on `W^{1,2}_0(S)` and on `W^{1,p}_0(S)` are in
the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd` and
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`.

**Classical glued pairs of pants.** By elliptic regularity for the Floer equation in the orthonormal
frame (`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_ae_floerConformal`), which needs
no equation for the reference map `w_R`, these weak solutions are classical: for data of class
`C^ℓ`, `1 ≤ ℓ ≤ ∞`, with Hamiltonians of class `C^(ℓ+1)`, the map `w_R + ξ` is of class `C^ℓ` on
`S`, solves the Floer equation at every point of `S`, and is within `C'' e^{-κ R}` of `w_R` at every
point, by the bound of the continuous representative of `ξ` by its `W^{1,p}` norm (in the namespace
`TauCeti.SymplecticForm`, `exists_eventually_exists_floerOperator_eq_zero_preglueEnd`). This is the
pair-of-pants counterpart of the cylinder theorem
`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue`.

**Regular pieces.** The uniformly bounded right inverses hold when `u` and `v` are regular: if
`D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right
inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R` (in the
namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`). So gluing a Floer
cylinder to the end of a regular pair of pants gives classical Floer pairs of pants near the
pre-glued ones (`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`, in the
same namespace).

**The derivative in an end chart.** The derivative in the cylindrical metric and the derivative in
an end chart `φ'_q` control each other: `ρ^(-1/2) ‖∂t w‖ ≤ ‖d(w ∘ φ'_q)‖ / 2π`
(`TauCeti.Floer.norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_positiveEndChart_div`), and a
derivative bounded by `B` in the metric gives `‖d(w ∘ φ'_q)‖ ≤ 10π B` on the part `s ≥ 0` of the
end (`TauCeti.Floer.norm_fderiv_comp_positiveEndChart_le`), both in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction`.

**The bound on the derivative.** Below the height `R - 1` the pre-glued map is `u`, whose
derivative is bounded in the metric by hypothesis. Beyond it, read `w_R` in the end chart, at a
point with angular coordinate in `[0, 1)`: there it is the pre-glued map
`TauCeti.Floer.preglue x (u ∘ φ'_q) v R` translated by `R`, whose derivative differs from the
derivative `(σ, τ) ↦ τ x'(t)` of the stationary cylinder by the corresponding differences for
`u ∘ φ'_q` and `v`, and by the derivative of the cutoff times `‖u ∘ φ'_q - x‖` and `‖v - x‖` on
the neck (`TauCeti.Floer.norm_fderiv_preglue_sub_le`, `TauCeti.Floer.norm_fderiv_preglue_le`).
These are bounded independently of `R` by the convergence of `u ∘ φ'_q` and `v` to `x`, which also
bounds `x'` on `[0, 1]` (`TauCeti.Floer.exists_eventually_forall_norm_fderiv_preglue_le`).

**The punctures.** The Newton iteration requires a bound on `ρ^(-1/2) ∂t w` at every point of the
plane, including the two punctures `0` and `1`, where `w_R` is not a solution and its derivative,
if any, need not be bounded in `R`. On the pair of pants the iteration therefore needs the bound on
`S` only (in the namespace `TauCeti.SymplecticForm`,
`exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Newton`): it is applied to a map equal to
`w` on `S` whose derivative vanishes at the punctures.

## Main results

* `TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`: the
  `t`-derivative of the pre-glued pair of pants in the cylindrical metric is bounded uniformly in
  the gluing parameter.
* `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`: given
  uniformly bounded right inverses of `D_{w_R}` on `W^{1,p}_0(S)`, the pre-glued pair of pants is
  within `C' e^{-κ R}` of a solution of the Floer equation, for every large `R`.
* `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`: under the
  same hypotheses and for `C^ℓ` data, for every large `R` a classical `C^ℓ` Floer pair of pants lies
  within `C' e^{-κ R}` of the pre-glued pair of pants at every point.
* In the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_error` and
  `exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_error`: the same two conclusions
  for data that may depend on the gluing parameter, taking the pre-gluing error estimate as a
  hypothesis; the two theorems above, and the gluing of a continuation cylinder into an end, are
  derived from them.
* `exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`, in the namespace
  `TauCeti.SymplecticForm`: the classical conclusion without the right-inverse hypothesis along
  `w_R`, when `u` and `v` are regular, their linearized operators on `W^{1,p}` having bounded
  right inverses.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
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

/-! ### The derivative of the pre-glued pair of pants -/

/-- A map differentiable on `S` with derivative at most `B` in the cylindrical metric is, read in
the end chart `φ'_q` at a point `ζ` with `ζ.1 > 0`, differentiable with derivative at most
`10π B`. -/
private theorem differentiableAt_and_norm_fderiv_comp_positiveEndChart_le {q : Puncture}
    {u : ℝ × ℝ → V} (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) {B : ℝ}
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    DifferentiableAt ℝ (u ∘ positiveEndChart q) ζ ∧
      ‖fderiv ℝ (u ∘ positiveEndChart q) ζ‖ ≤ 10 * π * B := by
  have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζ
  have hdu : DifferentiableAt ℝ u (positiveEndChart q ζ) :=
    hu.differentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)
  exact ⟨hdu.comp ζ (hasFDerivAt_positiveEndChart q ζ).differentiableAt,
    norm_fderiv_comp_positiveEndChart_le q hζ.le hdu (huB _ hS)⟩

/-- **The `t`-derivative of the pre-glued pair of pants is bounded uniformly in the gluing
parameter.** Let `u` be differentiable on `S` with derivative at most `B` in the cylindrical metric
`ρ (ds² + dt²)`, let `v` be differentiable with derivative at most `B`, of period one in `t`, and
let `x` be a loop of period one with derivative `X`. Suppose that `u ∘ φ'_q` converges to `x` in
`C¹` as `s → ∞`, and `v` to `x` in `C⁰` as `s → -∞`, at an exponential rate, uniformly for
`t ∈ [0, 1]`. Then the `t`-derivative of the pre-glued pair of pants
`w_R = preglueEnd q x u v R`, measured in the cylindrical metric, is bounded on `S` by a constant
independent of every large gluing parameter `R`. This is the bound on `ρ^(-1/2) ∂t w` that the
Newton iteration on the pair of pants
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal`)
takes. -/
theorem exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le {q : Puncture}
    {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) (hv : Differentiable ℝ v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ} (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1)‖ ≤ B' := by
  -- Beyond the height `R - 1` the pre-glued map, read in the end chart, is the pre-glued map of
  -- `u ∘ φ'_q`, whose derivative is at most `10π B` on the end.
  have huφ {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :=
    differentiableAt_and_norm_fderiv_comp_positiveEndChart_le (q := q) hu huB hζ
  obtain ⟨D', hD'⟩ := exists_eventually_forall_norm_fderiv_preglue_le hx
    (fun _ hζ ↦ (huφ hζ).1) hv hκ (fun _ hζ ↦ (huφ hζ).2) hvB hux hdux hvx
  refine ⟨max B (D' / (2 * π)), ?_⟩
  filter_upwards [hD', eventually_ge_atTop 2] with R hR hR2 z hz
  have hzc := ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q
  rcases lt_or_ge (positiveEndCoord q z).1 (R - 1) with hlt | hge
  · -- Below the neck the pre-glued map is `u`.
    refine le_max_of_le_left ?_
    rw [(preglueEnd_eventuallyEq_of_lt (x := x) (v := v) hzc hlt).fderiv_eq, ← smul_apply]
    refine (le_opNorm _ _).trans ?_
    simpa using huB z hz
  · -- Beyond it, read `z` in the end chart at a point `ζ` with angular coordinate in `[0, 1)`.
    refine le_max_of_le_right ?_
    set ζ := endBandCoord q z with hζ
    rw [← positiveEndChart_endBandCoord q hzc]
    refine
      (norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_positiveEndChart_div q _ ζ).trans ?_
    gcongr
    -- In the end chart the pre-glued map is the pre-glued map of `u ∘ φ'_q` and `v`.
    rw [preglueEnd_comp_positiveEndChart hxp hvp (by linarith), fderiv_comp_sub]
    exact hR ζ (by rwa [hζ, endBandCoord_apply]) (Ico_subset_Icc_self (endBandCoord_mem q z).2)

/-- The pre-glued pair of pants of continuous maps is measurable for the area measure of the
cylindrical metric on `S`. -/
theorem aestronglyMeasurable_preglueEnd {q : Puncture} {x : ℝ → V} (hx : Continuous x)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContinuousOn u thricePuncturedSphereReal)
    (hv : Continuous v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {R : ℝ} (hR : 1 ≤ R) :
    AEStronglyMeasurable (preglueEnd q x u v R)
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) :=
  ((contDiffOn_preglueEnd (n := 0) (contDiff_zero.2 hx) hxp (contDiffOn_zero.2 hu)
    (contDiff_zero.2 hv) hvp hR).continuousOn.aestronglyMeasurable
      isOpen_thricePuncturedSphereReal.measurableSet).mono_ac areaMeasure_absolutelyContinuous

end Floer

namespace SymplecticForm

open Floer Real


/-! ### Gluing -/

variable [FiniteDimensional ℝ V] {H : Puncture → ℝ → V → ℝ} {q : Puncture}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-- **Gluing at an end of a pair of pants, from the pre-gluing error.** Let `(J, K_s^R, K_t^R)` be
Floer data on `S` whose Hamiltonians may depend on the gluing parameter `R`. Let `u` be `C¹` on `S`
with end `q` converging in `C¹` at the exponential rate `κ > 0` to a loop `x` of period one with
`x' = X_{H_e}(x)`, and let `v` be `C¹`, of period one in `t`, converging to `x` at the same rate as
`s → -∞`; let the derivatives of `u` in the cylindrical metric `ρ (ds² + dt²)` and of `v` be
bounded. Let `2 < p < ∞`, and let the data satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add` uniformly in `R`. If for
every large `R` the pre-gluing error `ρ^(-1/2) F_R(w_R)` of `w_R = preglueEnd q x u v R` is at most
`C_F e^{-κ R}` in `Lᵖ(S, ρ ds dt)` and the linearized operator
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the data at `R` has a right inverse of norm at most
`C₁`, then for every large `R` there is `ξ ∈ W^{1,p}_0(S)` of norm at most `C' e^{-κ R}` such that
`w_R + ξ` solves the Floer equation of the data at `R` in jet form, read in the orthonormal frame
of the cylindrical metric, almost everywhere on `S`. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_error
    (ω : SymplecticForm V) {He : ℝ → V → ℝ} {Ks Kt : ℝ → ℝ × ℝ → V → ℝ} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (He t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y)
    (hF : ∃ CF, ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (preglueEnd q x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (preglueEnd q x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          (J z (preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
            (preglueEnd q x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) =
          0 := by
  -- The `t`-derivative of `w_R` in the cylindrical metric is bounded uniformly in `R`, and its
  -- defect is `O(e^{-κ R})`, so the smallness condition of the iteration holds for large `R`.
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le hx
    hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux
    hdux hvx
  obtain ⟨CF, hCF⟩ := hF
  set Λ := ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
    (2 * K + M * max B' 0 + N)
  have hsmall : ∀ᶠ R in atTop, 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R))) < 1 := by
    have h : Tendsto (fun R ↦ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul CF).const_mul (2 * C₁ ^ 2 * Λ)
    exact h.eventually (gt_mem_nhds one_pos)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨2 * C₁ * CF, ?_⟩
  filter_upwards [hB', hCF, hQ, hsmall, eventually_ge_atTop 1] with R hBR ⟨hFm, hFn⟩
    ⟨Q, hQR, hQn⟩ hsm hR1
  have hw := aestronglyMeasurable_preglueEnd (q := q) hxc hxp hu.continuousOn hv.continuous hvp hR1
  have hQ0 : 0 ≤ ‖Q‖ := opNorm_nonneg Q
  have hC₁ : 0 ≤ C₁ := hQ0.trans hQn
  obtain ⟨ξ, hξn, hξ⟩ := exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal hp hpt
    hJc (hGc R) hJ'c (hG'c R) hw hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R)
    hQR hFm
    ((by gcongr : 2 * ‖Q‖ ^ 2 * Λ * _ ≤ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))).trans_lt hsm)
  refine ⟨ξ, hξn.trans ?_, hξ⟩
  calc 2 * ‖Q‖ * _ ≤ 2 * C₁ * (CF * exp (-(κ * R))) := by gcongr
    _ = 2 * C₁ * CF * exp (-(κ * R)) := by ring

/-- **Gluing at an end of a pair of pants gives classical solutions, from the pre-gluing error.**
Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_error`, in the namespace
`TauCeti.SymplecticForm`, with `1 ≤ ℓ ≤ ∞`, let moreover `u` and `v` be of class `C^ℓ`, the
Hamiltonian `H_e` of the orbit of class `C^(ℓ+1)`, and on `S × V` the structures `J` of class `C^ℓ`
and, for every `R`, the Hamiltonians `K_s^R`, `K_t^R` of class `C^(ℓ+1)`. Then for every large `R`
there is a map `w`, of class `C^ℓ` on `S`, which solves the Floer equation of the data at `R` at
every point of `S` and lies within `C' e^{-κ R}` of `w_R` at every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_error (ω : SymplecticForm V)
    {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {He : ℝ → V → ℝ} (hHe : ContDiff ℝ (ℓ + 1) (uncurry He))
    {Ks Kt : ℝ → ℝ × ℝ → V → ℝ} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (He t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKsℓ : ∀ R, ContDiffOn ℝ (ℓ + 1) (uncurry (Ks R)) (thricePuncturedSphereReal ×ˢ univ))
    (hKtℓ : ∀ R, ContDiffOn ℝ (ℓ + 1) (uncurry (Kt R)) (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y)
    (hF : ∃ CF, ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (preglueEnd q x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (preglueEnd q x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) w z =
          0) ∧
      ∀ z, ‖w z - preglueEnd q x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have hρ := hasBoundedGeometry_cylindricalWeight
  -- The continuity hypotheses of the Newton iteration follow from the regularity of the data.
  have hGc (R : ℝ) : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)))
      (thricePuncturedSphereReal ×ˢ univ) :=
    ω.continuousOn_floerConformalZerothOrder hρ.isWeight.continuousOn hρ.isWeight.pos
      (ω.contDiffOn_uncurry_floerZerothOrder hρ.isWeight.isOpen hJℓ (hKsℓ R)
        (hKtℓ R)).continuousOn
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_error
    hx hxp (hu.of_le hℓ') (hv.of_le hℓ') hvp hκ hux hdux hvx huB hvB hp hpt hJℓ.continuousOn hGc
    hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hF hQ
  -- The orbit `x` is as regular as `H_e`, so `w_R` is `C^ℓ` on `S`.
  have hxℓ : ContDiff ℝ ℓ x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField hHe hx).of_le le_self_add
  refine ⟨‖continuousValue (V := V) p hρ‖ * C', ?_⟩
  filter_upwards [hC', eventually_ge_atTop 1] with R ⟨ξ, hξn, hξ⟩ hR1
  -- Elliptic regularity: the weak solution `w_R + ξ` is a classical `C^ℓ` solution on `S`.
  obtain ⟨w, hwℓ, hwF, hwn⟩ :=
    exists_contDiffOn_floerOperator_eq_zero_norm_sub_le_of_ae_floerConformal hρ hp hpt hℓ hJℓ
      (hKsℓ R) (hKtℓ R) (contDiffOn_preglueEnd (q := q) hxℓ hxp hu hv hvp hR1) hξn hξ
  exact ⟨w, hwℓ, hwF, fun z ↦ (hwn z).trans_eq (mul_assoc _ _ _).symm⟩

variable {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **Gluing a Floer cylinder to the end of a Floer pair of pants, given uniformly bounded right
inverses.** Let `u` be a `C¹` Floer pair of pants on `S`, for data `(J, K_s, K_t)` equal to the
pair-of-pants data of the end `q` beyond the height `R₁`, whose end `q` converges in `C¹` at the
exponential rate `κ > 0` to a one-periodic orbit `x` of the end Hamiltonian `H'_q`, and let `v` be
a `C¹` Floer cylinder of the end data, of period one in `t`, converging to `x` at the same rate as
`s → -∞`; let the derivatives of `u` in the cylindrical metric `ρ (ds² + dt²)` and of `v` be
bounded. Let `2 < p < ∞`, and let the data satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`: `J` is bounded, and the
derivatives `J'` of `J` and `G'` of the zeroth-order term `ρ^(-1/2) G` in the target point are
bounded and Lipschitz in the target point, uniformly on the plane. Suppose that for every large
`R` the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along the pre-glued pair of
pants `w_R = preglueEnd q x u v R` has a right inverse of norm at most `C₁`. Then for every large
`R` there is `ξ ∈ W^{1,p}_0(S)` of norm at most `C' e^{-κ R}` such that `w_R + ξ` solves the Floer
equation in jet form, read in the orthonormal frame of the cylindrical metric, almost everywhere on
`S`. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          (J z (preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (preglueEnd q x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) =
          0 :=
  ω.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_error (Ks := fun _ ↦ Ks)
    (Kt := fun _ ↦ Kt) (G' := fun _ ↦ G') hx hxp hu hv hvp hκ hux hdux hvx huB hvB hp hpt hJc
    (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K) (fun _ ↦ hG'L)
    (fun _ ↦ hKs) (fun _ ↦ hKt)
    (exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le ω hH hHs hJe
      hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p) hQ


/-- **Gluing a Floer cylinder to the end of a Floer pair of pants gives classical Floer pairs of
pants.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, with
`1 ≤ ℓ ≤ ∞`, let moreover `u` and `v` be of class `C^ℓ`, the end Hamiltonian `H_q` of class
`C^(ℓ+1)`, and on `S × V` the structures `J` of class `C^ℓ` and the Hamiltonians `K_s`, `K_t` of
class `C^(ℓ+1)`. Suppose that for every large `R` the linearized operator
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along the pre-glued pair of pants
`w_R = preglueEnd q x u v R` has a right inverse of norm at most `C₁`. Then for every large `R`
there is a map `w`, of class `C^ℓ` on `S`, which solves the Floer equation
`∂s w - X_{K_s}(w) + J(w) (∂t w - X_{K_t}(w)) = 0` at every point of `S` and lies within
`C' e^{-κ R}` of `w_R` at every point of the plane. For smooth data the glued pairs of pants are
smooth. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd (ω : SymplecticForm V)
    {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : Periodic (H q) 1) (hHs : ContDiff ℝ (ℓ + 1) (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKsℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKtℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z = 0) ∧
      ∀ z, ‖w z - preglueEnd q x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  exact ω.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_error hℓ
    (contDiff_uncurry_positiveEndHamiltonian hHs) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt)
    (G' := fun _ ↦ G') hx hxp hu hv hvp hκ hux hdux hvx huB hvB hp hpt hJℓ (fun _ ↦ hKsℓ)
    (fun _ ↦ hKtℓ) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K)
    (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt)
    (exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le ω hH
      (hHs.of_le (WithTop.coe_le_coe.2 h2)) hJe hJeq hK hx hxp (hu.of_le (by exact_mod_cast hℓ))
      huF (hv.of_le (by exact_mod_cast hℓ)) hvp hvF hκ hux hdux hvx hdvx p) hQ

/-- **Gluing a Floer cylinder to the end of a regular Floer pair of pants.** Under the hypotheses
of `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`, with the end
structures `J_q(t)` of class `C¹` and of period one, the data equal to the pair-of-pants data of the
end beyond a height `R₁ ≥ 2`, and essentially bounded coefficients of the linearized operators
along `u` and `v`, suppose instead of uniformly bounded right inverses along the pre-glued maps
that `u` and `v` are regular: the linearized operators `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the
cylindrical metric and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses. Then for every
large `R` there is a map `w`, of class `C^ℓ` on `S`, which solves the Floer equation at every point
of `S` and lies within `C' e^{-κ R}` of the pre-glued pair of pants `w_R = preglueEnd q x u v R` at
every point of the plane. The right inverses along `w_R` are those of
`TauCeti.SymplecticForm.exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`.
-/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular
    (ω : SymplecticForm V)
    {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : ∀ q, Periodic (H q) 1) (hHs : ContDiff ℝ (ℓ + 1) (uncurry (H q)))
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) (hR₁ : 2 ≤ R₁)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKsℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKtℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Qu : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z = 0) ∧
      ∀ z, ‖w z - preglueEnd q x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 := by
    have : (2 : ℕ∞) ≤ ℓ + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ ℓ + 1 := by gcongr
    exact_mod_cast this
  have hS (z) (hz : z ∈ thricePuncturedSphereReal) (y : V) :
      thricePuncturedSphereReal ×ˢ univ ∈ 𝓝 (z, y) :=
    prod_mem_nhds (isOpen_thricePuncturedSphereReal.mem_nhds hz) univ_mem
  -- Beyond the height `R₁ ≥ 2` of the end `q`, the end chart stays in `S`, where `u` solves the
  -- Floer equation and the data are the pair-of-pants data of the end.
  have hmem {ζ : ℝ × ℝ} (hζ : R₁ ≤ ζ.1) : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith)
  -- The regular pieces give uniformly bounded right inverses along the pre-glued pair of pants.
  obtain ⟨C₁, hQ⟩ := exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd ω hH
    q (hHs.of_le h2) hJe hJep (fun z hz y ↦ (hJℓ.contDiffAt (hS z hz y)).of_le hℓ') hR₁ hJeq
    (fun z hz y ↦ (hKsℓ.contDiffAt (hS z hz y)).of_le h2)
    (fun z hz y ↦ (hKtℓ.contDiffAt (hS z hz y)).of_le h2)
    (fun ζ hζ ↦ hK _ (hmem hζ) (by rwa [fst_positiveEndCoord_positiveEndChart]))
    hx hxp (hu.of_le hℓ')
    (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J Ks Kt u _).1 (huF _ (hmem hζ))) (hv.of_le hℓ')
    hvp hvF hvBv hκ hux hdux hvx hdvx hM hp.le hpt hQu hQv
  exact exists_eventually_exists_floerOperator_eq_zero_preglueEnd ω hℓ (hH q) hHs hJe.continuous
    hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hp hpt hJℓ hKsℓ hKtℓ hJ'c hG'c
    hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

end SymplecticForm

end TauCeti
