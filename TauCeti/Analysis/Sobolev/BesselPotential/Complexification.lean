/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.InnerProductSpace.Complexification.Conj
public import TauCeti.Analysis.Sobolev.BesselPotential.Conjugation
public import TauCeti.Analysis.Sobolev.BesselPotential.Duality
public import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Real fields represented by elements of `Hˢ` with complexified values

A real vector field `U : E → X` is measured in a Bessel-potential space through its
complexification `x ↦ U x + i 0`, with values in the complex Hilbert space
`WithLp 2 (Complexification X)`. This file records what it means for `U` to be the continuous
representative of an element `w` of `H^s(E, WithLp 2 (Complexification X))`, `s > dim E / 2`,
that is, for `BesselPotentialSpace.toZeroAtInfty` to send `w` to the complexification of `U`:

* `BesselPotentialSpace.eq_complexificationReCLM_comp_toZeroAtInfty`: `U` is the real part of
  the continuous representative of `w`;
* `BesselPotentialSpace.fderiv_eq_of_toZeroAtInfty_eq_complexificationOfReal`: for
  `s > 1 + dim E / 2`, the derivative of `U` is the real part of the derivative of that
  representative;
* `BesselPotentialSpace.contDiff_of_toZeroAtInfty_eq_complexificationOfReal`: `U` is `Cᵏ` for
  `k < s - dim E / 2`;
* `BesselPotentialSpace.coeFn_inclusionLp_ae_eq_complexificationOfReal`: the complexification of
  `U` is almost everywhere the `L²` function of `w`;
* `BesselPotentialSpace.eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal`:
  the `L²` norm of `U` is that of `w`;
* `BesselPotentialSpace.memLp_two_of_toZeroAtInfty_eq_complexificationOfReal`: `U` is square
  integrable;
* `BesselPotentialSpace.inclusionLp_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal`:
  the `L²` function of `w` is the complexification of the `L²` class of `U`;
* `BesselPotentialSpace.toDistr_eq_toLp_of_toZeroAtInfty_eq_complexificationOfReal`,
  `BesselPotentialSpace.toDistr_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal`: the
  distribution of `w` is the `Lᵖ` class of the complexification of `U`, for every `p ≥ 1` with
  `U ∈ Lᵖ`;
* `BesselPotentialSpace.norm_le_of_toZeroAtInfty_eq_complexificationOfReal`: `U` is bounded by
  the sup norm of the continuous representative of `w`;
* `BesselPotentialSpace.inner_inclusionLp_eq_integral_inner`: the complex `L²` inner product of
  complexified real fields is the integral of their real inner product;
* `coeFn_inclusionLp_lineDerivCLM_ae_eq_of_toZeroAtInfty_eq_complexificationOfReal`:
  for `s > dim E / 2 + 1`, the `L²` function of `∂ᵥ w` is the complexification of `∂ᵥ U`;
* `BesselPotentialSpace.memLp_fderiv_of_toZeroAtInfty_eq_complexificationOfReal`: for
  `s > dim E / 2 + 1`, the derivative of `U` is square integrable;
* `BesselPotentialSpace.toZeroAtInfty_sub_eq_complexificationOfReal`: the difference of two
  elements representing real fields `U` and `V` represents `U - V`;
* `BesselPotentialSpace.exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal`: for
  `s > dim E / 2 + 1`, the derivative of `U` is bounded by a constant times the `Hˢ` norm;
* `BesselPotentialSpace.memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal`: for
  `s > dim E / 2 + 1`, the derivative of `U` is bounded;
* `BesselPotentialSpace.continuousOn_lpNorm_fderiv_of_toZeroAtInfty_eq_complexificationOfReal`:
  for `s > dim E / 2 + 1`, the sup norm of the derivative is continuous along a continuous path
  in `Hˢ`.

The real fields are the fixed points of conjugation. Complex conjugation of the values is a
real-linear isometric involution of `Hˢ(E; X_ℂ)` (`BesselPotentialSpace.complexConjCLM`),
antiunitary for the inner product (`BesselPotentialSpace.inner_complexConjCLM`). The real part
`R u = (u + ū) / 2` (`BesselPotentialSpace.complexRealPartCLM`) is a projection, symmetric for the
real inner product `Re ⟪·, ·⟫` (`BesselPotentialSpace.re_inner_complexRealPartCLM_left`), and a
complex-linear map commuting with conjugation commutes with it
(`BesselPotentialSpace.map_complexRealPartCLM`). Above the Sobolev threshold a field fixed by
conjugation has a real continuous representative
(`BesselPotentialSpace.toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq`), and
conversely a field with a real continuous representative is fixed by conjugation
(`BesselPotentialSpace.complexConjCLM_eq_self_of_toZeroAtInfty_eq`).
-/

public section

noncomputable section

open MeasureTheory Module WithLp
open scoped BesselPotentialSpace ENNReal InnerProductSpace

namespace BesselPotentialSpace

open TauCeti (Complexification nonneg_of_finrank_lt_two_mul)

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] {s : ℝ} {w : H^{s}(E, WithLp 2 (Complexification X))} {U : E → X}

/-- A real field whose complexification is the continuous representative of an element `w` of
`Hˢ` is the real part of that representative. -/
theorem eq_complexificationReCLM_comp_toZeroAtInfty (hs : (finrank ℝ E : ℝ) < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) :
    U = complexificationReCLM X ∘ toZeroAtInfty hs w := by
  ext1 x
  rw [Function.comp_apply, hw, complexificationReCLM_complexificationOfRealₗᵢ]

/-- A real field whose complexification is the continuous representative of an element of `Hˢ`
is `Cᵏ` for `k < s - dim E / 2`. -/
theorem contDiff_of_toZeroAtInfty_eq_complexificationOfReal (hs : (finrank ℝ E : ℝ) < 2 * s)
    {k : ℕ} (hk : finrank ℝ E + 2 * k < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) :
    ContDiff ℝ k U := by
  rw [eq_complexificationReCLM_comp_toZeroAtInfty hs hw]
  exact_mod_cast (complexificationReCLM X).contDiff.comp (contDiff_toZeroAtInfty hk w)

/-- For `s > 1 + dim E / 2`, the derivative of a real field whose complexification is the
continuous representative of `w ∈ Hˢ` is the real part of the derivative of that
representative. -/
theorem fderiv_eq_of_toZeroAtInfty_eq_complexificationOfReal
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s)
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ X (U x)) (x : E) :
    fderiv ℝ U x = complexificationReCLM X ∘L fderiv ℝ (toZeroAtInfty (by linarith) w) x := by
  have hk : finrank ℝ E + 2 * ((1 : ℕ) : ℝ) < 2 * s := by push_cast; linarith
  rw [eq_complexificationReCLM_comp_toZeroAtInfty _ hw]
  exact ((complexificationReCLM X).hasFDerivAt.comp x
    ((contDiff_toZeroAtInfty hk w).differentiable one_ne_zero x).hasFDerivAt).fderiv

/-- A real field whose complexification is the continuous representative of `w ∈ Hˢ` represents
the `L²` function of `w`. -/
theorem coeFn_inclusionLp_ae_eq_complexificationOfReal (hs : (finrank ℝ E : ℝ) < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) :
    inclusionLp (nonneg_of_finrank_lt_two_mul hs) w =ᵐ[volume]
      fun x ↦ complexificationOfRealₗᵢ X (U x) := by
  filter_upwards [coeFn_inclusionLp_ae_eq_toZeroAtInfty (hs := hs)
    (nonneg_of_finrank_lt_two_mul hs) w] with x hx
  rw [hx, hw]

/-- The `L²` norm of a real field whose complexification is the continuous representative of
`w ∈ Hˢ` is the `L²` norm of `w`. -/
theorem eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal
    (hs : (finrank ℝ E : ℝ) < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) :
    eLpNorm U 2 volume = ‖inclusionLp (nonneg_of_finrank_lt_two_mul hs) w‖ₑ := by
  rw [Lp.eNorm_def]
  refine eLpNorm_congr_norm_ae
    (contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs (k := 0) (by simpa using hs)
      hw).continuous.aestronglyMeasurable (Lp.aestronglyMeasurable _) ?_
  filter_upwards [coeFn_inclusionLp_ae_eq_complexificationOfReal hs hw] with x hx
  rw [hx, LinearIsometry.norm_map]

/-- A real field whose complexification is the continuous representative of `w ∈ Hˢ` is square
integrable. -/
theorem memLp_two_of_toZeroAtInfty_eq_complexificationOfReal (hs : (finrank ℝ E : ℝ) < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) :
    MemLp U 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal hs hw]
  exact eNorm_lt_top

/-- The `L²` function of `w ∈ Hˢ` is the complexification of the `L²` class of a real field `U`
whose complexification is the continuous representative of `w`. -/
theorem inclusionLp_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal
    (hs : (finrank ℝ E : ℝ) < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) :
    inclusionLp (nonneg_of_finrank_lt_two_mul hs) w =
      (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLp
        ((memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs hw).toLp U) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inclusionLp_ae_eq_complexificationOfReal hs hw,
    (complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLp
      ((memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs hw).toLp U),
    (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs hw).coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, LinearIsometry.coe_toContinuousLinearMap]

/-- The distribution of `w ∈ Hˢ` is the `Lᵖ` class of the complexification of a real field `U`
whose complexification is the continuous representative of `w`, for every `p ≥ 1` for which that
complexification is in `Lᵖ`. -/
theorem toDistr_eq_toLp_of_toZeroAtInfty_eq_complexificationOfReal
    (hs : (finrank ℝ E : ℝ) < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hU : MemLp (fun x ↦ complexificationOfRealₗᵢ X (U x)) p volume) :
    w.toDistr = (hU.toLp _ : Lp (WithLp 2 (Complexification X)) p (volume : Measure E)) := by
  rw [← toTemperedDistribution_inclusionLp (nonneg_of_finrank_lt_two_mul hs),
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
  filter_upwards [coeFn_inclusionLp_ae_eq_complexificationOfReal hs hw, hU.coeFn_toLp]
    with x h₁ h₂
  rw [h₁, h₂]

/-- The distribution of `w ∈ Hˢ` is the complexification of the `Lᵖ` class of a real field `U`
whose complexification is the continuous representative of `w`, for every `p ≥ 1` with
`U ∈ Lᵖ`. -/
theorem toDistr_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal
    (hs : (finrank ℝ E : ℝ) < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hU : MemLp U p volume) :
    w.toDistr = ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLp (hU.toLp U) :
      Lp (WithLp 2 (Complexification X)) p (volume : Measure E)) := by
  rw [← toTemperedDistribution_inclusionLp (nonneg_of_finrank_lt_two_mul hs),
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
  filter_upwards [coeFn_inclusionLp_ae_eq_complexificationOfReal hs hw,
    (complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLp (hU.toLp U),
    hU.coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, LinearIsometry.coe_toContinuousLinearMap]

/-- A real field whose complexification is the continuous representative of `w ∈ Hˢ` is bounded by
the sup norm of that representative. -/
theorem norm_le_of_toZeroAtInfty_eq_complexificationOfReal (hs : (finrank ℝ E : ℝ) < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) (x : E) :
    ‖U x‖ ≤ ‖toZeroAtInfty hs w‖ := by
  simpa [hw] using ZeroAtInftyContinuousMap.norm_coe_le_norm (toZeroAtInfty hs w) x

/-- **Real `L²` pairings.** If `f ∈ L²` is almost everywhere the complexification of a real field
`V`, and a real field `U` is the continuous representative of `w ∈ Hˢ`, `s > dim E / 2`, then the
complex `L²` inner product of `f` and `w` is `∫ ⟪V, U⟫`. -/
theorem inner_inclusionLp_eq_integral_inner (hs : (finrank ℝ E : ℝ) < 2 * s)
    {f : Lp (WithLp 2 (Complexification X)) 2 volume} {V : E → X}
    (hf : f =ᵐ[volume] fun x ↦ complexificationOfRealₗᵢ X (V x))
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) :
    ⟪f, inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul hs) w⟫_ℂ =
      ((∫ x, ⟪V x, U x⟫_ℝ : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hf, coeFn_inclusionLp_ae_eq_complexificationOfReal hs hw] with x h₁ h₂
  rw [h₁, h₂, inner_complexificationOfRealₗᵢ]

/-- The directional derivative `∂ᵥ w` of `w ∈ Hˢ`, `s > dim E / 2 + 1`, is, as an `L²` function,
the complexification of the directional derivative of the real `C¹` field represented by `w`. -/
theorem coeFn_inclusionLp_lineDerivCLM_ae_eq_of_toZeroAtInfty_eq_complexificationOfReal
    (hs : (finrank ℝ E : ℝ) < 2 * s) (hs₁ : finrank ℝ E + 2 < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) (v : E) :
    ⇑(inclusionLp (by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)])
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v
        (inclusion (sub_add_cancel s 1).le w))) =ᵐ[volume]
      fun x ↦ complexificationOfRealₗᵢ X (fderiv ℝ U x v) := by
  have hU : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs (by push_cast; linarith) hw
  set L := (complexificationOfRealₗᵢ X).toContinuousLinearMap
  have hLU : ⇑(inclusionLp (by linarith) (inclusion (sub_add_cancel s 1).le w)) =ᵐ[volume]
      fun x ↦ L (U x) := by
    rw [inclusionLp_inclusion]
    exact coeFn_inclusionLp_ae_eq_complexificationOfReal hs hw
  filter_upwards [coeFn_inclusionLp_lineDerivCLM_ae_eq_fderiv ENNReal.one_lt_two
    ENNReal.ofNat_ne_top _ (L.contDiff.comp hU) hLU v] with x hx
  rw [hx, (L.hasFDerivAt.comp x ((hU.differentiable one_ne_zero) x).hasFDerivAt).fderiv]
  simp [L]

/-- The derivative of a real field whose complexification is the continuous representative of
`w ∈ Hˢ`, `s > dim E / 2 + 1`, is square integrable. -/
theorem memLp_fderiv_of_toZeroAtInfty_eq_complexificationOfReal (hs : (finrank ℝ E : ℝ) < 2 * s)
    (hs₁ : finrank ℝ E + 2 < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x)) :
    MemLp (fderiv ℝ U) 2 volume := by
  have hU : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs (by push_cast; linarith) hw
  -- Each directional derivative is, after complexification, the `L²` function of `∂ᵥ w`.
  set b := stdOrthonormalBasis ℝ E
  have hdir (j : Fin (finrank ℝ E)) : MemLp (fun x ↦ ‖fderiv ℝ U x (b j)‖) 2 volume := by
    simpa using ((Lp.memLp _).ae_eq
      (coeFn_inclusionLp_lineDerivCLM_ae_eq_of_toZeroAtInfty_eq_complexificationOfReal hs hs₁ hw
        (b j))).norm
  refine (memLp_finsetSum Finset.univ fun j _ ↦ hdir j).of_le
    (hU.continuous_fderiv one_ne_zero).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact (fderiv ℝ U x).opNorm_le_sum_norm_apply_orthonormalBasis b

/-- If the continuous representatives of `w, w' ∈ Hˢ` are the complexifications of real fields
`U` and `V`, then that of `w - w'` is the complexification of `U - V`. -/
theorem toZeroAtInfty_sub_eq_complexificationOfReal (hs : (finrank ℝ E : ℝ) < 2 * s)
    {w' : H^{s}(E, WithLp 2 (Complexification X))} {V : E → X}
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ X (U x))
    (hw' : ∀ x, toZeroAtInfty hs w' x = complexificationOfRealₗᵢ X (V x)) (x : E) :
    toZeroAtInfty hs (w - w') x = complexificationOfRealₗᵢ X ((U - V) x) := by
  rw [map_sub, sub_apply, hw, hw', Pi.sub_apply, map_sub]

/-- **The quantitative embedding of `Hˢ` into `C¹` for real fields.** For `s > dim E / 2 + 1`
there is a constant `C` such that every real field `U` whose complexification is the continuous
representative of `w ∈ Hˢ` has `‖DU(x)‖ ≤ C ‖w‖_{Hˢ}` at every point. -/
theorem exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {w : H^{s}(E, WithLp 2 (Complexification X))} {U : E → X},
      (∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ X (U x)) →
      ∀ x, ‖fderiv ℝ U x‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_iteratedFDeriv_toZeroAtInfty_le
    (F := WithLp 2 (Complexification X)) (k := 1) (by push_cast; linarith)
  refine ⟨C, hC₀, fun {w U} hw x ↦ ?_⟩
  have hU : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal _ (by push_cast; linarith) hw
  -- The derivative of the representative is that of `U` followed by the complexification.
  have hd : HasFDerivAt (fun y ↦ complexificationOfRealₗᵢ X (U y))
      ((complexificationOfRealₗᵢ X).toContinuousLinearMap.comp (fderiv ℝ U x)) x :=
    (complexificationOfRealₗᵢ X).toContinuousLinearMap.hasFDerivAt.comp x
      ((hU.differentiable one_ne_zero) x).hasFDerivAt
  have hrep : ⇑(toZeroAtInfty (by linarith) w) = fun y ↦ complexificationOfRealₗᵢ X (U y) :=
    funext hw
  have h := hC w 1 le_rfl x
  rwa [norm_iteratedFDeriv_one, hrep, hd.fderiv,
    LinearIsometry.norm_toContinuousLinearMap_comp] at h


/-- The derivative of a real field represented by an element of `Hˢ`, `s > dim E / 2 + 1`, is
bounded. -/
theorem memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s)
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ X (U x)) :
    MemLp (fderiv ℝ U) ∞ volume := by
  obtain ⟨C, -, hC⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal (X := X) hs
  exact memLp_top_of_bound ((contDiff_of_toZeroAtInfty_eq_complexificationOfReal _ (k := 1)
    (by push_cast; linarith) hw).continuous_fderiv one_ne_zero).aestronglyMeasurable _
    (.of_forall (hC hw))

/-- **The sup norm of the derivative along a continuous `Hˢ` path is continuous.** If `W` is a
path in `Hˢ`, `s > dim E / 2 + 1`, continuous on `I`, and `W t` represents the real field `V t`
for `t ∈ I`, then `t ↦ ‖DV(t)‖_∞` is continuous on `I`. -/
theorem continuousOn_lpNorm_fderiv_of_toZeroAtInfty_eq_complexificationOfReal
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) {W : ℝ → H^{s}(E, WithLp 2 (Complexification X))}
    {V : ℝ → E → X} {I : Set ℝ} (hW : ContinuousOn W I)
    (hV : ∀ t ∈ I, ∀ x, toZeroAtInfty (by linarith) (W t) x =
      complexificationOfRealₗᵢ X (V t x)) :
    ContinuousOn (fun t ↦ lpNorm (fderiv ℝ (V t)) ∞ volume) I := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (X := X) hs
  have hd (t : ℝ) (ht : t ∈ I) : Differentiable ℝ (V t) :=
    (contDiff_of_toZeroAtInfty_eq_complexificationOfReal _ (k := 1) (by push_cast; linarith)
      (hV t ht)).differentiable one_ne_zero
  -- The derivatives at two times differ by at most `C` times the distance of the `Hˢ` paths.
  have hdist {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) :
      lpNorm (fderiv ℝ (V t) - fderiv ℝ (V t')) ∞ volume ≤ C * ‖W t - W t'‖ := by
    have hrep (x : E) : toZeroAtInfty (by linarith) (W t - W t') x =
        complexificationOfRealₗᵢ X ((V t - V t') x) :=
      toZeroAtInfty_sub_eq_complexificationOfReal _ (hV t ht) (hV t' ht') x
    refine (lpNorm_mono_real (memLp_top_const (C * ‖W t - W t'‖)) fun x ↦ ?_).trans ?_
    · rw [Pi.sub_apply, ← fderiv_sub (hd t ht x) (hd t' ht' x)]
      exact hC hrep x
    · simp [lpNorm_const ENNReal.top_ne_zero (NeZero.ne _), abs_of_nonneg hC₀]
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t' ↦ C * ‖W t' - W t‖) (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t' ht' ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_sub_le_iff]
    constructor
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := fderiv ℝ (V t'))
        (memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal hs (hV t ht)) le_top,
        hdist ht' ht]
    · rw [← norm_sub_rev]
      linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := fderiv ℝ (V t))
        (memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal hs (hV t' ht')) le_top,
        hdist ht ht']
  · simpa using (((hW t ht).sub_const (W t)).norm.const_mul C)

/-! ### Conjugation and the real part of fields -/

section Conj

open TauCeti (complexificationConj complexificationConj_complexificationConj
  complexificationConj_toLp_ofReal inner_complexificationConj norm_complexificationConj
  complexificationOfRealₗᵢ_complexificationReCLM_of_complexificationConj_eq)
open scoped ComplexConjugate

variable {r : ℝ}

local notation "X_ℂ" => WithLp 2 (Complexification X)

variable (X s) in
/-- **Complex conjugation of fields** `u ∈ Hˢ(E; X_ℂ)`: the real-linear isometric involution
induced by the conjugation of the values. -/
def complexConjCLM : H^{s}(E, X_ℂ) →L[ℝ] H^{s}(E, X_ℂ) where
  toFun := conjPostcomp E s 2 (complexificationConj X)
  map_add' := map_add _
  map_smul' c u := by
    rw [RingHom.id_apply, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
  cont := (conjPostcomp E s 2 (complexificationConj X)).continuous

theorem complexConjCLM_apply (u : H^{s}(E, X_ℂ)) :
    complexConjCLM X s u = conjPostcomp E s 2 (complexificationConj X) u :=
  (rfl)

theorem toLp_complexConjCLM (u : H^{s}(E, X_ℂ)) :
    (complexConjCLM X s u).toLp = (complexificationConj X).compLp u.toLp :=
  toLp_conjPostcomp _ u

@[simp]
theorem complexConjCLM_complexConjCLM (u : H^{s}(E, X_ℂ)) :
    complexConjCLM X s (complexConjCLM X s u) = u := by
  rw [complexConjCLM_apply, complexConjCLM_apply, conjPostcomp_conjPostcomp,
    show (complexificationConj X).comp (complexificationConj X) = ContinuousLinearMap.id ℂ X_ℂ from
      ContinuousLinearMap.ext complexificationConj_complexificationConj, postcomp_id,
    ContinuousLinearMap.id_apply]

@[simp]
theorem norm_complexConjCLM (u : H^{s}(E, X_ℂ)) : ‖complexConjCLM X s u‖ = ‖u‖ :=
  norm_conjPostcomp_apply _ norm_complexificationConj u

/-- Conjugation is antiunitary on `Hˢ`: `⟪conj u, conj v⟫ = conj ⟪u, v⟫`. -/
@[simp]
theorem inner_complexConjCLM (u v : H^{s}(E, X_ℂ)) :
    ⟪complexConjCLM X s u, complexConjCLM X s v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [← inner_toLp_toLp, ← inner_toLp_toLp, toLp_complexConjCLM, toLp_complexConjCLM,
    L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [(complexificationConj X).coeFn_compLp u.toLp,
    (complexificationConj X).coeFn_compLp v.toLp] with x h₁ h₂
  rw [h₁, h₂, inner_complexificationConj]

theorem re_inner_complexConjCLM_left (u v : H^{s}(E, X_ℂ)) :
    (⟪complexConjCLM X s u, v⟫_ℂ).re = (⟪u, complexConjCLM X s v⟫_ℂ).re := by
  conv_lhs => rw [← complexConjCLM_complexConjCLM v, inner_complexConjCLM, Complex.conj_re]

variable (X s) in
/-- The **real part** `R u = (u + ū) / 2` of a field `u ∈ Hˢ(E; X_ℂ)`. -/
def complexRealPartCLM : H^{s}(E, X_ℂ) →L[ℝ] H^{s}(E, X_ℂ) :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ + complexConjCLM X s)

theorem complexRealPartCLM_apply (u : H^{s}(E, X_ℂ)) :
    complexRealPartCLM X s u = (2⁻¹ : ℝ) • (u + complexConjCLM X s u) :=
  (rfl)

@[simp]
theorem complexConjCLM_complexRealPartCLM (u : H^{s}(E, X_ℂ)) :
    complexConjCLM X s (complexRealPartCLM X s u) = complexRealPartCLM X s u := by
  rw [complexRealPartCLM_apply, map_smul, map_add, complexConjCLM_complexConjCLM, add_comm]

/-- A field is its own real part exactly when it is fixed by conjugation. -/
theorem complexRealPartCLM_eq_self_iff {u : H^{s}(E, X_ℂ)} :
    complexRealPartCLM X s u = u ↔ complexConjCLM X s u = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, complexConjCLM_complexRealPartCLM]
  · rw [complexRealPartCLM_apply, h, real_smul_eq_coe_smul, ← two_smul ℂ u, smul_smul]
    norm_num

@[simp]
theorem complexRealPartCLM_complexRealPartCLM (u : H^{s}(E, X_ℂ)) :
    complexRealPartCLM X s (complexRealPartCLM X s u) = complexRealPartCLM X s u :=
  complexRealPartCLM_eq_self_iff.2 (complexConjCLM_complexRealPartCLM u)

/-- The real part is symmetric for the real inner product `Re ⟪·, ·⟫`. -/
theorem re_inner_complexRealPartCLM_left (u v : H^{s}(E, X_ℂ)) :
    (⟪complexRealPartCLM X s u, v⟫_ℂ).re = (⟪u, complexRealPartCLM X s v⟫_ℂ).re := by
  rw [complexRealPartCLM_apply, complexRealPartCLM_apply, real_smul_eq_coe_smul,
    real_smul_eq_coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, inner_add_left, inner_add_right, Complex.add_re,
    Complex.add_re, re_inner_complexConjCLM_left]

theorem norm_complexRealPartCLM_apply_le (u : H^{s}(E, X_ℂ)) :
    ‖complexRealPartCLM X s u‖ ≤ ‖u‖ := by
  rw [complexRealPartCLM_apply, real_smul_eq_coe_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  calc 2⁻¹ * ‖u + complexConjCLM X s u‖ ≤ 2⁻¹ * (‖u‖ + ‖u‖) := by
        gcongr
        exact (norm_add_le _ _).trans_eq (by rw [norm_complexConjCLM])
    _ = ‖u‖ := by ring

/-- A complex-linear map commuting with conjugation commutes with the real part. -/
theorem map_complexRealPartCLM {L : H^{s}(E, X_ℂ) →L[ℂ] H^{r}(E, X_ℂ)}
    (hL : ∀ u, L (complexConjCLM X s u) = complexConjCLM X r (L u)) (u : H^{s}(E, X_ℂ)) :
    L (complexRealPartCLM X s u) = complexRealPartCLM X r (L u) := by
  rw [complexRealPartCLM_apply, complexRealPartCLM_apply, real_smul_eq_coe_smul,
    real_smul_eq_coe_smul, map_smul, map_add, hL]

theorem inclusionLp_complexConjCLM (hs : 0 ≤ s) (u : H^{s}(E, X_ℂ)) :
    inclusionLp hs (complexConjCLM X s u) = (complexificationConj X).compLp (inclusionLp hs u) := by
  have h : inclusion hs (complexConjCLM X s u) = complexConjCLM X 0 (inclusion hs u) :=
    ext (by rw [toDistr_inclusion, complexConjCLM_apply, complexConjCLM_apply,
      toDistr_conjPostcomp, toDistr_conjPostcomp, toDistr_inclusion])
  rw [← toLp_inclusion, ← toLp_inclusion, h, toLp_complexConjCLM]

/-- The continuous representative of `ū` is the conjugate of that of `u`. -/
theorem toZeroAtInfty_complexConjCLM (hs : finrank ℝ E < 2 * s) (u : H^{s}(E, X_ℂ)) (x : E) :
    toZeroAtInfty hs (complexConjCLM X s u) x = complexificationConj X (toZeroAtInfty hs u x) := by
  have h0 := nonneg_of_finrank_lt_two_mul hs
  have hae : ⇑(toZeroAtInfty hs (complexConjCLM X s u)) =ᵐ[volume]
      fun x ↦ complexificationConj X (toZeroAtInfty hs u x) := by
    filter_upwards [(coeFn_inclusionLp_ae_eq_toZeroAtInfty (hs := hs) h0
        (complexConjCLM X s u)).symm,
      (complexificationConj X).coeFn_compLp (inclusionLp h0 u),
      coeFn_inclusionLp_ae_eq_toZeroAtInfty (hs := hs) h0 u] with y h₁ h₂ h₃
    rw [h₁, inclusionLp_complexConjCLM, h₂, h₃]
  exact congrFun ((Continuous.ae_eq_iff_eq volume (toZeroAtInfty hs _).continuous
    ((complexificationConj X).continuous.comp (toZeroAtInfty hs u).continuous)).1 hae) x

/-- **A field fixed by conjugation is real**: its continuous representative is the
complexification of its real part. -/
theorem toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq (hs : finrank ℝ E < 2 * s)
    {u : H^{s}(E, X_ℂ)} (hu : complexConjCLM X s u = u) (x : E) :
    toZeroAtInfty hs u x =
      complexificationOfRealₗᵢ X (complexificationReCLM X (toZeroAtInfty hs u x)) :=
  (complexificationOfRealₗᵢ_complexificationReCLM_of_complexificationConj_eq
    (by rw [← toZeroAtInfty_complexConjCLM, hu])).symm

/-- **A real field is fixed by conjugation**: if the continuous representative of `u ∈ Hˢ`,
`s > d / 2`, is the complexification of a real field, then `ū = u`. This is the converse of
`BesselPotentialSpace.toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq`. -/
theorem complexConjCLM_eq_self_of_toZeroAtInfty_eq (hs : finrank ℝ E < 2 * s)
    {u : H^{s}(E, X_ℂ)} (hu : ∀ x, toZeroAtInfty hs u x = complexificationOfRealₗᵢ X (U x)) :
    complexConjCLM X s u = u := by
  refine toZeroAtInfty_injective (hs := hs) (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  rw [toZeroAtInfty_complexConjCLM, hu, complexificationOfRealₗᵢ_apply]
  exact complexificationConj_toLp_ofReal (U x)

end Conj

end BesselPotentialSpace
