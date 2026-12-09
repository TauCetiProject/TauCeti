/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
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
  `s > dim E / 2 + 1`, the derivative of `U` is bounded by a constant times the `Hˢ` norm.
* `BesselPotentialSpace.memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal`: for
  `s > dim E / 2 + 1`, the derivative of `U` is bounded;
* `BesselPotentialSpace.continuousOn_lpNorm_fderiv_of_toZeroAtInfty_eq_complexificationOfReal`:
  for `s > dim E / 2 + 1`, the sup norm of the derivative is continuous along a continuous path
  in `Hˢ`.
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

end BesselPotentialSpace
