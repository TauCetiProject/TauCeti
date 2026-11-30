/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Semiclassical.TubeChart
public import TauCeti.Analysis.Sobolev.Semiclassical.UniformlyLocal.Mixed

/-!
# Changes of tube chart in the uniformly local mixed semiclassical Sobolev norms

Let `E` be a finite-dimensional real inner product space, `V` a subspace of `E`, the normal
directions of a tube, and `h > 0` a length scale, with normal dilation
`N_t = Submodule.normalDilation V t`. The uniformly local mixed norm

`‖f‖_{j,h,V,η} = sup_x ‖η (N_{h⁻¹} (· - x)) f‖_{j,h,V}`

(`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm`) measures `f` on every box of normal size
comparable to `h` and horizontal size comparable to one. This file proves that it is stable under
changes of tube chart, with constants independent of `h` and of the centre, under the hypotheses
of the non-local estimate
`Submodule.memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le` of
`TauCeti.Analysis.Sobolev.Semiclassical.TubeChart`, together with a Lipschitz bound for the chart
in the rescaled normal coordinate.

Let `Φ'`, the chart `Φ` read in the rescaled normal coordinate (`Φ (N_h w) = N_h (Φ' w)` on an open
set `U`), be a change of variables of order `j` on `U` with constants `L` and `c`
(`TauCeti.Wkp.IsChangeOfVariables j U ⊤ Φ' L c`), and `K`-Lipschitz on `U`. Let `η` be a cutoff of
class `Cʲ` supported in the closed ball of radius `R`, with derivatives through order `j` bounded by
`B`, and let `χ` be a compactly supported cutoff of class `Cʲ` equal to `1` on the closed ball of
radius `2 K R`. If `f ∘ Φ` is supported in `N_h '' U` and the `χ`-localizations of `f` are bounded
above, then so are the `η`-localizations of `f ∘ Φ`, and

`‖f ∘ Φ‖_{j,h,V,η} ≤ (j + 1)² 8ʲ B ((j + 1) K' 2ʲ) ‖f‖_{j,h,V,χ}`,

with `K' = TauCeti.Wkp.compLBound 2 j L c`
(`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset`).

The larger cutoff `χ` on the right is needed: a chart distorts the boxes, so the box about `x`
is carried into a box about `Φ x` of a size controlled by `K`. When `2j > dim E`, the equivalence
of cutoffs `Submodule.exists_uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul` returns to any
other nonzero cutoff.

When the hypotheses hold on all of `E`, no support condition is needed
(`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le`), and with a controlled right
inverse the uniformly local mixed norms of `f` and `f ∘ Φ` are equivalent
(`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_comp`).
A fibrewise linear tube chart `x ↦ φ (P_{Vᗮ} x) + A (P_{Vᗮ} x) (P_V x)` commutes with the normal
dilations and is its own chart in the rescaled coordinate
(`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_fiberwise_linear`).

## Main results

* `Submodule.pow_mul_norm_mixedIteratedFDeriv_comp_normalDilation_inv_sub_le`: the scaled mixed
  derivatives of the profile `η (N_{h⁻¹} (· - x))` are bounded by the derivatives of `η`.
* `Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset`: the change of
  tube chart for fields supported in the dilated image of the chart domain.
* `Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_fiberwise_linear`: the change
  of a fibrewise linear tube chart.
* `Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le`: the change of tube chart for a
  chart controlled in the rescaled coordinate on all of `E`.
* `Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_comp`:
  the equivalence under a change of tube chart with a controlled right inverse.

## Implementation notes

Fix a centre `x`. If the localization of `f ∘ Φ` about `x` vanishes there is nothing to
prove. Otherwise pick `y₀` where it does not vanish, and localize `f` with `χ` about `Φ y₀`. On the
box about `x`, wherever `f ∘ Φ` does not vanish, the rescaled distance from `Φ y` to `Φ y₀` is
`‖Φ' w - Φ' w₀‖ ≤ K ‖w - w₀‖ ≤ 2 K R`, with `w = N_{h⁻¹} y` and `w₀ = N_{h⁻¹} y₀` in `U`, so the
`χ`-localization of `f` about `Φ y₀` agrees with `f` at `Φ y`. Hence the localization of `f ∘ Φ`
about `x` is the profile `η (N_{h⁻¹} (· - x))` times the pullback along `Φ` of the
`χ`-localization of `f` about `Φ y₀`. The profile has the mixed semiclassical bounds
`h ^ (n - a) ‖∂^{a, n - a} (η (N_{h⁻¹} (· - x)))‖ ≤ B`
(`Submodule.pow_mul_norm_mixedIteratedFDeriv_comp_normalDilation_inv_sub_le`), so it is a
multiplier with constant `(j + 1)² 8ʲ B`
(`Submodule.mixedSemiclassicalSobolevNorm_smul_le_of_le_left`); the non-local change of tube chart
bounds the pullback by `(j + 1) K' 2ʲ` times the `χ`-localization, which is at most
`‖f‖_{j,h,V,χ}`.

## References

* T. Kato, *The Cauchy problem for quasi-linear symmetric hyperbolic systems*, Arch. Rational
  Mech. Anal. 58 (1975), 181–205 (uniformly local Sobolev spaces).
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

open MeasureTheory Module Function TopologicalSpace Set Metric
open scoped NNReal

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (V : Submodule ℝ E)
  [V.HasOrthogonalProjection] {j : ℕ} {h L c R B : ℝ} {K : ℝ≥0} {η χ : E → ℝ} {f : E → F}
  {Φ Φ' : E → E} {U : Opens E}

/-- **The profile of a localization has mixed semiclassical bounds.** For `h > 0` and a function
`η` whose derivatives through order `j` are bounded by `B`, the profile
`y ↦ η (N_{h⁻¹} (y - x))` of the localization about any centre `x` satisfies
`h ^ (n - a) ‖∂^{a, n - a} (η (N_{h⁻¹} (· - x)))‖ ≤ B` for `a ≤ n ≤ j`: each normal derivative
of the profile carries a factor `h⁻¹`, which the weight `h` cancels. -/
theorem pow_mul_norm_mixedIteratedFDeriv_comp_normalDilation_inv_sub_le {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {η : E → G} (hh : 0 < h)
    (hB : ∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B) (x : E) :
    ∀ n ≤ j, ∀ a ≤ n, ∀ y, h ^ (n - a) *
      ‖V.mixedIteratedFDeriv n a (fun y ↦ η (V.normalDilation h⁻¹ (y - x))) y‖ ≤ B := by
  intro n hn a _ y
  have hcomp : (fun y ↦ η (V.normalDilation h⁻¹ (y - x))) =
      fun y ↦ (η ∘ V.normalDilation h⁻¹) (y - x) := rfl
  rw [hcomp, mixedIteratedFDeriv_comp_sub,
    V.mixedIteratedFDeriv_comp_normalDilation_of_ne_zero n a η (inv_ne_zero hh.ne')]
  simp only [Pi.smul_apply, comp_apply, norm_smul, norm_pow,
    Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, one_mul]
  exact (V.norm_mixedIteratedFDeriv_le n a η _).trans (hB n hn _)

/-- **The localizations agree with those of a pulled-back localization.** If the localization of
`f ∘ Φ` about `x` does not vanish at `y₀`, then on the box about `x` the function `f ∘ Φ` agrees
with the pullback along `Φ` of the `χ`-localization of `f` about `Φ y₀`: wherever `f ∘ Φ` does not
vanish there, the rescaled distance from `Φ y` to `Φ y₀` is at most `2 K R`. -/
private theorem localization_comp_eq_localization_comp_localization
    (hηR : support η ⊆ closedBall 0 R) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R))) (hh : 0 < h)
    (hK : LipschitzOnWith K Φ' U)
    (hconj : ∀ x ∈ U, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U) {x y₀ : E}
    (hy₀ : η (V.normalDilation h⁻¹ (y₀ - x)) • (f ∘ Φ) y₀ ≠ 0) :
    (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) =
      fun y ↦ η (V.normalDilation h⁻¹ (y - x)) •
        ((fun z ↦ χ (V.normalDilation h⁻¹ (z - Φ y₀)) • f z) ∘ Φ) y := by
  -- Where `f ∘ Φ` does not vanish, the point lies in the dilated chart domain.
  have hmem (y : E) (hy : (f ∘ Φ) y ≠ 0) : V.normalDilation h⁻¹ y ∈ U ∧
      Φ y = V.normalDilation h (Φ' (V.normalDilation h⁻¹ y)) := by
    obtain ⟨w, hw, rfl⟩ := hsupp (subset_tsupport _ hy)
    rw [V.normalDilation_inv_normalDilation hh.ne']
    exact ⟨hw, hconj w hw⟩
  obtain ⟨hw₀, hΦy₀⟩ := hmem y₀ (right_ne_zero_of_smul hy₀)
  have hR₀ := mem_closedBall_zero_iff.1 (hηR (left_ne_zero_of_smul hy₀))
  funext y
  by_cases hy : η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y = 0
  · rcases smul_eq_zero.1 hy with hy | hy
    · simp only [hy, zero_smul]
    · simp only [comp_apply] at hy
      simp only [comp_apply, hy, smul_zero]
  obtain ⟨hw, hΦy⟩ := hmem y (right_ne_zero_of_smul hy)
  have hR := mem_closedBall_zero_iff.1 (hηR (left_ne_zero_of_smul hy))
  have hd : V.normalDilation h⁻¹ (Φ y - Φ y₀) =
      Φ' (V.normalDilation h⁻¹ y) - Φ' (V.normalDilation h⁻¹ y₀) := by
    rw [hΦy, hΦy₀, ← map_sub, V.normalDilation_inv_normalDilation hh.ne']
  have hsplit : V.normalDilation h⁻¹ y - V.normalDilation h⁻¹ y₀ =
      V.normalDilation h⁻¹ (y - x) - V.normalDilation h⁻¹ (y₀ - x) := by
    simp only [map_sub]
    abel
  have hχy : χ (V.normalDilation h⁻¹ (Φ y - Φ y₀)) = 1 := by
    refine hχ1 (mem_closedBall_zero_iff.2 ?_)
    rw [hd]
    calc ‖Φ' (V.normalDilation h⁻¹ y) - Φ' (V.normalDilation h⁻¹ y₀)‖
        ≤ K * ‖V.normalDilation h⁻¹ y - V.normalDilation h⁻¹ y₀‖ := hK.norm_sub_le hw hw₀
      _ ≤ K * (2 * R) := by
        gcongr
        rw [hsplit]
        linarith [norm_sub_le (V.normalDilation h⁻¹ (y - x)) (V.normalDilation h⁻¹ (y₀ - x))]
      _ = 2 * K * R := by ring
  simp only [comp_apply, hχy, one_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The localization of `f ∘ Φ` about each centre is bounded by the uniformly local mixed norm of
`f` with the larger cutoff `χ`. -/
private theorem mixedSemiclassicalSobolevNorm_localization_comp_le (hη : ContDiff ℝ j η)
    (hηR : support η ⊆ closedBall 0 R) (hηB : ∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B)
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R)))
    (hf : ContDiff ℝ j f) (hh : 0 < h) (hΦ' : TauCeti.Wkp.IsChangeOfVariables j U ⊤ Φ' L c)
    (hK : LipschitzOnWith K Φ' U)
    (hconj : ∀ x ∈ U, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U)
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • f y))
    (x : E) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) ≤
      (j + 1) ^ 2 * 8 ^ j * B * ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j) *
        V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f := by
  have hprof := V.pow_mul_norm_mixedIteratedFDeriv_comp_normalDilation_inv_sub_le hh hηB x
  have hB0 : 0 ≤ (j + 1) ^ 2 * 8 ^ j * B :=
    mul_nonneg (by positivity) (V.nonneg_of_forall_pow_mul_norm_mixedIteratedFDeriv_le hprof)
  have hK0 : 0 ≤ (j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j :=
    mul_nonneg (mul_nonneg (by positivity) (TauCeti.Wkp.compLBound_nonneg 2 j L hΦ'.pos))
      (by positivity)
  by_cases hz : ∀ y, η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y = 0
  · rw [show (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) = 0 from funext hz,
      mixedSemiclassicalSobolevNorm_zero]
    exact mul_nonneg (mul_nonneg hB0 hK0)
      (V.uniformlyLocalMixedSemiclassicalSobolevNorm_nonneg j hh.le χ f)
  push Not at hz
  obtain ⟨y₀, hy₀⟩ := hz
  -- Replace `f ∘ Φ` by the pullback of the `χ`-localization `g` of `f` about `Φ y₀`.
  rw [V.localization_comp_eq_localization_comp_localization hηR hχ1 hh hK hconj hsupp hy₀]
  set g : E → F := fun z ↦ χ (V.normalDilation h⁻¹ (z - Φ y₀)) • f z
  obtain ⟨hg, hgm⟩ := V.contDiff_and_memLp_localization hχ hχc hf hh.ne' (Φ y₀)
  have hgsupp : tsupport (g ∘ Φ) ⊆ V.normalDilation h '' U :=
    (tsupport_smul_subset_right (fun y ↦ χ (V.normalDilation h⁻¹ (Φ y - Φ y₀))) (f ∘ Φ)).trans
      hsupp
  obtain ⟨hgΦm, hgΦ⟩ :=
    V.memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le hg hgm hh hΦ'
      hconj hgsupp
  have hgΦc :=
    V.contDiff_comp_of_tsupport_subset_normalDilation_image hg hh.ne' hΦ'.contDiffOn hconj hgsupp
  have hηx : ContDiff ℝ j fun y ↦ η (V.normalDilation h⁻¹ (y - x)) :=
    hη.comp ((V.normalDilation h⁻¹).contDiff.comp (contDiff_id.sub contDiff_const))
  -- The profile is a multiplier, and the chart changes the norm of `g` by a bounded factor.
  calc V.mixedSemiclassicalSobolevNorm j h (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (g ∘ Φ) y)
      ≤ (j + 1) ^ 2 * 8 ^ j * B * V.mixedSemiclassicalSobolevNorm j h (g ∘ Φ) :=
        (V.mixedSemiclassicalSobolevNorm_smul_le_of_le_left (𝕜 := ℝ) hηx hgΦc hgΦm hh hprof).2
    _ ≤ (j + 1) ^ 2 * 8 ^ j * B *
        ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f) := by
        refine mul_le_mul_of_nonneg_left (hgΦ.trans (mul_le_mul_of_nonneg_left ?_ hK0)) hB0
        exact V.mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm hb
          (Φ y₀)
    _ = _ := by ring

/-- **Change of tube chart in the uniformly local mixed norm, for fields supported in the chart
domain.** Let `h > 0` and `N_h = normalDilation V h`. Let `Φ'`, the chart `Φ` read in the rescaled
normal coordinate (`Φ (N_h w) = N_h (Φ' w)` for `w ∈ U`), be a change of variables of order `j` on
the open set `U`, with derivatives of orders `1` through `j` bounded by `L` and Jacobian determinant
at least `c > 0`, and `K`-Lipschitz on `U`. Let `η` be a cutoff of class `Cʲ` supported in the
closed ball of radius `R` with derivatives through order `j` bounded by `B`, and `χ` a compactly
supported cutoff of class `Cʲ` equal to `1` on the closed ball of radius `2 K R`. For `f` of class
`Cʲ` whose `χ`-localizations are bounded above, with `f ∘ Φ` supported in `N_h '' U`, the
`η`-localizations of `f ∘ Φ` are bounded above and

`‖f ∘ Φ‖_{j,h,V,η} ≤ (j + 1)² 8ʲ B ((j + 1) K' 2ʲ) ‖f‖_{j,h,V,χ}`

with `K' = TauCeti.Wkp.compLBound 2 j L c`, a constant independent of `h`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset
    (hη : ContDiff ℝ j η) (hηR : support η ⊆ closedBall 0 R)
    (hηB : ∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B)
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R)))
    (hf : ContDiff ℝ j f) (hh : 0 < h) (hΦ' : TauCeti.Wkp.IsChangeOfVariables j U ⊤ Φ' L c)
    (hK : LipschitzOnWith K Φ' U)
    (hconj : ∀ x ∈ U, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U)
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • f y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦
          η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (f ∘ Φ) ≤
        (j + 1) ^ 2 * 8 ^ j * B * ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j) *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f := by
  have hle := V.mixedSemiclassicalSobolevNorm_localization_comp_le hη hηR hηB hχ hχc hχ1 hf hh hΦ'
    hK hconj hsupp hb
  exact ⟨⟨_, forall_mem_range.2 hle⟩, V.uniformlyLocalMixedSemiclassicalSobolevNorm_le hle⟩

/-- **Change of a fibrewise linear tube chart in the uniformly local mixed norm.** Let `φ` take
values in `Vᗮ`, let each `A p` be a linear map preserving `V`, and let
`Φ x = φ (P_{Vᗮ} x) + A (P_{Vᗮ} x) (P_V x)`. Such a chart commutes with the normal dilations, so it
is its own chart in the rescaled normal coordinate. If `Φ` is a change of variables of order `j`
on the open set `U` with constants `L` and `c`, and `K`-Lipschitz on `U`, then for cutoffs `η`
and `χ` as in `Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset`,
`h > 0` and `f` of class `Cʲ` whose `χ`-localizations are bounded above, with `f ∘ Φ` supported
in `N_h '' U`,

`‖f ∘ Φ‖_{j,h,V,η} ≤ (j + 1)² 8ʲ B ((j + 1) K' 2ʲ) ‖f‖_{j,h,V,χ}`

with `K' = TauCeti.Wkp.compLBound 2 j L c`. For `U` the tube `‖P_V x‖ < R'`, the constant does
not depend on `h`, while the fields are supported in the thin tube `‖P_V x‖ < R' h`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_fiberwise_linear {φ : E → E}
    {A : E → E →L[ℝ] E} (hφ : ∀ p, φ p ∈ Vᗮ) (hA : ∀ p, ∀ q ∈ V, A p q ∈ V)
    (hΦ : ∀ x, Φ x = φ (Vᗮ.starProjection x) + A (Vᗮ.starProjection x) (V.starProjection x))
    (hη : ContDiff ℝ j η) (hηR : support η ⊆ closedBall 0 R)
    (hηB : ∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B)
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R)))
    (hf : ContDiff ℝ j f) (hh : 0 < h) (hΦU : TauCeti.Wkp.IsChangeOfVariables j U ⊤ Φ L c)
    (hK : LipschitzOnWith K Φ U) (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U)
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • f y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦
          η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (f ∘ Φ) ≤
        (j + 1) ^ 2 * 8 ^ j * B * ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j) *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f :=
  V.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset hη hηR hηB hχ hχc hχ1
    hf hh hΦU hK (fun x _ ↦ by rw [hΦ, hΦ, V.normalDilation_add_apply_starProjection hφ hA])
    hsupp hb

/-- **Change of tube chart in the uniformly local mixed norm.** Let `h > 0` and
`N_h = normalDilation V h`, and let `Φ'`, the chart `Φ` read in the rescaled normal coordinate
(`Φ ∘ N_h = N_h ∘ Φ'`), be a `K`-Lipschitz change of variables of order `j` of the whole space,
with derivatives of orders `1` through `j` bounded by `L` and Jacobian determinant at least
`c > 0`. For cutoffs `η` and `χ` as in
`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset` and `f` of
class `Cʲ` whose `χ`-localizations are bounded above, the `η`-localizations of `f ∘ Φ` are bounded
above and `‖f ∘ Φ‖_{j,h,V,η} ≤ (j + 1)² 8ʲ B ((j + 1) K' 2ʲ) ‖f‖_{j,h,V,χ}` with
`K' = TauCeti.Wkp.compLBound 2 j L c`, uniformly in `h`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le (hη : ContDiff ℝ j η)
    (hηR : support η ⊆ closedBall 0 R) (hηB : ∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B)
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R)))
    (hf : ContDiff ℝ j f) (hh : 0 < h) (hΦ' : TauCeti.Wkp.IsChangeOfVariables j ⊤ ⊤ Φ' L c)
    (hK : LipschitzWith K Φ')
    (hconj : ∀ x, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • f y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦
          η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (f ∘ Φ) ≤
        (j + 1) ^ 2 * 8 ^ j * B * ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j) *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f :=
  V.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset hη hηR hηB hχ hχc hχ1
    hf hh hΦ' hK.lipschitzOnWith (fun x _ ↦ hconj x)
    (V.tsupport_subset_normalDilation_image_top hh.ne' _) hb

/-- **Equivalence of the uniformly local mixed norms under a change of tube chart.** Let `Φ` be a
chart with `Φ ∘ N_h = N_h ∘ Φ'`, where `Φ'` is a change of variables of the whole space of order
`j`, and let `Ψ` be a right inverse of `Φ` (`Φ (Ψ y) = y`), read in the rescaled normal coordinate
as a `K`-Lipschitz change of variables `Ψ'` of the whole space with constants `L` and `c`. For
cutoffs `η` and `χ` as in
`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset` and `f` of class
`Cʲ` such that the `χ`-localizations of `f ∘ Φ` are bounded above, the `η`-localizations of `f` are
bounded above and `‖f‖_{j,h,V,η} ≤ (j + 1)² 8ʲ B ((j + 1) K' 2ʲ) ‖f ∘ Φ‖_{j,h,V,χ}` with
`K' = TauCeti.Wkp.compLBound 2 j L c`. Together with
`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le`, the uniformly local mixed norms of
`f` and `f ∘ Φ` are equivalent up to a change of cutoff, with constants independent of `h`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_comp
    {Ψ Ψ' : E → E} {L' c' : ℝ} (hη : ContDiff ℝ j η) (hηR : support η ⊆ closedBall 0 R)
    (hηB : ∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B)
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R)))
    (hf : ContDiff ℝ j f) (hh : 0 < h) (hΦ' : TauCeti.Wkp.IsChangeOfVariables j ⊤ ⊤ Φ' L' c')
    (hconj : ∀ x, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hΨ' : TauCeti.Wkp.IsChangeOfVariables j ⊤ ⊤ Ψ' L c) (hK : LipschitzWith K Ψ')
    (hconj' : ∀ x, Ψ (V.normalDilation h x) = V.normalDilation h (Ψ' x))
    (hΦΨ : RightInverse Ψ Φ)
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f ≤
        (j + 1) ^ 2 * 8 ^ j * B * ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j) *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ (f ∘ Φ) := by
  have hfΦΨ : (f ∘ Φ) ∘ Ψ = f := funext fun y ↦ congrArg f (hΦΨ y)
  have hfΦ := V.contDiff_comp_of_tsupport_subset_normalDilation_image hf hh.ne' hΦ'.contDiffOn
    (fun x _ ↦ hconj x) (V.tsupport_subset_normalDilation_image_top hh.ne' _)
  have hle := V.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le hη hηR hηB hχ hχc hχ1 hfΦ hh
    hΨ' hK hconj' hb
  rwa [hfΦΨ] at hle

end Submodule
