/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.ShearedTorus
public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Basic

/-!
# The trajectories of `cos θ` on the Klein bottle

On the Klein bottle `K = (ℝ × S¹) / ((t + 1, z) ∼ (t, conj z))` (`TauCeti.KleinBottle`), write
`[t, θ]` for the point `[t, e^{iθ}]` (`TauCeti.KleinBottle.mkAngle`, defined with the Klein bottle
in `TauCeti.Geometry.Manifold.Instances.KleinBottle`). The height function
`[t, θ] ↦ cos θ` (`TauCeti.KleinBottle.height`) is Morse–Bott, with the maximum circle
`C₁ = {θ = 0}`, whose negative normal line is the Möbius line, and the minimum circle
`C₀ = {θ = π}`. This file describes its trajectories for a product metric `h(θ) dθ² + dt²` with
`h` even, `2π`-periodic and positive, and shows that the trajectories from `C₁` to `C₀` form a
circle `ℝ / 2ℤ`, the connected double cover of `C₁ = ℝ / ℤ`.

The work takes place on the cover `ℝ × ℝ` with coordinates `(θ, t)`, where the negative gradient of
`cos θ` for the metric is the field `(sin θ / h θ) ∂_θ` of `TauCeti.shearedTorusField h 0`, the
sheared torus of `TauCeti.Analysis.Calculus.Morse.ShearedTorus` without shear. The covering map is
`(θ, t) ↦ [t, θ]`.

* **The seam.** The identification `[t + 1, θ] = [t, -θ]` (`TauCeti.KleinBottle.mkAngle_add_one`)
  is a symmetry of the metric exactly because `h` is even. More generally, for an even coefficient
  `h` and an odd shear `a`, the seam `(θ, t) ↦ (-θ, t + c)` carries integral curves of the sheared
  field to integral curves
  (`TauCeti.hasDerivAt_neg_fst_prodMk_snd_add_shearedTorusField`). So the integral curves of the
  cover are permuted by the deck transformations of the Klein bottle, and the trajectories
  through the upper half `0 < θ < π` and the lower half `-π < θ < 0` of the cover are exchanged
  by the seam: the upper trajectory through `(θ, t)` and the lower trajectory through
  `(-θ, t - 1)` have the same image in `K`
  (`TauCeti.KleinBottle.mkAngle_sub_one_neg`).
* **Trajectories keep `t` constant.** Without shear the coordinate `t` is constant along every
  trajectory (`TauCeti.snd_eq_of_hasDerivAt_shearedTorusField`), so a trajectory through `[t, θ]`
  with `0 < θ < π` runs from `[t, 0] ∈ C₁` to `[t, π] ∈ C₀`
  (`TauCeti.KleinBottle.tendsto_atBot_mkAngle_of_mem_Ioo_zero_pi`,
  `TauCeti.KleinBottle.tendsto_atTop_mkAngle_of_mem_Ioo_zero_pi`), and one through the lower half
  runs from `[t, 0]` to `[t, -π] = [t, π]`.
* **The level slice.** The level `{height = 0}`, which every trajectory from `C₁` to `C₀`
  crosses, is the circle `ℝ / 2ℤ`, embedded by `[s] ↦ [s, π / 2]`
  (`TauCeti.KleinBottle.levelSlice`, `TauCeti.KleinBottle.isClosedEmbedding_levelSlice`,
  `TauCeti.KleinBottle.range_levelSlice`): the point `[s + 1, π / 2]` is `[s, -π / 2]`, on the
  other side of `C₁`, and only `[s + 2, π / 2]` returns to `[s, π / 2]`. More precisely, every
  point of `K` off the two critical circles has a unique representative `[t, θ]` with `0 < θ < π`
  up to `t ↦ t + 2`, that is, a unique angle `θ` and a unique class `[t] ∈ ℝ / 2ℤ`
  (`TauCeti.KleinBottle.mkAngle_eq_mkAngle_iff_of_mem_Ioo`).
* **The trajectory space.** Let `γ s` be integral curves through `(π / 2, s)`. Every point of `K`
  off the critical circles lies on the image of `γ s` for exactly one `s` modulo `2`
  (`TauCeti.KleinBottle.existsUnique_mkAngle_eq_of_height_mem_Ioo`). The trajectory of `γ s`
  starts at `[s, 0]` on `C₁` and ends at `[s, π]` on `C₀`, so both endpoint maps are the double
  cover `ℝ / 2ℤ → ℝ / ℤ`, `[s] ↦ [s]`, after identifying both critical circles with `ℝ / ℤ`
  through `TauCeti.KleinBottle.criticalCircle`.

**Signs.** Over a short arc of `C₁` around `[s, 0]`, the two sheets of this double cover are the
images of `γ s` and of `γ (s + 1)`; by the seam, the second is the lower trajectory through
`(-π / 2, s)` of the cover. Read in the chart of the cover near `(0, s)`, with the frame `∂_θ` of
the negative normal line of `C₁`, the first leaves `C₁` in the direction `+∂_θ` and the second in
the direction `-∂_θ`, since `θ` keeps its sign along each trajectory
(`TauCeti.fst_mem_Ioo_of_hasDerivAt_shearedTorusField`). Their endpoint contributions to the
trajectory correspondence `C_*(C₁; o(ν⁻)) → C_*(C₀)` therefore have opposite signs and cancel,
which is why the finite Bott model `TauCeti.BottChainData.circleMappingTorus` has no
correspondence from `C₁` to `C₀`. The comparison with geometric chains or currents, which turns
these observations into the vanishing of the correspondence on chains, is not formalized here;
nor is the descent of the field to a vector field on the Klein bottle itself.

## Main definitions

* `TauCeti.KleinBottle.levelSlice`: the level `{height = 0}` parametrized by `ℝ / 2ℤ`.

## Main results

* `TauCeti.KleinBottle.isClosedEmbedding_levelSlice`, `TauCeti.KleinBottle.range_levelSlice`: the
  level slice is a circle `ℝ / 2ℤ`.
* `TauCeti.KleinBottle.tendsto_atBot_mkAngle_of_mem_Ioo_zero_pi` and its siblings: the endpoints
  of the trajectories.
* `TauCeti.KleinBottle.existsUnique_mkAngle_eq_of_height_mem_Ioo`: the trajectories from `C₁` to
  `C₀` are parametrized by `ℝ / 2ℤ`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (Morse–Bott homology and its orientation local systems).
* A. Banyaga and D. Hurtubise, *Lectures on Morse homology*, Kluwer Texts in the Mathematical
  Sciences 29, Springer, 2004, Chapter 6 (trajectory spaces between critical submanifolds).
-/

public section

noncomputable section

open Real Set Filter Topology Function Metric

namespace TauCeti

namespace KleinBottle

attribute [local instance] finrank_real_complex_fact'

/-! ### The critical circles in angular coordinates -/

/-- The height of `[t, e^{iθ}]` is `cos θ`. -/
@[simp]
theorem height_mkAngle (t θ : ℝ) : height (mkAngle t θ) = cos θ := by
  rw [mkAngle_def, height_mk, Circle.coe_homeomorphSphere_exp_re]

/-- The angle `0` is the maximum circle `C₁`. -/
theorem mkAngle_zero (t : ℝ) : mkAngle t 0 = criticalCircle 1 (.inl rfl) t := by
  rw [criticalCircle_coe, mkAngle_def, Circle.exp_zero, Circle.homeomorphSphere_one]

/-- The angle `π` is the minimum circle `C₀`. -/
theorem mkAngle_pi (t : ℝ) : mkAngle t π = criticalCircle (-1) (.inr rfl) t := by
  rw [criticalCircle_coe, mkAngle_def]
  congr 1
  exact Subtype.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I, Metric.unitSphere.coe_one])

/-- The angle `-π` is the minimum circle `C₀` too. -/
theorem mkAngle_neg_pi (t : ℝ) : mkAngle t (-π) = criticalCircle (-1) (.inr rfl) t := by
  rw [← mkAngle_pi, ← mkAngle_add_two_pi t (-π), show -π + 2 * π = π by ring]

/-! ### The level slice -/

/-- **The level slice** `{height = 0}` of the Klein bottle, parametrized by `ℝ / 2ℤ`:
`[s] ↦ [s, e^{iπ/2}]`. It is well defined since going twice around the base is the identity. -/
def levelSlice : AddCircle (2 : ℝ) → KleinBottle :=
  (periodic_mkAngle (π / 2)).lift

@[simp]
theorem levelSlice_coe (s : ℝ) : levelSlice s = mkAngle s (π / 2) :=
  (periodic_mkAngle (π / 2)).lift_coe s

private theorem pi_div_two_mem_Ioo : π / 2 ∈ Ioo 0 π :=
  ⟨by positivity, by linarith [pi_pos]⟩

/-- Going once around the base moves the level slice to the other side of the maximum circle:
`[s + 1, π / 2] = [s, -π / 2]`. -/
theorem levelSlice_coe_add_one (s : ℝ) : levelSlice ((s + 1 : ℝ)) = mkAngle s (-(π / 2)) := by
  rw [levelSlice_coe, mkAngle_add_one]

theorem levelSlice_injective : Injective levelSlice := by
  intro x y hxy
  induction x using QuotientAddGroup.induction_on with | H s => ?_
  induction y using QuotientAddGroup.induction_on with | H s' => ?_
  rw [levelSlice_coe, levelSlice_coe,
    mkAngle_eq_mkAngle_iff_of_mem_Ioo pi_div_two_mem_Ioo pi_div_two_mem_Ioo] at hxy
  exact hxy.2

theorem continuous_levelSlice : Continuous levelSlice :=
  (continuous_mkAngle.comp (continuous_const.prodMk continuous_id)).quotient_liftOn' _

/-- The level slice is a circle `ℝ / 2ℤ` embedded in the Klein bottle. -/
theorem isClosedEmbedding_levelSlice : Topology.IsClosedEmbedding levelSlice :=
  haveI : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  continuous_levelSlice.isClosedEmbedding levelSlice_injective

/-- **The level slice is the level `{height = 0}`.** -/
theorem range_levelSlice : range levelSlice = height ⁻¹' {0} := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    induction y using QuotientAddGroup.induction_on with | H s => ?_
    simp
  · obtain ⟨t, θ, hθ, rfl⟩ := exists_mkAngle_eq x
    have hcos : cos θ = cos (π / 2) := by
      simpa [cos_pi_div_two] using hx
    have : θ = π / 2 := injOn_cos hθ (Ioo_subset_Icc_self pi_div_two_mem_Ioo) hcos
    exact ⟨t, by rw [levelSlice_coe, this]⟩

/-! ### Trajectories of the product metric -/

section Trajectory

variable {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hhp : Periodic h (2 * π)) (hpos : ∀ θ, 0 < h θ)
include hh hhp hpos

variable {γ : ℝ → ℝ × ℝ}

/-- **The source of a trajectory through the upper half.** For the product metric
`h(θ) dθ² + dt²`, the trajectory of the cover through `(θ, t)` with `0 < θ < π` starts on the
maximum circle at `[t, 0]`. -/
theorem tendsto_atBot_mkAngle_of_mem_Ioo_zero_pi
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) (h0 : (γ 0).1 ∈ Ioo 0 π) :
    Tendsto (fun t ↦ mkAngle (γ t).2 (γ t).1) atBot
      (𝓝 (criticalCircle 1 (.inl rfl) (γ 0).2)) := by
  have hlim := tendsto_atBot_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi hh hhp hpos
    (a := 0) continuous_const hγ h0
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, sub_zero] at hlim
  rw [← mkAngle_zero]
  exact (continuous_mkAngle.tendsto (0, (γ 0).2)).comp hlim

/-- **The target of a trajectory through the upper half.** It ends on the minimum circle at
`[t, π]`. -/
theorem tendsto_atTop_mkAngle_of_mem_Ioo_zero_pi
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) (h0 : (γ 0).1 ∈ Ioo 0 π) :
    Tendsto (fun t ↦ mkAngle (γ t).2 (γ t).1) atTop
      (𝓝 (criticalCircle (-1) (.inr rfl) (γ 0).2)) := by
  have hlim := tendsto_atTop_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi hh hhp hpos
    (a := 0) continuous_const hγ h0
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, sub_zero, add_zero] at hlim
  rw [← mkAngle_pi]
  exact (continuous_mkAngle.tendsto (π, (γ 0).2)).comp hlim

/-- **The source of a trajectory through the lower half.** The trajectory of the cover through
`(θ, t)` with `-π < θ < 0` also starts at `[t, 0]`. -/
theorem tendsto_atBot_mkAngle_of_mem_Ioo_neg_pi_zero
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) (h0 : (γ 0).1 ∈ Ioo (-π) 0) :
    Tendsto (fun t ↦ mkAngle (γ t).2 (γ t).1) atBot
      (𝓝 (criticalCircle 1 (.inl rfl) (γ 0).2)) := by
  have hlim := tendsto_atBot_of_hasDerivAt_shearedTorusField_of_mem_Ioo_neg_pi_zero hh hhp hpos
    (a := 0) continuous_const hγ h0
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, sub_zero] at hlim
  rw [← mkAngle_zero]
  exact (continuous_mkAngle.tendsto (0, (γ 0).2)).comp hlim

/-- **The target of a trajectory through the lower half.** It ends at `[t, -π] = [t, π]`. -/
theorem tendsto_atTop_mkAngle_of_mem_Ioo_neg_pi_zero
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) (h0 : (γ 0).1 ∈ Ioo (-π) 0) :
    Tendsto (fun t ↦ mkAngle (γ t).2 (γ t).1) atTop
      (𝓝 (criticalCircle (-1) (.inr rfl) (γ 0).2)) := by
  have hlim := tendsto_atTop_of_hasDerivAt_shearedTorusField_of_mem_Ioo_neg_pi_zero hh hhp hpos
    (a := 0) continuous_const hγ h0
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, sub_zero] at hlim
  rw [← mkAngle_neg_pi]
  exact (continuous_mkAngle.tendsto (-π, (γ 0).2)).comp hlim

/-- **The trajectories from `C₁` to `C₀` form the circle `ℝ / 2ℤ`.** Let `γ s` be an integral
curve of the cover through `(π / 2, s)`, so that its image in the Klein bottle passes through
`levelSlice s` and runs from `[s, 0] ∈ C₁` to `[s, π] ∈ C₀`. Every point `x` of the Klein bottle
off the two critical circles lies on the image of `γ s` for exactly one `s` modulo `2`. Both
endpoint maps `[s] ↦ [s]` are therefore the connected double cover `ℝ / 2ℤ → ℝ / ℤ`. -/
theorem existsUnique_mkAngle_eq_of_height_mem_Ioo (γ : ℝ → ℝ → ℝ × ℝ)
    (hγ : ∀ s t, HasDerivAt (γ s) (shearedTorusField h 0 (γ s t)) t)
    (hγ0 : ∀ s, γ s 0 = (π / 2, s)) {x : KleinBottle} (hx : height x ∈ Ioo (-1) 1) :
    ∃! p : AddCircle (2 : ℝ), ∃ s : ℝ, (s : AddCircle (2 : ℝ)) = p ∧
      ∃ τ, mkAngle (γ s τ).2 (γ s τ).1 = x := by
  have hmem (s : ℝ) : (γ s 0).1 ∈ Ioo 0 π := by rw [hγ0]; exact pi_div_two_mem_Ioo
  have hsnd (s τ : ℝ) : (γ s τ).2 = s := by
    rw [snd_eq_of_hasDerivAt_shearedTorusField (hγ s) fun _ _ ↦ rfl, hγ0]
  have hfst (s τ : ℝ) : (γ s τ).1 ∈ Ioo 0 π :=
    fst_mem_Ioo_of_hasDerivAt_shearedTorusField hh hhp hpos (hγ s) sin_zero sin_pi (hmem s) τ
  obtain ⟨t, θ, hθ, rfl⟩ := exists_mkAngle_eq x
  have hθ' : θ ∈ Ioo 0 π := by
    rw [height_mkAngle] at hx
    refine ⟨hθ.1.lt_of_ne ?_, hθ.2.lt_of_ne ?_⟩
    · rintro rfl
      simp at hx
    · rintro rfl
      simp at hx
  refine ⟨t, ⟨t, rfl, ?_⟩, ?_⟩
  · obtain ⟨τ, hτ⟩ :=
      exists_fst_eq_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi hh hhp hpos (hγ t)
        (hmem t) hθ'
    exact ⟨τ, by rw [hτ, hsnd]⟩
  · rintro p ⟨s, rfl, τ, hτ⟩
    rw [hsnd, mkAngle_eq_mkAngle_iff_of_mem_Ioo (hfst s τ) hθ'] at hτ
    exact hτ.2

end Trajectory

end KleinBottle

end TauCeti
