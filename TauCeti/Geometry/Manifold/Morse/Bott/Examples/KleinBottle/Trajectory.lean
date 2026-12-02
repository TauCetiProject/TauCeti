/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.Calculus.Morse.ShearedTorus
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The trajectories of `cos θ` on the Klein bottle

On the Klein bottle `K = (ℝ × S¹) / ((t + 1, z) ∼ (t, conj z))` (`TauCeti.KleinBottle`), write
`[t, θ]` for the point `[t, e^{iθ}]` (`TauCeti.KleinBottle.mkAngle`). The height function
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
  up to `t ↦ t + 2` (`TauCeti.KleinBottle.mkAngle_eq_mkAngle_iff_of_mem_Ioo`).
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

* `TauCeti.KleinBottle.mkAngle`: the point `[t, e^{iθ}]` of the Klein bottle.
* `TauCeti.KleinBottle.levelSlice`: the level `{height = 0}` parametrized by `ℝ / 2ℤ`.

## Main results

* `TauCeti.hasDerivAt_neg_fst_prodMk_snd_add_shearedTorusField`: the seam symmetry of the sheared
  field for an even coefficient and an odd shear.
* `TauCeti.KleinBottle.mkAngle_eq_mkAngle_iff_of_mem_Ioo`: the representatives of a point off the
  critical circles.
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

/-- **The seam symmetry of the sheared field.** For an even coefficient `h` and an odd shear `a`,
the map `(θ, φ) ↦ (-θ, φ + c)` carries integral curves of `TauCeti.shearedTorusField h a` to
integral curves: it preserves the metric `h(θ) dθ² + (dφ - a(θ) dθ)²` and the function `cos θ`. -/
theorem hasDerivAt_neg_fst_prodMk_snd_add_shearedTorusField {h a : ℝ → ℝ} (heven : h.Even)
    (hodd : a.Odd) {γ : ℝ → ℝ × ℝ} (hγ : ∀ t, HasDerivAt γ (shearedTorusField h a (γ t)) t)
    (c t : ℝ) :
    HasDerivAt (fun s ↦ (-(γ s).1, (γ s).2 + c))
      (shearedTorusField h a (-(γ t).1, (γ t).2 + c)) t := by
  have h1 : HasDerivAt (fun s ↦ -(γ s).1) (-(sin (γ t).1 / h (γ t).1)) t :=
    (hasDerivAt_fst_of_hasDerivAt_shearedTorusField hγ t).neg
  have h2 : HasDerivAt (fun s ↦ (γ s).2 + c) (shearedTorusField h a (γ t)).2 t :=
    ((hasFDerivAt_snd (p := γ t)).comp_hasDerivAt t (hγ t)).add_const c
  refine HasDerivAt.congr_deriv (HasDerivAt.prodMk h1 h2) ?_
  simp only [shearedTorusField_apply, sin_neg, heven _, hodd _, neg_div, neg_mul_neg]

namespace KleinBottle

attribute [local instance] finrank_real_complex_fact'

/-! ### Angular coordinates on the Klein bottle -/

/-- The point `[t, e^{iθ}]` of the Klein bottle. -/
def mkAngle (t θ : ℝ) : KleinBottle :=
  mk t (Circle.homeomorphSphere (Circle.exp θ))

theorem mkAngle_def (t θ : ℝ) : mkAngle t θ = mk t (Circle.homeomorphSphere (Circle.exp θ)) :=
  (rfl)

/-- The height of `[t, e^{iθ}]` is `cos θ`. -/
@[simp]
theorem height_mkAngle (t θ : ℝ) : height (mkAngle t θ) = cos θ := by
  simp [mkAngle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The projection of `[t, e^{iθ}]` to the base circle `ℝ / ℤ` is `t`. -/
@[simp]
theorem proj_mkAngle (t θ : ℝ) :
    SmoothMappingTorus.proj conjCircleDiffeomorph (mkAngle t θ) = t :=
  SmoothMappingTorus.proj_mk _ t _

/-- Conjugation sends `e^{iθ}` to `e^{-iθ}`. -/
private theorem conjCircleDiffeomorph_exp (θ : ℝ) :
    conjCircleDiffeomorph (Circle.homeomorphSphere (Circle.exp θ)) =
      Circle.homeomorphSphere (Circle.exp (-θ)) := by
  refine Subtype.ext ?_
  rw [coe_conjCircleDiffeomorph, coe_conjSphere]
  simp only [Circle.coe_homeomorphSphere_apply, Circle.coe_exp, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]

/-- **The seam of the Klein bottle**: `[t + 1, θ] = [t, -θ]`. -/
theorem mkAngle_add_one (t θ : ℝ) : mkAngle (t + 1) θ = mkAngle t (-θ) := by
  rw [mkAngle, mk, SmoothMappingTorus.mk_add_one, conjCircleDiffeomorph_exp]
  rfl

/-- The seam read backwards: `[t - 1, -θ] = [t, θ]`. -/
theorem mkAngle_sub_one_neg (t θ : ℝ) : mkAngle (t - 1) (-θ) = mkAngle t θ := by
  rw [← mkAngle_add_one, sub_add_cancel]

/-- Going twice around the base returns to the same point: `[t + 2, θ] = [t, θ]`. -/
theorem periodic_mkAngle (θ : ℝ) : Periodic (fun t ↦ mkAngle t θ) 2 := fun t ↦ by
  beta_reduce
  rw [show t + 2 = t + 1 + 1 by ring, mkAngle_add_one, mkAngle_add_one, neg_neg]

/-- The angle is defined modulo `2π`. -/
theorem mkAngle_add_two_pi (t θ : ℝ) : mkAngle t (θ + 2 * π) = mkAngle t θ := by
  rw [mkAngle, mkAngle, Circle.periodic_exp θ]

/-- The angle `0` is the maximum circle `C₁`. -/
theorem mkAngle_zero (t : ℝ) : mkAngle t 0 = criticalCircle 1 (.inl rfl) t := by
  rw [criticalCircle_coe, mkAngle, Circle.exp_zero, Circle.homeomorphSphere_one]

/-- The angle `π` is the minimum circle `C₀`. -/
theorem mkAngle_pi (t : ℝ) : mkAngle t π = criticalCircle (-1) (.inr rfl) t := by
  rw [criticalCircle_coe, mkAngle]
  congr 1
  exact Subtype.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I, Metric.unitSphere.coe_one])

/-- The angle `-π` is the minimum circle `C₀` too. -/
theorem mkAngle_neg_pi (t : ℝ) : mkAngle t (-π) = criticalCircle (-1) (.inr rfl) t := by
  rw [← mkAngle_pi, ← mkAngle_add_two_pi t (-π)]
  ring_nf

/-- The map `(θ, t) ↦ [t, e^{iθ}]` from the cover is continuous. -/
theorem continuous_mkAngle : Continuous fun x : ℝ × ℝ ↦ mkAngle x.2 x.1 :=
  (SmoothMappingTorus.continuous_uncurry_mk conjCircleDiffeomorph).comp
    (continuous_snd.prodMk
      (Circle.homeomorphSphere.continuous.comp (Circle.exp.continuous.comp continuous_fst)))

/-- Every point of the Klein bottle is `[t, e^{iθ}]` for some `t` and some `0 ≤ θ ≤ π`: an angle
in `(-π, 0)` is moved across the seam. -/
theorem exists_mkAngle_eq (x : KleinBottle) : ∃ t, ∃ θ ∈ Icc 0 π, mkAngle t θ = x := by
  obtain ⟨⟨t, z⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective conjCircleDiffeomorph x
  set θ := Complex.arg (Circle.homeomorphSphere.symm z : ℂ)
  have hz : mkAngle t θ = mk t z := by
    rw [mkAngle, Circle.exp_arg, Homeomorph.apply_symm_apply]
  rcases le_or_gt 0 θ with hθ | hθ
  · exact ⟨t, θ, ⟨hθ, Complex.arg_le_pi _⟩, hz⟩
  · have hπ := Complex.neg_pi_lt_arg (Circle.homeomorphSphere.symm z : ℂ)
    refine ⟨t - 1, -θ, ⟨by linarith, by linarith⟩, ?_⟩
    rw [mkAngle_sub_one_neg, hz]
    rfl

/-- **The representatives of a point off the critical circles.** Two points `[s, θ]` and
`[s', θ']` with angles in `(0, π)` agree exactly when `θ = θ'` and `s - s'` is an even integer:
moving `s` by an odd integer crosses the seam, which reflects the angle into `(-π, 0)`. -/
theorem mkAngle_eq_mkAngle_iff_of_mem_Ioo {s s' θ θ' : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hθ' : θ' ∈ Ioo 0 π) : mkAngle s θ = mkAngle s' θ' ↔ θ = θ' ∧ ∃ k : ℤ, s = s' + 2 * k := by
  constructor
  · intro heq
    have hcos : cos θ = cos θ' := by
      simpa only [height_mkAngle] using congrArg height heq
    have hθθ' : θ = θ' := injOn_cos (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hθ') hcos
    subst hθθ'
    refine ⟨rfl, ?_⟩
    have hproj := congrArg (SmoothMappingTorus.proj conjCircleDiffeomorph) heq
    simp only [proj_mkAngle] at hproj
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hproj)
    rw [zsmul_eq_mul, mul_one] at hk
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · exact ⟨m, by push_cast at hk; linarith⟩
    · exfalso
      have hs : s = s' + 1 + m * 2 := by push_cast at hk; linarith
      have hper : mkAngle (s' + 1 + m * 2) θ = mkAngle (s' + 1) θ :=
        (periodic_mkAngle θ).int_mul m _
      rw [hs, hper, mkAngle_add_one] at heq
      have hsin := congrArg (fun x ↦ ((x : sphere (0 : ℂ) 1) : ℂ).im)
        (SmoothMappingTorus.mk_injective conjCircleDiffeomorph s' heq)
      simp only [Circle.coe_homeomorphSphere_apply, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im, sin_neg] at hsin
      linarith [sin_pos_of_mem_Ioo hθ]
  · rintro ⟨rfl, k, rfl⟩
    have hper : mkAngle (s' + k * 2) θ = mkAngle s' θ := (periodic_mkAngle θ).int_mul k s'
    rw [← hper, mul_comm]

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

theorem injective_levelSlice : Injective levelSlice := by
  intro x y hxy
  induction x using QuotientAddGroup.induction_on with | H s => ?_
  induction y using QuotientAddGroup.induction_on with | H s' => ?_
  rw [levelSlice_coe, levelSlice_coe,
    mkAngle_eq_mkAngle_iff_of_mem_Ioo pi_div_two_mem_Ioo pi_div_two_mem_Ioo] at hxy
  obtain ⟨-, k, hk⟩ := hxy
  exact QuotientAddGroup.eq_iff_sub_mem.2
    (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [zsmul_eq_mul, hk]; ring⟩)

theorem continuous_levelSlice : Continuous levelSlice :=
  (continuous_mkAngle.comp (continuous_const.prodMk continuous_id)).quotient_liftOn' _

/-- The level slice is a circle `ℝ / 2ℤ` embedded in the Klein bottle. -/
theorem isClosedEmbedding_levelSlice : Topology.IsClosedEmbedding levelSlice :=
  haveI : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  continuous_levelSlice.isClosedEmbedding injective_levelSlice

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
    have : θ = π / 2 := injOn_cos hθ ⟨by positivity, by linarith [pi_pos]⟩ hcos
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

/-- An integral curve through the upper half of the cover passes through every point `(θ, t)`
with `0 < θ < π` of its own line `t = const`. -/
private theorem exists_eq_of_mem_Ioo_zero_pi
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) (h0 : (γ 0).1 ∈ Ioo 0 π) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) : ∃ τ, γ τ = (θ, (γ 0).2) := by
  have hcont : Continuous fun t ↦ (γ t).1 :=
    continuous_fst.comp (continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt)
  have hbot := (continuous_fst.tendsto _).comp
    (tendsto_atBot_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi hh hhp hpos
      continuous_const hγ h0)
  have htop := (continuous_fst.tendsto _).comp
    (tendsto_atTop_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi hh hhp hpos
      continuous_const hγ h0)
  obtain ⟨a, ha⟩ := (hbot.eventually (gt_mem_nhds hθ.1)).exists
  obtain ⟨b, hb⟩ := (htop.eventually (lt_mem_nhds hθ.2)).exists
  obtain ⟨τ, hτ⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨a, ha.le⟩ ⟨b, hb.le⟩
  exact ⟨τ, Prod.ext hτ (snd_eq_of_hasDerivAt_shearedTorusField hγ fun _ _ ↦ rfl)⟩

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
  · obtain ⟨τ, hτ⟩ := exists_eq_of_mem_Ioo_zero_pi hh hhp hpos (hγ t) (hmem t) hθ'
    exact ⟨τ, by rw [hτ, hγ0]⟩
  · rintro p ⟨s, rfl, τ, hτ⟩
    rw [hsnd, mkAngle_eq_mkAngle_iff_of_mem_Ioo (hfst s τ) hθ'] at hτ
    obtain ⟨-, k, hk⟩ := hτ
    exact QuotientAddGroup.eq_iff_sub_mem.2
      (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [zsmul_eq_mul, hk]; ring⟩)

end Trajectory

end KleinBottle

end TauCeti
