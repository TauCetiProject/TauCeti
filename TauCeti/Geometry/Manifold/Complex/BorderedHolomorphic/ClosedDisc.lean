/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.Interior
public import TauCeti.Topology.Constructions.DoubleAlong.Disc
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The closed unit disc as a Riemann surface with boundary

The closed unit disc `Complex.UnitClosedDisc` is a Riemann surface with boundary, modelled on the
closed upper half-plane. For a point `ζ` of the unit circle, the Cayley chart
`Complex.UnitClosedDisc.cayleyChart ζ` is `z ↦ I (ζ - z) / (ζ + z)`. It is defined on the closed
disc minus `-ζ`, its image is the whole closed upper half-plane, and its inverse is
`w ↦ ζ (I - w) / (w + I)`: the imaginary part of `I (ζ - z) / (ζ + z)` is
`(1 - ‖z‖²) / ‖ζ + z‖²`, so the image of `z` is real exactly when `‖z‖ = 1`. The atlas consists of
the Cayley charts for all `ζ`; the chart at `z` uses `ζ = 1` when `0 ≤ re z` and `ζ = -1`
otherwise. The transition maps are Möbius maps preserving the closed upper half-plane, with their
pole on the real axis, so they are holomorphic on their domains, up to the boundary, and lie in
the bordered holomorphic groupoid.

The manifold interior is the open unit disc, and the manifold boundary is the unit circle, which
`Complex.UnitClosedDisc.homeomorphClosedBall` identifies with `TauCeti.DoubleAlong.discBoundary`,
the boundary along which `TauCeti.DoubleAlong` doubles the disc to the Riemann sphere. The
inclusion of the closed disc into `ℂ` is smooth up to the boundary, and the inclusion of the
interior into `ℂ` is analytic for the complex structure induced on the interior.
The interior is biholomorphic to the open unit disc `unitBallOpens ℂ` by the identity on complex
coordinates.

Mathlib's `closedBall (0 : ℂ) 1` already carries the half-space atlas
`TauCeti.instChartedSpaceClosedBallComplex` modelled on `EuclideanHalfSpace 2`. The Cayley atlas
is put on the type synonym `Complex.UnitClosedDisc` instead, which keeps the two charted space
structures on separate types.

## Main declarations

* `Complex.UnitClosedDisc.cayleyChart`: the Cayley chart attached to a point of the unit circle.
* `Complex.UnitClosedDisc.instChartedSpace`: the atlas of Cayley charts.
* `Complex.UnitClosedDisc.instHasGroupoid`: the Cayley charts have bordered holomorphic
  transition maps, so the closed disc is a Riemann surface with boundary.
* `Complex.UnitClosedDisc.mem_borderedInterior_iff`,
  `Complex.UnitClosedDisc.notMem_borderedInterior_iff` and
  `Complex.UnitClosedDisc.compl_borderedInterior`: the interior is the open disc and its
  complement is the unit circle, which
  `Complex.UnitClosedDisc.image_homeomorphClosedBall_compl_borderedInterior` identifies with
  `TauCeti.DoubleAlong.discBoundary`.
* `Complex.UnitClosedDisc.contMDiff_coe`: the inclusion of the closed disc into `ℂ` is smooth up
  to the boundary.
* `Complex.UnitClosedDisc.contMDiff_coe_borderedInterior`: the inclusion of the interior into
  `ℂ` is analytic for the induced complex structure.
* `Complex.UnitClosedDisc.borderedInteriorDiffeomorphUnitBall`: the biholomorphism of the
  interior with the open unit disc.

## References

* L. V. Ahlfors and L. Sario, *Riemann Surfaces*, Princeton University Press, 1960, Ch. II, for
  bordered Riemann surfaces.
-/

public section

noncomputable section

open Set Metric Filter TauCeti
open scoped Manifold ContDiff Topology Complex.UnitDisc

namespace Complex.UnitClosedDisc

/-! ### Cayley charts -/

private theorem ne_zero_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ζ ≠ 0 :=
  ne_zero_of_norm_ne_zero (hζ ▸ one_ne_zero)

private theorem add_ne_zero_of_ne_neg {ζ z : ℂ} (hz : z ≠ -ζ) : ζ + z ≠ 0 :=
  fun h ↦ hz (eq_neg_of_add_eq_zero_right h)

/-- The Cayley chart attached to a point `ζ` of the unit circle: the map
`z ↦ I (ζ - z) / (ζ + z)` from the closed unit disc minus `-ζ` onto the closed upper half-plane,
with inverse `w ↦ ζ (I - w) / (w + I)`. It sends `ζ` to `0` and `0` to `I`. -/
def cayleyChart (ζ : ℂ) (hζ : ‖ζ‖ = 1) : OpenPartialHomeomorph 𝕔𝔻 ClosedUpperHalfPlane where
  toFun z := ⟨I * (ζ - z) / (ζ + z), im_I_mul_sub_div_add_nonneg (hζ ▸ z.norm_le_one)⟩
  invFun w := mk (ζ * (I - w) / (w + I)) (norm_mul_I_sub_div_add_I_le_one hζ.le w.property)
  source := {z : 𝕔𝔻 | (z : ℂ) ≠ -ζ}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := by
    rw [mem_ofPred_eq, coe_mk]
    exact mul_I_sub_div_add_I_ne_neg (ne_zero_of_norm_eq_one hζ) _
  left_inv' z hz := coe_injective <| by
    rw [coe_mk]
    exact mul_I_sub_I_mul_sub_div_add_div_add_I (ne_zero_of_norm_eq_one hζ)
      (add_ne_zero_of_ne_neg hz)
  right_inv' w _ := Subtype.ext <| by
    simp only [coe_mk]
    exact I_mul_sub_mul_I_sub_div_add_I_div_add (ne_zero_of_norm_eq_one hζ)
      (add_I_ne_zero_of_im_nonneg w.property)
  open_source := isOpen_ne_fun continuous_coe continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine (Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff).2 fun z hz ↦ ?_
    exact ((contDiffAt_I_mul_sub_div_add (n := 0) ζ (add_ne_zero_of_ne_neg hz)).continuousAt.comp
      continuous_coe.continuousAt).continuousWithinAt
  continuousOn_invFun := by
    refine (isEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun w ↦ ?_)
    simp only [Function.comp_def, coe_mk]
    exact (contDiffAt_mul_I_sub_div_add_I (n := 0) ζ
      (add_I_ne_zero_of_im_nonneg w.property)).continuousAt.comp continuous_subtypeVal.continuousAt

variable {ζ : ℂ} {hζ : ‖ζ‖ = 1}

/-- A Cayley chart is `z ↦ I (ζ - z) / (ζ + z)`. -/
@[simp]
theorem coe_cayleyChart_apply (z : 𝕔𝔻) :
    (cayleyChart ζ hζ z : ℂ) = I * (ζ - z) / (ζ + z) :=
  (rfl)

/-- The inverse of a Cayley chart is `w ↦ ζ (I - w) / (w + I)`. -/
@[simp]
theorem coe_cayleyChart_symm_apply (w : ClosedUpperHalfPlane) :
    ((cayleyChart ζ hζ).symm w : ℂ) = ζ * (I - w) / (w + I) :=
  (rfl)

/-- A Cayley chart is defined on the closed unit disc minus `-ζ`. -/
@[simp]
theorem cayleyChart_source : (cayleyChart ζ hζ).source = {z : 𝕔𝔻 | (z : ℂ) ≠ -ζ} :=
  (rfl)

/-- A Cayley chart takes values in the whole closed upper half-plane. -/
@[simp]
theorem cayleyChart_target : (cayleyChart ζ hζ).target = univ :=
  (rfl)

/-- The imaginary part of a Cayley chart is `(1 - ‖z‖²) / ‖ζ + z‖²`. -/
theorem im_cayleyChart_apply (z : 𝕔𝔻) :
    (cayleyChart ζ hζ z : ℂ).im = (1 - ‖(z : ℂ)‖ ^ 2) / ‖ζ + z‖ ^ 2 := by
  rw [coe_cayleyChart_apply, im_I_mul_sub_div_add, normSq_eq_norm_sq, normSq_eq_norm_sq,
    normSq_eq_norm_sq, hζ, one_pow]

/-- The image of a point under a Cayley chart has positive imaginary part exactly when the point
lies in the open unit disc. At `z = -ζ`, outside the source, the chart takes the value `0` and
`‖z‖ = 1`, so both sides fail there too. -/
theorem im_cayleyChart_pos_iff {z : 𝕔𝔻} : 0 < (cayleyChart ζ hζ z : ℂ).im ↔ ‖(z : ℂ)‖ < 1 := by
  by_cases hz : (z : ℂ) = -ζ
  · simp [hz, hζ]
  have hz0 : ‖ζ + z‖ ≠ 0 := norm_ne_zero_iff.2 (add_ne_zero_of_ne_neg hz)
  rw [im_cayleyChart_apply, div_pos_iff_of_pos_right (by positivity), sub_pos,
    sq_lt_one_iff₀ (norm_nonneg _)]

/-- A point of the source of a Cayley chart has real image exactly when it lies on the unit
circle. -/
theorem im_cayleyChart_eq_zero_iff {z : 𝕔𝔻} (hz : z ∈ (cayleyChart ζ hζ).source) :
    (cayleyChart ζ hζ z : ℂ).im = 0 ↔ ‖(z : ℂ)‖ = 1 := by
  rw [cayleyChart_source] at hz
  have hz0 : ‖ζ + z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (add_ne_zero_of_ne_neg hz))
  rw [im_cayleyChart_apply, div_eq_zero_iff, or_iff_left hz0, sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- The norm of a Cayley chart: `‖I (ζ - z) / (ζ + z)‖ = ‖ζ - z‖ / ‖ζ + z‖`. -/
theorem norm_coe_cayleyChart_apply (z : 𝕔𝔻) :
    ‖(cayleyChart ζ hζ z : ℂ)‖ = ‖ζ - z‖ / ‖ζ + z‖ := by
  rw [coe_cayleyChart_apply, norm_div, norm_mul, norm_I, one_mul]

/-- **Half-disc charts.** The Cayley chart centered at `ζ` maps the points `z` of the closed disc
with `‖ζ - z‖ < r ‖ζ + z‖` onto the half-disc `{w : ‖w‖ < r}` of the closed upper half-plane. -/
theorem cayleyChart_image_setOf_lt (r : ℝ) :
    cayleyChart ζ hζ '' {z | ‖ζ - z‖ < r * ‖ζ + z‖} =
      {w : ClosedUpperHalfPlane | ‖(w : ℂ)‖ < r} := by
  have hset : {z : 𝕔𝔻 | ‖ζ - z‖ < r * ‖ζ + z‖} =
      (cayleyChart ζ hζ).source ∩ cayleyChart ζ hζ ⁻¹' {w | ‖(w : ℂ)‖ < r} := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, cayleyChart_source, mem_preimage,
      norm_coe_cayleyChart_apply]
    refine ⟨fun h ↦ ?_, fun ⟨hz, h⟩ ↦ (div_lt_iff₀ (norm_pos_iff.2 (add_ne_zero_of_ne_neg hz))).1 h⟩
    have hz : (z : ℂ) ≠ -ζ := fun hz ↦ by
      rw [hz] at h
      simp only [sub_neg_eq_add, add_neg_cancel, norm_zero, mul_zero] at h
      exact (norm_nonneg _).not_gt h
    exact ⟨hz, (div_lt_iff₀ (norm_pos_iff.2 (add_ne_zero_of_ne_neg hz))).2 h⟩
  rw [hset, OpenPartialHomeomorph.image_source_inter_eq', cayleyChart_target, univ_inter]
  ext w
  simp only [mem_preimage, (cayleyChart ζ hζ).right_inv (mem_univ w)]

/-! ### The atlas -/

/-- The center of the preferred chart at `z`: `1` if `0 ≤ re z`, and `-1` otherwise. -/
def chartCenter (z : 𝕔𝔻) : ℂ :=
  if 0 ≤ (z : ℂ).re then 1 else -1

/-- The defining formula of `chartCenter`. -/
theorem chartCenter_def (z : 𝕔𝔻) : chartCenter z = if 0 ≤ (z : ℂ).re then 1 else -1 :=
  (rfl)

/-- The preferred chart at the centre of the disc is centred at `1`. -/
@[simp]
theorem chartCenter_zero : chartCenter 0 = 1 := by
  simp [chartCenter_def]

/-- The preferred chart at the boundary point `-1` is centred at `-1`. -/
@[simp]
theorem chartCenter_neg_one : chartCenter (-1) = -1 := by
  simp [chartCenter_def, coe_neg]

/-- The center of the preferred chart lies on the unit circle. -/
@[simp]
theorem norm_chartCenter (z : 𝕔𝔻) : ‖chartCenter z‖ = 1 := by
  rw [chartCenter_def]
  split_ifs <;> simp

/-- A point lies in the source of its preferred chart. -/
theorem coe_ne_neg_chartCenter (z : 𝕔𝔻) : (z : ℂ) ≠ -chartCenter z := by
  rw [chartCenter_def]
  split_ifs with h <;>
  · intro hz
    rw [hz] at h
    norm_num at h

/-- The closed unit disc is a charted space modelled on the closed upper half-plane: the atlas
consists of the Cayley charts, and the chart at `z` has center `1` if `0 ≤ re z` and `-1`
otherwise. -/
instance instChartedSpace : ChartedSpace ClosedUpperHalfPlane 𝕔𝔻 where
  atlas := {e | ∃ (ζ : ℂ) (hζ : ‖ζ‖ = 1), e = cayleyChart ζ hζ}
  chartAt z := cayleyChart (chartCenter z) (norm_chartCenter z)
  mem_chart_source z := by
    rw [cayleyChart_source]
    exact coe_ne_neg_chartCenter z
  chart_mem_atlas _ := ⟨_, _, rfl⟩

/-- The chart at `z` is the Cayley chart centered at `chartCenter z`. -/
theorem chartAt_eq (z : 𝕔𝔻) :
    chartAt ClosedUpperHalfPlane z = cayleyChart (chartCenter z) (norm_chartCenter z) :=
  (rfl)

/-- The charts of the atlas are the Cayley charts. -/
theorem mem_atlas_iff {e : OpenPartialHomeomorph 𝕔𝔻 ClosedUpperHalfPlane} :
    e ∈ atlas ClosedUpperHalfPlane 𝕔𝔻 ↔ ∃ (ζ : ℂ) (hζ : ‖ζ‖ = 1), e = cayleyChart ζ hζ :=
  Iff.rfl

/-- Every Cayley chart belongs to the atlas. -/
@[simp]
theorem cayleyChart_mem_atlas (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    cayleyChart ζ hζ ∈ atlas ClosedUpperHalfPlane 𝕔𝔻 :=
  mem_atlas_iff.2 ⟨ζ, hζ, rfl⟩

/-! ### Transition maps -/

/-- The transition map between two Cayley charts is, on its source, the Möbius map
`w ↦ I (ζ' - u) / (ζ' + u)` with `u = ζ (I - w) / (w + I)`, which is analytic there. -/
private theorem cayleyChart_symm_trans_apply (ζ ζ' : ℂ) (hζ : ‖ζ‖ = 1) (hζ' : ‖ζ'‖ = 1) :
    ∀ w ∈ ((cayleyChart ζ hζ).symm ≫ₕ cayleyChart ζ' hζ').source,
      ContDiffAt ℂ ∞ (fun w : ℂ ↦ I * (ζ' - ζ * (I - w) / (w + I)) / (ζ' + ζ * (I - w) / (w + I)))
          (w : ℂ) ∧
        (((cayleyChart ζ hζ).symm ≫ₕ cayleyChart ζ' hζ') w : ℂ) =
          I * (ζ' - ζ * (I - w) / (w + I)) / (ζ' + ζ * (I - w) / (w + I)) := by
  intro w hw
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    cayleyChart_target, univ_inter, mem_preimage, cayleyChart_source, mem_ofPred_eq,
    coe_cayleyChart_symm_apply] at hw
  refine ⟨?_, by simp⟩
  exact (contDiffAt_I_mul_sub_div_add ζ' (add_ne_zero_of_ne_neg hw)).comp (w : ℂ)
    (contDiffAt_mul_I_sub_div_add_I ζ (add_I_ne_zero_of_im_nonneg w.property))

/-- The transition map between two Cayley charts lies in the bordered holomorphic groupoid. -/
theorem cayleyChart_symm_trans_mem_borderedHolomorphicGroupoid (ζ ζ' : ℂ) (hζ : ‖ζ‖ = 1)
    (hζ' : ‖ζ'‖ = 1) :
    (cayleyChart ζ hζ).symm ≫ₕ cayleyChart ζ' hζ' ∈ borderedHolomorphicGroupoid := by
  have hsymm : ((cayleyChart ζ hζ).symm ≫ₕ cayleyChart ζ' hζ').symm =
      (cayleyChart ζ' hζ').symm ≫ₕ cayleyChart ζ hζ := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  refine mem_borderedHolomorphicGroupoid_of_contDiffAt
    (G := fun w ↦ I * (ζ - ζ' * (I - w) / (w + I)) / (ζ + ζ' * (I - w) / (w + I)))
    (cayleyChart_symm_trans_apply ζ ζ' hζ hζ') ?_
  rw [← OpenPartialHomeomorph.symm_source, hsymm]
  exact cayleyChart_symm_trans_apply ζ' ζ hζ' hζ

/-- The closed unit disc, with its Cayley charts, is a Riemann surface with boundary. -/
instance instHasGroupoid : HasGroupoid 𝕔𝔻 borderedHolomorphicGroupoid where
  compatible := by
    rintro _ _ ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', rfl⟩
    exact cayleyChart_symm_trans_mem_borderedHolomorphicGroupoid ζ ζ' hζ hζ'

/-! ### Interior and boundary -/

/-- The interior of the closed unit disc is the open unit disc. -/
@[simp]
theorem mem_borderedInterior_iff {z : 𝕔𝔻} : z ∈ borderedInterior 𝕔𝔻 ↔ ‖(z : ℂ)‖ < 1 := by
  rw [mem_borderedInterior_iff_im_chartAt_pos, chartAt_eq, im_cayleyChart_pos_iff]

/-- The interior of the closed unit disc is the open unit disc. -/
theorem coe_borderedInterior :
    (borderedInterior 𝕔𝔻 : Set 𝕔𝔻) = {z : 𝕔𝔻 | ‖(z : ℂ)‖ < 1} :=
  Set.ext fun _ ↦ mem_borderedInterior_iff

/-- A point of the closed unit disc lies outside its interior exactly when it lies on the unit
circle. -/
theorem notMem_borderedInterior_iff {z : 𝕔𝔻} : z ∉ borderedInterior 𝕔𝔻 ↔ ‖(z : ℂ)‖ = 1 := by
  rw [mem_borderedInterior_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm z.norm_le_one h, fun h ↦ h.ge⟩

/-- The centre of the closed unit disc lies in its interior. -/
theorem zero_mem_borderedInterior : (0 : 𝕔𝔻) ∈ borderedInterior 𝕔𝔻 := by
  simp

/-- The point `-1` of the closed unit disc lies on its boundary. -/
theorem neg_one_notMem_borderedInterior : (-1 : 𝕔𝔻) ∉ borderedInterior 𝕔𝔻 :=
  notMem_borderedInterior_iff.2 (by simp [coe_neg])

/-- The centre and the boundary point `-1` of the closed unit disc are distinct. -/
theorem zero_ne_neg_one : (0 : 𝕔𝔻) ≠ -1 := fun h ↦
  neg_one_notMem_borderedInterior (h ▸ zero_mem_borderedInterior)

/-- The complement of the interior of the closed unit disc is the unit circle. -/
theorem compl_borderedInterior :
    (borderedInterior 𝕔𝔻 : Set 𝕔𝔻)ᶜ = {z : 𝕔𝔻 | ‖(z : ℂ)‖ = 1} := by
  ext z
  rw [mem_compl_iff, SetLike.mem_coe, mem_borderedInterior_iff, not_lt, mem_ofPred_eq]
  exact ⟨fun h ↦ le_antisymm z.norm_le_one h, fun h ↦ h.ge⟩

/-- The complement of the interior of the closed unit disc is the boundary circle
`TauCeti.DoubleAlong.discBoundary` along which `TauCeti.DoubleAlong` doubles the disc to the
Riemann sphere. -/
theorem image_homeomorphClosedBall_compl_borderedInterior :
    homeomorphClosedBall '' (borderedInterior 𝕔𝔻 : Set 𝕔𝔻)ᶜ = DoubleAlong.discBoundary := by
  rw [compl_borderedInterior, homeomorphClosedBall.image_eq_preimage_symm]
  ext z
  rw [mem_preimage, mem_ofPred_eq, coe_homeomorphClosedBall_symm, DoubleAlong.mem_discBoundary]

/-- The inclusion of the closed unit disc into `ℂ` is smooth up to the boundary. -/
theorem contMDiff_coe {n : ℕ∞ω} : ContMDiff closedUpperHalfPlaneModel 𝓘(ℝ, ℂ) n ((↑) : 𝕔𝔻 → ℂ) := by
  intro x
  refine contMDiffAt_iff.2 ⟨continuous_coe.continuousAt, ?_⟩
  simp only [mfld_simps]
  rw [range_closedUpperHalfPlaneModel, chartAt_eq]
  have hcoe : ∀ v : ℂ, 0 ≤ v.im →
      (((↑) : 𝕔𝔻 → ℂ) ∘ (cayleyChart (chartCenter x) (norm_chartCenter x)).symm ∘
        closedUpperHalfPlaneModel.symm) v = chartCenter x * (I - v) / (v + I) := fun v hv ↦ by
    rw [Function.comp_apply, Function.comp_apply, coe_cayleyChart_symm_apply,
      coe_closedUpperHalfPlaneModel_symm_of_im_nonneg hv]
  have hx := (cayleyChart (chartCenter x) (norm_chartCenter x) x).property
  exact ((contDiffAt_mul_I_sub_div_add_I _ (add_I_ne_zero_of_im_nonneg hx)).restrict_scalars
    ℝ).contDiffWithinAt.congr hcoe (hcoe _ hx)

/-- The inclusion of the interior of the closed unit disc into `ℂ` is analytic for the complex
structure induced on the interior by the Cayley charts. -/
theorem contMDiff_coe_borderedInterior {n : ℕ∞ω} :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (fun z : borderedInterior 𝕔𝔻 ↦ ((z : 𝕔𝔻) : ℂ)) := by
  refine ContMDiff.of_le (fun x ↦ ?_) le_top
  refine contMDiffAt_iff.2 ⟨(continuous_coe.comp continuous_subtypeVal).continuousAt, ?_⟩
  simp only [mfld_simps]
  refine ContDiffAt.contDiffWithinAt ?_
  set w := chartAt ℂ x x
  have hw : w ∈ (chartAt ℂ x).target := mem_chart_target ℂ x
  rw [chartAt_borderedInterior_target] at hw
  have hev : (fun v ↦ (((chartAt ℂ x).symm v : 𝕔𝔻) : ℂ)) =ᶠ[𝓝 w]
      fun v ↦ chartCenter (x : 𝕔𝔻) * (I - v) / (v + I) := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with v hv
    rw [chartAt_borderedInterior_symm_apply x hv, chartAt_eq, coe_cayleyChart_symm_apply]
    rw [chartAt_borderedInterior_target] at hv
    rw [coe_closedUpperHalfPlaneModel_symm_of_im_nonneg hv.2.le]
  exact (contDiffAt_mul_I_sub_div_add_I _
    (add_I_ne_zero_of_im_nonneg hw.2.le)).congr_of_eventuallyEq hev

local notation "U" => unitBallOpens ℂ
local notation "IntD" => borderedInterior 𝕔𝔻

private def interiorHomeomorph : IntD ≃ₜ U where
  toFun x := ⟨(x.val : ℂ), mem_unitBallOpens.2 (mem_borderedInterior_iff.1 x.property)⟩
  invFun z := ⟨mk (z : ℂ) (mem_unitBallOpens.1 z.property).le,
    mem_borderedInterior_iff.2 (mem_unitBallOpens.1 z.property)⟩
  left_inv x := Subtype.ext (Complex.UnitClosedDisc.coe_injective rfl)
  right_inv z := Subtype.ext rfl
  continuous_toFun := (continuous_coe.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun z : U ↦ mk (z : ℂ) (mem_unitBallOpens.1 z.property).le) := by
      apply isEmbedding_coe.isInducing.continuous_iff.2
      have hcoe : (UnitClosedDisc.coe ∘
          (fun z : U ↦ mk (z : ℂ) (mem_unitBallOpens.1 z.property).le)) = Subtype.val :=
        funext fun z ↦ coe_mk _ _
      exact hcoe.symm ▸ continuous_subtypeVal
    exact h.subtype_mk _

private theorem coe_interiorHomeomorph_symm (z : U) :
    ((interiorHomeomorph.symm z).val : ℂ) = (z : ℂ) :=
  coe_mk _ (mem_unitBallOpens.1 z.property).le

private theorem extChartAt_comp_interiorHomeomorph_symm (x : IntD) (z : U) :
    extChartAt 𝓘(ℂ) x (interiorHomeomorph.symm z) =
      I * (chartCenter x.val - z.val) / (chartCenter x.val + z.val) := by
  rw [extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe, id_eq,
    chartAt_borderedInterior_apply, chartAt_eq, coe_cayleyChart_apply, coe_interiorHomeomorph_symm]

/-- The ordinary open unit disc is biholomorphic to the interior of the bordered unit disc,
by the identity on the underlying complex coordinates. -/
def borderedInteriorDiffeomorphUnitBall : IntD ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ U where
  toEquiv := interiorHomeomorph.toEquiv
  contMDiff_toFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (n := ω) U interiorHomeomorph.toEquiv).1
      (contMDiff_coe_borderedInterior (n := ω))
  contMDiff_invFun z := by
    let x : IntD := interiorHomeomorph.symm z
    refine contMDiffAt_iff_target.2 ⟨interiorHomeomorph.symm.continuous.continuousAt, ?_⟩
    have hz : chartCenter x.val + (z : ℂ) ≠ 0 := by
      intro h
      have h' := congrArg norm (eq_neg_of_add_eq_zero_right h)
      rw [norm_neg, norm_chartCenter] at h'
      exact (mem_unitBallOpens.1 z.property).ne h'
    have h := contDiffAt_I_mul_sub_div_add (n := ω) (chartCenter x.val) hz
    have ha := (contMDiffAt_iff_contDiffAt.2 h).comp z contMDiff_subtypeVal.contMDiffAt
    exact ha.congr_of_eventuallyEq
      (Eventually.of_forall (extChartAt_comp_interiorHomeomorph_symm x))

@[simp]
theorem coe_borderedInteriorDiffeomorphUnitBall (x : IntD) :
    (borderedInteriorDiffeomorphUnitBall x : ℂ) = (x.val : ℂ) :=
  (rfl)

@[simp]
theorem coe_borderedInteriorDiffeomorphUnitBall_symm (z : U) :
    ((borderedInteriorDiffeomorphUnitBall.symm z).val : ℂ) = (z : ℂ) :=
  (rfl)

end Complex.UnitClosedDisc
