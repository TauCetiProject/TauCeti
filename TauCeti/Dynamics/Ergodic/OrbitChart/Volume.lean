/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Group.Action.Fiber

/-!
# Volume bounds for orbit charts

The chart sends a parameter `z` to the point `f z • y`. Write `D` for the closed ball of radius
`r` and `E` for the closed ball of radius `K * r`. The coordinate laws in `HasChartBounds`
hold on `E`, and products of parameters in `D` stay in `E`.

For a measure-preserving family acting continuously in the parameter and the point,
the two estimates compare the mass of a patch over `A ⊆ D` with its parameter volume.

* `HasChartBounds.volume_mul_measure_image_closedBall_le` gives a lower bound using the mass
  over `D`. It requires a Lebesgue measurable `A` and local injectivity of `f`.
* `HasChartBounds.measure_image_mul_volume_closedBall_le` gives an upper bound using the mass
  over `E`. It works for arbitrary `A` and requires local injectivity of the orbit chart.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Set MeasureTheory Metric
open scoped ENNReal NNReal

namespace MeasureTheory

variable {G X : Type*} [Group G]

/-- A chart with coordinate product `p` on the closed ball of radius `K * r`.
The ball contains the radius-`r` ball. The product is Lipschitz in the first argument
and has norm at most `K` times the larger input norm. -/
structure HasChartBounds {E : Type*} [SeminormedAddGroup E] (f : E → G) (p : E → E → E)
    (K : ℝ≥0) (r : ℝ) : Prop where
  le_mul : r ≤ K * r
  inv {v} (hv : v ∈ closedBall 0 (K * r)) : f (-v) = (f v)⁻¹
  prod {v w} (hv : v ∈ closedBall 0 (K * r)) (hw : w ∈ closedBall 0 (K * r)) :
    f (p v w) = f v * f w
  bound {v w} (hv : v ∈ closedBall 0 (K * r)) (hw : w ∈ closedBall 0 (K * r)) :
    ‖p v w‖ ≤ K * max ‖v‖ ‖w‖
  lip {w} (hw : w ∈ closedBall 0 (K * r)) :
    LipschitzOnWith K (fun v ↦ p v w) (closedBall 0 (K * r))

namespace HasChartBounds

variable {K : ℝ≥0} {r : ℝ}

section Coordinates

variable {E : Type*} [SeminormedAddGroup E] {f : E → G} {p : E → E → E}
  (h : HasChartBounds f p K r)

include h

private theorem inner_subset : closedBall (0 : E) r ⊆ closedBall 0 (K * r) :=
  closedBall_subset_closedBall h.le_mul

private theorem outer_subset :
    closedBall (0 : E) (K * r) ⊆ closedBall 0 (K * (K * r)) :=
  closedBall_subset_closedBall (mul_le_mul_of_nonneg_left h.le_mul K.coe_nonneg)

/-- A product of two points in a smaller ball lies in the ball scaled by `K`. -/
theorem prod_mem_closedBall {s : ℝ} (hs : s ≤ K * r) {v w : E}
    (hv : v ∈ closedBall 0 s) (hw : w ∈ closedBall 0 s) :
    p v w ∈ closedBall 0 (K * s) := by
  have hsub := closedBall_subset_closedBall (x := (0 : E)) hs
  exact mem_closedBall_zero_iff.mpr <| (h.bound (hsub hv) (hsub hw)).trans
    (mul_le_mul_of_nonneg_left (max_le (mem_closedBall_zero_iff.mp hv)
      (mem_closedBall_zero_iff.mp hw)) K.coe_nonneg)

private theorem prod_neg_cancel_right (hi : InjOn f (closedBall 0 (K * (K * r))))
    {a v : E} (ha : a ∈ closedBall 0 (K * r)) (hv : v ∈ closedBall 0 (K * r))
    (hp : p a v ∈ closedBall 0 (K * r)) : p (p a v) (-v) = a := by
  have hn : -v ∈ closedBall 0 (K * r) := by simpa using hv
  apply hi (h.prod_mem_closedBall le_rfl hp hn) (h.outer_subset ha)
  rw [h.prod hp hn, h.prod ha hv, h.inv hv, mul_inv_cancel_right]

variable [MulAction G X] {y : X}

/-- Right multiplication by the inverse coordinate cancels the second action. -/
theorem smul_smul_prod_neg {a v : E} (ha : a ∈ closedBall 0 (K * r))
    (hv : v ∈ closedBall 0 (K * r)) (x : X) : f (p a (-v)) • (f v • x) = f a • x := by
  rw [h.prod ha (by simpa using hv), h.inv hv, mul_smul, inv_smul_smul]

/-- If a parameter in the radius-`r` ball sends `x` into the patch over `A`, then `x`
lies in the patch over the radius-`K * r` ball. -/
theorem mem_image_of_smul_mem {A : Set E} (had : A ⊆ closedBall 0 r)
    {x : X} {z : E} (hz : z ∈ closedBall 0 r)
    (hzx : f z • x ∈ (fun a ↦ f a • y) '' A) :
    x ∈ (fun a ↦ f a • y) '' closedBall 0 (K * r) := by
  obtain ⟨a, ha, he⟩ := hzx
  have hn : -z ∈ closedBall 0 r := by simpa using hz
  refine ⟨p (-z) a, h.prod_mem_closedBall h.le_mul hn (had ha), ?_⟩
  dsimp only at he ⊢
  rw [h.prod (h.inner_subset hn) (h.inner_subset (had ha)), h.inv (h.inner_subset hz),
    mul_smul, he, inv_smul_smul]

end Coordinates

section Volume

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → G} {p : (ι → ℝ) → (ι → ℝ) → ι → ℝ}
  [MulAction G X] [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [SFinite μ] (h : HasChartBounds f p K r)
  (hc : Continuous (fun u : (ι → ℝ) × X ↦ f u.1 • u.2))
  (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ) {y : X} {A : Set (ι → ℝ)}

include h hc hμ

/-- Lower mass bound for the patch over a Lebesgue measurable parameter set `A` in the
radius-`r` ball. Only the group-valued chart `f` needs to be injective on the
radius-`K * (K * r)` ball. -/
theorem volume_mul_measure_image_closedBall_le
    (hi : InjOn f (closedBall 0 (K * (K * r))))
    (ha : NullMeasurableSet A volume) (had : A ⊆ closedBall 0 r) :
    volume A * μ ((fun z ↦ f z • y) '' closedBall 0 r) ≤
      (K : ℝ≥0∞) ^ Fintype.card ι * (μ ((fun z ↦ f z • y) '' A) *
        volume (closedBall (0 : ι → ℝ) (K * r))) := by
  have horb : Continuous (fun z ↦ f z • y) := hc.comp (continuous_id.prodMk continuous_const)
  -- Compact subsets have closed orbit images even when the action has stabilizers.
  obtain ⟨B, hBA, hB, he⟩ := ha.exists_measurable_subset_ae_eq
  rw [← measure_congr he, hB.measure_eq_iSup_isCompact volume]
  simp only [ENNReal.iSup_mul, iSup_le_iff]
  intro C hCB hC
  have hCA := hCB.trans hBA
  have hS := hC.image horb
  refine le_trans ?_ (mul_le_mul_right
    (mul_le_mul_left (measure_mono (image_mono hCA)) _) _)
  refine mul_measure_le_of_fiber_lower_bound volume (hS.isClosed.preimage hc).measurableSet hμ
    hS.measurableSet measurableSet_closedBall ((isCompact_closedBall _ _).image horb).measurableSet
    (by finiteness) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv' := h.inner_subset hv
  refine le_trans (measure_mono ?_) ((h.lip hv').mono ?hsub).volume_image_le
  case hsub => exact fun _ hz ↦ hz.1
  intro a ha
  have hav := had (hCA ha)
  have hn : -v ∈ closedBall 0 r := by simpa using hv
  have hp := h.prod_mem_closedBall h.le_mul hav hn
  refine ⟨p a (-v), ⟨hp, a, ha, (h.smul_smul_prod_neg (h.inner_subset hav) hv' y).symm⟩, ?_⟩
  simpa using h.prod_neg_cancel_right hi (h.inner_subset hav) (h.inner_subset hn) hp

/-- Upper mass bound for the patch over an arbitrary parameter set `A` in the radius-`r` ball.
The orbit chart `z ↦ f z • y` must be injective on the radius-`K * (K * r)` ball.
The mass of the patch and the volume of `A` are both outer measures. -/
theorem measure_image_mul_volume_closedBall_le
    (hi : InjOn (fun z ↦ f z • y) (closedBall 0 (K * (K * r))))
    (had : A ⊆ closedBall 0 r) :
    μ ((fun z ↦ f z • y) '' A) * volume (closedBall (0 : ι → ℝ) r) ≤
      (K : ℝ≥0∞) ^ Fintype.card ι * volume A *
        μ ((fun z ↦ f z • y) '' closedBall 0 (K * r)) := by
  have horb : Continuous (fun z ↦ f z • y) := hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨B, hAB, hBD, hB, he⟩ := exists_measurable_superset_of_subset volume had
    measurableSet_closedBall
  have hBE := hBD.trans h.inner_subset
  have hS : MeasurableSet[borel X] ((fun z ↦ f z • y) '' B) := by
    let _ : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    exact hB.image_of_continuousOn_injOn horb.continuousOn (hi.mono (hBE.trans h.outer_subset))
  rw [← he]
  refine le_trans (mul_le_mul_left (measure_mono (image_mono hAB)) _) ?_
  refine measure_mul_le_of_fiber_bound volume
    (OpensMeasurableSpace.borel_le _ (hc.borel_measurable hS)) hμ
    (OpensMeasurableSpace.borel_le _ hS) measurableSet_closedBall
    ((isCompact_closedBall _ _).image horb).measurableSet ?_
    (fun _ _ hz hzx ↦ h.mem_image_of_smul_mem hBD hz hzx)
  rintro _ ⟨v, hv, rfl⟩
  have hn : -v ∈ closedBall 0 (K * r) := by simpa using hv
  refine le_trans (measure_mono ?_) ((h.lip hn).mono hBE).volume_image_le
  rintro z ⟨hz, a, ha, he⟩
  have hz' := h.inner_subset hz
  have hza : p z v = a := by
    apply hi (h.prod_mem_closedBall le_rfl hz' hv) (h.outer_subset (hBE ha))
    dsimp only
    rw [h.prod hz' hv, mul_smul]
    exact he.symm
  have hf : InjOn f (closedBall 0 (K * (K * r))) := hi.of_comp (g := (· • y))
  subst a
  exact ⟨p z v, ha, h.prod_neg_cancel_right hf hz' hv (hBE ha)⟩

end Volume

end HasChartBounds

end MeasureTheory
