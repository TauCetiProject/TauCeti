/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Convex.NormalCone.Basic
public import TauCeti.Topology.Sets.OuterInnerLimit
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.FDeriv.ClosedCone
import TauCeti.Analysis.Calculus.TangentCone.Polar

/-!
# Regular and limiting normal cones

Let `E` be a real normed space and `C ⊆ E`. A continuous linear functional `v` is a **regular**
(Fréchet) normal to `C` at `x ∈ C` when `v (y - x) ≤ ε ‖y - x‖` for all `y ∈ C` near `x`, for every
`ε > 0` (`TauCeti.regularNormalCone`); it is a **limiting** normal to `C` at `x ∈ C`
when it is the norm limit of regular normals `w n` to `C` at points `u n ∈ C` tending to `x`
(`TauCeti.limitingNormalCone`). Both cones are empty at points outside `C`.

In finite dimensions this is Rockafellar–Wets Definition 6.3. It agrees with Mordukhovich
Definition 1.1 when `C` is locally closed around `x` in finite dimensions. Without local closedness
the constructions can differ even in finite dimensions. Mordukhovich takes weak-star sequential
limits of ε-normals as ε decreases to zero.

## Main results

* `TauCeti.add_mem_regularNormalCone`, `TauCeti.convex_regularNormalCone` and
  `TauCeti.isClosed_regularNormalCone` give addition, convexity and closedness in every dimension.
* `IsLocalMinOn.neg_mem_regularNormalCone`: at a local minimum on `C`, the negative of the
  derivative is a regular normal to `C`.
* `Filter.EventuallyEqSet.regularNormalCone_eq` and `Filter.EventuallyEqSet.limitingNormalCone_eq`
  show that both cones depend only on the set near the base point.
* `TauCeti.limitingNormalCone_eq_outerLimit` identifies the limiting cone at a point of the set
  with the outer limit of nearby regular cones.
* `TauCeti.regularNormalCone_subset_polar`, `TauCeti.polar_subset_regularNormalCone`,
  `TauCeti.regularNormalCone_eq_polar`: the regular normal cone is the polar of the one-sided
  tangent cone `posTangentConeAt C x`; the inclusion `⊇` uses a proper (that is, finite
  dimensional) space `E`.
* `TauCeti.mem_limitingNormalCone_iff_mem_closure`: `v` is a limiting normal at `x ∈ C` exactly when
  `(x, v)` lies in the closure of the graph of the regular normal cone.
* `TauCeti.isClosed_limitingNormalCone`: the limiting normal cone is closed.
* `TauCeti.regularNormalCone_subset_limitingNormalCone`: every regular normal is a limiting normal.
* `TauCeti.regularNormalCone_eq_polar_and_isClosed_limitingNormalCone`: in a proper space,
  the conjunction of `regularNormalCone_eq_polar`, `isClosed_limitingNormalCone` and
  `regularNormalCone_subset_limitingNormalCone`.
* `ContinuousLinearMap.comp_mem_regularNormalCone_preimage` pulls regular normals back along
  continuous linear maps.
* `ContinuousLinearEquiv.comp_mem_regularNormalCone_preimage_iff`,
  `ContinuousLinearEquiv.comp_mem_limitingNormalCone_preimage_iff`: the normals to the preimage
  of a set under a continuous linear equivalence.
* `Convex.regularNormalCone_eq_normalCone`, `Convex.limitingNormalCone_eq_normalCone`: for a convex
  set both cones are the normal cone of convex analysis, `TauCeti.normalCone C x`.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998, Definition 6.3, p. 199, Proposition 6.5, p. 200, and
  Theorem 6.9, p. 203.
* B. S. Mordukhovich, *Variational Analysis and Generalized Differentiation I*, Grundlehren der
  mathematischen Wissenschaften 330, Springer, 2006, Definition 1.1, p. 4.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {x : E}
  {v : StrongDual ℝ E}

/-- The regular (Fréchet) normal cone of `C` at `x ∈ C`: the functionals `v` with
`v (y - x) ≤ ε ‖y - x‖` for all `y ∈ C` near `x`, for every `ε > 0`. It is empty when `x ∉ C`. -/
def regularNormalCone (C : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {v | x ∈ C ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[C] x, v (y - x) ≤ ε * ‖y - x‖}

/-- The limiting normal cone of `C` at `x ∈ C` consists of norm limits of exact regular normals
at points of `C` tending to `x`. It is empty when `x ∉ C`. In finite dimensions it agrees with
Rockafellar–Wets Definition 6.3, and for `C` locally closed around `x` it then also agrees with
Mordukhovich Definition 1.1. -/
def limitingNormalCone (C : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {v | x ∈ C ∧ ∃ u : ℕ → E, ∃ w : ℕ → StrongDual ℝ E,
    (∀ n, u n ∈ C ∧ w n ∈ regularNormalCone C (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto w atTop (𝓝 v)}

/-- The defining condition of the regular normal cone. -/
theorem mem_regularNormalCone_iff :
    v ∈ regularNormalCone C x ↔ x ∈ C ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[C] x, v (y - x) ≤ ε * ‖y - x‖ :=
  Iff.rfl

/-- The defining condition of the limiting normal cone. -/
theorem mem_limitingNormalCone_iff :
    v ∈ limitingNormalCone C x ↔ x ∈ C ∧ ∃ u : ℕ → E, ∃ w : ℕ → StrongDual ℝ E,
      (∀ n, u n ∈ C ∧ w n ∈ regularNormalCone C (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
        Tendsto w atTop (𝓝 v) :=
  Iff.rfl

/-- A regular normal is taken at a point of the set. -/
theorem mem_of_mem_regularNormalCone (hv : v ∈ regularNormalCone C x) : x ∈ C := hv.1

/-- A limiting normal is taken at a point of the set. -/
theorem mem_of_mem_limitingNormalCone (hv : v ∈ limitingNormalCone C x) : x ∈ C := hv.1

/-- The regular normal cone is empty at a point outside the set. -/
@[simp]
theorem regularNormalCone_of_notMem (hx : x ∉ C) : regularNormalCone C x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ hx hv.1

/-- The limiting normal cone is empty at a point outside the set. -/
@[simp]
theorem limitingNormalCone_of_notMem (hx : x ∉ C) : limitingNormalCone C x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ hx hv.1

/-- The zero functional is a regular normal at every point of the set. -/
theorem zero_mem_regularNormalCone (hx : x ∈ C) : 0 ∈ regularNormalCone C x :=
  mem_regularNormalCone_iff.mpr ⟨hx, fun _ hε ↦ Eventually.of_forall fun _ ↦
    mul_nonneg hε.le (norm_nonneg _)⟩

/-- Nonnegative multiples of regular normals are regular normals. -/
theorem smul_mem_regularNormalCone {t : ℝ} (ht : 0 ≤ t) (hv : v ∈ regularNormalCone C x) :
    t • v ∈ regularNormalCone C x := by
  obtain ⟨hx, h⟩ := mem_regularNormalCone_iff.mp hv
  obtain rfl | ht := ht.eq_or_lt
  · simpa using zero_mem_regularNormalCone hx
  refine mem_regularNormalCone_iff.mpr ⟨hx, fun ε hε ↦ ?_⟩
  filter_upwards [h _ (div_pos hε ht)] with y hy
  simpa [← mul_assoc, mul_div_cancel₀ _ ht.ne'] using mul_le_mul_of_nonneg_left hy ht.le

/-- The regular normal cone depends only on the set near the base point. -/
theorem _root_.Filter.EventuallyEqSet.regularNormalCone_eq {D : Set E} (h : C =ᶠ[𝓝 x] D) :
    regularNormalCone C x = regularNormalCone D x := by
  ext v
  have hm : x ∈ C ↔ x ∈ D := mem_of_mem_nhds h
  rw [mem_regularNormalCone_iff, mem_regularNormalCone_iff, nhdsWithin_eq_iff_eventuallyEqSet.mpr h,
    hm]

/-- The sum of two regular normals is a regular normal. -/
theorem add_mem_regularNormalCone {w : StrongDual ℝ E} (hv : v ∈ regularNormalCone C x)
    (hw : w ∈ regularNormalCone C x) : v + w ∈ regularNormalCone C x := by
  refine ⟨hv.1, fun ε hε ↦ ?_⟩
  filter_upwards [hv.2 _ (half_pos hε), hw.2 _ (half_pos hε)] with y hy hz
  simpa [← add_mul] using add_le_add hy hz

/-- The regular normal cone is convex. -/
theorem convex_regularNormalCone : Convex ℝ (regularNormalCone C x) :=
  fun _ hv _ hw _ _ ha hb _ ↦
    add_mem_regularNormalCone (smul_mem_regularNormalCone ha hv) (smul_mem_regularNormalCone hb hw)

/-- The regular normal cone is closed in the operator norm. -/
theorem isClosed_regularNormalCone : IsClosed (regularNormalCone C x) := by
  refine isClosed_of_closure_subset fun v hv ↦ ?_
  obtain ⟨w, hw, -⟩ := Metric.mem_closure_iff.mp hv 1 zero_lt_one
  refine ⟨hw.1, fun ε hε ↦ ?_⟩
  obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp hv _ (half_pos hε)
  rw [dist_eq_norm] at hdist
  filter_upwards [hu.2 _ (half_pos hε)] with y hy
  have h := (le_abs_self _).trans ((v - u).le_opNorm (y - x) |>.trans
    (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _)))
  simpa [← add_mul] using
    add_le_add h hy

/-- **Fermat's rule on a set.** If `f` has a local minimum on `C` at `x ∈ C` and is differentiable
there within `C`, the negative of its derivative is a regular normal to `C` at `x`. -/
theorem _root_.IsLocalMinOn.neg_mem_regularNormalCone {f : E → ℝ} {f' : StrongDual ℝ E}
    (h : IsLocalMinOn f C x)
    (hf : HasFDerivWithinAt f f' C x) (hx : x ∈ C) : -f' ∈ regularNormalCone C x := by
  refine mem_regularNormalCone_iff.2 ⟨hx, fun ε hε ↦ ?_⟩
  filter_upwards [h, hf.isLittleO.bound hε] with y hy hbound
  rw [Real.norm_eq_abs, abs_le] at hbound
  rw [neg_apply]
  linarith [hbound.2]

/-- Nonnegative multiples of limiting normals are limiting normals. -/
theorem smul_mem_limitingNormalCone {t : ℝ} (ht : 0 ≤ t) (hv : v ∈ limitingNormalCone C x) :
    t • v ∈ limitingNormalCone C x := by
  obtain ⟨hx, u, w, huw, hu, hw⟩ := mem_limitingNormalCone_iff.mp hv
  exact mem_limitingNormalCone_iff.mpr ⟨hx, u, fun n ↦ t • w n,
    fun n ↦ ⟨(huw n).1, smul_mem_regularNormalCone ht (huw n).2⟩, hu, hw.const_smul t⟩

/-! ### Polarity with the tangent cone -/

/-- A regular normal is nonpositive on the one-sided tangent cone. -/
theorem regularNormalCone_subset_polar :
    regularNormalCone C x ⊆ {v | ∀ w ∈ posTangentConeAt C x, v w ≤ 0} := by
  intro v hv w hw
  have hle : ∀ ε ∈ Ioi (0 : ℝ), v w ≤ ε * ‖w‖ := by
    intro ε hε
    refine (hasFDerivWithinAt_id x C).apply_mem_of_eventually_sub_mem_of_smul_mem
      (C := {z | v z ≤ ε * ‖z‖}) (isClosed_le (by fun_prop) (by fun_prop)) (hv.2 ε hε) ?_ hw
    intro t ht z hz
    simpa [norm_smul, abs_of_pos ht, mul_left_comm] using mul_le_mul_of_nonneg_left hz ht.le
  -- Let `ε → 0⁺`.
  exact ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using (continuous_id.mul_const ‖w‖).tendsto 0)) (eventually_nhdsWithin_of_forall hle)

/-- In a proper (that is, finite dimensional) space, a functional nonpositive on the one-sided
tangent cone at a point of `C` is a regular normal there. -/
theorem polar_subset_regularNormalCone [ProperSpace E] (hx : x ∈ C) :
    {v | ∀ w ∈ posTangentConeAt C x, v w ≤ 0} ⊆ regularNormalCone C x := by
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  exact fun _ hv ↦ ⟨hx, fun _ hε ↦ eventually_apply_sub_le_mul_norm_sub_of_posTangentConeAt hv hε⟩

/-- In a proper (that is, finite dimensional) space, the regular normal cone at a point of `C` is
the polar of the one-sided tangent cone. -/
theorem regularNormalCone_eq_polar [ProperSpace E] (hx : x ∈ C) :
    regularNormalCone C x = {v | ∀ w ∈ posTangentConeAt C x, v w ≤ 0} :=
  regularNormalCone_subset_polar.antisymm (polar_subset_regularNormalCone hx)

/-! ### The limiting normal cone -/

/-- A limiting normal at `x ∈ C` is a point `v` such that `(x, v)` lies in the closure of the graph
of the regular normal cone. -/
theorem mem_limitingNormalCone_iff_mem_closure :
    v ∈ limitingNormalCone C x ↔
      x ∈ C ∧ (x, v) ∈ closure {p : E × StrongDual ℝ E | p.2 ∈ regularNormalCone C p.1} := by
  rw [mem_limitingNormalCone_iff, mem_closure_iff_seq_limit]
  refine and_congr_right fun _ ↦ ⟨fun ⟨u, w, huw, hu, hw⟩ ↦ ⟨fun n ↦ (u n, w n),
    fun n ↦ (huw n).2, hu.prodMk_nhds hw⟩, fun ⟨p, hp, hlim⟩ ↦ ?_⟩
  exact ⟨fun n ↦ (p n).1, fun n ↦ (p n).2, fun n ↦ ⟨(hp n).1, hp n⟩,
    (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩

/-- At a point of the set the limiting cone is the outer limit of the regular cones. -/
theorem limitingNormalCone_eq_outerLimit (hx : x ∈ C) :
    limitingNormalCone C x = outerLimit (𝓝[C] x) (regularNormalCone C) := by
  ext v
  constructor
  · rintro ⟨-, u, w, huw, hu, hw⟩
    exact mem_outerLimit_of_tendsto (φ := u)
      (tendsto_nhdsWithin_iff.mpr ⟨hu, .of_forall fun n ↦ (huw n).1⟩)
      (.of_forall fun n ↦ (huw n).2) hw
  · intro hv
    refine mem_limitingNormalCone_iff_mem_closure.mpr ⟨hx, Metric.mem_closure_iff.mpr ?_⟩
    intro ε hε
    have h := mem_outerLimit_iff.mp hv _ (Metric.ball_mem_nhds v hε)
    obtain ⟨y, ⟨w, hw, hwv⟩, hy⟩ :=
      (h.and_eventually (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε))).exists
    refine ⟨(y, w), hw, ?_⟩
    rw [dist_comm, Prod.dist_eq]
    exact max_lt hy hwv

/-- The limiting normal cone depends only on the set near the base point. -/
theorem _root_.Filter.EventuallyEqSet.limitingNormalCone_eq {D : Set E} (h : C =ᶠ[𝓝 x] D) :
    limitingNormalCone C x = limitingNormalCone D x := by
  have hm : x ∈ C ↔ x ∈ D := mem_of_mem_nhds h
  by_cases hx : x ∈ C
  · rw [limitingNormalCone_eq_outerLimit hx, limitingNormalCone_eq_outerLimit (hm.mp hx),
      nhdsWithin_eq_iff_eventuallyEqSet.mpr h]
    ext v
    simp only [mem_outerLimit_iff]
    refine forall_congr' fun U ↦ forall_congr' fun _ ↦ frequently_congr ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.mpr h)] with y hy
    rw [Filter.EventuallyEqSet.regularNormalCone_eq hy]
  · rw [limitingNormalCone_of_notMem hx, limitingNormalCone_of_notMem (mt hm.mpr hx)]

/-- The limiting normal cone is closed. -/
theorem isClosed_limitingNormalCone : IsClosed (limitingNormalCone C x) := by
  by_cases hx : x ∈ C
  · rw [limitingNormalCone_eq_outerLimit hx]
    exact isClosed_outerLimit _ _
  · rw [limitingNormalCone_of_notMem hx]
    exact isClosed_empty

/-- Every regular normal is a limiting normal. -/
theorem regularNormalCone_subset_limitingNormalCone :
    regularNormalCone C x ⊆ limitingNormalCone C x :=
  fun v hv ↦ ⟨hv.1, fun _ ↦ x, fun _ ↦ v, fun _ ↦ ⟨hv.1, hv⟩, tendsto_const_nhds,
    tendsto_const_nhds⟩

/-- The zero functional is a limiting normal at every point of the set. -/
theorem zero_mem_limitingNormalCone (hx : x ∈ C) : 0 ∈ limitingNormalCone C x :=
  regularNormalCone_subset_limitingNormalCone (zero_mem_regularNormalCone hx)

/-! ### Linear changes of variable -/

section Equiv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {D : Set F}
  {w : StrongDual ℝ F}

/-- A continuous linear map pulls regular normals back to regular normals of the preimage. -/
theorem _root_.ContinuousLinearMap.comp_mem_regularNormalCone_preimage
    (A : E →L[ℝ] F) {w : StrongDual ℝ F}
    (h : w ∈ regularNormalCone D (A x)) :
    w.comp A ∈ regularNormalCone (A ⁻¹' D) x := by
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  have hc : 0 < ‖A‖ + 1 := by positivity
  have ht : Tendsto A (𝓝[A ⁻¹' D] x) (𝓝[D] (A x)) :=
    A.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage A D)
  filter_upwards [ht.eventually (h.2 _ (div_pos hε hc))] with y hy
  rw [← map_sub] at hy
  refine hy.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  rw [mul_comm]
  exact A.le_of_opNorm_le (by linarith) _

/-- Regular normals to the preimage of a set under a continuous linear equivalence `e` are the
regular normals to the set, composed with `e`. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.comp_mem_regularNormalCone_preimage_iff :
    w.comp (e : E →L[ℝ] F) ∈ regularNormalCone (e ⁻¹' D) x ↔ w ∈ regularNormalCone D (e x) := by
  refine ⟨fun h ↦ ?_, e.toContinuousLinearMap.comp_mem_regularNormalCone_preimage⟩
  have h' := e.symm.toContinuousLinearMap.comp_mem_regularNormalCone_preimage
    (D := e ⁻¹' D) (x := e x)
    (w := w.comp (e : E →L[ℝ] F)) (by simpa using h)
  rw [← preimage_comp] at h'
  simpa [ContinuousLinearMap.comp_assoc] using h'

private theorem comp_mem_limitingNormalCone_preimage (h : w ∈ limitingNormalCone D (e x)) :
    w.comp (e : E →L[ℝ] F) ∈ limitingNormalCone (e ⁻¹' D) x := by
  obtain ⟨hx, u, v, huv, hu, hv⟩ := h
  refine ⟨hx, e.symm ∘ u, fun n ↦ (v n).comp (e : E →L[ℝ] F), fun n ↦
    ⟨by simpa using (huv n).1, e.comp_mem_regularNormalCone_preimage_iff.2
      (by simpa using (huv n).2)⟩, ?_, ?_⟩
  · simpa using (e.symm.continuous.tendsto _).comp hu
  · exact (((ContinuousLinearMap.compL ℝ E F ℝ).flip (e : E →L[ℝ] F)).continuous.tendsto w).comp hv

/-- Limiting normals to the preimage of a set under a continuous linear equivalence `e` are the
limiting normals to the set, composed with `e`. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.comp_mem_limitingNormalCone_preimage_iff :
    w.comp (e : E →L[ℝ] F) ∈ limitingNormalCone (e ⁻¹' D) x ↔ w ∈ limitingNormalCone D (e x) := by
  refine ⟨fun h ↦ ?_, comp_mem_limitingNormalCone_preimage e⟩
  have h' := comp_mem_limitingNormalCone_preimage e.symm (D := e ⁻¹' D) (x := e x)
    (w := w.comp (e : E →L[ℝ] F)) (by simpa using h)
  rw [← preimage_comp] at h'
  simpa [ContinuousLinearMap.comp_assoc] using h'

end Equiv

/-- In a proper (that is, finite dimensional) space, the regular normal cone at `x ∈ C` is the
polar of the one-sided tangent cone, the limiting normal cone is closed, and it contains the
regular one. -/
theorem regularNormalCone_eq_polar_and_isClosed_limitingNormalCone [ProperSpace E]
    (hx : x ∈ C) :
    regularNormalCone C x = {v | ∀ w ∈ posTangentConeAt C x, v w ≤ 0} ∧
      IsClosed (limitingNormalCone C x) ∧ regularNormalCone C x ⊆ limitingNormalCone C x :=
  ⟨regularNormalCone_eq_polar hx, isClosed_limitingNormalCone,
    regularNormalCone_subset_limitingNormalCone⟩

end TauCeti

/-! ### Convex sets -/

namespace Convex

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {x : E}

/-- For a convex set, the regular normal cone at a point of the set is the normal cone of convex
analysis. -/
theorem regularNormalCone_eq_normalCone (hC : Convex ℝ C) (hx : x ∈ C) :
    regularNormalCone C x = normalCone C x := by
  ext v
  rw [SetLike.mem_coe, mem_normalCone_iff]
  refine ⟨fun hv y hy ↦ regularNormalCone_subset_polar hv _
    (sub_mem_posTangentConeAt_of_segment_subset (hC.segment_subset hx hy)), fun hv ↦
    ⟨hx, fun ε hε ↦ eventually_nhdsWithin_of_forall fun y hy ↦ (hv y hy).trans (by positivity)⟩⟩

/-- For a convex set, the limiting normal cone at a point of the set is the normal cone of convex
analysis. -/
theorem limitingNormalCone_eq_normalCone (hC : Convex ℝ C) (hx : x ∈ C) :
    limitingNormalCone C x = normalCone C x := by
  refine (Subset.antisymm ?_ ?_)
  · rintro v ⟨-, u, w, huw, hu, hw⟩
    rw [SetLike.mem_coe, mem_normalCone_iff]
    intro y hy
    -- `w n (y - u n) ≤ 0`, and `w n (y - u n) → v (y - x)`.
    have hlim : Tendsto (fun n ↦ w n (y - u n)) atTop (𝓝 (v (y - x))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (v, y - x)).comp
        (hw.prodMk_nhds (tendsto_const_nhds.sub hu))
    refine le_of_tendsto' hlim fun n ↦ ?_
    have hn := (huw n).2
    rw [hC.regularNormalCone_eq_normalCone (huw n).1, SetLike.mem_coe, mem_normalCone_iff] at hn
    exact hn y hy
  · rw [← hC.regularNormalCone_eq_normalCone hx]
    exact regularNormalCone_subset_limitingNormalCone

/-- For a convex set, both the regular and the limiting normal cone at a point of the set are the
normal cone of convex analysis. -/
theorem regularNormalCone_and_limitingNormalCone_eq_normalCone (hC : Convex ℝ C) (hx : x ∈ C) :
    regularNormalCone C x = normalCone C x ∧ limitingNormalCone C x = normalCone C x :=
  ⟨hC.regularNormalCone_eq_normalCone hx, hC.limitingNormalCone_eq_normalCone hx⟩

end Convex
