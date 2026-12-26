/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import TauCeti.Analysis.QuantumMetric.Radius
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Lip-norms

The predicate `IsLipNorm` uses total boundedness of the quotient unit sublevel as its
definition. This is condition (b) of Rieffel's criterion for the state metric to metrize the
weak-star topology on the state space.

## Main statements

* `isLipNorm_iff_totallyBounded_centeredUnitBall`: for a continuous functional `φ` with
  `φ e = 1`, in particular for any state, `L` is a Lip-norm exactly when its centered unit ball
  at `φ` is totally bounded.
* `IsLipNorm.stateEDist_ne_top`: for a Lip-norm, continuous functionals that agree at `e` are at
  finite distance. `IsLipNorm.ediam_ne_top`: the state space of a Lip-norm has finite diameter.
* `IsLipNorm.tendsto_stateEDist_zero_of_tendsto`: for a Lip-norm, an eventually norm-bounded
  family of functionals, eventually agreeing with the limit at `e`, that converges weak-star also
  converges for the state distance.
* `IsLipNorm.tendsto_stateEDist_iff`: for a Lip-norm, convergence of states for the state
  distance is weak-star convergence, along any filter.
* `IsLipNorm.stateEMetricSpace_toTopologicalSpace_eq`: the topology of the state metric of a
  Lip-norm is the weak-star topology.

Rieffel's criterion compares three conditions on `L`:

* (a) the state distance `stateEDist` is finite on the state space and induces its weak-star
  topology;
* (b) the image of the unit sublevel `{a | L a ≤ 1}` in `E ⧸ (ℝ ∙ e)` is totally bounded, which is
  the definition of `IsLipNorm`;
* (c) the centered unit ball `centeredUnitBall L φ` at a state `φ` is totally bounded.

Together the statements above are the implications (b) ↔ (c) and (b) → (a). The converse
(a) → (b) is not proved here.

## References

* M. A. Rieffel, *Metrics on states from actions of compact groups*, Doc. Math. 3 (1998),
  215–229, Theorems 1.8 and 1.9.
* M. A. Rieffel, *Metrics on state spaces*, Doc. Math. 4 (1999), 559–600, §2.
-/

public section

open Filter Metric Set
open scoped ENNReal Pointwise Topology

namespace TauCeti.ExtendedLipschitzSeminorm

/-- The image of the unit sublevel of `L` in `E ⧸ (ℝ ∙ e)` is totally bounded for the
quotient seminorm. This is condition (b) of Rieffel’s Theorem 1.8 in
*Metrics on states from actions of compact groups* (1998), where it is equivalent to the
state metric being finite and inducing the weak-star topology on the state space; see
`IsLipNorm.tendsto_stateEDist_iff` for the implication from this condition. -/
def IsLipNorm {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {e : E}
    (L : ExtendedLipschitzSeminorm e) : Prop :=
  TotallyBounded (Submodule.Quotient.mk (p := ℝ ∙ e) '' {a | L a ≤ 1})

-- Use this equivalence explicitly so that `simp` leaves the Lip-norm predicate intact.
/-- The Lip-norm condition is total boundedness of the quotient unit sublevel. -/
theorem isLipNorm_iff_totallyBounded {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {e : E}
    (L : ExtendedLipschitzSeminorm e) :
    L.IsLipNorm ↔ TotallyBounded (Submodule.Quotient.mk (p := ℝ ∙ e) '' {a | L a ≤ 1}) := Iff.rfl

section Centered

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {e : E}
  (L : ExtendedLipschitzSeminorm e) {φ : WeakDual ℝ E}

/-- **Rieffel's criterion, (b) ↔ (c).** For a continuous functional `φ` with `φ e = 1`, for
instance a state, `L` is a Lip-norm exactly when its centered unit ball at `φ` is norm totally
bounded. -/
theorem isLipNorm_iff_totallyBounded_centeredUnitBall (hφ : φ e = 1) :
    L.IsLipNorm ↔ TotallyBounded (L.centeredUnitBall φ) := by
  rw [isLipNorm_iff_totallyBounded, ← L.image_mk_centeredUnitBall hφ]
  refine ⟨fun h => ?_, fun h => h.image (ℝ ∙ e).mkQL.uniformContinuous⟩
  -- The centered section `q a ↦ a - φ a • e` of the quotient map is continuous and linear.
  let f : E →L[ℝ] E := .id ℝ E - (WeakDual.toStrongDual φ).smulRight e
  have hf : ℝ ∙ e ≤ f.ker :=
    (Module.Dual.ker_id_sub_smulRight (WeakDual.toStrongDual φ).toLinearMap hφ).ge
  refine (h.image ((ℝ ∙ e).liftQL f hf).uniformContinuous).subset fun a ha => ?_
  refine ⟨Submodule.Quotient.mk a, mem_image_of_mem _ ha, ?_⟩
  simp [f, (L.mem_centeredUnitBall.1 ha).2]

end Centered

section Functionals

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {e : E}
  {L : ExtendedLipschitzSeminorm e}

/-- Two continuous functionals that agree at `e` are at finite distance for the state distance
of a Lip-norm. -/
theorem IsLipNorm.stateEDist_ne_top (hL : L.IsLipNorm) {φ ψ : WeakDual ℝ E} (h : φ e = ψ e) :
    L.stateEDist φ ψ ≠ ∞ := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hL.isBounded
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ‖WeakDual.toStrongDual (φ - ψ)‖ * R))
    (stateEDist_le_iff.2 fun a ha => ?_)
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal ((abs_apply_sub_apply_le_norm_mul_norm_quotient_mk h a).trans
    (mul_le_mul_of_nonneg_left (hR _ (mem_image_of_mem _ ha)) (norm_nonneg _)))

/-- **Rieffel's criterion, (b) → (a), for functionals.** For a Lip-norm, an eventually
norm-bounded family of continuous functionals that eventually agrees with `ψ` at `e` and converges
weak-star to `ψ` also converges to `ψ` for the state distance. -/
theorem IsLipNorm.tendsto_stateEDist_zero_of_tendsto (hL : L.IsLipNorm) {ι : Type*}
    {l : Filter ι} {φ : ι → WeakDual ℝ E} {ψ : WeakDual ℝ E} {C : ℝ}
    (hbound : ∀ᶠ i in l, ‖WeakDual.toStrongDual (φ i)‖ ≤ C) (heq : ∀ᶠ i in l, φ i e = ψ e)
    (h : Tendsto φ l (𝓝 ψ)) : Tendsto (fun i => L.stateEDist (φ i) ψ) l (𝓝 0) := by
  -- Where `φ i` agrees with `ψ` at `e`, the difference `φ i - ψ` descends to the quotient by the
  -- scalar line; these descended maps are eventually uniformly Lipschitz.
  let g (i : ι) : E ⧸ (ℝ ∙ e) → ℝ :=
    if hi : φ i e = ψ e then
      (ℝ ∙ e).liftQL _ (WeakDual.span_singleton_le_ker_toStrongDual_sub hi)
    else 0
  have hg : ∀ᶠ i in l, ∀ a, g i (Submodule.Quotient.mk a) = φ i a - ψ a := by
    filter_upwards [heq] with i hi a
    simp [g, hi]
  have hlip : ∀ᶠ i in l, LipschitzWith (C + ‖WeakDual.toStrongDual ψ‖).toNNReal (g i) := by
    filter_upwards [heq, hbound] with i hi hC
    have hker := WeakDual.span_singleton_le_ker_toStrongDual_sub hi
    rw [show g i = (ℝ ∙ e).liftQL _ hker from dite_eq_left hi]
    refine ((ℝ ∙ e).liftQL _ hker).lipschitzWith.weaken ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal', Submodule.norm_liftQL, map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add_left hC _).trans (le_max_left _ _))
  have hpt : ∀ x ∈ Submodule.Quotient.mk (p := ℝ ∙ e) '' {a | L a ≤ 1},
      Tendsto (g · x) l (𝓝 0) := by
    rintro _ ⟨a, -, rfl⟩
    exact (tendsto_sub_nhds_zero_iff.2 (WeakDual.tendsto_iff_forall_eval_tendsto.1 h a)).congr'
      (hg.mono fun i hi => (hi a).symm)
  have hunif := EMetric.tendstoUniformlyOn_iff.1
    (TauCeti.tendstoUniformlyOn_of_lipschitzWith hlip hL hpt)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  filter_upwards [hunif ε hε, hg] with i hi hgi
  refine stateEDist_le_iff.2 fun a ha => ?_
  have := hi _ (mem_image_of_mem _ ha)
  rw [hgi, edist_zero_left] at this
  rw [eDist_eq_eNorm_sub]
  exact this.le

end Functionals

section Criterion

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  {e : E} {L : ExtendedLipschitzSeminorm e}

/-- **Finite diameter.** Under `IsOrderUnitNorm e`, the state space of a Lip-norm has finite
diameter for the state distance. -/
theorem IsLipNorm.ediam_ne_top (he : IsOrderUnitNorm e) (hL : L.IsLipNorm) :
    letI := L.stateEMetricSpace
    ediam (univ : Set (OrderUnit.stateSpace e)) ≠ ∞ := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hL.isBounded
  refine ne_top_of_le_ne_top (b := 2 * ENNReal.ofReal R)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    ((L.ediam_le_two_mul_iSup_enorm_quotient_mk he).trans ?_)
  gcongr
  refine iSup₂_le fun a ha => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hR _ (mem_image_of_mem _ ha))

/-- **Rieffel's criterion, (b) → (a).** Under `IsOrderUnitNorm e`, convergence of states for the
state distance of a Lip-norm is weak-star convergence, along any filter. -/
theorem IsLipNorm.tendsto_stateEDist_iff (he : IsOrderUnitNorm e) (hL : L.IsLipNorm) {ι : Type*}
    {l : Filter ι} {φ : ι → OrderUnit.stateSpace e} {ψ : OrderUnit.stateSpace e} :
    Tendsto (fun i => L.stateEDist (φ i) ψ) l (𝓝 0) ↔ Tendsto φ l (𝓝 ψ) :=
  ⟨L.tendsto_of_stateEDist_tendsto_zero he, fun h => hL.tendsto_stateEDist_zero_of_tendsto
    (.of_forall fun i => (he.norm_toStrongDual_of_mem_stateSpace (φ i).property).le)
    (.of_forall fun i => by
      rw [OrderUnit.apply_eq_one_of_mem_stateSpace (φ i).property,
        OrderUnit.apply_eq_one_of_mem_stateSpace ψ.property])
    (tendsto_subtype_rng.1 h)⟩

/-- **Rieffel's criterion, (b) → (a), topologically.** Under `IsOrderUnitNorm e`, the topology of
the state metric of a Lip-norm is the inherited weak-star topology of the state space. -/
theorem IsLipNorm.stateEMetricSpace_toTopologicalSpace_eq (he : IsOrderUnitNorm e)
    (hL : L.IsLipNorm) :
    L.stateEMetricSpace.toUniformSpace.toTopologicalSpace =
      inferInstanceAs (TopologicalSpace (OrderUnit.stateSpace e)) := by
  refine (L.stateEMetricSpace_toTopologicalSpace_le he).antisymm
    (le_of_nhds_le_nhds fun ψ => tendsto_id'.1 ?_)
  have h : Tendsto (fun φ : OrderUnit.stateSpace e => L.stateEDist φ ψ) (𝓝 ψ) (𝓝 0) :=
    (hL.tendsto_stateEDist_iff he).2 tendsto_id
  let := L.stateEMetricSpace
  refine tendsto_iff_edist_tendsto_0.2 ?_
  simp only [id, L.edist_stateEMetricSpace]
  -- The source filter is the weak-star neighbourhood filter, written through `inferInstanceAs`.
  exact h

end Criterion

end TauCeti.ExtendedLipschitzSeminorm
