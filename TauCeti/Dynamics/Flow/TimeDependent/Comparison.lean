/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Gronwall
public import TauCeti.Dynamics.Flow.TimeDependent
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Analysis.ODE.Gronwall.IntegralCurve

/-!
# Comparing the flows of two time-dependent fields

Let `v` and `w` be time-dependent vector fields on a Banach space `E` with globally Lipschitz
suspensions, and let `φ` and `ψ` be their flows (`TauCeti.timeDependentFlow`). This file compares
the two flows when the fields are equal, or close, along the orbits.

* If `v` and `w` are equal along the orbit of `x` under `φ` between the times `s` and `t`, then
  `φ(s, t) x = ψ(s, t) x`. Nothing is assumed about the fields away from the orbit.
* If `v` and `w` differ by at most `η` along an orbit of `ψ`, then the two orbits are
  `gronwallBound 0 K η |t - s|`-close, with `K` a Lipschitz constant for `v`.
* As a consequence, if the orbits of the points of a compact set `Z` stay in an open subset `W` of
  `ℝ × E` during a compact interval of times, then the same is true for every field which is
  uniformly close enough to `v`. The bound on the distance of the fields depends neither on the new
  field nor on its Lipschitz constant.

These statements are used to localize perturbations of a field in a tube around some of its orbits.

## Main declarations

* `TauCeti.timeDependentFlow_eq_of_forall_mem_uIcc`: the flow at a point depends only on the field
  along the orbit.
* `TauCeti.timeDependentFlow_eq_comp_of_forall_mem`: the flow of a field modified in a slab is, at
  a point, the concatenation of the flows of the fields which it agrees with along the orbit.
* `TauCeti.dist_timeDependentFlow_timeDependentFlow_le`: the Grönwall comparison of two flows.
* `TauCeti.isOpen_setOf_forall_timeDependentFlow_mem`: staying in an open set during a compact set
  of times is an open condition on the initial point.
* `TauCeti.exists_pos_forall_timeDependentFlow_mem`: staying in an open set during a compact
  interval of times is preserved by uniformly small changes of the field.
* `TauCeti.exists_lipschitzWith_timeDependentSuspension_of_hasCompactSupport_sub`: a compactly
  supported `C¹` change of a field with Lipschitz suspension gives such a field.
-/

public section

open Metric Set
open scoped NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v w : ℝ → E → E} {K K' : ℝ≥0}

/-- A field `w` which differs from a field `v` with Lipschitz suspension by a compactly supported
jointly `C¹` field has a Lipschitz suspension. -/
theorem exists_lipschitzWith_timeDependentSuspension_of_hasCompactSupport_sub
    (hv : LipschitzWith K (timeDependentSuspension v))
    (hvw : ContDiff ℝ 1 fun p : ℝ × E ↦ w p.1 p.2 - v p.1 p.2)
    (hc : HasCompactSupport fun p : ℝ × E ↦ w p.1 p.2 - v p.1 p.2) :
    ∃ K' : ℝ≥0, LipschitzWith K' (timeDependentSuspension w) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hvw one_ne_zero
  have hv' : LipschitzWith K fun p : ℝ × E ↦ v p.1 p.2 := by
    rintro ⟨s, x⟩ ⟨t, y⟩
    simpa only [Function.comp_apply, timeDependentSuspension_apply, one_mul] using
      (LipschitzWith.prod_snd.comp hv) (s, x) (t, y)
  exact ⟨K + C, lipschitzWith_timeDependentSuspension (by simpa using hv'.add hC)⟩

variable [CompleteSpace E] (hv : LipschitzWith K (timeDependentSuspension v))
  (hw : LipschitzWith K' (timeDependentSuspension w))

/-- **Grönwall comparison of two time-dependent flows.** If the field `v` has a `K`-Lipschitz
suspension and differs from `w` by at most `η` along the orbit of `x` for `w` between the times `s`
and `t`, then the evolutions of `x` for the two fields differ by at most
`gronwallBound 0 K η |t - s|`. -/
theorem dist_timeDependentFlow_timeDependentFlow_le {s t η : ℝ} {x : E}
    (h : ∀ r ∈ uIcc s t,
      ‖w r (timeDependentFlow w hw s r x) - v r (timeDependentFlow w hw s r x)‖ ≤ η) :
    dist (timeDependentFlow v hv s t x) (timeDependentFlow w hw s t x) ≤
      gronwallBound 0 K η |t - s| := by
  have h' := dist_le_gronwallBound_of_approx_trajectories_of_mem (v := v) (S := fun _ ↦ univ)
    (f := fun r ↦ timeDependentFlow v hv s r x) (g := fun r ↦ timeDependentFlow w hw s r x)
    (a := min s t) (b := max s t) (t₀ := s) (δ := 0) (εf := 0) (εg := η) left_mem_uIcc
    (fun r _ ↦ (lipschitzWith_of_lipschitzWith_timeDependentSuspension v hv r).lipschitzOnWith)
    (fun r _ ↦ (hasDerivAt_timeDependentFlow v hv s r x).hasDerivWithinAt)
    (fun r _ ↦ (dist_self _).le) (fun _ _ ↦ mem_univ _)
    (fun r _ ↦ (hasDerivAt_timeDependentFlow w hw s r x).hasDerivWithinAt)
    (fun r hr ↦ (dist_eq_norm _ _).trans_le (h r hr)) (fun _ _ ↦ mem_univ _) (by simp)
    right_mem_uIcc
  rwa [zero_add] at h'

/-- **The flow at a point depends only on the field along the orbit.** If two fields agree along the
orbit of `x` for the first one between the times `s` and `t`, then their evolutions from time `s` to
time `t` agree at `x`. -/
theorem timeDependentFlow_eq_of_forall_mem_uIcc {s t : ℝ} {x : E}
    (h : ∀ r ∈ uIcc s t, v r (timeDependentFlow v hv s r x) = w r (timeDependentFlow v hv s r x)) :
    timeDependentFlow v hv s t x = timeDependentFlow w hw s t x := by
  have h' := dist_timeDependentFlow_timeDependentFlow_le hw hv (s := s) (t := t) (x := x) (η := 0)
    fun r hr ↦ by simp [h r hr]
  rw [gronwallBound_ε0, zero_mul] at h'
  exact (dist_le_zero.1 h').symm

/-- **Evolution through a modified slab.** Let `v'` agree with `v₁` outside the open slab
`(σ₀, σ₁)`, and with `s'` at the points of a set `G`. If the orbit of `z` for `v'` lies in `G`
during `[σ₀, σ₁]`, then it is the concatenation of an orbit of `v₁`, one of `s'` and one of `v₁`. -/
theorem timeDependentFlow_eq_comp_of_forall_mem {v₁ s' v' : ℝ → E → E} {K₁ K₂ K' : ℝ≥0}
    (hv₁ : LipschitzWith K₁ (timeDependentSuspension v₁))
    (hs' : LipschitzWith K₂ (timeDependentSuspension s'))
    (hv' : LipschitzWith K' (timeDependentSuspension v')) {τ₀ σ₀ σ₁ τ₁ : ℝ} (h₀ : τ₀ ≤ σ₀)
    (hσ : σ₀ ≤ σ₁) (h₁ : σ₁ ≤ τ₁) {G : Set (ℝ × E)} (hout : ∀ t ∉ Ioo σ₀ σ₁, v' t = v₁ t)
    (hG : ∀ p ∈ G, v' p.1 p.2 = s' p.1 p.2) {z : E}
    (hz : ∀ t ∈ Icc σ₀ σ₁, (t, timeDependentFlow v' hv' τ₀ t z) ∈ G) :
    timeDependentFlow v' hv' τ₀ τ₁ z = timeDependentFlow v₁ hv₁ σ₁ τ₁
      (timeDependentFlow s' hs' σ₀ σ₁ (timeDependentFlow v₁ hv₁ τ₀ σ₀ z)) := by
  rw [← timeDependentFlow_trans v' hv' τ₀ σ₁ τ₁, ← timeDependentFlow_trans v' hv' τ₀ σ₀ σ₁,
    timeDependentFlow_eq_of_forall_mem_uIcc hv' hv₁ (s := σ₁) (t := τ₁) fun t ht ↦ ?_,
    timeDependentFlow_eq_of_forall_mem_uIcc hv' hs' (s := σ₀) (t := σ₁) fun t ht ↦ ?_,
    timeDependentFlow_eq_of_forall_mem_uIcc hv' hv₁ (s := τ₀) (t := σ₀) fun t ht ↦ ?_]
  · rw [uIcc_of_le h₀] at ht
    rw [hout t fun h ↦ h.1.not_ge ht.2]
  · rw [timeDependentFlow_trans]
    exact hG _ (hz t (uIcc_of_le hσ ▸ ht))
  · rw [uIcc_of_le h₁] at ht
    rw [hout t fun h ↦ h.2.not_ge ht.1]

variable {W : Set (ℝ × E)} {Z : Set E}

/-- The points whose orbit from time `s` stays in the open set `W` during a compact set `T` of times
form an open set. -/
theorem isOpen_setOf_forall_timeDependentFlow_mem (hW : IsOpen W) {T : Set ℝ} (hT : IsCompact T)
    (s : ℝ) : IsOpen {z | ∀ t ∈ T, (t, timeDependentFlow v hv s t z) ∈ W} := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  have hc : Continuous fun q : E × ℝ ↦ (q.2, timeDependentFlow v hv s q.2 q.1) :=
    continuous_snd.prodMk ((continuous_timeDependentFlow v hv).comp
      (by fun_prop : Continuous fun q : E × ℝ ↦ ((s, q.2), q.1)))
  exact hT.eventually_forall_of_forall_eventually fun t ht ↦
    hc.continuousAt.eventually_mem (hW.mem_nhds (hz t ht))

/-- **Orbits in an open set stay there for all nearby fields.** Suppose that the orbits from time
`a` of the points of the compact set `Z` stay in the open set `W` during `[a, b]`. Then there is
`η > 0` such that the same holds for every field with Lipschitz suspension which differs from `v`
by at most `η` at the times of `[a, b]`. -/
theorem exists_pos_forall_timeDependentFlow_mem (hW : IsOpen W) (hZ : IsCompact Z) {a b : ℝ}
    (h : ∀ z ∈ Z, ∀ t ∈ Icc a b, (t, timeDependentFlow v hv a t z) ∈ W) :
    ∃ η > 0, ∀ {K' : ℝ≥0} {w : ℝ → E → E} (hw : LipschitzWith K' (timeDependentSuspension w)),
      (∀ t ∈ Icc a b, ∀ y, ‖w t y - v t y‖ ≤ η) →
      ∀ z ∈ Z, ∀ t ∈ Icc a b, (t, timeDependentFlow w hw a t z) ∈ W := by
  -- The orbits sweep out a compact subset of `W`, which has a uniform neighbourhood in `W`.
  have hc : Continuous fun q : ℝ × E ↦ (q.1, timeDependentFlow v hv a q.1 q.2) :=
    continuous_fst.prodMk ((continuous_timeDependentFlow v hv).comp
      (by fun_prop : Continuous fun q : ℝ × E ↦ ((a, q.1), q.2)))
  obtain ⟨δ, hδ, hδW⟩ := ((isCompact_Icc.prod hZ).image hc).exists_thickening_subset_open hW
    (image_subset_iff.2 fun q hq ↦ h q.2 hq.2 q.1 hq.1)
  -- For small `η`, the Grönwall bound at the largest time is less than `δ`.
  obtain ⟨η, hη, hηδ⟩ := exists_pos_gronwallBound_le K (b - a) (half_pos hδ)
  refine ⟨η, hη, fun {K' w} hw hwv z hz t ht ↦ hδW <| mem_thickening_iff.2
    ⟨_, mem_image_of_mem _ (mk_mem_prod ht hz), ?_⟩⟩
  have hle := dist_timeDependentFlow_timeDependentFlow_le hv hw (s := a) (t := t) (x := z)
    fun r hr ↦ hwv r (Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hr)) _
  have hmono : gronwallBound 0 K η |t - a| ≤ gronwallBound 0 K η (b - a) :=
    gronwallBound_mono le_rfl hη.le K.coe_nonneg
      (by rw [abs_of_nonneg (sub_nonneg.2 ht.1)]; exact sub_le_sub_right ht.2 a)
  rw [dist_comm, Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa using hδ, (hle.trans (hmono.trans hηδ)).trans_lt (half_lt_self hδ)⟩

end TauCeti
