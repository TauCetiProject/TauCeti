/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import TauCeti.Dynamics.Flow.TimeDependent
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Analysis.ODE.Gronwall.IntegralCurve

/-!
# Comparing the flows of two time-dependent fields

Let `v` and `w` be time-dependent vector fields on a Banach space `E` with globally Lipschitz
suspensions, and let `φ` and `ψ` be their flows (`TauCeti.timeDependentFlow`). This file compares
the two flows when the fields are equal, or close, along the orbits.

* If `v` and `w` are equal along the orbit of `x` under `φ` between the times `s` and `t`, then
  `φ(s, t) x = ψ(s, t) x`. Nothing is assumed about the fields away from the orbit.
* If `v` and `w` differ by at most `η` along the orbit of `y` under `ψ`, then the orbits of `x`
  under `φ` and of `y` under `ψ` are `gronwallBound (dist x y) K η |t - s|`-close, with `K` a
  Lipschitz constant for `v`.
* As a consequence, if the orbits of the points of a compact set `Z` stay in an open subset `W` of
  `ℝ × E` during a compact interval of times, then the same is true for every field which is close
  enough to `v` along its own orbits of the points of `Z`. The bound on the distance of the fields
  depends neither on the new field nor on its Lipschitz constant.

These statements are used to localize perturbations of a field in a tube around some of its orbits.

## Main declarations

* `TauCeti.timeDependentFlow_eq_of_forall_mem_uIcc`: the flow at a point depends only on the field
  along the orbit.
* `TauCeti.timeDependentFlow_eq_comp_of_forall_mem_uIcc`: the flow of a field is, at a point, the
  concatenation of the flows of the fields which it agrees with along successive parts of the orbit.
* `TauCeti.dist_timeDependentFlow_timeDependentFlow_le`: the Grönwall comparison of two flows,
  from two initial points.
* `TauCeti.exists_pos_forall_timeDependentFlow_mem`: staying in an open set during a compact
  interval of times is preserved by changes of the field which are small along the orbits.
-/

public section

open Metric Set
open scoped NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v w : ℝ → E → E} {K K' : ℝ≥0} (hv : LipschitzWith K (timeDependentSuspension v))
  (hw : LipschitzWith K' (timeDependentSuspension w))

/-- **Grönwall comparison of two time-dependent flows.** If the field `v` has a `K`-Lipschitz
suspension and differs from `w` by at most `η` along the orbit of `y` for `w` between the times `s`
and `t`, then the evolutions of `x` for `v` and of `y` for `w` differ by at most
`gronwallBound (dist x y) K η |t - s|`. -/
theorem dist_timeDependentFlow_timeDependentFlow_le {s t η : ℝ} {x y : E}
    (h : ∀ r ∈ uIcc s t,
      ‖w r (timeDependentFlow w hw s r y) - v r (timeDependentFlow w hw s r y)‖ ≤ η) :
    dist (timeDependentFlow v hv s t x) (timeDependentFlow w hw s t y) ≤
      gronwallBound (dist x y) K η |t - s| := by
  have h' := dist_le_gronwallBound_of_approx_trajectories_of_mem (v := v) (S := fun _ ↦ univ)
    (f := fun r ↦ timeDependentFlow v hv s r x) (g := fun r ↦ timeDependentFlow w hw s r y)
    (a := min s t) (b := max s t) (t₀ := s) (δ := dist x y) (εf := 0) (εg := η) left_mem_uIcc
    (fun r _ ↦ (lipschitzWith_of_lipschitzWith_timeDependentSuspension v hv r).lipschitzOnWith)
    (fun r _ ↦ (hasDerivAt_timeDependentFlow v hv s r x).hasDerivWithinAt)
    (fun r _ ↦ (dist_self _).le) (fun _ _ ↦ mem_univ _)
    (fun r _ ↦ (hasDerivAt_timeDependentFlow w hw s r y).hasDerivWithinAt)
    (fun r hr ↦ (dist_eq_norm _ _).trans_le (h r hr)) (fun _ _ ↦ mem_univ _) (by simp)
    right_mem_uIcc
  rwa [zero_add] at h'

/-- **The flow at a point depends only on the field along the orbit.** If two fields agree along the
orbit of `x` for the first one between the times `s` and `t`, then their evolutions from time `s` to
time `t` agree at `x`. -/
theorem timeDependentFlow_eq_of_forall_mem_uIcc {s t : ℝ} {x : E}
    (h : ∀ r ∈ uIcc s t, v r (timeDependentFlow v hv s r x) = w r (timeDependentFlow v hv s r x)) :
    timeDependentFlow v hv s t x = timeDependentFlow w hw s t x := by
  have h' := dist_timeDependentFlow_timeDependentFlow_le hw hv (s := s) (t := t) (x := x) (y := x)
    (η := 0) fun r hr ↦ by simp [h r hr]
  rw [dist_self, gronwallBound_ε0, zero_mul] at h'
  exact (dist_le_zero.1 h').symm

/-- **Evolution through several fields.** If the field `v'` agrees along the orbit of `z` with `v₁`
between the times `τ₀` and `σ₀`, with `v₂` between `σ₀` and `σ₁`, and with `v₃` between `σ₁` and
`τ₁`, then this orbit is the concatenation of an orbit of `v₁`, one of `v₂` and one of `v₃`. For a
field modified in the slab between the times `σ₀` and `σ₁`, the fields `v₁` and `v₃` are both the
original field. -/
theorem timeDependentFlow_eq_comp_of_forall_mem_uIcc {v₁ v₂ v₃ v' : ℝ → E → E}
    {K₁ K₂ K₃ K' : ℝ≥0} (hv₁ : LipschitzWith K₁ (timeDependentSuspension v₁))
    (hv₂ : LipschitzWith K₂ (timeDependentSuspension v₂))
    (hv₃ : LipschitzWith K₃ (timeDependentSuspension v₃))
    (hv' : LipschitzWith K' (timeDependentSuspension v')) {τ₀ σ₀ σ₁ τ₁ : ℝ} {z : E}
    (h₁ : ∀ t ∈ uIcc τ₀ σ₀,
      v' t (timeDependentFlow v' hv' τ₀ t z) = v₁ t (timeDependentFlow v' hv' τ₀ t z))
    (h₂ : ∀ t ∈ uIcc σ₀ σ₁,
      v' t (timeDependentFlow v' hv' τ₀ t z) = v₂ t (timeDependentFlow v' hv' τ₀ t z))
    (h₃ : ∀ t ∈ uIcc σ₁ τ₁,
      v' t (timeDependentFlow v' hv' τ₀ t z) = v₃ t (timeDependentFlow v' hv' τ₀ t z)) :
    timeDependentFlow v' hv' τ₀ τ₁ z = timeDependentFlow v₃ hv₃ σ₁ τ₁
      (timeDependentFlow v₂ hv₂ σ₀ σ₁ (timeDependentFlow v₁ hv₁ τ₀ σ₀ z)) := by
  rw [← timeDependentFlow_eq_of_forall_mem_uIcc hv' hv₁ h₁,
    ← timeDependentFlow_eq_of_forall_mem_uIcc hv' hv₂ fun t ht ↦ ?_, timeDependentFlow_trans,
    ← timeDependentFlow_eq_of_forall_mem_uIcc hv' hv₃ fun t ht ↦ ?_, timeDependentFlow_trans]
  · rw [timeDependentFlow_trans]
    exact h₃ t ht
  · rw [timeDependentFlow_trans]
    exact h₂ t ht

variable {W : Set (ℝ × E)} {Z : Set E}

/-- **Orbits in an open set stay there for all nearby fields.** Suppose that the orbits from time
`a` of the points of the compact set `Z` stay in the open set `W` during `[a, b]`. Then there is
`η > 0` such that, for every field `w` with Lipschitz suspension, the orbit for `w` of a point of
`Z` stays in `W` during `[a, b]` if `w` differs from `v` by at most `η` along it. -/
theorem exists_pos_forall_timeDependentFlow_mem (hW : IsOpen W) (hZ : IsCompact Z) {a b : ℝ}
    (h : ∀ z ∈ Z, ∀ t ∈ Icc a b, (t, timeDependentFlow v hv a t z) ∈ W) :
    ∃ η > 0, ∀ {K' : ℝ≥0} {w : ℝ → E → E} (hw : LipschitzWith K' (timeDependentSuspension w)),
      ∀ z ∈ Z, (∀ t ∈ Icc a b,
        ‖w t (timeDependentFlow w hw a t z) - v t (timeDependentFlow w hw a t z)‖ ≤ η) →
      ∀ t ∈ Icc a b, (t, timeDependentFlow w hw a t z) ∈ W := by
  -- The orbits sweep out a compact subset of `W`, which has a uniform neighbourhood in `W`.
  have hc : Continuous fun q : ℝ × E ↦ (q.1, timeDependentFlow v hv a q.1 q.2) :=
    continuous_fst.prodMk ((continuous_timeDependentFlow v hv).comp
      (by fun_prop : Continuous fun q : ℝ × E ↦ ((a, q.1), q.2)))
  obtain ⟨δ, hδ, hδW⟩ := ((isCompact_Icc.prod hZ).image hc).exists_thickening_subset_open hW
    (image_subset_iff.2 fun q hq ↦ h q.2 hq.2 q.1 hq.1)
  -- For small `η`, the Grönwall bound at the largest time is less than `δ`.
  obtain ⟨η, hη, hηδ⟩ := exists_pos_gronwallBound_le K (b - a) (half_pos hδ)
  refine ⟨η, hη, fun {K' w} hw z hz hwv t ht ↦ hδW <| mem_thickening_iff.2
    ⟨_, mem_image_of_mem _ (mk_mem_prod ht hz), ?_⟩⟩
  have hle := dist_timeDependentFlow_timeDependentFlow_le hv hw (s := a) (t := t) (x := z) (y := z)
    fun r hr ↦ hwv r (Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hr))
  rw [dist_self] at hle
  have hmono : gronwallBound 0 K η |t - a| ≤ gronwallBound 0 K η (b - a) :=
    gronwallBound_mono le_rfl hη.le K.coe_nonneg
      (by rw [abs_of_nonneg (sub_nonneg.2 ht.1)]; exact sub_le_sub_right ht.2 a)
  rw [dist_comm, Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa using hδ, (hle.trans (hmono.trans hηδ)).trans_lt (half_lt_self hδ)⟩

end TauCeti
