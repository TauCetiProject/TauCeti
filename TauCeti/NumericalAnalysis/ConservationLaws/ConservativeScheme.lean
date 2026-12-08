/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Int
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Conservative finite volume schemes

A grid function is a map `v : ℤ → α`. A numerical flux with stencil `(p, q)` is a function `F`
of `p + q + 1` states; the flux through the interface `j + 1/2` is `F` at the values
`v (j - p), …, v (j + q)`. One step of the conservative scheme with mesh ratio `μ = Δt / Δx`
replaces `v j` by `v j - μ (F_{j+1/2} - F_{j-1/2})`.

## Main definitions

* `TauCeti.numericalFlux p q F v j`: the flux `F (v (j - p), …, v (j + q))` through the
  interface `j + 1/2`.
* `TauCeti.conservativeUpdate p q F μ v`: one step of the conservative scheme.
* `TauCeti.IsConsistentFlux F f`: `F (u, …, u) = f u` for every state `u`.
* `TauCeti.laxFriedrichsFlux f μ`: the Lax–Friedrichs flux
  `(f a + f b) / 2 - (b - a) / (2 μ)`, with stencil `(0, 1)`.

## Main results

* `TauCeti.numericalFlux_shift`, `TauCeti.conservativeUpdate_shift`: the fluxes and the update
  commute with translation of the grid.
* `TauCeti.conservativeUpdate_const`: constant grid functions are fixed points of the update.
* `TauCeti.isConsistentFlux_laxFriedrichsFlux`: the Lax–Friedrichs flux is consistent with `f`.
* `TauCeti.conservativeUpdate_laxFriedrichsFlux`: for `μ ≠ 0` the Lax–Friedrichs update is
  `(v (j + 1) + v (j - 1)) / 2 - μ / 2 * (f (v (j + 1)) - f (v (j - 1)))`;
  `TauCeti.conservativeUpdate_laxFriedrichsFlux_zero`: for `μ = 0` it is the identity.
* `TauCeti.summable_numericalFlux_sub`: for a real flux that is Lipschitz near the zero state
  and a summable grid function, the flux differences are summable.
* `TauCeti.tsum_conservativeUpdate`: conservation. For a real flux that is Lipschitz near the
  zero state (in particular for a locally Lipschitz flux) and a summable grid function `v`, the
  update is summable with the same sum.

## References

* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, §4.1 (conservation form) and (4.20), p. 71 (the Lax–Friedrichs flux).
* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, §3.1.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace TauCeti

section Flux

variable {α β : Type*} {p q : ℕ}

/-- The numerical flux through the interface `j + 1/2` of the grid function `v`, for a flux
function `F` with stencil `(p, q)`: the value of `F` at `v (j - p), …, v (j + q)`. -/
def numericalFlux (p q : ℕ) (F : (Fin (p + q + 1) → α) → β) (v : ℤ → α) (j : ℤ) : β :=
  F fun i ↦ v (j - p + i)

/-- The defining formula of `numericalFlux`. -/
theorem numericalFlux_def (p q : ℕ) (F : (Fin (p + q + 1) → α) → β) (v : ℤ → α) (j : ℤ) :
    numericalFlux p q F v j = F fun i ↦ v (j - p + i) :=
  (rfl)

/-- The numerical flux of a constant grid function is the flux function at the constant
state. -/
@[simp]
theorem numericalFlux_const (p q : ℕ) (F : (Fin (p + q + 1) → α) → β) (u : α) (j : ℤ) :
    numericalFlux p q F (fun _ ↦ u) j = F fun _ ↦ u :=
  numericalFlux_def p q F _ j

/-- The numerical flux commutes with translation of the grid. -/
theorem numericalFlux_shift (p q : ℕ) (F : (Fin (p + q + 1) → α) → β) (v : ℤ → α) (j : ℤ) :
    numericalFlux p q F (fun i ↦ v (i + 1)) j = numericalFlux p q F v (j + 1) := by
  simp only [numericalFlux_def]
  exact congrArg F (funext fun i ↦ congrArg v (by ring))

/-- A numerical flux `F` is consistent with the flux `f` if `F (u, …, u) = f u` for every
state `u`. -/
def IsConsistentFlux {p q : ℕ} (F : (Fin (p + q + 1) → α) → β) (f : α → β) : Prop :=
  ∀ u, F (fun _ ↦ u) = f u

/-- The defining condition of `IsConsistentFlux`. -/
theorem isConsistentFlux_iff {F : (Fin (p + q + 1) → α) → β} {f : α → β} :
    IsConsistentFlux F f ↔ ∀ u, F (fun _ ↦ u) = f u :=
  Iff.rfl

/-- The numerical flux of a constant grid function, for a flux consistent with `f`, is the
value of `f`. -/
theorem IsConsistentFlux.numericalFlux_const {F : (Fin (p + q + 1) → α) → β} {f : α → β}
    (h : IsConsistentFlux F f) (u : α) (j : ℤ) : numericalFlux p q F (fun _ ↦ u) j = f u :=
  (TauCeti.numericalFlux_const p q F u j).trans (isConsistentFlux_iff.1 h u)

end Flux

section Update

variable {R : Type*} [NonUnitalNonAssocRing R] {p q : ℕ}

/-- One step of the conservative scheme with numerical flux `F` and mesh ratio `μ = Δt / Δx`:
`v j - μ (F_{j+1/2} - F_{j-1/2})`. -/
def conservativeUpdate (p q : ℕ) (F : (Fin (p + q + 1) → R) → R) (μ : R) (v : ℤ → R) (j : ℤ) :
    R :=
  v j - μ * (numericalFlux p q F v j - numericalFlux p q F v (j - 1))

/-- The defining formula of `conservativeUpdate`. -/
theorem conservativeUpdate_def (p q : ℕ) (F : (Fin (p + q + 1) → R) → R) (μ : R) (v : ℤ → R)
    (j : ℤ) :
    conservativeUpdate p q F μ v j =
      v j - μ * (numericalFlux p q F v j - numericalFlux p q F v (j - 1)) :=
  (rfl)

/-- The conservative update commutes with translation of the grid. -/
theorem conservativeUpdate_shift (p q : ℕ) (F : (Fin (p + q + 1) → R) → R) (μ : R) (v : ℤ → R)
    (j : ℤ) :
    conservativeUpdate p q F μ (fun i ↦ v (i + 1)) j = conservativeUpdate p q F μ v (j + 1) := by
  rw [conservativeUpdate_def, conservativeUpdate_def, numericalFlux_shift, numericalFlux_shift,
    sub_add_cancel, add_sub_cancel_right]

/-- A constant grid function is a fixed point of every conservative update, since its flux
differences vanish. -/
@[simp]
theorem conservativeUpdate_const (p q : ℕ) (F : (Fin (p + q + 1) → R) → R) (μ u : R) (j : ℤ) :
    conservativeUpdate p q F μ (fun _ ↦ u) j = u := by
  rw [conservativeUpdate_def, numericalFlux_const, numericalFlux_const, sub_self, mul_zero,
    sub_zero]

end Update

section LaxFriedrichs

variable {𝕜 : Type*} [DivisionRing 𝕜]

/-- The Lax–Friedrichs flux `(f a + f b) / 2 - (b - a) / (2 μ)` for the flux `f` and the mesh
ratio `μ`, with stencil `(0, 1)`. For `μ = 0` the second term is `0`. -/
def laxFriedrichsFlux (f : 𝕜 → 𝕜) (μ : 𝕜) (a : Fin (0 + 1 + 1) → 𝕜) : 𝕜 :=
  (f (a 0) + f (a 1)) / 2 - (a 1 - a 0) / (2 * μ)

/-- The defining formula of `laxFriedrichsFlux`. -/
theorem laxFriedrichsFlux_def (f : 𝕜 → 𝕜) (μ : 𝕜) (a : Fin (0 + 1 + 1) → 𝕜) :
    laxFriedrichsFlux f μ a = (f (a 0) + f (a 1)) / 2 - (a 1 - a 0) / (2 * μ) :=
  (rfl)

/-- The Lax–Friedrichs flux is consistent with `f`. -/
theorem isConsistentFlux_laxFriedrichsFlux [NeZero (2 : 𝕜)] (f : 𝕜 → 𝕜) (μ : 𝕜) :
    IsConsistentFlux (p := 0) (q := 1) (laxFriedrichsFlux f μ) f := by
  refine isConsistentFlux_iff.2 fun u ↦ ?_
  rw [laxFriedrichsFlux_def, sub_self, zero_div, sub_zero, add_self_div_two]

/-- The numerical Lax–Friedrichs flux through the interface `j + 1/2`. -/
theorem numericalFlux_laxFriedrichsFlux (f : 𝕜 → 𝕜) (μ : 𝕜) (v : ℤ → 𝕜) (j : ℤ) :
    numericalFlux 0 1 (laxFriedrichsFlux f μ) v j =
      (f (v j) + f (v (j + 1))) / 2 - (v (j + 1) - v j) / (2 * μ) := by
  simp [numericalFlux_def, laxFriedrichsFlux_def]

/-- For `μ = 0` the Lax–Friedrichs update is the identity. -/
theorem conservativeUpdate_laxFriedrichsFlux_zero (f : 𝕜 → 𝕜) (v : ℤ → 𝕜) (j : ℤ) :
    conservativeUpdate 0 1 (laxFriedrichsFlux f 0) 0 v j = v j := by
  rw [conservativeUpdate_def, zero_mul, sub_zero]

/-- The Lax–Friedrichs update for `μ ≠ 0`, over a field:
`(v (j + 1) + v (j - 1)) / 2 - (μ / 2) (f (v (j + 1)) - f (v (j - 1)))`. -/
theorem conservativeUpdate_laxFriedrichsFlux {𝕜 : Type*} [Field 𝕜] [NeZero (2 : 𝕜)] (f : 𝕜 → 𝕜)
    {μ : 𝕜} (hμ : μ ≠ 0) (v : ℤ → 𝕜) (j : ℤ) :
    conservativeUpdate 0 1 (laxFriedrichsFlux f μ) μ v j =
      (v (j + 1) + v (j - 1)) / 2 - μ / 2 * (f (v (j + 1)) - f (v (j - 1))) := by
  have h2 : (2 : 𝕜) ≠ 0 := NeZero.ne 2
  rw [conservativeUpdate_def, numericalFlux_laxFriedrichsFlux, numericalFlux_laxFriedrichsFlux,
    sub_add_cancel]
  field_simp
  ring

end LaxFriedrichs

section Conservation

variable {p q : ℕ} {F : (Fin (p + q + 1) → ℝ) → ℝ} {v : ℤ → ℝ}

/-- The stencil values `v (j - p), …, v (j + q)` of a summable grid function tend to the zero
state as `j → ±∞`. -/
private theorem tendsto_stencil_cofinite (p q : ℕ) (hv : Summable v) :
    Tendsto (fun j : ℤ ↦ fun i : Fin (p + q + 1) ↦ v (j - p + i)) cofinite (𝓝 0) :=
  tendsto_pi_nhds.2 fun i ↦ hv.tendsto_cofinite_zero.comp
    (Function.Injective.tendsto_cofinite fun _ _ h ↦ by simpa using h)

/-- For a flux that is Lipschitz near the zero state and a summable grid function, the flux
differences `F_{j+1/2} - F_{j-1/2}` are summable. -/
theorem summable_numericalFlux_sub
    (hF : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (0 : Fin (p + q + 1) → ℝ), LipschitzOnWith K F U)
    (hv : Summable v) :
    Summable fun j ↦ numericalFlux p q F v j - numericalFlux p q F v (j - 1) := by
  obtain ⟨K, U, hU, hK⟩ := hF
  set s : ℤ → ℝ := fun j ↦ ∑ i : Fin (p + q + 1), |v (j - p + i)|
  have hs : Summable s := summable_sum fun i _ ↦
    hv.abs.comp_injective fun _ _ h ↦ by simpa using h
  have hs' : Summable fun j ↦ s (j - 1) := hs.comp_injective (sub_left_injective (b := (1 : ℤ)))
  have hnorm (j : ℤ) : ‖fun i : Fin (p + q + 1) ↦ v (j - p + i)‖ ≤ s j :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2 fun i ↦
      Finset.single_le_sum (f := fun i : Fin (p + q + 1) ↦ |v (j - p + i)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hW := tendsto_stencil_cofinite p q hv
  have hW' := hW.comp (sub_left_injective (b := (1 : ℤ))).tendsto_cofinite
  refine Summable.of_norm_bounded_eventually ((hs.add hs').mul_left (K : ℝ)) ?_
  filter_upwards [hW hU, hW' hU] with j hj hj'
  calc ‖numericalFlux p q F v j - numericalFlux p q F v (j - 1)‖
    _ ≤ K * ‖(fun i : Fin (p + q + 1) ↦ v (j - p + i)) -
        fun i : Fin (p + q + 1) ↦ v (j - 1 - p + i)‖ :=
      hK.norm_sub_le hj hj'
    _ ≤ K * (s j + s (j - 1)) := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (hnorm j) (hnorm (j - 1)))

/-- **Conservation.** For a flux that is Lipschitz on a neighbourhood of the zero state and a
summable grid function `v`, the conservative update is summable with the same sum. For a locally
Lipschitz flux `F` the hypothesis is `hF 0`. -/
theorem tsum_conservativeUpdate
    (hF : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (0 : Fin (p + q + 1) → ℝ), LipschitzOnWith K F U) (μ : ℝ)
    (hv : Summable v) :
    Summable (conservativeUpdate p q F μ v) ∧
      ∑' j, conservativeUpdate p q F μ v j = ∑' j, v j := by
  have hd := summable_numericalFlux_sub hF hv
  obtain ⟨K, U, hU, hK⟩ := hF
  have hlim : Tendsto (numericalFlux p q F v) cofinite (𝓝 (F 0)) :=
    (hK.continuousOn.continuousAt hU).tendsto.comp (tendsto_stencil_cofinite p q hv)
  rw [Int.cofinite_eq, tendsto_sup] at hlim
  have h := hv.hasSum.sub ((hd.hasSum_int_sub_sub_one hlim.2 hlim.1).mul_left μ)
  rw [sub_self, mul_zero, sub_zero] at h
  rw [funext (conservativeUpdate_def p q F μ v)]
  exact ⟨h.summable, h.tsum_eq⟩

end Conservation

end TauCeti
