/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Distance
public import TauCeti.Combinatorics.Network.WeightedDistance.Basic

import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# The weighted distance for unit weights is the hop distance

For capacities `c` on an arrow family `Q`, the positive distance `TauCeti.positiveEDist c s t`
counts the arrows of a shortest walk from `s` to `t` along arrows of positive capacity. The
weighted distance `TauCeti.IsDist` of an arrow weight is a relation valued in `WithTop R`. This
file shows that the two notions agree: give every arrow of the arrow family
`TauCeti.PositiveHom c` of arrows of positive capacity the weight `1 : ℕ`; then the weight of a
walk is its number of arrows, and the weighted distance from `s` to `t` exists and is
`positiveEDist c s t`, with `⊤` exactly when `t` is not positively reachable from `s`.

So results proved for weighted distances, such as the triangle inequality `TauCeti.IsDist.le_add`
or the invariant behind Dijkstra's method, apply to the hop distance of a residual network, and
conversely `positiveEDist` is the canonical value of the weighted distance for unit weights.

## Main results

* `TauCeti.isDist_positiveEDist`: for the weight constantly `1` on the arrows of positive
  capacity, `positiveEDist c s t` is the distance from `s` to `t`.
* `TauCeti.isDist_iff_eq_positiveEDist`: it is the only such distance.
-/

public section

namespace TauCeti

variable {V : Type*} {Q : V → V → Type*} {K : Type*} [Zero K] [LT K] {c : Assignment Q K}
  {s t : V}

/-- For the weight constantly `1 : ℕ` on the arrows of positive capacity for `c`, the positive
distance `positiveEDist c s t` is the distance from `s` to `t`: it is the least number of arrows
of a walk from `s` to `t` along arrows of positive capacity, and `⊤` when there is no such
walk. -/
theorem isDist_positiveEDist (c : Assignment Q K) (s t : V) :
    IsDist (Q := PositiveHom c) (fun _ _ _ ↦ (1 : ℕ)) s t (positiveEDist c s t) := by
  have hweight (q : ArrowWalk (PositiveHom c) s t) :
      walkWeight (Q := PositiveHom c) (fun _ _ _ ↦ (1 : ℕ)) q = q.length := by
    let : Quiver V := ⟨PositiveHom c⟩
    exact (Quiver.Path.addWeight_const 1 q).trans (smul_eq_mul _ _ |>.trans (mul_one _))
  -- A walk along the arrows of positive capacity is a walk in `Q` with as many arrows.
  have hlength (q : ArrowWalk (PositiveHom c) s t) :
      ArrowWalk.length (Q := Q) (@Prefunctor.mapPath V ⟨PositiveHom c⟩ V ⟨Q⟩
        (PositiveHom.incl c) s t q) = q.length :=
    @Prefunctor.length_mapPath V V ⟨PositiveHom c⟩ ⟨Q⟩ (PositiveHom.incl c) s t q
  by_cases h : PositiveReachable c s t
  · -- A walk of least length in `Q` lifts to a walk along the arrows of positive capacity.
    obtain ⟨p, hp, hlen⟩ := h.exists_length_eq_positiveEDist
    obtain ⟨p, rfl⟩ := PositiveHom.exists_mapPath_incl_eq p hp
    rw [hlength] at hlen
    have hp : IsShortest (Q := PositiveHom c) (fun _ _ _ ↦ (1 : ℕ)) p :=
      isShortest_def.2 fun q ↦ by
        rw [hweight, hweight, ← ENat.natCast_le_natCast, hlen, ← hlength]
        exact positiveEDist_le_length _ fun _ ↦ PositiveHom.pos_of_mem_arrows_mapPath_incl q
    -- `ℕ∞` is `WithTop ℕ`, whose coercion `WithTop.some` is `Nat.cast` (`ENat.some_eq_natCast`).
    rw [← hlen]
    exact isDist_coe_iff.2 ⟨p, hp, hweight p⟩
  · rw [positiveEDist_eq_top_iff.2 h]
    exact isDist_top_iff.2 (not_nonempty_iff.1 (positiveReachable_iff_nonempty_arrowWalk.not.1 h))

/-- For the weight constantly `1 : ℕ` on the arrows of positive capacity for `c`, a value is the
distance from `s` to `t` exactly when it is the positive distance `positiveEDist c s t`. -/
@[simp]
theorem isDist_iff_eq_positiveEDist {x : ℕ∞} :
    IsDist (Q := PositiveHom c) (fun _ _ _ ↦ (1 : ℕ)) s t x ↔ x = positiveEDist c s t :=
  ⟨fun h ↦ h.unique (isDist_positiveEDist c s t), fun h ↦ h ▸ isDist_positiveEDist c s t⟩

end TauCeti
