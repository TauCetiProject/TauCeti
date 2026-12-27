/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap

/-!
# The induced map on a set of periodic points

Let `T : X → X` and `A : Set X`. Every periodic point of `T` in `A` returns to `A`, and is again
a periodic point of the first-return map `TauCeti.inducedMap T A`
(`TauCeti.mem_periodicPts_inducedMap`): the orbit of `T` comes back to the point, and its visits to
`A` are iterates of the induced map. So the induced map is a bijection of the periodic points of
`T` in `A` (`TauCeti.bijOn_inducedMap_inter_periodicPts`). On a finite type every point of an
injective map is periodic, so the first return of an injective self-map to a set is injective on
that set (`Function.Injective.injOn_inducedMap`).

For a permutation `σ` all of whose cycles are finite, this makes the first return of `σ` to `A` a
permutation of `A` with finite cycles. This is how a set of darts, closed under the edge
involution, of a combinatorial map whose vertices have finite degree carries a submap.

On a set of periodic points, the first return is a bijection of the set
(`TauCeti.bijOn_inducedMap_of_subset_periodicPts`). On finitely many points every permutation
is periodic, so the first return to any set is a bijection of it
(`Equiv.Perm.bijOn_inducedMap_of_finite`).
-/

public section

open Function Set

namespace TauCeti

variable {X : Type*} {T : X → X} {A : Set X} {x : X}

/-- The induced map sends the periodic points of `T` in `A` to periodic points of `T` in `A`. -/
theorem mapsTo_inducedMap_inter_periodicPts :
    MapsTo (inducedMap T A) (A ∩ periodicPts T) (A ∩ periodicPts T) := fun x hx ↦
  ⟨mapsTo_inducedMap T A hx.1,
    inducedMap_def T A x ▸ (bijOn_periodicPts (f := T)).mapsTo.iterate _ hx.2⟩

/-- **The first return to `A` has finite cycles on the periodic points.** A periodic point of `T`
in `A` is a periodic point of the induced map. -/
theorem mem_periodicPts_inducedMap (hx : x ∈ periodicPts T) (hxA : x ∈ A) :
    x ∈ periodicPts (inducedMap T A) := by
  set m := (positiveReturnTime T A x).toNat
  have hm : inducedMap T A x = T^[m] x := inducedMap_def T A x
  -- Running `T` on from the first return until time `minimalPeriod T x * m` comes back to `x`.
  have hret : T^[minimalPeriod T x * m - m] (inducedMap T A x) = x := by
    rw [hm, ← iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left m (minimalPeriod_pos_of_mem_periodicPts hx))]
    exact ((isPeriodicPt_minimalPeriod T x).mul_const m).eq
  obtain ⟨k, hk⟩ := exists_iterate_inducedMap_eq (T := T) (hret ▸ hxA)
  exact mk_mem_periodicPts k.succ_pos <| by
    rw [IsPeriodicPt, IsFixedPt, iterate_succ_apply, hk, hret]

/-- On the periodic points of `T` in `A`, the induced map is injective. -/
theorem injOn_inducedMap_inter_periodicPts : InjOn (inducedMap T A) (A ∩ periodicPts T) :=
  fun _ hx _ hy ↦ (bijOn_periodicPts (f := inducedMap T A)).injOn
    (mem_periodicPts_inducedMap hx.2 hx.1) (mem_periodicPts_inducedMap hy.2 hy.1)

/-- On a finite type, the first return under an injective map to a set is injective on that set. -/
theorem _root_.Function.Injective.injOn_inducedMap [Finite X] (hT : Injective T) :
    InjOn (inducedMap T A) A := fun _ hx _ hy h ↦
  injOn_inducedMap_inter_periodicPts ⟨hx, hT.mem_periodicPts _⟩ ⟨hy, hT.mem_periodicPts _⟩ h

/-- Every periodic point of `T` in `A` is the first return of a periodic point of `T` in `A`. -/
theorem surjOn_inducedMap_inter_periodicPts :
    SurjOn (inducedMap T A) (A ∩ periodicPts T) (A ∩ periodicPts T) := by
  intro y hy
  obtain ⟨n, hn, hper⟩ := mem_periodicPts.1 (mem_periodicPts_inducedMap hy.2 hy.1)
  refine ⟨(inducedMap T A)^[n - 1] y, mapsTo_inducedMap_inter_periodicPts.iterate _ hy, ?_⟩
  rw [← iterate_succ_apply' (inducedMap T A), Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  exact hper.eq

/-- **The first return to `A` is a bijection of the periodic points of `T` in `A`.** -/
theorem bijOn_inducedMap_inter_periodicPts :
    BijOn (inducedMap T A) (A ∩ periodicPts T) (A ∩ periodicPts T) :=
  ⟨mapsTo_inducedMap_inter_periodicPts, injOn_inducedMap_inter_periodicPts,
    surjOn_inducedMap_inter_periodicPts⟩

/-- If `A` consists of periodic points of `T`, the first return to `A` is a bijection of `A`. -/
theorem bijOn_inducedMap_of_subset_periodicPts {T : X → X} {A : Set X}
    (hA : A ⊆ periodicPts T) : BijOn (inducedMap T A) A A := by
  have h := bijOn_inducedMap_inter_periodicPts (T := T) (A := A)
  rwa [inter_eq_left.2 hA] at h

end TauCeti

namespace Equiv.Perm

/-- On finitely many points every permutation is periodic, so the first return to any set is a
bijection of the set. -/
theorem bijOn_inducedMap_of_finite [Finite X] (T : Perm X) (A : Set X) :
    BijOn (TauCeti.inducedMap T A) A A :=
  TauCeti.bijOn_inducedMap_of_subset_periodicPts fun x _ ↦ T.injective.mem_periodicPts x

end Equiv.Perm
