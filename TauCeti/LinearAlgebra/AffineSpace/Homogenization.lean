/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Homogenization
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Affine spans in the homogenization of an affine space

The homogenization of an affine space `P` over a ring `R` is a module containing `P` as the
hyperplane of elements of weight `1`. This file shows that affine spans in `P` are the traces on
that hyperplane of linear spans in the homogenization, that points are affinely independent exactly
when they are linearly independent in the homogenization, and that passing to the linear span there
raises the dimension by one. Affine notions, such as closure, independence and rank in an affine
matroid, are so reduced to linear ones.

## Main results

* `Homogenization.ofPoint_mem_span_image_iff`: a point of `P` is in the linear span of a set of
  points, taken in the homogenization, exactly when it is in the affine span of that set.
* `Homogenization.linearIndependent_ofPoint_iff`: points are linearly independent in the
  homogenization exactly when they are affinely independent.
* `Homogenization.rank_span_image_ofPoint`: the linear span of a nonempty set of points has
  dimension one more than the direction of its affine span.
-/

public section

universe u v

namespace Homogenization

variable {R V P : Type*} [Ring R] [Nontrivial R] [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- A point is in the linear span of a set of points, taken in the homogenization, exactly when it
is in the affine span of that set. Both spans may be of the empty set, which is why `R` has to be
nontrivial. -/
@[simp]
theorem ofPoint_mem_span_image_iff {s : Set P} {p : P} :
    ofPoint (R := R) p ∈ Submodule.span R (ofPoint '' s) ↔ p ∈ affineSpan R s := by
  constructor
  · intro hp
    obtain rfl | ⟨q, hq⟩ := s.eq_empty_or_nonempty
    · have hp0 : ofPoint (R := R) p = 0 := by simpa using hp
      simpa using congrArg weight hp0
    -- The linear extension of `x ↦ x -ᵥ q` modulo the direction of the affine span vanishes on `s`.
    have hq' := subset_affineSpan R s hq
    let f : P →ᵃ[R] V ⧸ (affineSpan R s).direction :=
      (affineSpan R s).direction.mkQ.toAffineMap.comp (AffineEquiv.vaddConst R q).symm.toAffineMap
    have hf (x : P) : f x = 0 ↔ x ∈ affineSpan R s := by
      simp [f, AffineSubspace.vsub_right_mem_direction_iff_mem hq']
    have hle : Submodule.span R (ofPoint '' s) ≤ (lift f).ker := by
      rw [Submodule.span_le, Set.image_subset_iff]
      intro x hx
      simpa [hf] using subset_affineSpan R s hx
    simpa [hf] using hle hp
  · intro hp
    have hp' := AffineSubspace.mem_map_of_mem (ofPoint (R := R)) hp
    rw [AffineSubspace.map_span] at hp'
    exact affineSpan_subset_span hp'

omit [Nontrivial R] in
/-- Points are linearly independent in the homogenization exactly when they are affinely
independent. -/
@[simp]
theorem linearIndependent_ofPoint_iff {ι : Type*} {p : ι → P} :
    (LinearIndependent R fun i ↦ ofPoint (R := R) (p i)) ↔ AffineIndependent R p := by
  rw [← (ofPoint (R := R)).affineIndependent_iff ofPoint_injective, affineIndependent_iff,
    linearIndependent_iff']
  -- The weight of a vanishing linear combination is the sum of its coefficients.
  exact forall₂_congr fun s w ↦
    ⟨fun h _ ↦ h, fun h hs ↦ h (by simpa using congrArg weight hs) hs⟩

/-- The linear span of a nonempty set of points, taken in the homogenization, has dimension one more
than the direction of the affine span. -/
theorem rank_span_image_ofPoint {K : Type u} {V : Type v} {P : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddTorsor V P] {s : Set P} (hs : s.Nonempty) :
    Module.rank K (Submodule.span K (ofPoint (R := K) '' s)) =
      Cardinal.lift.{u} (Module.rank K (vectorSpan K s)) + 1 := by
  have h₀ : (0 : Homogenization K P) ∉ affineSpan K (ofPoint (R := K) '' s) := by
    rw [← AffineSubspace.map_span, AffineSubspace.mem_map]
    rintro ⟨p, -, hp⟩
    simpa using congrArg weight hp
  have hdir : vectorSpan K (ofPoint (R := K) '' s) =
      (vectorSpan K s).map (ofVector (R := K) (P := P)) := by
    rw [← direction_affineSpan, ← AffineSubspace.map_span, AffineSubspace.map_direction,
      direction_affineSpan, ofPoint_linear]
  have hmap := (Submodule.equivMapOfInjective _ ofVector_injective
    (vectorSpan K s)).lift_rank_eq (M' := (vectorSpan K s).map (ofVector (R := K) (P := P)))
  rw [Cardinal.lift_id'.{v, u}, Cardinal.lift_umax.{v, u}] at hmap
  rw [(hs.image _).rank_span_eq_rank_vectorSpan_add_one h₀, hdir, hmap]

end Homogenization
