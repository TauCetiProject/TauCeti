/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Homogenization
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Affine spans in the homogenization of an affine space

The homogenization of an affine space `P` over a ring `R` is a module containing `P` as the
hyperplane of elements of weight `1`. This file shows that affine spans in `P` are the traces on
that hyperplane of linear spans in the homogenization. Affine notions defined by spans, such as
closure in an affine matroid, are so reduced to linear ones.

## Main results

* `Homogenization.ofPoint_mem_span_image_iff`: a point of `P` is in the linear span of a set of
  points, taken in the homogenization, exactly when it is in the affine span of that set.
-/

public section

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

end Homogenization
