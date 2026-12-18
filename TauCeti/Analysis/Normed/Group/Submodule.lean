/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Submodules of seminormed groups

A function on the ambient unit sphere restricts to the unit sphere of a submodule by
evaluating it at the corresponding ambient unit vectors.

`Submodule.eNorm_coe` is the extended-norm form of Mathlib's `Submodule.norm_coe`: an element of
a submodule has the same extended norm as its value in the ambient space.

Translating a submodule by a vector of the ambient space is an isometric parametrization of the
resulting affine subspace (`Submodule.isometry_add_coe`), whose image is closed when the submodule
is complete (`Submodule.isClosed_range_add_coe`).

Mathlib's group structure on a closed submodule of a seminormed group comes from
`ClosedSubmodule.seminormedAddCommGroup`, since `ClosedSubmodule` is only an
`AddSubmonoidClass`; `ClosedSubmodule.coe_neg` and `ClosedSubmodule.coe_sub` compute the ambient
value of a negation and a difference.
-/

public section

open Set

namespace Submodule

variable {𝕜 E α : Type*} [Ring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Restrict a function on the ambient unit sphere to the unit sphere of a submodule. -/
def restrictUnitSphere (K : Submodule 𝕜 E) (f : {x : E // ‖x‖ = 1} → α)
    (v : {x : K // ‖x‖ = 1}) : α :=
  f ⟨(v.val : E), (Submodule.norm_coe v.val).trans v.property⟩

/-- Evaluate a restricted unit-sphere function at the corresponding ambient unit vector. -/
@[simp] theorem restrictUnitSphere_apply (K : Submodule 𝕜 E) (f : {x : E // ‖x‖ = 1} → α)
    (v : {x : K // ‖x‖ = 1}) :
    K.restrictUnitSphere f v = f ⟨(v.val : E), (Submodule.norm_coe v.val).trans v.property⟩ :=
  (rfl)

/-- The extended norm of an element of a submodule is that of its value in the ambient space;
the extended-norm form of `Submodule.norm_coe`. -/
@[simp ←, norm_cast]
theorem eNorm_coe {s : Submodule 𝕜 E} (x : s) : ‖(x : E)‖ₑ = ‖x‖ₑ :=
  (rfl)

/-- Translating the elements of a submodule by a fixed ambient vector is an isometry. -/
theorem isometry_add_coe (K : Submodule 𝕜 E) (a : E) : Isometry fun v : K ↦ a + (v : E) :=
  (isometry_add_left a).comp isometry_subtypeVal

/-- A translate of a complete submodule of a normed group is closed. -/
theorem isClosed_range_add_coe {F : Type*} [NormedAddCommGroup F] [Module 𝕜 F]
    (K : Submodule 𝕜 F) [CompleteSpace K] (a : F) : IsClosed (range fun v : K ↦ a + (v : F)) :=
  (K.isometry_add_coe a).isClosedEmbedding.isClosed_range

end Submodule

namespace ClosedSubmodule

variable {R M : Type*} [Ring R] [SeminormedAddCommGroup M] [Module R M] {S : ClosedSubmodule R M}

/-- The ambient value of a negation in a closed submodule of a seminormed group. -/
@[simp, norm_cast]
theorem coe_neg (x : S) : ((-x : S) : M) = -(x : M) :=
  (rfl)

/-- The ambient value of a difference in a closed submodule of a seminormed group. -/
@[simp, norm_cast]
theorem coe_sub (x y : S) : ((x - y : S) : M) = (x : M) - y :=
  (rfl)

end ClosedSubmodule
