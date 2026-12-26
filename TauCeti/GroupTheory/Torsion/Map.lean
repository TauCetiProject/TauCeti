/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion

/-!
# Functoriality of the torsion subgroup

A homomorphism `f : G →* H` of commutative groups sends elements of finite order to elements of
finite order (`CommGroup.le_comap_torsion`), so it restricts to a homomorphism between the torsion
subgroups. This file records that restriction and its functoriality.

## Main definitions

* `MonoidHom.torsionMap`: the homomorphism `CommGroup.torsion G →* CommGroup.torsion H` induced by
  `f : G →* H`.

## Main results

* `MonoidHom.torsionMap_id`, `MonoidHom.torsionMap_comp`: functoriality.
* `MonoidHom.torsionMap_injective`: injective homomorphisms induce injective maps.
-/

public section

namespace MonoidHom

variable {G H K : Type*} [CommGroup G] [CommGroup H] [CommGroup K]

/-- The homomorphism between torsion subgroups induced by a homomorphism of commutative groups. -/
@[to_additive /-- The homomorphism between torsion subgroups induced by a homomorphism of additive
commutative groups. -/]
def torsionMap (f : G →* H) : CommGroup.torsion G →* CommGroup.torsion H :=
  (f.subgroupComap (CommGroup.torsion H)).comp (Subgroup.inclusion (CommGroup.le_comap_torsion f))

/-- The induced map on torsion subgroups is the restriction of the homomorphism. -/
@[to_additive (attr := simp) /-- The induced map on torsion subgroups is the restriction of the
homomorphism. -/]
theorem coe_torsionMap (f : G →* H) (x : CommGroup.torsion G) : (f.torsionMap x : H) = f x :=
  (rfl)

/-- The identity induces the identity on torsion subgroups. -/
@[to_additive (attr := simp) /-- The identity induces the identity on torsion subgroups. -/]
theorem torsionMap_id : (MonoidHom.id G).torsionMap = MonoidHom.id (CommGroup.torsion G) := by
  ext x
  simp

/-- The map induced by a composite is the composite of the induced maps. -/
@[to_additive /-- The map induced by a composite is the composite of the induced maps. -/]
theorem torsionMap_comp (g : H →* K) (f : G →* H) :
    (g.comp f).torsionMap = g.torsionMap.comp f.torsionMap := by
  ext x
  simp

/-- An injective homomorphism is injective on torsion subgroups. -/
@[to_additive /-- An injective homomorphism is injective on torsion subgroups. -/]
theorem torsionMap_injective {f : G →* H} (hf : Function.Injective f) :
    Function.Injective f.torsionMap := fun x y h ↦
  Subtype.ext (hf (by simpa using congrArg Subtype.val h))

end MonoidHom
