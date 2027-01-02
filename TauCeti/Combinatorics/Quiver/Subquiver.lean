/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Combinatorics.Quiver.Prefunctor
public import Mathlib.Data.Set.Basic

/-!
# Wide subquivers on the original object type

`Quiver.wideSubquiver` reads Mathlib's wide-subquiver structure as an explicitly supplied
quiver on the original objects, with its inclusion prefunctor. This is useful when several
quivers on one object type occur together.
-/

public section

universe u h

namespace Quiver

variable {O : Type u}

/-- A wide subquiver viewed as an explicit quiver structure on the original object type `O`,
avoiding competing global `Quiver` instances on `O`. Exposed and instance-reducible so
hom types compute as subtypes of the ambient hom types. Paths in it are composed of these
restricted arrows. -/
@[instance_reducible, expose]
def wideSubquiver (Q : Quiver.{h} O) (S : @WideSubquiver O Q) : Quiver.{h} O :=
  @WideSubquiver.quiver O Q S

/-- The inclusion prefunctor from a wide subquiver into the ambient quiver. Exposed so
prefunctor object and arrow maps compute in dependent path boundaries. -/
@[expose]
def wideSubquiverIncl (Q : Quiver.{h} O) (S : @WideSubquiver O Q) :
    @Prefunctor O (wideSubquiver Q S) O Q :=
  @Prefunctor.mk O (wideSubquiver Q S) O Q id (fun {_ _} f ↦ f.val)

@[simp]
theorem wideSubquiverIncl_obj (Q : Quiver.{h} O) (S : @WideSubquiver O Q) (a : O) :
    @Prefunctor.obj O (wideSubquiver Q S) O Q (wideSubquiverIncl Q S) a = a := (rfl)

@[simp]
theorem wideSubquiverIncl_map (Q : Quiver.{h} O) (S : @WideSubquiver O Q) {a b : O}
    (f : @Quiver.Hom O (wideSubquiver Q S) a b) :
    @Prefunctor.map O (wideSubquiver Q S) O Q (wideSubquiverIncl Q S) a b f = f.val := (rfl)

end Quiver
