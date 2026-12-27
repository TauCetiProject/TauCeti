/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.DeligneMumford
public import TauCeti.AlgebraicGeometry.Stack.Inertia

/-!
# Checks for algebraic and Deligne-Mumford stacks

* An étale morphism of schemes is an étale atlas exactly when it is surjective.
* Algebraic spaces, schemes and their 2-fibre products over an algebraic stack are Deligne-Mumford
  stacks.
* The fibre product of a Deligne-Mumford stack with an algebraic space over a scheme is a
  Deligne-Mumford stack, for instance the base change of a Deligne-Mumford stack over a scheme `S`
  to a scheme over `S`.
* The inertia of an algebraic stack is an algebraic stack, and that of a Deligne-Mumford stack is a
  Deligne-Mumford stack.
-/

public section

open CategoryTheory
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.AlgebraicGeometry.DeligneMumfordExample

open _root_.AlgebraicGeometry StackInGroupoids

/-- An étale morphism of schemes induces an étale atlas exactly when it is surjective. -/
example {U V : Scheme.{u}} (j : U ⟶ V) [Etale j] :
    EtaleAtlas (X := (ofScheme V).toSchPseudofunctor) (U := U)
      (ofSheafMap (Scheme.fppfTopology.yoneda.map j)) ↔ Surjective j :=
  (etaleAtlas_ofSheafMap_yoneda_map_iff j).trans (and_iff_right inferInstance)

/-- For schemes `U` and `V` over an algebraic stack `X`, the 2-fibre product `U ×_X V` is a
Deligne-Mumford stack. -/
example {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) {U V : Scheme.{u}}
    (a : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (b : (ofScheme V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    IsDeligneMumford (twoFiberProduct (X := ofScheme U) (Y := ofScheme V) a b) :=
  (IsDeligneMumford.ofScheme U).twoFiberProduct (.ofScheme V) hX.diagonal a b

/-- The base change of a Deligne-Mumford stack over a scheme `S` to a scheme over `S` is a
Deligne-Mumford stack. -/
example {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) {S T : Scheme.{u}}
    (f : X.toSchPseudofunctor ⟶ (ofScheme S).toSchPseudofunctor)
    (t : (ofScheme T).toSchPseudofunctor ⟶ (ofScheme S).toSchPseudofunctor) :
    IsDeligneMumford (twoFiberProduct (Y := ofScheme T) (Z := ofScheme S) f t) :=
  hX.twoFiberProduct (.ofScheme T) (IsDeligneMumford.ofScheme S).diagonal f t

/-- The inertia of an algebraic stack is an algebraic stack: it is representable by algebraic spaces
over it. -/
example {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) : IsAlgebraicStack (inertia X) :=
  hX.of_isRepresentableBySpaces (inertia.representable X hX.diagonal)

/-- The inertia of a Deligne-Mumford stack is a Deligne-Mumford stack. -/
example {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) : IsDeligneMumford (inertia X) :=
  hX.of_isRepresentableBySpaces (inertia.representable X hX.diagonal)

end TauCeti.AlgebraicGeometry.DeligneMumfordExample
