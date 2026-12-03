/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Action
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering

/-!
# Automorphisms of a cover of the empty scheme

A check for the action `a^♮` of an endomorphism of a cover on étale cohomology
(`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction`, GaloisActionOnEtaleCohomology §1.1): for
the empty scheme `Y`, every étale cohomology group of every abelian sheaf on `Y` is zero, so the
action `a^♮` of an endomorphism `a` of a cover `p : Y ⟶ X` is the unique map, both zero and the
identity.

Every object of the small étale site of the empty scheme is covered by the empty sieve, so every
sheaf on it is terminal (`Sheaf.isTerminalOfEqTop`), hence a zero object of the preadditive
category of abelian sheaves, and `Ext` into a zero object vanishes.
-/

public section

open CategoryTheory Limits Abelian AlgebraicGeometry

universe w u

namespace TauCeti.Examples.EtaleCoverEmpty

variable {Y : Scheme.{u}} [IsEmpty Y]
  [HasExt.{w} (Sheaf (Scheme.smallEtaleTopology Y) AddCommGrpCat.{u})]

omit [HasExt.{w} (Sheaf (Scheme.smallEtaleTopology Y) AddCommGrpCat.{u})] in
/-- Every abelian sheaf on the small étale site of the empty scheme is zero. -/
theorem isZero_sheaf (F : Sheaf (Scheme.smallEtaleTopology Y) AddCommGrpCat.{u}) : IsZero F :=
  (IsZero.iff_id_eq_zero F).2
    ((Sheaf.isTerminalOfEqTop (Scheme.smallEtaleTopology_eq_top_of_isEmpty Y) F).hom_ext _ _)

/-- Every étale cohomology group of the empty scheme is zero. -/
theorem subsingleton_H (F : Sheaf (Scheme.smallEtaleTopology Y) AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (Sheaf.H F n) := by
  refine ⟨fun x y ↦ ?_⟩
  have h (z : Sheaf.H F n) : z = 0 := by
    rw [← Ext.comp_mk₀_id z, (isZero_sheaf F).eq_of_src (𝟙 F) 0, Ext.mk₀_zero, Ext.comp_zero]
  rw [h x, h y]

variable {X : Scheme.{u}} (p : Y ⟶ X) (a : Y ⟶ Y) (ha : a ≫ p = p)
  (F : Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ)

/-- For a cover by the empty scheme, `a^♮` is zero. -/
theorem smallEtaleCoverAction_eq_zero : p.smallEtaleCoverAction a ha F n = 0 := by
  have := subsingleton_H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n
  ext x
  exact Subsingleton.elim _ _

/-- For a cover by the empty scheme, `a^♮` is also the identity: on the zero group the zero map
and the identity agree. -/
theorem smallEtaleCoverAction_eq_id : p.smallEtaleCoverAction a ha F n = AddMonoidHom.id _ := by
  have := subsingleton_H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n
  ext x
  exact Subsingleton.elim _ _

end TauCeti.Examples.EtaleCoverEmpty
