/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.QConstruction.KGroup

/-!
# Examples of K-groups of exact categories

From `K₁` on, the K-groups of an exact category are commutative, being homotopy groups in degree
at least two. A conflation-exact endofunctor isomorphic to the identity acts as the identity on
the K-groups. Every module over the zero ring is zero, so in the abelian category of such modules
the zero object is terminal in the Q-construction, and all K-groups vanish.
-/

open CategoryTheory Limits

namespace TauCeti.ExactStructure

noncomputable example {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (E : ExactStructure C) (n : ℕ) : CommGroup (E.KGroup (n + 1)) :=
  inferInstance

example {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    (E : ExactStructure C) {F : C ⥤ C} [F.Additive] (hF : E.IsConflationExact E F) (e : F ≅ 𝟭 C)
    (n : ℕ) : KGroup.map hF n = MonoidHom.id (E.KGroup n) :=
  (KGroup.map_eq_of_iso hF IsConflationExact.id e n).trans (KGroup.map_id E n)

example (n : ℕ) : Subsingleton ((ExactStructure.abelian (ModuleCat.{0} PUnit.{1})).KGroup n) :=
  (ExactStructure.abelian (ModuleCat.{0} PUnit.{1})).subsingleton_kGroup
    (fun M => haveI := Module.subsingleton PUnit M; ModuleCat.isZero_of_subsingleton M) n

end TauCeti.ExactStructure
