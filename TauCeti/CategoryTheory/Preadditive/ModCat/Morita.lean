/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Basic
import Mathlib.Algebra.Category.Grp.Biproducts
import TauCeti.CategoryTheory.Idempotents.AdditiveFunctor
import TauCeti.CategoryTheory.Idempotents.Karoubi

/-!
# Module categories and finitely generated projectives

Restriction of modules along the Yoneda embedding into finitely generated projectives is
an equivalence. Finitely generated projectives are obtained by
adjoining finite biproducts and splitting idempotents, and both completions leave the category
of additive functors to abelian groups invariant. The equivalence works in any module-value
universe, regardless of the size of the original category.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §1, pp. 10–12 and §3, p. 18.
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), proof of Theorem 5.6, p. 110.
-/

public section

open CategoryTheory Idempotents Limits

namespace TauCeti.ModCat

universe w v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Restriction along Yoneda is an equivalence on contravariant additive functors to a
preadditive category with finite biproducts and split idempotents. -/
instance (E : Type*) [Category* E] [Preadditive E] [HasFiniteBiproducts E]
    [IsIdempotentComplete E] : ((projYoneda C).op.additiveWhiskeringLeft E).IsEquivalence := by
  let F := (karoubiMatEquivProj C).functor
  let J := Mat_.embedding C ⋙ toKaroubi (Mat_ C) ⋙ F
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have : (J.op.additiveWhiskeringLeft E).IsEquivalence := by
    -- The opposite of a composite of functors is pointwise the composite of their opposites.
    change Functor.IsEquivalence
      (((Mat_.embedding C).op ⋙ (toKaroubi (Mat_ C)).op ⋙ F.op).additiveWhiskeringLeft E)
    rw [Functor.additiveWhiskeringLeft_comp, Functor.additiveWhiskeringLeft_comp]
    infer_instance
  exact Functor.isEquivalence_of_iso
    (NatIso.additiveWhiskeringLeft (E := E)
      (NatIso.op (embeddingCompKaroubiMatEquivProjIso C)).symm)

/-- Restriction of modules along `projYoneda C` is an equivalence in every value universe. -/
noncomputable def modCatProjEquiv : ModCat.{w} (proj C).FullSubcategory ≌ ModCat.{w} C :=
  ((projYoneda C).op.additiveWhiskeringLeft AddCommGrpCat.{w}).asEquivalence

/-- The forward functor of the equivalence is precomposition with the opposite of Yoneda. -/
@[simp]
theorem modCatProjEquiv_functor :
    (modCatProjEquiv.{w} C).functor = (projYoneda C).op.additiveWhiskeringLeft AddCommGrpCat.{w} :=
  (rfl)

end TauCeti.ModCat
