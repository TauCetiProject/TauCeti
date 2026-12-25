/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# The Hom complex from a single complex

This file compares the Hom complex from an object concentrated in degree zero with the
degreewise preadditive coyoneda complex. The comparison is adapted from
Paul-Lez/HodgeConjecture, commit `2ead713179628a3c738197d5996f51c8a9c886ac`,
`HodgeConjecture/Mathlib/Algebra/Homology/HomComplexSingle.lean`.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject
open HomologicalComplex
open CochainComplex CochainComplex.HomComplex

universe v u

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The Hom complex from an object in degree zero is the degreewise coyoneda complex.
Its differential is postcomposition with the differential of the target. -/
noncomputable def fromSingleZeroIsoPreadditiveCoyoneda (X : C) (K : CochainComplex C ℤ) :
    HomComplex ((singleFunctor C 0).obj X) K ≅
      ((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex (.up ℤ)).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Cochain.fromSingleEquiv (zero_add n)).toAddCommGrpIso)
    (fun i j _ ↦ by
      apply AddCommGrpCat.hom_ext
      ext z
      obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z i (zero_add i)
      -- `isoOfComponents` hides the two degreewise maps behind bundled Hom-complex morphisms.
      -- Expose their defining equivalences so the cochain differential lemma applies directly.
      change Cochain.fromSingleEquiv (zero_add i) (Cochain.fromSingleMk f (zero_add i)) ≫
          K.d i j =
        Cochain.fromSingleEquiv (zero_add j) (δ i j (Cochain.fromSingleMk f (zero_add i)))
      rw [Cochain.δ_fromSingleMk f (zero_add i) j j (zero_add j)]
      simp only [Cochain.fromSingleEquiv_fromSingleMk])

/-- The comparison evaluates the unique possible nonzero source component of a cochain. -/
@[simp]
lemma fromSingleZeroIsoPreadditiveCoyoneda_hom_f_apply
    (X : C) (K : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain ((singleFunctor C 0).obj X) K n) :
    DFunLike.coe (F := Cochain ((singleFunctor C 0).obj X) K n →+ (X ⟶ K.X n))
      ((fromSingleZeroIsoPreadditiveCoyoneda X K).hom.f n).hom z =
      Cochain.fromSingleEquiv (zero_add n) z := by
  -- `isoOfComponents` defines this component by the displayed `fromSingleEquiv`.
  rfl

/-- The comparison commutes with postcomposition by a morphism of complexes. -/
lemma fromSingleZeroIsoPreadditiveCoyoneda_hom_f_naturality
    (X : C) (K L : CochainComplex C ℤ) (g : K ⟶ L) (n : ℤ)
    (z : Cochain ((singleFunctor C 0).obj X) K n) :
    (((Functor.mapHomologicalComplex
      (preadditiveCoyoneda.obj (Opposite.op X)) (.up ℤ)).map g).f n).hom
        (((fromSingleZeroIsoPreadditiveCoyoneda X K).hom.f n).hom z) =
      ((fromSingleZeroIsoPreadditiveCoyoneda X L).hom.f n).hom
        (z.comp (.ofHom g) (add_zero n)) := by
  -- The degreewise map of `isoOfComponents` is the `fromSingleEquiv` in its definition.
  change Cochain.fromSingleEquiv (zero_add n) z ≫ g.f n =
    Cochain.fromSingleEquiv (zero_add n) (z.comp (.ofHom g) (add_zero n))
  have h := Cochain.fromSingleMk_postcomp
    (Cochain.fromSingleEquiv (zero_add n) z) (zero_add n) g
  simpa using (congrArg (Cochain.fromSingleEquiv (zero_add n)) h)

/-- The inverse comparison forms a cochain supported on the degree-zero source term. -/
@[simp]
lemma fromSingleZeroIsoPreadditiveCoyoneda_inv_f_apply
    (X : C) (K : CochainComplex C ℤ) (n : ℤ) (f : X ⟶ K.X n) :
    DFunLike.coe (F := (X ⟶ K.X n) →+ Cochain ((singleFunctor C 0).obj X) K n)
      ((fromSingleZeroIsoPreadditiveCoyoneda X K).inv.f n).hom f =
      Cochain.fromSingleMk f (zero_add n) := by
  -- `isoOfComponents` defines the inverse component by the inverse equivalence.
  change (Cochain.fromSingleEquiv (zero_add n)).symm f = _
  exact Cochain.fromSingleEquiv_symm_apply (h := zero_add n) f

end CochainComplex.HomComplex
