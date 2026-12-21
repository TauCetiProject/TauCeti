/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Cohomology and single-source models of Hom complexes

Mathlib's cohomology-class equivalence identifies exactness of a Hom complex with the
subsingleton condition on its cohomology classes, so that exactness in degree `0` makes every
morphism null-homotopic (`TauCeti.nonempty_homotopy_zero_of_exactAt_homComplex`). No abelian
hypothesis on the category is needed. The single-source comparison identifies Hom from an
object in degree zero with the degreewise preadditive coyoneda complex. This is adapted from
Paul-Lez/HodgeConjecture, commit 2ead713179628a3c738197d5996f51c8a9c886ac,
HodgeConjecture/Mathlib/Algebra/Homology/HomComplexSingle.lean.

In an `R`-linear category, Mathlib's identification of cohomology classes of degree `n` with
morphisms `K ⟶ L⟦n⟧` in the homotopy category is `R`-linear
(`CochainComplex.HomComplex.CohomologyClass.homLinearEquiv`).
-/

public section

open CategoryTheory Limits CochainComplex CochainComplex.HomComplex

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L : CochainComplex C ℤ}

/-- A Hom complex is exact in degree `n` precisely when its degree-`n` cohomology classes
form a subsingleton. -/
theorem exactAt_homComplex_iff_subsingleton_cohomologyClass (n : ℤ) :
    (HomComplex K L).ExactAt n ↔ Subsingleton (CohomologyClass K L n) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology,
    AddCommGrpCat.isZero_iff_subsingleton,
    (homologyAddEquiv K L n).toEquiv.subsingleton_congr]

/-- If the Hom complex from `K` to `L` is exact in degree `0`, then every morphism `K ⟶ L` is
null-homotopic. -/
theorem nonempty_homotopy_zero_of_exactAt_homComplex (h : (HomComplex K L).ExactAt 0)
    (f : K ⟶ L) : Nonempty (Homotopy f 0) := by
  have := (exactAt_homComplex_iff_subsingleton_cohomologyClass 0).1 h
  have hz : CohomologyClass.mk (Cocycle.ofHom f) = 0 := Subsingleton.elim _ _
  rw [CohomologyClass.mk_eq_zero_iff,
    mem_coboundaries_iff (Cocycle.ofHom f) (-1) (by simp)] at hz
  obtain ⟨α, hα⟩ := hz
  exact ⟨(Cochain.equivHomotopy f 0).symm ⟨α, by simpa using hα.symm⟩⟩

end TauCeti

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable (R : Type*) [Ring R] [Linear R C] (K L : CochainComplex C ℤ) (n : ℤ)

/-- Cohomology classes of degree `n` of the Hom complex from `K` to `L` are the morphisms
`K ⟶ L⟦n⟧` in the homotopy category, as `R`-modules. This is the `R`-linear form of Mathlib's
`CochainComplex.HomComplex.CohomologyClass.homAddEquiv`. -/
noncomputable def homLinearEquiv :
    CohomologyClass K L n ≃ₗ[R]
      ((HomotopyCategory.quotient C _).obj K ⟶ (HomotopyCategory.quotient C _).obj (L⟦n⟧)) :=
  { homAddEquiv (K := K) (L := L) (n := n) with
    map_smul' r x := by
      induction x using CohomologyClass.rec with | mk x => ?_
      simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, AddEquiv.coe_toEquiv,
        homAddEquiv_apply, ← mk_smul, toHom_mk, RingHom.id_apply,
        Cocycle.equivHomShift_symm_smul, Functor.map_smul] }

@[simp]
lemma homLinearEquiv_mk (x : Cocycle K L n) :
    homLinearEquiv R K L n (mk x) =
      (HomotopyCategory.quotient C _).map (Cocycle.equivHomShift.symm x) :=
  toHom_mk x

end CochainComplex.HomComplex.CohomologyClass


universe u v

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasZeroObject C]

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
      -- These are the native morphism-group differential and the Hom-complex differential.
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
  rfl

/-- The inverse comparison forms a cochain supported on the degree-zero source term. -/
@[simp]
lemma fromSingleZeroIsoPreadditiveCoyoneda_inv_f_apply
    (X : C) (K : CochainComplex C ℤ) (n : ℤ) (f : X ⟶ K.X n) :
    DFunLike.coe (F := (X ⟶ K.X n) →+ Cochain ((singleFunctor C 0).obj X) K n)
      ((fromSingleZeroIsoPreadditiveCoyoneda X K).inv.f n).hom f =
      Cochain.fromSingleMk f (zero_add n) := by
  rfl

end CochainComplex.HomComplex
