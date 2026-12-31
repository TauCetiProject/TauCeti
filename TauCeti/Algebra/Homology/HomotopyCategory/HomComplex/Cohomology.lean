/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Cohomology of Hom complexes

Mathlib's cohomology-class equivalence identifies exactness of a Hom complex with the
subsingleton condition on its cohomology classes, so that exactness in degree `0` makes every
morphism null-homotopic (`TauCeti.nonempty_homotopy_zero_of_exactAt_homComplex`). No abelian
hypothesis on the category is needed.

Mathlib's identification of the homology of the Hom complex with cohomology classes sends the class
of a cycle to the class of the corresponding cocycle
(`CochainComplex.HomComplex.homologyAddEquiv_homologyπ`).

Under an additive functor, the chain map `K ⟶ L⟦n⟧` of a cocycle is carried to the chain map of the
image cocycle, up to the commutation of the functor with the shift
(`CochainComplex.HomComplex.Cocycle.equivHomShift_symm_mk_map`). In degree `0`, the chain map of
the cocycle of a morphism `φ` is `φ` followed by the identification `L ≅ L⟦0⟧`
(`CochainComplex.HomComplex.Cocycle.equivHomShift_symm_ofHom`).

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

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {K L : CochainComplex C ℤ} {n : ℤ}

/-- Under Mathlib's identification `CochainComplex.HomComplex.homologyAddEquiv`, the homology class
of a cycle of the Hom complex is the cohomology class of the corresponding cocycle. -/
lemma homologyAddEquiv_homologyπ (z : (HomComplex K L).cycles n) (x : Cocycle K L n)
    (hx : ((HomComplex K L).iCycles n).hom z = (x : Cochain K L n)) :
    homologyAddEquiv K L n (((HomComplex K L).homologyπ n).hom z) = CohomologyClass.mk x := by
  let h := leftHomologyData K L n
  have hz : h.cyclesIso.hom.hom z = x :=
    Cocycle.ext (congr(($(h.cyclesIso_hom_comp_i)).hom z).trans hx)
  -- `homologyAddEquiv` is the isomorphism of the left homology data `h`, whose projection is
  -- `CohomologyClass.mk`.
  exact congr(($(h.homologyπ_comp_homologyIso_hom)).hom z).trans (congrArg _ hz)

/-- The image under an additive functor `Φ` of a cocycle `x : K ⟶ L` of degree `n` corresponds to
the image of the chain map `K ⟶ L⟦n⟧` of `x`, followed by the commutation of `Φ` with the shift. -/
lemma Cocycle.equivHomShift_symm_mk_map {D : Type*} [Category D] [Preadditive D] (Φ : C ⥤ D)
    [Φ.Additive] (x : Cocycle K L n) :
    Cocycle.equivHomShift.symm (Cocycle.mk ((x : Cochain K L n).map Φ) (n + 1) rfl (by simp)) =
      (Φ.mapHomologicalComplex _).map (Cocycle.equivHomShift.symm x) ≫
        (Φ.mapCochainComplexShiftIso n).hom.app L := by
  ext p
  simp [Cocycle.equivHomShift_symm_apply,
    Cochain.rightShift_v _ _ _ (zero_add n) p p (add_zero p) (p + n) rfl]

/-- The chain map `K ⟶ L⟦0⟧` of the degree-zero cocycle of a morphism `φ : K ⟶ L` is `φ` followed
by the identification of `L` with its shift by `0`. -/
lemma Cocycle.equivHomShift_symm_ofHom (φ : K ⟶ L) :
    Cocycle.equivHomShift.symm (Cocycle.ofHom φ) =
      φ ≫ (shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app L := by
  ext p : 1
  rw [Cocycle.equivHomShift_symm_apply, Cocycle.homOf_f, Cocycle.rightShift_coe,
    Cochain.rightShift_v _ 0 0 (zero_add 0) p p (add_zero p) p (add_zero p),
    HomologicalComplex.comp_f, CochainComplex.shiftFunctorZero_inv_app_f]
  simp [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq]

end CochainComplex.HomComplex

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
