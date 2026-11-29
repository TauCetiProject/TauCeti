/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import TauCeti.Algebra.Homology.DerivedCategory.KProjective

/-!
# Examples: K-projective and contractible complexes in the derived category

These examples exercise `TauCeti.Algebra.Homology.DerivedCategory.KProjective`:

* for any K-projective cochain complex `K` in an `A`-linear abelian category over a commutative
  ring `A`, `CochainComplex.IsKProjective.homotopyToDerivedEndEquivQ` provides an `A`-algebra
  equivalence between homotopy endomorphisms of `K` and derived endomorphisms of `Q.obj K`, and
  for any chain-level action `α : H →ₐ[A] End K` the descended action images compare via
  `AlgHom.subalgebraMap` and `CochainComplex.IsKProjective.homotopyToDerivedActionRangeEquivQ`;
* the mapping cone of `𝟙 K` on a single complex `K = ℤ[0]` is nonzero at the chain level
  (`𝟙 (mappingCone (𝟙 K)) ≠ 0`), yet its identity vanishes in both the homotopy category and the
  derived category, illustrating that the chain-to-derived endomorphism map `Q.map` (and hence
  `Q.mapEndAlgHom`) need not be injective, while
  `CochainComplex.IsKProjective.Q_mapEndAlgHom_surjective` separately establishes surjectivity for
  K-projective complexes.
-/

open CategoryTheory Limits DerivedCategory CochainComplex.IsKProjective

universe t' t w v u

example {A : Type u} [CommRing A] {C : Type v} [Category.{w} C] [Abelian C] [Linear A C]
    [HasDerivedCategory.{t} C] (K : CochainComplex C ℤ) [K.IsKProjective] :
    Nonempty (End ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≃ₐ[A] End (Q.obj K)) :=
  ⟨homotopyToDerivedEndEquivQ A K⟩

example {A : Type u} [CommRing A] {C : Type v} [Category.{w} C] [Abelian C] [Linear A C]
    [HasDerivedCategory.{t} C] {H : Type t'} [Semiring H] [Algebra A H]
    (K : CochainComplex C ℤ) [K.IsKProjective] (α : H →ₐ[A] End K) (h : H) :
    Function.Surjective
        (((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapEndAlgHom A K).subalgebraMap
          α.range) ∧
    Function.Surjective ((Q.mapEndAlgHom A K).subalgebraMap α.range) ∧
    homotopyToDerivedActionRangeEquivQ A K α
      ((((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapEndAlgHom A K).comp α).rangeRestrict
        h) =
      ((Q.mapEndAlgHom A K).comp α).rangeRestrict h :=
  ⟨AlgHom.subalgebraMap_surjective α.range _,
    AlgHom.subalgebraMap_surjective α.range _,
    Subtype.ext <| by
      rw [homotopyToDerivedActionRangeEquivQ_coe]
      exact AlgHom.congr_fun (homotopyToDerivedEndEquivQ_comp_quotient_mapEndAlgHom A K) (α h)⟩

attribute [local instance] HasDerivedCategory.standard

example :
    let K := (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)
    let C := CochainComplex.mappingCone (𝟙 K)
    (𝟙 C ≠ 0) ∧
    (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (.up ℤ)).map (𝟙 C) = 0 ∧
    Q.map (𝟙 C) = 0 := by
  intro K C
  have hne : 𝟙 C ≠ 0 := by
    intro h
    have hX0 : IsZero (C.X 0) :=
      (IsZero.iff_id_eq_zero _).mpr (by simpa using congrArg (fun f : C ⟶ C ↦ f.f 0) h)
    have hK0 : IsZero (K.X 0) := ((CochainComplex.mappingCone.isZero_X_iff (𝟙 K) 0).mp hX0).2
    have hZ : IsZero (ModuleCat.of ℤ ℤ) :=
      hK0.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
    have hsub : Subsingleton (ModuleCat.of ℤ ℤ) := ModuleCat.isZero_iff_subsingleton.mp hZ
    exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)
  have hK : (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (.up ℤ)).map (𝟙 C) = 0 := by
    rw [← Functor.map_zero (HomotopyCategory.quotient _ _)]
    exact HomotopyCategory.eq_of_homotopy _ _ (CochainComplex.mappingCone.homotopyToZeroOfId K)
  have hD : Q.map (𝟙 C) = 0 := by
    rw [← cancel_epi ((quotientCompQhIso (ModuleCat.{0} ℤ)).hom.app C),
      ← quotientCompQhIso_hom_naturality, hK]
    simp
  exact ⟨hne, hK, hD⟩
