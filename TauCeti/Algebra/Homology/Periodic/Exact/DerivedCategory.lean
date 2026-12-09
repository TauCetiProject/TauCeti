/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Periodic.Exact.Acyclic
public import TauCeti.Algebra.Homology.Periodic.Triangulated
public import Mathlib.CategoryTheory.Localization.Triangulated
public import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

/-!
# The periodic derived category of an exact category

Let `E` be an exact structure on an additive category `C` and `n` a natural number. An object of
the periodic homotopy category `K_n(C)` is **exact-acyclic** when it is isomorphic to the homotopy
class of an exact-acyclic `n`-periodic complex (`TauCeti.ExactStructure.periodicAcyclic`). By
Neeman's lemma for periodic complexes (`TauCeti.ExactStructure.periodicAcyclic_homotopyCofiber`)
and since exact-acyclic complexes are stable under shifts, these objects form a triangulated
subcategory of `K_n(C)` (`TauCeti.ExactStructure.periodicHomotopyAcyclic`).

The **periodic derived category** `D_n(E)` is the Verdier quotient of `K_n(C)` by this
subcategory (`TauCeti.ExactStructure.PeriodicDerivedCategory`). It carries Mathlib's
triangulated structure on the localization, and the localization functor is a triangle functor.
As for complexes indexed by the integers, the subcategory consists of all objects of `K_n(C)`
isomorphic to the class of an exact-acyclic complex, not only those classes. A map of periodic
complexes whose mapping cone is exact-acyclic becomes an isomorphism in `D_n(E)`
(`TauCeti.ExactStructure.PeriodicDerivedCategory.isIso_Q_map_of_periodicAcyclic`).

For the integer-graded analogue see `TauCeti.ExactStructure.homotopyAcyclic` and
`TauCeti.ExactStructure.BoundedDerivedCategory`; for an abelian category and its homology see
`TauCeti.PeriodicComplex.DerivedCategory`.

## Main definitions

* `TauCeti.ExactStructure.periodicHomotopyAcyclic`: the exact-acyclic objects of `K_n(C)`, a
  triangulated subcategory.
* `TauCeti.ExactStructure.PeriodicDerivedCategory`: the Verdier quotient `D_n(E)`.
* `TauCeti.ExactStructure.PeriodicDerivedCategory.Qh`,
  `TauCeti.ExactStructure.PeriodicDerivedCategory.Q`: the localization functors from `K_n(C)`
  and from periodic complexes.

## References

* B. Keller, *Chain complexes and stable categories*, Manuscripta Mathematica **67** (1990),
  379–417, Sections 1–4.
* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Section 10.
* T. Stai, *The triangulated hull of periodic complexes*, Mathematical Research Letters **25**
  (2018), 199–236, Sections 3.1–3.4.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex

universe v u

namespace TauCeti

namespace ExactStructure

open PeriodicComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C) (n : ℕ)

/-- The objects of the periodic homotopy category `K_n(C)` isomorphic to the class of an
exact-acyclic periodic complex. -/
def periodicHomotopyAcyclic : ObjectProperty (HomotopyCategory C (ComplexShape.up (ZMod n))) :=
  fun X ↦ ∃ K : CochainComplex C (ZMod n), E.periodicAcyclic n K ∧
    Nonempty (X ≅ (HomotopyCategory.quotient C (ComplexShape.up (ZMod n))).obj K)

/-- An object of `K_n(C)` is exact-acyclic exactly when it is isomorphic to the class of an
exact-acyclic periodic complex. -/
theorem periodicHomotopyAcyclic_iff (X : HomotopyCategory C (ComplexShape.up (ZMod n))) :
    E.periodicHomotopyAcyclic n X ↔ ∃ K : CochainComplex C (ZMod n), E.periodicAcyclic n K ∧
      Nonempty (X ≅ (HomotopyCategory.quotient C (ComplexShape.up (ZMod n))).obj K) :=
  Iff.rfl

variable {E n} in
/-- The class of an exact-acyclic periodic complex is exact-acyclic in `K_n(C)`. -/
theorem periodicHomotopyAcyclic_quotient_obj {K : CochainComplex C (ZMod n)}
    (hK : E.periodicAcyclic n K) :
    E.periodicHomotopyAcyclic n ((HomotopyCategory.quotient C (ComplexShape.up (ZMod n))).obj K) :=
  ⟨K, hK, ⟨Iso.refl _⟩⟩

instance : (E.periodicHomotopyAcyclic n).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨K, hK, ⟨e'⟩⟩ ↦ ⟨K, hK, ⟨e.symm ≪≫ e'⟩⟩

instance : (E.periodicHomotopyAcyclic n).ContainsZero where
  exists_zero := ⟨(HomotopyCategory.quotient C (ComplexShape.up (ZMod n))).obj
      HomologicalComplex.zero, Functor.map_isZero _ HomologicalComplex.isZero_zero,
    periodicHomotopyAcyclic_quotient_obj
      ((E.periodicAcyclic n).prop_of_isZero HomologicalComplex.isZero_zero)⟩

instance : (E.periodicHomotopyAcyclic n).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun _ ⟨K, hK, ⟨e⟩⟩ ↦ ⟨K⟦a⟧, (E.periodicAcyclic n).le_shift a K hK,
    ⟨(shiftFunctor _ a).mapIso e ≪≫
      ((HomotopyCategory.quotient C (ComplexShape.up (ZMod n))).commShiftIso a).symm.app K⟩⟩⟩

instance : (E.periodicHomotopyAcyclic n).IsTriangulatedClosed₃ where
  ext₃' T hT := fun ⟨K₁, h₁, ⟨e₁⟩⟩ ⟨K₂, h₂, ⟨e₂⟩⟩ ↦ by
    obtain ⟨f, hf⟩ := (HomotopyCategory.quotient C (ComplexShape.up (ZMod n))).map_surjective
      (e₁.inv ≫ T.mor₁ ≫ e₂.hom)
    refine ObjectProperty.le_isoClosure _ _ ⟨homotopyCofiber f,
      E.periodicAcyclic_homotopyCofiber f h₁ h₂,
      ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T _ hT (mappingCone_mem_distTriang f) e₁ e₂ ?_)⟩⟩
    rw [mappingConeTriangle_mor₁, hf]
    simp

/-- The exact-acyclic objects form a triangulated subcategory of `K_n(C)`. -/
instance : (E.periodicHomotopyAcyclic n).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

variable {E n} in
/-- **A map of periodic complexes with exact-acyclic mapping cone is inverted in `D_n(E)`**: its
class in `K_n(C)` lies in `E.periodicHomotopyAcyclic.trW`. -/
theorem periodicHomotopyAcyclic_trW_quotient_map {K L : CochainComplex C (ZMod n)} (f : K ⟶ L)
    (hf : E.periodicAcyclic n (homotopyCofiber f)) :
    (E.periodicHomotopyAcyclic n).trW
      ((HomotopyCategory.quotient C (ComplexShape.up (ZMod n))).map f) :=
  ((E.periodicHomotopyAcyclic n).trW_iff_of_distinguished _ (mappingCone_mem_distTriang f)).2
    (periodicHomotopyAcyclic_quotient_obj hf)

/-- The **periodic derived category** `D_n(E)` of an exact category: the Verdier quotient of the
periodic homotopy category `K_n(C)` by its exact-acyclic objects. -/
abbrev PeriodicDerivedCategory :=
  (E.periodicHomotopyAcyclic n).trW.Localization

namespace PeriodicDerivedCategory

/-- The Verdier quotient functor `K_n(C) ⥤ D_n(E)`. -/
noncomputable def Qh :
    HomotopyCategory C (ComplexShape.up (ZMod n)) ⥤ E.PeriodicDerivedCategory n :=
  (E.periodicHomotopyAcyclic n).trW.Q

instance : (Qh E n).IsLocalization (E.periodicHomotopyAcyclic n).trW := by
  dsimp only [Qh]
  infer_instance

noncomputable instance : Preadditive (E.PeriodicDerivedCategory n) :=
  Localization.preadditive (Qh E n) (E.periodicHomotopyAcyclic n).trW

instance : (Qh E n).Additive :=
  Localization.functor_additive (Qh E n) (E.periodicHomotopyAcyclic n).trW

noncomputable instance : HasZeroObject (E.PeriodicDerivedCategory n) :=
  (Qh E n).hasZeroObject_of_additive

noncomputable instance : HasShift (E.PeriodicDerivedCategory n) ℤ :=
  HasShift.localized (Qh E n) (E.periodicHomotopyAcyclic n).trW ℤ

noncomputable instance : (Qh E n).CommShift ℤ :=
  Functor.CommShift.localized (Qh E n) (E.periodicHomotopyAcyclic n).trW ℤ

instance (k : ℤ) : (shiftFunctor (E.PeriodicDerivedCategory n) k).Additive := by
  rw [Localization.functor_additive_iff (Qh E n) (E.periodicHomotopyAcyclic n).trW]
  exact Functor.additive_of_iso ((Qh E n).commShiftIso k)

noncomputable instance : Pretriangulated (E.PeriodicDerivedCategory n) :=
  Triangulated.Localization.pretriangulated (Qh E n) (E.periodicHomotopyAcyclic n).trW

instance : (Qh E n).IsTriangulated :=
  Triangulated.Localization.isTriangulated_functor (Qh E n) (E.periodicHomotopyAcyclic n).trW

instance : IsTriangulated (E.PeriodicDerivedCategory n) :=
  Triangulated.Localization.isTriangulated (Qh E n) (E.periodicHomotopyAcyclic n).trW

/-- Passage from periodic complexes to `D_n(E)`, through the homotopy category. -/
noncomputable def Q : CochainComplex C (ZMod n) ⥤ E.PeriodicDerivedCategory n :=
  HomotopyCategory.quotient C (ComplexShape.up (ZMod n)) ⋙ Qh E n

/-- The functor from periodic complexes factors through homotopy classes. -/
theorem quotient_comp_Qh :
    HomotopyCategory.quotient C (ComplexShape.up (ZMod n)) ⋙ Qh E n = Q E n :=
  (rfl)

instance : (Q E n).Additive := by
  dsimp only [Q]
  infer_instance

variable {E n}

/-- An exact-acyclic object of `K_n(C)` becomes zero in `D_n(E)`. -/
theorem isZero_Qh_obj {X : HomotopyCategory C (ComplexShape.up (ZMod n))}
    (hX : E.periodicHomotopyAcyclic n X) : IsZero ((Qh E n).obj X) :=
  ObjectProperty.TrWLocalization.isZero_obj _ _ hX

/-- An exact-acyclic periodic complex becomes zero in `D_n(E)`. -/
theorem isZero_Q_obj {K : CochainComplex C (ZMod n)} (hK : E.periodicAcyclic n K) :
    IsZero ((Q E n).obj K) :=
  isZero_Qh_obj (periodicHomotopyAcyclic_quotient_obj hK)

/-- A map of periodic complexes whose mapping cone is exact-acyclic becomes an isomorphism in
`D_n(E)`. -/
theorem isIso_Q_map_of_periodicAcyclic {K L : CochainComplex C (ZMod n)} (f : K ⟶ L)
    (hf : E.periodicAcyclic n (homotopyCofiber f)) : IsIso ((Q E n).map f) :=
  Localization.inverts (Qh E n) (E.periodicHomotopyAcyclic n).trW _
    (periodicHomotopyAcyclic_trW_quotient_map f hf)

end PeriodicDerivedCategory

end ExactStructure

end TauCeti
