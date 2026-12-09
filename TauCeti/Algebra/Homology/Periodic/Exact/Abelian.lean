/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Periodic.Exact.DerivedCategory
public import TauCeti.Algebra.Homology.Periodic.Derived

/-!
# The periodic derived category of an abelian category as an exact category

Let `A` be an abelian category with its canonical exact structure, whose conflations are the
short exact sequences. A periodic complex is exact-acyclic for this structure exactly when it is
acyclic, that is, has zero homology in every residue class
(`TauCeti.ExactStructure.abelian_periodicAcyclic_iff`). Hence the exact-acyclic objects of the
periodic homotopy category `K_n(A)` are its acyclic objects
(`TauCeti.ExactStructure.abelian_periodicHomotopyAcyclic_eq`), and the periodic derived category
of the exact category `A`, `TauCeti.ExactStructure.PeriodicDerivedCategory`, is equivalent to the
periodic derived category of the abelian category `A`, `TauCeti.PeriodicComplex.DerivedCategory`,
by a triangle functor commuting with the localization functors from `K_n(A)`
(`TauCeti.ExactStructure.PeriodicDerivedCategory.toDerivedCategory`).

## References

* B. Keller, *Chain complexes and stable categories*, Manuscripta Mathematica **67** (1990),
  379–417, Sections 1–4.
* T. Stai, *The triangulated hull of periodic complexes*, Mathematical Research Letters **25**
  (2018), 199–236, Sections 3.1–3.4.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace TauCeti

namespace ExactStructure

open PeriodicComplex

variable (A : Type u) [Category.{v} A] [Abelian A] {n : ℕ}

/-- **For the canonical exact structure on an abelian category, a periodic complex is
exact-acyclic exactly when it is acyclic**, that is, has zero homology in every residue class. -/
theorem abelian_periodicAcyclic_iff (K : CochainComplex A (ZMod n)) :
    (abelian A).periodicAcyclic n K ↔ K.Acyclic := by
  rw [periodicAcyclic_iff_acyclic_unfoldFunctor_obj, abelian_acyclic_iff,
    unfoldFunctor_acyclic_iff]

variable (n)

/-- For the canonical exact structure on an abelian category, the exact-acyclic objects of the
periodic homotopy category are its acyclic objects. -/
theorem abelian_periodicHomotopyAcyclic_eq :
    (abelian A).periodicHomotopyAcyclic n = subcategoryAcyclic A n := by
  ext X
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · obtain ⟨K, hK, ⟨e⟩⟩ := (periodicHomotopyAcyclic_iff _ n X).1 hX
    exact (subcategoryAcyclic A n).prop_of_iso e.symm
      ((quotient_obj_mem_subcategoryAcyclic_iff A n K).2 ((abelian_periodicAcyclic_iff A K).1 hK))
  · -- Every object of the homotopy category is the class of its underlying complex `X.as`.
    exact (periodicHomotopyAcyclic_iff _ n X).2 ⟨X.as, (abelian_periodicAcyclic_iff A X.as).2
      ((quotient_obj_mem_subcategoryAcyclic_iff A n X.as).1 hX), ⟨Iso.refl _⟩⟩

namespace PeriodicDerivedCategory

/-- The comparison from the periodic derived category of the exact category `A` to the periodic
derived category of the abelian category `A`, induced by the identity of `K_n(A)`. It is an
equivalence of triangulated categories. -/
noncomputable def toDerivedCategory :
    (abelian A).PeriodicDerivedCategory n ⥤ PeriodicComplex.DerivedCategory A n :=
  (ObjectProperty.trWLocalizerMorphismOfLE
    (abelian_periodicHomotopyAcyclic_eq A n).le).localizedFunctor
      (Qh (abelian A) n) (PeriodicComplex.DerivedCategory.Qh A n)

/-- The comparison commutes with all integral shifts. -/
noncomputable instance : (toDerivedCategory A n).CommShift ℤ :=
  inferInstanceAs (((ObjectProperty.trWLocalizerMorphismOfLE
    (abelian_periodicHomotopyAcyclic_eq A n).le).localizedFunctor (Qh (abelian A) n)
      (PeriodicComplex.DerivedCategory.Qh A n)).CommShift ℤ)

/-- The comparison is a triangle functor. -/
instance : (toDerivedCategory A n).IsTriangulated :=
  LocalizerMorphism.isTriangulated_localizedFunctor _ (Qh (abelian A) n)
    (PeriodicComplex.DerivedCategory.Qh A n)

/-- The comparison is an equivalence of categories. -/
instance : (toDerivedCategory A n).IsEquivalence := by
  have := ObjectProperty.isLocalizedEquivalence_trWLocalizerMorphismOfLE
    (h := (abelian_periodicHomotopyAcyclic_eq A n).le) (abelian_periodicHomotopyAcyclic_eq A n).ge
  dsimp only [toDerivedCategory]
  infer_instance

/-- The comparison commutes with the localization functors from the periodic homotopy
category. -/
noncomputable def qhCompToDerivedCategoryIso :
    Qh (abelian A) n ⋙ toDerivedCategory A n ≅ PeriodicComplex.DerivedCategory.Qh A n :=
  ObjectProperty.trWLocalizerMorphismOfLEFac (abelian_periodicHomotopyAcyclic_eq A n).le
    (Qh (abelian A) n) (PeriodicComplex.DerivedCategory.Qh A n)

end PeriodicDerivedCategory

end ExactStructure

end TauCeti
