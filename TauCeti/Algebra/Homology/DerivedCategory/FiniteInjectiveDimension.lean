/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Objects of finite injective dimension in the derived category

An object `K` of the derived category `D(C)` of an abelian category `C` has *finite injective
dimension* when it is represented by a bounded complex of injective objects: a cochain complex
`I` concentrated in degrees `[a, b]` with every `I.X n` injective, and an isomorphism
`Q.obj I ≅ K` in `D(C)` (Stacks, Definition 15.69.1 (0A5Q), for module categories).

This is the first condition in the definition of a dualizing complex over a Noetherian ring. The
property is invariant under isomorphism (`DerivedCategory.HasFiniteInjectiveDimension.of_iso`)
and under shifts (`DerivedCategory.hasFiniteInjectiveDimension_shift_iff`), as recorded by the
`ObjectProperty.IsClosedUnderIsomorphisms` and `ObjectProperty.IsStableUnderShift` instances,
and an injective object placed in a single degree has finite injective dimension
(`DerivedCategory.hasFiniteInjectiveDimension_singleFunctor_obj`). The defining condition is
unfolded by `DerivedCategory.hasFiniteInjectiveDimension_def`.

## References

* [Stacks Project, Definition 15.69.1 (0A5Q)](https://stacks.math.columbia.edu/tag/0A5Q).
-/

public section

open CategoryTheory Limits

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object `K` of the derived category has *finite injective dimension* if it is isomorphic to
the image of a bounded complex of injective objects: a cochain complex `I`, strictly concentrated
in degrees `[a, b]` for some integers `a` and `b`, with every `I.X n` injective. -/
def HasFiniteInjectiveDimension (K : DerivedCategory C) : Prop :=
  ∃ (I : CochainComplex C ℤ) (a b : ℤ), I.IsStrictlyGE a ∧ I.IsStrictlyLE b ∧
    (∀ n, Injective (I.X n)) ∧ Nonempty (Q.obj I ≅ K)

/-- Unfolding `DerivedCategory.HasFiniteInjectiveDimension`: `K` is isomorphic to the image of a
cochain complex strictly concentrated in degrees `[a, b]` whose terms are all injective. -/
theorem hasFiniteInjectiveDimension_def (K : DerivedCategory C) :
    K.HasFiniteInjectiveDimension ↔ ∃ (I : CochainComplex C ℤ) (a b : ℤ), I.IsStrictlyGE a ∧
      I.IsStrictlyLE b ∧ (∀ n, Injective (I.X n)) ∧ Nonempty (Q.obj I ≅ K) :=
  Iff.rfl

/-- Finite injective dimension is invariant under isomorphism in the derived category. -/
theorem HasFiniteInjectiveDimension.of_iso {K L : DerivedCategory C}
    (hK : K.HasFiniteInjectiveDimension) (e : K ≅ L) : L.HasFiniteInjectiveDimension := by
  obtain ⟨I, a, b, ha, hb, hI, ⟨e'⟩⟩ := hK
  exact ⟨I, a, b, ha, hb, hI, ⟨e' ≪≫ e⟩⟩

/-- A shift of an object of finite injective dimension has finite injective dimension: shifting
a bounded complex of injectives gives a bounded complex of injectives. -/
theorem HasFiniteInjectiveDimension.shift {K : DerivedCategory C}
    (hK : K.HasFiniteInjectiveDimension) (n : ℤ) : (K⟦n⟧).HasFiniteInjectiveDimension := by
  obtain ⟨I, a, b, ha, hb, hI, ⟨e⟩⟩ := hK
  exact ⟨I⟦n⟧, a - n, b - n, I.isStrictlyGE_shift a n _ (by lia),
    I.isStrictlyLE_shift b n _ (by lia),
    fun m ↦ Injective.of_iso (I.shiftFunctorObjXIso n m _ rfl).symm (hI _),
    ⟨(Q.commShiftIso n).app I ≪≫ (shiftFunctor _ n).mapIso e⟩⟩

instance : ObjectProperty.IsClosedUnderIsomorphisms
    (HasFiniteInjectiveDimension (C := C)) where
  of_iso e h := h.of_iso e

instance : ObjectProperty.IsStableUnderShift (HasFiniteInjectiveDimension (C := C)) ℤ where
  isStableUnderShiftBy n := ⟨fun _ h ↦ h.shift n⟩

/-- An object of the derived category has finite injective dimension exactly when any one of
its shifts does. -/
@[simp]
theorem hasFiniteInjectiveDimension_shift_iff (K : DerivedCategory C) (n : ℤ) :
    (K⟦n⟧).HasFiniteInjectiveDimension ↔ K.HasFiniteInjectiveDimension :=
  ObjectProperty.prop_shift_iff_of_isStableUnderShift HasFiniteInjectiveDimension K n

/-- An injective object placed in a single degree has finite injective dimension. -/
theorem hasFiniteInjectiveDimension_singleFunctor_obj (X : C) [Injective X] (n : ℤ) :
    ((singleFunctor C n).obj X).HasFiniteInjectiveDimension := by
  refine ⟨(CochainComplex.singleFunctor C n).obj X, n, n, inferInstance, inferInstance,
    fun m ↦ ?_, ⟨((singleFunctorIsoCompQ C n).app X).symm⟩⟩
  by_cases hm : m = n
  · subst hm
    exact Injective.of_iso (HomologicalComplex.singleObjXSelf _ m X).symm inferInstance
  · exact (HomologicalComplex.isZero_single_obj_X _ n X m hm).injective

end DerivedCategory
