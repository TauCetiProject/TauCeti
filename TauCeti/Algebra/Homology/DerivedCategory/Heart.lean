/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Shift

/-!
# The heart of the canonical t-structure on the derived category

Let `C` be an abelian category. For the canonical t-structure `DerivedCategory.TStructure.t` on
the derived category `D(C)`, the heart consists of the objects with cohomology concentrated in
degree `0`, and the functor `singleFunctor C 0 : C ⥤ D(C)` identifies `C` with it
([BBD][bbd-1982], 1.3.6, Exemple). Under this identification, the `t`-cohomology functors
`H^n_t : D(C) ⥤ heart` of the canonical t-structure (`TStructure.homologyZero` and its shifts)
become the usual cohomology functors `homologyFunctor C n : D(C) ⥤ C`.

This is the comparison which lets results about the cohomology functors of an abstract
t-structure (long exact sequences, detection of bounds) specialise to ordinary cohomology of
complexes.

Through `DerivedCategory.instHeartT`, the results proved for an arbitrary heart `H` of a
t-structure apply to `C` itself; for instance `TStructure.shortExact_iff_exists_distTriang` says
that short exact sequences of `C` are the distinguished triangles of `D(C)` with vertices placed in
degree `0`.

## Main definitions and results

* `DerivedCategory.instHeartT`: `C` is a heart of the canonical t-structure, with inclusion
  `singleFunctor C 0`.
* `DerivedCategory.heartEquivalence`: the equivalence `C ≌ t.heart.FullSubcategory`, whose
  inverse is `H⁰` restricted to the heart.
* `DerivedCategory.homologyFunctorZeroCompHeartEquivalenceFunctorIso`: `H⁰ X`, placed in the
  heart, is the zeroth `t`-cohomology `t.homologyZero.obj X`, naturally in `X`.
* `DerivedCategory.homologyFunctorCompHeartEquivalenceFunctorIso` and
  `DerivedCategory.homologyZeroShiftCompHeartEquivalenceInverseIso`: the same in every degree
  `n`, comparing `homologyFunctor C n` with the heart-valued cohomology `t.homologyZero.shift n`.

## References

* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], 1.3.6
-/

public section

open CategoryTheory Limits Triangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open TStructure

/-- An object of `C` placed in degree `0` lies in the heart of the canonical t-structure. -/
lemma singleFunctor_obj_mem_heart (A : C) : t.heart ((singleFunctor C 0).obj A) :=
  (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩

/-- An object of `D(C)` lies in the heart of the canonical t-structure exactly when it is
isomorphic to an object of `C` placed in degree `0`. -/
lemma mem_heart_iff_exists_iso_singleFunctor_obj (X : DerivedCategory C) :
    t.heart X ↔ ∃ A : C, Nonempty (X ≅ (singleFunctor C 0).obj A) := by
  refine ⟨fun hX ↦ ?_, fun ⟨A, ⟨e⟩⟩ ↦ t.heart.prop_of_iso e.symm (singleFunctor_obj_mem_heart A)⟩
  obtain ⟨_, _⟩ := (t.mem_heart_iff X).1 hX
  exact X.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0

/-- The abelian category `C` is a heart of the canonical t-structure on `D(C)`, with inclusion
`singleFunctor C 0` ([BBD][bbd-1982], 1.3.6, Exemple). -/
noncomputable instance instHeartT : (t : TStructure (DerivedCategory C)).Heart C where
  ι := singleFunctor C 0
  essImage_eq_heart := by
    ext X
    rw [mem_heart_iff_exists_iso_singleFunctor_obj]
    exact ⟨fun ⟨A, ⟨e⟩⟩ ↦ ⟨A, ⟨e.symm⟩⟩, fun ⟨A, ⟨e⟩⟩ ↦ ⟨A, ⟨e.symm⟩⟩⟩

@[simp]
lemma ιHeart_eq_singleFunctor : t.ιHeart (H := C) = singleFunctor C 0 := rfl

/-- The heart of the canonical t-structure on `D(C)` is equivalent to `C`
([BBD][bbd-1982], 1.3.6, Exemple). The functor places an object in degree `0`; the inverse takes
`H⁰` of an object of the heart, and the counit identifies an object `Y` of the heart with `H⁰(Y)`
placed in degree `0` (`isoSingleFunctorHomology`). -/
@[expose, simps! functor inverse unitIso_hom_app unitIso_inv_app counitIso_hom_app_hom
  counitIso_inv_app_hom]
noncomputable def heartEquivalence :
    C ≌ (t : TStructure (DerivedCategory C)).heart.FullSubcategory :=
  CategoryTheory.Equivalence.mk (t.heart.lift (singleFunctor C 0) singleFunctor_obj_mem_heart)
    (t.heart.ι ⋙ homologyFunctor C 0) (singleFunctorCompHomologyFunctorIso C 0).symm
    (NatIso.ofComponents
      (fun Y ↦
        have := ((t.mem_heart_iff Y.obj).1 Y.property).1
        have := ((t.mem_heart_iff Y.obj).1 Y.property).2
        t.heart.isoMk (isoSingleFunctorHomology Y.obj 0).symm)
      fun {Y Y'} f ↦ by
        obtain ⟨_, _⟩ := (t.mem_heart_iff Y.obj).1 Y.property
        obtain ⟨_, _⟩ := (t.mem_heart_iff Y'.obj).1 Y'.property
        ext
        simp only [Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.lift_map,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
          ObjectProperty.isoMk_hom, Iso.symm_hom, Functor.id_map]
        rw [Iso.comp_inv_eq, Category.assoc, isoSingleFunctorHomology_hom_naturality f.hom,
          Iso.inv_hom_id_assoc])

/-- The cohomology `H⁰ X`, placed in the heart, is the zeroth `t`-cohomology of `X` for the
canonical t-structure. Its underlying isomorphism is the inverse of
`truncGETruncLTIsoSingleFunctor` between `τ_{≥0} τ_{<0+1} X` and `H⁰ X` placed in degree `0`,
followed by Mathlib's `truncGELEIsoTruncGELT` from `τ_{≥0} τ_{<0+1} X` to `τ_{≥0} τ_{≤0} X`
(`homologyFunctorZeroCompHeartEquivalenceFunctorIso_hom_app_hom`). -/
noncomputable def homologyFunctorZeroCompHeartEquivalenceFunctorIso :
    homologyFunctor C 0 ⋙ (heartEquivalence (C := C)).functor ≅ t.homologyZero :=
  let e : homologyFunctor C 0 ⋙ singleFunctor C 0 ≅ t.homologyZero ⋙ t.heart.ι :=
    (truncGETruncLTIsoHomologyFunctorCompSingleFunctor 0).symm ≪≫
      (t.truncGELEIsoTruncGELT 0 0 (0 + 1) rfl).symm ≪≫ t.homologyZeroCompHeartιIso.symm
  NatIso.ofComponents (fun X ↦ t.heart.isoMk (e.app X)) fun f ↦ by
    ext
    exact e.hom.naturality f

@[simp]
lemma homologyFunctorZeroCompHeartEquivalenceFunctorIso_hom_app_hom (X : DerivedCategory C) :
    (homologyFunctorZeroCompHeartEquivalenceFunctorIso.hom.app X).hom =
      (truncGETruncLTIsoSingleFunctor X 0).inv ≫
        (t.truncGELEIsoTruncGELT 0 0 (0 + 1) rfl).inv.app X ≫
          t.homologyZeroCompHeartιIso.inv.app X := by
  -- The source of each component is `((homologyFunctor C 0 ⋙ heartEquivalence.functor).obj X).obj`,
  -- which is `(singleFunctor C 0).obj ((homologyFunctor C 0).obj X)` only after unfolding
  -- `heartEquivalence`. The simp lemmas for `ObjectProperty.isoMk` and `Iso.trans` cannot match
  -- across this definitional unfolding. So we rewrite the first factor as a component of the
  -- (unexposed) bundled isomorphism, after which the two sides agree by `rfl`.
  rw [← truncGETruncLTIsoHomologyFunctorCompSingleFunctor_inv_app]
  rfl

/-- For the canonical t-structure, the heart-valued `t`-cohomology in degree `n` corresponds to
the cohomology functor `homologyFunctor C n` under `heartEquivalence`. -/
noncomputable def homologyFunctorCompHeartEquivalenceFunctorIso (n : ℤ) :
    homologyFunctor C n ⋙ (heartEquivalence (C := C)).functor ≅ t.homologyZero.shift n :=
  Functor.isoWhiskerRight ((homologyFunctor C 0).isoShift n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ homologyFunctorZeroCompHeartEquivalenceFunctorIso ≪≫
    t.homologyZero.isoShift n

@[simp]
lemma homologyFunctorCompHeartEquivalenceFunctorIso_hom_app (n : ℤ) (X : DerivedCategory C) :
    (homologyFunctorCompHeartEquivalenceFunctorIso n).hom.app X =
      heartEquivalence.functor.map (((homologyFunctor C 0).isoShift n).inv.app X) ≫
        homologyFunctorZeroCompHeartEquivalenceFunctorIso.hom.app (X⟦n⟧) ≫
          (t.homologyZero.isoShift n).hom.app X := by
  simp [homologyFunctorCompHeartEquivalenceFunctorIso]

@[simp]
lemma homologyFunctorCompHeartEquivalenceFunctorIso_inv_app (n : ℤ) (X : DerivedCategory C) :
    (homologyFunctorCompHeartEquivalenceFunctorIso n).inv.app X =
      (t.homologyZero.isoShift n).inv.app X ≫
        homologyFunctorZeroCompHeartEquivalenceFunctorIso.inv.app (X⟦n⟧) ≫
          heartEquivalence.functor.map (((homologyFunctor C 0).isoShift n).hom.app X) := by
  simp [homologyFunctorCompHeartEquivalenceFunctorIso]

/-- For the canonical t-structure, `H⁰` of the `t`-cohomology object in degree `n` is the
cohomology in degree `n`. -/
noncomputable def homologyZeroShiftCompHeartEquivalenceInverseIso (n : ℤ) :
    t.homologyZero.shift n ⋙ (heartEquivalence (C := C)).inverse ≅ homologyFunctor C n :=
  Iso.compInverseIso (homologyFunctorCompHeartEquivalenceFunctorIso n).symm

@[simp]
lemma homologyZeroShiftCompHeartEquivalenceInverseIso_hom_app (n : ℤ) (X : DerivedCategory C) :
    (homologyZeroShiftCompHeartEquivalenceInverseIso n).hom.app X =
      heartEquivalence.inverse.map ((homologyFunctorCompHeartEquivalenceFunctorIso n).inv.app X) ≫
        heartEquivalence.unitIso.inv.app ((homologyFunctor C n).obj X) := by
  simp only [homologyZeroShiftCompHeartEquivalenceInverseIso, Iso.compInverseIso_hom_app,
    Iso.symm_hom]

end DerivedCategory
