/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
import TauCeti.Algebra.Homology.ModuleCat.Perfect.Semisimple

/-!
# Perfect objects on the spectrum of a local ring

On the spectrum of a local ring `A`, every open neighbourhood of the closed point is the whole
space, so a perfect object of `D(𝒪_{Spec A})` has a global strictly perfect model, and it is the
derived tilde of a perfect object of `D(A)`
(`AlgebraicGeometry.Scheme.Modules.isPerfect_spec_iff_exists_isPerfect_of_isLocalRing`).
As `M ↦ M~` is fully faithful on derived categories, the derived tilde `M~` of an object `M` of
`D(A)` is perfect exactly when `M` is
(`AlgebraicGeometry.Scheme.Modules.isPerfect_mapDerivedCategory_tilde_obj_iff`).

Over a field `K`, the perfect objects of `D(K)` are those with finite-dimensional total cohomology
(`TauCeti.DerivedDeRham.isPerfect_iff_of_isSemisimpleRing`). So the derived tilde of an object of
`D(K)` is perfect exactly when its total cohomology is finite-dimensional
(`AlgebraicGeometry.Scheme.Modules.isPerfect_mapDerivedCategory_tilde_obj_iff_of_isField`), and
the perfect objects of `D(𝒪_{Spec K})` are the derived tildes of these.

## References

* [The Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM), perfect objects.
-/

public section

open CategoryTheory Limits DerivedCategory

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Coherent

universe w w' u

variable {A : CommRingCat.{u}} [HasDerivedCategory.{w} (Spec A).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- **Perfect objects on the spectrum of a local ring.** On `Spec A` for a local ring `A`, an
object of `D(𝒪_{Spec A})` is perfect exactly when it is the derived tilde of a perfect object of
`D(A)`: every open neighbourhood of the closed point is all of `Spec A`, so a perfect object has
a global strictly perfect model. -/
theorem isPerfect_spec_iff_exists_isPerfect_of_isLocalRing [IsLocalRing A]
    (E : DerivedCategory (Spec A).Modules) :
    isPerfect (Spec A) E ↔ ∃ M : DerivedCategory (ModuleCat.{u} A),
      TauCeti.DerivedDeRham.IsPerfect A M ∧
        Nonempty ((tilde.functor A).mapDerivedCategory.obj M ≅ E) := by
  refine ⟨fun h ↦ ?_, fun ⟨M, hM, ⟨e⟩⟩ ↦
    (isPerfect _).prop_of_iso e (isPerfect_mapDerivedCategory_tilde_obj hM)⟩
  obtain ⟨P, hP, ⟨e⟩⟩ := (isPerfect_iff_exists_isStrictlyPerfect_of_forall_eq_top
    (x := IsLocalRing.closedPoint A) (fun U hU ↦ eq_top_iff.2 fun y _ ↦
      (IsLocalRing.specializes_closedPoint y).mem_open U.isOpen hU) E).1 h
  exact exists_isPerfect_mapDerivedCategory_tilde_obj_iso hP e

/-- On `Spec A` for a local ring `A`, the derived tilde `M~` of an object `M` of `D(A)` is perfect
exactly when `M` is perfect. -/
@[simp]
theorem isPerfect_mapDerivedCategory_tilde_obj_iff [IsLocalRing A]
    (M : DerivedCategory (ModuleCat.{u} A)) :
    isPerfect (Spec A) ((tilde.functor A).mapDerivedCategory.obj M) ↔
      TauCeti.DerivedDeRham.IsPerfect A M := by
  refine ⟨fun h ↦ ?_, isPerfect_mapDerivedCategory_tilde_obj⟩
  obtain ⟨M', hM', ⟨e⟩⟩ := (isPerfect_spec_iff_exists_isPerfect_of_isLocalRing _).1 h
  exact hM'.of_iso ((fullyFaithfulMapDerivedCategoryTildeFunctor A).preimageIso e)

/-- **Perfect objects on the spectrum of a field.** On `Spec K` for a field `K`, the derived tilde
`M~` of an object `M` of `D(K)` is perfect exactly when `M` has finite-dimensional total
cohomology: each cohomology space is finite-dimensional, and only finitely many are nonzero. -/
theorem isPerfect_mapDerivedCategory_tilde_obj_iff_of_isField (hA : IsField A)
    (M : DerivedCategory (ModuleCat.{u} A)) :
    isPerfect (Spec A) ((tilde.functor A).mapDerivedCategory.obj M) ↔
      (∀ n : ℤ, Module.Finite A ((homologyFunctor (ModuleCat.{u} A) n).obj M)) ∧
        {n : ℤ | ¬ IsZero ((homologyFunctor (ModuleCat.{u} A) n).obj M)}.Finite := by
  let := hA.toField
  exact (isPerfect_mapDerivedCategory_tilde_obj_iff M).trans
    (TauCeti.DerivedDeRham.isPerfect_iff_of_isSemisimpleRing M)

end AlgebraicGeometry.Scheme.Modules
