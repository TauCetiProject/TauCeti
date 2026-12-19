/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Homology.ModuleCat.Exact
import TauCeti.Algebra.Homology.Semisimple

/-!
# Perfect complexes over a semisimple ring

The cohomology of a perfect object of the derived category of left `A`-modules is nonzero in only
finitely many degrees (`TauCeti.DerivedDeRham.IsPerfect.finite_setOf_not_isZero_homology`), and,
over a left noetherian ring, finitely generated in each degree
(`TauCeti.DerivedDeRham.IsPerfect.moduleFinite_homology`): a bounded complex of finitely generated
modules has these properties, and its cohomology is that of the derived object.

Over a semisimple ring, for instance a field or a division ring, these two properties
characterize the perfect objects (`TauCeti.DerivedDeRham.isPerfect_iff_of_isSemisimpleRing`).
Every complex of semisimple modules is quasi-isomorphic to its complex of cohomology modules with
zero differentials (`HomologicalComplex.toHomologyComplex`), and every module over a semisimple
ring is projective. So over a field the perfect objects are those with finite-dimensional total
cohomology.

## References

* [Stacks Project, Tag 0657](https://stacks.math.columbia.edu/tag/0657), for the definition of
  perfect complexes.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w v u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{v} A)]

namespace IsPerfect

/-- The cohomology of a perfect object of the derived category is nonzero in only finitely many
degrees. -/
theorem finite_setOf_not_isZero_homology {M : DerivedCategory (ModuleCat.{v} A)}
    (hM : IsPerfect A M) :
    {n : ℤ | ¬ IsZero ((homologyFunctor (ModuleCat.{v} A) n).obj M)}.Finite := by
  obtain ⟨P, a, b, _, _, -, -, ⟨e⟩⟩ := (DerivedCategory.isPerfect_iff M).1 hM
  refine (Set.finite_Icc a b).subset fun n hn ↦ ?_
  have hP : ¬ IsZero (P.homology n) := fun h ↦ hn <|
    h.of_iso (((homologyFunctor _ n).mapIso e).symm ≪≫ (homologyFunctorFactors _ n).app P)
  by_contra h
  rcases (not_and_or.1 h) with h | h
  · exact hP (P.isZero_of_isGE a n (by lia))
  · exact hP (P.isZero_of_isLE b n (by lia))

/-- Over a left noetherian ring, the cohomology modules of a perfect object of the derived category
are finitely generated: they are subquotients of the terms of a bounded complex of finitely
generated modules. -/
theorem moduleFinite_homology [IsNoetherianRing A] {M : DerivedCategory (ModuleCat.{v} A)}
    (hM : IsPerfect A M) (n : ℤ) :
    Module.Finite A ((homologyFunctor (ModuleCat.{v} A) n).obj M) := by
  obtain ⟨P, -, -, -, -, hfin, -, ⟨e⟩⟩ := (DerivedCategory.isPerfect_iff M).1 hM
  have := hfin n
  let e' : P.homology n ≅ (homologyFunctor (ModuleCat.{v} A) n).obj M :=
    ((homologyFunctorFactors _ n).app P).symm ≪≫ (homologyFunctor _ n).mapIso e
  exact Module.Finite.equiv e'.toLinearEquiv

end IsPerfect

/-- **Perfect objects over a semisimple ring.** Over a semisimple ring `A`, for instance a field, an
object of the derived category of left `A`-modules is perfect exactly when its cohomology modules
are finitely generated and nonzero in only finitely many degrees. -/
theorem isPerfect_iff_of_isSemisimpleRing [IsSemisimpleRing A]
    (M : DerivedCategory (ModuleCat.{v} A)) :
    IsPerfect A M ↔ (∀ n : ℤ, Module.Finite A ((homologyFunctor (ModuleCat.{v} A) n).obj M)) ∧
      {n : ℤ | ¬ IsZero ((homologyFunctor (ModuleCat.{v} A) n).obj M)}.Finite := by
  refine ⟨fun hM ↦ ⟨hM.moduleFinite_homology, hM.finite_setOf_not_isZero_homology⟩,
    fun ⟨hfin, hfinite⟩ ↦ ?_⟩
  let K := Q.objPreimage M
  -- the cohomology of the complex `K` representing `M` is that of `M`
  let e (n : ℤ) : K.homology n ≅ (homologyFunctor (ModuleCat.{v} A) n).obj M :=
    ((homologyFunctorFactors _ n).app K).symm ≪≫
      (homologyFunctor _ n).mapIso (Q.objObjPreimageIso M)
  have : QuasiIso K.toHomologyComplex := ⟨fun n ↦ by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    infer_instance⟩
  have hX (n : ℤ) : Module.Finite A (K.homologyComplex.X n) :=
    Module.Finite.equiv (e n).symm.toLinearEquiv
  have hP (n : ℤ) : Module.Projective A (K.homologyComplex.X n) :=
    Module.projective_of_isSemisimpleRing A _
  have := (isIso_Q_map_iff_quasiIso _ K.toHomologyComplex).2 inferInstance
  refine (CochainComplex.isPerfect_Q_obj _ ?_).of_iso
    ((asIso (Q.map K.toHomologyComplex)).symm ≪≫ Q.objObjPreimageIso M)
  refine (CochainComplex.bounded_iff_exists_finset_isZero_X _ _).2
    ⟨hfinite.toFinset, fun n hn ↦ ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hn
  exact hn.of_iso (e n)

end TauCeti.DerivedDeRham
