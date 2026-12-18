/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

import TauCeti.CategoryTheory.ObjectProperty.Homology
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Objects of the derived category with homology in a given class

Let `C` be an abelian category and `P` a property of objects of `C`. This file defines the
property `DerivedCategory.homologyIn P` of objects of the derived category `D(C)` whose homology
objects in all degrees satisfy `P`; it is often written `D_P(C)`. For example, for the category of
`𝒪_X`-modules on a scheme `X` and `P` quasi-coherence, this is the derived category `D_QCoh(𝒪_X)`
of complexes with quasi-coherent cohomology sheaves.

When `P` is closed under isomorphisms, contains zero and is closed under kernels, cokernels and
extensions (a weak Serre subcategory), `homologyIn P` is a triangulated subcategory of `D(C)`: it
is stable under shifts, and the long exact homology sequence of a distinguished triangle shows
that it is closed under extensions. If the homology functors preserve colimits of some shape and
`P` is closed under them, then so is `homologyIn P`; this applies to coproducts in a category with
exact coproducts, for instance a Grothendieck abelian category. An object placed in one degree
lies in `homologyIn P` exactly when it satisfies `P`, an object represented by a complex whose
terms satisfy `P` lies in `homologyIn P` when `P` is closed under kernels and cokernels, and the
functor induced by an exact functor sends `homologyIn P` into `homologyIn P'` as soon as the exact
functor sends `P` into `P'`.

The homology of the truncations `τ^{≤ n} K` and `τ^{≥ n + 1} K` of the canonical t-structure of
`D(C)` is that of `K` in the degrees they keep and zero in the others. So, as soon as `P` contains
zero, `homologyIn P` is stable under these truncations, and when it is a triangulated subcategory
the canonical t-structure of `D(C)` induces a t-structure on it.

## Main results

* `DerivedCategory.homologyIn`: the objects of `D(C)` whose homology objects all satisfy `P`.
* `DerivedCategory.homologyIn` is a triangulated subcategory when `P` is a weak Serre subcategory
  (an instance of `CategoryTheory.ObjectProperty.IsTriangulated`).
* `DerivedCategory.homologyIn_singleFunctor_obj_iff`: an object placed in one degree lies in
  `homologyIn P` if and only if it satisfies `P`.
* `DerivedCategory.homologyIn_Q_obj`: a complex whose terms satisfy `P` has homology in `P`, when
  `P` is closed under kernels and cokernels.
* `DerivedCategory.homologyIn_mapDerivedCategory_obj`: exact functors preserve `homologyIn`.
* `DerivedCategory.homologyIn_obj₁_of_distTriang`, `DerivedCategory.homologyIn_obj₃_of_distTriang`:
  in a distinguished triangle `A ⟶ K ⟶ B ⟶ A⟦1⟧` with `A` in degrees `≤ n₀` and `B` in degrees
  `≥ n₀ + 1`, the objects `A` and `B` have homology in `P` when `K` does.
* `DerivedCategory.homologyIn` has an induced t-structure (an instance of
  `CategoryTheory.ObjectProperty.HasInducedTStructure`) when it is a triangulated subcategory.

## References

* The Stacks project, chapter Derived Categories: the triangulated subcategory `D_B(A)` of
  complexes with cohomology in a weak Serre subcategory `B` of an abelian category `A`.
* [Stacks: Section 13.12](https://stacks.math.columbia.edu/tag/05RR), the truncations `τ_{≤ n}`
  and `τ_{≥ n}` and their homology.
-/

public section

open CategoryTheory Limits Pretriangulated ZeroObject

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

namespace DerivedCategory

variable (P : ObjectProperty C)

/-- The objects of the derived category `D(C)` all of whose homology objects satisfy `P`, often
written `D_P(C)`. -/
def homologyIn : ObjectProperty (DerivedCategory C) :=
  fun K ↦ ∀ n : ℤ, P ((homologyFunctor C n).obj K)

variable {P} in
theorem homologyIn_iff (K : DerivedCategory C) :
    homologyIn P K ↔ ∀ n : ℤ, P ((homologyFunctor C n).obj K) :=
  Iff.rfl

instance [P.IsClosedUnderIsomorphisms] : (homologyIn P).IsClosedUnderIsomorphisms where
  of_iso e hK n := P.prop_of_iso ((homologyFunctor C n).mapIso e) (hK n)

instance [P.IsClosedUnderIsomorphisms] : (homologyIn P).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun K hK n ↦
    P.prop_of_iso (((homologyFunctor C 0).shiftIso a n (a + n) rfl).app K).symm (hK (a + n))⟩

instance [P.IsClosedUnderIsomorphisms] [P.ContainsZero] : (homologyIn P).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun n ↦
    P.prop_of_isZero ((homologyFunctor C n).map_isZero (isZero_zero _))⟩

instance [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    [P.IsClosedUnderExtensions] : (homologyIn P).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ n ↦
    P.prop_X₂_of_exact_of_exact_of_exact (HomologySequence.exact₂ T hT n) _ _
      (HomologySequence.exact₁ T hT (n - 1) n) (HomologySequence.exact₃ T hT n (n + 1))
      (h₃ (n - 1)) (h₁ n) (h₃ n) (h₁ (n + 1))

/-- When `P` is a weak Serre subcategory, the objects of `D(C)` with homology in `P` form a
triangulated subcategory. -/
instance [P.IsClosedUnderIsomorphisms] [P.ContainsZero] [P.IsClosedUnderKernels]
    [P.IsClosedUnderCokernels] [P.IsClosedUnderExtensions] : (homologyIn P).IsTriangulated where

/-- If the homology functors preserve colimits of shape `J` and `P` is closed under them, then
`homologyIn P` is closed under colimits of shape `J`. -/
instance {J : Type*} [Category* J] [∀ n, PreservesColimitsOfShape J (homologyFunctor C n)]
    [P.IsClosedUnderColimitsOfShape J] : (homologyIn P).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro _ ⟨h⟩ n
    exact P.prop_of_isColimit (isColimitOfPreserves (homologyFunctor C n) h.isColimit)
      (fun j ↦ h.prop_diag_obj j n)

variable {P} in
/-- An object of `D(C)` represented by a complex whose terms all satisfy `P` has homology in `P`,
when `P` is closed under kernels and cokernels, for instance when `P` is a weak Serre
subcategory. -/
theorem homologyIn_Q_obj [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    {K : CochainComplex C ℤ} (hK : ∀ n, P (K.X n)) :
    homologyIn P (Q.obj K) := fun n ↦
  P.prop_of_iso ((homologyFunctorFactors C n).app K).symm
    (P.prop_homology_of_prop_X_prev_X_next K n (hK _) (hK _) (hK _))

variable {P} in
/-- An object placed in one degree has homology in `P` if and only if it satisfies `P`. -/
@[simp]
theorem homologyIn_singleFunctor_obj_iff [P.IsClosedUnderIsomorphisms] [P.ContainsZero] (A : C)
    (n : ℤ) : homologyIn P ((singleFunctor C n).obj A) ↔ P A := by
  refine ⟨fun h ↦ P.prop_of_iso ((singleFunctorCompHomologyFunctorIso C n).app A) (h n),
    fun h m ↦ ?_⟩
  by_cases hmn : m = n
  · subst hmn
    exact P.prop_of_iso ((singleFunctorCompHomologyFunctorIso C m).app A).symm h
  · -- in the other degrees the homology vanishes
    exact P.prop_of_isZero ((HomologicalComplex.isZero_single_obj_homology _ _ A m hmn).of_iso
      ((homologyFunctor C m).mapIso ((singleFunctorIsoCompQ C n).app A) ≪≫
        (homologyFunctorFactors C m).app _))

/-- The functor on derived categories induced by an exact functor `F` sends objects with homology
in `P` to objects with homology in `P'`, as soon as `F` sends objects satisfying `P` to objects
satisfying `P'`. -/
theorem homologyIn_mapDerivedCategory_obj {D : Type*} [Category* D] [Abelian D]
    [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {P : ObjectProperty C} {P' : ObjectProperty D}
    [P'.IsClosedUnderIsomorphisms] (hF : ∀ A, P A → P' (F.obj A)) {K : DerivedCategory C}
    (hK : homologyIn P K) : homologyIn P' (F.mapDerivedCategory.obj K) := fun n ↦
  P'.prop_of_iso ((F.mapDerivedCategoryCompHomologyFunctorIso n).app K).symm (hF _ (hK n))

section TStructure

variable {P} [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
  (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) (n₀ n₁ : ℤ)

include hT

/-- In a distinguished triangle `A ⟶ K ⟶ B ⟶ A⟦1⟧` of `D(C)` with `A` concentrated in degrees
`≤ n₀` and `B` in degrees `≥ n₀ + 1`, the object `A` has homology in `P` when `K` does: the map
`Hⁱ(A) ⟶ Hⁱ(K)` is an isomorphism for `i ≤ n₀`, and `Hⁱ(A)` vanishes for `i > n₀`. -/
theorem homologyIn_obj₁_of_distTriang (h : n₀ + 1 = n₁) [T.obj₁.IsLE n₀] [T.obj₃.IsGE n₁]
    (hK : homologyIn P T.obj₂) : homologyIn P T.obj₁ := by
  intro i
  by_cases hi : i ≤ n₀
  · -- the neighbouring terms `Hⁱ⁻¹(B)` and `Hⁱ(B)` of the long exact sequence vanish
    have : Mono ((homologyFunctor C i).map T.mor₁) :=
      (HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i).2
        ((T.obj₃.isZero_of_isGE n₁ (i - 1) (by lia)).eq_of_src _ _)
    have : Epi ((homologyFunctor C i).map T.mor₁) :=
      (HomologySequence.epi_homologyMap_mor₁_iff T hT i).2
        ((T.obj₃.isZero_of_isGE n₁ i (by lia)).eq_of_tgt _ _)
    have := isIso_of_mono_of_epi ((homologyFunctor C i).map T.mor₁)
    exact P.prop_of_iso (asIso ((homologyFunctor C i).map T.mor₁)).symm (hK i)
  · exact P.prop_of_isZero (T.obj₁.isZero_of_isLE n₀ i (by lia))

/-- In a distinguished triangle `A ⟶ K ⟶ B ⟶ A⟦1⟧` of `D(C)` with `A` concentrated in degrees
`≤ n₀` and `B` in degrees `≥ n₀ + 1`, the object `B` has homology in `P` when `K` does: the map
`Hⁱ(K) ⟶ Hⁱ(B)` is an isomorphism for `i > n₀`, and `Hⁱ(B)` vanishes for `i ≤ n₀`. -/
theorem homologyIn_obj₃_of_distTriang (h : n₀ + 1 = n₁) [T.obj₁.IsLE n₀] [T.obj₃.IsGE n₁]
    (hK : homologyIn P T.obj₂) : homologyIn P T.obj₃ := by
  intro i
  by_cases hi : n₁ ≤ i
  · -- the neighbouring terms `Hⁱ(A)` and `Hⁱ⁺¹(A)` of the long exact sequence vanish
    have : Mono ((homologyFunctor C i).map T.mor₂) :=
      (HomologySequence.mono_homologyMap_mor₂_iff T hT i).2
        ((T.obj₁.isZero_of_isLE n₀ i (by lia)).eq_of_src _ _)
    have : Epi ((homologyFunctor C i).map T.mor₂) :=
      (HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1)).2
        ((T.obj₁.isZero_of_isLE n₀ (i + 1) (by lia)).eq_of_tgt _ _)
    have := isIso_of_mono_of_epi ((homologyFunctor C i).map T.mor₂)
    exact P.prop_of_iso (asIso ((homologyFunctor C i).map T.mor₂)) (hK i)
  · exact P.prop_of_isZero (T.obj₃.isZero_of_isGE n₁ i (by lia))

omit hT [P.ContainsZero]

variable (P) in
/-- When the objects of `D(C)` with homology in `P` form a triangulated subcategory, for instance
when `P` is a weak Serre subcategory, they are stable under the truncations of the canonical
t-structure of `D(C)`, which therefore induces a t-structure on `homologyIn P`. -/
instance hasInducedTStructure_homologyIn [(homologyIn P).IsTriangulated] :
    (homologyIn P).HasInducedTStructure TStructure.t where
  exists_triangle_zero_one K hK := by
    -- `P` contains the homology objects of a zero object of `homologyIn P`
    have : P.ContainsZero := by
      obtain ⟨Z, hZ, hPZ⟩ := (homologyIn P).exists_prop_of_containsZero
      exact ⟨_, (homologyFunctor C 0).map_isZero hZ, hPZ 0⟩
    obtain ⟨A, B, hA, hB, f, g, h, hT⟩ := TStructure.t.exists_triangle_zero_one K
    have : (Triangle.mk f g h).obj₁.IsLE 0 := ⟨hA⟩
    have : (Triangle.mk f g h).obj₃.IsGE 1 := ⟨hB⟩
    exact ⟨A, B, ⟨hA⟩, ⟨hB⟩, f, g, h, hT,
      (homologyIn P).le_isoClosure _ (homologyIn_obj₁_of_distTriang (Triangle.mk f g h) hT 0 1
        rfl hK),
      (homologyIn P).le_isoClosure _ (homologyIn_obj₃_of_distTriang (Triangle.mk f g h) hT 0 1
        rfl hK)⟩

end TStructure

end DerivedCategory
