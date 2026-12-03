/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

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
lies in `homologyIn P` exactly when it satisfies `P`, and the functor induced by an exact functor
sends `homologyIn P` into `homologyIn P'` as soon as the exact functor sends `P` into `P'`.

For the canonical t-structure on `D(C)`, any isomorphism-closed `ObjectProperty C` (containing
zero when all degrees are included) passes from `H^i(X)` to `H^i(τ_{≤ n} X)` and `H^i(τ_{≥ n} X)`,
yielding an amplitude induction principle for bounded objects with cohomology in `Q`.

## Main results

* `DerivedCategory.homologyIn`: the objects of `D(C)` whose homology objects all satisfy `P`.
* `DerivedCategory.homologyIn` is a triangulated subcategory when `P` is a weak Serre subcategory
  (an instance of `CategoryTheory.ObjectProperty.IsTriangulated`).
* `DerivedCategory.homologyIn_singleFunctor_obj_iff`: an object placed in one degree lies in
  `homologyIn P` if and only if it satisfies `P`.
* `DerivedCategory.homologyIn_mapDerivedCategory_obj`: exact functors preserve `homologyIn`.
* `DerivedCategory.prop_homology_truncLE_obj`, `DerivedCategory.prop_homology_truncGE_obj`, and
  `DerivedCategory.induction_of_isGE_of_isLE_of_prop_homology`: stability of cohomology object
  properties under canonical truncations and the resulting amplitude induction principle.

## References

* The Stacks project, chapter Derived Categories: the triangulated subcategory `D_B(A)` of
  complexes with cohomology in a weak Serre subcategory `B` of an abelian category `A`.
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

section ObjectProperty

/-- If `Q : ObjectProperty C` is closed under isomorphisms and holds for `H^i(X)` with `i ≤ n`,
then `Q` holds for `H^i(τ_{≤ n} X)`. -/
lemma prop_homology_truncLE_obj_of_le (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms]
    (X : DerivedCategory C) {n i : ℤ} (hi : i ≤ n) (hX : Q ((homologyFunctor C i).obj X)) :
    Q ((homologyFunctor C i).obj ((TStructure.t.truncLE n).obj X)) := by
  have := isIso_homologyFunctor_map_truncLEι_app X hi
  exact Q.prop_of_iso
    (asIso ((homologyFunctor C i).map ((TStructure.t.truncLEι n).app X))).symm hX

/-- If `Q : ObjectProperty C` is closed under isomorphisms and contains zero, and `Q` holds for
`H^i(X)`, then `Q` holds for `H^i(τ_{≤ n} X)`. -/
lemma prop_homology_truncLE_obj (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms]
    [Q.ContainsZero] (X : DerivedCategory C) (n i : ℤ) (hX : Q ((homologyFunctor C i).obj X)) :
    Q ((homologyFunctor C i).obj ((TStructure.t.truncLE n).obj X)) := by
  by_cases hi : i ≤ n
  · exact prop_homology_truncLE_obj_of_le Q X hi hX
  · exact Q.prop_of_isZero (isZero_of_isLE ((TStructure.t.truncLE n).obj X) n i (by omega))

/-- If `Q : ObjectProperty C` is closed under isomorphisms and holds for `H^i(X)` with `n ≤ i`,
then `Q` holds for `H^i(τ_{≥ n} X)`. -/
lemma prop_homology_truncGE_obj_of_le (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms]
    (X : DerivedCategory C) {n i : ℤ} (hi : n ≤ i) (hX : Q ((homologyFunctor C i).obj X)) :
    Q ((homologyFunctor C i).obj ((TStructure.t.truncGE n).obj X)) := by
  have := isIso_homologyFunctor_map_truncGEπ_app X hi
  exact Q.prop_of_isIso ((homologyFunctor C i).map ((TStructure.t.truncGEπ n).app X)) hX

/-- If `Q : ObjectProperty C` is closed under isomorphisms and contains zero, and `Q` holds for
`H^i(X)`, then `Q` holds for `H^i(τ_{≥ n} X)`. -/
lemma prop_homology_truncGE_obj (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms]
    [Q.ContainsZero] (X : DerivedCategory C) (n i : ℤ) (hX : Q ((homologyFunctor C i).obj X)) :
    Q ((homologyFunctor C i).obj ((TStructure.t.truncGE n).obj X)) := by
  by_cases hi : n ≤ i
  · exact prop_homology_truncGE_obj_of_le Q X hi hX
  · exact Q.prop_of_isZero (isZero_of_isGE ((TStructure.t.truncGE n).obj X) n i (by omega))

/-- Amplitude induction for bounded objects in `DerivedCategory C` with cohomology in an
isomorphism-closed property `Q : ObjectProperty C`: to prove `P X` for every `X` concentrated in
`[a, b]` with `Q (H^i(X))` for `a ≤ i ≤ b`, it suffices to prove `P` for single-degree objects with
`H^n(X)` in `Q`, for zero objects, and across the truncation step `(τ_{≤ b₀} X, τ_{≥ b₁} X)` with
`b₀ + 1 = b₁`. -/
theorem induction_of_isGE_of_isLE_of_prop_homology (Q : ObjectProperty C)
    [Q.IsClosedUnderIsomorphisms] (P : DerivedCategory C → Prop)
    (hsingle : ∀ (X : DerivedCategory C) (n : ℤ) [X.IsGE n] [X.IsLE n],
      Q ((homologyFunctor C n).obj X) → P X)
    (hzero : ∀ X, IsZero X → P X)
    (htri : ∀ (X : DerivedCategory C) (b₀ b₁ : ℤ), b₀ + 1 = b₁ →
      P ((TStructure.t.truncLE b₀).obj X) → P ((TStructure.t.truncGE b₁).obj X) → P X)
    (X : DerivedCategory C) (a b : ℤ) [X.IsGE a] [X.IsLE b]
    (hX : ∀ i, a ≤ i → i ≤ b → Q ((homologyFunctor C i).obj X)) :
    P X := by
  suffices h : ∀ (k : ℕ) (X : DerivedCategory C) (a b : ℤ), b - a ≤ k → [X.IsGE a] → [X.IsLE b] →
      (∀ i, a ≤ i → i ≤ b → Q ((homologyFunctor C i).obj X)) → P X from
    h (b - a).toNat X a b (by omega) hX
  intro k
  induction k with
  | zero =>
    intro X a b hk _ _ hX
    by_cases hab : a = b
    · subst hab
      exact hsingle X a (hX a le_rfl le_rfl)
    · exact hzero X (TStructure.t.isZero X b a (by omega))
  | succ k ih =>
    intro X a b hk _ _ hX
    by_cases hk' : b - a ≤ k
    · exact ih X a b hk' hX
    · refine htri X (b - 1) b (by omega) ?_ ?_
      · exact ih _ a (b - 1) (by omega) fun i hia hib ↦
          prop_homology_truncLE_obj_of_le Q X hib (hX i hia (by omega))
      · exact ih _ b b (by omega) fun i hib₁ hib₂ ↦
          prop_homology_truncGE_obj_of_le Q X hib₁ (hX i (by omega) hib₂)

end ObjectProperty

end DerivedCategory
