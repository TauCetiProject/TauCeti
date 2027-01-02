/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.TheoremB
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.Cofibred
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.KGroup
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.HomotopyGroup
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.Topology.Homotopy.MappingPath.Lift

/-!
# Invertible actions do not change the homotopy type

Let `S` be a monoidal groupoid with faithful translations, acting on a category `X`. Suppose that
every object `t` of `S` acts invertibly on the homotopy type of `X`, that is, the functor
`x ↦ t ⊙ₗ x` induces a weak homotopy equivalence of the classifying space `BX` with itself. Then
passing to Quillen's category `S⁻¹X` does not change the homotopy type: for every object `s` of `S`
the functor `x ↦ (s, x)` induces a homotopy equivalence `BX ≃ₕ B(S⁻¹X)`.

The proof applies Quillen's Theorem B to the projection `S⁻¹X ⥤ ⟨S, S⟩`. This functor is cofibred
with fibres `X`, and its pushforward functors are the translations `x ↦ t ⊙ₗ x`, so
`BX → B(S⁻¹X) → B⟨S, S⟩` is a homotopy fibre sequence. As `S` is a groupoid, `⟨S, S⟩` has an initial
object, so `B⟨S, S⟩` is contractible. The first step works for the projection
`⟨S, Y × X⟩ ⥤ ⟨S, Y⟩` of any action on `Y` with free translation automorphisms
(`TauCeti.MonoidalActionCategory.HasFreeTranslationAutomorphisms`).

For `X = S` the conclusion is that the map from `BS` to the K-theory space `K(S) = B(S⁻¹S)` is a
homotopy equivalence. This applies for example if all objects of `S` are invertible for the tensor
product: a Picard groupoid is its own K-theory.

## Main definitions

In both definitions `S` is a monoidal groupoid with faithful translations.

* `TauCeti.MonoidalActionCategory.toLocHomotopyEquiv`: the homotopy equivalence `BX ≃ₕ B(S⁻¹X)`,
  if every functor `x ↦ t ⊙ₗ x` induces a weak homotopy equivalence of `BX` with itself.
* `TauCeti.MonoidalActionCategory.locInclusionHomotopyEquiv`: the homotopy equivalence
  `BS ≃ₕ K(S)`, if every functor `s ↦ t ⊗ s` induces a weak homotopy equivalence of `BS` with
  itself.

## Main results

* `TauCeti.MonoidalActionCategory.isWeakHomotopyEquivalence_toHomotopyFiber_toProd`: the homotopy
  fibre sequence `BX → B⟨S, Y × X⟩ → B⟨S, Y⟩`, if `S` acts on `Y` with free translation
  automorphisms and every functor `x ↦ t ⊙ₗ x` induces a weak homotopy equivalence of `BX` with
  itself.
* `TauCeti.MonoidalActionCategory.isWeakHomotopyEquivalence_mapOfFunctor_toLoc`: the map
  `BX → B(S⁻¹X)` is a weak homotopy equivalence, if `S` is a monoidal groupoid with faithful
  translations and every functor `x ↦ t ⊙ₗ x` induces a weak homotopy equivalence of `BX` with
  itself.
* `TauCeti.MonoidalActionCategory.exists_homotopyEquiv_kTheorySpace_of_isInvertible`: the map
  `BS → K(S)` is a homotopy equivalence if `S` is a monoidal groupoid all of whose objects are
  invertible.

## References

* D. Grayson, *Higher algebraic K-theory II (after Daniel Quillen)*, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Math. 551, Springer, 1976, pp. 217–240.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Exercises 4.5 and 4.6, p. IV.46.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor
open TauCeti.CategoryTheory.classifyingSpace
open TauCeti.CategoryTheory (classifyingSpace)
open scoped ContinuousMap

namespace TauCeti.MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalLeftAction S Y]
  {X : Type u₃} [Category.{v₃} X] [MonoidalLeftAction S X]

/-- If `S` acts on `Y` with free translation automorphisms and every object of `S` acts on `X` by a
functor which induces a weak homotopy equivalence of `BX` with itself, then the pushforward functors
of the projection `⟨S, Y × X⟩ ⥤ ⟨S, Y⟩` induce weak homotopy equivalences of classifying spaces. -/
theorem isWeakHomotopyEquivalence_classifyingSpaceMap_pushforward
    [HasFreeTranslationAutomorphisms S Y]
    (hX : ∀ t : S, (actionLeft X t).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    (K : (prodProj S Y X).Cocleavage) {p q : MonoidalActionCategory S Y} (g : p ⟶ q) :
    (K.pushforward g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
  induction g using hom_induction with | homMk t φ => ?_
  have h := (isWeakHomotopyEquivalence_mapOfFunctor_iff_of_natTrans
    (toProdFiberCompPushforwardIso (X := X) K φ).hom).2 (by
      rw [mapOfFunctor_comp, mapOfFunctor_eq_classifyingSpaceMap (actionLeft X t)]
      exact (isWeakHomotopyEquivalence_mapOfFunctor _).comp (hX t))
  rw [mapOfFunctor_comp, (isWeakHomotopyEquivalence_mapOfFunctor _).precomp_iff,
    mapOfFunctor_eq_classifyingSpaceMap] at h
  exact h

/-- **The homotopy fibre sequence `BX → B⟨S, Y × X⟩ → B⟨S, Y⟩`.** If `S` acts on `Y` with free
translation automorphisms and every object of `S` acts on `X` by a functor which induces a weak
homotopy equivalence of `BX` with itself, then the functor `x ↦ (y, x)` induces a weak homotopy
equivalence from `BX` to the homotopy fibre of the projection over the vertex of `y`. -/
theorem isWeakHomotopyEquivalence_toHomotopyFiber_toProd [HasFreeTranslationAutomorphisms S Y]
    (hX : ∀ t : S, (actionLeft X t).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) (y : Y) :
    (toHomotopyFiber (toProd S X y) (prodProj S Y X)
      (toProd_comp_prodProj y)).IsWeakHomotopyEquivalence :=
  (isWeakHomotopyEquivalence_toHomotopyFiber_iff_of_cocleavage _ (IsPreFibered.cocleavage _)
    (fun _ _ ↦ isWeakHomotopyEquivalence_classifyingSpaceMap_pushforward hX _) _).2
    (isWeakHomotopyEquivalence_mapOfFunctor (toProdFiber S X y))

/-- Let `S` act on `Y` with free translation automorphisms, and let every object of `S` act on `X`
by a functor which induces a weak homotopy equivalence of `BX` with itself. If the classifying space
of `⟨S, Y⟩` is contractible, then `x ↦ (y, x)` induces a weak homotopy equivalence from `BX` to
`B⟨S, Y × X⟩`. -/
theorem isWeakHomotopyEquivalence_mapOfFunctor_toProd [HasFreeTranslationAutomorphisms S Y]
    [ContractibleSpace (classifyingSpace (MonoidalActionCategory S Y))]
    (hX : ∀ t : S, (actionLeft X t).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) (y : Y) :
    (mapOfFunctor (toProd S X y)).IsWeakHomotopyEquivalence := by
  rw [← proj_comp_toHomotopyFiber _ _ (toProd_comp_prodProj y),
    ← MappingPathFiber.projHomotopyEquiv_toFun]
  exact (ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence _).comp
    (isWeakHomotopyEquivalence_toHomotopyFiber_toProd hX y)

section Loc

variable [IsGroupoid S] [∀ s : S, (tensorRight s).Faithful]

/-- **Invertible actions do not change the homotopy type**: let `S` be a monoidal groupoid with
faithful translations. If every object of `S` acts on `X` by a functor which induces a weak homotopy
equivalence of `BX` with itself, then `x ↦ (s, x)` induces a weak homotopy equivalence from `BX` to
`B(S⁻¹X)`. -/
theorem isWeakHomotopyEquivalence_mapOfFunctor_toLoc
    (hX : ∀ t : S, (actionLeft X t).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) (s : S) :
    (mapOfFunctor (toLoc X s)).IsWeakHomotopyEquivalence :=
  have := (isInitialUnit (S := S)).contractibleSpace_classifyingSpace
  isWeakHomotopyEquivalence_mapOfFunctor_toProd hX s

/-- The homotopy equivalence `BX ≃ₕ B(S⁻¹X)` induced by `x ↦ (s, x)`, for a monoidal groupoid `S`
with faithful translations whose objects act on `X` by functors which induce weak homotopy
equivalences of `BX` with itself. -/
noncomputable def toLocHomotopyEquiv
    (hX : ∀ t : S, (actionLeft X t).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) (s : S) :
    classifyingSpace X ≃ₕ classifyingSpace (Loc S X) :=
  have : CWType (classifyingSpace X) := SSet.cwType_toTop _
  have : CWType (classifyingSpace (Loc S X)) := SSet.cwType_toTop _
  (isWeakHomotopyEquivalence_mapOfFunctor_toLoc hX s).homotopyEquiv

/-- The homotopy equivalence `BX ≃ₕ B(S⁻¹X)` is the map induced by `x ↦ (s, x)`. -/
@[simp]
theorem toLocHomotopyEquiv_toFun
    (hX : ∀ t : S, (actionLeft X t).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) (s : S) :
    (toLocHomotopyEquiv hX s).toFun = mapOfFunctor (toLoc X s) :=
  have : CWType (classifyingSpace X) := SSet.cwType_toTop _
  have : CWType (classifyingSpace (Loc S X)) := SSet.cwType_toTop _
  ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun
    (isWeakHomotopyEquivalence_mapOfFunctor_toLoc hX s)

/-- **`BS → K(S)` is a weak homotopy equivalence if `S` acts invertibly on `BS`**: let `S` be a
monoidal groupoid with faithful translations `t ↦ t ⊗ s`. If every functor `s ↦ t ⊗ s` induces a
weak homotopy equivalence of `BS` with itself, then the inclusion `s ↦ (s, 𝟙_ S)` of `S` in `S⁻¹S`
induces a weak homotopy equivalence from the classifying space of `S` to its K-theory space. -/
theorem isWeakHomotopyEquivalence_mapOfFunctor_locInclusion
    (hS : ∀ t : S, (actionLeft S t).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) :
    (mapOfFunctor (locInclusion S)).IsWeakHomotopyEquivalence := by
  -- Up to the coordinate swap, `locInclusion S` is the functor `s ↦ (𝟙_ S, s)`. The components of
  -- `e` are identities, since both functors send `s` to `(s, 𝟙_ S)` by definition.
  let e : toLoc S (𝟙_ S) ⋙ locSwap S ≅ locInclusion S :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
      simp only [Functor.comp_map, toProd_map, locInclusion_map, Iso.refl_hom]
      exact (Category.comp_id _).trans
        ((mapMonoidalActionCategory_map_inclusion_map _ _).trans (Category.id_comp _).symm)
  rw [← isWeakHomotopyEquivalence_mapOfFunctor_iff_of_natTrans e.hom, mapOfFunctor_comp]
  exact (isWeakHomotopyEquivalence_mapOfFunctor _).comp
    (isWeakHomotopyEquivalence_mapOfFunctor_toLoc hS _)

/-- The homotopy equivalence `BS ≃ₕ K(S)` induced by `s ↦ (s, 𝟙_ S)`, for a monoidal groupoid `S`
with faithful translations `t ↦ t ⊗ s` such that every functor `s ↦ t ⊗ s` induces a weak homotopy
equivalence of `BS` with itself. -/
noncomputable def locInclusionHomotopyEquiv
    (hS : ∀ t : S, (actionLeft S t).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) :
    classifyingSpace S ≃ₕ kTheorySpace S :=
  have : CWType (classifyingSpace S) := SSet.cwType_toTop _
  have : CWType (kTheorySpace S) := SSet.cwType_toTop _
  (isWeakHomotopyEquivalence_mapOfFunctor_locInclusion hS).homotopyEquiv

/-- The homotopy equivalence `BS ≃ₕ K(S)` is the map induced by `s ↦ (s, 𝟙_ S)`. -/
@[simp]
theorem locInclusionHomotopyEquiv_toFun
    (hS : ∀ t : S, (actionLeft S t).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) :
    (locInclusionHomotopyEquiv hS).toFun = mapOfFunctor (locInclusion S) :=
  have : CWType (classifyingSpace S) := SSet.cwType_toTop _
  have : CWType (kTheorySpace S) := SSet.cwType_toTop _
  ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun
    (isWeakHomotopyEquivalence_mapOfFunctor_locInclusion hS)

end Loc

variable (X) in
/-- An invertible object of `S` acts on `X` by an equivalence, hence by a weak homotopy equivalence
on `BX`. So the results above apply to a monoidal groupoid `S` all of whose objects are invertible:
in that case the translations of `S` are also faithful. -/
theorem isWeakHomotopyEquivalence_classifyingSpaceMap_actionLeft (t : S) [IsInvertible t] :
    (actionLeft X t).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
  obtain ⟨t', ⟨e⟩, ⟨e'⟩⟩ := IsInvertible.exists_tensorIso t
  have : (actionLeft X t).IsEquivalence := (actionLeftEquivOfIso X e' e).isEquivalence_functor
  exact (actionLeft X t).isWeakHomotopyEquivalence_classifyingSpaceMap

/-- **For a Picard groupoid `S`, the map `BS → K(S)` is a homotopy equivalence**: if all objects of
the monoidal groupoid `S` are invertible, then `s ↦ (s, 𝟙_ S)` induces a homotopy equivalence from
the classifying space of `S` to its K-theory space. -/
theorem exists_homotopyEquiv_kTheorySpace_of_isInvertible [IsGroupoid S]
    [∀ s : S, IsInvertible s] :
    ∃ e : classifyingSpace S ≃ₕ kTheorySpace S, e.toFun = mapOfFunctor (locInclusion S) :=
  ⟨locInclusionHomotopyEquiv fun t ↦
      isWeakHomotopyEquivalence_classifyingSpaceMap_actionLeft S t,
    locInclusionHomotopyEquiv_toFun _⟩

end TauCeti.MonoidalActionCategory
