/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FilteredAlgebra.ExponentClass
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.OperatorCategory.FullSymbol
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.Topology.Circle.AddCircle

/-!
# The grading of the full symbol category by exponent class

Let `M` be a manifold modelled on `ℝⁿ`. Classical expansions descend in integer steps, so a
classical pseudodifferential operator of order `m'` between two smooth complex vector bundles has
order `m` when `m - m'` is a natural number, but in general not for other `m ≥ m'`. The operators of
real orders are therefore sorted by the class of the order in `ℝ/ℤ`. This file shows that modulo
order `-∞` the sorting is a grading of the morphisms, compatible with composition: the full symbol
category (`TauCeti.PseudodifferentialCat.fullSymbol`) is graded by `ℝ/ℤ`.

* **Exponent classes.** The operators from `X` to `Y` of exponent class `c`, and their full symbols,
  form submodules (`TauCeti.PseudodifferentialCat.homOfExponentClass`,
  `TauCeti.PseudodifferentialCat.fullSymbolsOfExponentClass`). Identities have class `0` and
  composition adds classes.
* **The grading.** The full symbols from `X` to `Y` are the direct sum of their exponent classes
  (`TauCeti.PseudodifferentialCat.isInternal_fullSymbolsOfExponentClass`). So the full symbols of
  orders `m` and `m'` only share `0` if `m - m'` is not an integer.
* **Isomorphisms.** The inverse of an isomorphism of class `c` has class `-c`
  (`TauCeti.PseudodifferentialCat.inv_mem_fullSymbolsOfExponentClass`). Hence the inverse of an
  isomorphism of order `m` has order `-m + k` for some natural number `k`. For elliptic operators on
  a σ-compact manifold one can take `k = 0`.
* **One bundle.** For `X = Y` this is the grading of the full symbol algebra by `ℝ/ℤ`
  (`TauCeti.PseudodifferentialCat.fullSymbolEndAlgEquiv_mem_sectionClassicalFullSymbolGrading_iff`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter I, §3.7 (classical
  symbols and operators).
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

universe u v w

namespace PseudodifferentialCat

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {X Y Z : PseudodifferentialCat.{u, v, w} n M} {c c' : UnitAddCircle} {m m' : ℝ}

/-! ### Operators of a given exponent class -/

/-- The morphisms of **exponent class `c ∈ ℝ/ℤ`**: the classical pseudodifferential operators from
the smooth sections of `X` to those of `Y` of some real order with class `c` modulo `ℤ`. -/
def homOfExponentClass (c : UnitAddCircle) (X Y : PseudodifferentialCat.{u, v, w} n M) :
    Submodule ℂ (X ⟶ Y) :=
  (sectionExponentClassPseudodifferentialOperators c).comap (toLinearMapLM X Y)

@[simp]
theorem mem_homOfExponentClass_iff {f : X ⟶ Y} :
    f ∈ homOfExponentClass c X Y ↔
      f.toLinearMap ∈ sectionExponentClassPseudodifferentialOperators c := by
  rw [homOfExponentClass, Submodule.mem_comap, toLinearMapLM_apply]

/-- The operators of exponent class `c` are the operators of the orders of class `c`. -/
theorem mem_homOfExponentClass_iff_exists_homOfOrder {f : X ⟶ Y} :
    f ∈ homOfExponentClass c X Y ↔ ∃ m : ℝ, (m : UnitAddCircle) = c ∧ f ∈ homOfOrder m X Y := by
  simp only [mem_homOfExponentClass_iff, mem_homOfOrder_iff,
    mem_sectionExponentClassPseudodifferentialOperators_iff]

/-- Operators of order `m` have the exponent class of `m`. -/
theorem homOfOrder_le_homOfExponentClass (m : ℝ) :
    homOfOrder m X Y ≤ homOfExponentClass (m : UnitAddCircle) X Y :=
  fun _ hf ↦ mem_homOfExponentClass_iff_exists_homOfOrder.2 ⟨m, rfl, hf⟩

variable (X) in
/-- Identities have exponent class `0`. -/
theorem id_mem_homOfExponentClass : 𝟙 X ∈ homOfExponentClass 0 X X :=
  mem_homOfExponentClass_iff_exists_homOfOrder.2 ⟨0, AddCircle.coe_zero 1, id_mem_homOfOrder X⟩

/-- **Composition adds exponent classes.** -/
theorem comp_mem_homOfExponentClass {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ∈ homOfExponentClass c X Y)
    (hg : g ∈ homOfExponentClass c' Y Z) : f ≫ g ∈ homOfExponentClass (c + c') X Z := by
  rw [mem_homOfExponentClass_iff] at hf hg ⊢
  rw [toLinearMap_comp, add_comm]
  exact comp_mem_sectionExponentClassPseudodifferentialOperators hg hf

/-! ### Full symbols of a given exponent class -/

/-- The **full symbols of exponent class `c`** from `X` to `Y`: the classes modulo order `-∞` of the
operators of exponent class `c`. -/
def fullSymbolsOfExponentClass (c : UnitAddCircle) (X Y : PseudodifferentialCat.{u, v, w} n M) :
    Submodule ℂ ((fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y) :=
  (homOfExponentClass c X Y).map ((fullSymbol n M).mapLinearMap ℂ)

theorem mem_fullSymbolsOfExponentClass_iff {a : (fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y} :
    a ∈ fullSymbolsOfExponentClass c X Y ↔
      ∃ f ∈ homOfExponentClass c X Y, (fullSymbol n M).map f = a :=
  Iff.rfl

/-- **The full symbols of exponent class `c` are the full symbols of the orders of class `c`.** -/
theorem mem_fullSymbolsOfExponentClass_iff_exists_fullSymbolsOfOrder
    {a : (fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y} :
    a ∈ fullSymbolsOfExponentClass c X Y ↔
      ∃ m : ℝ, (m : UnitAddCircle) = c ∧ a ∈ fullSymbolsOfOrder m X Y := by
  simp only [mem_fullSymbolsOfExponentClass_iff, mem_homOfExponentClass_iff_exists_homOfOrder,
    mem_fullSymbolsOfOrder_iff]
  grind

/-- **The full symbol detects the exponent class.** -/
@[simp]
theorem fullSymbol_map_mem_fullSymbolsOfExponentClass_iff {f : X ⟶ Y} :
    (fullSymbol n M).map f ∈ fullSymbolsOfExponentClass c X Y ↔ f ∈ homOfExponentClass c X Y :=
  (smoothingIdeal n M).quotientFunctor_map_mem_map_iff fun _ hf ↦
    mem_homOfExponentClass_iff.2 <|
      sectionSmoothingPseudodifferentialOperators_le_exponentClass c
        (mem_smoothingIdeal_hom_iff.1 ((MorphismIdeal.mem_homSubmodule ℂ _ _).1 hf))

/-- Full symbols of order `m` have the exponent class of `m`. -/
theorem fullSymbolsOfOrder_le_fullSymbolsOfExponentClass (m : ℝ) :
    fullSymbolsOfOrder m X Y ≤ fullSymbolsOfExponentClass (m : UnitAddCircle) X Y :=
  fun _ ha ↦ mem_fullSymbolsOfExponentClass_iff_exists_fullSymbolsOfOrder.2 ⟨m, rfl, ha⟩

/-- The full symbols whose exponent class is that of `m` are the full symbols of the orders `m + k`,
`k ∈ ℕ`. -/
theorem mem_fullSymbolsOfExponentClass_coe_iff
    {a : (fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y} :
    a ∈ fullSymbolsOfExponentClass (m : UnitAddCircle) X Y ↔
      ∃ k : ℕ, a ∈ fullSymbolsOfOrder (m + k) X Y := by
  obtain ⟨f, rfl⟩ := (fullSymbol n M).map_surjective a
  simp only [fullSymbol_map_mem_fullSymbolsOfExponentClass_iff, mem_homOfExponentClass_iff,
    fullSymbol_map_mem_fullSymbolsOfOrder_iff, mem_homOfOrder_iff,
    mem_sectionExponentClassPseudodifferentialOperators_coe_iff]

variable (X) in
/-- The identities of the full symbol category have exponent class `0`. -/
theorem id_mem_fullSymbolsOfExponentClass :
    𝟙 ((fullSymbol n M).obj X) ∈ fullSymbolsOfExponentClass 0 X X :=
  ⟨𝟙 X, id_mem_homOfExponentClass X, (fullSymbol n M).map_id X⟩

/-- **Composition of full symbols adds exponent classes.** -/
theorem comp_mem_fullSymbolsOfExponentClass
    {a : (fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y}
    {b : (fullSymbol n M).obj Y ⟶ (fullSymbol n M).obj Z}
    (ha : a ∈ fullSymbolsOfExponentClass c X Y) (hb : b ∈ fullSymbolsOfExponentClass c' Y Z) :
    a ≫ b ∈ fullSymbolsOfExponentClass (c + c') X Z := by
  obtain ⟨f, hf, rfl⟩ := mem_fullSymbolsOfExponentClass_iff.1 ha
  obtain ⟨g, hg, rfl⟩ := mem_fullSymbolsOfExponentClass_iff.1 hb
  rw [← Functor.map_comp, fullSymbol_map_mem_fullSymbolsOfExponentClass_iff]
  exact comp_mem_homOfExponentClass hf hg

/-! ### The grading -/

/-- **The full symbols of distinct exponent classes are linearly independent.** -/
theorem iSupIndep_fullSymbolsOfExponentClass :
    iSupIndep fun c ↦ fullSymbolsOfExponentClass c X Y := by
  refine (LinearMap.iSupIndep_map_iff _).2 fun s f hf h c hc ↦ ?_
  simp only [LinearMap.mem_ker, Functor.coe_mapLinearMap,
    MorphismIdeal.quotientFunctor_map_eq_zero_iff, mem_smoothingIdeal_hom_iff,
    toLinearMap_sum] at h ⊢
  exact mem_sectionSmoothingPseudodifferentialOperators_of_sum_exponentClass_mem (c := id)
    (Set.injOn_id _) (fun c hc ↦ mem_homOfExponentClass_iff.1 (hf c hc)) h hc

/-- **Every full symbol is a finite sum of full symbols of exponent classes.** -/
theorem iSup_fullSymbolsOfExponentClass : ⨆ c, fullSymbolsOfExponentClass c X Y = ⊤ :=
  top_le_iff.1 <| iSup_fullSymbolsOfOrder.ge.trans <| iSup_le fun m ↦
    (fullSymbolsOfOrder_le_fullSymbolsOfExponentClass m).trans
      (le_iSup (fun c ↦ fullSymbolsOfExponentClass c X Y) (m : UnitAddCircle))

variable (X Y) in
/-- **The full symbols from `X` to `Y` are the direct sum of their exponent classes.** -/
theorem isInternal_fullSymbolsOfExponentClass [DecidableEq UnitAddCircle] :
    DirectSum.IsInternal fun c ↦ fullSymbolsOfExponentClass c X Y :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    iSupIndep_fullSymbolsOfExponentClass iSup_fullSymbolsOfExponentClass

/-- **The morphisms of the full symbol category are graded by `ℝ/ℤ`.** The component of degree `c`
of a full symbol is its part of exponent class `c`. -/
instance instDecompositionFullSymbolsOfExponentClass [DecidableEq UnitAddCircle] :
    DirectSum.Decomposition fun c ↦ fullSymbolsOfExponentClass c X Y :=
  (isInternal_fullSymbolsOfExponentClass X Y).chooseDecomposition

/-- **Incongruent orders only share the zero full symbol.** If `m - m'` is not an integer, then `0`
is the only full symbol both of order `m` and of order `m'`. -/
theorem disjoint_fullSymbolsOfOrder (hm : ∀ k : ℤ, m - m' ≠ k) :
    Disjoint (fullSymbolsOfOrder m X Y) (fullSymbolsOfOrder m' X Y) :=
  (iSupIndep_fullSymbolsOfExponentClass.pairwiseDisjoint fun h ↦
    (UnitAddCircle.coe_eq_coe_iff.1 h).elim hm).mono
      (fullSymbolsOfOrder_le_fullSymbolsOfExponentClass m)
      (fullSymbolsOfOrder_le_fullSymbolsOfExponentClass m')

/-! ### Isomorphisms -/

/-- **The inverse of an isomorphism of exponent class `c` has exponent class `-c`.** -/
theorem inv_mem_fullSymbolsOfExponentClass
    (e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y)
    (he : e.hom ∈ fullSymbolsOfExponentClass c X Y) :
    e.inv ∈ fullSymbolsOfExponentClass (-c) Y X := by
  classical
  -- Composition with `e.hom` shifts the classes by `c`, so it sends the component of `e.inv` of
  -- class `-c` to the component of the identity of class `0`, which is the identity.
  have h := DirectSum.map_decompose_shift (fun d ↦ fullSymbolsOfExponentClass d Y X)
    (fun d ↦ fullSymbolsOfExponentClass d X X) (Preadditive.leftComp _ e.hom) (c + ·)
    (add_right_injective c) (fun _ _ hb ↦ comp_mem_fullSymbolsOfExponentClass he hb) (-c) e.inv
  simp only [Preadditive.leftComp, AddMonoidHom.mk'_apply, e.hom_inv_id] at h
  rw [DirectSum.decompose_of_mem_same (fun d ↦ fullSymbolsOfExponentClass d X X)
    ((add_neg_cancel c).symm ▸ id_mem_fullSymbolsOfExponentClass X), ← Iso.eq_inv_comp,
    Category.comp_id] at h
  exact h ▸ SetLike.coe_mem _

/-- **The order of an inverse.** If an isomorphism of the full symbol category has order `m`, then
its inverse has order `-m + k` for some natural number `k`. -/
theorem exists_nat_inv_mem_fullSymbolsOfOrder
    (e : (fullSymbol n M).obj X ≅ (fullSymbol n M).obj Y)
    (he : e.hom ∈ fullSymbolsOfOrder m X Y) :
    ∃ k : ℕ, e.inv ∈ fullSymbolsOfOrder (-m + k) Y X :=
  mem_fullSymbolsOfExponentClass_coe_iff.1 <| AddCircle.coe_neg (1 : ℝ) (x := m) ▸
    inv_mem_fullSymbolsOfExponentClass e (fullSymbolsOfOrder_le_fullSymbolsOfExponentClass m he)

/-! ### The endomorphisms of one bundle -/

/-- **The identification with the full symbol algebra preserves the grading.** An endomorphism of a
bundle in the full symbol category has exponent class `c` exactly when the corresponding element of
the full symbol algebra does. -/
@[simp]
theorem fullSymbolEndAlgEquiv_mem_sectionClassicalFullSymbolGrading_iff
    {a : End ((fullSymbol n M).obj X)} :
    fullSymbolEndAlgEquiv X a ∈ sectionClassicalFullSymbolGrading n M X.ModelFiber X.Fiber c ↔
      a.asHom ∈ fullSymbolsOfExponentClass c X X := by
  simp only [mem_sectionClassicalFullSymbolGrading_iff_exists_fullSymbolsOfOrder,
    mem_fullSymbolsOfExponentClass_iff_exists_fullSymbolsOfOrder,
    fullSymbolEndAlgEquiv_mem_sectionClassicalFullSymbolsOfOrder_iff]

end PseudodifferentialCat

end TauCeti
