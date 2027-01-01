/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FilteredAlgebra.ExponentClass
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.OperatorCategory.FullSymbol
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# The grading of the full symbol category by exponent class

Let `M` be a manifold modelled on `ℝⁿ` and let `X`, `Y` be smooth complex vector bundles over `M`.
Classical expansions descend in integer steps, so the classical pseudodifferential operators of all
real orders from `X` to `Y` are not filtered by `ℝ`, but sorted by the class of the order in `ℝ/ℤ`.
This file shows that the sorting is a grading of the full symbol category
(`TauCeti.PseudodifferentialCat.fullSymbol`), compatible with composition.

* **Operators.** The operators from `X` to `Y` which are classical of some order of class
  `c ∈ ℝ/ℤ` form a submodule of the morphisms
  (`TauCeti.PseudodifferentialCat.homOfExponentClass`). Identities have class `0`, and composition
  adds classes.
* **Full symbols.** The full symbols of these operators
  (`TauCeti.PseudodifferentialCat.fullSymbolsOfExponentClass`) are the full symbols of the orders
  of class `c`
  (`TauCeti.PseudodifferentialCat.mem_fullSymbolsOfExponentClass_iff_exists_fullSymbolsOfOrder`).
* **The grading.** The morphisms from `X` to `Y` in the full symbol category are the direct sum of
  the full symbols of the exponent classes
  (`TauCeti.PseudodifferentialCat.isInternal_fullSymbolsOfExponentClass`). Identities have degree
  `0` (`TauCeti.PseudodifferentialCat.id_mem_fullSymbolsOfExponentClass`), and composition adds
  degrees (`TauCeti.PseudodifferentialCat.comp_mem_fullSymbolsOfExponentClass`).

On the endomorphisms of one bundle this is the grading of the full symbol algebra by `ℝ/ℤ`
(`TauCeti.PseudodifferentialCat.fullSymbolEndAlgEquiv_mem_sectionClassicalFullSymbolGrading_iff`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter I, §3.7 (classical
  symbols and operators).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2 (the
  filtered algebra of pseudodifferential operators on a manifold).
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
  {X Y Z : PseudodifferentialCat.{u, v, w} n M} {c c' : UnitAddCircle}

/-! ### Operators of a given exponent class -/

/-- The morphisms of **exponent class `c ∈ ℝ/ℤ`**: the operators from the smooth sections of `X` to
those of `Y` which are classical of some real order of class `c` modulo `ℤ`. -/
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

/-- An operator of order `m` has the exponent class of `m`. -/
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

/-! ### The grading of the full symbols -/

/-- The **full symbols of exponent class `c`** from `X` to `Y`: the classes modulo order `-∞` of the
operators of exponent class `c`. -/
def fullSymbolsOfExponentClass (c : UnitAddCircle) (X Y : PseudodifferentialCat.{u, v, w} n M) :
    Submodule ℂ ((fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y) :=
  (homOfExponentClass c X Y).map ((fullSymbol n M).mapLinearMap ℂ)

theorem mem_fullSymbolsOfExponentClass_iff
    {a : (fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y} :
    a ∈ fullSymbolsOfExponentClass c X Y ↔
      ∃ f ∈ homOfExponentClass c X Y, (fullSymbol n M).map f = a := by
  rw [fullSymbolsOfExponentClass, Submodule.mem_map, Functor.coe_mapLinearMap]

/-- **The full symbol detects the exponent class.** -/
@[simp]
theorem fullSymbol_map_mem_fullSymbolsOfExponentClass_iff {f : X ⟶ Y} :
    (fullSymbol n M).map f ∈ fullSymbolsOfExponentClass c X Y ↔ f ∈ homOfExponentClass c X Y :=
  (smoothingIdeal n M).quotientFunctor_map_mem_map_iff fun _ hf ↦
    mem_homOfExponentClass_iff.2 <|
      sectionSmoothingPseudodifferentialOperators_le_exponentClass c
        (mem_smoothingIdeal_hom_iff.1 ((MorphismIdeal.mem_homSubmodule ℂ _ _).1 hf))

/-- **The full symbols of exponent class `c` are the full symbols of the orders of class `c`.** -/
theorem mem_fullSymbolsOfExponentClass_iff_exists_fullSymbolsOfOrder
    {a : (fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y} :
    a ∈ fullSymbolsOfExponentClass c X Y ↔
      ∃ m : ℝ, (m : UnitAddCircle) = c ∧ a ∈ fullSymbolsOfOrder m X Y := by
  obtain ⟨f, rfl⟩ := (fullSymbol n M).map_surjective a
  simp only [fullSymbol_map_mem_fullSymbolsOfExponentClass_iff,
    fullSymbol_map_mem_fullSymbolsOfOrder_iff, mem_homOfExponentClass_iff_exists_homOfOrder]

/-- A full symbol of order `m` has the exponent class of `m`. -/
theorem fullSymbolsOfOrder_le_fullSymbolsOfExponentClass (m : ℝ) :
    fullSymbolsOfOrder m X Y ≤ fullSymbolsOfExponentClass (m : UnitAddCircle) X Y :=
  fun _ ha ↦ mem_fullSymbolsOfExponentClass_iff_exists_fullSymbolsOfOrder.2 ⟨m, rfl, ha⟩

variable (X) in
/-- The identities of the full symbol category have degree `0`. -/
theorem id_mem_fullSymbolsOfExponentClass :
    𝟙 ((fullSymbol n M).obj X) ∈ fullSymbolsOfExponentClass 0 X X :=
  mem_fullSymbolsOfExponentClass_iff.2
    ⟨𝟙 X, id_mem_homOfExponentClass X, (fullSymbol n M).map_id X⟩

/-- **Composition of full symbols adds exponent classes.** -/
theorem comp_mem_fullSymbolsOfExponentClass
    {a : (fullSymbol n M).obj X ⟶ (fullSymbol n M).obj Y}
    {b : (fullSymbol n M).obj Y ⟶ (fullSymbol n M).obj Z}
    (ha : a ∈ fullSymbolsOfExponentClass c X Y) (hb : b ∈ fullSymbolsOfExponentClass c' Y Z) :
    a ≫ b ∈ fullSymbolsOfExponentClass (c + c') X Z := by
  obtain ⟨f, hf, rfl⟩ := mem_fullSymbolsOfExponentClass_iff.1 ha
  obtain ⟨g, hg, rfl⟩ := mem_fullSymbolsOfExponentClass_iff.1 hb
  exact mem_fullSymbolsOfExponentClass_iff.2
    ⟨f ≫ g, comp_mem_homOfExponentClass hf hg, (fullSymbol n M).map_comp f g⟩

variable (X Y) in
/-- **The full symbols of distinct exponent classes are linearly independent.** -/
theorem iSupIndep_fullSymbolsOfExponentClass :
    iSupIndep fun c ↦ fullSymbolsOfExponentClass c X Y := by
  refine (LinearMap.iSupIndep_map_iff _).2 fun s f hf h c hc ↦ ?_
  simp only [LinearMap.mem_ker, Functor.coe_mapLinearMap,
    MorphismIdeal.quotientFunctor_map_eq_zero_iff, mem_smoothingIdeal_hom_iff,
    toLinearMap_sum] at h ⊢
  exact mem_sectionSmoothingPseudodifferentialOperators_of_sum_exponentClass_mem (c := id)
    (Set.injOn_id _) (fun c hc ↦ mem_homOfExponentClass_iff.1 (hf c hc)) h hc

variable (X Y) in
/-- **Every full symbol is a finite sum of full symbols of exponent classes.** -/
theorem iSup_fullSymbolsOfExponentClass : ⨆ c, fullSymbolsOfExponentClass c X Y = ⊤ :=
  eq_top_iff.2 <| iSup_fullSymbolsOfOrder.ge.trans <| iSup_le fun m ↦
    (fullSymbolsOfOrder_le_fullSymbolsOfExponentClass m).trans
      (le_iSup (fun c ↦ fullSymbolsOfExponentClass c X Y) _)

variable (X Y) in
/-- **The full symbols from `X` to `Y` are the direct sum of their exponent classes.** -/
theorem isInternal_fullSymbolsOfExponentClass [DecidableEq UnitAddCircle] :
    DirectSum.IsInternal fun c ↦ fullSymbolsOfExponentClass c X Y :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_fullSymbolsOfExponentClass X Y) (iSup_fullSymbolsOfExponentClass X Y)

/-- **The morphisms of the full symbol category are graded by `ℝ/ℤ`.** The component of degree `c`
of a full symbol is its part of exponent class `c`. -/
instance instDecompositionFullSymbolsOfExponentClass [DecidableEq UnitAddCircle] :
    DirectSum.Decomposition fun c ↦ fullSymbolsOfExponentClass c X Y :=
  (isInternal_fullSymbolsOfExponentClass X Y).chooseDecomposition

/-- **The identification with the full symbol algebra preserves exponent classes.** An endomorphism
of a bundle in the full symbol category has exponent class `c` exactly when the corresponding
element of the full symbol algebra does. -/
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
