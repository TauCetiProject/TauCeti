/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Data.Nat.Cast.Order.Basic
public import TauCeti.CategoryTheory.Filtration.Basic
public import TauCeti.CategoryTheory.Limits.Final
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim

/-!
# Complete filtrations have vanishing `lim¹` of their steps

Let `F` be a decreasing filtration of an object `X` of an abelian category with countable products,
indexed by `ℤᵒᵖ`. Its *step tower* is the tower `n ↦ F^n X` (`n : ℕ`) with the inclusions as
transitions; the indices `n ≥ 0` are cofinal in `ℤ`. We show that if the filtration is complete,
then the product–difference map `1 - s` of the step tower is a split epimorphism, so
`lim¹_n F^n X = 0`.

The proof: with `πₖ` the projections of `∏ₙ F^n X` and `ιₖ : F^k X ⟶ X` the inclusions, the
partial sums `σₙ = Σ_{k<n} πₖ ≫ ιₖ` become compatible in the quotients `X / F^n X`, so completeness
lifts them to `c : ∏ₙ F^n X ⟶ X`. Each `c - σₙ` vanishes in `X / F^n X`, hence factors as
`tₙ ≫ ιₙ`, and the `tₙ` assemble to a section of `1 - s`.

## Main declarations

* `CategoryTheory.FilteredObject.stepTower`: the tower `n ↦ F^n X` of a decreasing filtration.
* `CategoryTheory.FilteredObject.quotientTower`, `CategoryTheory.FilteredObject.quotientTowerCone`:
  the tower `n ↦ X / F^n X` of its quotients, and the cone of the projections `X ⟶ X / F^n X`.
* `CategoryTheory.FilteredObject.IsComplete.isSplitEpi_towerDifference_stepTower`,
  `CategoryTheory.FilteredObject.IsComplete.isZero_towerLimOne_stepTower`: for a complete
  filtration, `1 - s` on the step tower is a split epimorphism and `lim¹_n F^n X = 0`.

## References

* G. O. Helle and J. Rognes, *Boardman's whole-plane obstruction group for Cartan–Eilenberg
  systems*, Documenta Math. 24 (2019), Lemma 2.6.
-/

public section

noncomputable section

namespace CategoryTheory.FilteredObject

open Limits Opposite

variable {C : Type*} [Category* C]

/-- The *step tower* `n ↦ F^n X` (`n : ℕ`) of a decreasing filtration, with the inclusions of steps
as transitions. -/
@[expose]
def stepTower (F : FilteredObject C ℤᵒᵖ) : ℕᵒᵖ ⥤ C :=
  (Monotone.functor (Nat.mono_cast (α := ℤ))).op ⋙ F.filtrationDiagram

@[simp]
lemma stepTower_obj (F : FilteredObject C ℤᵒᵖ) (n : ℕ) :
    F.stepTower.obj (op n) = F.filtration.obj (op (n : ℤ)) :=
  (rfl)

/-- The transitions of the step tower are the step maps of the filtration. -/
lemma stepTower_map (F : FilteredObject C ℤᵒᵖ) {m n : ℕ} (f : op n ⟶ op m) :
    F.stepTower.map f = F.stepMap (homOfLE (Nat.cast_le.2 (leOfHom f.unop))).op :=
  F.filtrationDiagram_map _

/-- The inclusion `F^n X ⟶ X` of the `n`-th term of the step tower. -/
def stepTowerι (F : FilteredObject C ℤᵒᵖ) (n : ℕ) : F.stepTower.obj (op n) ⟶ F.X :=
  F.stepι (op (n : ℤ))

/-- The inclusion of the `n`-th term of the step tower is the inclusion of the step `F^n X`. -/
lemma stepTowerι_eq (F : FilteredObject C ℤᵒᵖ) (n : ℕ) :
    F.stepTowerι n = F.stepι (op (n : ℤ)) :=
  (rfl)

instance (F : FilteredObject C ℤᵒᵖ) (n : ℕ) : Mono (F.stepTowerι n) :=
  inferInstanceAs (Mono (F.stepι _))

/-- The transitions of the step tower are inclusions of steps. -/
@[reassoc (attr := simp)]
lemma stepTower_map_stepTowerι (F : FilteredObject C ℤᵒᵖ) {m n : ℕ} (h : m ≤ n) :
    F.stepTower.map (homOfLE h).op ≫ F.stepTowerι m = F.stepTowerι n := by
  rw [stepTower_map, stepTowerι_eq, stepTowerι_eq]
  exact F.stepMap_stepι _

section Quotient

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The tower `n ↦ X / F^n X` (`n : ℕ`) of quotients of a decreasingly filtered object. -/
@[expose]
def quotientTower (F : FilteredObject C ℤᵒᵖ) : ℕᵒᵖ ⥤ C :=
  (Monotone.functor (Nat.mono_cast (α := ℤ))).op ⋙ F.quotientDiagram

/-- The terms of the quotient tower are the quotients `X / F^n X`. -/
@[simp]
lemma quotientTower_obj (F : FilteredObject C ℤᵒᵖ) (n : ℕ) :
    F.quotientTower.obj (op n) = F.quotientDiagram.obj (op (n : ℤ)) :=
  (rfl)

/-- The transitions of the quotient tower are the transitions of the system of quotients. -/
lemma quotientTower_map (F : FilteredObject C ℤᵒᵖ) {m n : ℕ} (f : op n ⟶ op m) :
    F.quotientTower.map f = F.quotientDiagram.map (homOfLE (Nat.cast_le.2 (leOfHom f.unop))).op :=
  (rfl)

/-- The projections `X ⟶ X / F^n X` are compatible with the transitions of the quotient tower. -/
@[reassoc, simp]
lemma cokernel_π_quotientTower_map (F : FilteredObject C ℤᵒᵖ) {m n : ℕ} (f : op n ⟶ op m) :
    cokernel.π (F.stepι (op (n : ℤ))) ≫ F.quotientTower.map f =
      cokernel.π (F.stepι (op (m : ℤ))) :=
  F.cokernel_π_quotientDiagram_map (homOfLE (Nat.cast_le.2 (leOfHom f.unop))).op

/-- The projections `X ⟶ X / F^n X` (`n : ℕ`), as a cone over the quotient tower: the cone
`quotientCone` of all projections, restricted to the indices `n ≥ 0`. -/
abbrev quotientTowerCone (F : FilteredObject C ℤᵒᵖ) : Cone F.quotientTower where
  pt := F.X
  π := Functor.whiskerLeft (Monotone.functor (Nat.mono_cast (α := ℤ))).op F.quotientCone.π

/-- The legs of the cone over the quotient tower are the projections `X ⟶ X / F^n X`. -/
lemma quotientTowerCone_π_app (F : FilteredObject C ℤᵒᵖ) (n : ℕ) :
    F.quotientTowerCone.π.app (op n) = cokernel.π (F.stepι (op (n : ℤ))) :=
  (rfl)

/-- The cone over the quotient tower is the cone `quotientCone` of all projections, whiskered
along the inclusion `ℕ → ℤ`. -/
lemma quotientTowerCone_eq_whisker (F : FilteredObject C ℤᵒᵖ) :
    F.quotientTowerCone = F.quotientCone.whisker (Monotone.functor (Nat.mono_cast (α := ℤ))).op :=
  (rfl)

end Quotient

namespace IsComplete

variable [Abelian C] [HasCountableProducts C] {F : FilteredObject C ℤᵒᵖ}

/-- The partial sums `σₙ = Σ_{k<n} πₖ ≫ ιₖ : ∏ₖ F^k X ⟶ X`. -/
private def partialSum (F : FilteredObject C ℤᵒᵖ) (n : ℕ) :
    (∏ᶜ fun k : ℕ ↦ F.stepTower.obj (op k)) ⟶ F.X :=
  ∑ k ∈ Finset.range n, Pi.π _ k ≫ F.stepTowerι k

private lemma partialSum_succ (F : FilteredObject C ℤᵒᵖ) (n : ℕ) :
    partialSum F (n + 1) = partialSum F n + Pi.π _ n ≫ F.stepTowerι n :=
  Finset.sum_range_succ _ n

/-- The partial sums, followed by the projections to `X / F^n X`, as a cone over the quotients
indexed by `ℕ`. -/
private def partialSumCone (F : FilteredObject C ℤᵒᵖ) : Cone F.quotientTower where
  pt := ∏ᶜ fun k : ℕ ↦ F.stepTower.obj (op k)
  π := NatTrans.ofOpSequence (fun n ↦ partialSum F n ≫ cokernel.π (F.stepι (op (n : ℤ))))
    fun n ↦ by
      have h : F.stepTowerι n ≫ cokernel.π (F.stepι (op (n : ℤ))) = 0 := by
        rw [stepTowerι_eq]
        exact cokernel.condition _
      have h₁ : (partialSum F (n + 1) ≫ cokernel.π (F.stepι (op ((n + 1 : ℕ) : ℤ)))) ≫
          F.quotientDiagram.map (homOfLE (Int.ofNat_le.2 (Nat.le_succ n))).op =
            partialSum F (n + 1) ≫ cokernel.π (F.stepι (op (n : ℤ))) :=
        (Category.assoc _ _ _).trans (congrArg _ (F.cokernel_π_quotientDiagram_map _))
      have h₂ : partialSum F (n + 1) ≫ cokernel.π (F.stepι (op (n : ℤ))) =
          partialSum F n ≫ cokernel.π (F.stepι (op (n : ℤ))) := by
        rw [partialSum_succ, Preadditive.add_comp, Category.assoc, h, comp_zero, add_zero]
      -- The map of `F.quotientTower` at `(homOfLE _).op` is
      -- `F.quotientDiagram.map (homOfLE _).op` by `quotientTower_map`, so this is `h₁` and `h₂`.
      exact (Category.id_comp _).trans (h₁.trans h₂).symm

/-- For a complete filtration, the lift `c : ∏ₖ F^k X ⟶ X` of the partial sums. -/
private def partialSumLift (hF : F.IsComplete) :
    (∏ᶜ fun k : ℕ ↦ F.stepTower.obj (op k)) ⟶ F.X :=
  (hF.isLimit.whiskerOfCofinal ⟨Nat.cast, Nat.mono_cast⟩
    fun p ↦ ⟨p.toNat, Int.self_le_toNat p⟩).lift (partialSumCone F)

private lemma partialSumLift_π (hF : F.IsComplete) (n : ℕ) :
    partialSumLift hF ≫ cokernel.π (F.stepι (op (n : ℤ))) =
      partialSum F n ≫ cokernel.π (F.stepι (op (n : ℤ))) :=
  (hF.isLimit.whiskerOfCofinal ⟨Nat.cast, Nat.mono_cast⟩ fun p ↦ ⟨p.toNat, Int.self_le_toNat p⟩).fac
    (partialSumCone F) (op n)

/-- `c - σₙ` factors through `F^n X`. -/
private def sectionComponentAux (hF : F.IsComplete) (n : ℕ) :
    { t : (∏ᶜ fun k : ℕ ↦ F.stepTower.obj (op k)) ⟶ F.stepTower.obj (op n) //
      t ≫ F.stepTowerι n = partialSumLift hF - partialSum F n } :=
  KernelFork.IsLimit.lift'
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel (F.stepTowerι n)))
    (partialSumLift hF - partialSum F n)
    (by
      simp only [Cofork.π_ofπ, Preadditive.sub_comp, sub_eq_zero]
      exact partialSumLift_π hF n)

/-- The factorisation `tₙ` of `c - σₙ` through `F^n X`. -/
private def sectionComponent (hF : F.IsComplete) (n : ℕ) :
    (∏ᶜ fun k : ℕ ↦ F.stepTower.obj (op k)) ⟶ F.stepTower.obj (op n) :=
  (sectionComponentAux hF n).val

private lemma sectionComponent_stepι (hF : F.IsComplete) (n : ℕ) :
    sectionComponent hF n ≫ F.stepTowerι n = partialSumLift hF - partialSum F n :=
  (sectionComponentAux hF n).property

/-- **Complete filtrations have split `1 - s` on their step towers.** For a complete decreasing
filtration of an object of an abelian category, the product–difference map of the tower
`n ↦ F^n X` is a split epimorphism. -/
theorem isSplitEpi_towerDifference_stepTower (hF : F.IsComplete) :
    IsSplitEpi F.stepTower.towerDifference := by
  refine ⟨⟨Pi.lift (sectionComponent hF), Pi.hom_ext _ _ fun n ↦ ?_⟩⟩
  apply (cancel_mono (F.stepTowerι n)).1
  simp only [Category.assoc, Functor.towerDifference_π_assoc, Preadditive.sub_comp,
    Preadditive.comp_sub, Pi.lift_comp_π_assoc, Category.id_comp, stepTower_map_stepTowerι,
    sectionComponent_stepι, partialSum_succ]
  abel

/-- **Complete filtrations have `lim¹_n F^n X = 0`.** -/
theorem isZero_towerLimOne_stepTower (hF : F.IsComplete) : IsZero F.stepTower.towerLimOne := by
  have := hF.isSplitEpi_towerDifference_stepTower
  exact isZero_cokernel_of_epi _

end IsComplete

end CategoryTheory.FilteredObject
