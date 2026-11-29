/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.AlexanderSpanier.Relative

/-!
# Cup length in Alexander–Spanier cohomology

Let `Λ` be an algebra over a commutative ring `R`. The **cup length**
`TauCeti.AlexanderSpanier.cupLength R X Λ : ℕ∞` of a space `X` is the supremum of the lengths `n`
of the nonzero cup products `a₁ ⌣ ⋯ ⌣ aₙ` of classes `aᵢ` of positive degree in the
Alexander–Spanier cohomology `H*(X; Λ)` (`TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct`),
the supremum of the empty collection being `0`.

The cup-length estimates rest on the following vanishing statements.

* **Cup products vanish on unions.** If `α` restricts to zero on an open set `U` and `β` restricts
  to zero on an open set `V`, then `α ⌣ β` restricts to zero on `U ∪ V`
  (`TauCeti.AlexanderSpanier.cohomologyMap_subtypeVal_union_cohomologyCup_eq_zero`). A class that
  restricts to zero on `U` is represented by a cocycle which is itself locally zero on `U`
  (`TauCeti.AlexanderSpanier.exists_isLocallyZero_restrict_of_cohomologyMap_eq_zero`), and the
  cup product of a cocycle locally zero on `U` with one locally zero on `V` is locally zero on
  `U ∪ V`.
* **Products vanish on covers by their factors.** A product `a₁ ⌣ ⋯ ⌣ aₙ` of positive-degree
  classes restricts to zero on `U₁ ∪ ⋯ ∪ Uₙ` whenever each `Uᵢ` is open and `aᵢ` restricts to zero
  on it (`TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct.exists_factors`).

Together with the vanishing of positive-degree classes near points of any space
(`TauCeti.AlexanderSpanier.exists_mem_nhds_cohomologyMap_subtypeVal_apply_eq_zero`), these are the
inputs of the cup-length bound for flows with a Lyapunov function on compact spaces,
`Flow.cupLength_add_one_le_encard`. Neither local contractibility nor any other local property of
`X` enters.

## Main definitions

* `TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct R X Λ n x`: the class `x` of `H*(X; Λ)` is a
  cup product `a₁ ⌣ (a₂ ⌣ ⋯ ⌣ aₙ)` of `n ≥ 1` classes of positive degree.
* `TauCeti.AlexanderSpanier.cupLength R X Λ`: the cup length of `X` with coefficients in `Λ`.

## Main results

* `TauCeti.AlexanderSpanier.cohomologyMap_subtypeVal_union_cohomologyCup_eq_zero`: cup products
  vanish on unions of open sets.
* `TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct.exists_factors`: a product of
  positive-degree classes vanishes on a union of open sets on which its factors vanish.
* `TauCeti.AlexanderSpanier.le_cupLength`, `TauCeti.AlexanderSpanier.cupLength_le_iff`: the
  defining bounds of the cup length.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Sections 6.4 to 6.6.
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open CategoryTheory Filter HomologicalComplex Set Topology

universe w u v

namespace TauCeti.AlexanderSpanier

/-! ### Cup products vanish on unions -/

section Union

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {Λ : Type v} [Ring Λ]
  [Algebra R Λ]

/-- **Cup products vanish on unions.** If a class `α` restricts to zero on an open set `U` and a
class `β` restricts to zero on an open set `V`, then their cup product `α ⌣ β` restricts to zero
on `U ∪ V`. -/
theorem cohomologyMap_subtypeVal_union_cohomologyCup_eq_zero {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) {p q n : ℕ} (h : p + q = n) {α : cohomology R X Λ p}
    {β : cohomology R X Λ q} (hα : (cohomologyMap R Λ (ContinuousMap.subtypeVal U) p).hom α = 0)
    (hβ : (cohomologyMap R Λ (ContinuousMap.subtypeVal V) q).hom β = 0) :
    (cohomologyMap R Λ (ContinuousMap.subtypeVal (U ∪ V)) n).hom
      (cohomologyCup R X Λ p q n h α β) = 0 := by
  obtain ⟨z, φ, rfl, hzφ, hφ⟩ := exists_isLocallyZero_restrict_of_cohomologyMap_eq_zero α hα
  obtain ⟨w, ψ, rfl, hwψ, hψ⟩ := exists_isLocallyZero_restrict_of_cohomologyMap_eq_zero β hβ
  rw [cohomologyCup_homologyπ, HomologicalComplex.moduleCat_homologyMap_homologyπ]
  -- The restriction of the product cocycle is already zero as a cochain on `U ∪ V`.
  have hzw : ((cochainComplex R X Λ).iCycles n).hom
      (TauCeti.CochainComplex.moduleCatCyclesMap₂ (cup R X Λ) (fun _ _ _ h a b ↦ d_cup h a b)
        p q n h z w) =
        cochainClass R X Λ n fun y ↦ φ (y ∘ Fin.castLE (by omega)) *
          ψ (y ∘ fun i ↦ Fin.cast (by omega) (Fin.natAdd p i)) := by
    rw [TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂, hzφ, hwψ, cup_cochainClass]
  suffices hc : (HomologicalComplex.cyclesMap
      (cochainComplexMap R Λ (ContinuousMap.subtypeVal (U ∪ V))) n).hom
        (TauCeti.CochainComplex.moduleCatCyclesMap₂ (cup R X Λ) (fun _ _ _ h a b ↦ d_cup h a b)
          p q n h z w) = 0 by
    rw [hc, map_zero]
  refine HomologicalComplex.moduleCat_iCycles_injective (cochainComplex R (U ∪ V : Set X) Λ) n ?_
  rw [iCycles_cyclesMap_apply_of_eq_cochainClass _ hzw, map_zero, cochainClass_eq_zero_iff]
  refine isLocallyZero_iff.2 fun x ↦ ?_
  rcases x.property with hxU | hxV
  · obtain ⟨N, hN, hφN⟩ := exists_mem_nhds_of_isLocallyZero_restrict hU hφ hxU
    refine ⟨Subtype.val ⁻¹' N, continuous_subtypeVal.continuousAt.preimage_mem_nhds hN,
      fun y hy ↦ ?_⟩
    exact mul_eq_zero_of_left (hφN _ fun i ↦ hy _) _
  · obtain ⟨N, hN, hψN⟩ := exists_mem_nhds_of_isLocallyZero_restrict hV hψ hxV
    refine ⟨Subtype.val ⁻¹' N, continuous_subtypeVal.continuousAt.preimage_mem_nhds hN,
      fun y hy ↦ ?_⟩
    exact mul_eq_zero_of_right _ (hψN _ fun i ↦ hy _)

end Union

/-! ### Cup length -/

section CupLength

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X] (Λ : Type v) [Ring Λ]
  [Algebra R Λ]

/-- `IsPositiveDegreeCupProduct R X Λ n x`: the class `x ∈ Hᵈ(X; Λ)` of Alexander–Spanier
cohomology is a cup product `a₁ ⌣ (a₂ ⌣ ⋯ ⌣ aₙ)` of `n` classes `aᵢ ∈ H^{pᵢ}(X; Λ)` of positive
degree `pᵢ ≠ 0`, nested to the right, so that `n ≥ 1` and `d = p₁ + ⋯ + pₙ`. -/
inductive IsPositiveDegreeCupProduct : (n : ℕ) → {d : ℕ} → cohomology R X Λ d → Prop
  /-- A single class of positive degree is a product of length one. -/
  | single {p : ℕ} (hp : p ≠ 0) (a : cohomology R X Λ p) : IsPositiveDegreeCupProduct 1 a
  /-- A class of positive degree cupped with a product of length `n` is a product of length
  `n + 1`. -/
  | cup {n p q d : ℕ} (hp : p ≠ 0) (h : p + q = d) (a : cohomology R X Λ p)
      {y : cohomology R X Λ q} (hy : IsPositiveDegreeCupProduct n y) :
      IsPositiveDegreeCupProduct (n + 1) (cohomologyCup R X Λ p q d h a y)

/-- The **cup length** of a space `X` in Alexander–Spanier cohomology with coefficients in `Λ`: the
supremum of the lengths `n` of the nonzero cup products `a₁ ⌣ ⋯ ⌣ aₙ` of classes of positive
degree in `H*(X; Λ)` (`TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct`). It is `0` when
every class of positive degree vanishes, and `⊤` when there are nonzero such products of every
length. -/
def cupLength : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ (d : ℕ) (x : cohomology R X Λ d), IsPositiveDegreeCupProduct R X Λ n x ∧
    x ≠ 0), (n : ℕ∞)

variable {R X Λ}

/-- The defining property of the cup length: it bounds the length of every nonzero product of
positive-degree classes. -/
theorem le_cupLength {n d : ℕ} {x : cohomology R X Λ d}
    (hx : IsPositiveDegreeCupProduct R X Λ n x) (hx0 : x ≠ 0) : (n : ℕ∞) ≤ cupLength R X Λ :=
  le_iSup₂_of_le (f := fun (n : ℕ) _ ↦ (n : ℕ∞)) n ⟨d, x, hx, hx0⟩ le_rfl

/-- The cup length is at most `m` exactly when every nonzero product of positive-degree classes has
length at most `m`. -/
theorem cupLength_le_iff {m : ℕ∞} :
    cupLength R X Λ ≤ m ↔ ∀ (n d : ℕ) (x : cohomology R X Λ d),
      IsPositiveDegreeCupProduct R X Λ n x → x ≠ 0 → (n : ℕ∞) ≤ m := by
  simp only [cupLength, iSup₂_le_iff, forall_exists_index, and_imp]

/-- **A product vanishes on a union of open sets on which its factors vanish.** A product
`a₁ ⌣ ⋯ ⌣ aₙ` of positive-degree classes restricts to zero on `U₁ ∪ ⋯ ∪ Uₙ` whenever each `Uᵢ` is
open and the factor `aᵢ` restricts to zero on `Uᵢ`. The factors are recorded with their degrees as
`a : Fin n → Σ p, Hᵖ(X; Λ)`. -/
theorem IsPositiveDegreeCupProduct.exists_factors {n d : ℕ} {x : cohomology R X Λ d}
    (hx : IsPositiveDegreeCupProduct R X Λ n x) :
    ∃ a : Fin n → Σ p, cohomology R X Λ p, (∀ i, (a i).1 ≠ 0) ∧
      ∀ U : Fin n → Set X, (∀ i, IsOpen (U i)) →
        (∀ i, (cohomologyMap R Λ (ContinuousMap.subtypeVal (U i)) (a i).1).hom (a i).2 = 0) →
          (cohomologyMap R Λ (ContinuousMap.subtypeVal (⋃ i, U i)) d).hom x = 0 := by
  induction hx with
  | @single p hp a =>
    refine ⟨fun _ ↦ ⟨p, a⟩, fun _ ↦ hp, fun U _ hU ↦ ?_⟩
    exact cohomologyMap_subtypeVal_apply_eq_zero_of_subset R Λ
      (iUnion_subset fun i ↦ by rw [Subsingleton.elim i 0]) (hU 0)
  | @cup n p q d hp h a y _ ih =>
    obtain ⟨b, hb, hby⟩ := ih
    refine ⟨Fin.cons ⟨p, a⟩ b, fun i ↦ ?_, fun U hUo hU ↦ ?_⟩
    · cases i using Fin.cases with
      | zero => exact hp
      | succ j => exact hb j
    have ha : (cohomologyMap R Λ (ContinuousMap.subtypeVal (U 0)) p).hom a = 0 := hU 0
    have hy0 : (cohomologyMap R Λ (ContinuousMap.subtypeVal (⋃ i : Fin n, U i.succ)) q).hom y =
        0 := by
      refine hby (fun i ↦ U i.succ) (fun i ↦ hUo i.succ) fun i ↦ ?_
      have hi := hU i.succ
      rw [Fin.cons_succ] at hi
      exact hi
    refine cohomologyMap_subtypeVal_apply_eq_zero_of_subset R Λ ?_
      (cohomologyMap_subtypeVal_union_cohomologyCup_eq_zero (U := U 0) (V := ⋃ i : Fin n, U i.succ)
        (hUo 0) (isOpen_iUnion fun i ↦ hUo i.succ) h ha hy0)
    refine iUnion_subset fun i ↦ ?_
    cases i using Fin.cases with
    | zero => exact subset_union_left
    | succ j => exact (subset_iUnion (fun k ↦ U k.succ) j).trans subset_union_right

end CupLength

end TauCeti.AlexanderSpanier
