/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Basic
import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Relative

/-!
# Cup length in Alexander–Spanier cohomology

Let `Λ` be an algebra over a commutative ring `R`. The **cup length**
`TauCeti.AlexanderSpanier.cupLength R X Λ : ℕ∞` of a space `X` is the supremum of the lengths `n`
of the nonzero cup products `a₁ ⌣ ⋯ ⌣ aₙ` of classes `aᵢ` of positive degree in the
Alexander–Spanier cohomology `H*(X; Λ)` (`TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct`),
the supremum of the empty collection being `0`.

The cup-length estimates rest on the following vanishing statement: a product `a₁ ⌣ ⋯ ⌣ aₙ` of
positive-degree classes restricts to zero on `U₁ ∪ ⋯ ∪ Uₙ` whenever each `Uᵢ` is open and `aᵢ`
restricts to zero on it (`TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct.exists_factors`). It
follows by induction from the vanishing of cup products on unions of open sets,
`TauCeti.AlexanderSpanier.cohomologyMap_subtypeVal_union_cohomologyCup_eq_zero`.

Together with the vanishing of positive-degree classes near points of any space
(`TauCeti.AlexanderSpanier.exists_mem_nhds_cohomologyMap_subtypeVal_apply_eq_zero`), this is the
input of the cup-length bound for flows with a Lyapunov function on compact spaces,
`Flow.cupLength_add_one_le_encard`. Neither local contractibility nor any other local property of
`X` enters.

## Main definitions

* `TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct R X Λ n x`: the class `x` of `H*(X; Λ)` is a
  cup product `a₁ ⌣ (a₂ ⌣ ⋯ ⌣ aₙ)` of `n ≥ 1` classes of positive degree.
* `TauCeti.AlexanderSpanier.cupLength R X Λ`: the cup length of `X` with coefficients in `Λ`.

## Main results

* `TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct.exists_factors`: a product of
  positive-degree classes vanishes on a union of open sets on which its factors vanish.
* `TauCeti.AlexanderSpanier.le_cupLength`, `TauCeti.AlexanderSpanier.cupLength_le_iff`,
  `TauCeti.AlexanderSpanier.cupLength_add_le_iff`: the defining bounds of the cup length.
* `TauCeti.AlexanderSpanier.one_le_cupLength_of_ne_zero`: a nonzero class of positive degree
  gives cup length at least one.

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

/-- A space with a nonzero cohomology class of positive degree has cup length at least one. -/
theorem one_le_cupLength_of_ne_zero {d : ℕ} (hd : d ≠ 0) {x : cohomology R X Λ d} (hx : x ≠ 0) :
    1 ≤ cupLength R X Λ := by
  exact_mod_cast le_cupLength (.single hd x) hx

/-- The cup length is at most `m` exactly when every nonzero product of positive-degree classes has
length at most `m`. -/
theorem cupLength_le_iff {m : ℕ∞} :
    cupLength R X Λ ≤ m ↔ ∀ (n d : ℕ) (x : cohomology R X Λ d),
      IsPositiveDegreeCupProduct R X Λ n x → x ≠ 0 → (n : ℕ∞) ≤ m := by
  simp only [cupLength, iSup₂_le_iff, forall_exists_index, and_imp]

/-- The cup length plus `k` is at most `m` exactly when `k ≤ m` and every nonzero product of
positive-degree classes has length `n` with `n + k ≤ m`. -/
theorem cupLength_add_le_iff {k m : ℕ∞} :
    cupLength R X Λ + k ≤ m ↔ k ≤ m ∧ ∀ (n d : ℕ) (x : cohomology R X Λ d),
      IsPositiveDegreeCupProduct R X Λ n x → x ≠ 0 → (n : ℕ∞) + k ≤ m := by
  refine ⟨fun h ↦ ⟨le_add_self.trans h, fun n d x hx hx0 ↦ ?_⟩, fun ⟨hk, h⟩ ↦ ?_⟩
  · grw [le_cupLength hx hx0]
    exact h
  by_cases hne : ∃ (n d : ℕ) (x : cohomology R X Λ d), IsPositiveDegreeCupProduct R X Λ n x ∧ x ≠ 0
  · rw [cupLength, ENat.biSup_add' hne]
    exact iSup₂_le fun n ⟨d, x, hx, hx0⟩ ↦ h n d x hx hx0
  · rwa [nonpos_iff_eq_zero.1 (cupLength_le_iff.2 fun n d x hx hx0 ↦
      (hne ⟨n, d, x, hx, hx0⟩).elim), zero_add]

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
