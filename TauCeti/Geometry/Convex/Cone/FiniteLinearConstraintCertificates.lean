/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Cone.Farkas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Pi.Interval
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic

/-!
# Finite rational witnesses, integer boxes, and actual-key coverage

This file provides exact finite validators and the transport lemmas used to turn complete
rational bounds into an exhaustive integer search.  The final orbit statement is deliberately
conditional on independently verified actual lifts, stability, equivariance, and injectivity;
it does not construct any of those application-specific inputs.

Reindexing the rows and coordinates along equivalences preserves feasibility, upper witnesses
and infeasibility witnesses. The check `Matrix.checkInfeasible` accepts exactly the multipliers
that certify a strictly negative upper bound for the zero objective. By Farkas' lemma
(`Matrix.not_exists_mulVec_le_and_mulVec_eq_iff`), such a witness rules out every rational
feasible point (`Matrix.InfeasibilityWitness.not_feasible`).

Throughout, an *actual* key is the integer vector `key F` of an object `F` that satisfies the
admissibility predicate `Adm` or the target predicate `Target`, as opposed to a *candidate*, which
is any member of the finite search set `checkedCandidates`.  The same adjective is used for actual
lifts and actual targets: they are the `Adm`- or `Target`-satisfying objects themselves, not search
results.

The results support exhaustive integer enumeration under complete rational bounds, unboundedness
certificates from recession rays, and orbit classification from verified lifts.  One further
result is analytic rather than finite: if a complex quantity attached to each row has nonnegative
real part and is approximated by an affine expression in an actual key within a stated affine error
bound, then that key satisfies a rational linear inequality on that row.  Those inequalities are
the rows `A *ᵥ x ≤ b` of the feasibility system the validators and the complete-bounds machinery
above then consume.
-/

public section

open Matrix
open scoped BigOperators Matrix

namespace TauCeti.FiniteLinearConstraintCertificates

variable {ι ρ σ : Type*} [Fintype ι] [Fintype ρ] [Fintype σ]

/-- The rational inequality and equality system determined by `A`, `b`, `E`, and `f`. -/
abbrev Feasible (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (x : ι → ℚ) : Prop := A *ᵥ x ≤ b ∧ E *ᵥ x = f

/-- Exact Boolean validation of rational feasibility. -/
def checkFeasible (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (x : ι → ℚ) : Bool := decide (Feasible A b E f x)

/-- Nonnegative inequality multipliers and unrestricted equality multipliers for an upper bound. -/
abbrev UpperWitness (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (c : ι → ℚ) (u : ℚ) (lam : ρ → ℚ) (mu : σ → ℚ) : Prop :=
  0 ≤ lam ∧ lam ᵥ* A + mu ᵥ* E = c ∧ lam ⬝ᵥ b + mu ⬝ᵥ f ≤ u

/-- Exact Boolean validation of a supplied rational upper-bound witness. -/
def checkUpper (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (c : ι → ℚ) (u : ℚ) (lam : ρ → ℚ) (mu : σ → ℚ) : Bool :=
  decide (UpperWitness A b E f c u lam mu)

/-- Boolean feasibility validation agrees with the proposition it checks. -/
@[simp]
theorem checkFeasible_iff (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (x : ι → ℚ) :
    checkFeasible A b E f x = true ↔ Feasible A b E f x := by
  simp [checkFeasible]

/-- Boolean upper-witness validation agrees with the proposition it checks. -/
@[simp]
theorem checkUpper_iff (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (c : ι → ℚ) (u : ℚ) (lam : ρ → ℚ) (mu : σ → ℚ) :
    checkUpper A b E f c u lam mu = true ↔ UpperWitness A b E f c u lam mu := by
  simp [checkUpper]

/-- An upper witness bounds its objective on every feasible point. This is the reusable
Prop-level fact; the Boolean validator is a wrapper around it. -/
theorem UpperWitness.dotProduct_le {A : Matrix ρ ι ℚ} {b : ρ → ℚ} {E : Matrix σ ι ℚ}
    {f : σ → ℚ} {c : ι → ℚ} {u : ℚ} {lam : ρ → ℚ} {mu : σ → ℚ}
    (h : UpperWitness A b E f c u lam mu) {x : ι → ℚ} (hx : Feasible A b E f x) :
    c ⬝ᵥ x ≤ u := by
  obtain ⟨hlam, hc, hu⟩ := h
  rw [← hc]
  exact (Matrix.vecMul_add_vecMul_dotProduct_le mu hlam hx.1 hx.2).trans hu

/-- A validated upper witness bounds its objective on every feasible point. -/
theorem checkUpper_sound (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (c : ι → ℚ) (u : ℚ) (lam : ρ → ℚ) (mu : σ → ℚ)
    (h : checkUpper A b E f c u lam mu = true) (x : ι → ℚ)
    (hx : Feasible A b E f x) : c ⬝ᵥ x ≤ u :=
  UpperWitness.dotProduct_le ((checkUpper_iff A b E f c u lam mu).mp h) hx

/-! ### Infeasibility witnesses -/

/-- Multipliers combining the rows into a zero left-hand side and a strictly negative
right-hand side. Only the inequality multipliers must be nonnegative. -/
abbrev _root_.Matrix.InfeasibilityWitness (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (lam : ρ → ℚ) (mu : σ → ℚ) : Prop :=
  0 ≤ lam ∧ lam ᵥ* A + mu ᵥ* E = 0 ∧ lam ⬝ᵥ b + mu ⬝ᵥ f < 0

/-- Exact Boolean validation of a supplied rational infeasibility witness. -/
def _root_.Matrix.checkInfeasible (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (lam : ρ → ℚ) (mu : σ → ℚ) : Bool :=
  decide (InfeasibilityWitness A b E f lam mu)

/-- The infeasibility check accepts exactly the multipliers satisfying the witness conditions. -/
@[simp, simp↓]
theorem _root_.Matrix.checkInfeasible_iff (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (lam : ρ → ℚ) (mu : σ → ℚ) :
    checkInfeasible A b E f lam mu = true ↔ InfeasibilityWitness A b E f lam mu := by
  simp [checkInfeasible]

omit [Fintype ι] in
/-- The same multipliers certify infeasibility exactly when they certify some strictly
negative upper bound for the zero objective. -/
theorem _root_.Matrix.infeasibilityWitness_iff_exists_upperWitness
    (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (lam : ρ → ℚ) (mu : σ → ℚ) :
    InfeasibilityWitness A b E f lam mu ↔ ∃ u < 0, UpperWitness A b E f 0 u lam mu := by
  constructor
  · rintro ⟨hlam, hzero, hneg⟩
    exact ⟨_, hneg, hlam, hzero, le_rfl⟩
  · rintro ⟨u, hu, hlam, hzero, hle⟩
    exact ⟨hlam, hzero, hle.trans_lt hu⟩

/-- An infeasibility witness rules out every rational solution of the system. -/
theorem _root_.Matrix.InfeasibilityWitness.not_feasible
    {A : Matrix ρ ι ℚ} {b : ρ → ℚ} {E : Matrix σ ι ℚ} {f : σ → ℚ}
    {lam : ρ → ℚ} {mu : σ → ℚ}
    (h : InfeasibilityWitness A b E f lam mu) (x : ι → ℚ) : ¬ Feasible A b E f x := by
  obtain ⟨hlam, hzero, hneg⟩ := h
  rw [Feasible]
  exact fun hx => (Matrix.not_exists_mulVec_le_and_mulVec_eq_iff A b E f).mpr
    ⟨lam, hlam, mu, hzero, hneg⟩ ⟨x, hx⟩

/-- An accepted infeasibility witness certifies that the rational feasible set is empty. -/
theorem _root_.Matrix.checkInfeasible_sound (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (lam : ρ → ℚ) (mu : σ → ℚ)
    (h : checkInfeasible A b E f lam mu = true) : {x | Feasible A b E f x} = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq]
  exact ((checkInfeasible_iff A b E f lam mu).mp h).not_feasible

/-- A rational feasible point rules out acceptance of any infeasibility witness. -/
theorem Feasible.checkInfeasible_eq_false {A : Matrix ρ ι ℚ} {b : ρ → ℚ} {E : Matrix σ ι ℚ}
    {f : σ → ℚ} {x : ι → ℚ} (hx : Feasible A b E f x) (lam : ρ → ℚ) (mu : σ → ℚ) :
    checkInfeasible A b E f lam mu = false := by
  rw [Bool.eq_false_iff, ne_eq, checkInfeasible_iff]
  exact fun h => h.not_feasible x hx

/-! ### Reindexing rows and coordinates -/

section Reindex

variable {ι' ρ' σ' : Type*} (A : Matrix ρ ι ℚ) (er : ρ' ≃ ρ) (es : σ' ≃ σ) (ej : ι' ≃ ι)
    (b : ρ → ℚ) (E : Matrix σ ι ℚ) (f : σ → ℚ)

omit [Fintype ρ] [Fintype σ] in
/-- Reindexing both sets of rows and the coordinates preserves feasibility of a point. -/
@[simp, simp↓]
theorem _root_.Matrix.feasible_submatrix_equiv_iff [Fintype ι'] (x : ι → ℚ) :
    Feasible (A.submatrix er ej) (b ∘ er) (E.submatrix es ej) (f ∘ es) (x ∘ ej) ↔
      Feasible A b E f x := by
  simp [Feasible, submatrix_mulVec_equiv, Function.comp_assoc, Pi.le_def, funext_iff,
    er.forall_congr_left, es.forall_congr_left]

variable [Fintype ρ'] [Fintype σ']

omit [Fintype ι] in
/-- Reindexing the system, objective and multipliers preserves the certified upper bound. -/
@[simp, simp↓]
theorem _root_.Matrix.upperWitness_submatrix_equiv_iff
    (c : ι → ℚ) (u : ℚ) (lam : ρ → ℚ) (mu : σ → ℚ) :
    UpperWitness (A.submatrix er ej) (b ∘ er) (E.submatrix es ej) (f ∘ es)
      (c ∘ ej) u (lam ∘ er) (mu ∘ es) ↔ UpperWitness A b E f c u lam mu := by
  simp [UpperWitness, submatrix_vecMul_equiv, Function.comp_assoc, Pi.le_def, funext_iff,
    er.forall_congr_left, ej.forall_congr_left]

omit [Fintype ι] in
/-- Reindexing the system and multipliers preserves infeasibility witnesses. -/
@[simp, simp↓]
theorem _root_.Matrix.infeasibilityWitness_submatrix_equiv_iff (lam : ρ → ℚ) (mu : σ → ℚ) :
    InfeasibilityWitness (A.submatrix er ej) (b ∘ er) (E.submatrix es ej) (f ∘ es)
      (lam ∘ er) (mu ∘ es) ↔ InfeasibilityWitness A b E f lam mu := by
  simp only [infeasibilityWitness_iff_exists_upperWitness]
  exact exists_congr fun u => and_congr_right' (by
    simpa only [Pi.zero_comp] using upperWitness_submatrix_equiv_iff A er es ej b E f 0 u lam mu)

end Reindex

/-! ### Complete bounds and integer candidates -/

/-- Complete coordinatewise upper and lower witnesses with integer endpoints. -/
def CompleteBounds [DecidableEq ι] (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (L U : ι → ℤ) (lamU lamL : ι → ρ → ℚ)
    (muU muL : ι → σ → ℚ) : Prop :=
  ∀ j, UpperWitness A b E f (Pi.single j 1) (U j : ℚ) (lamU j) (muU j) ∧
    UpperWitness A b E f (-(Pi.single j 1)) (-(L j : ℚ)) (lamL j) (muL j)

omit [Fintype ι] in
/-- Characterization of `CompleteBounds`, so that it can be built and used outside this file. -/
theorem completeBounds_iff [DecidableEq ι] (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (L U : ι → ℤ) (lamU lamL : ι → ρ → ℚ) (muU muL : ι → σ → ℚ) :
    CompleteBounds A b E f L U lamU lamL muU muL ↔
      ∀ j, UpperWitness A b E f (Pi.single j 1) (U j : ℚ) (lamU j) (muU j) ∧
        UpperWitness A b E f (-(Pi.single j 1)) (-(L j : ℚ)) (lamL j) (muL j) :=
  Iff.rfl

/-- `CompleteBounds` is an exact finite check, so it is decidable. -/
-- Instance search cannot unfold the `def` on its own, so the decision is routed through
-- `completeBounds_iff`.
instance decidableCompleteBounds [DecidableEq ι] (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ) (lamU lamL : ι → ρ → ℚ)
    (muU muL : ι → σ → ℚ) : Decidable (CompleteBounds A b E f L U lamU lamL muU muL) :=
  decidable_of_iff _ (completeBounds_iff A b E f L U lamU lamL muU muL).symm

/-- Complete witnesses put every integer solution in the canonical product interval. -/
theorem mem_Icc_of_completeBounds (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    (lamU lamL : ι → ρ → ℚ) (muU muL : ι → σ → ℚ)
    [DecidableEq ι]
    (hb : CompleteBounds A b E f L U lamU lamL muU muL)
    (z : ι → ℤ) (hz : Feasible A b E f (Int.cast ∘ z : ι → ℚ)) :
    z ∈ Finset.Icc L U := by
  rw [Finset.mem_Icc]
  constructor
  · intro j
    have hL := UpperWitness.dotProduct_le (hb j).2 hz
    have hL' : -(z j : ℚ) ≤ -(L j : ℚ) := by
      simpa only [neg_dotProduct, single_one_dotProduct, Function.comp_apply] using hL
    exact_mod_cast (neg_le_neg_iff.mp hL')
  · intro j
    have hU := UpperWitness.dotProduct_le (hb j).1 hz
    have hU' : (z j : ℚ) ≤ U j := by
      simpa only [single_one_dotProduct, Function.comp_apply] using hU
    exact_mod_cast hU'

/-- The canonical integer product interval filtered by rational feasibility
and an exact predicate. -/
def checkedCandidates [DecidableEq ι] (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (L U : ι → ℤ) (Q : (ι → ℤ) → Prop) [DecidablePred Q] :
    Finset (ι → ℤ) :=
  (Finset.Icc L U).filter (fun z => Feasible A b E f (Int.cast ∘ z : ι → ℚ) ∧ Q z)

/-- The checked candidate set is the integer box filtered by feasibility and `Q`.  Consumers
rewrite with this to `decide` an exact equality against a supplied finite set. -/
theorem checkedCandidates_def [DecidableEq ι] (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ) (Q : (ι → ℤ) → Prop) [DecidablePred Q] :
    checkedCandidates A b E f L U Q =
      (Finset.Icc L U).filter (fun z => Feasible A b E f (Int.cast ∘ z : ι → ℚ) ∧ Q z) :=
  (rfl)

/-- Unconditional membership in the checked candidate set. -/
@[simp]
theorem mem_checkedCandidates [DecidableEq ι] (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ) (Q : (ι → ℤ) → Prop) [DecidablePred Q]
    (z : ι → ℤ) :
    z ∈ checkedCandidates A b E f L U Q ↔
      z ∈ Finset.Icc L U ∧ Feasible A b E f (Int.cast ∘ z : ι → ℚ) ∧ Q z := by
  simp only [checkedCandidates, Finset.mem_filter]

/-- Complete bounds make the finite filter exhaustive for all integer solutions satisfying `Q`. -/
theorem mem_checkedCandidates_iff_of_completeBounds (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    (lamU lamL : ι → ρ → ℚ) (muU muL : ι → σ → ℚ)
    [DecidableEq ι]
    (hb : CompleteBounds A b E f L U lamU lamL muU muL)
    (Q : (ι → ℤ) → Prop) [DecidablePred Q] (z : ι → ℤ) :
    z ∈ checkedCandidates A b E f L U Q ↔ Feasible A b E f (Int.cast ∘ z : ι → ℚ) ∧ Q z := by
  rw [mem_checkedCandidates]
  constructor
  · exact fun hz => hz.2
  · exact fun hz => ⟨mem_Icc_of_completeBounds A b E f L U lamU lamL muU muL hb z hz.1, hz⟩

/-- Every admissible actual key lies in the exact checked candidate set. -/
theorem key_mem_checkedCandidates {X : Type*} (Adm : X → Prop)
    (key : X → ι → ℤ) (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    (lamU lamL : ι → ρ → ℚ) (muU muL : ι → σ → ℚ)
    [DecidableEq ι]
    (hb : CompleteBounds A b E f L U lamU lamL muU muL)
    (houter : ∀ F, Adm F → Feasible A b E f (Int.cast ∘ key F : ι → ℚ))
    (Q : (ι → ℤ) → Prop) [DecidablePred Q] (hQ : ∀ F, Adm F → Q (key F)) :
    ∀ F, Adm F → key F ∈ checkedCandidates A b E f L U Q := by
  intro F hF
  rw [mem_checkedCandidates_iff_of_completeBounds A b E f L U lamU lamL muU muL hb]
  exact ⟨houter F hF, hQ F hF⟩

/-- A finite orbit cover of checked candidates covers every admissible actual key. -/
theorem exists_smul_eq_key_of_cover {X : Type*} (Adm : X → Prop)
    (key : X → ι → ℤ) (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    (lamU lamL : ι → ρ → ℚ) (muU muL : ι → σ → ℚ)
    [DecidableEq ι]
    (hb : CompleteBounds A b E f L U lamU lamL muU muL)
    (houter : ∀ F, Adm F → Feasible A b E f (Int.cast ∘ key F : ι → ℚ))
    (Q : (ι → ℤ) → Prop) [DecidablePred Q] (hQ : ∀ F, Adm F → Q (key F))
    (G : Subgroup (Equiv.Perm ι)) (R : Finset (ι → ℤ))
    (hcover : ∀ z ∈ checkedCandidates A b E f L U Q, ∃ r ∈ R, ∃ g : G,
      (DomMulAct.mk ((g : Equiv.Perm ι)⁻¹)) • r = z) :
    ∀ F, Adm F → ∃ r ∈ R, ∃ g : G,
      (DomMulAct.mk ((g : Equiv.Perm ι)⁻¹)) • r = key F := by
  intro F hF
  exact hcover (key F)
    (key_mem_checkedCandidates Adm key A b E f L U lamU lamL muU muL hb houter Q hQ F hF)

/-- Stability of an uncertified-box filter under preservation of the box and full predicate. -/
theorem checkedCandidates_stable (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    [DecidableEq ι]
    (Q : (ι → ℤ) → Prop) [DecidablePred Q] (G : Subgroup (Equiv.Perm ι))
    (hB : ∀ g : G, ∀ z ∈ Finset.Icc L U,
      (DomMulAct.mk ((g : Equiv.Perm ι)⁻¹)) • z ∈ Finset.Icc L U)
    (hPQ : ∀ g : G, ∀ z ∈ Finset.Icc L U,
      (Feasible A b E f (Int.cast ∘ z : ι → ℚ) ∧ Q z) ↔
        (Feasible A b E f (Int.cast ∘ ((DomMulAct.mk ((g : Equiv.Perm ι)⁻¹)) • z) : ι → ℚ) ∧
          Q ((DomMulAct.mk ((g : Equiv.Perm ι)⁻¹)) • z))) :
    ∀ g : G, ∀ z ∈ checkedCandidates A b E f L U Q,
      (DomMulAct.mk ((g : Equiv.Perm ι)⁻¹)) • z ∈ checkedCandidates A b E f L U Q := by
  intro g z hz
  rw [mem_checkedCandidates] at hz ⊢
  exact ⟨hB g z hz.1, (hPQ g z hz.1).mp hz.2⟩

/-- Complete bounds supply box membership after preservation of the full filtered predicate. -/
theorem checkedCandidates_stable_of_completeBounds (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    (lamU lamL : ι → ρ → ℚ) (muU muL : ι → σ → ℚ)
    [DecidableEq ι]
    (hb : CompleteBounds A b E f L U lamU lamL muU muL)
    (Q : (ι → ℤ) → Prop) [DecidablePred Q] (G : Subgroup (Equiv.Perm ι))
    (hPQ : ∀ g : G, ∀ z ∈ Finset.Icc L U,
      Feasible A b E f (Int.cast ∘ z : ι → ℚ) ∧ Q z →
        Feasible A b E f (Int.cast ∘ ((DomMulAct.mk ((g : Equiv.Perm ι)⁻¹)) • z) : ι → ℚ) ∧
          Q ((DomMulAct.mk ((g : Equiv.Perm ι)⁻¹)) • z)) :
    ∀ g : G, ∀ z ∈ checkedCandidates A b E f L U Q,
      (DomMulAct.mk ((g : Equiv.Perm ι)⁻¹)) • z ∈ checkedCandidates A b E f L U Q := by
  intro g z hz
  have hz' := (mem_checkedCandidates A b E f L U Q z).mp hz
  have hpq := hPQ g z hz'.1 hz'.2
  exact (mem_checkedCandidates_iff_of_completeBounds A b E f L U lamU lamL muU muL hb _ _).mpr hpq

omit [Fintype ρ] in
/-- If `z r F` has nonnegative real part and lies within the stated affine error bound of the
affine expression in `key F`, then every row `r` satisfies
`∑ j, (-(q r j + e r j)) * (key F j : ℚ) ≤ v r + delta r`. -/
theorem sum_neg_mul_le_of_re_nonneg_of_norm_sub_le {X : Type*} (Adm : X → Prop)
    (key : X → ι → ℤ) (z : ρ → X → ℂ) (q e : Matrix ρ ι ℚ)
    (v delta : ρ → ℚ)
    (hreal : ∀ F, Adm F → ∀ r, 0 ≤ (z r F).re)
    (herr : ∀ F, Adm F → ∀ r,
      ‖z r F - (((∑ j, (q r j : ℝ) * (key F j : ℝ)) + (v r : ℝ) : ℝ) : ℂ)‖ ≤
        (delta r : ℝ) + ∑ j, (e r j : ℝ) * (key F j : ℝ)) :
    ∀ F, Adm F → ∀ r,
      ∑ j, (-(q r j + e r j)) * (key F j : ℚ) ≤ v r + delta r := by
  intro F hF r
  set qs : ℚ := ∑ j, q r j * (key F j : ℚ) with hqs_def
  set es : ℚ := ∑ j, e r j * (key F j : ℚ) with hes_def
  -- The two casts of the rational sums to `ℝ` are the real sums appearing in `herr`.
  have hqs : ((qs : ℚ) : ℝ) = ∑ j, (q r j : ℝ) * (key F j : ℝ) := by
    simp only [hqs_def, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  have hes : ((es : ℚ) : ℝ) = ∑ j, (e r j : ℝ) * (key F j : ℝ) := by
    simp only [hes_def, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  have hre : (z r F).re - ((qs : ℝ) + (v r : ℝ)) ≤ (delta r : ℝ) + (es : ℝ) := by
    calc
      _ ≤ ‖z r F - (((qs : ℝ) + (v r : ℝ) : ℝ) : ℂ)‖ := by
        simpa using Complex.re_le_norm (z r F - (((qs : ℝ) + (v r : ℝ) : ℝ) : ℂ))
      _ ≤ _ := by rw [hqs, hes]; exact herr F hF r
  have hsum : -((qs : ℝ) + (es : ℝ)) ≤ (v r : ℝ) + (delta r : ℝ) := by
    linarith [hreal F hF r]
  have hsumQ : -(qs + es) ≤ v r + delta r := by exact_mod_cast hsum
  have hsplit : ∑ j, (-(q r j + e r j)) * (key F j : ℚ) = -(qs + es) := by
    rw [hqs_def, hes_def]
    simp only [neg_mul, add_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [hsplit]
  exact hsumQ

/-- An upper witness forces its objective to be nonpositive on every recession direction,
even when the system has no feasible point. For `c = Pi.single t 1`, `single_one_dotProduct`
reduces the conclusion to `dir t ≤ 0`, ruling out a positive direction at `t`. -/
theorem UpperWitness.recession_nonpos
    {A : Matrix ρ ι ℚ} {b : ρ → ℚ} {E : Matrix σ ι ℚ} {f : σ → ℚ}
    {c : ι → ℚ} {u : ℚ} {lam : ρ → ℚ} {mu : σ → ℚ}
    (h : UpperWitness A b E f c u lam mu) {dir : ι → ℚ}
    (hA : A *ᵥ dir ≤ 0) (hE : E *ᵥ dir = 0) : c ⬝ᵥ dir ≤ 0 := by
  simpa only [h.2.1, dotProduct_zero, add_zero] using
    Matrix.vecMul_add_vecMul_dotProduct_le mu h.1 hA hE

omit [Fintype ρ] [Fintype σ] in
/-- A positive coordinate of a feasible recession ray is unbounded from a feasible base point. -/
theorem recession_ray_unbounded (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (x0 dir : ι → ℚ) (t : ι)
    (hx : Feasible A b E f x0) (hA : A *ᵥ dir ≤ 0) (hE : E *ᵥ dir = 0)
    (ht : 0 < dir t) :
    (∀ s : ℚ, 0 ≤ s → Feasible A b E f (x0 + s • dir)) ∧
      ∀ M : ℚ, ∃ s : ℚ, 0 ≤ s ∧ M < (x0 + s • dir) t := by
  constructor
  · intro s hs
    refine ⟨?_, ?_⟩
    · rw [mulVec_add, mulVec_smul, ← add_zero b]
      exact add_le_add hx.1 (smul_nonpos_of_nonneg_of_nonpos hs hA)
    · rw [mulVec_add, mulVec_smul, hx.2, hE, smul_zero, add_zero]
  · intro M
    refine ⟨(|M - x0 t| + 1) / dir t, div_nonneg (by positivity) ht.le, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ ht.ne']
    linarith [le_abs_self (M - x0 t)]

omit [Fintype ι] in
/-- Actual targets are precisely translates of independently verified representative lifts. -/
theorem target_iff_orbit_of_verified_lift {X G : Type*}
    [Group G] [MulAction G X] [MulAction G (ι → ℤ)]
    (Target : X → Prop) (key : X → ι → ℤ) (C R : Finset (ι → ℤ))
    (lift : (r : ι → ℤ) → r ∈ R → X)
    (hNoLoss : ∀ x, Target x → key x ∈ C)
    (hCover : ∀ c ∈ C, ∃ (r : ι → ℤ) (_hr : r ∈ R) (g : G), g • r = c)
    (hStable : ∀ (g : G) x, Target x → Target (g • x))
    (hEquivariant : ∀ (g : G) x, Target x → key (g • x) = g • key x)
    (hInjective : ∀ x y, Target x → Target y → key x = key y → x = y)
    (hLiftTarget : ∀ (r : ι → ℤ) (hr : r ∈ R), Target (lift r hr))
    (hLiftKey : ∀ (r : ι → ℤ) (hr : r ∈ R), key (lift r hr) = r)
    (x : X) :
    Target x ↔ ∃ (r : ι → ℤ) (hr : r ∈ R) (g : G), x = g • lift r hr := by
  constructor
  · intro hx
    obtain ⟨r, hr, g, hg⟩ := hCover (key x) (hNoLoss x hx)
    refine ⟨r, hr, g, hInjective x (g • lift r hr) hx (hStable g _ (hLiftTarget r hr)) ?_⟩
    rw [hEquivariant g _ (hLiftTarget r hr), hLiftKey r hr, hg]
  · rintro ⟨r, hr, g, rfl⟩
    exact hStable g _ (hLiftTarget r hr)

end TauCeti.FiniteLinearConstraintCertificates
