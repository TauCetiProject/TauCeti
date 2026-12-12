/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Cone.Farkas
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.Basic

/-!
# Finite rational witnesses, integer boxes, and actual-key coverage

This file provides exact finite validators and the transport lemmas used to turn complete
rational bounds into an exhaustive integer search.  The final orbit statement is deliberately
conditional on independently verified actual lifts, stability, equivariance, and injectivity;
it does not construct any of those application-specific inputs.

The declarations implement the acceptance interfaces in
`FiniteLinearConstraintCertificates` of the Tau Ceti roadmap.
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
theorem checkFeasible_iff (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (x : ι → ℚ) :
    checkFeasible A b E f x = true ↔ Feasible A b E f x := by
  simp [checkFeasible]

/-- Boolean upper-witness validation agrees with the proposition it checks. -/
theorem checkUpper_iff (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (c : ι → ℚ) (u : ℚ) (lam : ρ → ℚ) (mu : σ → ℚ) :
    checkUpper A b E f c u lam mu = true ↔ UpperWitness A b E f c u lam mu := by
  simp [checkUpper]

/-- A validated upper witness bounds its objective on every feasible point. -/
theorem checkUpper_sound (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (c : ι → ℚ) (u : ℚ) (lam : ρ → ℚ) (mu : σ → ℚ)
    (h : checkUpper A b E f c u lam mu = true) (x : ι → ℚ)
    (hx : Feasible A b E f x) : c ⬝ᵥ x ≤ u := by
  obtain ⟨hlam, hc, hu⟩ := (checkUpper_iff A b E f c u lam mu).mp h
  rw [← hc]
  exact (Matrix.vecMul_add_vecMul_dotProduct_le mu hlam hx.1 hx.2).trans hu

/-- Coordinatewise embedding of an integer vector into a rational vector. -/
def integerCast (z : ι → ℤ) : ι → ℚ := fun j => (z j : ℚ)

/-- The finite product of coordinatewise closed integer intervals. -/
noncomputable def integerBox [DecidableEq ι] (L U : ι → ℤ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun j => Finset.Icc (L j) (U j))

/-- Complete coordinatewise upper and lower witnesses with integer endpoints. -/
def CompleteBounds [DecidableEq ι] (A : Matrix ρ ι ℚ) (b : ρ → ℚ) (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (L U : ι → ℤ) (lamU lamL : ι → ρ → ℚ)
    (muU muL : ι → σ → ℚ) : Prop :=
  ∀ j, UpperWitness A b E f (Pi.single j 1) (U j : ℚ) (lamU j) (muU j) ∧
    UpperWitness A b E f (-(Pi.single j 1)) (-(L j : ℚ)) (lamL j) (muL j)

/-- Complete witnesses put every integer solution in the product box. -/
theorem integer_solution_mem_box (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    (lamU lamL : ι → ρ → ℚ) (muU muL : ι → σ → ℚ)
    [DecidableEq ι]
    (hb : CompleteBounds A b E f L U lamU lamL muU muL)
    (z : ι → ℤ) (hz : Feasible A b E f (integerCast z)) :
    z ∈ integerBox L U := by
  classical
  simp only [integerBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  obtain ⟨⟨hU0, hU1, hU2⟩, ⟨hL0, hL1, hL2⟩⟩ := hb j
  have hU := (Matrix.vecMul_add_vecMul_dotProduct_le (muU j) hU0 hz.1 hz.2).trans hU2
  have hL := (Matrix.vecMul_add_vecMul_dotProduct_le (muL j) hL0 hz.1 hz.2).trans hL2
  rw [hU1] at hU
  rw [hL1] at hL
  have hU' : (z j : ℚ) ≤ U j := by
    simpa [integerCast, dotProduct, Pi.single_apply] using hU
  have hL' : (L j : ℚ) ≤ z j := by
    have : -(z j : ℚ) ≤ -(L j : ℚ) := by
      simpa [integerCast, dotProduct, Pi.single_apply] using hL
    linarith
  exact ⟨by exact_mod_cast hL', by exact_mod_cast hU'⟩

/-- The integer box filtered by rational feasibility and an exact auxiliary predicate. -/
noncomputable def checkedCandidates [DecidableEq ι] (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ)
    (f : σ → ℚ) (L U : ι → ℤ) (Q : (ι → ℤ) → Prop) [DecidablePred Q] :
    Finset (ι → ℤ) :=
  (integerBox L U).filter (fun z => Feasible A b E f (integerCast z) ∧ Q z)

/-- Complete bounds make the finite filter exhaustive for all integer solutions satisfying `Q`. -/
theorem mem_checkedCandidates_iff (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    (lamU lamL : ι → ρ → ℚ) (muU muL : ι → σ → ℚ)
    [DecidableEq ι]
    (hb : CompleteBounds A b E f L U lamU lamL muU muL)
    (Q : (ι → ℤ) → Prop) [DecidablePred Q] (z : ι → ℤ) :
    z ∈ checkedCandidates A b E f L U Q ↔ Feasible A b E f (integerCast z) ∧ Q z := by
  simp only [checkedCandidates, Finset.mem_filter]
  constructor
  · exact fun hz => hz.2
  · exact fun hz => ⟨integer_solution_mem_box A b E f L U lamU lamL muU muL hb z hz.1, hz⟩

/-- Every admissible actual key lies in the exact checked candidate set. -/
theorem actual_key_mem_checked_candidates {X : Type*} (Adm : X → Prop)
    (key : X → ι → ℤ) (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    (lamU lamL : ι → ρ → ℚ) (muU muL : ι → σ → ℚ)
    [DecidableEq ι]
    (hb : CompleteBounds A b E f L U lamU lamL muU muL)
    (houter : ∀ F, Adm F → Feasible A b E f (integerCast (key F)))
    (Q : (ι → ℤ) → Prop) [DecidablePred Q] (hQ : ∀ F, Adm F → Q (key F))
    (C : Finset (ι → ℤ)) (hC : C = checkedCandidates A b E f L U Q) :
    ∀ F, Adm F → key F ∈ C := by
  intro F hF
  rw [hC, mem_checkedCandidates_iff A b E f L U lamU lamL muU muL hb]
  exact ⟨houter F hF, hQ F hF⟩

/-- Inverse precomposition by a permutation. -/
def permute (g : Equiv.Perm ι) (z : ι → ℤ) : ι → ℤ := fun j => z (g⁻¹ j)

/-- A finite orbit cover of checked candidates covers every admissible actual key. -/
theorem actual_key_orbit_covered {X : Type*} (Adm : X → Prop)
    (key : X → ι → ℤ) (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    (lamU lamL : ι → ρ → ℚ) (muU muL : ι → σ → ℚ)
    [DecidableEq ι]
    (hb : CompleteBounds A b E f L U lamU lamL muU muL)
    (houter : ∀ F, Adm F → Feasible A b E f (integerCast (key F)))
    (Q : (ι → ℤ) → Prop) [DecidablePred Q] (hQ : ∀ F, Adm F → Q (key F))
    (C : Finset (ι → ℤ)) (hC : C = checkedCandidates A b E f L U Q)
    (G : Subgroup (Equiv.Perm ι)) (R : Finset (ι → ℤ))
    (hcover : ∀ z ∈ C, ∃ r ∈ R, ∃ g : G, permute g r = z) :
    ∀ F, Adm F → ∃ r ∈ R, ∃ g : G, permute g r = key F := by
  intro F hF
  exact hcover (key F)
    (actual_key_mem_checked_candidates Adm key A b E f L U lamU lamL muU muL hb houter Q hQ C
      hC F hF)

/-- Stability of an uncertified-box filter under preservation of the box and full predicate. -/
theorem checkedCandidates_stable (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    [DecidableEq ι]
    (Q : (ι → ℤ) → Prop) [DecidablePred Q] (G : Subgroup (Equiv.Perm ι))
    (hB : ∀ g : G, ∀ z ∈ integerBox L U, permute g z ∈ integerBox L U)
    (hPQ : ∀ g : G, ∀ z ∈ integerBox L U,
      (Feasible A b E f (integerCast z) ∧ Q z) ↔
        (Feasible A b E f (integerCast (permute g z)) ∧ Q (permute g z))) :
    ∀ g : G, ∀ z ∈ checkedCandidates A b E f L U Q,
      permute g z ∈ checkedCandidates A b E f L U Q := by
  intro g z hz
  simp only [checkedCandidates, Finset.mem_filter] at hz ⊢
  exact ⟨hB g z hz.1, (hPQ g z hz.1).mp hz.2⟩

/-- Complete bounds supply box membership after preservation of the full filtered predicate. -/
theorem checkedCandidates_stable_of_completeBounds (A : Matrix ρ ι ℚ) (b : ρ → ℚ)
    (E : Matrix σ ι ℚ) (f : σ → ℚ) (L U : ι → ℤ)
    (lamU lamL : ι → ρ → ℚ) (muU muL : ι → σ → ℚ)
    [DecidableEq ι]
    (hb : CompleteBounds A b E f L U lamU lamL muU muL)
    (Q : (ι → ℤ) → Prop) [DecidablePred Q] (G : Subgroup (Equiv.Perm ι))
    (hPQ : ∀ g : G, ∀ z ∈ integerBox L U,
      Feasible A b E f (integerCast z) ∧ Q z →
        Feasible A b E f (integerCast (permute g z)) ∧ Q (permute g z)) :
    ∀ g : G, ∀ z ∈ checkedCandidates A b E f L U Q,
      permute g z ∈ checkedCandidates A b E f L U Q := by
  intro g z hz
  simp only [checkedCandidates, Finset.mem_filter] at hz ⊢
  have hpq := hPQ g z hz.1 hz.2
  exact ⟨integer_solution_mem_box A b E f L U lamU lamL muU muL hb _ hpq.1, hpq⟩

omit [Fintype ρ] in
/-- Actual-relative affine estimates give rational outer inequalities for integer keys. -/
theorem actual_relative_affine_outer {X : Type*} (Adm : X → Prop)
    (key : X → ι → ℤ) (z : ρ → X → ℂ) (q e : Matrix ρ ι ℚ)
    (v delta : ρ → ℚ)
    (hreal : ∀ F, Adm F → ∀ r, 0 ≤ (z r F).re)
    (herr : ∀ F, Adm F → ∀ r,
      ‖z r F - (((∑ j, (q r j : ℝ) * (key F j : ℝ)) + (v r : ℝ) : ℝ) : ℂ)‖ ≤
        (delta r : ℝ) + ∑ j, (e r j : ℝ) * (key F j : ℝ)) :
    ∀ F, Adm F → ∀ r,
      ∑ j, (-(q r j + e r j)) * (key F j : ℚ) ≤ v r + delta r := by
  intro F hF r
  let qs : ℚ := ∑ j, q r j * (key F j : ℚ)
  let es : ℚ := ∑ j, e r j * (key F j : ℚ)
  have hre : (z r F).re - ((qs : ℝ) + (v r : ℝ)) ≤ (delta r : ℝ) + (es : ℝ) := by
    calc
      _ ≤ |(z r F).re - ((qs : ℝ) + (v r : ℝ))| := le_abs_self _
      _ = |(z r F - ((((qs : ℝ) + (v r : ℝ)) : ℝ) : ℂ)).re| := by simp
      _ ≤ ‖z r F - ((((qs : ℝ) + (v r : ℝ)) : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ _ := by simpa [qs, es] using herr F hF r
  have hsum : -((qs : ℝ) + (es : ℝ)) ≤ (v r : ℝ) + (delta r : ℝ) := by
    linarith [hreal F hF r]
  have hsumQ : -(qs + es) ≤ v r + delta r := by exact_mod_cast hsum
  simpa [qs, es, add_mul, Finset.sum_add_distrib] using hsumQ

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
