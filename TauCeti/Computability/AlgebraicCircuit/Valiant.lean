/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Computability.AlgebraicCircuit.Basic
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.Polynomial.Eval.Monotone

/-!
# Valiant's classes VP and VNP

A family of polynomials `f : PolyFamily R` has, for each `n : ℕ`, a number of variables
`f.nvars n` and a polynomial `f.poly n` in the variables `Fin (f.nvars n)`. Valiant's class
`VP R` consists of the families for which one polynomial `p` with natural coefficients bounds,
at every `n`, the number of variables, the total degree, and the number of gates of a circuit
computing the `n`-th member. The bounds by a `Polynomial ℕ` follow Mathlib's polynomial-time
Turing machines (`Turing.TM2ComputableInPolyTime`).

The class `VNP R` consists of the families obtained from one in `VP R` by a subset sum: the
`n`-th member is `subsetSum g` for the `n`-th member `g` of the family in `VP R`, in
`f.nvars n + r` variables. For each subset `S` of the last `r` variables, `subsetSum g` sets the
variables of `S` to `1` and the other `r - |S|` to `0`, and it adds the `2 ^ r` results. This is
a sum of substitutions into one polynomial, unrelated to Mathlib's `Finset.subsetSum`.

## Main declarations

* `TauCeti.subsetSum`: the sum of the substitutions of the `0`/`1` values for the last `r`
  variables, as an `R`-linear map.
* `TauCeti.PolyFamily`: families of polynomials indexed by `ℕ`.
* `TauCeti.VP`, `TauCeti.VNP`: Valiant's classes.
* `TauCeti.mem_VP_of_projection`: `VP` is closed under projections with polynomially bounded
  indices and variable counts.
* `TauCeti.VP_subset_VNP`: every family in `VP R` is in `VNP R`.
* `TauCeti.mem_VNP_of_subsetSum`: `VNP` is closed under subset sums, by
  `TauCeti.subsetSum_subsetSum`.
* `TauCeti.mem_VNP_of_projection`: `VNP` is closed under projections with polynomially bounded
  indices and variable counts, by `TauCeti.aeval_subsetSum`.

## References

* P. Bürgisser, *Completeness classes in algebraic complexity theory*, arXiv:2406.06217v1
  (2024), Def. 2.9, p. 6, and Def. 2.25, p. 12 (over a field).
* R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*, version 9.0.3,
  Def. 3.1, p. 25, and Def. 3.2, p. 27.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti

universe v

variable {R : Type v} [CommSemiring R]

section SubsetSum

variable {m r : ℕ}

/-- The subset sum of a polynomial in `m + r` variables: for every subset `S` of the last `r`
variables, those in `S` are set to `1` and the other `r - |S|` to `0`, and the `2 ^ r` results,
polynomials in the first `m` variables, are added. -/
def subsetSum : MvPolynomial (Fin (m + r)) R →ₗ[R] MvPolynomial (Fin m) R :=
  ∑ S : Finset (Fin r), (aeval (Fin.append X fun i ↦ if i ∈ S then 1 else 0)).toLinearMap

theorem subsetSum_apply (g : MvPolynomial (Fin (m + r)) R) :
    subsetSum g = ∑ S : Finset (Fin r), aeval (Fin.append X fun i ↦ if i ∈ S then 1 else 0) g := by
  simp [subsetSum]

/-- With no summed variables the subset sum is the identity. -/
@[simp]
theorem subsetSum_eq_self (g : MvPolynomial (Fin (m + 0)) R) : subsetSum g = g := by
  rw [subsetSum_apply, Fintype.sum_unique]
  convert aeval_X_left_apply g
  exact Fin.append_right_nil _ _ rfl

/-- The subset sum of a constant `a` is `2 ^ r * C a`, one copy of `C a` for each subset of the
summed variables. -/
@[simp]
theorem subsetSum_C (a : R) : subsetSum (C a : MvPolynomial (Fin (m + r)) R) = 2 ^ r * C a := by
  simp [subsetSum_apply, Fintype.card_finset]

/-- The subset sum of `1` is `2 ^ r`, the number of subsets of the summed variables. -/
@[simp]
theorem subsetSum_one : subsetSum (1 : MvPolynomial (Fin (m + r)) R) = 2 ^ r := by
  simpa using subsetSum_C (m := m) (r := r) (1 : R)

/-- Two successive subset sums over the last `r` and then the last `t` variables
equal one subset sum over the last `t + r` variables. -/
theorem subsetSum_subsetSum {t : ℕ}
    (p : MvPolynomial (Fin ((m + t) + r)) R) :
    subsetSum (subsetSum p : MvPolynomial (Fin (m + t)) R) =
      subsetSum (rename (finCongr (Nat.add_assoc m t r)) p) := by
  let e : Finset (Fin t) × Finset (Fin r) ≃ Finset (Fin (t + r)) :=
    Finset.sumEquiv.symm.toEquiv.trans finSumFinEquiv.finsetCongr
  rw [subsetSum_apply]
  simp only [subsetSum_apply, map_sum]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  rw [comp_aeval_apply, aeval_rename]
  have hsplit :
      (fun i ↦ if i ∈ e (S, T) then (1 : MvPolynomial (Fin m) R) else 0) =
        Fin.append (fun i ↦ if i ∈ S then 1 else 0) (fun i ↦ if i ∈ T then 1 else 0) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp [e, Finset.mem_map_equiv]
  rw [hsplit]
  congr 2
  refine Eq.trans ?_ (Fin.append_assoc _ _ _)
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left, aeval_X]
  · by_cases hj : j ∈ T <;> simp [hj]

/-- A substitution `σ` for the kept variables commutes with the subset sum: applied after it,
`σ` equals the subset sum of the substitution that sends the kept variables to `σ`, renamed into
the first `k` of `k + r` variables, and fixes the summed ones. -/
theorem aeval_subsetSum {k : ℕ} (σ : Fin m → MvPolynomial (Fin k) R)
    (p : MvPolynomial (Fin (m + r)) R) :
    aeval σ (subsetSum p) =
      subsetSum (aeval (Fin.append (fun i ↦ rename (Fin.castAdd r) (σ i))
        fun j ↦ X (Fin.natAdd k j)) p) := by
  simp only [subsetSum_apply, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [comp_aeval_apply, comp_aeval_apply]
  refine congrArg (aeval · p) (funext fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i)
  · simp [aeval_rename, Function.comp_def, aeval_X_left_apply]
  · by_cases hj : j ∈ S <;> simp [hj]

end SubsetSum

/-- A family of polynomials over `R`: for each `n : ℕ`, a number `nvars n` of variables and a
polynomial `poly n` in the variables `Fin (nvars n)`. -/
structure PolyFamily (R : Type v) [CommSemiring R] where
  /-- The number of variables of the `n`-th member. -/
  nvars : ℕ → ℕ
  /-- The `n`-th member. -/
  poly : ∀ n, MvPolynomial (Fin (nvars n)) R

/-- Valiant's class `VP R`: one polynomial `p` with natural coefficients bounds, at every `n`,
the number of variables of the `n`-th member, its total degree, and the number of gates of a
circuit computing it. -/
def VP (R : Type v) [CommSemiring R] : Set (PolyFamily R) :=
  {f | ∃ p : Polynomial ℕ, ∀ n, f.nvars n ≤ p.eval n ∧ (f.poly n).totalDegree ≤ p.eval n ∧
    Computes (f.poly n) (p.eval n)}

/-- Valiant's class `VNP R`: the families `f` for which some family `g` in `VP R` has, at every
`n`, `f.nvars n + r` variables for some `r`, and the subset sum of its `n`-th member over the last
`r` variables is the `n`-th member of `f`. -/
def VNP (R : Type v) [CommSemiring R] : Set (PolyFamily R) :=
  {f | ∃ g ∈ VP R, ∀ n, ∃ (r : ℕ) (h : g.nvars n = f.nvars n + r),
    f.poly n = subsetSum (rename (finCongr h) (g.poly n))}

theorem mem_VP_iff {f : PolyFamily R} :
    f ∈ VP R ↔ ∃ p : Polynomial ℕ, ∀ n, f.nvars n ≤ p.eval n ∧
      (f.poly n).totalDegree ≤ p.eval n ∧ Computes (f.poly n) (p.eval n) :=
  Iff.rfl

theorem mem_VNP_iff {f : PolyFamily R} :
    f ∈ VNP R ↔ ∃ g ∈ VP R, ∀ n, ∃ (r : ℕ) (h : g.nvars n = f.nvars n + r),
      f.poly n = subsetSum (rename (finCongr h) (g.poly n)) :=
  Iff.rfl

/-- A projection of a family in `VP` is in `VP` if the reindexing and the new variable count
are polynomially bounded. Each substitution entry is a variable or a constant
(`IsProjEntry`). See Bürgisser, *Completeness classes in algebraic complexity theory*,
Definitions 2.15–2.16 and §3.1. -/
theorem mem_VP_of_projection {f g : PolyFamily R} (hg : g ∈ VP R)
    {p : Polynomial ℕ} {q : ℕ → ℕ} (hq : ∀ n, q n ≤ p.eval n)
    (hvars : ∀ n, f.nvars n ≤ p.eval n)
    {σ : ∀ n, Fin (g.nvars (q n)) → MvPolynomial (Fin (f.nvars n)) R}
    (hσ : ∀ n i, IsProjEntry (σ n i)) (hf : ∀ n, f.poly n = aeval (σ n) (g.poly (q n))) :
    f ∈ VP R := by
  obtain ⟨b, hb⟩ := mem_VP_iff.mp hg
  refine mem_VP_iff.mpr ⟨b.comp p + p, fun n ↦ ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_comp]
  have hbound : b.eval (q n) ≤ b.eval (p.eval n) + p.eval n :=
    (b.eval_monotone (hq n)).trans (Nat.le_add_right _ _)
  have hdegree : (aeval (σ n) (g.poly (q n))).totalDegree ≤ (g.poly (q n)).totalDegree :=
    (totalDegree_aeval_le (D := 1) (g.poly (q n))
      (fun i _ ↦ (hσ n i).totalDegree_le)).trans_eq (mul_one _)
  obtain ⟨_, hdeg, hcomp⟩ := hb (q n)
  refine ⟨(hvars n).trans (Nat.le_add_left _ _), ?_⟩
  rw [hf n]
  exact ⟨hdegree.trans (hdeg.trans hbound), (hcomp.aeval (hσ n)).mono hbound⟩

/-- Every family in `VP R` is in `VNP R`: it is its own subset sum over no variables. -/
theorem VP_subset_VNP : VP R ⊆ VNP R :=
  fun f hf ↦ ⟨f, hf, fun n ↦ ⟨0, rfl, by simp [finCongr_refl, rename_id]⟩⟩

/-- The subset sum of a family `g ∈ VNP R` over the last `t n` variables at each
index `n` belongs to `VNP R`. -/
theorem mem_VNP_of_subsetSum {f g : PolyFamily R} {t : ℕ → ℕ} (hg : g ∈ VNP R)
    (hvars : ∀ n, g.nvars n = f.nvars n + t n)
    (hf : ∀ n, f.poly n = subsetSum (rename (finCongr (hvars n)) (g.poly n))) :
    f ∈ VNP R := by
  obtain ⟨w, hw, hsum⟩ := mem_VNP_iff.mp hg
  refine mem_VNP_iff.mpr ⟨w, hw, fun n ↦ ?_⟩
  obtain ⟨r, hr, hpoly⟩ := hsum n
  have step {k ℓ : ℕ} (hk : k = f.nvars n + t n) (hℓ : ℓ = k + r)
      (hcount : ℓ = f.nvars n + (t n + r)) (p : MvPolynomial (Fin ℓ) R) :
      subsetSum (rename (finCongr hk) (subsetSum (rename (finCongr hℓ) p))) =
        subsetSum (rename (finCongr hcount) p) := by
    subst hk hℓ
    simp only [finCongr_refl, Equiv.coe_refl, rename_id, AlgHom.id_apply,
      subsetSum_subsetSum]
  have hcount : w.nvars n = f.nvars n + (t n + r) := by
    have hvars_n := hvars n
    omega
  refine ⟨t n + r, hcount, ?_⟩
  rw [hf n, hpoly]
  exact step (hvars n) hr hcount (w.poly n)

/-- A projection of a family in `VNP` is in `VNP` if the reindexing and the new variable count
are polynomially bounded. Each substitution entry is a variable or a constant
(`IsProjEntry`). See Bürgisser, *Completeness classes in algebraic complexity theory*,
Definitions 2.15–2.16 and §3.1. -/
theorem mem_VNP_of_projection {f g : PolyFamily R} (hg : g ∈ VNP R)
    {p : Polynomial ℕ} {q : ℕ → ℕ} (hq : ∀ n, q n ≤ p.eval n)
    (hvars : ∀ n, f.nvars n ≤ p.eval n)
    {σ : ∀ n, Fin (g.nvars (q n)) → MvPolynomial (Fin (f.nvars n)) R}
    (hσ : ∀ n i, IsProjEntry (σ n i)) (hf : ∀ n, f.poly n = aeval (σ n) (g.poly (q n))) :
    f ∈ VNP R := by
  obtain ⟨w, hw, hsum⟩ := mem_VNP_iff.mp hg
  choose r hr hpoly using hsum
  obtain ⟨b, hb⟩ := mem_VP_iff.mp hw
  -- The new witness substitutes `σ n` for the kept variables of `w.poly (q n)` and keeps the
  -- `r (q n)` summed ones; by `aeval_subsetSum` its subset sum is `f.poly n`.
  let τ (n : ℕ) : Fin (g.nvars (q n) + r (q n)) → MvPolynomial (Fin (f.nvars n + r (q n))) R :=
    Fin.append (fun i ↦ rename (Fin.castAdd (r (q n))) (σ n i)) fun j ↦ X (Fin.natAdd _ j)
  have hτ (n : ℕ) (i : Fin (g.nvars (q n) + r (q n))) : IsProjEntry (τ n i) := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · simpa [τ] using (hσ n i).rename _
    · simp [τ]
  let w' : PolyFamily R := ⟨fun n ↦ f.nvars n + r (q n),
    fun n ↦ aeval (τ n ∘ finCongr (hr (q n))) (w.poly (q n))⟩
  have hw' : w' ∈ VP R := by
    refine mem_VP_of_projection (p := p + b.comp p) hw (fun n ↦ ?_) (fun n ↦ ?_)
      (fun n i ↦ hτ n _) (fun n ↦ rfl)
    · rw [Polynomial.eval_add]
      exact (hq n).trans (Nat.le_add_right _ _)
    · have hr_le : r (q n) ≤ b.eval (p.eval n) :=
        calc r (q n) ≤ w.nvars (q n) := by rw [hr (q n)]; exact Nat.le_add_left _ _
          _ ≤ b.eval (q n) := (hb (q n)).1
          _ ≤ b.eval (p.eval n) := b.eval_monotone (hq n)
      simp only [w', Polynomial.eval_add, Polynomial.eval_comp]
      exact Nat.add_le_add (hvars n) hr_le
  refine mem_VNP_iff.mpr ⟨w', hw', fun n ↦ ⟨r (q n), rfl, ?_⟩⟩
  simp only [finCongr_refl, Equiv.coe_refl, rename_id, AlgHom.id_apply]
  rw [hf n, hpoly (q n), aeval_subsetSum, aeval_rename]

end TauCeti
