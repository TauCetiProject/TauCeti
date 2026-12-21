/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Data.ENat.Lattice
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Algorithms, minimal errors and information complexity

In information-based complexity, a solution operator `S : E → G` is approximated on a set
`F ⊆ E` of problem elements from `n` pieces of information: an algorithm is a composition
`φ ∘ N` of the information map `N f = (L₁ f, …, Lₙ f)`, with continuous linear functionals `Lᵢ`
from a class `Λ`, and an arbitrary map `φ : ℝⁿ → G`. Its worst-case error is
`sup_{f ∈ F} ‖S f - φ (N f)‖`, the minimal error `e(n)` is the infimum of the worst-case errors of
all such algorithms, the initial error is `sup_{f ∈ F} ‖S f‖`, and the information complexity
`n(ε)` is the least `n` with an algorithm of error at most `ε`. Errors are `ℝ≥0∞`-valued and
information complexities `ℕ∞`-valued, so that an empty infimum is `⊤`.

The minimal error is an infimum that need not be attained: `e(n) ≤ ε` does not give an algorithm
with error at most `ε`, whereas `n(ε) ≤ n` does (`TauCeti.informationComplexity_le_iff`). The two
are compared by `TauCeti.informationComplexity_le_of_minimalError_lt` and
`TauCeti.minimalError_le_of_informationComplexity_le`.

## Main definitions

* `TauCeti.algorithmError S F L φ`: the worst-case error of the algorithm `φ ∘ N`.
* `TauCeti.minimalError S F Λ n`: the minimal error `e(n)` of algorithms using `n` functionals
  from `Λ`.
* `TauCeti.initialError S F`: the initial error `sup_{f ∈ F} ‖S f‖`.
* `TauCeti.informationComplexity S F Λ ε`: the information complexity `n(ε)`.

## Main results

* `TauCeti.minimalError_le_algorithmError`, `TauCeti.le_minimalError_iff`,
  `TauCeti.informationComplexity_le`: the basic comparisons.
* `TauCeti.informationComplexity_le_iff`, `TauCeti.lt_informationComplexity_iff`,
  `TauCeti.informationComplexity_eq_top_iff`: `n(ε)` in terms of algorithms.
* `TauCeti.informationComplexity_le_of_minimalError_lt`,
  `TauCeti.minimalError_le_of_informationComplexity_le`: `e(n) < ε` gives `n(ε) ≤ n`, and
  `n(ε) ≤ n` gives `e(n) ≤ ε` for a nonempty class `Λ`.
* `TauCeti.algorithmError_extend_castLE`, `TauCeti.minimalError_antitone`: an algorithm using `m`
  functionals is one using `n ≥ m` functionals, so for a nonempty class `Λ` the minimal error
  decreases with the number of functionals.
* `TauCeti.informationComplexity_antitone`, `TauCeti.minimalError_le_of_subset`,
  `TauCeti.informationComplexity_le_of_subset`: monotonicity in the tolerance and in the class.
* `TauCeti.algorithmError_zero`, `TauCeti.minimalError_le_initialError`: when subtraction by zero
  preserves outputs (`SubNegZeroMonoid`), the zero algorithm has the initial error, so
  `e(n) ≤ e(0) ≤ sup_{f ∈ F} ‖S f‖` for a nonempty class `Λ`.
* `TauCeti.initialError_mono`, `TauCeti.algorithmError_mono`, `TauCeti.minimalError_mono`,
  `TauCeti.informationComplexity_mono`: restricting the input set does not increase errors or
  information complexity.
* `TauCeti.minimalError_zero`, `TauCeti.informationComplexity_eq_zero_iff`: with no information,
  algorithms are constant outputs.
* `TauCeti.initialError_inter_ker_le`: for symmetric inputs and an odd solution map, the initial
  error on the measurement kernel is a lower bound for every decoder's worst-case error.
* `ContinuousLinearMap.initialError_closedBall`: the initial error of a bounded linear map on the
  unit ball is its operator norm.

## References

* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008, (4.3)–(4.5),
  p. 90; Theorem 4.2, (4.6), p. 91; (4.49)–(4.50), p. 148.
-/

public section

noncomputable section

open Metric
open scoped ENNReal NNReal

namespace TauCeti

section InitialError

variable {E G : Type*} [ENorm G] {S : E → G} {F : Set E} {c : ℝ≥0∞}

/-- The initial error `sup_{f ∈ F} ‖S f‖`. When subtraction by zero preserves outputs,
`algorithmError_zero` identifies it with the error of the zero algorithm. -/
def initialError (S : E → G) (F : Set E) : ℝ≥0∞ :=
  ⨆ f ∈ F, ‖S f‖ₑ

/-- The defining supremum of the initial error. -/
theorem initialError_def (S : E → G) (F : Set E) : initialError S F = ⨆ f ∈ F, ‖S f‖ₑ :=
  (rfl)

/-- The initial error is at most `c` exactly when `‖S f‖ₑ ≤ c` at every `f ∈ F`. -/
theorem initialError_le_iff : initialError S F ≤ c ↔ ∀ f ∈ F, ‖S f‖ₑ ≤ c := by
  rw [initialError_def, iSup₂_le_iff]

/-- The value `‖S f‖ₑ` at each `f ∈ F` is at most the initial error. -/
theorem enorm_le_initialError {f : E} (hf : f ∈ F) : ‖S f‖ₑ ≤ initialError S F :=
  initialError_le_iff.1 le_rfl f hf

/-- The initial error on an empty input set is zero. -/
@[simp]
theorem initialError_empty (S : E → G) : initialError S ∅ = 0 := by
  simp [initialError_def]

/-- Restricting the input set does not increase the initial error. -/
theorem initialError_mono {F' : Set E} (h : F ⊆ F') : initialError S F ≤ initialError S F' :=
  initialError_le_iff.2 fun _ hf ↦ enorm_le_initialError (h hf)

end InitialError

section Definitions

variable {E G : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E] [Sub G] [ENorm G]

/-- The worst-case error `sup_{f ∈ F} ‖S f - φ (L₁ f, …, Lₙ f)‖` of the algorithm `φ ∘ N` that
uses the functionals `L₁, …, Lₙ`, as an extended nonnegative real. -/
def algorithmError {n : ℕ} (S : E → G) (F : Set E) (L : Fin n → StrongDual ℝ E)
    (φ : (Fin n → ℝ) → G) : ℝ≥0∞ :=
  ⨆ f ∈ F, ‖S f - φ (fun i ↦ L i f)‖ₑ

/-- The minimal worst-case error `e(n)` of the algorithms that use `n` functionals from the class
`Λ`: an infimum that need not be attained, so `e(n) ≤ ε` does not give an algorithm with error at
most `ε`. It is `⊤` when `Λ` is empty and `n ≥ 1`. -/
def minimalError (S : E → G) (F : Set E) (Λ : Set (StrongDual ℝ E)) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (L : Fin n → StrongDual ℝ E) (_ : ∀ i, L i ∈ Λ) (φ : (Fin n → ℝ) → G),
    algorithmError S F L φ

/-- The information complexity `n(ε)`: the least `n` for which some algorithm using `n`
functionals from `Λ` has worst-case error at most `ε`, and `⊤` when there is none. Unlike
`minimalError`, it asks for an actual algorithm attaining the tolerance. The normalized
criterion is `informationComplexity S F Λ (ε * initialError S F)`. -/
def informationComplexity (S : E → G) (F : Set E) (Λ : Set (StrongDual ℝ E)) (ε : ℝ≥0∞) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ L : Fin n → StrongDual ℝ E, (∀ i, L i ∈ Λ) ∧
    ∃ φ : (Fin n → ℝ) → G, algorithmError S F L φ ≤ ε), (n : ℕ∞)

variable {S : E → G} {F : Set E} {Λ Λ' : Set (StrongDual ℝ E)} {m n : ℕ} {ε : ℝ≥0∞}

/-- The defining supremum of the worst-case error. -/
theorem algorithmError_def (S : E → G) (F : Set E) (L : Fin n → StrongDual ℝ E)
    (φ : (Fin n → ℝ) → G) :
    algorithmError S F L φ = ⨆ f ∈ F, ‖S f - φ (fun i ↦ L i f)‖ₑ :=
  (rfl)

/-- The defining infimum of the minimal error. -/
theorem minimalError_def (S : E → G) (F : Set E) (Λ : Set (StrongDual ℝ E)) (n : ℕ) :
    minimalError S F Λ n = ⨅ (L : Fin n → StrongDual ℝ E) (_ : ∀ i, L i ∈ Λ)
      (φ : (Fin n → ℝ) → G), algorithmError S F L φ :=
  (rfl)

/-- The defining infimum of the information complexity. -/
theorem informationComplexity_def (S : E → G) (F : Set E) (Λ : Set (StrongDual ℝ E))
    (ε : ℝ≥0∞) :
    informationComplexity S F Λ ε = ⨅ (n : ℕ) (_ : ∃ L : Fin n → StrongDual ℝ E,
      (∀ i, L i ∈ Λ) ∧ ∃ φ : (Fin n → ℝ) → G, algorithmError S F L φ ≤ ε), (n : ℕ∞) :=
  (rfl)

/-- The worst-case error is at most `c` exactly when the error at every `f ∈ F` is. -/
theorem algorithmError_le_iff {L : Fin n → StrongDual ℝ E} {φ : (Fin n → ℝ) → G} {c : ℝ≥0∞} :
    algorithmError S F L φ ≤ c ↔ ∀ f ∈ F, ‖S f - φ (fun i ↦ L i f)‖ₑ ≤ c := by
  rw [algorithmError_def, iSup₂_le_iff]

/-- Each pointwise residual is bounded by the worst-case error. -/
theorem enorm_sub_le_algorithmError {L : Fin n → StrongDual ℝ E} {φ : (Fin n → ℝ) → G}
    {f : E} (hf : f ∈ F) : ‖S f - φ (fun i ↦ L i f)‖ₑ ≤ algorithmError S F L φ :=
  algorithmError_le_iff.1 le_rfl f hf

/-- Restricting the input set does not increase the worst-case error. -/
theorem algorithmError_mono {F' : Set E} (h : F ⊆ F') (L : Fin n → StrongDual ℝ E)
    (φ : (Fin n → ℝ) → G) : algorithmError S F L φ ≤ algorithmError S F' L φ :=
  algorithmError_le_iff.2 fun _ hf ↦ enorm_sub_le_algorithmError (h hf)

/-- Every algorithm has zero error on an empty input set. -/
@[simp]
theorem algorithmError_empty (S : E → G) (L : Fin n → StrongDual ℝ E)
    (φ : (Fin n → ℝ) → G) : algorithmError S ∅ L φ = 0 := by
  simp [algorithmError_def]

/-- An algorithm using `m ≤ n` functionals is one using `n` functionals: extend `L` along
`Fin.castLE` by any functionals `L₀`, and let the algorithm read only the first `m` values. -/
theorem algorithmError_extend_castLE (h : m ≤ n) (L : Fin m → StrongDual ℝ E)
    (L₀ : Fin n → StrongDual ℝ E) (φ : (Fin m → ℝ) → G) :
    algorithmError S F (Function.extend (Fin.castLE h) L L₀) (fun y ↦ φ (y ∘ Fin.castLE h)) =
      algorithmError S F L φ := by
  simp only [algorithmError_def, Function.comp_def, (Fin.castLE_injective h).extend_apply]

/-- The minimal error is at most the worst-case error of each admissible algorithm. -/
theorem minimalError_le_algorithmError {L : Fin n → StrongDual ℝ E} (hL : ∀ i, L i ∈ Λ)
    (φ : (Fin n → ℝ) → G) : minimalError S F Λ n ≤ algorithmError S F L φ := by
  rw [minimalError_def]
  exact (iInf₂_le L hL).trans (iInf_le _ φ)

/-- On an empty input set the minimal error is zero whenever an admissible algorithm exists. -/
@[simp]
theorem minimalError_empty [Nonempty G] (S : E → G)
    (h : ∃ L : Fin n → StrongDual ℝ E, ∀ i, L i ∈ Λ) : minimalError S ∅ Λ n = 0 := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨g⟩ := ‹Nonempty G›
  exact bot_unique ((minimalError_le_algorithmError hL (fun _ ↦ g)).trans_eq
    (algorithmError_empty S L _))

/-- `c ≤ e(n)` exactly when every admissible algorithm has worst-case error at least `c`. -/
theorem le_minimalError_iff {c : ℝ≥0∞} :
    c ≤ minimalError S F Λ n ↔
      ∀ L : Fin n → StrongDual ℝ E, (∀ i, L i ∈ Λ) → ∀ φ, c ≤ algorithmError S F L φ := by
  simp only [minimalError_def, le_iInf_iff]

/-- The minimal error is strictly below `c` exactly when an admissible algorithm has
worst-case error strictly below `c`. This does not require the infimum to be attained. -/
theorem minimalError_lt_iff {c : ℝ≥0∞} :
    minimalError S F Λ n < c ↔ ∃ L : Fin n → StrongDual ℝ E,
      (∀ i, L i ∈ Λ) ∧ ∃ φ : (Fin n → ℝ) → G, algorithmError S F L φ < c := by
  simp only [minimalError_def, iInf_lt_iff, exists_prop]

/-- With an empty class and a positive budget there is no algorithm, so `e(n + 1) = ⊤`. -/
@[simp]
theorem minimalError_empty_succ : minimalError S F ∅ (n + 1) = ⊤ :=
  top_le_iff.1 <| le_minimalError_iff.2 fun _ hL ↦ (hL 0).elim

/-- Enlarging the class of functionals does not increase the minimal error. -/
theorem minimalError_le_of_subset (h : Λ ⊆ Λ') : minimalError S F Λ' n ≤ minimalError S F Λ n :=
  le_minimalError_iff.2 fun _ hL φ ↦ minimalError_le_algorithmError (fun i ↦ h (hL i)) φ

/-- Restricting the input set does not increase the minimal error. -/
theorem minimalError_mono {F' : Set E} (h : F ⊆ F') :
    minimalError S F Λ n ≤ minimalError S F' Λ n :=
  le_minimalError_iff.2 fun L hL φ ↦
    (minimalError_le_algorithmError hL φ).trans (algorithmError_mono h L φ)

/-- With no information, the minimal error is the infimum of the errors of constant outputs. -/
theorem minimalError_zero : minimalError S F Λ 0 = ⨅ c : G, ⨆ f ∈ F, ‖S f - c‖ₑ := by
  refine le_antisymm (le_iInf fun c ↦ ?_) (le_minimalError_iff.2 fun L _ φ ↦ ?_)
  · simpa only [algorithmError_def] using
      (minimalError_le_algorithmError (L := Fin.elim0) (fun i ↦ i.elim0) (fun _ ↦ c))
  · refine (iInf_le _ (φ Fin.elim0)).trans_eq ?_
    simp only [algorithmError_def, Subsingleton.elim (fun i ↦ L i _) Fin.elim0]

/-- **More information does not hurt.** For a nonempty class `Λ`, an algorithm using `m`
functionals is also one using `n ≥ m` functionals, the others ignored, so `e(n) ≤ e(m)`. -/
theorem minimalError_antitone (hΛ : Λ.Nonempty) : Antitone (minimalError S F Λ) := by
  intro m n hmn
  obtain ⟨ℓ, hℓ⟩ := hΛ
  refine le_minimalError_iff.2 fun L hL φ ↦ ?_
  -- Extend `L` by the constant functional `ℓ`; the values stay in `Λ`.
  have hL' : ∀ i, Function.extend (Fin.castLE hmn) L (fun _ ↦ ℓ) i ∈ Λ := fun i ↦
    Set.range_extend_subset _ _ _ ⟨i, rfl⟩ |>.elim (fun ⟨j, hj⟩ ↦ hj ▸ hL j)
      fun ⟨_, _, hj⟩ ↦ hj ▸ hℓ
  exact (minimalError_le_algorithmError hL' _).trans_eq
    (algorithmError_extend_castLE hmn L (fun _ ↦ ℓ) φ)

/-- An algorithm using `n` functionals from `Λ` with worst-case error at most `ε` gives
`n(ε) ≤ n`. -/
theorem informationComplexity_le {L : Fin n → StrongDual ℝ E} (hL : ∀ i, L i ∈ Λ)
    {φ : (Fin n → ℝ) → G} (h : algorithmError S F L φ ≤ ε) :
    informationComplexity S F Λ ε ≤ n := by
  rw [informationComplexity_def]
  exact iInf₂_le n ⟨L, hL, φ, h⟩

/-- No information is required on an empty input set. -/
@[simp]
theorem informationComplexity_empty [Nonempty G] (S : E → G) (Λ : Set (StrongDual ℝ E))
    (ε : ℝ≥0∞) : informationComplexity S ∅ Λ ε = 0 := by
  obtain ⟨g⟩ := ‹Nonempty G›
  exact bot_unique (informationComplexity_le (L := Fin.elim0) (fun i ↦ i.elim0)
    (φ := fun _ ↦ g) (by simp))

/-- `n(ε) ≤ n` exactly when some algorithm using `m ≤ n` functionals from `Λ` has worst-case
error at most `ε`: a finite information complexity is attained. -/
theorem informationComplexity_le_iff :
    informationComplexity S F Λ ε ≤ n ↔ ∃ m ≤ n, ∃ L : Fin m → StrongDual ℝ E,
      (∀ i, L i ∈ Λ) ∧ ∃ φ : (Fin m → ℝ) → G, algorithmError S F L φ ≤ ε := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm, L, hL, φ, hφ⟩ ↦
    (informationComplexity_le hL hφ).trans (Nat.cast_le.2 hm)⟩
  rw [informationComplexity_def, iInf_subtype'] at h
  -- The infimum over the admissible counts is finite, so the type of counts is nonempty and the
  -- infimum is attained.
  set A := {m : ℕ // ∃ L : Fin m → StrongDual ℝ E, (∀ i, L i ∈ Λ) ∧
    ∃ φ : (Fin m → ℝ) → G, algorithmError S F L φ ≤ ε}
  have : Nonempty A := ENat.iInf_natCast_lt_top.1 (h.trans_lt (ENat.natCast_lt_top n))
  obtain ⟨⟨m, hm⟩, hmin⟩ := ENat.exists_eq_iInf fun x : A ↦ ((x : ℕ) : ℕ∞)
  exact ⟨m, Nat.cast_le.1 (hmin.trans_le h), hm⟩

/-- No information suffices exactly when some constant output attains the tolerance. -/
theorem informationComplexity_eq_zero_iff :
    informationComplexity S F Λ ε = 0 ↔ ∃ c : G, ∀ f ∈ F, ‖S f - c‖ₑ ≤ ε := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, informationComplexity_le_iff]
  constructor
  · rintro ⟨m, hm, L, _, φ, hφ⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    refine ⟨φ Fin.elim0, fun f hf ↦ ?_⟩
    simpa only [Subsingleton.elim (fun i ↦ L i f) Fin.elim0] using
      (algorithmError_le_iff.1 hφ f hf)
  · rintro ⟨c, hc⟩
    exact ⟨0, le_rfl, Fin.elim0, (fun i ↦ i.elim0), (fun _ ↦ c),
      algorithmError_le_iff.2 hc⟩

/-- `n < n(ε)` exactly when every algorithm using `m ≤ n` functionals from `Λ` has worst-case
error greater than `ε`. -/
theorem lt_informationComplexity_iff :
    n < informationComplexity S F Λ ε ↔ ∀ m ≤ n, ∀ L : Fin m → StrongDual ℝ E,
      (∀ i, L i ∈ Λ) → ∀ φ : (Fin m → ℝ) → G, ε < algorithmError S F L φ := by
  simp only [← not_le, informationComplexity_le_iff, not_exists, not_and]

/-- `n(ε) = ⊤` exactly when no algorithm using functionals from `Λ` has worst-case error at most
`ε`. -/
theorem informationComplexity_eq_top_iff :
    informationComplexity S F Λ ε = ⊤ ↔ ∀ (m : ℕ) (L : Fin m → StrongDual ℝ E),
      (∀ i, L i ∈ Λ) → ∀ φ : (Fin m → ℝ) → G, ε < algorithmError S F L φ := by
  simp [informationComplexity_def, iInf_eq_top]

/-- A strict bound `e(n) < ε` on the minimal error gives an algorithm with error below `ε`, so
`n(ε) ≤ n`. -/
theorem informationComplexity_le_of_minimalError_lt (h : minimalError S F Λ n < ε) :
    informationComplexity S F Λ ε ≤ n := by
  obtain ⟨L, hL, φ, hφ⟩ := minimalError_lt_iff.1 h
  exact informationComplexity_le hL hφ.le

/-- For a nonempty class `Λ`, `n(ε) ≤ n` gives `e(n) ≤ ε`. -/
theorem minimalError_le_of_informationComplexity_le (hΛ : Λ.Nonempty)
    (h : informationComplexity S F Λ ε ≤ n) : minimalError S F Λ n ≤ ε := by
  obtain ⟨m, hm, L, hL, φ, hφ⟩ := informationComplexity_le_iff.1 h
  exact (minimalError_antitone hΛ hm).trans ((minimalError_le_algorithmError hL φ).trans hφ)

/-- The information complexity decreases as the tolerance grows. -/
theorem informationComplexity_antitone : Antitone (informationComplexity S F Λ) :=
  fun _ _ hε ↦ by
    rw [informationComplexity_def]
    exact le_iInf₂ fun _ ⟨_, hL, _, hφ⟩ ↦ informationComplexity_le hL (hφ.trans hε)

/-- Enlarging the class of functionals does not increase the information complexity. -/
theorem informationComplexity_le_of_subset (h : Λ ⊆ Λ') :
    informationComplexity S F Λ' ε ≤ informationComplexity S F Λ ε := by
  rw [informationComplexity_def S F Λ ε]
  exact le_iInf₂ fun _ ⟨_, hL, _, hφ⟩ ↦ informationComplexity_le (fun i ↦ h (hL i)) hφ

/-- Restricting the input set does not increase the information complexity. -/
theorem informationComplexity_mono {F' : Set E} (h : F ⊆ F') :
    informationComplexity S F Λ ε ≤ informationComplexity S F' Λ ε := by
  rw [informationComplexity_def S F' Λ ε]
  exact le_iInf₂ fun _ ⟨L, hL, φ, hφ⟩ ↦
    informationComplexity_le hL ((algorithmError_mono h L φ).trans hφ)

end Definitions

section Zero

variable {E G : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E] [SubNegZeroMonoid G]
  [ENorm G] {S : E → G} {F : Set E} {Λ : Set (StrongDual ℝ E)} {n : ℕ}

/-- The zero algorithm, which ignores the information, has worst-case error the initial
error. -/
@[simp]
theorem algorithmError_zero (L : Fin n → StrongDual ℝ E) :
    algorithmError S F L 0 = initialError S F := by
  simp only [algorithmError_def, initialError_def, Pi.zero_apply, sub_zero]

/-- With no information, the minimal error is at most the initial error. -/
theorem minimalError_zero_le_initialError : minimalError S F Λ 0 ≤ initialError S F :=
  (minimalError_le_algorithmError (L := Fin.elim0) (fun i ↦ i.elim0) 0).trans_eq
    (algorithmError_zero _)

/-- For a nonempty class `Λ`, the minimal error `e(n)` is at most the initial error. -/
theorem minimalError_le_initialError (hΛ : Λ.Nonempty) (n : ℕ) :
    minimalError S F Λ n ≤ initialError S F :=
  (minimalError_antitone hΛ n.zero_le).trans minimalError_zero_le_initialError

end Zero

/-- **Radius of information.** For a symmetric input set and an odd solution map, the initial
error on the kernel of an additive measurement map is at most the worst-case error of every
decoder. No topology or scalar action is required on the input or measurement spaces. -/
theorem initialError_inter_ker_le {E V G : Type*} [AddGroup E] [AddGroup V]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] {S : E → G} {F : Set E}
    (hF : ∀ x ∈ F, -x ∈ F) (hS : ∀ x, S (-x) = -S x) (N : E →+ V) (φ : V → G) :
    initialError S (F ∩ N.ker) ≤ ⨆ f ∈ F, ‖S f - φ (N f)‖ₑ := by
  refine initialError_le_iff.2 fun x hx ↦ ?_
  have hN : N (-x) = N x := by rw [map_neg, AddMonoidHom.mem_ker.1 hx.2, neg_zero]
  have hneg : ‖-S x - φ (N x)‖ₑ ≤ ⨆ f ∈ F, ‖S f - φ (N f)‖ₑ := by
    rw [← hS x, ← hN]
    exact le_iSup₂_of_le (-x) (hF x hx.1) le_rfl
  exact (enorm_le_max_enorm_sub_enorm_neg_sub _ _).trans
    (max_le (le_iSup₂_of_le x hx.1 le_rfl) hneg)

end TauCeti

namespace ContinuousLinearMap

open TauCeti

/-- **The initial error on the unit ball** of a bounded semilinear map over an isometric
scalar homomorphism is its operator norm. -/
@[simp]
theorem initialError_closedBall {𝕜 𝕜₂ E G : Type*} [DenselyNormedField 𝕜]
    [NontriviallyNormedField 𝕜₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜₂ G] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]
    (S : E →SL[σ] G) : initialError S (closedBall 0 1) = ‖S‖₊ := by
  -- Pass to separated spaces to apply Mathlib's closed-unit-ball supremum formula.
  let Q := (SeparationQuotient.mkCLM 𝕜₂ G).comp S
  let Q' := SeparationQuotient.liftCLM Q fun _ _ h ↦ (h.map Q.continuous).eq
  have hnorm : ‖Q'‖₊ = ‖S‖₊ := by
    apply NNReal.coe_injective
    simp only [coe_nnNorm, Q', SeparationQuotient.norm_liftCLM]
    exact Q.opNorm_ext S fun x ↦ by
      simp only [Q, comp_apply, SeparationQuotient.mkCLM_apply, SeparationQuotient.norm_mk]
  have hbdd : BddAbove ((fun x ↦ ‖Q' x‖₊) '' closedBall 0 1) :=
    ⟨‖Q'‖₊, fun _ ⟨x, hx, h⟩ ↦ h ▸ Q'.unit_le_opNorm x (mem_closedBall_zero_iff.1 hx)⟩
  have hmk (x : E) : ‖Q' (SeparationQuotient.mk x)‖₊ = ‖S x‖₊ := by
    simp only [Q', SeparationQuotient.liftCLM_mk, Q, comp_apply,
      SeparationQuotient.mkCLM_apply, SeparationQuotient.nnNorm_mk]
  have hball (x : E) : SeparationQuotient.mk x ∈ closedBall (0 : SeparationQuotient E) 1 ↔
      x ∈ closedBall 0 1 := by
    simp only [mem_closedBall_zero_iff, SeparationQuotient.norm_mk]
  rw [← hnorm, ← Q'.sSup_unitClosedBall_eq_nnNorm, ENNReal.coe_sSup hbdd]
  simp only [iSup_image, initialError_def, eNorm_eq_nnNorm]
  apply le_antisymm
  · exact iSup₂_le fun x hx ↦ le_iSup₂_of_le (SeparationQuotient.mk x)
      ((hball x).2 hx) (by rw [hmk])
  · refine iSup₂_le fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
    exact le_iSup₂_of_le x ((hball x).1 hx) (by rw [hmk])

end ContinuousLinearMap
