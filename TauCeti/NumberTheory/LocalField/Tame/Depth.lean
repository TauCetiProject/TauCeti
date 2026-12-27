/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Fin.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth of weights in the lowest alcove

Fix integers `n` (the rank), `f` and `p`. A *weight* is a tuple `μ = (μ_j)` of integer vectors of
length `n`, indexed by `j ∈ ℤ / f`, one for each embedding of the residue field of an unramified
extension of `ℚ_p` of degree `f`. Put `η = (n - 1, …, 1, 0)`, the weights
`TauCeti.GeneralLinear.UpperTriangular.weights n` of the standard upper-triangular subgroup. For
`N ∈ ℕ` the weight `μ` is *`N`-deep* (in the lowest alcove) if

  `N < ⟨μ_j + η, α^∨⟩ < p - N`

for every `j` and every positive root `α = e_a - e_b`, `a < b`, of `GL_n`, that is,
`N < μ_j a - μ_j b + (b - a) < p - N`. A weight is `0`-deep when `μ + η` lies in the open lowest
`p`-alcove. The tame inertial type `τ(s, μ + η)` of a pair `(s, μ)` with `μ` `0`-deep is said to
have the *lowest-alcove presentation* `(s, μ)`, and a tame type is `N`-generic if it has an
`N`-deep presentation (BHHMS23, Definition 2.3.3). For `n = 2` the condition reads
`N < μ_{j,1} - μ_{j,2} + 1 < p - N`. Depth is the
genericity hypothesis under which the explicit descriptions of Kisin modules with tame descent
data and of the potentially crystalline deformation rings of small Hodge type hold.

Because the coordinates `⟨μ_j + η, α^∨⟩` are sums of those of the simple roots
`α_i = e_i - e_{i+1}`, and are bounded by that of the highest root `e_0 - e_{n-1}`, depth is
detected on the simple roots (from below) and the highest root (from above). Each simple
coordinate of an `N`-deep weight is at least `N + 1`, so the highest coordinate is at least
`(n - 1)(N + 1)`, and an `N`-deep weight exists exactly when `n (N + 1) ≤ p` (in rank at least
two). For instance a `12`-deep weight of rank two exists exactly when `26 ≤ p`, which for a prime
`p` means `p ≥ 29`.

## Main definitions

* `TauCeti.TamePresentation.IsDeep p N μ`: the weight `μ` is `N`-deep.

## Main results

* `TauCeti.TamePresentation.isDeep_iff`: the explicit form `N < μ_j a - μ_j b + (b - a) < p - N`.
* `TauCeti.TamePresentation.isDeep_sub_weights_iff`: `μ - η` is `N`-deep exactly when
  `N < μ_j a - μ_j b < p - N` for all `a < b`; for `N = 0` this is the lowest-alcove hypothesis
  on the shifted weight `μ` used for good presentations and orientations.
* `TauCeti.TamePresentation.IsDeep.mono`: `N`-deep implies `M`-deep for `M ≤ N`.
* `TauCeti.TamePresentation.isDeep_add_const_iff`: depth is unchanged by central shifts
  `μ_j ↦ μ_j + (c_j, …, c_j)`.
* `TauCeti.TamePresentation.isDeep_iff_simple_highest`: depth is detected on the simple roots and
  the highest root.
* `TauCeti.TamePresentation.IsDeep.mul_sub_le`: an `N`-deep weight has
  `(N + 1)(b - a) ≤ ⟨μ_j + η, (e_a - e_b)^∨⟩`.
* `TauCeti.TamePresentation.exists_isDeep_iff`: an `N`-deep weight of rank `n ≥ 2` exists exactly
  when `n (N + 1) ≤ p`; `TauCeti.TamePresentation.isDeep_mul_weights` gives the witness `N η`.

## References

* [BHHMS23] C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and
  mod p cohomology for GL₂*, Invent. Math. 234 (2023), §2.1 and Definitions 2.3.3–2.3.4.
* [LLHL19] D. Le, B. V. Le Hung, B. Levin, *Weight elimination in Serre-type conjectures*,
  Duke Math. J. 168 (2019), §2.1.
-/

public section

namespace TauCeti.TamePresentation

open GeneralLinear.UpperTriangular (weights weights_apply)

variable {n f : ℕ}

/-! ### The vector `η`

The vector `η = (n - 1, …, 1, 0)`, half the sum of the positive roots of `GL_n` up to a central
shift, is `TauCeti.GeneralLinear.UpperTriangular.weights n`, the weights defining the standard
upper-triangular subgroup of `GL_n`. -/

/-- The coordinate of `μ + η` at the coroot of `e_a - e_b` is `μ a - μ b + (b - a)`. -/
theorem add_weights_sub_add_weights (μ : Fin n → ℤ) (a b : Fin n) :
    (μ a + weights n a) - (μ b + weights n b) = μ a - μ b + ((b : ℤ) - a) := by
  simp only [weights_apply]
  ring

/-! ### Depth -/

/-- A weight `μ = (μ_j)_{j ∈ ℤ/f}` of rank `n` is *`N`-deep* for `p` if
`N < ⟨μ_j + η, α^∨⟩ < p - N` for every `j` and every positive root `α = e_a - e_b`, `a < b`, of
`GL_n`, with `η = (n - 1, …, 1, 0)`. Thus `μ` is `0`-deep exactly when `μ + η` lies in the
open lowest `p`-alcove. -/
def IsDeep (p N : ℕ) (μ : ZMod f → Fin n → ℤ) : Prop :=
  ∀ j a b, a < b →
    (N : ℤ) < (μ j a + weights n a) - (μ j b + weights n b) ∧
      (μ j a + weights n a) - (μ j b + weights n b) < p - N

theorem isDeep_def {p N : ℕ} {μ : ZMod f → Fin n → ℤ} :
    IsDeep p N μ ↔ ∀ j a b, a < b →
      (N : ℤ) < (μ j a + weights n a) - (μ j b + weights n b) ∧
        (μ j a + weights n a) - (μ j b + weights n b) < p - N := Iff.rfl

/-- The explicit form of depth: `N < μ_j a - μ_j b + (b - a) < p - N` for all `j` and `a < b`. -/
theorem isDeep_iff {p N : ℕ} {μ : ZMod f → Fin n → ℤ} :
    IsDeep p N μ ↔ ∀ j a b, a < b →
      (N : ℤ) < μ j a - μ j b + ((b : ℤ) - a) ∧ μ j a - μ j b + ((b : ℤ) - a) < p - N := by
  simp only [isDeep_def, add_weights_sub_add_weights]

/-- The weight `μ - η` is `N`-deep exactly when `N < μ_j a - μ_j b < p - N` for all `j` and
`a < b`. This is the form in which depth is a hypothesis on the shifted weight `μ` of a tame type
`τ(s, μ)`; for `N = 0` the right-hand side is the lowest-alcove hypothesis of
`TauCeti.TamePresentation.isGood_of_lowestAlcove` and
`TauCeti.TamePresentation.strictAnti_typeExponent_comp_orientation`, up to `(p : ℤ) - 0 = p`. -/
theorem isDeep_sub_weights_iff {p N : ℕ} {μ : ZMod f → Fin n → ℤ} :
    IsDeep p N (fun j => μ j - weights n) ↔
      ∀ j a b, a < b → (N : ℤ) < μ j a - μ j b ∧ μ j a - μ j b < p - N := by
  simp only [isDeep_def, Pi.sub_apply, sub_add_cancel]

/-- An `N`-deep weight is `M`-deep for every `M ≤ N`. -/
theorem IsDeep.mono {p N M : ℕ} {μ : ZMod f → Fin n → ℤ} (h : IsDeep p N μ) (hMN : M ≤ N) :
    IsDeep p M μ := fun j a b hab => by
  obtain ⟨h1, h2⟩ := h j a b hab
  have : (M : ℤ) ≤ N := by exact_mod_cast hMN
  exact ⟨by linarith, by linarith⟩

/-- Depth is unchanged by a central shift `μ_j ↦ μ_j + (c_j, …, c_j)`, which twists the
corresponding tame type by a tame character. -/
@[simp]
theorem isDeep_add_const_iff {p N : ℕ} {μ : ZMod f → Fin n → ℤ} (c : ZMod f → ℤ) :
    IsDeep p N (fun j x => μ j x + c j) ↔ IsDeep p N μ := by
  have h : ∀ (j : ZMod f) (a b : Fin n),
      (μ j a + c j + weights n a) - (μ j b + c j + weights n b) =
        (μ j a + weights n a) - (μ j b + weights n b) := fun _ _ _ => by ring
  simp only [isDeep_def, h]

/-! ### Simple roots and the highest root -/

/-- If `N < h i - h (i + 1) + 1` for all consecutive `i`, then
`(N + 1)(b - a) ≤ h a - h b + (b - a)` for `a ≤ b`. -/
private theorem mul_sub_le_of_lt {m N : ℕ} {h : Fin (m + 1) → ℤ}
    (hh : ∀ i : Fin m, (N : ℤ) < h i.castSucc - h i.succ + 1) {a b : Fin (m + 1)} (hab : a ≤ b) :
    ((N : ℤ) + 1) * ((b : ℤ) - a) ≤ h a - h b + ((b : ℤ) - a) := by
  have hg : Antitone fun x : Fin (m + 1) => h x + N * (x : ℤ) :=
    Fin.antitone_iff_succ_le.2 fun i => by
      have := hh i
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      linarith
  have := hg hab
  linarith

/-- The coordinate of an `N`-deep weight at the coroot of `e_a - e_b`, `a ≤ b`, is at least
`(N + 1)(b - a)`. -/
theorem IsDeep.mul_sub_le {p N : ℕ} {μ : ZMod f → Fin n → ℤ} (h : IsDeep p N μ) (j : ZMod f)
    {a b : Fin n} (hab : a ≤ b) :
    ((N : ℤ) + 1) * ((b : ℤ) - a) ≤ μ j a - μ j b + ((b : ℤ) - a) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.pos; omega⟩
  refine mul_sub_le_of_lt (fun i => ?_) hab
  simpa using (isDeep_iff.1 h j i.castSucc i.succ i.castSucc_lt_succ).1

/-- **Depth on the simple roots and the highest root.** In rank `n + 2`, a weight `μ` is
`N`-deep exactly when `N < μ_j i - μ_j (i + 1) + 1` for every simple root `e_i - e_{i+1}` and
`μ_j 0 - μ_j (n + 1) + (n + 1) < p - N` for the highest root `e_0 - e_{n+1}`, at every `j`. -/
theorem isDeep_iff_simple_highest {p N : ℕ} {μ : ZMod f → Fin (n + 2) → ℤ} :
    IsDeep p N μ ↔
      (∀ j (i : Fin (n + 1)), (N : ℤ) < μ j i.castSucc - μ j i.succ + 1) ∧
        ∀ j, μ j 0 - μ j (Fin.last (n + 1)) + (n + 1) < p - N := by
  rw [isDeep_iff]
  constructor
  · intro h
    refine ⟨fun j i => ?_, fun j => ?_⟩
    · simpa using (h j i.castSucc i.succ i.castSucc_lt_succ).1
    · simpa using (h j 0 (Fin.last (n + 1)) (by simp [Fin.lt_def])).2
  · rintro ⟨hs, hh⟩ j a b hab
    have hab' := mul_sub_le_of_lt (hs j) hab.le
    have h0 := mul_sub_le_of_lt (hs j) (Fin.zero_le a)
    have hl := mul_sub_le_of_lt (hs j) (Fin.le_last b)
    have hlt : (a : ℤ) < b := by exact_mod_cast hab
    have hb : (b : ℤ) ≤ n + 1 := by have := b.isLt; omega
    have hhj := hh j
    simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h0 hl
    refine ⟨by nlinarith, by nlinarith⟩

/-! ### Existence of deep weights -/

/-- The weight `N η = (N (n - 1), …, N, 0)`, at every `j`, is `N`-deep as soon as
`n (N + 1) ≤ p`: its coordinate at the coroot of `e_a - e_b` is `(N + 1)(b - a)`. -/
theorem isDeep_mul_weights {p N : ℕ} (h : n * (N + 1) ≤ p) :
    IsDeep p N (fun (_ : ZMod f) x => N * weights n x) := by
  rw [isDeep_iff]
  intro _ a b hab
  have e : (N : ℤ) * weights n a - N * weights n b + ((b : ℤ) - a) = (N + 1) * ((b : ℤ) - a) := by
    simp only [weights_apply]
    ring
  have hN : (0 : ℤ) ≤ N + 1 := by positivity
  have h1 : (1 : ℤ) ≤ (b : ℤ) - a := by
    have : (a : ℤ) < b := by exact_mod_cast hab
    omega
  have h2 : (b : ℤ) - a ≤ n - 1 := by
    have : (b : ℤ) < n := by exact_mod_cast b.isLt
    omega
  have hp : (n : ℤ) * (N + 1) ≤ p := by exact_mod_cast h
  rw [e]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1 hN]
  · linarith [mul_le_mul_of_nonneg_left h2 hN, hp]

/-- **Existence of deep weights.** In rank `n + 2`, an `N`-deep weight exists exactly when
`(n + 2)(N + 1) ≤ p`. For instance, in rank two a `12`-deep weight exists exactly when `26 ≤ p`. -/
theorem exists_isDeep_iff {p N : ℕ} :
    (∃ μ : ZMod f → Fin (n + 2) → ℤ, IsDeep p N μ) ↔ (n + 2) * (N + 1) ≤ p := by
  refine ⟨fun ⟨μ, hμ⟩ => ?_, fun h => ⟨_, isDeep_mul_weights h⟩⟩
  have h1 := hμ.mul_sub_le 0 (Fin.zero_le (Fin.last (n + 1)))
  have h2 := (isDeep_iff_simple_highest.1 hμ).2 0
  simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
    sub_zero] at h1
  have : ((n : ℤ) + 2) * (N + 1) ≤ p := by linarith
  exact_mod_cast this

end TauCeti.TamePresentation
