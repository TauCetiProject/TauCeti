/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Analysis.Calculus.FDeriv.Const
import TauCeti.Combinatorics.Enumerative.Composition

/-!
# The modified equation of a one-step method

Backward error analysis interprets a one-step method `Φ_h` for `y' = f y` as the exact flow of a
modified equation `z' = f_1 z + h f_2 z + h² f_3 z + ⋯`, a formal series in the step size `h`. If
the method has the expansion `Φ_h y = y + h d_1 y + h² d_2 y + ⋯`, comparing it with the Taylor
series of the flow of the modified equation determines the coefficients recursively:
`f_j = d_j - ∑_{i ≥ 2} 1 / i! ∑_{k₁ + ⋯ + k_i = j} D_{k₁} ⋯ D_{k_{i-1}} f_{k_i}`, where
`D_k g = g' f_k` is the Lie derivative along `f_k` and the inner sum runs over the compositions of
`j` into `i` positive parts.

This file defines the coefficients `f_j` by this recursion, for arbitrary families `d` of maps
(no smoothness is assumed; the Fréchet derivative of a map that is not differentiable is `0`), and
proves the algebraic statement on the order: for a method of order `p` the modified equation
agrees with the original one up to the term `h^p f_{p+1}`, the leading coefficient of the local
error.

## Main definitions

* `TauCeti.lieDeriv`: the Lie derivative `g' u` of a map along a vector field.
* `TauCeti.lieWord`: the iterated Lie derivative `D_{k₁} ⋯ D_{k_{i-1}} F_{k_i}` of a word.
* `TauCeti.modifiedCoeff`: the coefficient `f_j` of the modified equation, through the iterated
  recursion `TauCeti.modAux`.
* `TauCeti.flowCoeff`: the Taylor coefficient `(1 / j!) D^{j-1} f` of the exact flow.

## Main results

* `TauCeti.modifiedCoeff_eq_sub_sum`: the recursion satisfied by the coefficients.
* `TauCeti.modifiedCoeff_one`: `f_1 = d_1`.
* `TauCeti.modifiedCoeff_eq_zero_of_eq_flowCoeff`: for a method of order `p ≥ 1`, `f_j = 0` for
  `2 ≤ j ≤ p` and `f_{p+1} = d_{p+1} - (1 / (p+1)!) D^p f`.

## Implementation notes

The recursion for `f_j` refers to the `f_k` with `k < j` only, but through a sum over
compositions, so it is defined by iteration: `TauCeti.modAux 𝕜 d n` is the `n`-th approximation,
starting from zero, and the approximations are stationary at each index `j` from the `j`-th one
on.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  § IX.1 ((1.3), p. 338, and Theorem 1.2, p. 340) and Lemma IX.7.3, p. 362.
-/

public section

namespace TauCeti

noncomputable section

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The Lie derivative `(D g) y = g' y (u y)` of a map `g` along a vector field `u`, with `g'`
the Fréchet derivative. Where `g` is not differentiable the value is `0`. -/
def lieDeriv (g : E → F) (u : E → E) (y : E) : F := fderiv 𝕜 g y (u y)

/-- The Lie derivative of `g` along `u` at `y` is `fderiv 𝕜 g y (u y)`. -/
theorem lieDeriv_apply (g : E → F) (u : E → E) (y : E) :
    lieDeriv 𝕜 g u y = fderiv 𝕜 g y (u y) := (rfl)

/-- The Lie derivative of the zero map vanishes. -/
@[simp]
theorem lieDeriv_zero_left (u : E → E) : lieDeriv 𝕜 (0 : E → F) u = 0 := by
  ext y
  simp [lieDeriv_apply]

/-- The Lie derivative along the zero vector field vanishes. -/
@[simp]
theorem lieDeriv_zero_right (g : E → F) : lieDeriv 𝕜 g (0 : E → E) = 0 := by
  ext y
  simp [lieDeriv_apply]

/-- The iterated Lie derivative `D_{k₁} ⋯ D_{k_{i-1}} F_{k_i}` of a word `[k₁, …, k_i]` in a
family `F` of vector fields, with `D_k g = g' F_k` the Lie derivative along `F_k`. The empty word
gives `0`. -/
def lieWord (F : ℕ → E → E) : List ℕ → E → E
  | [] => 0
  | [k] => F k
  | k :: l => lieDeriv 𝕜 (lieWord F l) (F k)

/-- The empty word gives the zero field. -/
@[simp]
theorem lieWord_nil (F : ℕ → E → E) : lieWord 𝕜 F [] = 0 := (rfl)

/-- A word of one letter `k` gives the field `F k`. -/
@[simp]
theorem lieWord_singleton (F : ℕ → E → E) (k : ℕ) : lieWord 𝕜 F [k] = F k := (rfl)

/-- A word of at least two letters is the Lie derivative of its tail along the field of its
first letter. -/
theorem lieWord_cons_cons (F : ℕ → E → E) (k k' : ℕ) (l : List ℕ) :
    lieWord 𝕜 F (k :: k' :: l) = lieDeriv 𝕜 (lieWord 𝕜 F (k' :: l)) (F k) := (rfl)

variable {𝕜} in
/-- A word vanishes as soon as the field of one of its letters is zero. -/
theorem lieWord_eq_zero_of_mem {F : ℕ → E → E} {l : List ℕ} {k : ℕ} (hk : k ∈ l)
    (hF : F k = 0) : lieWord 𝕜 F l = 0 := by
  induction l with
  | nil => simp at hk
  | cons a l ih =>
    cases l with
    | nil => simpa [List.mem_singleton.mp hk] using hF
    | cons b l =>
      rw [lieWord_cons_cons]
      rcases List.mem_cons.mp hk with rfl | hk'
      · rw [hF, lieDeriv_zero_right]
      · rw [ih hk', lieDeriv_zero_left]

variable {𝕜} in
/-- The field of a word depends only on the fields of its letters. -/
theorem lieWord_congr {F G : ℕ → E → E} {l : List ℕ} (h : ∀ k ∈ l, F k = G k) :
    lieWord 𝕜 F l = lieWord 𝕜 G l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simpa using h a
    | cons b l =>
      rw [lieWord_cons_cons, lieWord_cons_cons, h a List.mem_cons_self,
        ih fun k hk ↦ h k (List.mem_cons_of_mem a hk)]

/-- The word `[k, …, k]` of length `n + 1` gives the `n`-th iterated Lie derivative of `F k`
along itself. -/
theorem lieWord_replicate_succ (F : ℕ → E → E) (k n : ℕ) :
    lieWord 𝕜 F (List.replicate (n + 1) k) = (fun g ↦ lieDeriv 𝕜 g (F k))^[n] (F k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, lieWord_cons_cons, ← List.replicate_succ, ih,
      Function.iterate_succ_apply']

/-- The recursion of the modified equation, run `n` times: the `n`-th approximation of the
coefficients `f_j` defined by
`f_j = d_j - ∑_{i ≥ 2} 1 / i! ∑_{k₁ + ⋯ + k_i = j} D_{k₁} ⋯ D_{k_{i-1}} f_{k_i}`,
starting from zero. The inner sum runs over the compositions of `j` of length `i`. The `n`-th
approximation of `f_j` is the final value as soon as `1 ≤ j ≤ n`
(`TauCeti.modAux_eq_modifiedCoeff`). -/
def modAux (d : ℕ → E → E) : ℕ → ℕ → E → E
  | 0, _ => 0
  | n + 1, j => d j - ∑ c : Composition j with 2 ≤ c.length,
      ((c.length.factorial : 𝕜)⁻¹) • lieWord 𝕜 (modAux d n) c.blocks

/-- The recursion of the modified equation starts from zero. -/
@[simp]
theorem modAux_zero (d : ℕ → E → E) (j : ℕ) : modAux 𝕜 d 0 j = 0 := (rfl)

/-- One step of the recursion of the modified equation. -/
theorem modAux_succ (d : ℕ → E → E) (n j : ℕ) :
    modAux 𝕜 d (n + 1) j = d j - ∑ c : Composition j with 2 ≤ c.length,
      ((c.length.factorial : 𝕜)⁻¹) • lieWord 𝕜 (modAux 𝕜 d n) c.blocks := (rfl)

/-- The coefficient `f_j` of the modified equation `z' = f_1 z + h f_2 z + h² f_3 z + ⋯` of a
one-step method with Taylor coefficients `Φ_h y = y + h d_1 y + h² d_2 y + ⋯`: the formal vector
field whose exact flow reproduces the method. The index starts at `1`, and `f_0 = 0`. -/
def modifiedCoeff (d : ℕ → E → E) (j : ℕ) : E → E := modAux 𝕜 d j j

/-- The coefficient `f_j` is the `j`-th approximation of the recursion at `j`. -/
theorem modifiedCoeff_def (d : ℕ → E → E) (j : ℕ) : modifiedCoeff 𝕜 d j = modAux 𝕜 d j j := (rfl)

/-- The coefficient of index `0` is zero. -/
@[simp]
theorem modifiedCoeff_zero (d : ℕ → E → E) : modifiedCoeff 𝕜 d 0 = 0 := (rfl)

/-- The recursion of the modified equation is stationary: its `n`-th approximation at an index
`1 ≤ j ≤ n` is the coefficient `f_j`, since the compositions of `j` of length at least two have
blocks smaller than `j`. -/
theorem modAux_eq_modifiedCoeff (d : ℕ → E → E) {j n : ℕ} (hj : j ≠ 0) (hjn : j ≤ n) :
    modAux 𝕜 d n j = modifiedCoeff 𝕜 d j := by
  induction j using Nat.strong_induction_on generalizing n with
  | _ j ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hjn)
    rw [modifiedCoeff_def, modAux_succ, modAux_succ]
    refine congrArg _ (Finset.sum_congr rfl fun c hc ↦ congrArg _ (lieWord_congr fun k hk ↦ ?_))
    have hkj : k < j + 1 := by
      have := c.add_length_le_of_mem_blocks hk
      have := (Finset.mem_filter.mp hc).2
      lia
    have hk0 := (c.blocks_pos hk).ne'
    rw [ih k hkj hk0 (by lia), ih k hkj hk0 (by lia)]

/-- **The recursion of the modified equation**: for `j ≥ 1`,
`f_j = d_j - ∑_{i ≥ 2} 1 / i! ∑_{k₁ + ⋯ + k_i = j} D_{k₁} ⋯ D_{k_{i-1}} f_{k_i}`,
the sum running over the compositions of `j` of length at least two. -/
theorem modifiedCoeff_eq_sub_sum (d : ℕ → E → E) {j : ℕ} (hj : j ≠ 0) :
    modifiedCoeff 𝕜 d j = d j - ∑ c : Composition j with 2 ≤ c.length,
      ((c.length.factorial : 𝕜)⁻¹) • lieWord 𝕜 (modifiedCoeff 𝕜 d) c.blocks := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj
  rw [modifiedCoeff_def, modAux_succ]
  refine congrArg _ (Finset.sum_congr rfl fun c hc ↦ congrArg _ (lieWord_congr fun k hk ↦ ?_))
  have := c.add_length_le_of_mem_blocks hk
  have := (Finset.mem_filter.mp hc).2
  exact modAux_eq_modifiedCoeff 𝕜 d (c.blocks_pos hk).ne' (by lia)

/-- The leading coefficient of the modified equation is `f_1 = d_1`. -/
@[simp]
theorem modifiedCoeff_one (d : ℕ → E → E) : modifiedCoeff 𝕜 d 1 = d 1 := by
  rw [modifiedCoeff_eq_sub_sum 𝕜 d one_ne_zero, Finset.sum_eq_zero, sub_zero]
  intro c hc
  exact absurd (Finset.mem_filter.mp hc).2 (by have := c.length_le; lia)

/-- The Taylor coefficient `(1 / j!) D^{j-1} f` of the exact flow of `y' = f y`, with `D` the Lie
derivative along `f`: `φ_h y = y + h f y + (h² / 2) (f' f) y + ⋯`. -/
def flowCoeff (f : E → E) (j : ℕ) : E → E :=
  ((j.factorial : 𝕜)⁻¹) • (fun g ↦ lieDeriv 𝕜 g f)^[j - 1] f

/-- The Taylor coefficient of the exact flow, unfolded. -/
theorem flowCoeff_def (f : E → E) (j : ℕ) :
    flowCoeff 𝕜 f j = ((j.factorial : 𝕜)⁻¹) • (fun g ↦ lieDeriv 𝕜 g f)^[j - 1] f := (rfl)

/-- If the coefficients `f_k` of the modified equation vanish for `2 ≤ k < j`, then
`f_j = d_j - (1 / j!) D^{j-1} d_1`: only the composition of `j` into ones contributes to the
recursion. -/
theorem modifiedCoeff_eq_sub_flowCoeff (d : ℕ → E → E) {j : ℕ} (hj : 2 ≤ j)
    (h : ∀ k, 2 ≤ k → k < j → modifiedCoeff 𝕜 d k = 0) :
    modifiedCoeff 𝕜 d j = d j - flowCoeff 𝕜 (d 1) j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hj)
  rw [modifiedCoeff_eq_sub_sum 𝕜 d j.add_one_ne_zero,
    Finset.sum_eq_single (Composition.ones (j + 1)),
    Composition.ones_length, Composition.ones_blocks, lieWord_replicate_succ, modifiedCoeff_one,
    flowCoeff_def, Nat.add_sub_cancel_right]
  · intro c hc hne
    obtain ⟨k, hk, hk1⟩ := Composition.ne_ones_iff.mp hne
    have := c.add_length_le_of_mem_blocks hk
    have := (Finset.mem_filter.mp hc).2
    rw [lieWord_eq_zero_of_mem hk (h k hk1 (by lia)), smul_zero]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩) hnot

/-- **The modified equation of a method of order `p`.** If `d_1 = f` and the Taylor coefficients
`d_j` of the method agree with those of the exact flow of `y' = f y` for `2 ≤ j ≤ p`, where
`p ≥ 1`, then the modified equation is `z' = f z + h^p f_{p+1} z + ⋯`: `f_j = 0` for `2 ≤ j ≤ p`,
and `f_{p+1} = d_{p+1} - (1 / (p+1)!) D^p f` is the leading coefficient of the local error. -/
theorem modifiedCoeff_eq_zero_of_eq_flowCoeff {f : E → E} {d : ℕ → E → E} {p : ℕ}
    (hp : 1 ≤ p) (h1 : d 1 = f) (hd : ∀ j, 2 ≤ j → j ≤ p → d j = flowCoeff 𝕜 f j) :
    (∀ j, 2 ≤ j → j ≤ p → modifiedCoeff 𝕜 d j = 0) ∧
      modifiedCoeff 𝕜 d (p + 1) = d (p + 1) - flowCoeff 𝕜 f (p + 1) := by
  have key : ∀ j, 2 ≤ j → j ≤ p → modifiedCoeff 𝕜 d j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h2 hjp
      rw [modifiedCoeff_eq_sub_flowCoeff 𝕜 d h2 fun k hk hkj ↦ ih k hkj hk (by lia), h1,
        hd j h2 hjp, sub_self]
  exact ⟨key, by
    rw [modifiedCoeff_eq_sub_flowCoeff 𝕜 d (by lia) fun k hk hkp ↦ key k hk (by lia), h1]⟩

end

end TauCeti
