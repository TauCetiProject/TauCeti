/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian
public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Derivative
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Equation
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.LinearEquation
import TauCeti.Analysis.SpecialFunctions.Pow.IncongruentExponents

/-!
# The solutions of the generalized hypergeometric equation at `0`

The generalized hypergeometric equation with parameters `a₁, …, a_p` and `b₁, …, b_q`, `p ≤ q + 1`,
is (DLMF 16.8.3), with `ϑ = z d/dz`,

```text
ϑ (ϑ + b₁ − 1) ⋯ (ϑ + b_q − 1) w − z (ϑ + a₁) ⋯ (ϑ + a_p) w = 0.
```

Its exponents at the regular singular point `0` are `0, 1 − b₁, …, 1 − b_q`. Besides `F(𝐚; 𝐛; z)` it
has the solutions (DLMF 16.8.6)

```text
wⱼ(z) = z^{1−bⱼ} F(1 + 𝐚 − bⱼ; 2 − bⱼ, 1 + b₁ − bⱼ, …, 1 + b_q − bⱼ; z),      j = 1, …, q,
```

where the parameter `1 + bⱼ − bⱼ` is omitted. This file proves that these functions solve the
equation, and that they span its solutions: if no `bⱼ` is an integer and no two `bⱼ` differ by an
integer, then on every connected open subset of the domain of `𝐅(𝐚; 𝐛; ·)` that avoids `(−∞, 0]`,
every holomorphic solution is a linear combination of `F(𝐚; 𝐛; ·), w₁, …, w_q` with unique constant
coefficients.

That the `wⱼ` solve the equation is conjugation of the operators `ϑ + c` by `z^{1−bⱼ}`. It holds in
regularized form for all parameters. The solutions are linearly independent because their exponents
are distinct modulo `ℤ`: continuation around `0` multiplies them by distinct factors
(`Complex.eventually_eq_zero_of_sum_cpow_mul_eq_zero`). As the equation has order `q + 1`, they
span.

## Main definitions

* `Complex.hypergeometricLocalSolution`: the family `F(𝐚; 𝐛; ·), w₁, …, w_q`, indexed by
  `Fin (q + 1)`.

## Main results

* `Complex.regularizedGeneralizedHypergeometric_solution_16_8_6`,
  `Complex.generalizedHypergeometric_solution_16_8_6`: the functions `wⱼ` solve the equation.
* `Complex.linearIndependent_hypergeometricLocalSolution`: the solutions are linearly independent
  on every nonempty open subset of the slit domain.
* `Complex.derivWronskian_hypergeometricLocalSolution_ne_zero`: their Wronskian has no zero.
* `Complex.existsUnique_eqOn_sum_hypergeometricLocalSolution`: they span the solutions.

## References

* NIST Digital Library of Mathematical Functions, §16.8(ii), equation 16.8.6,
  <https://dlmf.nist.gov/16.8.E6>.
* R. Beals and R. Wong, *Special Functions and Orthogonal Polynomials*, Cambridge University Press,
  2016, §8.1, pp. 265–267.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Complex

/-! ### The functions `wⱼ` solve the equation -/

/-- If `g` satisfies, at `z`, the equation with parameters `1 + 𝐚 − b₀` and `2 − b₀, 1 + 𝐛 − b₀`,
where `1 + b₀ − b₀` is omitted, then `z^{1−b₀} g` satisfies the equation with parameters `𝐚` and
`𝐛`. -/
private theorem cpow_mul_equation {a b : List ℂ} {b₀ : ℂ} (hb₀ : b₀ ∈ b) {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hz : z ∈ slitPlane)
    (he : thetaShift 0 (((2 - b₀) :: (b.erase b₀).map (1 + · - b₀)).foldr
        (fun c g => thetaShift (c - 1) g) g) z -
      z * (a.map (1 + · - b₀)).foldr (fun c g => thetaShift c g) g z = 0) :
    thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g) fun w => w ^ (1 - b₀) * g w) z -
      z * a.foldr (fun c g => thetaShift c g) (fun w => w ^ (1 - b₀) * g w) z = 0 := by
  -- Conjugation by `z^{1−b₀}` turns the shifts `0, b₁ − 1, …, b_q − 1` into a permutation of the
  -- shifts `0, 2 − b₀ − 1, 1 + b₁ − b₀ − 1, …` of the equation for `g`.
  have hperm : ((0 :: b.map (· - 1)).map (· + (1 - b₀))).Perm
      (0 :: ((2 - b₀) :: (b.erase b₀).map (1 + · - b₀)).map (· - 1)) := by
    refine ((((List.perm_cons_erase hb₀).map (· - 1)).cons 0).map (· + (1 - b₀))).trans ?_
    simp only [List.map_cons, List.map_map]
    have h₁ : (0 : ℂ) + (1 - b₀) = 2 - b₀ - 1 := by ring
    have h₂ : b₀ - 1 + (1 - b₀) = 0 := by ring
    have h₃ : (· + (1 - b₀)) ∘ (· - 1) = ((· - 1) ∘ (1 + · - b₀) : ℂ → ℂ) := by
      funext x
      simp only [Function.comp_apply]
      ring
    rw [h₁, h₂, h₃]
    exact List.Perm.swap _ _ _
  have hl := hg.foldr_thetaShift_cpow_mul hz (1 - b₀) (0 :: b.map (· - 1))
  have hr := hg.foldr_thetaShift_cpow_mul hz (1 - b₀) a
  have ha : a.map (· + (1 - b₀)) = a.map (1 + · - b₀) :=
    List.map_congr_left fun x _ => by ring
  rw [hperm.foldr_thetaShift hg] at hl
  rw [ha] at hr
  rw [List.foldr_cons, List.foldr_cons, List.foldr_map, List.foldr_map] at hl
  rw [hl, hr]
  linear_combination z ^ (1 - b₀) * he

/-- **DLMF 16.8.6** in regularized form: for all parameters with `p ≤ q + 1` and every lower
parameter `b₀`, the function `z^{1−b₀} 𝐅(1 + 𝐚 − b₀; 2 − b₀, 1 + 𝐛 − b₀; z)`, where the lower
parameter `1 + b₀ − b₀` is omitted, solves the generalized hypergeometric equation 16.8.3 with
parameters `𝐚`, `𝐛`, on the intersection of the slit plane and the domain of `𝐅(𝐚; 𝐛; ·)`. -/
theorem regularizedGeneralizedHypergeometric_solution_16_8_6 {a b : List ℂ}
    (h : a.length ≤ b.length + 1) {b₀ : ℂ} (hb₀ : b₀ ∈ b) {z : ℂ} (hz : z ∈ slitPlane)
    (hz' : z ∈ hgDomain (a : Multiset ℂ) (b : Multiset ℂ)) :
    let w : ℂ → ℂ := fun z => z ^ (1 - b₀) *
      regularizedGeneralizedHypergeometric ((a : Multiset ℂ).map (1 + · - b₀))
        ((2 - b₀) ::ₘ ((b : Multiset ℂ).erase b₀).map (1 + · - b₀)) z
    thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g) w) z -
      z * a.foldr (fun c g => thetaShift c g) w z = 0 := by
  have hlen : ((2 - b₀) :: (b.erase b₀).map (1 + · - b₀)).length = b.length := by
    simp [List.length_erase_add_one hb₀]
  have hd : z ∈ hgDomain ((a.map (1 + · - b₀) : List ℂ) : Multiset ℂ)
      (((2 - b₀) :: (b.erase b₀).map (1 + · - b₀) : List ℂ) : Multiset ℂ) := by
    rwa [hgDomain_congr_card (a := a) (b := b) (by simp) (by simpa only [Multiset.coe_card])]
  have h' : (a.map (1 + · - b₀)).length ≤
      ((2 - b₀) :: (b.erase b₀).map (1 + · - b₀)).length + 1 := by
    rwa [hlen, List.length_map]
  simp only [Multiset.map_coe, Multiset.coe_erase, Multiset.cons_coe]
  exact cpow_mul_equation hb₀
    (analyticOnNhd_regularizedGeneralizedHypergeometric (by simpa using h') z hd) hz
    (regularizedGeneralizedHypergeometric_equation _ _ h' hd)

/-- **DLMF 16.8.6**: for `p ≤ q + 1` and every lower parameter `b₀`, the function
`z^{1−b₀} F(1 + 𝐚 − b₀; 2 − b₀, 1 + 𝐛 − b₀; z)`, where the lower parameter `1 + b₀ − b₀` is omitted,
solves the generalized hypergeometric equation 16.8.3 with parameters `𝐚`, `𝐛`, on the intersection
of the slit plane and the domain of `𝐅(𝐚; 𝐛; ·)`. When one of the lower parameters of this `F` lies
in `{0, −1, −2, …}` this is trivial, since the function is then `0` by convention. -/
theorem generalizedHypergeometric_solution_16_8_6 {a b : List ℂ}
    (h : a.length ≤ b.length + 1) {b₀ : ℂ} (hb₀ : b₀ ∈ b) {z : ℂ} (hz : z ∈ slitPlane)
    (hz' : z ∈ hgDomain (a : Multiset ℂ) (b : Multiset ℂ)) :
    let w : ℂ → ℂ := fun z => z ^ (1 - b₀) *
      generalizedHypergeometric ((a : Multiset ℂ).map (1 + · - b₀))
        ((2 - b₀) ::ₘ ((b : Multiset ℂ).erase b₀).map (1 + · - b₀)) z
    thetaShift 0 (b.foldr (fun c g => thetaShift (c - 1) g) w) z -
      z * a.foldr (fun c g => thetaShift c g) w z = 0 := by
  have he := regularizedGeneralizedHypergeometric_solution_16_8_6 h hb₀ hz hz'
  set k := (((2 - b₀) ::ₘ ((b : Multiset ℂ).erase b₀).map (1 + · - b₀)).map Gamma).prod with hk
  have hw : (fun z : ℂ => z ^ (1 - b₀) *
      generalizedHypergeometric ((a : Multiset ℂ).map (1 + · - b₀))
        ((2 - b₀) ::ₘ ((b : Multiset ℂ).erase b₀).map (1 + · - b₀)) z) =
      fun z => k * (z ^ (1 - b₀) *
        regularizedGeneralizedHypergeometric ((a : Multiset ℂ).map (1 + · - b₀))
          ((2 - b₀) ::ₘ ((b : Multiset ℂ).erase b₀).map (1 + · - b₀)) z) := by
    funext z
    rw [generalizedHypergeometric_def, ← hk]
    ring
  have hb := foldr_thetaShift_const_mul k (fun z => z ^ (1 - b₀) *
    regularizedGeneralizedHypergeometric ((a : Multiset ℂ).map (1 + · - b₀))
      ((2 - b₀) ::ₘ ((b : Multiset ℂ).erase b₀).map (1 + · - b₀)) z) (b.map (· - 1))
  rw [List.foldr_map, List.foldr_map] at hb
  simp only at he ⊢
  rw [hw, hb, thetaShift_const_mul, foldr_thetaShift_const_mul]
  linear_combination k * he

/-! ### The fundamental set at `0` -/

variable {q : ℕ}

/-- The solutions of the generalized hypergeometric equation at `0` (DLMF 16.8.6), indexed by
`Fin (q + 1)`: the function `F(𝐚; 𝐛; z)` for the index `0`, and
`wⱼ(z) = z^{1−bⱼ} F(1 + 𝐚 − bⱼ; 2 − bⱼ, 1 + b₁ − bⱼ, …, 1 + b_q − bⱼ; z)`, with `1 + bⱼ − bⱼ`
omitted, for the index of `bⱼ`. -/
def hypergeometricLocalSolution (a : Multiset ℂ) (b : Fin q → ℂ) : Fin (q + 1) → ℂ → ℂ :=
  Fin.cases (generalizedHypergeometric a (Finset.univ.val.map b)) fun j z =>
    z ^ (1 - b j) * generalizedHypergeometric (a.map (1 + · - b j))
      ((2 - b j) ::ₘ (Finset.univ.erase j).val.map fun k => 1 + b k - b j) z

/-- The solution at `0` with exponent `0` is `F(𝐚; 𝐛; ·)`. -/
@[simp]
theorem hypergeometricLocalSolution_zero (a : Multiset ℂ) (b : Fin q → ℂ) :
    hypergeometricLocalSolution a b 0 = generalizedHypergeometric a (Finset.univ.val.map b) :=
  (rfl)

/-- The solution at `0` with exponent `1 − bⱼ`. -/
@[simp]
theorem hypergeometricLocalSolution_succ (a : Multiset ℂ) (b : Fin q → ℂ) (j : Fin q) :
    hypergeometricLocalSolution a b j.succ = fun z =>
      z ^ (1 - b j) * generalizedHypergeometric (a.map (1 + · - b j))
        ((2 - b j) ::ₘ (Finset.univ.erase j).val.map fun k => 1 + b k - b j) z :=
  (rfl)

/-- The lower parameters of `wⱼ`, written with `Multiset.erase`. -/
private theorem map_erase_eq (b : Fin q → ℂ) (j : Fin q) :
    ((Finset.univ.erase j).val.map fun k => 1 + b k - b j) =
      ((Finset.univ.val.map b).erase (b j)).map (1 + · - b j) := by
  rw [Finset.erase_val, ← Multiset.map_erase_of_mem b _ (Finset.mem_univ_val j), Multiset.map_map]
  rfl

/-- The solutions at `0` are holomorphic on the slit domain. -/
theorem analyticOnNhd_hypergeometricLocalSolution {a : Multiset ℂ} {b : Fin q → ℂ}
    (h : a.card ≤ q + 1) (i : Fin (q + 1)) :
    AnalyticOnNhd ℂ (hypergeometricLocalSolution a b i)
      (slitPlane ∩ hgDomain a (Finset.univ.val.map b)) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (analyticOnNhd_generalizedHypergeometric (by simpa using h)).mono inter_subset_right
  · intro z hz
    have hq := Nat.sub_add_cancel j.pos
    refine (analyticAt_id.cpow analyticAt_const hz.1).mul
      (analyticOnNhd_generalizedHypergeometric (by simpa [hq] using h) z ?_)
    rw [hgDomain_congr_card (a := a) (b := Finset.univ.val.map b) (by simp) (by simp [hq])]
    exact hz.2

/-- **DLMF 16.8.6**: every member of the family `F(𝐚; 𝐛; ·), w₁, …, w_q` solves the generalized
hypergeometric equation 16.8.3 on the slit domain. -/
theorem hypergeometricLocalSolution_equation {a : List ℂ} {b : Fin q → ℂ} (h : a.length ≤ q + 1)
    (i : Fin (q + 1)) {z : ℂ}
    (hz : z ∈ slitPlane ∩ hgDomain (a : Multiset ℂ) (Finset.univ.val.map b)) :
    thetaShift 0 ((List.ofFn b).foldr (fun c g => thetaShift (c - 1) g)
        (hypergeometricLocalSolution (a : Multiset ℂ) b i)) z -
      z * a.foldr (fun c g => thetaShift c g)
        (hypergeometricLocalSolution (a : Multiset ℂ) b i) z = 0 := by
  have hz' := hz.2
  rw [Fin.univ_val_map] at hz'
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [hypergeometricLocalSolution_zero, Fin.univ_val_map]
    exact generalizedHypergeometric_equation a (List.ofFn b) (by simpa using h) hz'
  · rw [hypergeometricLocalSolution_succ, map_erase_eq, Fin.univ_val_map]
    exact generalizedHypergeometric_solution_16_8_6 (by simpa using h)
      (List.mem_ofFn.2 ⟨j, rfl⟩) hz.1 hz'

/-- The plane or the cut plane, slit along `(−∞, 0]`, is preconnected. -/
private theorem isPreconnected_slitPlane_inter_hgDomain (a b : Multiset ℂ) :
    IsPreconnected (slitPlane ∩ hgDomain a b) := by
  by_cases h : a.card = b.card + 1
  · rw [hgDomain_of_card_eq h]
    exact isPreconnected_slitPlane_inter_setOf_one_sub_mem_slitPlane
  · rw [hgDomain_of_card_ne h, inter_univ]
    exact (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected

/-- The exponents `0, 1 − b₁, …, 1 − b_q` at `0` are distinct modulo `ℤ`. -/
private theorem pairwise_exponents_sub_ne_intCast {b : Fin q → ℂ} (hb : ∀ j, ∀ n : ℤ, b j ≠ n)
    (hbb : Pairwise fun i j => ∀ n : ℤ, b i - b j ≠ n) :
    Pairwise fun i j => ∀ n : ℤ, (Fin.cases 0 (fun j => 1 - b j) i : ℂ) -
      (Fin.cases 0 (fun j => 1 - b j) j : ℂ) ≠ n := by
  intro i j hij n
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j =>
      intro hn
      refine hb j (n + 1) ?_
      simp only [Fin.cases_zero, Fin.cases_succ] at hn
      push_cast
      linear_combination hn
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      intro hn
      refine hb i (1 - n) ?_
      simp only [Fin.cases_zero, Fin.cases_succ] at hn
      push_cast
      linear_combination -hn
    | succ j =>
      intro hn
      refine hbb (i := j) (j := i) (fun hji => hij (by rw [hji])) n ?_
      simp only [Fin.cases_succ] at hn
      linear_combination hn

/-- The solutions at `0` are `z^{ρᵢ} gᵢ(z)` with `gᵢ` holomorphic at `0`, `gᵢ(0) = 1`, and exponents
`ρᵢ` that are distinct modulo `ℤ`. -/
private theorem exists_hypergeometricLocalSolution_eq_cpow_mul {a : Multiset ℂ} {b : Fin q → ℂ}
    (h : a.card ≤ q + 1) (hb : ∀ j, ∀ n : ℤ, b j ≠ n)
    (hbb : Pairwise fun i j => ∀ n : ℤ, b i - b j ≠ n) :
    ∃ (ρ : Fin (q + 1) → ℂ) (g : Fin (q + 1) → ℂ → ℂ),
      (Pairwise fun i j => ∀ n : ℤ, ρ i - ρ j ≠ n) ∧
      (∀ i, AnalyticAt ℂ (g i) 0 ∧ g i 0 = 1) ∧
      ∀ i z, hypergeometricLocalSolution a b i z = z ^ ρ i * g i z := by
  refine ⟨Fin.cases 0 fun j => 1 - b j, Fin.cases (generalizedHypergeometric a
    (Finset.univ.val.map b)) fun j => generalizedHypergeometric (a.map (1 + · - b j))
      ((2 - b j) ::ₘ (Finset.univ.erase j).val.map fun k => 1 + b k - b j), ?_, ?_, ?_⟩
  · exact pairwise_exponents_sub_ne_intCast hb hbb
  · have h0 (a' b' : Multiset ℂ) : (0 : ℂ) ∈ hgDomain a' b' :=
      ball_subset_hgDomain a' b' (Metric.mem_ball_self one_pos)
    refine Fin.cases ⟨analyticOnNhd_generalizedHypergeometric (by simpa using h) 0 (h0 _ _),
      generalizedHypergeometric_apply_zero a ?_⟩ fun j =>
        ⟨analyticOnNhd_generalizedHypergeometric ?_ 0 (h0 _ _),
          generalizedHypergeometric_apply_zero _ ?_⟩
    · intro x hx k hk
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
      exact hb j (-k) (by simpa using hk)
    · simpa [Nat.sub_add_cancel j.pos] using h
    · intro x hx k hk
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · refine hb j (2 + k) ?_
        push_cast
        linear_combination -hk
      · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
        refine hbb (Finset.ne_of_mem_erase (Finset.mem_def.2 hi)) (-k - 1) ?_
        push_cast
        linear_combination hk
  · intro i z
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp

/-- **Linear independence of the solutions at `0`.** For `p ≤ q + 1`, if no `bⱼ` is an integer and
no two `bⱼ` differ by an integer, the functions `F(𝐚; 𝐛; ·), w₁, …, w_q` of DLMF 16.8.6 are linearly
independent on every nonempty open subset of the slit domain. -/
theorem linearIndependent_hypergeometricLocalSolution {a : Multiset ℂ} {b : Fin q → ℂ}
    (h : a.card ≤ q + 1) (hb : ∀ j, ∀ n : ℤ, b j ≠ n)
    (hbb : Pairwise fun i j => ∀ n : ℤ, b i - b j ≠ n) {V : Set ℂ} (hVo : IsOpen V)
    (hVn : V.Nonempty) (hV : V ⊆ slitPlane ∩ hgDomain a (Finset.univ.val.map b)) :
    LinearIndependent ℂ fun i => V.domRestrict (hypergeometricLocalSolution a b i) := by
  obtain ⟨ρ, g, hρ, hg, hsol⟩ := exists_hypergeometricLocalSolution_eq_cpow_mul h hb hbb
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  -- By the identity theorem, a relation on `V` holds on the whole slit domain.
  have hA : AnalyticOnNhd ℂ (fun z => ∑ i, c i * hypergeometricLocalSolution a b i z)
      (slitPlane ∩ hgDomain a (Finset.univ.val.map b)) :=
    Finset.analyticOnNhd_fun_sum _ fun i _ =>
      analyticOnNhd_const.mul (analyticOnNhd_hypergeometricLocalSolution h i)
  obtain ⟨v, hv⟩ := hVn
  have hzero := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_slitPlane_inter_hgDomain _ _) (hV hv)
    (eventually_of_mem (hVo.mem_nhds hv) fun z hz => by
      simpa using congrFun hc ⟨z, hz⟩)
  -- Near `0` it is a relation between powers with exponents distinct modulo `ℤ`.
  have hsum : ∀ᶠ z in 𝓝[slitPlane] 0, ∑ i, z ^ ρ i * (c i * g i z) = 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz hz1
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hzero ⟨hz, ball_subset_hgDomain _ _ hz1⟩)
    rw [hsol]
    ring
  have hci := eventually_eq_zero_of_sum_cpow_mul_eq_zero (s := Finset.univ)
    (fun i _ j _ hij => hρ hij)
    (fun i _ => nhdsWithin_le_nhds
      (analyticAt_const.mul (hg i).1).eventually_analyticAt) hsum (Finset.mem_univ i)
  have hgi : ∀ᶠ z in 𝓝[≠] 0, g i z ≠ 0 :=
    nhdsWithin_le_nhds ((hg i).1.continuousAt.eventually_ne (by simp [(hg i).2]))
  obtain ⟨z, hz, hz'⟩ := (hci.and hgi).exists
  exact (mul_eq_zero.1 hz).resolve_right hz'

/-- An equation of order `q + 1` on `V` with the same solutions as DLMF 16.8.3. -/
private theorem exists_linearEquation {a : List ℂ} {b : Fin q → ℂ} (h : a.length ≤ q + 1)
    {V : TopologicalSpace.Opens ℂ}
    (hV : (V : Set ℂ) ⊆ slitPlane ∩ hgDomain (a : Multiset ℂ) (Finset.univ.val.map b)) :
    ∃ E : TauCeti.LinearEquation V (q + 1), ∀ w, E.IsSolution w ↔
      AnalyticOnNhd ℂ w V ∧ ∀ z ∈ V,
        thetaShift 0 ((List.ofFn b).foldr (fun c g => thetaShift (c - 1) g) w) z -
          z * a.foldr (fun c g => thetaShift c g) w z = 0 := by
  have hcard : (List.ofFn b : Multiset ℂ).card = q := by simp
  have hU : ∀ z ∈ V, z ≠ 0 ∧
      ((a : Multiset ℂ).card = (List.ofFn b : Multiset ℂ).card + 1 → z ≠ 1) := by
    refine fun z hz => ⟨slitPlane_ne_zero (hV hz).1, fun hc hz1 => ?_⟩
    have h1 := (hV hz).2
    rw [Fin.univ_val_map] at h1
    exact slitPlane_ne_zero (mem_hgDomain.1 h1 hc) (by rw [hz1, sub_self])
  have key {m : ℕ} (hm : m = q) (E : TauCeti.LinearEquation V (m + 1)) {P : (ℂ → ℂ) → Prop}
      (hE : ∀ w, E.IsSolution w ↔ P w) :
      ∃ E' : TauCeti.LinearEquation V (q + 1), ∀ w, E'.IsSolution w ↔ P w := by
    subst hm
    exact ⟨E, hE⟩
  exact key hcard (generalizedHypergeometricLinearEquation _ _ (by simpa using h) hU) fun w =>
    isSolution_generalizedHypergeometricLinearEquation_iff _ hU

/-- The Wronskian of the solutions `F(𝐚; 𝐛; ·), w₁, …, w_q` of DLMF 16.8.6 has no zero on the slit
domain, if `p ≤ q + 1`, no `bⱼ` is an integer and no two `bⱼ` differ by an integer. -/
theorem derivWronskian_hypergeometricLocalSolution_ne_zero {a : Multiset ℂ} {b : Fin q → ℂ}
    (h : a.card ≤ q + 1) (hb : ∀ j, ∀ n : ℤ, b j ≠ n)
    (hbb : Pairwise fun i j => ∀ n : ℤ, b i - b j ≠ n) {z : ℂ}
    (hz : z ∈ slitPlane ∩ hgDomain a (Finset.univ.val.map b)) :
    TauCeti.derivWronskian (hypergeometricLocalSolution a b) z ≠ 0 := by
  obtain ⟨a, rfl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = a := ⟨a.toList, a.coe_toList⟩
  have ho := isOpen_slitPlane.inter (isOpen_hgDomain (a : Multiset ℂ) (Finset.univ.val.map b))
  obtain ⟨E, hE⟩ := exists_linearEquation (V := ⟨_, ho⟩) (by simpa using h) Subset.rfl
  exact TauCeti.LinearEquation.derivWronskian_ne_zero_of_linearIndependent (E := E)
    ⟨⟨z, hz⟩, isPreconnected_slitPlane_inter_hgDomain _ _⟩
    (fun i => (hE _).2 ⟨analyticOnNhd_hypergeometricLocalSolution h i, fun w hw =>
      hypergeometricLocalSolution_equation (by simpa using h) i hw⟩)
    (linearIndependent_hypergeometricLocalSolution h hb hbb ho ⟨z, hz⟩ Subset.rfl) hz

/-- **The fundamental set of solutions at `0`** (DLMF 16.8.6). Let `p ≤ q + 1`, let no `bⱼ` be an
integer and let no two `bⱼ` differ by an integer. On a connected open subset `V` of the domain of
`𝐅(𝐚; 𝐛; ·)` that avoids `(−∞, 0]`, every holomorphic solution `w` of the generalized hypergeometric
equation 16.8.3 is a linear combination of `F(𝐚; 𝐛; ·)` and the `q` functions
`z^{1−bⱼ} F(1 + 𝐚 − bⱼ; 2 − bⱼ, 1 + 𝐛 − bⱼ; z)`, with unique constant coefficients. -/
theorem existsUnique_eqOn_sum_hypergeometricLocalSolution {a : List ℂ} {b : Fin q → ℂ}
    (h : a.length ≤ q + 1) (hb : ∀ j, ∀ n : ℤ, b j ≠ n)
    (hbb : Pairwise fun i j => ∀ n : ℤ, b i - b j ≠ n) {V : Set ℂ} (hVo : IsOpen V)
    (hVc : IsConnected V) (hV : V ⊆ slitPlane ∩ hgDomain (a : Multiset ℂ) (Finset.univ.val.map b))
    {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w V)
    (he : ∀ z ∈ V, thetaShift 0 ((List.ofFn b).foldr (fun c g => thetaShift (c - 1) g) w) z -
      z * a.foldr (fun c g => thetaShift c g) w z = 0) :
    ∃! c : Fin (q + 1) → ℂ,
      EqOn w (fun z => ∑ i, c i * hypergeometricLocalSolution (a : Multiset ℂ) b i z) V := by
  obtain ⟨E, hE⟩ := exists_linearEquation (V := ⟨V, hVo⟩) h hV
  have hs : ∃! c : Fin (q + 1) → ℂ,
      EqOn w (∑ i, c i • hypergeometricLocalSolution (a : Multiset ℂ) b i) V :=
    TauCeti.LinearEquation.existsUnique_eqOn_sum_smul_of_linearIndependent (E := E) hVc
      (fun i => (hE _).2 ⟨(analyticOnNhd_hypergeometricLocalSolution (by simpa using h) i).mono hV,
        fun z hz => hypergeometricLocalSolution_equation h i (hV hz)⟩)
      (linearIndependent_hypergeometricLocalSolution (by simpa using h) hb hbb hVo hVc.nonempty hV)
      ((hE w).2 ⟨hw.analyticOnNhd hVo, he⟩)
  simpa only [EqOn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hs

end Complex
