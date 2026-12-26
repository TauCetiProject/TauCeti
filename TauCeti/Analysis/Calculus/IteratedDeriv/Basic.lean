/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import Mathlib.Tactic.Module

/-!
# Basic lemmas on iterated derivatives

This file collects general results about `iteratedDeriv`:

* `TauCeti.iteratedDeriv_iteratedDeriv`: iterated derivatives compose additively.
* `TauCeti.iteratedDeriv_eqOn_of_derivative_tower`: in a finite sequence of functions linked by
  ordinary derivatives on an open set, the iterated derivatives of the initial function agree
  there with the later functions.
* `TauCeti.contDiff_of_finite_derivative_tower`, `TauCeti.iteratedDeriv_eq_of_derivative_tower`,
  `TauCeti.contDiff_of_derivative_tower`: in a finite or infinite sequence of functions linked by
  ordinary derivatives, the iterated derivatives of the initial function are the later functions,
  and the initial function is `C^m` or smooth.
* `ContDiffOn.hasDerivAt_and_hasDerivAt_deriv`: a function that is `C²` on an open set has
  derivative `deriv f` there, and `deriv f` has derivative `iteratedDeriv 2 f` there.
* `ContDiffOn.iteratedDeriv_of_isOpen`: on an open set, the `n`-th derivative of a `C^(m + n)`
  function is `C^m`.
* `TauCeti.iteratedDeriv_const_pi`: the `k`-th iterated derivative of a constant-across-coordinates
  family `ζ ↦ fun _ : α ↦ g ζ` is the constant family of `k`-th iterated derivatives.
* `TauCeti.iteratedDerivInr`: the `k`-th iterated derivative of `f : (σ ⊕ τ → 𝕜) → F` in the
  distinguished coordinate indexed by a unique type `τ`, together with its evaluation lemmas
  (`TauCeti.iteratedDerivInr_apply`, `TauCeti.iteratedDerivInr_zero`,
  `TauCeti.iteratedDerivInr_sumElim`, `TauCeti.iteratedDerivInr_const_pi`) and the
  Fréchet-derivative step (`DifferentiableAt.iteratedDerivInr_succ_eq_fderiv`).
* `ContDiff.hasDerivAt_iteratedDeriv`: the derivative of the `r`-th iterated derivative of a `C^n`
  function, `r < n`, is its `(r + 1)`-th iterated derivative.
* `ContDiff.iteratedDeriv_right`: the `i`-th iterated derivative of a `C^n` function is `C^m` for
  `m + i ≤ n`.
* `ContDiff.continuous_iteratedDeriv_snd`: for a `C^n` function `f` on `P × 𝕜`, the `k`-th
  derivative of `t ↦ f (p, t)`, `k ≤ n`, is jointly continuous in `(p, t)`.
* `ContDiffOn.differentiableOn_iteratedDeriv`: on an open set, every iterated derivative of order
  `< n` of a `C^n` function is differentiable.
* `TauCeti.iterate_smul_deriv_smul_eqOn_of_tower`: the same tower principle for the operator
  `g ↦ (x ↦ x • (d/dx)(x • g(x)))` in place of `d/dx`.
* `Set.EqOn.iterate_smul_deriv_smul_of_isOpen`: the iterates of that operator respect agreement on
  an open set.
* `TauCeti.iterate_smul_deriv_smul_eqOn_pow_smul_iteratedDeriv`: the operator identity
  `(x d/dx x)ⁿ = xⁿ (d/dx)ⁿ xⁿ` on `Cⁿ` functions (DLMF 13.3.29), which converts the derivative
  formulas of the confluent hypergeometric functions stated with `(x d/dx x)ⁿ` into ordinary
  iterated derivatives.

## References

* NIST Digital Library of Mathematical Functions, 13.3.29, <https://dlmf.nist.gov/13.3.E29>, for
  the operator identity `(x d/dx x)ⁿ = xⁿ (d/dx)ⁿ xⁿ`; DLMF cites the next reference for it.
* N. Fleury and A. Turbiner, *Polynomial relations in the Heisenberg algebra*, J. Math. Phys. 35
  (1994), no. 11, 6144–6149, <https://doi.org/10.1063/1.530733>.
-/

public section

open scoped ContDiff Topology

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The `n`-th derivative of the `k`-th derivative is the `(n + k)`-th derivative. -/
theorem iteratedDeriv_iteratedDeriv (n k : ℕ) (f : 𝕜 → E) :
    iteratedDeriv n (iteratedDeriv k f) = iteratedDeriv (n + k) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- In a tower of functions whose first `n` members have the stated successive ordinary
derivatives on an open set `U`, the `n`-th iterated derivative of the zeroth function agrees with
the `n`-th function on `U`. -/
theorem iteratedDeriv_eqOn_of_derivative_tower {F : ℕ → 𝕜 → E} {U : Set 𝕜} (hU : IsOpen U)
    {n : ℕ} (hF : ∀ k < n, ∀ x ∈ U, HasDerivAt (F k) (F (k + 1) x) x) :
    Set.EqOn (iteratedDeriv n (F 0)) (F n) U := by
  induction n with
  | zero => exact fun x _ ↦ by rw [iteratedDeriv_zero]
  | succ n ih =>
    intro x hx
    have h : iteratedDeriv n (F 0) =ᶠ[𝓝 x] F n :=
      Filter.eventually_of_mem (hU.mem_nhds hx) (ih fun k hk ↦ hF k (Nat.lt_succ_of_lt hk))
    rw [iteratedDeriv_succ]
    exact ((hF n n.lt_succ_self x hx).congr_of_eventuallyEq h).deriv

/-- A finite tower of functions up to order `m` with successive ordinary derivatives and
continuous top level gives a `C^m` zeroth function. -/
theorem contDiff_of_finite_derivative_tower (F : ℕ → 𝕜 → E) (m : ℕ)
    (hF : ∀ k < m, ∀ x, HasDerivAt (F k) (F (k + 1) x) x) (hcont : Continuous (F m)) :
    ContDiff 𝕜 m (F 0) := by
  have hiter : ∀ k ≤ m, iteratedDeriv k (F 0) = F k := by
    intro k hk
    induction k with
    | zero => exact iteratedDeriv_zero
    | succ k ih =>
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hk)]
      exact funext fun x ↦ (hF k hk x).deriv
  refine contDiff_nat_iff_iteratedDeriv.2 ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hiter k hk]
    rcases hk.eq_or_lt with rfl | hlt
    · exact hcont
    · exact Differentiable.continuous fun x ↦ (hF k hlt x).differentiableAt
  · rw [hiter k hk.le]
    exact fun x ↦ (hF k hk x).differentiableAt

/-- In a tower of functions with the stated successive ordinary derivatives, the `k`-th iterated
derivative of the zeroth function is the `k`-th function. -/
theorem iteratedDeriv_eq_of_derivative_tower {F : ℕ → 𝕜 → E}
    (hF : ∀ k x, HasDerivAt (F k) (F (k + 1) x) x) (k : ℕ) : iteratedDeriv k (F 0) = F k :=
  funext fun x ↦
    iteratedDeriv_eqOn_of_derivative_tower isOpen_univ (fun j _ y _ ↦ hF j y) (Set.mem_univ x)

/-- A tower of functions with the stated successive ordinary derivatives gives a smooth zeroth
function. -/
theorem contDiff_of_derivative_tower (F : ℕ → 𝕜 → E)
    (hF : ∀ k x, HasDerivAt (F k) (F (k + 1) x) x) : ContDiff 𝕜 ∞ (F 0) := by
  apply contDiff_of_differentiable_iteratedDeriv (n := ⊤)
  intro k _
  rw [iteratedDeriv_eq_of_derivative_tower hF k]
  exact fun x ↦ (hF k x).differentiableAt

/-- A function that is `C²` on an open set `s` has derivative `deriv f x` at every `x ∈ s`, and
`deriv f` has derivative `iteratedDeriv 2 f x` there. -/
theorem _root_.ContDiffOn.hasDerivAt_and_hasDerivAt_deriv {f : 𝕜 → E} {s : Set 𝕜} {x : 𝕜}
    (hf : ContDiffOn 𝕜 2 f s) (hs : IsOpen s) (hx : x ∈ s) :
    HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  have hxs := hs.mem_nhds hx
  refine ⟨((hf.contDiffAt hxs).differentiableAt (by norm_num)).hasDerivAt, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (((hf.deriv_of_isOpen hs (m := 1) (by norm_num)).contDiffAt hxs).differentiableAt
    (by norm_num)).hasDerivAt

/-- On an open set, the `n`-th derivative of a `C^(m + n)` function is `C^m`. -/
theorem _root_.ContDiffOn.iteratedDeriv_of_isOpen {f : 𝕜 → E} {s : Set 𝕜} {m : ℕ∞ω} {n : ℕ}
    (hf : ContDiffOn 𝕜 (m + n) f s) (hs : IsOpen s) : ContDiffOn 𝕜 m (iteratedDeriv n f) s := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ']
    exact ih (hf.deriv_of_isOpen hs (by rw [Nat.cast_succ, add_assoc]))

variable {σ τ F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The `k`-th iterated derivative of a constant-across-coordinates family `ζ ↦ fun _ : α ↦ g ζ`
is the constant family of `k`-th iterated derivatives. -/
theorem iteratedDeriv_const_pi {α : Type*} [Fintype α] (k : ℕ) (g : 𝕜 → F) (w : 𝕜) :
    iteratedDeriv k (fun ζ (_ : α) ↦ g ζ) w = fun _ ↦ iteratedDeriv k g w := by
  by_cases hα : Nonempty α
  · induction k generalizing w with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun ζ (_ : α) ↦ g ζ) = fun ζ (_ : α) ↦ iteratedDeriv k g ζ :=
        funext ih
      rw [hfun]
      by_cases hd : DifferentiableAt 𝕜 (iteratedDeriv k g) w
      · exact (hasDerivAt_pi.mpr fun _ ↦ hd.hasDerivAt).deriv
      · have hd' : ¬ DifferentiableAt 𝕜 (fun ζ (_ : α) ↦ iteratedDeriv k g ζ) w := fun h ↦
          hd ((differentiableAt_pi.mp h) (Classical.arbitrary α))
        rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd']
        rfl
  · funext a
    exact (hα ⟨a⟩).elim

/-- The `k`-th iterated derivative of `f : (σ ⊕ τ → 𝕜) → F` in the distinguished coordinate indexed
by the unique type `τ`. -/
noncomputable def iteratedDerivInr [Unique τ] (k : ℕ) (f : (σ ⊕ τ → 𝕜) → F)
    (z : σ ⊕ τ → 𝕜) : F :=
  iteratedDeriv k (fun w ↦ f (Sum.elim (z ∘ Sum.inl) (fun _ ↦ w))) (z (.inr default))

/-- Unfolding `TauCeti.iteratedDerivInr` at a point `z`. -/
theorem iteratedDerivInr_apply [Unique τ] (k : ℕ) (f : (σ ⊕ τ → 𝕜) → F) (z : σ ⊕ τ → 𝕜) :
    iteratedDerivInr k f z =
      iteratedDeriv k (fun w ↦ f (Sum.elim (z ∘ Sum.inl) (fun _ ↦ w))) (z (.inr default)) := by
  rw [iteratedDerivInr]

/-- The `0`-th iterated derivative in the `Sum.inr` coordinate is the function itself. -/
@[simp]
theorem iteratedDerivInr_zero [Unique τ] (f : (σ ⊕ τ → 𝕜) → F) :
    iteratedDerivInr 0 f = f := by
  funext z
  simp only [iteratedDerivInr, iteratedDeriv_zero]
  congr 1
  funext j
  rcases j with i | t
  · rfl
  · simp [Unique.eq_default t]

/-- Evaluating `iteratedDerivInr k f` at `Sum.elim x (fun _ ↦ w)` gives the `k`-th iterated
derivative of the vertical slice `ζ ↦ f (Sum.elim x (fun _ ↦ ζ))` at `w`. -/
@[simp]
theorem iteratedDerivInr_sumElim [Unique τ] (k : ℕ) (f : (σ ⊕ τ → 𝕜) → F)
    (x : σ → 𝕜) (w : 𝕜) :
    iteratedDerivInr k f (Sum.elim x (fun _ ↦ w)) =
      iteratedDeriv k (fun ζ ↦ f (Sum.elim x (fun _ ↦ ζ))) w := by
  simp only [iteratedDerivInr, Sum.elim_comp_inl, Sum.elim_inr]

/-- Differentiating a constant-across-coordinates family `y ↦ fun _ : α ↦ f y` in the `Sum.inr`
coordinate commutes with forming the constant tuple. -/
theorem iteratedDerivInr_const_pi {α : Type*} [Fintype α] [Unique τ] (k : ℕ)
    (f : (σ ⊕ τ → 𝕜) → F) (z : σ ⊕ τ → 𝕜) :
    iteratedDerivInr k (fun y (_ : α) ↦ f y) z = fun _ ↦ iteratedDerivInr k f z :=
  iteratedDeriv_const_pi k _ _

end TauCeti

section ContDiff

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of the `r`-th iterated derivative of a `C^n` function, `r < n`, is its
`(r + 1)`-th iterated derivative. -/
theorem ContDiff.hasDerivAt_iteratedDeriv {f : 𝕜 → F} {n : ℕ∞ω} {r : ℕ} (hf : ContDiff 𝕜 n f)
    (hr : r < n) (x : 𝕜) : HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv r hr x).hasDerivAt

/-- The `i`-th iterated derivative of a `C^n` function is `C^m` when `m + i ≤ n`. -/
theorem ContDiff.iteratedDeriv_right {f : 𝕜 → F} {n m : ℕ∞ω} {i : ℕ} (hf : ContDiff 𝕜 n f)
    (hmn : m + i ≤ n) : ContDiff 𝕜 m (iteratedDeriv i f) := by
  have : iteratedDeriv i f = fun x ↦ iteratedFDeriv 𝕜 i f x (fun _ ↦ 1) :=
    funext fun x ↦ iteratedDeriv_eq_iteratedFDeriv
  rw [this]
  exact (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin i ↦ 𝕜) F fun _ ↦ 1).contDiff.comp
    (hf.iteratedFDeriv_right hmn)

/-- For a `C^n` function `f` on a product `P × 𝕜` and `k ≤ n`, the `k`-th derivative of
`t ↦ f (p, t)` in the scalar variable is jointly continuous in `(p, t)`. -/
theorem ContDiff.continuous_iteratedDeriv_snd {P : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] {f : P × 𝕜 → F} {n : ℕ∞ω} {k : ℕ} (hf : ContDiff 𝕜 n f) (hk : k ≤ n) :
    Continuous fun q : P × 𝕜 ↦ iteratedDeriv k (fun t ↦ f (q.1, t)) q.2 := by
  replace hf := hf.of_le hk
  clear hk
  induction k generalizing f with
  | zero => simpa using hf.continuous
  | succ k ih =>
    have hd (q : P × 𝕜) : HasDerivAt (fun t ↦ f (q.1, t)) (fderiv 𝕜 f q (0, 1)) q.2 :=
      ((hf.differentiable (by simp)).differentiableAt (x := q)).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    have hf' : ContDiff 𝕜 k fun q ↦ fderiv 𝕜 f q (0, 1) :=
      (hf.fderiv_right (m := k) (by simp)).clm_apply contDiff_const
    refine (ih hf').congr fun q ↦ ?_
    rw [iteratedDeriv_succ']
    exact congrArg (fun g ↦ iteratedDeriv k g q.2) (funext fun t ↦ ((hd (q.1, t)).deriv).symm)

end ContDiff

section IteratedDerivInr

variable {𝕜 σ τ F : Type*} [NontriviallyNormedField 𝕜] [Unique τ]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `TauCeti.iteratedDerivInr k f` is differentiable at `z`, then its `(k + 1)`-th derivative in
the `Sum.inr` coordinate equals its Fréchet derivative at `z` in the unit `Sum.inr` direction
`Sum.elim 0 (fun _ ↦ 1)`. -/
theorem DifferentiableAt.iteratedDerivInr_succ_eq_fderiv [Finite σ] {f : (σ ⊕ τ → 𝕜) → F} {k : ℕ}
    {z : σ ⊕ τ → 𝕜} (hf : DifferentiableAt 𝕜 (TauCeti.iteratedDerivInr k f) z) :
    TauCeti.iteratedDerivInr (k + 1) f z =
      fderiv 𝕜 (TauCeti.iteratedDerivInr k f) z (Sum.elim 0 (fun _ ↦ 1)) := by
  let _ := Fintype.ofFinite σ
  let v : σ ⊕ τ → 𝕜 := Sum.elim 0 (fun _ ↦ 1)
  let φ : 𝕜 → (σ ⊕ τ → 𝕜) := fun w ↦ z + (w - z (.inr default)) • v
  have hφ_eq (w : 𝕜) : φ w = Sum.elim (z ∘ Sum.inl) (fun _ ↦ w) := by
    ext (i | t)
    · simp [φ, v]
    · simp [φ, v, Unique.eq_default t]
  have hφ_deriv : HasDerivAt φ v (z (.inr default)) := by
    simpa [φ] using
      (((hasDerivAt_id (z (.inr default))).sub_const (z (.inr default))).smul_const v).const_add z
  have hφz : φ (z (.inr default)) = z := by simp [φ]
  have hGφ := hφz ▸ hf.hasFDerivAt
  have hstep : TauCeti.iteratedDerivInr (k + 1) f z =
      deriv (fun w ↦ TauCeti.iteratedDerivInr k f (φ w)) (z (.inr default)) := by
    simp only [TauCeti.iteratedDerivInr, hφ_eq, Sum.elim_comp_inl, Sum.elim_inr, iteratedDeriv_succ]
  rw [hstep]
  simpa [hφz, Function.comp_def] using (hGφ.comp_hasDerivAt (z (.inr default)) hφ_deriv).deriv

end IteratedDerivInr

/-- On an open set `s`, every iterated derivative of order `< n` of a `C^n` function is
differentiable on `s`. -/
theorem ContDiffOn.differentiableOn_iteratedDeriv {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {s : Set 𝕜} {n : ℕ∞ω} {m : ℕ}
    (hf : ContDiffOn 𝕜 n f s) (hmn : m < n) (hs : IsOpen s) :
    DifferentiableOn 𝕜 (iteratedDeriv m f) s :=
  (hf.differentiableOn_iteratedDerivWithin hmn hs.uniqueDiffOn).congr
    fun _ hz ↦ (iteratedDerivWithin_of_isOpen hs hz).symm

/-- In a tower of functions linked on an open set `U` by the operator
`g ↦ (x ↦ x • (d/dx)(x • g(x)))`, so that it sends each of the first `n` members to the next one
on `U`, the `n`-th iterate of the operator applied to the zeroth function agrees with the `n`-th
function on `U`. -/
theorem TauCeti.iterate_smul_deriv_smul_eqOn_of_tower {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : ℕ → 𝕜 → E} {U : Set 𝕜} (hU : IsOpen U)
    {n : ℕ} (hF : ∀ k < n, ∀ x ∈ U, x • deriv (fun t ↦ t • F k t) x = F (k + 1) x) :
    Set.EqOn ((fun g x ↦ x • deriv (fun t ↦ t • g t) x)^[n] (F 0)) (F n) U := by
  induction n with
  | zero => exact fun x _ ↦ rfl
  | succ n ih =>
    intro x hx
    have h : (fun t ↦ t • ((fun g x ↦ x • deriv (fun t ↦ t • g t) x)^[n] (F 0)) t) =ᶠ[𝓝 x]
        fun t ↦ t • F n t :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun t ht ↦
        congrArg (t • ·) (ih (fun k hk ↦ hF k (Nat.lt_succ_of_lt hk)) ht)
    rw [Function.iterate_succ_apply', h.deriv_eq]
    exact hF n n.lt_succ_self x hx

/-- The iterates of the operator `g ↦ (x ↦ x • (d/dx)(x • g(x)))` applied to two functions that
agree on an open set `U` agree on `U`. -/
theorem Set.EqOn.iterate_smul_deriv_smul_of_isOpen {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f g : 𝕜 → E} {U : Set 𝕜} (hfg : Set.EqOn f g U)
    (hU : IsOpen U) (n : ℕ) :
    -- `_root_.deriv`: inside this declaration `deriv` would resolve to `Set.EqOn.deriv`.
    Set.EqOn ((fun g x ↦ x • _root_.deriv (fun t ↦ t • g t) x)^[n] f)
      ((fun g x ↦ x • _root_.deriv (fun t ↦ t • g t) x)^[n] g) U := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    congr 1
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hU.mem_nhds hx] with t ht
    rw [ih ht]

/-- **The operator identity** `(x d/dx x)ⁿ = xⁿ (d/dx)ⁿ xⁿ` (DLMF 13.3.29): on an open set `U`
where `f` is `Cⁿ`, the `n`-th iterate of `g ↦ (x ↦ x • (d/dx)(x • g(x)))` applied to `f` is
`x ↦ xⁿ • (d/dx)ⁿ (xⁿ • f(x))`. -/
theorem TauCeti.iterate_smul_deriv_smul_eqOn_pow_smul_iteratedDeriv {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E}
    {U : Set 𝕜} (hU : IsOpen U) {n : ℕ} (hf : ContDiffOn 𝕜 n f U) :
    Set.EqOn ((fun g x ↦ x • deriv (fun t ↦ t • g t) x)^[n] f)
      (fun x ↦ x ^ n • iteratedDeriv n (fun t ↦ t ^ n • f t) x) U := by
  induction n with
  | zero => exact fun x _ ↦ by simp
  | succ n ih =>
    intro x hx
    set g : 𝕜 → E := fun t ↦ t ^ n • f t
    have hg : ContDiffOn 𝕜 (n + 1) g U := (contDiffOn_id.pow n).smul (by exact_mod_cast hf)
    -- The `n`-th iterate is `t ↦ tⁿ • φ(t)` near `x`, with `φ = (d/dx)ⁿ g` differentiable at `x`.
    have hφ : HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g x) x := by
      rw [iteratedDeriv_succ]
      exact ((hg.differentiableOn_iteratedDeriv (by exact_mod_cast n.lt_succ_self)
        hU).differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have heq : (fun t ↦ t • ((fun g x ↦ x • deriv (fun t ↦ t • g t) x)^[n] f) t) =ᶠ[𝓝 x]
        fun t ↦ t ^ (n + 1) • iteratedDeriv n g t := by
      filter_upwards [hU.mem_nhds hx] with t ht
      rw [ih (hf.of_le (by exact_mod_cast n.le_succ)) ht, smul_smul, pow_succ']
    have hfun : (fun t ↦ t ^ (n + 1) • f t) = fun t ↦ t • g t := by
      funext t
      rw [smul_smul, pow_succ']
    rw [Function.iterate_succ_apply', heq.deriv_eq,
      ((hasDerivAt_pow (n + 1) x).fun_smul hφ).deriv, hfun, Nat.add_sub_cancel]
    beta_reduce
    rw [TauCeti.iteratedDeriv_succ_id_smul n (hg.contDiffAt (hU.mem_nhds hx))]
    push_cast
    module
