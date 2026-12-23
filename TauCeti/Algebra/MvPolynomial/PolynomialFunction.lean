/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.NumberTheory.Bernoulli.Polynomials

/-!
# Rational polynomial functions on `ℤ^ι`

A function `f : (ι → ℤ) → ℚ` is a *polynomial function of total degree less than `n`* if it is
`v ↦ p(v)` for a polynomial `p` with rational coefficients in `MvPolynomial.totalDegreeLT ι ℚ n`,
that is, `p = 0` or `p` has total degree less than `n`. The strict bound makes `n = 0` the zero
function, which is the convention that suits inductions on dimension: an empty support has
dimension `-∞`.

The main result is a criterion by differences, for finite `ι`: if for every `i` the difference
`v ↦ f (v + eᵢ) - f v` is a polynomial function of total degree less than `n`, then `f` is one of
total degree less than `n + 1`. The arguments range over all of `ℤ^ι`, so negative values are
included. The proof sums the differences one variable at a time, using that the Bernoulli
polynomials give an antidifference of each power.

Also for finite `ι`, the mixed difference `∑_{s ⊆ ι} (-1)^{|ι| - |s|} f(1_s)` of a polynomial
function of total degree at most `|ι|` is the coefficient of the monomial `∏ i, Xᵢ`.

## Main declarations

* `TauCeti.latticeEval`: the linear map sending a rational polynomial to its function on `ℤ^ι`.
* `TauCeti.latticeEval_injective`: a rational polynomial is determined by its values on `ℤ^ι`.
* `TauCeti.polynomialFunctionLT`: the space of polynomial functions of total degree less than `n`.
* `TauCeti.mem_polynomialFunctionLT_succ_of_forall_sub_mem`: the criterion by differences.
* `TauCeti.sum_neg_one_pow_mul_latticeEval_indicator`: the mixed difference computes the
  coefficient of `∏ i, Xᵢ`.
-/

public section

open MvPolynomial

namespace TauCeti

variable {ι : Type*}

/-- The function on `ℤ^ι` defined by a polynomial with rational coefficients. -/
noncomputable def latticeEval (ι : Type*) : MvPolynomial ι ℚ →ₗ[ℚ] ((ι → ℤ) → ℚ) :=
  LinearMap.pi fun v ↦ (aeval fun i ↦ (v i : ℚ)).toLinearMap

@[simp]
theorem latticeEval_apply (p : MvPolynomial ι ℚ) (v : ι → ℤ) :
    latticeEval ι p v = eval (fun i ↦ (v i : ℚ)) p := by
  simp [latticeEval]

/-- A rational polynomial is determined by its values at integer points. -/
theorem latticeEval_injective : Function.Injective (latticeEval ι) := fun p q h ↦
  funext_set (fun _ ↦ Set.range ((↑) : ℤ → ℚ))
    (fun _ ↦ Set.infinite_range_of_injective Int.cast_injective) fun x hx ↦ by
      choose v hv using fun i ↦ hx i (Set.mem_univ i)
      obtain rfl : (fun i ↦ (v i : ℚ)) = x := _root_.funext hv
      simpa only [latticeEval_apply] using congrFun h v

variable (ι) in
/-- The functions on `ℤ^ι` defined by rational polynomials of total degree less than `n`. For
`n = 0` only the zero function is allowed. -/
noncomputable def polynomialFunctionLT (n : ℕ) : Submodule ℚ ((ι → ℤ) → ℚ) :=
  (totalDegreeLT ι ℚ n).map (latticeEval ι)

theorem mem_polynomialFunctionLT_iff {n : ℕ} {f : (ι → ℤ) → ℚ} :
    f ∈ polynomialFunctionLT ι n ↔
      ∃ p ∈ totalDegreeLT ι ℚ n, latticeEval ι p = f := by
  rw [polynomialFunctionLT, Submodule.mem_map]

theorem polynomialFunctionLT_mono : Monotone (polynomialFunctionLT ι) := fun _ _ h ↦
  Submodule.map_mono fun _ hp ↦
    mem_totalDegreeLT.mpr ((mem_totalDegreeLT.mp hp).imp_right (·.trans_le h))

@[simp]
theorem polynomialFunctionLT_zero : polynomialFunctionLT ι 0 = ⊥ := by
  rw [polynomialFunctionLT, totalDegreeLT_zero, Submodule.map_bot]

/-- Polynomial functions of total degree less than `n + 1` are those given by a polynomial of
total degree at most `n`. -/
theorem mem_polynomialFunctionLT_succ_iff {n : ℕ} {f : (ι → ℤ) → ℚ} :
    f ∈ polynomialFunctionLT ι (n + 1) ↔
      ∃ p : MvPolynomial ι ℚ, p.totalDegree ≤ n ∧ latticeEval ι p = f := by
  simp only [mem_polynomialFunctionLT_iff, totalDegreeLT_succ, mem_restrictTotalDegree]

/-- A constant function is a polynomial function of total degree less than `n + 1`. -/
theorem const_mem_polynomialFunctionLT_succ (n : ℕ) (c : ℚ) :
    (fun _ ↦ c) ∈ polynomialFunctionLT ι (n + 1) :=
  mem_polynomialFunctionLT_succ_iff.mpr
    ⟨C c, by simp, _root_.funext fun v ↦ by simp [latticeEval_apply]⟩

variable [DecidableEq ι]

/-- A monomial of degree less than `n` is the difference in the `i`-th direction of a polynomial
function of total degree less than `n + 1`. -/
private theorem exists_sub_eq_monomial (i : ι) {n : ℕ} {m : ι →₀ ℕ} (hm : m.degree < n) :
    ∃ g ∈ polynomialFunctionLT ι (n + 1),
      ∀ v, g (v + Pi.single i 1) - g v = latticeEval ι (monomial m 1) v := by
  obtain ⟨B, hBdeg, hB⟩ := Polynomial.exists_eval_add_one_sub_eval_eq_pow (m i)
  -- `Xᵐ = X^{m - mᵢ eᵢ} Xᵢ^{mᵢ}`, and only the last factor changes with the `i`-th coordinate.
  have hsplit (v : ι → ℤ) : latticeEval ι (monomial m 1) v =
      eval (fun j ↦ (v j : ℚ)) (monomial (m.erase i) 1) * (v i : ℚ) ^ m i := by
    conv_lhs => rw [latticeEval_apply, ← Finsupp.erase_add_single i m]
    rw [← mul_one (1 : ℚ), ← monomial_mul_monomial, map_mul, mul_one]
    simp [eval_monomial (s := .single _ _)]
  have herase (v : ι → ℤ) : eval (fun j ↦ (((v + Pi.single i 1 : ι → ℤ) j : ℤ) : ℚ))
      (monomial (m.erase i) 1) = eval (fun j ↦ (v j : ℚ)) (monomial (m.erase i) (1 : ℚ)) := by
    rw [eval_monomial, eval_monomial]
    refine congrArg _ (Finsupp.prod_congr fun j hj ↦ ?_)
    have hji : j ≠ i := by rintro rfl; simp at hj
    simp [hji]
  refine ⟨latticeEval ι (monomial (m.erase i) 1 * B.toMvPolynomial i),
    mem_polynomialFunctionLT_succ_iff.mpr ⟨_, ?_, rfl⟩, fun v ↦ ?_⟩
  · have hdeg : (m.erase i).degree + m i = m.degree := by
      conv_rhs => rw [← Finsupp.erase_add_single i m]
      simp
    have hB' : B ∈ Polynomial.degreeLT ℚ (m i + 1 + 1) := Polynomial.mem_degreeLT.mpr <|
      (Polynomial.degree_le_of_natDegree_le hBdeg).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    exact (mem_restrictTotalDegree _ _ _).mp <| restrictTotalDegree_mono ι ℚ (by omega) <|
      mul_mem_restrictTotalDegree (monomial_mem_restrictTotalDegree le_rfl 1)
        (toMvPolynomial_mem_restrictTotalDegree hB' i)
  · rw [hsplit, latticeEval_apply, latticeEval_apply, map_mul, map_mul, herase,
      eval_toMvPolynomial, eval_toMvPolynomial, ← mul_sub, ← hB]
    simp

/-- Every polynomial function of total degree less than `n` is the difference in the `i`-th
direction of one of total degree less than `n + 1`. -/
private theorem exists_sub_eq (i : ι) {n : ℕ} {f : (ι → ℤ) → ℚ}
    (hf : f ∈ polynomialFunctionLT ι n) :
    ∃ g ∈ polynomialFunctionLT ι (n + 1), ∀ v, g (v + Pi.single i 1) - g v = f v := by
  obtain ⟨p, hp, rfl⟩ := mem_polynomialFunctionLT_iff.mp hf
  clear hf
  cases n with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp_all⟩
  | succ n => ?_
  rw [totalDegreeLT_succ, restrictTotalDegree_eq_span] at hp
  induction hp using Submodule.span_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨g, hg, hgv⟩ := hp
    obtain ⟨g', hg', hgv'⟩ := hq
    exact ⟨g + g', Submodule.add_mem _ hg hg', fun v ↦ by
      rw [map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, ← hgv, ← hgv']; ring⟩
  | smul c p _ hp =>
    obtain ⟨g, hg, hgv⟩ := hp
    exact ⟨c • g, Submodule.smul_mem _ c hg, fun v ↦ by
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← hgv, smul_sub]⟩
  | mem p hp =>
    obtain ⟨m, hm, rfl⟩ := hp
    exact exists_sub_eq_monomial i (Nat.lt_succ_iff.mpr hm)

/-- Setting the coordinates in `s` to zero preserves polynomial functions of total degree less
than `n`. -/
private theorem comp_piecewise_zero_mem (s : Finset ι) {n : ℕ} {f : (ι → ℤ) → ℚ}
    (hf : f ∈ polynomialFunctionLT ι n) :
    (fun v ↦ f (s.piecewise (0 : ι → ℤ) v)) ∈ polynomialFunctionLT ι n := by
  cases n with
  | zero =>
    obtain rfl : f = 0 := by simpa using hf
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨p, hp, rfl⟩ := mem_polynomialFunctionLT_succ_iff.mp hf
    refine mem_polynomialFunctionLT_succ_iff.mpr
      ⟨aeval (fun i ↦ if i ∈ s then 0 else X i) p, ?_, _root_.funext fun v ↦ ?_⟩
    · rw [← mem_restrictTotalDegree] at hp ⊢
      exact aeval_mem_restrictTotalDegree p (fun i _ ↦ by split_ifs <;> simp) hp
    · rw [latticeEval_apply, latticeEval_apply, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval,
        RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval]
      congr 2
      ext i
      by_cases h : i ∈ s <;> simp [h]

/-- **Polynomial functions are detected by their differences.** Let `ι` be finite and
`f : ℤ^ι → ℚ` a function. If for every `i` the difference `v ↦ f (v + eᵢ) - f v` is a polynomial
function of total degree less than `n`, then `f` is a polynomial function of total degree less than
`n + 1`. -/
theorem mem_polynomialFunctionLT_succ_of_forall_sub_mem [Finite ι] {n : ℕ} {f : (ι → ℤ) → ℚ}
    (hf : ∀ i, (fun v ↦ f (v + Pi.single i 1) - f v) ∈ polynomialFunctionLT ι n) :
    f ∈ polynomialFunctionLT ι (n + 1) := by
  have := Fintype.ofFinite ι
  -- Setting the coordinates in `s` to zero changes `f` by a polynomial function.
  suffices h : ∀ s : Finset ι,
      (fun v ↦ f v - f (s.piecewise (0 : ι → ℤ) v)) ∈ polynomialFunctionLT ι (n + 1) by
    have h' := Submodule.add_mem _ (h Finset.univ) (const_mem_polynomialFunctionLT_succ n (f 0))
    convert h' using 1
    ext v
    simp
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const_mem_polynomialFunctionLT_succ n 0
  | insert i s hi ih =>
    obtain ⟨g, hg, hgv⟩ := exists_sub_eq i (hf i)
    -- `f - g` does not depend on the `i`-th coordinate.
    have hinv (v : ι → ℤ) (t : ℤ) :
        f (v + Pi.single i t) - g (v + Pi.single i t) = f v - g v := by
      induction t using Int.induction_on with
      | zero => simp
      | succ t ht =>
        have := hgv (v + Pi.single i (t : ℤ))
        rw [Pi.single_add, ← add_assoc]
        linarith
      | pred t ht =>
        have := hgv (v + Pi.single i (-(t : ℤ) - 1))
        rw [add_assoc, ← Pi.single_add, sub_add_cancel] at this
        linarith
    have hzero (v : ι → ℤ) : f v - f (({i} : Finset ι).piecewise (0 : ι → ℤ) v) =
        g v - g (({i} : Finset ι).piecewise (0 : ι → ℤ) v) := by
      have h : v = ({i} : Finset ι).piecewise (0 : ι → ℤ) v + Pi.single i (v i) := by
        ext j
        rcases eq_or_ne j i with rfl | hj <;> simp [*]
      have := hinv (({i} : Finset ι).piecewise (0 : ι → ℤ) v) (v i)
      rw [← h] at this
      linarith
    have hins (v : ι → ℤ) : (insert i s).piecewise (0 : ι → ℤ) v =
        ({i} : Finset ι).piecewise (0 : ι → ℤ) (s.piecewise (0 : ι → ℤ) v) := by
      ext j
      by_cases hj : j = i <;> by_cases hjs : j ∈ s <;> simp [Finset.piecewise, hj, hjs]
    have h₁ := Submodule.sub_mem _ hg (comp_piecewise_zero_mem {i} hg)
    convert Submodule.add_mem _ ih (comp_piecewise_zero_mem s h₁) using 1
    ext v
    have := hzero (s.piecewise (0 : ι → ℤ) v)
    simp only [Pi.add_apply, Pi.sub_apply, hins]
    linarith

omit [DecidableEq ι] in
/-- **The mixed difference is the coefficient of `∏ i, Xᵢ`.** For a rational polynomial `p` of
total degree at most the number of variables, the alternating sum
`∑_{s ⊆ ι} (-1)^{|ι| - |s|} p(1_s)` over the vertices of the unit cube is the coefficient of
`∏ i, Xᵢ` in `p`. -/
theorem sum_neg_one_pow_mul_latticeEval_indicator [Fintype ι] (p : MvPolynomial ι ℚ)
    (hp : p.totalDegree ≤ Fintype.card ι) :
    ∑ s : Finset ι, (-1) ^ (Fintype.card ι - s.card) *
      latticeEval ι p ((s : Set ι).indicator 1) = p.coeff (Finsupp.equivFunOnFinite.symm 1) := by
  classical
  -- On the monomial `Xᵐ` the sum is `∏ i, (1 ^ mᵢ - 0 ^ mᵢ)`.
  have hmon (m : ι →₀ ℕ) : ∑ s : Finset ι, (-1) ^ (Fintype.card ι - s.card) *
      ∏ i, ((((s : Set ι).indicator 1 i : ℤ) : ℚ) ^ m i) = ∏ i, ((1 : ℚ) + -0 ^ m i) := by
    rw [Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.prod_mul_prod_compl s, Finset.prod_neg, Finset.prod_const_one, one_mul,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl]
    rw [Finset.prod_congr rfl (g := fun _ ↦ (1 : ℚ)) fun i hi ↦ by simp [hi],
      Finset.prod_const_one, one_mul]
    exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi])
  have heval (v : ι → ℤ) : latticeEval ι p v =
      ∑ m ∈ p.support, p.coeff m * ∏ i, (v i : ℚ) ^ m i := by
    rw [latticeEval_apply, eval_eq']
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (p.coeff _), ← Finset.mul_sum, hmon]
  rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm 1)]
  · simp
  · intro m hm hne
    -- Since `|m| ≤ |ι|` and `m ≠ 1`, some exponent of `m` is zero.
    obtain ⟨i, hi⟩ : ∃ i, m i = 0 := by
      by_contra! h
      refine hne (Finsupp.ext fun i ↦ ?_)
      have hle : ∑ i, m i ≤ ∑ _i : ι, 1 := by
        have := (le_totalDegree hm).trans hp
        rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl] at this
        simpa using this
      have := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (h i)).mp
        (le_antisymm (Finset.sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (h i)) hle)
      simpa using (this i (Finset.mem_univ i)).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · intro h
    rw [notMem_support_iff.mp h, zero_mul]

end TauCeti
