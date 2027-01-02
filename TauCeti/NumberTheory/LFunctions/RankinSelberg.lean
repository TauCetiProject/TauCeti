/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EulerProduct.PairConvergence
public import TauCeti.NumberTheory.LFunctions.PartialLFunction
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting

/-!
# Partial Rankin–Selberg Euler products over a number field

Let `K` be a number field, `S` a set of finite places, and `α v j`, `β v l` complex numbers for
`v ∉ S`, with `j` and `l` in finite types. The partial Rankin–Selberg Euler product is

`L^S(s, α × β) = ∏_{v ∉ S} ∏_{j, l} (1 - α v j β v l q_v ^ (-s))⁻¹`, `q_v = N(v)`

(`TauCeti.LFunctions.pairPartialLFunction`). If `α v` and `β v` are the Satake parameters of the
components of automorphic representations `π` and `π'` at the unramified places `v ∉ S`, this is
`L^S(s, π × π')`. If `π` is unitary, the Satake parameters of its contragredient are the complex
conjugates, and `L^S(s, α × star α)` is `L^S(s, π × π^∨)`.

The main theorem is the argument of Jacquet and Shalika for absolute convergence. Suppose that the
numbers `α v j` are bounded by a fixed power of `q_v` and that `L^S(s, α × star α)` continues
holomorphically to `Re s > 1`. Then its Euler product converges absolutely on `Re s > 1`. The
continuation may have zeros a priori; that it has none is a consequence. It follows that

* `|α v j| ≤ q_v ^ (1/2)` for every `v ∉ S`;
* `L^S(s, α × β)` converges absolutely on `Re s > 1` if both `α` and `β` satisfy the hypotheses;
* `∏_{v ∉ S} ∏_j (1 - α v j q_v ^ (-s))⁻¹` converges absolutely on `Re s > 1`.

None of this uses a functional equation or the bound `|α v j| < q_v ^ (1/2)`.

## Main definitions

* `TauCeti.LFunctions.pairPartialLFunction S α β s`: the Euler product `L^S(s, α × β)`.
* `TauCeti.LFunctions.PairSummable S α β s`: absolute convergence of its logarithm at `s`.

## Main results

* `TauCeti.LFunctions.pairSummable_star_of_differentiableOn`: absolute convergence on `Re s > 1`
  from holomorphic continuation.
* `TauCeti.LFunctions.eqOn_pairPartialLFunction_star`: the continuation is the Euler product there.
* `TauCeti.LFunctions.norm_le_rpow_half_of_differentiableOn`: the bound `|α v j| ≤ q_v ^ (1/2)`.
* `TauCeti.LFunctions.PairSummable.of_star`: convergence for a pair from convergence for each
  family with its conjugate.
* `TauCeti.LFunctions.PairSummable.hasProd_partialLFunction`: convergence of the standard Euler
  product.

## References

* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. **103** (1981), Lemma (5.2) and Theorem (5.3).
* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*,
  Lecture 9.
-/

public section

open Complex IsDedekindDomain NumberField Polynomial TauCeti.EulerProduct
open scoped ComplexConjugate

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {S : Set (HeightOneSpectrum (𝓞 K))} {α : HeightOneSpectrum (𝓞 K) → ι → ℂ}
  {β : HeightOneSpectrum (𝓞 K) → κ → ℂ} {s : ℂ}

/-! ### The Euler product of a pair -/

/-- The **partial Rankin–Selberg Euler product**
`L^S(s, α × β) = ∏_{v ∉ S} ∏_{j, l} (1 - α v j β v l q_v ^ (-s))⁻¹` of two families of complex
numbers indexed by the finite places of a number field. Where the product does not converge, `tprod`
may take its junk value `1`. -/
noncomputable def pairPartialLFunction (S : Set (HeightOneSpectrum (𝓞 K)))
    (α : HeightOneSpectrum (𝓞 K) → ι → ℂ) (β : HeightOneSpectrum (𝓞 K) → κ → ℂ) (s : ℂ) : ℂ :=
  ∏' v : ↥Sᶜ, (∏ j : ι × κ,
    (1 - α v j.1 * β v j.2 * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)))⁻¹

/-- The defining formula of `pairPartialLFunction`. -/
theorem pairPartialLFunction_def (S : Set (HeightOneSpectrum (𝓞 K)))
    (α : HeightOneSpectrum (𝓞 K) → ι → ℂ) (β : HeightOneSpectrum (𝓞 K) → κ → ℂ) (s : ℂ) :
    pairPartialLFunction S α β s = ∏' v : ↥Sᶜ, (∏ j : ι × κ,
      (1 - α v j.1 * β v j.2 * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)))⁻¹ := (rfl)

/-- The Euler product of a pair is symmetric in the two families. -/
theorem pairPartialLFunction_comm (S : Set (HeightOneSpectrum (𝓞 K)))
    (α : HeightOneSpectrum (𝓞 K) → ι → ℂ) (β : HeightOneSpectrum (𝓞 K) → κ → ℂ) :
    pairPartialLFunction S α β = pairPartialLFunction S β α := by
  funext s
  simp_rw [pairPartialLFunction_def]
  refine tprod_congr fun v ↦ congrArg _ (Fintype.prod_equiv (Equiv.prodComm ι κ) _ _ fun j ↦ ?_)
  simp [mul_comm (α v j.1)]

/-- The Euler product of a pair is the partial L-function of the monic polynomials with roots
`α v j β v l`. -/
theorem pairPartialLFunction_eq_partialLFunction (S : Set (HeightOneSpectrum (𝓞 K)))
    (α : HeightOneSpectrum (𝓞 K) → ι → ℂ) (β : HeightOneSpectrum (𝓞 K) → κ → ℂ) :
    pairPartialLFunction S α β = partialLFunction (Fintype.card ι * Fintype.card κ)
      (fun v ↦ ∏ j : ι × κ, (X - C (α v j.1 * β v j.2))) S := by
  funext s
  rw [← Fintype.card_prod, partialLFunction_prod_X_sub_C, pairPartialLFunction_def]

/-- Multiplying the numbers `α v j` by `q_v ^ (-t)` shifts the Euler product by `t`. -/
theorem pairPartialLFunction_mul_cpow (S : Set (HeightOneSpectrum (𝓞 K)))
    (α : HeightOneSpectrum (𝓞 K) → ι → ℂ) (β : HeightOneSpectrum (𝓞 K) → κ → ℂ) (s t : ℂ) :
    pairPartialLFunction S (fun v j ↦ α v j * (Ideal.absNorm v.asIdeal : ℂ) ^ (-t)) β s =
      pairPartialLFunction S α β (s + t) := by
  rw [pairPartialLFunction_def, pairPartialLFunction_def]
  refine tprod_congr fun v ↦ congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [neg_add, cpow_add _ _ v.val.natCast_absNorm_ne_zero]
  ring

/-! ### Absolute convergence -/

/-- **Absolute convergence** of the logarithm of the Euler product `L^S(s, α × β)` at `s`:
the double series of `(∑ j, α v j ^ k) (∑ l, β v l ^ k) q_v ^ (-k s) / k` over `v ∉ S` and `k ≥ 1`
converges absolutely. -/
def PairSummable (S : Set (HeightOneSpectrum (𝓞 K))) (α : HeightOneSpectrum (𝓞 K) → ι → ℂ)
    (β : HeightOneSpectrum (𝓞 K) → κ → ℂ) (s : ℂ) : Prop :=
  Summable (logCoeff fun (v : ↥Sᶜ) (j : ι × κ) ↦
    α v j.1 * β v j.2 * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s))

/-- The defining formula of `PairSummable`. -/
theorem pairSummable_def : PairSummable S α β s ↔
    Summable (logCoeff fun (v : ↥Sᶜ) (j : ι × κ) ↦
      α v j.1 * β v j.2 * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)) := .rfl

/-- The norms of the places `v ∉ S` are not zero. -/
private theorem absNorm_ne_zero (v : ↥Sᶜ) : Ideal.absNorm v.val.asIdeal ≠ 0 :=
  v.val.natCast_absNorm_ne_zero (α := ℕ)

/-- Absolute convergence for a pair is symmetric in the two families. -/
theorem PairSummable.symm (h : PairSummable S α β s) : PairSummable S β α s := by
  rw [pairSummable_def] at h ⊢
  refine h.congr fun p ↦ ?_
  rw [logCoeff_def, logCoeff_def]
  refine congrArg (· / _) (Fintype.sum_equiv (Equiv.prodComm ι κ) _ _ fun j ↦ ?_)
  simp [mul_comm (α p.1 j.1)]

/-- Absolute convergence at `s` implies absolute convergence at every point with real part at least
`Re s`. -/
theorem PairSummable.of_re_le {s' : ℂ} (h : PairSummable S α β s) (hs : s.re ≤ s'.re) :
    PairSummable S α β s' :=
  summable_logCoeff_of_re_le absNorm_ne_zero hs h

/-- Where the logarithm converges absolutely, the Euler product `L^S(s, α × β)` converges
unconditionally. -/
theorem PairSummable.hasProd (h : PairSummable S α β s) :
    HasProd (fun v : ↥Sᶜ ↦ (∏ j : ι × κ,
      (1 - α v j.1 * β v j.2 * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)))⁻¹)
      (pairPartialLFunction S α β s) := by
  rw [pairPartialLFunction_def]
  exact (hasProd_exp_tsum_logCoeff h).multipliable.hasProd

/-- Where the logarithm converges absolutely, the Euler product `L^S(s, α × β)` is not zero. -/
theorem PairSummable.pairPartialLFunction_ne_zero (h : PairSummable S α β s) :
    pairPartialLFunction S α β s ≠ 0 := by
  rw [h.hasProd.unique (hasProd_exp_tsum_logCoeff h)]
  exact exp_ne_zero _

/-- If the logarithm converges absolutely on `Re s > σ`, then `L^S(s, α × β)` is holomorphic
there. -/
theorem differentiableOn_pairPartialLFunction {σ : ℝ}
    (h : ∀ s : ℂ, σ < s.re → PairSummable S α β s) :
    DifferentiableOn ℂ (pairPartialLFunction S α β) {s | σ < s.re} :=
  (differentiableOn_tprod absNorm_ne_zero h).congr fun _ _ ↦ pairPartialLFunction_def S α β _

/-- If `|α v j| ≤ q_v ^ a` and `|β v l| ≤ q_v ^ b` for `v ∉ S`, then `L^S(s, α × β)` converges
absolutely for `Re s > 1 + a + b`. -/
theorem pairSummable_of_norm_le {a b : ℝ}
    (hα : ∀ v ∉ S, ∀ j, ‖α v j‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ a)
    (hβ : ∀ v ∉ S, ∀ l, ‖β v l‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ b) (hs : 1 + a + b < s.re) :
    PairSummable S α β s := by
  refine summable_logCoeff_of_norm_le_rpow (θ := a + b)
    (fun v ↦ by exact_mod_cast two_le_absNorm_asIdeal_real v.val) (fun v j ↦ ?_) (by linarith)
    (summable_absNorm_rpow_subtype_of_one_lt Sᶜ (by linarith))
  rw [norm_mul, Real.rpow_add (two_pos.trans_le (two_le_absNorm_asIdeal_real v.val))]
  exact mul_le_mul (hα v v.property j.1) (hβ v v.property j.2) (norm_nonneg _) (by positivity)

/-- The Euler product of a pair converges absolutely wherever those of `α` and of `β` with their
conjugates do. -/
theorem PairSummable.of_star (hα : PairSummable S α (star α) s)
    (hβ : PairSummable S β (star β) s) : PairSummable S α β s :=
  summable_logCoeff_pair (α := fun v : ↥Sᶜ ↦ α v) (β := fun v : ↥Sᶜ ↦ β v) hα hβ

/-- If `L^S(s, α × star α)` converges absolutely at `s`, then `|α v j| ^ 2 < q_v ^ (Re s)`. -/
theorem PairSummable.norm_sq_lt (h : PairSummable S α (star α) s) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ S) (j : ι) : ‖α v j‖ ^ 2 < (Ideal.absNorm v.asIdeal : ℝ) ^ s.re := by
  have hq : 0 < (Ideal.absNorm v.asIdeal : ℝ) :=
    two_pos.trans_le (two_le_absNorm_asIdeal_real v)
  have h1 := norm_lt_one_of_summable_logCoeff h ⟨v, hv⟩ (j, j)
  rw [norm_mul, norm_mul, norm_natCast_cpow_of_pos (by exact_mod_cast hq), neg_re,
    Real.rpow_neg hq.le, ← div_eq_mul_inv, div_lt_one (by positivity)] at h1
  simpa [sq] using h1

open scoped ComplexOrder in
/-- If `L^S(s, α × star α)` converges absolutely at a real point `σ`, then its value there is real
and at least `1`. -/
theorem PairSummable.one_le {σ : ℝ} (h : PairSummable S α (star α) σ) :
    1 ≤ pairPartialLFunction S α (star α) σ := by
  rw [pairPartialLFunction_def]
  refine one_le_tprod_of_logCoeff_nonneg (fun p ↦ ?_) h
  refine (logCoeff_mul_right (fun (v : ↥Sᶜ) (j : ι × ι) ↦ α v j.1 * conj (α v j.2))
    (fun v ↦ (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-(σ : ℂ))) p).symm ▸
    mul_nonneg (logCoeff_mul_conj_nonneg (fun v : ↥Sᶜ ↦ α v) p) (pow_nonneg ?_ _)
  rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (Nat.cast_nonneg _), zero_le_real]
  positivity

/-- If `L^S(s, α × star α)` converges absolutely at `s` and `Re s > 1`, then so does the logarithm
of the standard Euler product `∏_{v ∉ S} ∏_j (1 - α v j q_v ^ (-s))⁻¹`. -/
theorem PairSummable.summable_logCoeff (h : PairSummable S α (star α) s) (hs : 1 < s.re) :
    Summable (logCoeff fun (v : ↥Sᶜ) (j : ι) ↦
      α v j * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)) := by
  have hnorm (v : ↥Sᶜ) : ‖(Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)‖ =
      (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s.re) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (absNorm_ne_zero v)), neg_re]
  refine summable_logCoeff_of_pair_conj (α := fun v : ↥Sᶜ ↦ α v) h ?_ fun v ↦ ?_
  · simpa only [hnorm] using summable_absNorm_rpow_subtype_of_one_lt Sᶜ hs
  · rw [hnorm]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (one_lt_two.trans_le (two_le_absNorm_asIdeal_real v.val)) (by linarith)

/-- If `L^S(s, α × star α)` converges absolutely at `s` and `Re s > 1`, then the standard partial
Euler product `∏_{v ∉ S} ∏_j (1 - α v j q_v ^ (-s))⁻¹` converges unconditionally at `s`. It is the
partial L-function of the polynomials with roots `α v j`. -/
theorem PairSummable.hasProd_partialLFunction (h : PairSummable S α (star α) s)
    (hs : 1 < s.re) :
    HasProd (fun v : ↥Sᶜ ↦ (∏ j, (1 - α v j * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)))⁻¹)
      (partialLFunction (Fintype.card ι) (fun v ↦ ∏ j, (X - C (α v j))) S s) := by
  rw [partialLFunction_prod_X_sub_C]
  exact (hasProd_exp_tsum_logCoeff (h.summable_logCoeff hs)).multipliable.hasProd

/-- If `L^S(s, α × star α)` converges absolutely at `s` and `Re s > 1`, then the standard partial
L-function is not zero at `s`. -/
theorem PairSummable.partialLFunction_ne_zero (h : PairSummable S α (star α) s)
    (hs : 1 < s.re) :
    partialLFunction (Fintype.card ι) (fun v ↦ ∏ j, (X - C (α v j))) S s ≠ 0 := by
  rw [(h.hasProd_partialLFunction hs).unique
    (hasProd_exp_tsum_logCoeff (h.summable_logCoeff hs))]
  exact exp_ne_zero _

/-! ### Absolute convergence from holomorphic continuation -/

section Continuation

variable {a x : ℝ} {G : ℂ → ℂ}
  (hα : ∀ v ∉ S, ∀ j, ‖α v j‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ a)
  (hG : DifferentiableOn ℂ G {s : ℂ | 1 < s.re})
  (hGeq : ∀ s : ℂ, x < s.re → pairPartialLFunction S α (star α) s = G s)
include hα hG hGeq

omit hG in
/-- On a half-plane given by the bound on the `α v j`, the Euler product converges absolutely and
its value is the continuation. -/
private theorem pairSummable_star_and_hasProd (hs : max x (1 + a + a) < s.re) :
    PairSummable S α (star α) s ∧ HasProd (fun v : ↥Sᶜ ↦ (∏ j : ι × ι,
      (1 - α v j.1 * conj (α v j.2) * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)))⁻¹) (G s) := by
  have h : PairSummable S α (star α) s := pairSummable_of_norm_le hα
    (fun v hv j ↦ by simpa using hα v hv j) ((le_max_right _ _).trans_lt hs)
  exact ⟨h, hGeq s ((le_max_left _ _).trans_lt hs) ▸ h.hasProd⟩

/-- **The theorem of Jacquet and Shalika on absolute convergence.** Let the numbers `α v j`, for
`v ∉ S`, be bounded by a fixed power of `q_v`. If `L^S(s, α × star α)` continues holomorphically to
`Re s > 1`, then its Euler product converges absolutely on `Re s > 1`. The continuation is not
assumed to be free of zeros. -/
theorem pairSummable_star_of_differentiableOn (hs : 1 < s.re) : PairSummable S α (star α) s :=
  summable_logCoeff_of_differentiableOn absNorm_ne_zero
    (logCoeff_mul_conj_nonneg fun v : ↥Sᶜ ↦ α v) (s₀ := ((max x (1 + a + a) + 1 : ℝ) : ℂ))
    (pairSummable_star_and_hasProd hα hGeq (by rw [ofReal_re]; exact lt_add_one _)).1 hG
    (fun _ hs ↦ (pairSummable_star_and_hasProd hα hGeq hs).2) hs

/-- Under the hypotheses of `pairSummable_star_of_differentiableOn`, the continuation is given by
the Euler product on all of `Re s > 1`. -/
theorem eqOn_pairPartialLFunction_star :
    Set.EqOn (pairPartialLFunction S α (star α)) G {s : ℂ | 1 < s.re} := fun _ hs ↦
  (pairSummable_star_of_differentiableOn hα hG hGeq hs).hasProd.unique <|
    hasProd_of_differentiableOn absNorm_ne_zero
      (logCoeff_mul_conj_nonneg fun v : ↥Sᶜ ↦ α v) (s₀ := ((max x (1 + a + a) + 1 : ℝ) : ℂ))
      (pairSummable_star_and_hasProd hα hGeq (by rw [ofReal_re]; exact lt_add_one _)).1 hG
      (fun _ hs ↦ (pairSummable_star_and_hasProd hα hGeq hs).2) hs

/-- Under the hypotheses of `pairSummable_star_of_differentiableOn`, `|α v j| ≤ q_v ^ (1/2)` for
every `v ∉ S`. -/
theorem norm_le_rpow_half_of_differentiableOn {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) (j : ι) :
    ‖α v j‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
  have hq : 0 < (Ideal.absNorm v.asIdeal : ℝ) :=
    two_pos.trans_le (two_le_absNorm_asIdeal_real v)
  have hsq : ‖α v j‖ ^ 2 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℝ) := by
    refine ge_of_tendsto ((Real.continuousAt_const_rpow hq.ne').tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))) ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have h := pairSummable_star_of_differentiableOn hα hG hGeq (s := (σ : ℂ)) (by simpa using hσ)
    simpa using (h.norm_sq_lt hv j).le
  rw [Real.rpow_one] at hsq
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le hsq

end Continuation

end TauCeti.LFunctions
