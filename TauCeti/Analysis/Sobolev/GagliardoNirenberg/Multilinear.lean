/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.Data.ENNReal.Holder

/-!
# The Gagliardo–Nirenberg and Moser estimates for multilinear maps

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and let
`2 ≤ p < ∞`. For a continuous multilinear map `B` in `r` arguments and compactly supported `C^k`
functions `w₀, …, w_{r-1}` with values in real inner product spaces, write

`X = ∏ₗ ‖wₗ‖_{L^∞}` and `Y = ∑ₗ ‖D^k wₗ‖_{L^p} ∏_{l' ≠ l} ‖w_{l'}‖_{L^∞}`.

This file proves the **Moser product estimate** for `B`
(`TauCeti.exists_eLpNorm_iteratedFDeriv_multilinear_le`): there is a constant `C`, independent of
`B` and the `wₗ`, with

`‖D^k (B (w₀, …, w_{r-1}))‖_{L^p} ≤ C ‖B‖ Y`,

for `k ≠ 0` or `r ≠ 0`. It is the `r`-argument form of the bilinear estimate
`TauCeti.exists_eLpNorm_iteratedFDeriv_bilinear_le`; for instance it bounds
`‖D^k (B (u, …, u))‖_{L^p}` by `C r ‖B‖ ‖u‖_{L^∞} ^ (r - 1) ‖D^k u‖_{L^p}`, which is linear in the
highest derivative of `u`. For `k ≠ 0` it follows from the **multilinear Gagliardo–Nirenberg
inequality** (`TauCeti.exists_eLpNorm_iteratedFDeriv_multilinear_le_rpow`): for `0 ≤ i ≤ k` and
`1 / q = (i / k) (1 / p)`,

`‖Dⁱ (B (w₀, …, w_{r-1}))‖_{L^q} ≤ C ‖B‖ X ^ (1 - i / k) Y ^ (i / k)`.

For `r = 1` this is the Gagliardo–Nirenberg inequality `TauCeti.exists_eLpNorm_iteratedFDeriv_le`
applied after a continuous linear map; the Moser estimate is its case `i = k`. For `k = 0` the
Moser estimate is Hölder's inequality.

## The argument

The inequality is proved by induction on the number `r` of arguments. For `r = 0` the function
`B ()` is constant, so its derivatives of positive order vanish. For `r + 1` arguments, curry
`B` in its first argument and flip the result to a multilinear map `B'` in the last `r`
arguments with values in `F₀ →L[ℝ] G`, of norm at most `‖B‖`; then
`B (w₀ x, …, w_r x) = Ψ x (w₀ x)` with `Ψ x = B' (w₁ x, …, w_r x)`. The Leibniz rule in `Lᵖ`
(`ContinuousLinearMap.eLpNorm_iteratedFDeriv_le_of_bilinear`) with the exponents `k p / a` and
`k p / (i - a)` bounds `‖Dⁱ (Ψ w₀)‖_{kp/i}` by the products
`‖Dᵃ Ψ‖_{kp/a} ‖D^{i - a} w₀‖_{kp/(i - a)}`. The first factor is bounded by the induction
hypothesis and the second by the Gagliardo–Nirenberg inequality. With `X'` and `Y'` for `Ψ` and
`A = ‖w₀‖_∞`, `D = ‖D^k w₀‖_p`, the product of the two bounds is

`X' ^ (1 - a / k) Y' ^ (a / k) A ^ (1 - (i - a) / k) D ^ ((i - a) / k)`
`  = (A X') ^ (1 - i / k) (A Y') ^ (a / k) (D X') ^ ((i - a) / k)`
`  ≤ (A X') ^ (1 - i / k) (A Y' + D X') ^ (i / k)`,

and `A X'` and `A Y' + D X'` are the quantities `X` and `Y` for `w₀, …, w_r`.

The induction changes the target space from `G` to `F₀ →L[ℝ] G`, which lies in a larger universe
when the `Fₗ` do; the induction is therefore carried out with targets in the universe of
`F₀ →L[ℝ] G`, and the theorems for an arbitrary target space follow through `ULift`.

## Main results

* `TauCeti.exists_eLpNorm_iteratedFDeriv_multilinear_le_rpow`: the multilinear
  Gagliardo–Nirenberg inequality.
* `TauCeti.exists_eLpNorm_iteratedFDeriv_multilinear_le`: the multilinear Moser product estimate.

## References

* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa (3) 13
  (1959), 115–162.
* M. E. Taylor, *Partial Differential Equations III*, 2nd ed., Springer, 2011, Chapter 13, §3.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

universe u v

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The interpolation step: the product of the bound `X ^ (1 - a / k) Y ^ (a / k)` for the first
factor and `A ^ (1 - b / k) D ^ (b / k)` for the second factor of a Leibniz term is at most
`(A X) ^ (1 - (a + b) / k) (A Y + D X) ^ ((a + b) / k)`. -/
private theorem rpow_mul_rpow_mul_rpow_mul_rpow_le {k a b : ℕ} (hab : a + b ≤ k)
    (X Y A D : ℝ≥0∞) :
    X ^ (1 - (a : ℝ) / k) * Y ^ ((a : ℝ) / k) * (A ^ (1 - (b : ℝ) / k) * D ^ ((b : ℝ) / k)) ≤
      (A * X) ^ (1 - ((a + b : ℕ) : ℝ) / k) * (A * Y + D * X) ^ (((a + b : ℕ) : ℝ) / k) := by
  have hα : 0 ≤ (a : ℝ) / k := by positivity
  have hβ : 0 ≤ (b : ℝ) / k := by positivity
  have hab' : ((a + b : ℕ) : ℝ) / k = (a : ℝ) / k + (b : ℝ) / k := by push_cast; rw [add_div]
  have hs : 0 ≤ 1 - ((a + b : ℕ) : ℝ) / k :=
    sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast hab) (Nat.cast_nonneg k))
  set s := 1 - ((a + b : ℕ) : ℝ) / k with hs_def
  have h1 : 1 - (a : ℝ) / k = s + (b : ℝ) / k := by rw [hs_def, hab']; ring
  have h2 : 1 - (b : ℝ) / k = s + (a : ℝ) / k := by rw [hs_def, hab']; ring
  rw [h1, h2, hab', ENNReal.rpow_add_of_nonneg _ _ hs hβ, ENNReal.rpow_add_of_nonneg _ _ hs hα,
    ENNReal.rpow_add_of_nonneg _ _ hα hβ]
  calc X ^ s * X ^ ((b : ℝ) / k) * Y ^ ((a : ℝ) / k) *
        (A ^ s * A ^ ((a : ℝ) / k) * D ^ ((b : ℝ) / k))
      = (A * X) ^ s * ((A * Y) ^ ((a : ℝ) / k) * (D * X) ^ ((b : ℝ) / k)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs, ENNReal.mul_rpow_of_nonneg _ _ hα,
          ENNReal.mul_rpow_of_nonneg _ _ hβ]
        ring
    _ ≤ (A * X) ^ s * ((A * Y + D * X) ^ ((a : ℝ) / k) * (A * Y + D * X) ^ ((b : ℝ) / k)) :=
        mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow le_self_add hα)
          (ENNReal.rpow_le_rpow le_add_self hβ))

/-- Splitting off the first argument in `∑ₗ D l ∏_{l' ≠ l} A l'`. -/
private theorem sum_mul_prod_erase_eq {r : ℕ} (A D : Fin (r + 1) → ℝ≥0∞) :
    ∑ l, D l * ∏ l' ∈ Finset.univ.erase l, A l' =
      A 0 * ∑ m : Fin r, D m.succ * ∏ m' ∈ Finset.univ.erase m, A m'.succ +
        D 0 * ∏ m : Fin r, A m.succ := by
  -- `D l ∏_{l' ≠ l} A l'` is the product of `A` with its value at `l` replaced by `D l`.
  have hupd {n : ℕ} (A D : Fin n → ℝ≥0∞) (l : Fin n) :
      D l * ∏ l' ∈ Finset.univ.erase l, A l' = ∏ l', Function.update A l (D l) l' := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ l), Finset.sdiff_singleton_eq_erase]
  have h0 : ∏ l', Function.update A 0 (D 0) l' = D 0 * ∏ m : Fin r, A m.succ := by
    rw [Fin.prod_univ_succ, Function.update_self]
    exact congrArg (D 0 * ·)
      (Finset.prod_congr rfl fun m _ ↦ Function.update_of_ne (Fin.succ_ne_zero m) _ _)
  have hs (m : Fin r) : ∏ l', Function.update A m.succ (D m.succ) l' =
      A 0 * ∏ m', Function.update (fun m' ↦ A m'.succ) m (D m.succ) m' := by
    rw [Fin.prod_univ_succ, Function.update_of_ne (Fin.succ_ne_zero m).symm]
    exact congrArg (A 0 * ·) (Finset.prod_congr rfl fun m' _ ↦
      congrFun (Function.update_comp_eq_of_injective A (Fin.succ_injective r) m (D m.succ)) m')
  calc ∑ l, D l * ∏ l' ∈ Finset.univ.erase l, A l'
      = ∑ l, ∏ l', Function.update A l (D l) l' :=
        Finset.sum_congr rfl fun l _ ↦ hupd A D l
    _ = D 0 * ∏ m : Fin r, A m.succ +
          ∑ m : Fin r, A 0 * ∏ m', Function.update (fun m' ↦ A m'.succ) m (D m.succ) m' := by
        rw [Fin.sum_univ_succ, h0, Finset.sum_congr rfl fun m _ ↦ hs m]
    _ = _ := by
        rw [add_comm, ← Finset.mul_sum]
        refine congrArg (· + _) (congrArg (A 0 * ·) (Finset.sum_congr rfl fun m _ ↦ ?_))
        exact (hupd (fun m' ↦ A m'.succ) (fun m ↦ D m.succ) m).symm

/-- One term of the Leibniz expansion of `Dⁱ (Ψ w₀)`: if the factor `L₁` from `Dᵃ Ψ` and the
factor `L₂` from `D^{i - a} w₀` satisfy their Gagliardo–Nirenberg type bounds, then their product,
with a coefficient `N ≤ 1` and a binomial factor `c`, is bounded by `(A X) ^ (1 - i / k)` times
`(A Y + D X) ^ (i / k)`. -/
private theorem leibniz_term_le {k a i : ℕ} (hai : a ≤ i) (hik : i ≤ k)
    {N c L₁ L₂ C₀ C₁ β β' A D X Y : ℝ≥0∞} (hN : N ≤ 1) (hβ : β' ≤ β)
    (h₁ : L₁ ≤ C₀ * β' * X ^ (1 - (a : ℝ) / k) * Y ^ ((a : ℝ) / k))
    (h₂ : L₂ ≤ C₁ * A ^ (1 - ((i - a : ℕ) : ℝ) / k) * D ^ (((i - a : ℕ) : ℝ) / k)) :
    N * c * L₁ * L₂ ≤
      c * C₀ * C₁ * (β * ((A * X) ^ (1 - (i : ℝ) / k) * (A * Y + D * X) ^ ((i : ℝ) / k))) := by
  have hint := rpow_mul_rpow_mul_rpow_mul_rpow_le (k := k) (a := a) (b := i - a) (by omega) X Y A D
  rw [Nat.add_sub_cancel' hai] at hint
  calc N * c * L₁ * L₂
      ≤ 1 * c * (C₀ * β * X ^ (1 - (a : ℝ) / k) * Y ^ ((a : ℝ) / k)) *
          (C₁ * A ^ (1 - ((i - a : ℕ) : ℝ) / k) * D ^ (((i - a : ℕ) : ℝ) / k)) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' hN le_rfl) (h₁.trans
          (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hβ) le_rfl) le_rfl))) h₂
    _ = c * C₀ * C₁ * (β * (X ^ (1 - (a : ℝ) / k) * Y ^ ((a : ℝ) / k) *
          (A ^ (1 - ((i - a : ℕ) : ℝ) / k) * D ^ (((i - a : ℕ) : ℝ) / k)))) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hint)

/-- Summing the bounds of the Leibniz terms of order `i ≤ k` against the constant obtained by
summing the coefficients over all orders `j ≤ k`. -/
private theorem sum_range_le_sum_range_mul {i k : ℕ} (hik : i ≤ k) (c : ℕ → ℕ → ℝ≥0)
    {f : ℕ → ℝ≥0∞} {Z : ℝ≥0∞} (h : ∀ a ∈ Finset.range (i + 1), f a ≤ c i a * Z) :
    ∑ a ∈ Finset.range (i + 1), f a ≤
      ((∑ j ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (j + 1), c j a : ℝ≥0) : ℝ≥0∞) * Z := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum]
  exact mul_le_mul' (ENNReal.coe_le_coe.2 (Finset.single_le_sum
    (f := fun j ↦ ∑ a ∈ Finset.range (j + 1), c j a) (fun _ _ ↦ zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hik)))) le_rfl

/-- The multilinear Gagliardo–Nirenberg bound with constant `C` for maps with arguments in the
`F l` and target spaces in the universe `max u v`, with the exponent `(i / (k p))⁻¹` of `Dⁱ`. -/
private def MultilinearGNBound (μ : Measure E) (p : ℝ≥0∞) (k : ℕ) {r : ℕ} (F : Fin r → Type u)
    [∀ l, NormedAddCommGroup (F l)] [∀ l, InnerProductSpace ℝ (F l)] (C : ℝ≥0) : Prop :=
  ∀ (G : Type (max u v)) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : ContinuousMultilinearMap ℝ F G) (w : ∀ l, E → F l),
    (∀ l, ContDiff ℝ k (w l)) → (∀ l, HasCompactSupport (w l)) → ∀ i ≤ k,
    eLpNorm (iteratedFDeriv ℝ i fun x ↦ B fun l ↦ w l x) ((i : ℝ≥0∞) * p⁻¹ / k)⁻¹ μ ≤
      C * ‖B‖ₑ * (∏ l, eLpNorm (w l) ∞ μ) ^ (1 - (i : ℝ) / k) *
        (∑ l, eLpNorm (iteratedFDeriv ℝ k (w l)) p μ *
          ∏ l' ∈ Finset.univ.erase l, eLpNorm (w l') ∞ μ) ^ ((i : ℝ) / k)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- With no arguments, `B ()` is a constant function: its `L^∞` norm is at most `‖B‖` and its
derivatives of positive order vanish. -/
private theorem multilinearGNBound_zero (p : ℝ≥0∞) (k : ℕ) (F : Fin 0 → Type u)
    [∀ l, NormedAddCommGroup (F l)] [∀ l, InnerProductSpace ℝ (F l)] :
    MultilinearGNBound.{u, v} μ p k F 1 := by
  intro G _ _ B w _ _ i _
  have hconst : (fun x ↦ B fun l ↦ w l x) = fun _ ↦ B fun l ↦ l.elim0 := by
    funext x
    congr 1
    funext l
    exact l.elim0
  rw [hconst]
  rcases eq_or_ne i 0 with rfl | hi0
  · have hB : ‖B fun l ↦ l.elim0‖ₑ ≤ ‖B‖ₑ :=
      eNorm_le_iff_norm_le.2 ((B.le_opNorm _).trans_eq (by simp))
    simpa [eLpNorm_iteratedFDeriv_zero, eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne μ)]
      using hB
  · rw [iteratedFDeriv_const_of_ne hi0]
    exact (eLpNorm_zero (ε := ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) G)).trans_le zero_le

/-- The induction step: from the bound for the last `r` arguments to the bound for `r + 1`
arguments. Write `B (w₀ x, …, w_r x) = Ψ x (w₀ x)` with `Ψ x = B' (w₁ x, …, w_r x)` for the
flipped curried map `B'`, and bound the terms of the Leibniz expansion of `Dⁱ (Ψ w₀)` by the
bound for `Ψ`, the Gagliardo–Nirenberg inequality for `w₀` and `leibniz_term_le`. -/
private theorem exists_multilinearGNBound_succ {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞) {k : ℕ}
    (hk : k ≠ 0) {r : ℕ} (F : Fin (r + 1) → Type u) [∀ l, NormedAddCommGroup (F l)]
    [∀ l, InnerProductSpace ℝ (F l)] {C₀ : ℝ≥0}
    (hC₀ : MultilinearGNBound.{u, v} μ p k (fun m : Fin r ↦ F m.succ) C₀) :
    ∃ C, MultilinearGNBound.{u, v} μ p k F C := by
  have hGN : ∀ j ≤ k, ∃ C : ℝ≥0, ∀ v : E → F 0, ContDiff ℝ k v → HasCompactSupport v →
      eLpNorm (iteratedFDeriv ℝ j v) ((j : ℝ≥0∞) * p⁻¹ / k)⁻¹ μ ≤
        C * eLpNorm v ∞ μ ^ (1 - (j : ℝ) / k) *
          eLpNorm (iteratedFDeriv ℝ k v) p μ ^ ((j : ℝ) / k) := fun j hj ↦
    exists_eLpNorm_iteratedFDeriv_le hp hp' hk hj (ENNReal.natCast_mul_inv_inv_div hk j)
  choose! CG hCG using hGN
  refine ⟨∑ j ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (j + 1),
    (j.choose a : ℝ≥0) * C₀ * CG (j - a), fun G _ _ B w hw hc i hi ↦ ?_⟩
  set B' := B.curryLeft.flipMultilinear with hB'_def
  have hB' : ‖B'‖ₑ ≤ ‖B‖ₑ := by
    rw [hB'_def, ← ofReal_norm, ← ofReal_norm, ContinuousLinearMap.norm_flipMultilinear,
      ContinuousMultilinearMap.curryLeft_norm]
  set Ψ : E → F 0 →L[ℝ] G := fun x ↦ B' fun m ↦ w m.succ x with hΨ_def
  have hfun : (fun x ↦ B fun l ↦ w l x) =
      fun x ↦ ContinuousLinearMap.id ℝ (F 0 →L[ℝ] G) (Ψ x) (w 0 x) := by
    funext x
    rw [ContinuousLinearMap.id_apply, hΨ_def, hB'_def,
      ContinuousLinearMap.flipMultilinear_apply_apply, ContinuousMultilinearMap.curryLeft_apply]
    exact congrArg B (Fin.cons_self_tail fun l ↦ w l x).symm
  have hX : ∏ l, eLpNorm (w l) ∞ μ = eLpNorm (w 0) ∞ μ * ∏ m : Fin r, eLpNorm (w m.succ) ∞ μ :=
    Fin.prod_univ_succ _
  have hY : ∑ l, eLpNorm (iteratedFDeriv ℝ k (w l)) p μ *
      ∏ l' ∈ Finset.univ.erase l, eLpNorm (w l') ∞ μ =
        eLpNorm (w 0) ∞ μ * ∑ m : Fin r, eLpNorm (iteratedFDeriv ℝ k (w m.succ)) p μ *
          ∏ m' ∈ Finset.univ.erase m, eLpNorm (w m'.succ) ∞ μ +
        eLpNorm (iteratedFDeriv ℝ k (w 0)) p μ * ∏ m : Fin r, eLpNorm (w m.succ) ∞ μ :=
    sum_mul_prod_erase_eq _ _
  rw [hfun, hX, hY, mul_assoc, mul_assoc]
  refine (ContinuousLinearMap.eLpNorm_iteratedFDeriv_le_of_bilinear (μ := μ) _
    (B'.contDiff.comp (contDiff_pi.2 fun m ↦ hw m.succ)) (hw 0) (k := i) (by exact_mod_cast hi)
    (ENNReal.one_le_inv_natCast_mul_inv_div (le_trans (by norm_num) hp) hi)
    (q := fun a ↦ ((a : ℝ≥0∞) * p⁻¹ / k)⁻¹) (r := fun a ↦ (((i - a : ℕ) : ℝ≥0∞) * p⁻¹ / k)⁻¹)
    fun a ha ↦ ENNReal.HolderTriple.natCast_mul_inv_div_of_le ha).trans
    (sum_range_le_sum_range_mul hi (fun j a ↦ (j.choose a : ℝ≥0) * C₀ * CG (j - a))
      fun a ha ↦ ?_)
  have hai : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hid : ‖ContinuousLinearMap.id ℝ (F 0 →L[ℝ] G)‖ₑ ≤ 1 := by
    simpa using eNorm_le_iff_norm_le.2 ((ContinuousLinearMap.norm_id_le (𝕜 := ℝ)
      (E := F 0 →L[ℝ] G)).trans_eq (norm_one (α := ℝ)).symm)
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
  exact leibniz_term_le hai hi hid hB'
    (hC₀ (F 0 →L[ℝ] G) B' (fun m ↦ w m.succ) (fun m ↦ hw m.succ) (fun m ↦ hc m.succ) a
      (hai.trans hi))
    (hCG (i - a) ((Nat.sub_le i a).trans hi) (w 0) (hw 0) (hc 0))

/-- The multilinear Gagliardo–Nirenberg bound holds for some constant, for any number of
arguments. -/
private theorem exists_multilinearGNBound {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞) {k : ℕ}
    (hk : k ≠ 0) (r : ℕ) (F : Fin r → Type u) [∀ l, NormedAddCommGroup (F l)]
    [∀ l, InnerProductSpace ℝ (F l)] :
    ∃ C, MultilinearGNBound.{u, v} μ p k F C := by
  induction r with
  | zero => exact ⟨1, multilinearGNBound_zero p k F⟩
  | succ r ih =>
    obtain ⟨C₀, hC₀⟩ := ih (fun m ↦ F m.succ)
    exact exists_multilinearGNBound_succ hp hp' hk F hC₀

variable {r : ℕ} {F : Fin r → Type u} [∀ l, NormedAddCommGroup (F l)]
  [∀ l, InnerProductSpace ℝ (F l)] {G : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The multilinear Gagliardo–Nirenberg inequality.** Let `2 ≤ p < ∞`, `0 ≤ i ≤ k` with
`k ≠ 0`, and let `q` be given by `1 / q = (i / k) (1 / p)`. There is a constant `C` such that for
every continuous multilinear map `B` and all compactly supported `C^k` functions `wₗ` with values
in real inner product spaces,

`‖Dⁱ (B (w₀, …, w_{r-1}))‖_{L^q} ≤ C ‖B‖ X ^ (1 - i / k) Y ^ (i / k)`,

where `X = ∏ₗ ‖wₗ‖_{L^∞}` and `Y = ∑ₗ ‖D^k wₗ‖_{L^p} ∏_{l' ≠ l} ‖w_{l'}‖_{L^∞}`. For one
argument this is the Gagliardo–Nirenberg inequality `TauCeti.exists_eLpNorm_iteratedFDeriv_le`;
for `i = k` it is the Moser estimate `TauCeti.exists_eLpNorm_iteratedFDeriv_multilinear_le`. -/
theorem exists_eLpNorm_iteratedFDeriv_multilinear_le_rpow {p q : ℝ≥0∞} (hp : 2 ≤ p)
    (hp' : p ≠ ∞) {i k : ℕ} (hk : k ≠ 0) (hik : i ≤ k) (hq : (k : ℝ≥0∞) * q⁻¹ = i * p⁻¹) :
    ∃ C : ℝ≥0, ∀ (B : ContinuousMultilinearMap ℝ F G) (w : ∀ l, E → F l),
      (∀ l, ContDiff ℝ k (w l)) → (∀ l, HasCompactSupport (w l)) →
      eLpNorm (iteratedFDeriv ℝ i fun x ↦ B fun l ↦ w l x) q μ ≤
        C * ‖B‖ₑ * (∏ l, eLpNorm (w l) ∞ μ) ^ (1 - (i : ℝ) / k) *
          (∑ l, eLpNorm (iteratedFDeriv ℝ k (w l)) p μ *
            ∏ l' ∈ Finset.univ.erase l, eLpNorm (w l') ∞ μ) ^ ((i : ℝ) / k) := by
  have hq' : q = ((i : ℝ≥0∞) * p⁻¹ / k)⁻¹ := by
    rw [← inv_inv q, (ENNReal.eq_div_iff (by exact_mod_cast hk) (ENNReal.natCast_ne_top k)).2 hq]
  obtain ⟨C, hC⟩ := exists_multilinearGNBound.{u, v} (μ := μ) hp hp' hk r F
  refine ⟨C, fun B w hw hc ↦ ?_⟩
  -- Pass to the target `ULift G`, in the universe `max u v`.
  set e := (LinearIsometryEquiv.ulift ℝ G).symm
  set B₁ : ContinuousMultilinearMap ℝ F (ULift.{u} G) :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap B
  have hB₁ : ‖B₁‖ₑ ≤ ‖B‖ₑ :=
    eNorm_le_iff_norm_le.2 (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
      fun m ↦ (e.norm_map (B m)).trans_le (B.le_opNorm m))
  have hfun : (fun x ↦ B₁ fun l ↦ w l x) = e ∘ fun x ↦ B fun l ↦ w l x := rfl
  have hwk : ContDiff ℝ k fun x l ↦ w l x := contDiff_pi.2 hw
  have hik' : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast hik
  have heq : eLpNorm (iteratedFDeriv ℝ i fun x ↦ B fun l ↦ w l x) q μ =
      eLpNorm (iteratedFDeriv ℝ i fun x ↦ B₁ fun l ↦ w l x) q μ :=
    eLpNorm_congr_norm_ae
      ((B.contDiff.comp hwk).continuous_iteratedFDeriv hik').aestronglyMeasurable
      ((B₁.contDiff.comp hwk).continuous_iteratedFDeriv hik').aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [hfun, e.norm_iteratedFDeriv_comp_left])
  rw [heq, hq']
  exact (hC (ULift.{u} G) B₁ w hw hc i hik).trans
    (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hB₁) le_rfl) le_rfl)

/-- **The multilinear Moser product estimate.** For `2 ≤ p < ∞` and every order `k`, there is a
constant `C` such that for every continuous multilinear map `B` and all compactly supported `C^k`
functions `wₗ` with values in real inner product spaces,

`‖D^k (B (w₀, …, w_{r-1}))‖_{L^p} ≤ C ‖B‖ ∑ₗ ‖D^k wₗ‖_{L^p} ∏_{l' ≠ l} ‖w_{l'}‖_{L^∞}`.

For two arguments this is the bilinear estimate `TauCeti.exists_eLpNorm_iteratedFDeriv_bilinear_le`.
For `k ≠ 0` the intermediate terms are controlled by the multilinear Gagliardo–Nirenberg
inequality `TauCeti.exists_eLpNorm_iteratedFDeriv_multilinear_le_rpow`; for `k = 0` the estimate
is Hölder's inequality. The case `k = 0`, `r = 0` is excluded: the right side is then `0`, while
the constant function `B ()` need not vanish. -/
theorem exists_eLpNorm_iteratedFDeriv_multilinear_le {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞)
    {k : ℕ} (hrk : k ≠ 0 ∨ r ≠ 0) :
    ∃ C : ℝ≥0, ∀ (B : ContinuousMultilinearMap ℝ F G) (w : ∀ l, E → F l),
      (∀ l, ContDiff ℝ k (w l)) → (∀ l, HasCompactSupport (w l)) →
      eLpNorm (iteratedFDeriv ℝ k fun x ↦ B fun l ↦ w l x) p μ ≤
        C * ‖B‖ₑ * ∑ l, eLpNorm (iteratedFDeriv ℝ k (w l)) p μ *
          ∏ l' ∈ Finset.univ.erase l, eLpNorm (w l') ∞ μ := by
  rcases eq_or_ne k 0 with rfl | hk
  · -- For `k = 0` this is Hölder's inequality, with `w l₀` in `Lᵖ` and the others in `L^∞`.
    have hr : r ≠ 0 := hrk.resolve_left (not_not.2 rfl)
    refine ⟨1, fun B w hw _ ↦ ?_⟩
    set l₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    simp only [eLpNorm_iteratedFDeriv_zero, ENNReal.coe_one, one_mul]
    have hae : ∀ᵐ x ∂μ, ∀ l, ‖w l x‖ₑ ≤ eLpNorm (w l) ∞ μ := by
      refine ae_all_iff.2 fun l ↦ ?_
      rw [eLpNorm_exponent_top (hw l).continuous.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
      (B.cont.comp (continuous_pi fun l ↦ (hw l).continuous)).aestronglyMeasurable
      (g := w l₀) (c := ‖B‖ₑ * ∏ l ∈ Finset.univ.erase l₀, eLpNorm (w l) ∞ μ) ?_).trans ?_
    · filter_upwards [hae] with x hx
      have hB : ‖B fun l ↦ w l x‖ₑ ≤ ‖B‖ₑ * ∏ l, ‖w l x‖ₑ := by
        simp only [← ofReal_norm]
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _,
          ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (B.le_opNorm _)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)] at hB
      calc _ ≤ ‖B‖ₑ * (‖w l₀ x‖ₑ * ∏ l ∈ Finset.univ.erase l₀, eLpNorm (w l) ∞ μ) :=
            hB.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.prod_le_prod fun l _ ↦ hx l)))
        _ = _ := by ring
    · rw [mul_assoc]
      exact mul_le_mul' le_rfl (by
        rw [mul_comm]
        exact Finset.single_le_sum (f := fun l ↦ eLpNorm (w l) p μ *
          ∏ l' ∈ Finset.univ.erase l, eLpNorm (w l') ∞ μ) (fun _ _ ↦ zero_le) (Finset.mem_univ l₀))
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_multilinear_le_rpow (μ := μ) (F := F) (G := G)
    hp hp' hk le_rfl rfl
  refine ⟨C, fun B w hw hc ↦ (hC B w hw hc).trans_eq ?_⟩
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [div_self hk', sub_self, ENNReal.rpow_zero, ENNReal.rpow_one, mul_one]

end TauCeti
