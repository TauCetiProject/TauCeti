/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.LinearAlgebra.HermiteInterpolation
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.Calculus.LocalExtr.Rolle

/-!
# The error of Hermite interpolation

Let `f` be `N` times continuously differentiable on `[a, b]`, and let `p` be a real polynomial of
degree less than `N = m₁ + ⋯ + m_r` whose derivatives of order less than `mᵢ` agree with those of
`f` at distinct nodes `xᵢ ∈ [a, b]`: `p` interpolates `f` in the sense of Hermite, prescribing
values and derivatives at each node. Then at every `x ∈ [a, b]` the error is
`f(x) - p(x) = f⁽ᴺ⁾(ξ) / N! · (x - x₁)^{m₁} ⋯ (x - x_r)^{m_r}` for some `ξ ∈ [a, b]`
(`TauCeti.exists_sub_eval_eq_hermite`). With a single node of multiplicity `N`, `p` is the Taylor
polynomial of `f` and this is the Lagrange form of the remainder; with simple nodes it is the error
formula of Lagrange interpolation.

For two nodes `a ≠ b` of multiplicity `2` the interpolant is the cubic Hermite interpolant
`Polynomial.hermiteCubic`, and the error is `f(x) - p(x) = f⁽⁴⁾(ξ) / 24 · (x - a)² (x - b)²`
(`TauCeti.exists_sub_eval_hermiteCubic_eq`); on `[0, 1]` this is `f⁽⁴⁾(ξ) / 24 · x² (x - 1)²`.
Since `|(x - a)(x - b)| ≤ (b - a)² / 4` on `[a, b]`, the error is at most `M (b - a)⁴ / 384` when
`|f⁽⁴⁾| ≤ M` there (`TauCeti.abs_sub_eval_hermiteCubic_le`).

Derivatives of `f` are taken within `[a, b]`. The proof applies Rolle's theorem with
multiplicities (`TauCeti.exists_iteratedDerivWithin_eq_zero`) to
`f - p - c · ∏ᵢ (X - xᵢ)^{mᵢ}`, where the constant `c` makes this function vanish at `x`.

## Main results

* `TauCeti.exists_sub_eval_eq_hermite`: the error formula of Hermite interpolation.
* `TauCeti.exists_sub_eval_eq_mul_prod_sq`: the error formula of Hermite interpolation of values
  and first derivatives at distinct nodes, and
  `TauCeti.exists_sub_eval_eq_mul_prod_sq_of_mem_Ioo`: with an interior intermediate point at
  interior points, for interior nodes.
* `TauCeti.exists_sub_eval_hermiteCubic_eq`, `TauCeti.abs_sub_eval_hermiteCubic_le`: the error of
  cubic Hermite interpolation and its uniform bound.

## References

* C. Hermite, *Sur la formule d'interpolation de Lagrange*, J. Reine Angew. Math. 84 (1878).
-/

public section

open Finset Polynomial

namespace TauCeti

/-- If a polynomial `q` agrees with `f` at a point `x ∈ [a, b]` and its derivatives of order
`k < m i` agree with those of `f` at distinct nodes `v i ∈ [a, b]` other than `x` (or `m i = 0`),
then the `N`-th derivatives of `f` and `q` agree somewhere in `[a, b]`, for `N = ∑ i ∈ s, m i`. -/
private theorem exists_iteratedDerivWithin_eq_eval_iterate_derivative {ι : Type*} {s : Finset ι}
    {v : ι → ℝ} (hv : Set.InjOn v s) (m : ι → ℕ) {a b : ℝ} (hab : a < b)
    (hvab : ∀ i ∈ s, v i ∈ Set.Icc a b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (∑ i ∈ s, m i : ℕ) f (Set.Icc a b)) {q : ℝ[X]}
    (hfit : ∀ i ∈ s, ∀ k < m i,
      iteratedDerivWithin k f (Set.Icc a b) (v i) = (derivative^[k] q).eval (v i))
    {x : ℝ} (hx : x ∈ Set.Icc a b) (hxv : ∀ i ∈ s, m i ≠ 0 → x ≠ v i) (hfx : f x = q.eval x) :
    ∃ ξ ∈ Set.Icc a b, iteratedDerivWithin (∑ i ∈ s, m i) f (Set.Icc a b) ξ =
      (derivative^[∑ i ∈ s, m i] q).eval ξ := by
  classical
  have hqcont (k : ℕ) : ContDiff ℝ k fun y ↦ q.eval y := by
    simpa using q.contDiff_aeval (𝕜 := ℝ) k
  have hg (k : ℕ) (hk : k ≤ ∑ i ∈ s, m i) (y : ℝ) (hy : y ∈ Set.Icc a b) :
      iteratedDerivWithin k (f - fun y ↦ q.eval y) (Set.Icc a b) y =
        iteratedDerivWithin k f (Set.Icc a b) y - (derivative^[k] q).eval y := by
    rw [iteratedDerivWithin_sub hy (uniqueDiffOn_Icc hab)
      (hf.of_le (by exact_mod_cast hk) y hy) (hqcont k).contDiffWithinAt,
      q.iteratedDerivWithin _ (uniqueDiffOn_Icc hab) hy]
  -- Apply Rolle's theorem with multiplicities to `f - q`, at `x` and at the nodes of positive
  -- multiplicity.
  set t : Finset (Option ι) := insertNone {i ∈ s | m i ≠ 0}
  have hmem {i : ι} (hi : some i ∈ t) : i ∈ s ∧ m i ≠ 0 := by
    simpa [t, insertNone] using hi
  have hinj : Set.InjOn (fun o : Option ι ↦ o.elim x v) t := by
    rintro (_ | i) hi (_ | j) hj hij
    · rfl
    · exact absurd hij (hxv j (hmem hj).1 (hmem hj).2)
    · exact absurd hij.symm (hxv i (hmem hi).1 (hmem hi).2)
    · exact congrArg some (hv (hmem hi).1 (hmem hj).1 hij)
  have hzero : ∀ o ∈ t, ∀ k < o.elim 1 m,
      iteratedDerivWithin k (f - fun y ↦ q.eval y) (Set.Icc a b) (o.elim x v) = 0 := by
    rintro (_ | i) hi k hk
    · obtain rfl : k = 0 := by simpa using hk
      simp [hfx]
    · obtain ⟨hi, -⟩ := hmem hi
      rw [Option.elim_some, hg k (hk.le.trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)) _
        (hvab i hi), hfit i hi k hk, sub_self]
  obtain ⟨ξ, hξ, hξ0⟩ := exists_iteratedDerivWithin_eq_zero (g := f - fun y ↦ q.eval y)
    (hf.sub (hqcont _).contDiffOn) hinj
    (by rintro (_ | i) hi; exacts [hx, hvab i (hmem hi).1]) (fun o : Option ι ↦ o.elim 1 m)
    (by
      rw [sum_insertNone, Option.elim_none, add_comm]
      exact Nat.lt_succ_of_le (sum_filter_ne_zero s).ge) hzero
  exact ⟨ξ, hξ, sub_eq_zero.mp ((hg _ le_rfl ξ hξ).symm.trans hξ0)⟩

/-- **The error of Hermite interpolation.** Let `N = ∑ i ∈ s, m i`, let the nodes `v i`, `i ∈ s`,
be distinct points of `[a, b]`, let `f` be `N` times continuously differentiable on `[a, b]`, and
let `p` be a polynomial of degree less than `N` whose derivatives of order `k < m i` agree with
those of `f` (within `[a, b]`) at `v i`. Then for every `x ∈ [a, b]` there is `ξ ∈ [a, b]` with
`f x - p x = f⁽ᴺ⁾(ξ) / N! * ∏ i ∈ s, (x - v i) ^ m i`. -/
theorem exists_sub_eval_eq_hermite {ι : Type*} {s : Finset ι} {v : ι → ℝ}
    (hv : Set.InjOn v s) (m : ι → ℕ) {a b : ℝ} (hvab : ∀ i ∈ s, v i ∈ Set.Icc a b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (∑ i ∈ s, m i : ℕ) f (Set.Icc a b)) {p : ℝ[X]}
    (hp : p.degree < ((∑ i ∈ s, m i : ℕ) : WithBot ℕ))
    (hfit : ∀ i ∈ s, ∀ k < m i,
      iteratedDerivWithin k f (Set.Icc a b) (v i) = (derivative^[k] p).eval (v i))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b, f x - p.eval x =
      iteratedDerivWithin (∑ i ∈ s, m i) f (Set.Icc a b) ξ / ((∑ i ∈ s, m i).factorial : ℝ) *
        ∏ i ∈ s, (x - v i) ^ m i := by
  set N := ∑ i ∈ s, m i
  set Ω : ℝ[X] := ∏ i ∈ s, (X - C (v i)) ^ m i
  have hΩx (y : ℝ) : Ω.eval y = ∏ i ∈ s, (y - v i) ^ m i := by simp [Ω, eval_prod]
  rw [← hΩx]
  -- If `x` is a node of positive multiplicity, both sides vanish.
  by_cases h0 : Ω.eval x = 0
  · obtain ⟨i, hi, hxi⟩ := prod_eq_zero_iff.mp ((hΩx x).symm.trans h0)
    obtain ⟨hxv, hmi⟩ := pow_eq_zero_iff'.mp hxi
    refine ⟨x, hx, ?_⟩
    rw [h0, mul_zero, sub_eq_zero, sub_eq_zero.mp hxv]
    simpa using hfit i hi 0 (Nat.pos_of_ne_zero hmi)
  -- Without conditions, `p = 0` and `Ω = 1`.
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hp0 : p = 0 := degree_eq_bot.mp (by simpa [hN0] using hp)
    have hΩ1 : Ω = 1 := prod_eq_one fun i hi ↦ by rw [sum_eq_zero_iff.mp hN0 i hi, pow_zero]
    exact ⟨x, hx, by simp [hp0, hΩ1, hN0]⟩
  -- Otherwise some node of positive multiplicity differs from `x`, so `a < b`.
  obtain ⟨i₀, hi₀, hmi₀⟩ := exists_ne_zero_of_sum_ne_zero hNpos.ne'
  have hxv (i) (hi : i ∈ s) (hm : m i ≠ 0) : x ≠ v i := fun h ↦
    h0 ((hΩx x).trans (prod_eq_zero hi (by rw [h, sub_self, zero_pow hm])))
  have hab : a < b := by
    rcases (hxv i₀ hi₀ hmi₀).lt_or_gt with h | h
    · exact hx.1.trans_lt (h.trans_le (hvab i₀ hi₀).2)
    · exact (hvab i₀ hi₀).1.trans_lt (h.trans_le hx.2)
  -- The polynomial `q = p + c Ω` agrees with `f` at `x` and to order `m i` at each node `v i`,
  -- where `Ω` has a zero of order `m i`.
  have hΩmonic : Ω.Monic := monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C _).pow _
  set c := (f x - p.eval x) / Ω.eval x
  have hq (k : ℕ) : derivative^[k] (p + C c * Ω) = derivative^[k] p + C c * derivative^[k] Ω := by
    simp [iterate_map_add, iterate_derivative_C_mul]
  obtain ⟨ξ, hξ, hξq⟩ := exists_iteratedDerivWithin_eq_eval_iterate_derivative hv m hab hvab hf
    (q := p + C c * Ω) (fun i hi k hk ↦ by
      rw [hq, eval_add, eval_mul, isRoot_iterate_derivative_of_lt_rootMultiplicity <|
        hk.trans_le <| (le_rootMultiplicity_iff hΩmonic.ne_zero).mpr (dvd_prod_of_mem _ hi),
        mul_zero, add_zero, hfit i hi k hk])
    hx hxv (by simp [c, div_mul_cancel₀ _ h0])
  -- Since `p` has degree below `N` and `Ω` is monic of degree `N`, `q⁽ᴺ⁾ = c N!`.
  have hΩN : (derivative^[N] Ω).eval ξ = N.factorial := by
    have hdeg : Ω.natDegree = N := by
      rw [natDegree_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C _).pow _]
      simp [natDegree_pow, N]
    have h1 : hasseDeriv N Ω = 1 := by
      simpa [hdeg, hΩmonic.leadingCoeff] using hasseDeriv_natDegree_eq_C (f := Ω)
    rw [← factorial_smul_hasseDeriv]
    simp [h1]
  rw [hq, iterate_derivative_eq_zero_of_degree_lt hp, eval_add, eval_mul, eval_C, hΩN, eval_zero,
    zero_add] at hξq
  have hN! : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  exact ⟨ξ, hξ, by rw [hξq, mul_div_cancel_right₀ _ hN!, div_mul_cancel₀ _ h0]⟩

section DoubleNodes

open Set
open scoped Nat

/-- **The error of Hermite interpolation with double nodes.** Let `H` of degree less than `2n`
match the values and first derivatives of `f` at `n` distinct nodes of `[c, d] ⊆ [a, b]`, with
`f` of class `C^{2n}` on `[a, b]`. At every `t ∈ [c, d]`,
`f(t) - H(t) = f⁽²ⁿ⁾(ξ) / (2n)! · ∏ (t - x_i)²` for some `ξ ∈ [c, d]`, the derivatives being
taken within `[a, b]`. -/
theorem exists_sub_eval_eq_mul_prod_sq {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {a b c d : ℝ} (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    (hxcd : ∀ i, x i ∈ Icc c d) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b))
    {H : ℝ[X]} (hH : H.degree < (2 * n : ℕ)) (hHv : ∀ i, H.eval (x i) = f (x i))
    (hHd : ∀ i, H.derivative.eval (x i) = iteratedDerivWithin 1 f (Icc a b) (x i))
    {t : ℝ} (ht : t ∈ Icc c d) :
    ∃ ξ ∈ Icc c d, f t - H.eval t =
      iteratedDerivWithin (2 * n) f (Icc a b) ξ / (2 * n)! * (∏ i, (t - x i)) ^ 2 := by
  have hab : a < b :=
    (hsub (left_mem_Icc.2 hcd.le)).1.trans_lt (hcd.trans_le (hsub (right_mem_Icc.2 hcd.le)).2)
  have hu := uniqueDiffOn_Icc hcd
  have hu' := uniqueDiffOn_Icc hab
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin n)), (fun _ ↦ 2 : Fin n → ℕ) i) = 2 * n := by
    simp [mul_comm]
  have hfit : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ k < (fun _ ↦ 2 : Fin n → ℕ) i,
      iteratedDerivWithin k f (Icc c d) (x i) = (derivative^[k] H).eval (x i) := by
    intro i _ k hk
    interval_cases k
    · simp [hHv]
    · have hn : (1 : ℕ) ≤ 2 * n := by have := i.pos; omega
      rw [hf.iteratedDerivWithin_eq_of_subset (by exact_mod_cast hn) hsub hu hu' (hxcd i),
        ← hHd i]
      simp
  obtain ⟨ξ, hξ, he⟩ := exists_sub_eval_eq_hermite (s := Finset.univ) hx.injOn
    (fun _ ↦ 2) (fun i _ ↦ hxcd i) (f := f) (hsum ▸ hf.mono hsub) (p := H) (hsum ▸ hH) hfit ht
  refine ⟨ξ, hξ, ?_⟩
  rw [he, hsum, hf.iteratedDerivWithin_eq_of_subset le_rfl hsub hu hu' hξ, Finset.prod_pow]

/-- **The error of Hermite interpolation with interior double nodes.** With the nodes in
`(a, b)` and the hypotheses of `TauCeti.exists_sub_eval_eq_mul_prod_sq` on `[a, b]`, at every
`t ∈ [a, b]` the error is `f⁽²ⁿ⁾(ξ) / (2n)! · ∏ (t - x_i)²` for some `ξ ∈ [a, b]`, and `ξ` can be
taken in `(a, b)` when `t` is. -/
theorem exists_sub_eval_eq_mul_prod_sq_of_mem_Ioo {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {a b : ℝ} (hab : a < b) (hxab : ∀ i, x i ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b)) {H : ℝ[X]} (hH : H.degree < (2 * n : ℕ))
    (hHv : ∀ i, H.eval (x i) = f (x i))
    (hHd : ∀ i, H.derivative.eval (x i) = iteratedDerivWithin 1 f (Icc a b) (x i))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ ξ ∈ Icc a b, (t ∈ Ioo a b → ξ ∈ Ioo a b) ∧ f t - H.eval t =
      iteratedDerivWithin (2 * n) f (Icc a b) ξ / (2 * n)! * (∏ i, (t - x i)) ^ 2 := by
  by_cases hto : t ∈ Ioo a b
  · -- a closed subinterval of `(a, b)` containing `t` and the nodes
    let T := insert t (Finset.univ.image x)
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    have hTab (s : ℝ) (hs : s ∈ T) : s ∈ Ioo a b := by
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact hto
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
        exact hxab i
    have hc := hTab _ (T.min'_mem hT)
    have hd := hTab _ (T.max'_mem hT)
    have hcT (s : ℝ) (hs : s ∈ T) : s ∈ Icc ((a + T.min' hT) / 2) ((b + T.max' hT) / 2) :=
      ⟨by linarith [T.min'_le s hs, hc.1], by linarith [T.le_max' s hs, hd.2]⟩
    have hsub : Icc ((a + T.min' hT) / 2) ((b + T.max' hT) / 2) ⊆ Ioo a b :=
      fun y hy ↦ ⟨by linarith [hy.1, hc.1], by linarith [hy.2, hd.2]⟩
    obtain ⟨ξ, hξ, he⟩ := exists_sub_eval_eq_mul_prod_sq hx
      (by linarith [hc.1, hd.2, T.min'_le _ (T.max'_mem hT)]) (hsub.trans Ioo_subset_Icc_self)
      (fun i ↦ hcT _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      hf hH hHv hHd (hcT t (Finset.mem_insert_self _ _))
    exact ⟨ξ, Ioo_subset_Icc_self (hsub hξ), fun _ ↦ hsub hξ, he⟩
  · obtain ⟨ξ, hξ, he⟩ := exists_sub_eval_eq_mul_prod_sq hx hab subset_rfl
      (fun i ↦ Ioo_subset_Icc_self (hxab i)) hf hH hHv hHd ht
    exact ⟨ξ, hξ, fun h ↦ absurd h hto, he⟩

end DoubleNodes

/-- **The error of cubic Hermite interpolation.** If `f` is four times continuously
differentiable on `[a, b]` and `p` is the cubic Hermite interpolant of the values and derivatives
(within `[a, b]`) of `f` at `a` and `b`, then for every `x ∈ [a, b]` there is `ξ ∈ [a, b]` with
`f x - p x = f⁽⁴⁾(ξ) / 24 * (x - a) ^ 2 * (x - b) ^ 2`. -/
theorem exists_sub_eval_hermiteCubic_eq {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b, f x - (hermiteCubic a b (f a) (derivWithin f (Set.Icc a b) a) (f b)
      (derivWithin f (Set.Icc a b) b)).eval x =
        iteratedDerivWithin 4 f (Set.Icc a b) ξ / 24 * ((x - a) ^ 2 * (x - b) ^ 2) := by
  rcases eq_or_ne a b with rfl | hab
  · obtain rfl : x = a := by simpa using hx
    exact ⟨x, hx, by simp⟩
  have h4 : ∑ i ∈ (univ : Finset (Fin 2)), (![2, 2] : Fin 2 → ℕ) i = 4 := by
    simp [Fin.sum_univ_two]
  obtain ⟨ξ, hξ, h⟩ := exists_sub_eval_eq_hermite (s := univ) (v := ![a, b])
    (p := hermiteCubic a b (f a) (derivWithin f (Set.Icc a b) a) (f b)
      (derivWithin f (Set.Icc a b) b))
    (by simpa [Set.InjOn, Fin.forall_fin_two] using ⟨hab, hab.symm⟩) ![2, 2]
    (by simp [Fin.forall_fin_two, hx.1.trans hx.2]) (by rwa [h4])
    (by rw [h4]; exact degree_hermiteCubic_lt) (fun i _ k hk => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hk ⊢ <;> interval_cases k <;>
        simp [iteratedDerivWithin_one, eval_hermiteCubic_right hab,
          eval_derivative_hermiteCubic_right hab]) hx
  refine ⟨ξ, hξ, ?_⟩
  rw [h, h4]
  norm_num [Fin.prod_univ_two, Nat.factorial]

/-- **The uniform error bound of cubic Hermite interpolation.** If `f` is four times continuously
differentiable on `[a, b]` with `|f⁽⁴⁾| ≤ M` there, then its cubic Hermite interpolant `p` at `a`
and `b` satisfies `|f x - p x| ≤ M (b - a) ^ 4 / 384` for every `x ∈ [a, b]`. -/
theorem abs_sub_eval_hermiteCubic_le {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc a b)) {M : ℝ}
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDerivWithin 4 f (Set.Icc a b) y| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    |f x - (hermiteCubic a b (f a) (derivWithin f (Set.Icc a b) a) (f b)
      (derivWithin f (Set.Icc a b) b)).eval x| ≤ M * (b - a) ^ 4 / 384 := by
  obtain ⟨ξ, hξ, h⟩ := exists_sub_eval_hermiteCubic_eq hf hx
  -- On `[a, b]`, `0 ≤ (x - a) (b - x) ≤ (b - a)² / 4`.
  have h₀ : 0 ≤ (x - a) * (b - x) := mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)
  have h₁ : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * x - a - b)]
  have h₂ : (x - a) ^ 2 * (x - b) ^ 2 ≤ (b - a) ^ 4 / 16 := by
    nlinarith [pow_le_pow_left₀ h₀ h₁ 2]
  rw [h, abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (x - a) ^ 2 * (x - b) ^ 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have hξM := hM ξ hξ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hξM
  calc |iteratedDerivWithin 4 f (Set.Icc a b) ξ| / 24 * ((x - a) ^ 2 * (x - b) ^ 2)
      ≤ M / 24 * ((b - a) ^ 4 / 16) := by gcongr
    _ = M * (b - a) ^ 4 / 384 := by ring

end TauCeti
