/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Frequency.Cutoff
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
public import TauCeti.Analysis.Pseudodifferential.Symbol.UniformlySmoothing
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.List
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Asymptotic summation of symbols

Let `m₀ ≥ m₁ ≥ ⋯` be real orders tending to `-∞` and let `aⱼ ∈ S^{mⱼ}` be symbols. The series
`∑ⱼ aⱼ` need not converge, even pointwise, but it has an *asymptotic sum*: a symbol `b ∈ S^{m₀}`
such that, for every `N`, the remainder `b - ∑_{j < N} aⱼ` is a symbol of order `m_N`
(`TauCeti.Symbol.IsAsymptoticSum`, `TauCeti.Symbol.exists_asymptoticSum`). This is the analogue
for symbols of Borel's theorem that every formal power series is the Taylor series of a smooth
function, and it is what turns formal expansions such as `∑ⱼ a_{m-j}` of classical symbols,
compositions and parametrices into actual symbols.

Following Borel, the sum is `b(x, ξ) = ∑ⱼ χ(ξ / tⱼ) aⱼ(x, ξ)` for a frequency cutoff `χ` and radii
`tⱼ → ∞`. For each `ξ` only the finitely many terms with `tⱼ < ‖ξ‖` are nonzero, so `b` is smooth.
The radii are chosen so large that the `j`-th term is at most `2^{-j}` in the estimates of order
`mⱼ + 1` for the derivatives of length at most `j` on the ball of radius `j`; since `mⱼ + 1 ≤ m_N`
for large `j`, the tail of the series is then summable in every estimate of order `m_N`. The
removed cutoffs `(χ(ξ / tⱼ) - 1) aⱼ` have bounded frequency support, so they are symbols of every
order (`TauCeti.Symbol.ofBoundedFrequencySupport`).

The radii can be chosen independently of the position because the dilated cutoffs `χ(ξ / t)`,
`t ≥ 1`, satisfy the order-zero symbol estimates uniformly in `t` and vanish for `‖ξ‖ ≤ t`. For a
symbol `a` of order `m`, the products `χ(ξ / t) a(x, ξ)` therefore satisfy the estimates of every
order `m' ≥ m` with constants `C t^{m - m'}`
(`TauCeti.Symbol.exists_norm_mixedDeriv_cutoff_smul_le`), which tend to zero as `t → ∞` when
`m' > m`.

The asymptotic sum is unique modulo smoothing symbols, and every symbol differing from it by a
smoothing symbol is again an asymptotic sum
(`TauCeti.Symbol.IsAsymptoticSum.isAsymptoticSum_iff_isSmoothing_sub`).

The construction also works for continuous families `aⱼ : T → S^{mⱼ}` over a compact space `T`,
continuity being for the symbol topology of `TauCeti.Symbol.instTopologicalSpace`
(`TauCeti.Symbol.exists_continuous_asymptoticSum`). Since `T` is compact, the seminorms of each
`aⱼ(τ)` are bounded independently of `τ`, so one sequence of radii serves for every `τ`. The
remainders after `N` terms are then continuous in `τ`: up to the tail of the series, which is
uniformly small, they are finite sums of the families `aⱼ` composed with fixed symbols. Such
families arise, for instance, from continuous homotopies of symbols. Such a family `b` is a
*continuous asymptotic sum* of the `aⱼ` (`TauCeti.Symbol.IsContinuousAsymptoticSum`), and these are
unique modulo continuous families of smoothing symbols (`TauCeti.Symbol.IsContinuousSmoothing`):
another family `b'` is a continuous asymptotic sum of the `aⱼ` exactly when `b' - b` is continuous
into every class `S^{m'}`
(`Symbol.IsContinuousAsymptoticSum.isContinuousAsymptoticSum_iff_isContinuousSmoothing_sub`).
For constant families these notions are those of a single symbol
(`TauCeti.Symbol.isContinuousAsymptoticSum_const_iff`,
`TauCeti.Symbol.isContinuousSmoothing_const_iff`).

If every `aⱼ` satisfies its estimates uniformly in the position (`TauCeti.Symbol.IsUniform`), the
radii can be chosen so that the `j`-th term is at most `2^{-j}` at every position. The Borel sum
`b` is then uniform too, and so are all its remainders `b - ∑_{j < N} aⱼ`
(`TauCeti.Symbol.exists_isUniformAsymptoticSum`). This is the asymptotic summation of the calculus
of symbols with estimates uniform on all of `ℝⁿ`, used to construct the uniform left and right
parametrix symbols of a uniformly elliptic symbol
(`TauCeti.Symbol.IsUniformlyEllipticAbove.exists_isUniformAsymptoticSum_sharpTerm_left`,
`TauCeti.Symbol.IsUniformlyEllipticAbove.exists_isUniformAsymptoticSum_sharpTerm_right`).
Such sums are unique modulo uniformly smoothing symbols (`TauCeti.Symbol.IsUniformlySmoothing`).

Applied to the cut-off terms `χ(ξ) a_{m-j}(x, ξ)` of a sequence of homogeneous symbols, asymptotic
summation constructs a classical symbol with these homogeneous terms. So the homogeneous terms
identify the classical symbols of order `m` modulo smoothing symbols with all sequences of
homogeneous symbols of degrees `m - j`.

## Main declarations

* `TauCeti.Symbol.exists_norm_mixedDeriv_cutoff_smul_le`: the estimates of the cut-off symbols
  `χ(ξ / t) a(x, ξ)`, uniform in `t ≥ 1`.
* `TauCeti.Symbol.dilatedCutoff`: the dilated cutoff `χ(ξ / t) id` as a symbol of order `0`;
  composing with it gives `χ(ξ / t) a(x, ξ)` (`TauCeti.Symbol.coefficient_dilatedCutoff_comp`).
* `TauCeti.Symbol.exists_norm_mixedDeriv_cutoff_smul_le_of_forall`,
  `TauCeti.Symbol.exists_norm_mixedDeriv_cutoff_smul_sub_le_of_forall`: the estimates of the cut-off
  terms `χ(ξ / t) a_τ(x, ξ)` and of the removed cutoffs `(χ(ξ / t) - 1) a_τ(x, ξ)` of a family of
  symbols with estimates uniform in `τ`, uniformly in `τ`.
* `TauCeti.Symbol.eventually_norm_mixedDeriv_cutoff_smul_le_of_forall`: for large `t` the cut-off
  terms `χ(ξ / t) a_τ(x, ξ)` of such a family are at most `2^{-j}` in the estimates of order
  `μ + 1` for the derivatives of length at most `j`, uniformly in `τ`.
* `TauCeti.Symbol.borelSum`: the Borel sum `∑ⱼ χ(ξ / tⱼ) aⱼ(x, ξ)`, smooth by
  `TauCeti.Symbol.contDiff_borelSum`;
  `TauCeti.Symbol.exists_norm_mixedDeriv_borelSum_sub_le_of_forall` estimates its remainders for
  families of symbols, uniformly in the family parameter.
* `TauCeti.Symbol.IsAsymptoticSum`: `b` is an asymptotic sum of the symbols `aⱼ`.
* `TauCeti.Symbol.IsAsymptoticSum.isAsymptoticSum_iff_isSmoothing_sub`: asymptotic sums are unique
  modulo smoothing symbols.
* `TauCeti.Symbol.IsAsymptoticSum.map_of_inclusion`: additive operations on symbols that commute
  with the inclusions of orders preserve asymptotic sums.
* `TauCeti.Symbol.IsContinuousAsymptoticSum`: `b` is a continuous asymptotic sum of the families
  of symbols `aⱼ`; `TauCeti.Symbol.IsContinuousSmoothing`: a continuous family of smoothing symbols.
* `Symbol.IsContinuousAsymptoticSum.isContinuousAsymptoticSum_iff_isContinuousSmoothing_sub`:
  continuous asymptotic sums are unique modulo continuous families of smoothing symbols.
* `TauCeti.Symbol.exists_continuous_asymptoticSum`: continuous families of symbols over a compact
  space, of orders decreasing to `-∞`, have a continuous asymptotic sum.
* `TauCeti.Symbol.exists_asymptoticSum`: every sequence of symbols of orders decreasing to `-∞`
  has an asymptotic sum; `TauCeti.Symbol.exists_asymptoticSum_sub_natCast` is the case of the
  orders `μ - j`.
* `TauCeti.Symbol.exists_forall_of_exists_add`: successive corrections of orders `μ - N` that
  improve a symbol step by step can be summed to one symbol with every improved property;
  `TauCeti.Symbol.exists_forall_of_exists_add_of_imp` lets a stronger, unstable property drive
  the iteration.
* `TauCeti.Symbol.IsUniform.exists_norm_mixedDeriv_cutoff_smul_le`: the estimates of the cut-off
  symbols `χ(ξ / t) a(x, ξ)` of a uniform symbol, uniform in `t ≥ 1` and in the position.
* `TauCeti.Symbol.IsUniformAsymptoticSum`: `b` is an asymptotic sum of the symbols `aⱼ` with
  remainders whose estimates are uniform in the position; such sums are unique modulo uniformly
  smoothing symbols
  (`TauCeti.Symbol.IsUniformAsymptoticSum.isUniformAsymptoticSum_iff_isUniformlySmoothing_sub`).
* `TauCeti.Symbol.exists_isUniformAsymptoticSum`: every sequence of uniform symbols of orders
  decreasing to `-∞` has an asymptotic sum with uniform remainders.
* `TauCeti.Symbol.exists_isUniform_forall_of_exists_add`: the same summation of successive
  corrections inside the uniform symbols.
* `TauCeti.ClassicalSymbol.exists_term_eq`: every sequence of homogeneous terms of degrees `m - j`
  is the expansion of a classical symbol of order `m`.
* `TauCeti.ClassicalSymbol.termsEquiv`: the classical symbols of order `m` modulo the smoothing
  ones (`TauCeti.ClassicalSymbol.mem_ker_termsLinearMap`) are linearly equivalent to the sequences
  of their homogeneous terms.
* `TauCeti.ClassicalSymbol.ofIsAsymptoticSum`: an asymptotic sum of classical symbols of orders
  `m - k` is classical; `TauCeti.ClassicalSymbol.exists_remainder_of_isAsymptoticSum` bounds its
  remainders.
* `TauCeti.ClassicalSymbol.exists_asymptoticSum`: classical symbols of orders `m - k` have an
  asymptotic sum which is classical of order `m`, with remainders after `N` terms classical of
  order `m - N`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Proposition 18.1.3.
* R. Melrose, *Introduction to Microlocal Analysis*, Proposition 2.3 and (2.55)–(2.57).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008, Lecture I.
-/

public section

noncomputable section

open Filter Metric Set
open TopologicalSpace (Compacts)
open scoped ContDiff Topology

namespace TauCeti

variable {n : ℕ} {A V W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

namespace Symbol

variable {m : ℝ}

/-- The product `χ(ξ / t) a(x, ξ)` of a symbol with a dilated frequency cutoff is smooth. -/
theorem contDiff_cutoff_smul_coefficient (χ : FrequencyCutoff (CoordinateSpace n)) (t : ℝ)
    (a : Symbol n V W m) :
    ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n => χ (t⁻¹ • p.2) • a.coefficient p :=
  ((χ.contDiff (n := ⊤)).comp (contDiff_snd.const_smul t⁻¹)).smul a.contDiff_coefficient

/-- **Cut-off families.** Let `a` be a family of symbols of order `m` whose derivatives
`∂_x^α ∂_ξ^w a_τ` satisfy the estimates of order `m` on a set `K` of positions, uniformly in `τ`.
Then the products `χ(ξ / t) a_τ(x, ξ)`, `t ≥ 1`, satisfy the estimate of every order `m' ≥ m` for
`∂_x^α ∂_ξ^β` on `K` with constants `C t^(m - m')`, where `C` depends neither on `t`, `m'` nor `τ`.
This is `TauCeti.Symbol.exists_norm_mixedDeriv_cutoff_smul_le` for families. -/
theorem exists_norm_mixedDeriv_cutoff_smul_le_of_forall
    (χ : FrequencyCutoff (CoordinateSpace n)) {T : Type*} (a : T → Symbol n V W m)
    {K : Set (CoordinateSpace n)} (α β : List (Fin n))
    (ha : ∀ w : List (Fin n), ∃ D, 0 ≤ D ∧ ∀ τ, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α w (a τ).coefficient x ξ‖ ≤ D * (1 + ‖ξ‖ ^ 2) ^ ((m - w.length) / 2)) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ m' : ℝ, m ≤ m' → ∀ τ, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (fun p => χ (t⁻¹ • p.2) • (a τ).coefficient p) x ξ‖ ≤
        C * t ^ (m - m') * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
  choose D hD0 hD using ha
  choose B hB0 hB using fun i : ℕ => χ.exists_norm_iteratedFDeriv_comp_inv_smul_le i
  set k := β.length
  set C := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i *
    ∑ w : Fin (k - i) → Fin n, D (List.ofFn w)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 i)) (Finset.sum_nonneg fun w _ => hD0 _)
  refine ⟨C, hC0, fun t ht m' hm' τ x hx ξ => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hχ : ContDiff ℝ ∞ fun η : CoordinateSpace n => χ (t⁻¹ • η) :=
    (χ.contDiff (n := ⊤)).comp (contDiff_const_smul t⁻¹)
  by_cases hξ : ‖ξ‖ ≤ t
  · -- Below radius `t` the dilated cutoff vanishes to infinite order.
    refine (norm_mixedDeriv_comp_snd_smul_le hχ (a τ).contDiff_coefficient α β x ξ).trans
      (le_of_eq_of_le (Finset.sum_eq_zero fun i _ => ?_) (by positivity))
    rw [χ.iteratedFDeriv_comp_inv_smul_eq_zero i hξ, norm_zero, mul_zero, zero_mul]
  -- `‖D^i χ(· / t) ξ‖ ≤ B i ⟨ξ⟩ ^ (-i)` is `‖D^i χ(· / t) ξ‖ ⟨ξ⟩ ^ i ≤ B i`
  have hB' (i : ℕ) : ‖iteratedFDeriv ℝ i (fun η => χ (t⁻¹ • η)) ξ‖ *
      (1 + ‖ξ‖ ^ 2) ^ ((i : ℝ) / 2) ≤ B i := by
    calc ‖iteratedFDeriv ℝ i (fun η => χ (t⁻¹ • η)) ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((i : ℝ) / 2)
        ≤ B i * (1 + ‖ξ‖ ^ 2) ^ (-(i : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((i : ℝ) / 2) := by
          gcongr
          exact hB i t ht ξ
      _ = B i := by
          rw [mul_assoc, one_add_norm_sq_rpow_neg_mul_rpow, mul_one]
  have hweight : (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) ≤
      t ^ (m - m') * (1 + ‖ξ‖ ^ 2) ^ ((m' - k) / 2) := by
    simpa only [sub_sub_sub_cancel_right] using
      rpow_weight_le_rpow_mul_rpow_weight ht0 (not_le.1 hξ).le (sub_le_sub_right hm' (k : ℝ))
  calc ‖mixedDeriv α β (fun p => χ (t⁻¹ • p.2) • (a τ).coefficient p) x ξ‖
      ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) :=
        norm_mixedDeriv_comp_snd_smul_le_mul_rpow_weight hχ (a τ).contDiff_coefficient hB'
          (fun w => hD w τ x hx ξ) β
    _ ≤ C * (t ^ (m - m') * (1 + ‖ξ‖ ^ 2) ^ ((m' - k) / 2)) :=
        mul_le_mul_of_nonneg_left hweight hC0
    _ = _ := by ring

/-- The products `χ(ξ / t) a(x, ξ)` of a symbol `a` of order `m` with the dilated frequency cutoffs,
`t ≥ 1`, satisfy the symbol estimates of every order `m' ≥ m` with constants `C t^(m - m')`, where
`C` depends neither on `t` nor on `m'`. This is because `χ(ξ / t)` vanishes for `‖ξ‖ ≤ t`, and
`⟨ξ⟩^(m - m') ≤ t^(m - m')` for `‖ξ‖ ≥ t`. -/
theorem exists_norm_mixedDeriv_cutoff_smul_le (χ : FrequencyCutoff (CoordinateSpace n))
    (a : Symbol n V W m) {K : Set (CoordinateSpace n)} (hK : IsCompact K) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ m' : ℝ, m ≤ m' → ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (fun p => χ (t⁻¹ • p.2) • a.coefficient p) x ξ‖ ≤
        C * t ^ (m - m') * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) :=
  (exists_norm_mixedDeriv_cutoff_smul_le_of_forall χ (fun _ : Unit => a) α β fun w =>
    (a.exists_bound K hK α w).imp fun _ hD => ⟨hD.1, fun _ => hD.2⟩).imp fun _ hC =>
      ⟨hC.1, fun t ht m' hm' => hC.2 t ht m' hm' ()⟩

/-- For a symbol `a` of order `m` with estimates uniform in the position, the products
`χ(ξ / t) a(x, ξ)`, `t ≥ 1`, satisfy the symbol estimates of every order `m' ≥ m` uniformly in the
position, with constants `C t^(m - m')` where `C` depends neither on `t` nor on `m'`. -/
theorem IsUniform.exists_norm_mixedDeriv_cutoff_smul_le {a : Symbol n V W m} (ha : a.IsUniform)
    (χ : FrequencyCutoff (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ m' : ℝ, m ≤ m' → ∀ x ξ,
      ‖mixedDeriv α β (fun p => χ (t⁻¹ • p.2) • a.coefficient p) x ξ‖ ≤
        C * t ^ (m - m') * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_mixedDeriv_cutoff_smul_le_of_forall χ (fun _ : Unit => a)
    (K := univ) α β fun w =>
      (isUniform_iff.1 ha α w).imp fun D hD => ⟨hD.1, fun _ x _ ξ => hD.2 x ξ⟩
  exact ⟨C, hC0, fun t ht m' hm' x ξ => hC t ht m' hm' () x (mem_univ x) ξ⟩

/-- The dilated cutoff `χ(ξ / t)`, `t ≥ 1`, as the scalar symbol `χ(ξ / t) id` of order `0`.
Composing with it cuts a symbol off below the frequency radius `t`. -/
def dilatedCutoff (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℝ} (ht : 1 ≤ t) :
    Symbol n W W 0 where
  coefficient p :=
    χ (t⁻¹ • p.2) • (const (ContinuousLinearMap.id ℂ W) : Symbol n W W 0).coefficient p
  contDiff_coefficient := (const _).contDiff_cutoff_smul_coefficient χ t
  exists_bound K hK α β := by
    obtain ⟨C, hC0, hC⟩ := (const (ContinuousLinearMap.id ℂ W) : Symbol n W W 0)
      |>.exists_norm_mixedDeriv_cutoff_smul_le χ hK α β
    exact ⟨C, hC0, fun x hx ξ => by simpa using hC t ht 0 le_rfl x hx ξ⟩

/-- The coefficient of `dilatedCutoff χ ht` at `(x, ξ)` is `χ(ξ / t) id`. -/
@[simp]
theorem coefficient_dilatedCutoff (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℝ} (ht : 1 ≤ t)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (dilatedCutoff χ ht).coefficient p = χ (t⁻¹ • p.2) • ContinuousLinearMap.id ℂ W := by
  simp [dilatedCutoff]

/-- Composing with `dilatedCutoff χ ht` multiplies the coefficient by `χ(ξ / t)`. -/
theorem coefficient_dilatedCutoff_comp (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℝ}
    (ht : 1 ≤ t) {μ : ℝ} (a : Symbol n V W μ) :
    ((dilatedCutoff χ ht).comp a).coefficient = fun p => χ (t⁻¹ • p.2) • a.coefficient p :=
  funext fun p => by simp

/-- The removed cutoff `χ(ξ / t) - 1`, `t ≥ 1`, as the scalar symbol `(χ(ξ / t) - 1) id`. It
vanishes for `‖ξ‖ ≥ 2t`, so it is a symbol of every order `μ`. Composing with it removes the cutoff
of the product `χ(ξ / t) a(x, ξ)`. -/
private def removedCutoff (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℝ} (ht : 1 ≤ t) (μ : ℝ) :
    Symbol n W W μ :=
  ofBoundedFrequencySupport (fun p => (χ (t⁻¹ • p.2) - 1) • ContinuousLinearMap.id ℂ W)
    ((((χ.contDiff (n := ⊤)).comp (contDiff_snd.const_smul t⁻¹)).sub contDiff_const).smul
      contDiff_const) (2 * t) fun x ξ hξ => by
        simp [χ.apply_inv_smul_eq_one (one_pos.trans_le ht) hξ]

private theorem coefficient_removedCutoff_comp (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℝ}
    (ht : 1 ≤ t) (μ' : ℝ) {μ : ℝ} (a : Symbol n V W μ) :
    ((removedCutoff χ ht μ').comp a).coefficient =
      (fun p => χ (t⁻¹ • p.2) • a.coefficient p) - a.coefficient :=
  funext fun p => by simp [removedCutoff, sub_smul]

/-- **Removed cutoffs of families.** Let `a` be a family of symbols of order `μ` satisfying the
estimates on a compact set `K` of positions uniformly in `τ`. For `t ≥ 1` the removed cutoffs
`(χ(ξ / t) - 1) a_τ(x, ξ)` vanish for `‖ξ‖ ≥ 2t`, so they satisfy the estimate of every order `μ'`
for `∂_x^α ∂_ξ^β` on `K`, uniformly in `τ`. -/
theorem exists_norm_mixedDeriv_cutoff_smul_sub_le_of_forall
    (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℝ} (ht : 1 ≤ t) {T : Type*} {μ : ℝ}
    (a : T → Symbol n V W μ) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (ha : ∀ s s' : List (Fin n), ∃ D, 0 ≤ D ∧ ∀ τ, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv s s' (a τ).coefficient x ξ‖ ≤ D * (1 + ‖ξ‖ ^ 2) ^ ((μ - s'.length) / 2))
    (μ' : ℝ) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ τ, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β ((fun p => χ (t⁻¹ • p.2) • (a τ).coefficient p) - (a τ).coefficient) x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((μ' - β.length) / 2) := by
  -- The removed cutoffs are the compositions with `(χ(ξ / t) - 1) id`, of order `μ' - μ`.
  choose D _ hD using ha
  choose Cb _ hCb using (removedCutoff (W := W) χ ht (μ' - μ)).exists_bound K hK
  set S := (β.sublists'.revzip.map fun s' =>
    (α.sublists'.revzip.map fun s => Cb s.1 s'.1 * D s.2 s'.2).sum).sum
  refine ⟨max S 0, le_max_right _ _, fun τ x hx ξ => ?_⟩
  have h := norm_mixedDeriv_comp_le (removedCutoff (W := W) χ ht (μ' - μ)).contDiff_coefficient
    (a τ).contDiff_coefficient (fun s s' => hCb s s' x hx ξ) (fun s s' => hD s s' τ x hx ξ) α β
  rw [sub_add_cancel] at h
  rw [← coefficient_removedCutoff_comp χ ht (μ' - μ) (a τ), funext (coefficient_comp _ _)]
  refine h.trans ?_
  gcongr
  exact le_max_left _ _

/-- **Small cut-off terms of families.** Let `a` be a family of symbols of order `μ` whose
derivatives `∂_x^α ∂_ξ^w a_τ` satisfy the estimates of order `μ` on a set `K` of positions,
uniformly in `τ`. Then for large `t` the cut-off terms `χ(ξ / t) a_τ(x, ξ)` are at most `2^{-j}`
in the estimates of order `μ + 1` for the derivatives of length at most `j` on `K`, uniformly in
`τ`. -/
theorem eventually_norm_mixedDeriv_cutoff_smul_le_of_forall
    (χ : FrequencyCutoff (CoordinateSpace n)) {T : Type*} {μ : ℝ} (a : T → Symbol n V W μ)
    {K : Set (CoordinateSpace n)} (j : ℕ)
    (ha : ∀ α w : List (Fin n), ∃ D, 0 ≤ D ∧ ∀ τ, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α w (a τ).coefficient x ξ‖ ≤ D * (1 + ‖ξ‖ ^ 2) ^ ((μ - w.length) / 2)) :
    ∀ᶠ t : ℝ in atTop, ∀ α ∈ {l : List (Fin n) | l.length ≤ j},
      ∀ β ∈ {l : List (Fin n) | l.length ≤ j}, ∀ τ, ∀ x ∈ K, ∀ ξ,
        ‖mixedDeriv α β (fun p => χ (t⁻¹ • p.2) • (a τ).coefficient p) x ξ‖ ≤
          (1 / 2) ^ j * (1 + ‖ξ‖ ^ 2) ^ ((μ + 1 - β.length) / 2) := by
  rw [eventually_all_finite (List.finite_length_le _ j)]
  intro α _
  rw [eventually_all_finite (List.finite_length_le _ j)]
  intro β _
  -- The cut-off terms satisfy the estimates of order `μ + 1` with constants `C t⁻¹`.
  obtain ⟨C, -, hC⟩ := exists_norm_mixedDeriv_cutoff_smul_le_of_forall χ a α β (ha α)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (C * 2 ^ j)] with t ht1 htC τ x hx ξ
  refine (hC t ht1 (μ + 1) (by linarith) τ x hx ξ).trans ?_
  gcongr
  -- `C t⁻¹ ≤ 2^{-j}` for `t ≥ C 2^j`.
  rw [show μ - (μ + 1) = -1 by ring, Real.rpow_neg_one, ← div_eq_mul_inv,
    div_le_iff₀ (one_pos.trans_le ht1)]
  calc C = (1 / 2) ^ j * (C * 2 ^ j) := by rw [mul_left_comm, ← mul_pow]; norm_num
    _ ≤ (1 / 2) ^ j * t := by gcongr

/-- For large `t`, the cut-off terms `χ(ξ / t) a_τ(x, ξ)` of a continuous family `a` of symbols of
order `μ` over a compact space of parameters `τ` are at most `2^{-j}` in the estimates of order
`μ + 1` for the derivatives of length at most `j` on the ball of radius `j`, uniformly in `τ`. -/
private theorem eventually_norm_mixedDeriv_cutoff_smul_le
    (χ : FrequencyCutoff (CoordinateSpace n)) {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {μ : ℝ} {a : T → Symbol n V W μ} (ha : Continuous a) (j : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ α ∈ {l : List (Fin n) | l.length ≤ j},
      ∀ β ∈ {l : List (Fin n) | l.length ≤ j}, ∀ τ, ∀ x ∈ closedBall (0 : CoordinateSpace n) j,
        ∀ ξ, ‖mixedDeriv α β (fun p => χ (t⁻¹ • p.2) • (a τ).coefficient p) x ξ‖ ≤
          (1 / 2) ^ j * (1 + ‖ξ‖ ^ 2) ^ ((μ + 1 - β.length) / 2) := by
  let K : Compacts (CoordinateSpace n) := ⟨closedBall 0 j, isCompact_closedBall 0 j⟩
  -- The seminorms of the family are bounded, since the parameter space is compact.
  choose M hM using fun s s' : List (Fin n) => isCompact_univ.exists_bound_of_continuousOn
    ((withSeminorms.continuous_seminorm (K, s, s')).comp ha).continuousOn
  have hM' : ∀ s s' τ, Symbol.seminorm K s s' (a τ) ≤ M s s' := fun s s' τ => by
    have h := hM s s' τ (mem_univ τ)
    rw [Function.comp_apply, seminormFamily_apply] at h
    exact (Real.le_norm_self _).trans h
  exact eventually_norm_mixedDeriv_cutoff_smul_le_of_forall χ a (K := K) j fun s s' =>
    ⟨max (M s s') 0, le_max_right _ _, fun τ x hx ξ => (le_seminorm K s s' (a τ) hx ξ).trans
      (mul_le_mul_of_nonneg_right ((hM' s s' τ).trans (le_max_left _ _))
        (rpow_weight_pos ξ _).le)⟩

/-- The Borel sum `∑ⱼ χ(ξ / tⱼ) aⱼ(x, ξ)` of a sequence of symbols with cutoff radii `tⱼ`. -/
def borelSum (χ : FrequencyCutoff (CoordinateSpace n)) (t : ℕ → ℝ) {m : ℕ → ℝ}
    (a : ∀ j, Symbol n V W (m j)) (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  ∑ᶠ j, χ ((t j)⁻¹ • p.2) • (a j).coefficient p

/-- With radii `tⱼ ≥ j + 1`, only the terms with `j < J` of the Borel sum can be nonzero at
frequencies `‖ξ‖ < J`. -/
theorem borelSum_eq_sum (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℕ → ℝ}
    (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j) {m : ℕ → ℝ} (a : ∀ j, Symbol n V W (m j)) {J : ℕ}
    {p : CoordinateSpace n × CoordinateSpace n} (hp : ‖p.2‖ < J) :
    borelSum χ t a p = ∑ j ∈ Finset.range J, χ ((t j)⁻¹ • p.2) • (a j).coefficient p :=
  χ.finsum_smul_eq_sum ht _ hp

/-- Near a point with `‖ξ‖ < J`, the Borel sum is the finite sum of its first `J` terms. -/
private theorem borelSum_eventuallyEq (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℕ → ℝ}
    (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j) {m : ℕ → ℝ} (a : ∀ j, Symbol n V W (m j)) {J : ℕ}
    {p₀ : CoordinateSpace n × CoordinateSpace n} (hJ : ‖p₀.2‖ < J) :
    borelSum χ t a =ᶠ[𝓝 p₀]
      ∑ j ∈ Finset.range J, fun p => χ ((t j)⁻¹ • p.2) • (a j).coefficient p := by
  filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hJ] with p hp
  rw [borelSum_eq_sum χ ht a hp, Finset.sum_apply]

/-- The Borel sum is smooth, since near each point it is a finite sum of smooth terms. -/
theorem contDiff_borelSum (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℕ → ℝ}
    (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j) {m : ℕ → ℝ} (a : ∀ j, Symbol n V W (m j)) :
    ContDiff ℝ ∞ (borelSum χ t a) := by
  refine contDiff_iff_contDiffAt.2 fun p₀ => ?_
  obtain ⟨J, hJ⟩ := exists_nat_gt ‖p₀.2‖
  have hs : ContDiff ℝ ∞
      (∑ j ∈ Finset.range J, fun p => χ ((t j)⁻¹ • p.2) • (a j).coefficient p) := by
    simpa only [Finset.sum_fn] using
      ContDiff.sum fun j _ => (a j).contDiff_cutoff_smul_coefficient χ (t j)
  exact hs.contDiffAt.congr_of_eventuallyEq (borelSum_eventuallyEq χ ht a hJ)

/-- Given orders `mⱼ → -∞`, an index `N`, sets `Sⱼ` of positions which eventually contain a set
`K`, and words `α`, `β`, there is `j₁ ≥ N` such that for every `j ≥ j₁`, a function that is at
most `2^{-j}` in the estimates of order `mⱼ + 1` for the derivatives of length at most `j` on `Sⱼ`
is also at most `2^{-j}` in the estimate of order `m_N` for `∂_x^α ∂_ξ^β` on `K`. -/
private theorem exists_forall_ge_norm_mixedDeriv_le {m : ℕ → ℝ} (hm' : Tendsto m atTop atBot)
    (N : ℕ) {S : ℕ → Set (CoordinateSpace n)} {K : Set (CoordinateSpace n)}
    (hKS : ∀ᶠ j in atTop, K ⊆ S j) (α β : List (Fin n)) :
    ∃ j₁, N ≤ j₁ ∧ ∀ j, j₁ ≤ j → ∀ g : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W,
      (∀ α ∈ {l : List (Fin n) | l.length ≤ j}, ∀ β ∈ {l : List (Fin n) | l.length ≤ j},
        ∀ x ∈ S j, ∀ ξ,
          ‖mixedDeriv α β g x ξ‖ ≤ (1 / 2) ^ j * (1 + ‖ξ‖ ^ 2) ^ ((m j + 1 - β.length) / 2)) →
      ∀ x ∈ K, ∀ ξ,
        ‖mixedDeriv α β g x ξ‖ ≤ (1 / 2) ^ j * (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2) := by
  obtain ⟨JK, hJK⟩ := eventually_atTop.1 hKS
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hm'.eventually (eventually_le_atBot (m N - 1)))
  refine ⟨max (max N j₀) (max JK (max α.length β.length)), le_max_of_le_left (le_max_left _ _),
    fun j hj g hg x hx ξ => ?_⟩
  have hαj : α.length ≤ j := by omega
  have hβj : β.length ≤ j := by omega
  have hxj : x ∈ S j := hJK j (by omega) hx
  refine (hg α hαj β hβj x hxj ξ).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg ξ]) ?_) (by positivity))
  linarith [hj₀ j (by omega)]

/-- Near `(x, ξ)` with `‖ξ‖ < J`, the remainder `b - ∑_{j < N} aⱼ` of the Borel sum `b` splits into
the removed cutoffs `(χ(ξ / tⱼ) - 1) aⱼ`, `j < N`, and the cut-off terms with `N ≤ j < j₁` and with
`j₁ ≤ j < J`; so do its mixed derivatives at `(x, ξ)`. -/
private theorem mixedDeriv_borelSum_sub (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℕ → ℝ}
    (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j) {m : ℕ → ℝ} (a : ∀ j, Symbol n V W (m j)) {N j₁ J : ℕ}
    (hNj₁ : N ≤ j₁) (hj₁J : j₁ ≤ J) (α β : List (Fin n)) (x : CoordinateSpace n)
    {ξ : CoordinateSpace n} (hξ : ‖ξ‖ < J) :
    mixedDeriv α β (borelSum χ t a - ∑ j ∈ Finset.range N, (a j).coefficient) x ξ =
      ∑ j ∈ Finset.range N,
          mixedDeriv α β ((fun p => χ ((t j)⁻¹ • p.2) • (a j).coefficient p) - (a j).coefficient)
            x ξ +
        (∑ j ∈ Finset.Ico N j₁,
            mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a j).coefficient p) x ξ +
          ∑ j ∈ Finset.Ico j₁ J,
            mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a j).coefficient p) x ξ) := by
  let g : ℕ → CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W :=
    fun j p => χ ((t j)⁻¹ • p.2) • (a j).coefficient p
  have hg : ∀ j, ContDiff ℝ ∞ (g j) := fun j => (a j).contDiff_cutoff_smul_coefficient χ (t j)
  have hloc : borelSum χ t a =ᶠ[𝓝 (x, ξ)] ∑ j ∈ Finset.range J, g j :=
    borelSum_eventuallyEq χ ht a hξ
  have heq : borelSum χ t a - ∑ j ∈ Finset.range N, (a j).coefficient =ᶠ[𝓝 (x, ξ)]
      ∑ j ∈ Finset.range N, (g j - (a j).coefficient) +
        (∑ j ∈ Finset.Ico N j₁, g j + ∑ j ∈ Finset.Ico j₁ J, g j) := by
    filter_upwards [hloc] with p hp
    rw [Pi.sub_apply, hp, Finset.sum_Ico_consecutive _ hNj₁ hj₁J,
      ← Finset.sum_range_add_sum_Ico _ (hNj₁.trans hj₁J), Finset.sum_sub_distrib]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  have hs₁ : ContDiff ℝ ∞ (∑ j ∈ Finset.range N, (g j - (a j).coefficient)) := by
    simpa only [Finset.sum_fn, Pi.sub_apply] using
      ContDiff.sum fun j _ => (hg j).sub (a j).contDiff_coefficient
  have hs₂ : ContDiff ℝ ∞ (∑ j ∈ Finset.Ico N j₁, g j) := by
    simpa only [Finset.sum_fn] using ContDiff.sum fun j _ => hg j
  have hs₃ : ContDiff ℝ ∞ (∑ j ∈ Finset.Ico j₁ J, g j) := by
    simpa only [Finset.sum_fn] using ContDiff.sum fun j _ => hg j
  have hs₂₃ : ContDiff ℝ ∞ (∑ j ∈ Finset.Ico N j₁, g j + ∑ j ∈ Finset.Ico j₁ J, g j) :=
    hs₂.add hs₃
  rw [heq.mixedDeriv_eq, mixedDeriv_add hs₁ hs₂₃, mixedDeriv_add hs₂ hs₃,
    mixedDeriv_sum (f := fun j => g j - (a j).coefficient)
      (fun j _ => (hg j).sub (a j).contDiff_coefficient),
    mixedDeriv_sum (fun j _ => hg j), mixedDeriv_sum (fun j _ => hg j)]

/-- **The remainder estimates for families.** Let `aⱼ` be families of symbols of orders `mⱼ`, and
let the radii `tⱼ ≥ j + 1` make the `j`-th terms of the Borel sums `b_τ` at most `2^{-j}` in the
estimates of order `mⱼ + 1` for the derivatives of length at most `j` on sets `Sⱼ` of positions
which eventually contain `K`, for every `τ`. Then the remainders `b_τ - ∑_{j < N} aⱼ(τ)` satisfy the
estimate of order `m_N` for `∂_x^α ∂_ξ^β` on `K` uniformly in `τ`, provided that the removed
cutoffs `(χ(ξ / tⱼ) - 1) aⱼ(τ)` and the cut-off terms `χ(ξ / s) aⱼ(τ)` satisfy their estimates on
`K` uniformly in `τ`. -/
theorem exists_norm_mixedDeriv_borelSum_sub_le_of_forall
    (χ : FrequencyCutoff (CoordinateSpace n)) {m : ℕ → ℝ} (hm : Antitone m)
    (hm' : Tendsto m atTop atBot) {T : Type*} (a : T → ∀ j, Symbol n V W (m j)) {t : ℕ → ℝ}
    (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j) {S : ℕ → Set (CoordinateSpace n)}
    (hsmall : ∀ τ j, ∀ α ∈ {l : List (Fin n) | l.length ≤ j},
      ∀ β ∈ {l : List (Fin n) | l.length ≤ j}, ∀ x ∈ S j, ∀ ξ,
        ‖mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a τ j).coefficient p) x ξ‖ ≤
          (1 / 2) ^ j * (1 + ‖ξ‖ ^ 2) ^ ((m j + 1 - β.length) / 2))
    (N : ℕ) {K : Set (CoordinateSpace n)} (hKS : ∀ᶠ j in atTop, K ⊆ S j) (α β : List (Fin n))
    (hD1 : ∀ j, ∃ D, 0 ≤ D ∧ ∀ τ, ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β
      ((fun p => χ ((t j)⁻¹ • p.2) • (a τ j).coefficient p) - (a τ j).coefficient) x ξ‖ ≤
        D * (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2))
    (hD2 : ∀ j, ∃ D, 0 ≤ D ∧ ∀ s : ℝ, 1 ≤ s → ∀ m' : ℝ, m j ≤ m' → ∀ τ, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (fun p => χ (s⁻¹ • p.2) • (a τ j).coefficient p) x ξ‖ ≤
        D * s ^ (m j - m') * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (borelSum χ t (a τ) - ∑ j ∈ Finset.range N, (a τ j).coefficient) x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2) := by
  have ht1 : ∀ j, 1 ≤ t j := fun j => by linarith [ht j, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  obtain ⟨j₁, hNj₁, htail⟩ := exists_forall_ge_norm_mixedDeriv_le (V := V) (W := W) hm' N hKS α β
  choose D₁ hD₁0 hD₁ using hD1
  choose D₂ hD₂0 hD₂ using hD2
  refine ⟨∑ j ∈ Finset.range N, D₁ j + ∑ j ∈ Finset.range j₁, D₂ j + 2,
    add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => hD₁0 j)
      (Finset.sum_nonneg fun j _ => hD₂0 j)) zero_le_two, fun τ x hx ξ => ?_⟩
  set w := (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2)
  have hw0 : 0 ≤ w := by positivity
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt ‖ξ‖
  rw [mixedDeriv_borelSum_sub χ ht (a τ) hNj₁ (le_max_right J₀ j₁) α β x
    (hJ₀.trans_le (by exact_mod_cast le_max_left _ _))]
  -- The first `N` terms: the removed cutoffs.
  have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) =>
    hD₁ j τ x hx ξ)
  -- The finitely many terms with `N ≤ j < j₁` are symbols of order `mⱼ ≤ m_N`.
  have h2 : ∑ j ∈ Finset.Ico N j₁,
      ‖mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a τ j).coefficient p) x ξ‖ ≤
        ∑ j ∈ Finset.range j₁, D₂ j * w := by
    refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
      fun j _ _ => mul_nonneg (hD₂0 j) hw0)
    have hNj : N ≤ j := (Finset.mem_Ico.1 hj).1
    refine (hD₂ j (t j) (ht1 j) (m N) (hm hNj) τ x hx ξ).trans ?_
    gcongr
    exact mul_le_of_le_one_right (hD₂0 j)
      (Real.rpow_le_one_of_one_le_of_nonpos (ht1 j) (by linarith [hm hNj]))
  -- The tail: the `j`-th term is at most `2^{-j}`, and these bounds sum to at most `2`.
  have h3 : ∑ j ∈ Finset.Ico j₁ (max J₀ j₁),
      ‖mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a τ j).coefficient p) x ξ‖ ≤ 2 * w := by
    refine (Finset.sum_le_sum fun j hj =>
      htail j (Finset.mem_Ico.1 hj).1 _ (hsmall τ j) x hx ξ).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2) fun j _ _ => by positivity).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) hw0
  refine (norm_add_le _ _).trans ((add_le_add h1 ((norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans h2) ((norm_sum_le _ _).trans h3)))).trans (le_of_eq ?_))
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- If the radii `tⱼ ≥ j + 1` make the `j`-th term of the Borel sum `b` at most `2^{-j}` in the
estimates of order `mⱼ + 1` for the derivatives of length at most `j` on the ball of radius `j`,
then the remainder `b - ∑_{j < N} aⱼ` satisfies the estimates of order `m_N`. -/
private theorem exists_norm_mixedDeriv_borelSum_sub_le (χ : FrequencyCutoff (CoordinateSpace n))
    {m : ℕ → ℝ} (hm : Antitone m) (hm' : Tendsto m atTop atBot) (a : ∀ j, Symbol n V W (m j))
    {t : ℕ → ℝ} (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j)
    (hsmall : ∀ j, ∀ α ∈ {l : List (Fin n) | l.length ≤ j},
      ∀ β ∈ {l : List (Fin n) | l.length ≤ j}, ∀ x ∈ closedBall (0 : CoordinateSpace n) j, ∀ ξ,
        ‖mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a j).coefficient p) x ξ‖ ≤
          (1 / 2) ^ j * (1 + ‖ξ‖ ^ 2) ^ ((m j + 1 - β.length) / 2))
    (N : ℕ) {K : Set (CoordinateSpace n)} (hK : IsCompact K) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (borelSum χ t a - ∑ j ∈ Finset.range N, (a j).coefficient) x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2) := by
  have ht1 : ∀ j, 1 ≤ t j := fun j => by linarith [ht j, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  -- The removed cutoffs `(χ(ξ / tⱼ) - 1) aⱼ` are symbols of order `m_N`.
  refine (exists_norm_mixedDeriv_borelSum_sub_le_of_forall χ hm hm' (fun _ : Unit => a) ht
    (fun _ => hsmall) N ((tendsto_natCast_atTop_atTop.eventually_ge_atTop r).mono fun j hj =>
      hr.trans (closedBall_subset_closedBall hj)) α β
    (fun j => (((removedCutoff χ (ht1 j) (m N - m j)).comp (a j)).exists_bound K hK α β).imp
      fun _ hD => ⟨hD.1, fun _ x hx ξ => by
        simpa [coefficient_removedCutoff_comp] using hD.2 x hx ξ⟩)
    fun j => ((a j).exists_norm_mixedDeriv_cutoff_smul_le χ hK α β).imp fun _ hD =>
      ⟨hD.1, fun s hs m' hm' _ => hD.2 s hs m' hm'⟩).imp fun _ hC => ⟨hC.1, hC.2 ()⟩

/-- With radii `tⱼ ≥ j + 1`, the remainders after `N` terms of the Borel sums of two sequences `a`,
`a'` of symbols differ at `(x, ξ)` by at most the differences of their first `j₂ ≥ N` terms (the
removed cutoffs `(χ(ξ / tⱼ) - 1) aⱼ` for `j < N`, the cut-off terms `χ(ξ / tⱼ) aⱼ` for
`N ≤ j < j₂`), plus `4 ⋅ 2^{-j₂}` in the estimate of order `m_N`, provided that from `j₂` on all
the cut-off terms are at most `2^{-j}` in that estimate. -/
private theorem norm_mixedDeriv_borelSum_sub_sub_le (χ : FrequencyCutoff (CoordinateSpace n))
    {t : ℕ → ℝ} (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j) {m : ℕ → ℝ} (a a' : ∀ j, Symbol n V W (m j))
    {N j₂ : ℕ} (hNj₂ : N ≤ j₂) (α β : List (Fin n)) (x ξ : CoordinateSpace n)
    (htail : ∀ j, j₂ ≤ j →
      ‖mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a j).coefficient p) x ξ‖ ≤
        (1 / 2) ^ j * (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2))
    (htail' : ∀ j, j₂ ≤ j →
      ‖mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a' j).coefficient p) x ξ‖ ≤
        (1 / 2) ^ j * (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2)) :
    ‖mixedDeriv α β (borelSum χ t a - ∑ j ∈ Finset.range N, (a j).coefficient) x ξ -
        mixedDeriv α β (borelSum χ t a' - ∑ j ∈ Finset.range N, (a' j).coefficient) x ξ‖ ≤
      ∑ j ∈ Finset.range N,
          ‖mixedDeriv α β ((fun p => χ ((t j)⁻¹ • p.2) • (a j).coefficient p) -
              (a j).coefficient) x ξ -
            mixedDeriv α β ((fun p => χ ((t j)⁻¹ • p.2) • (a' j).coefficient p) -
              (a' j).coefficient) x ξ‖ +
        ∑ j ∈ Finset.Ico N j₂,
          ‖mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a j).coefficient p) x ξ -
            mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a' j).coefficient p) x ξ‖ +
        4 * (1 / 2) ^ j₂ * (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2) := by
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt ‖ξ‖
  have hξ : ‖ξ‖ < (max J₀ j₂ : ℕ) := hJ₀.trans_le (by exact_mod_cast le_max_left _ _)
  rw [mixedDeriv_borelSum_sub χ ht a hNj₂ (le_max_right J₀ j₂) α β x hξ,
    mixedDeriv_borelSum_sub χ ht a' hNj₂ (le_max_right J₀ j₂) α β x hξ]
  set w := (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2)
  have hw0 : 0 ≤ w := by positivity
  -- Each of the two tails from `j₂` on is at most `2 ⋅ 2^{-j₂}`.
  have hT : ∀ b : ∀ j, Symbol n V W (m j), (∀ j, j₂ ≤ j →
      ‖mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (b j).coefficient p) x ξ‖ ≤ (1 / 2) ^ j * w) →
      ‖∑ j ∈ Finset.Ico j₂ (max J₀ j₂),
        mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (b j).coefficient p) x ξ‖ ≤
          2 * (1 / 2) ^ j₂ * w := fun b hb => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj =>
      hb j (Finset.mem_Ico.1 hj).1).trans ?_)
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ((geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans
      (le_of_eq ?_)) hw0
    ring
  rw [show ∀ A A' B B' C C' : V →L[ℂ] W, A + (B + C) - (A' + (B' + C')) =
      (A - A') + (B - B') + (C - C') from fun _ _ _ _ _ _ => by abel,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))) ((norm_sub_le _ _).trans ?_))
  linarith [hT a htail, hT a' htail']

/-- Along a continuous family `F` of symbols of order `μ`, every mixed derivative converges
uniformly for positions in a compact set `K`, after division by the weight: near `τ₀` it is within
`ε ⟨ξ⟩^(μ - |β|)` of its value at `τ₀`. -/
private theorem eventually_norm_mixedDeriv_sub_le {T : Type*} [TopologicalSpace T] {μ : ℝ}
    {F : T → Symbol n V W μ} (hF : Continuous F) (τ₀ : T) (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (F τ).coefficient x ξ -
      mixedDeriv α β (F τ₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((μ - β.length) / 2) := by
  filter_upwards [(withSeminorms.tendsto_nhds F (F τ₀)).1 (hF.tendsto τ₀) (K, α, β) ε hε]
    with τ hτ x hx ξ
  have h := (mixedDerivCLM n V W μ α β x ξ).map_sub (F τ) (F τ₀)
  simp only [mixedDerivCLM_apply] at h
  rw [seminormFamily_apply] at hτ
  rw [← h]
  exact (le_seminorm K α β (F τ - F τ₀) hx ξ).trans
    (mul_le_mul_of_nonneg_right hτ.le (rpow_weight_pos ξ _).le)

/-- For `t ≥ 1`, the removed cutoffs `(χ(ξ / t) - 1) a_τ(x, ξ)` of a continuous family `a` of
symbols form a continuous family of symbols of every order `μ'`: they vanish for `‖ξ‖ ≥ 2t`. -/
private theorem exists_continuous_cutoff_smul_sub (χ : FrequencyCutoff (CoordinateSpace n))
    {T : Type*} [TopologicalSpace T] {t : ℝ} (ht : 1 ≤ t) {μ : ℝ} {a : T → Symbol n V W μ}
    (ha : Continuous a) (μ' : ℝ) :
    ∃ E : T → Symbol n V W μ', Continuous E ∧ ∀ τ, (E τ).coefficient =
      (fun p => χ (t⁻¹ • p.2) • (a τ).coefficient p) - (a τ).coefficient := by
  refine ⟨fun τ => inclusion (sub_add_cancel μ' μ).le ((removedCutoff χ ht (μ' - μ)).comp (a τ)),
    (continuous_inclusion _).comp (continuous_const.symbol_comp ha), fun τ => ?_⟩
  rw [coefficient_inclusion, coefficient_removedCutoff_comp]

/-- For `t ≥ 1`, the cut-off terms `χ(ξ / t) a_τ(x, ξ)` of a continuous family `a` of symbols of
order `μ` form a continuous family of symbols of every order `μ' ≥ μ`. -/
private theorem exists_continuous_cutoff_smul (χ : FrequencyCutoff (CoordinateSpace n))
    {T : Type*} [TopologicalSpace T] {t : ℝ} (ht : 1 ≤ t) {μ μ' : ℝ} (h : μ ≤ μ')
    {a : T → Symbol n V W μ} (ha : Continuous a) :
    ∃ G : T → Symbol n V W μ', Continuous G ∧ ∀ τ,
      (G τ).coefficient = fun p => χ (t⁻¹ • p.2) • (a τ).coefficient p :=
  ⟨fun τ => inclusion ((zero_add μ).le.trans h) ((dilatedCutoff χ ht).comp (a τ)),
    (continuous_inclusion _).comp (continuous_const.symbol_comp ha), fun τ => by
      rw [coefficient_inclusion, coefficient_dilatedCutoff_comp]⟩

/-- If the radii `tⱼ ≥ j + 1` make the cut-off terms of continuous families `aⱼ` of symbols at most
`2^{-j}` in the estimates of order `mⱼ + 1` for the derivatives of length at most `j` on the ball
of radius `j`, uniformly in the parameter `τ`, then the remainders `b(τ) - ∑_{j < N} aⱼ(τ)` of the
Borel sums `b(τ)` form a continuous family of symbols of order `m_N`. -/
private theorem exists_continuous_borelSum_sub (χ : FrequencyCutoff (CoordinateSpace n))
    {T : Type*} [TopologicalSpace T] {m : ℕ → ℝ} (hm : Antitone m) (hm' : Tendsto m atTop atBot)
    {a : ∀ j, T → Symbol n V W (m j)} (ha : ∀ j, Continuous (a j)) {t : ℕ → ℝ}
    (ht : ∀ j : ℕ, (j : ℝ) + 1 ≤ t j)
    (hsmall : ∀ j, ∀ α ∈ {l : List (Fin n) | l.length ≤ j},
      ∀ β ∈ {l : List (Fin n) | l.length ≤ j}, ∀ τ, ∀ x ∈ closedBall (0 : CoordinateSpace n) j,
        ∀ ξ, ‖mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a j τ).coefficient p) x ξ‖ ≤
          (1 / 2) ^ j * (1 + ‖ξ‖ ^ 2) ^ ((m j + 1 - β.length) / 2))
    (N : ℕ) :
    ∃ r : T → Symbol n V W (m N), Continuous r ∧ ∀ τ, (r τ).coefficient =
      borelSum χ t (fun j => a j τ) - ∑ j ∈ Finset.range N, (a j τ).coefficient := by
  have ht1 : ∀ j, 1 ≤ t j := fun j => by linarith [ht j, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hsum : ∀ τ, ContDiff ℝ ∞ (∑ j ∈ Finset.range N, (a j τ).coefficient) := fun τ => by
    simpa only [Finset.sum_fn] using ContDiff.sum fun j _ => (a j τ).contDiff_coefficient
  obtain ⟨r, hr⟩ : ∃ r : T → Symbol n V W (m N), ∀ τ, (r τ).coefficient =
      borelSum χ t (fun j => a j τ) - ∑ j ∈ Finset.range N, (a j τ).coefficient :=
    ⟨fun τ => ⟨_, (contDiff_borelSum χ ht _).sub (hsum τ),
      fun K hK α β => exists_norm_mixedDeriv_borelSum_sub_le χ hm hm' (fun j => a j τ) ht
        (fun j α hα β hβ => hsmall j α hα β hβ τ) N hK α β⟩, fun τ => rfl⟩
  -- Continuity at `τ₀` in the seminorm `p_{K,α,β}`: the remainder splits into its first `j₂`
  -- terms, which are continuous in `τ`, and a tail of size at most `4 ⋅ 2^{-j₂}` for every `τ`.
  refine ⟨r, continuous_iff_continuousAt.2 fun τ₀ => ?_, hr⟩
  rw [ContinuousAt, withSeminorms.tendsto_nhds]
  rintro ⟨K, α, β⟩ ε hε
  simp only [seminormFamily_apply]
  -- The removed cutoffs `(χ(ξ / tⱼ) - 1) aⱼ(τ)` and, for `j ≥ N`, the cut-off terms
  -- `χ(ξ / tⱼ) aⱼ(τ)` are continuous families of symbols of order `m_N`.
  choose E hEc hE using fun j => exists_continuous_cutoff_smul_sub χ (ht1 j) (ha j) (m N)
  -- From `j₂` on, the cut-off terms are at most `2^{-j}` in the estimate of order `m_N` on `K`,
  -- and `4 ⋅ 2^{-j₂} ≤ ε / 4`.
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
  obtain ⟨j₁, hNj₁, htail⟩ :=
    exists_forall_ge_norm_mixedDeriv_le (V := V) (W := W) hm' N
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop R).mono fun j hj =>
        hR.trans (closedBall_subset_closedBall hj)) α β
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 16)
    (by norm_num : (1 / 2 : ℝ) < 1)
  set j₂ := max j₁ L
  have hNj₂ : N ≤ j₂ := hNj₁.trans (le_max_left _ _)
  have hj₂ : (1 / 2 : ℝ) ^ j₂ ≤ ε / 16 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)).trans hL.le
  -- Near `τ₀`, each of the first `j₂` terms is within `ε'` of its value at `τ₀`.
  set ε' := ε / (4 * (j₂ + 1))
  have hε' : 0 < ε' := by positivity
  have hfinE : ∀ᶠ τ in 𝓝 τ₀, ∀ j ∈ Finset.range N, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (E j τ).coefficient x ξ - mixedDeriv α β (E j τ₀).coefficient x ξ‖ ≤
        ε' * (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2) :=
    (eventually_all_finset _).2 fun j _ => eventually_norm_mixedDeriv_sub_le (hEc j) τ₀ K α β hε'
  have hfinG : ∀ᶠ τ in 𝓝 τ₀, ∀ j ∈ Finset.Ico N j₂, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a j τ).coefficient p) x ξ -
        mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a j τ₀).coefficient p) x ξ‖ ≤
          ε' * (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2) :=
    (eventually_all_finset _).2 fun j hj => by
      obtain ⟨G, hGc, hG⟩ := exists_continuous_cutoff_smul χ (ht1 j) (hm (Finset.mem_Ico.1 hj).1)
        (ha j)
      simpa only [hG] using eventually_norm_mixedDeriv_sub_le hGc τ₀ K α β hε'
  filter_upwards [hfinE, hfinG] with τ hτE hτG
  refine (seminorm_le_bound K α β _ (by positivity : 0 ≤ ε / 2) fun x hx ξ => ?_).trans_lt
    (half_lt_self hε)
  set w := (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2)
  have hw0 : 0 ≤ w := by positivity
  have htail₂ : ∀ τ', ∀ j, j₂ ≤ j →
      ‖mixedDeriv α β (fun p => χ ((t j)⁻¹ • p.2) • (a j τ').coefficient p) x ξ‖ ≤
        (1 / 2) ^ j * w := fun τ' j hj =>
    htail j ((le_max_left _ _).trans hj) _ (fun α hα β hβ => hsmall j α hα β hβ τ') x hx ξ
  have hsub := (mixedDerivCLM n V W (m N) α β x ξ).map_sub (r τ) (r τ₀)
  simp only [mixedDerivCLM_apply, hr] at hsub
  rw [hsub]
  refine (norm_mixedDeriv_borelSum_sub_sub_le χ ht (fun j => a j τ) (fun j => a j τ₀) hNj₂ α β x ξ
    (htail₂ τ) (htail₂ τ₀)).trans ?_
  have hfin : ∑ _ ∈ Finset.range N, ε' * w + ∑ _ ∈ Finset.Ico N j₂, ε' * w ≤ ε / 4 * w := by
    have hj : (j₂ : ℝ) * ε' ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul,
      nsmul_eq_mul, Nat.cast_sub hNj₂]
    calc (N : ℝ) * (ε' * w) + ((j₂ : ℝ) - N) * (ε' * w) = j₂ * ε' * w := by ring
      _ ≤ ε / 4 * w := mul_le_mul_of_nonneg_right hj hw0
  calc _ ≤ ∑ _ ∈ Finset.range N, ε' * w + ∑ _ ∈ Finset.Ico N j₂, ε' * w + 4 * (ε / 16) * w := by
        gcongr with j hj j hj
        · rw [← hE j τ, ← hE j τ₀]
          exact hτE j hj x hx ξ
        · exact hτG j hj x hx ξ
    _ ≤ ε / 2 * w := by linarith

/-- A symbol `b` of order `m₀` is an *asymptotic sum* `b ∼ ∑ⱼ aⱼ` of symbols `aⱼ` of orders `mⱼ` if
for every `N` the remainder `b - ∑_{j < N} aⱼ` is a symbol of order `m_N`. -/
def IsAsymptoticSum {m : ℕ → ℝ} (b : Symbol n V W (m 0)) (a : ∀ j, Symbol n V W (m j)) : Prop :=
  ∀ N, ∃ r : Symbol n V W (m N),
    b.coefficient - ∑ j ∈ Finset.range N, (a j).coefficient = r.coefficient

theorem isAsymptoticSum_iff {m : ℕ → ℝ} {b : Symbol n V W (m 0)} {a : ∀ j, Symbol n V W (m j)} :
    b.IsAsymptoticSum a ↔ ∀ N, ∃ r : Symbol n V W (m N),
      b.coefficient - ∑ j ∈ Finset.range N, (a j).coefficient = r.coefficient :=
  Iff.rfl

/-- A finite sum of asymptotic sums is an asymptotic sum: if `bᵢ ∼ ∑ⱼ aᵢⱼ` for every `i ∈ s`, then
`∑ᵢ bᵢ ∼ ∑ⱼ ∑ᵢ aᵢⱼ`. -/
theorem IsAsymptoticSum.sum {m : ℕ → ℝ} {ι : Type*} {s : Finset ι} {b : ι → Symbol n V W (m 0)}
    {a : ι → ∀ j, Symbol n V W (m j)} (h : ∀ i ∈ s, (b i).IsAsymptoticSum (a i)) :
    (∑ i ∈ s, b i).IsAsymptoticSum fun j ↦ ∑ i ∈ s, a i j := fun N ↦ by
  classical
  choose! r hr using fun i hi ↦ h i hi N
  refine ⟨∑ i ∈ s, r i, ?_⟩
  simp only [coefficient_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl hr

/-- Multiplying an asymptotic sum by a smooth function `ψ` of the position gives an asymptotic sum:
if `b ∼ ∑ⱼ aⱼ`, then `ψ b ∼ ∑ⱼ ψ aⱼ`. -/
theorem IsAsymptoticSum.smulLeft {m : ℕ → ℝ} {b : Symbol n V W (m 0)}
    {a : ∀ j, Symbol n V W (m j)} (h : b.IsAsymptoticSum a) {ψ : CoordinateSpace n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) :
    (Symbol.smulLeft hψ b).IsAsymptoticSum fun j ↦ Symbol.smulLeft hψ (a j) := fun N ↦ by
  obtain ⟨r, hr⟩ := h N
  refine ⟨Symbol.smulLeft hψ r, funext fun p ↦ ?_⟩
  simp [← congrFun hr p, smul_sub, Finset.smul_sum]

/-- **Additive operations on symbols preserve asymptotic sums** when they are defined in every order
and commute with the inclusions of orders: if `b ∼ ∑ⱼ aⱼ`, then `T b ∼ ∑ⱼ T aⱼ`. -/
theorem IsAsymptoticSum.map_of_inclusion {m : ℕ → ℝ} {V' W' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W'] {b : Symbol n V W (m 0)}
    {a : ∀ j, Symbol n V W (m j)} (h : b.IsAsymptoticSum a)
    (T : ∀ μ : ℝ, Symbol n V W μ →+ Symbol n V' W' μ)
    (hT : ∀ {μ μ' : ℝ} (hμ : μ ≤ μ') (c : Symbol n V W μ),
      T μ' (inclusion hμ c) = inclusion hμ (T μ c)) :
    (T _ b).IsAsymptoticSum fun j ↦ T _ (a j) := fun N ↦ by
  obtain ⟨r, hr⟩ := h N
  -- Compare `b`, the `aⱼ` with `j < N` and the remainder `r` at a common order `μ`.
  set μ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one m
  have hμ {j : ℕ} (hj : j ≤ N) : m j ≤ μ := Finset.le_sup' m (Finset.mem_range_succ_iff.2 hj)
  have key : inclusion (hμ N.zero_le) b -
      ∑ j : Fin N, inclusion (hμ j.isLt.le) (a j) = inclusion (hμ le_rfl) r := by
    ext1
    simp only [coefficient_sub, coefficient_sum, coefficient_inclusion]
    rw [← hr, Finset.sum_range]
  have hc := congrArg (fun c ↦ (T μ c).coefficient) key
  simp only [map_sub, map_sum, hT, coefficient_sub, coefficient_sum, coefficient_inclusion] at hc
  exact ⟨T _ r, by rw [← hc, Finset.sum_range fun j ↦ (T _ (a j)).coefficient]⟩

/-! ### Continuous families of asymptotic sums -/

section Family

variable {T : Type*} [TopologicalSpace T]

/-- A family `c : T → S^m` of symbols is a *continuous family of smoothing symbols* if for every
real order `m'` its coefficients are those of a continuous family `T → S^{m'}` of symbols of order
`m'`. Each `c τ` is then smoothing (`TauCeti.Symbol.IsContinuousSmoothing.isSmoothing`), and `c`
is continuous (`TauCeti.Symbol.IsContinuousSmoothing.continuous`). -/
def IsContinuousSmoothing (c : T → Symbol n V W m) : Prop :=
  ∀ m' : ℝ, ∃ s : T → Symbol n V W m', Continuous s ∧ ∀ τ, (s τ).coefficient = (c τ).coefficient

theorem isContinuousSmoothing_iff {c : T → Symbol n V W m} :
    IsContinuousSmoothing c ↔ ∀ m' : ℝ, ∃ s : T → Symbol n V W m', Continuous s ∧
      ∀ τ, (s τ).coefficient = (c τ).coefficient :=
  Iff.rfl

/-- The members of a continuous family of smoothing symbols are smoothing. -/
theorem IsContinuousSmoothing.isSmoothing {c : T → Symbol n V W m} (hc : IsContinuousSmoothing c)
    (τ : T) : (c τ).IsSmoothing :=
  isSmoothing_iff.2 fun m' => (hc m').elim fun s hs => ⟨s τ, hs.2 τ⟩

/-- A continuous family of smoothing symbols is continuous. -/
theorem IsContinuousSmoothing.continuous {c : T → Symbol n V W m} (hc : IsContinuousSmoothing c) :
    Continuous c := by
  obtain ⟨s, hs, hsc⟩ := hc m
  rwa [show s = c from funext fun τ => Symbol.ext (hsc τ)] at hs

/-- A constant family is a continuous family of smoothing symbols exactly when its value is
smoothing. -/
@[simp]
theorem isContinuousSmoothing_const_iff [Nonempty T] {a : Symbol n V W m} :
    IsContinuousSmoothing (fun _ : T => a) ↔ a.IsSmoothing := by
  refine ⟨fun h => h.isSmoothing (Classical.arbitrary T), fun h m' => ?_⟩
  obtain ⟨b, hb⟩ := isSmoothing_iff.1 h m'
  exact ⟨fun _ => b, continuous_const, fun _ => hb⟩

@[simp]
theorem isContinuousSmoothing_zero : IsContinuousSmoothing (0 : T → Symbol n V W m) :=
  fun _ => ⟨0, continuous_const, fun _ => rfl⟩

theorem IsContinuousSmoothing.add {c d : T → Symbol n V W m} (hc : IsContinuousSmoothing c)
    (hd : IsContinuousSmoothing d) : IsContinuousSmoothing (c + d) := fun m' => by
  obtain ⟨s, hs, hsc⟩ := hc m'
  obtain ⟨t, ht, htd⟩ := hd m'
  exact ⟨s + t, hs.add ht, fun τ => by simp [hsc, htd]⟩

theorem IsContinuousSmoothing.neg {c : T → Symbol n V W m} (hc : IsContinuousSmoothing c) :
    IsContinuousSmoothing (-c) := fun m' => by
  obtain ⟨s, hs, hsc⟩ := hc m'
  exact ⟨-s, hs.neg, fun τ => by simp [hsc]⟩

theorem IsContinuousSmoothing.sub {c d : T → Symbol n V W m} (hc : IsContinuousSmoothing c)
    (hd : IsContinuousSmoothing d) : IsContinuousSmoothing (c - d) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

theorem IsContinuousSmoothing.smul {c : T → Symbol n V W m} (hc : IsContinuousSmoothing c)
    (z : ℂ) : IsContinuousSmoothing (z • c) := fun m' => by
  obtain ⟨s, hs, hsc⟩ := hc m'
  exact ⟨z • s, hs.const_smul z, fun τ => by simp [hsc]⟩

/-- A family of symbols is a continuous family of smoothing symbols exactly when its negative
is. -/
@[simp]
theorem isContinuousSmoothing_neg_iff {c : T → Symbol n V W m} :
    IsContinuousSmoothing (-c) ↔ IsContinuousSmoothing c :=
  ⟨fun hc => neg_neg c ▸ hc.neg, IsContinuousSmoothing.neg⟩

/-- Including a continuous family of smoothing symbols into a higher order gives a continuous
family of smoothing symbols. -/
theorem IsContinuousSmoothing.inclusion {m' : ℝ} {c : T → Symbol n V W m}
    (hc : IsContinuousSmoothing c) (h : m ≤ m') :
    IsContinuousSmoothing fun τ => inclusion h (c τ) :=
  fun m'' => (hc m'').imp fun _ hs => ⟨hs.1, fun τ => by rw [hs.2, coefficient_inclusion]⟩

/-- Including a family of symbols into a higher order does not change whether it is a continuous
family of smoothing symbols. -/
@[simp]
theorem isContinuousSmoothing_inclusion_iff {m' : ℝ} {c : T → Symbol n V W m} {h : m ≤ m'} :
    (IsContinuousSmoothing fun τ => inclusion h (c τ)) ↔ IsContinuousSmoothing c :=
  ⟨fun hc m'' => (hc m'').imp fun _ hs => ⟨hs.1, fun τ => by rw [hs.2, coefficient_inclusion]⟩,
    (·.inclusion h)⟩

/-- A family `b : T → S^{m₀}` of symbols is a *continuous asymptotic sum* `b ∼ ∑ⱼ aⱼ` of families
`aⱼ : T → S^{mⱼ}` if for every `N` the remainders `b(τ) - ∑_{j < N} aⱼ(τ)` are the coefficients of
a continuous family `T → S^{m_N}` of symbols of order `m_N`. Then `b` is continuous
(`TauCeti.Symbol.IsContinuousAsymptoticSum.continuous`) and each `b τ` is an asymptotic sum of the
`aⱼ τ` (`TauCeti.Symbol.IsContinuousAsymptoticSum.isAsymptoticSum`). -/
def IsContinuousAsymptoticSum {m : ℕ → ℝ} (b : T → Symbol n V W (m 0))
    (a : ∀ j, T → Symbol n V W (m j)) : Prop :=
  ∀ N, ∃ r : T → Symbol n V W (m N), Continuous r ∧
    ∀ τ, (b τ).coefficient - ∑ j ∈ Finset.range N, (a j τ).coefficient = (r τ).coefficient

theorem isContinuousAsymptoticSum_iff {m : ℕ → ℝ} {b : T → Symbol n V W (m 0)}
    {a : ∀ j, T → Symbol n V W (m j)} :
    IsContinuousAsymptoticSum b a ↔ ∀ N, ∃ r : T → Symbol n V W (m N), Continuous r ∧
      ∀ τ, (b τ).coefficient - ∑ j ∈ Finset.range N, (a j τ).coefficient = (r τ).coefficient :=
  Iff.rfl

/-- A continuous asymptotic sum is continuous, being its remainder after no terms. -/
theorem IsContinuousAsymptoticSum.continuous {m : ℕ → ℝ} {b : T → Symbol n V W (m 0)}
    {a : ∀ j, T → Symbol n V W (m j)} (hb : IsContinuousAsymptoticSum b a) : Continuous b := by
  obtain ⟨r, hr, hbr⟩ := hb 0
  rwa [show r = b from funext fun τ => Symbol.ext (by simpa using (hbr τ).symm)] at hr

/-- Each member of a continuous asymptotic sum is an asymptotic sum. -/
theorem IsContinuousAsymptoticSum.isAsymptoticSum {m : ℕ → ℝ} {b : T → Symbol n V W (m 0)}
    {a : ∀ j, T → Symbol n V W (m j)} (hb : IsContinuousAsymptoticSum b a) (τ : T) :
    (b τ).IsAsymptoticSum fun j => a j τ :=
  fun N => (hb N).elim fun r hr => ⟨r τ, hr.2 τ⟩

/-- A constant family is a continuous asymptotic sum of constant families exactly when its value
is an asymptotic sum of their values. -/
@[simp]
theorem isContinuousAsymptoticSum_const_iff [Nonempty T] {m : ℕ → ℝ} {b : Symbol n V W (m 0)}
    {a : ∀ j, Symbol n V W (m j)} :
    IsContinuousAsymptoticSum (fun _ : T => b) (fun j _ => a j) ↔ b.IsAsymptoticSum a := by
  refine ⟨fun h => h.isAsymptoticSum (Classical.arbitrary T), fun h N => ?_⟩
  obtain ⟨r, hr⟩ := h N
  exact ⟨fun _ => r, continuous_const, fun _ => hr⟩

/-- **Uniqueness of continuous asymptotic sums.** Continuous asymptotic sums are unique modulo
continuous families of smoothing symbols: if `b` is a continuous asymptotic sum of families `aⱼ`
whose orders tend to `-∞`, then `b'` is one exactly when `b' - b` is a continuous family of
smoothing symbols. This holds over every parameter space `T`, compact or not. -/
theorem IsContinuousAsymptoticSum.isContinuousAsymptoticSum_iff_isContinuousSmoothing_sub
    {m : ℕ → ℝ} (hm' : Tendsto m atTop atBot) {a : ∀ j, T → Symbol n V W (m j)}
    {b b' : T → Symbol n V W (m 0)} (hb : IsContinuousAsymptoticSum b a) :
    IsContinuousAsymptoticSum b' a ↔ IsContinuousSmoothing (b' - b) := by
  refine ⟨fun hb' m'' => ?_, fun h N => ?_⟩
  · obtain ⟨N, hN⟩ := (hm'.eventually (eventually_le_atBot m'')).exists
    obtain ⟨r, hrc, hr⟩ := hb N
    obtain ⟨r', hrc', hr'⟩ := hb' N
    refine ⟨fun τ => inclusion hN (r' τ - r τ), (continuous_inclusion hN).comp (hrc'.sub hrc),
      fun τ => ?_⟩
    rw [coefficient_inclusion, coefficient_sub, ← hr, ← hr', Pi.sub_apply, coefficient_sub]
    abel
  · obtain ⟨r, hrc, hr⟩ := hb N
    obtain ⟨s, hsc, hs⟩ := h (m N)
    refine ⟨s + r, hsc.add hrc, fun τ => ?_⟩
    rw [Pi.add_apply, coefficient_add, hs, ← hr, Pi.sub_apply, coefficient_sub]
    abel

/-- **Asymptotic summation with parameters** (Borel). Let `m₀ ≥ m₁ ≥ ⋯` be real orders tending to
`-∞`, let `T` be a compact space, and let `aⱼ : T → S^{mⱼ}` be continuous families of symbols.
Then they have a continuous asymptotic sum: a family `b : T → S^{m₀}` such that for every `N` the
remainders `b(τ) - ∑_{j < N} aⱼ(τ)` form a continuous family of symbols of order `m_N`. In
particular `b` is continuous (`TauCeti.Symbol.IsContinuousAsymptoticSum.continuous`). -/
theorem exists_continuous_asymptoticSum [CompactSpace T] {m : ℕ → ℝ} (hm : Antitone m)
    (hm' : Tendsto m atTop atBot) {a : ∀ j, T → Symbol n V W (m j)}
    (ha : ∀ j, Continuous (a j)) :
    ∃ b : T → Symbol n V W (m 0), IsContinuousAsymptoticSum b a := by
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  choose t ht using fun j : ℕ => ((eventually_ge_atTop ((j : ℝ) + 1)).and
    (eventually_norm_mixedDeriv_cutoff_smul_le χ (ha j) j)).exists
  choose r hrc hr using exists_continuous_borelSum_sub χ hm hm' ha (fun j => (ht j).1)
    fun j => (ht j).2
  refine ⟨r 0, fun N => ⟨r N, hrc N, fun τ => ?_⟩⟩
  rw [hr 0 τ, hr N τ, Finset.sum_range_zero, sub_zero]

end Family

/-- Asymptotic sums are unique modulo smoothing symbols: if `b` is an asymptotic sum of symbols
`aⱼ` whose orders tend to `-∞`, then `b'` is one exactly when `b' - b` is smoothing. -/
theorem IsAsymptoticSum.isAsymptoticSum_iff_isSmoothing_sub {m : ℕ → ℝ}
    (hm' : Tendsto m atTop atBot) {a : ∀ j, Symbol n V W (m j)} {b b' : Symbol n V W (m 0)}
    (hb : b.IsAsymptoticSum a) : b'.IsAsymptoticSum a ↔ (b' - b).IsSmoothing := by
  have hb₁ : IsContinuousAsymptoticSum (fun _ : Unit => b) fun j _ => a j :=
    isContinuousAsymptoticSum_const_iff.2 hb
  have h := hb₁.isContinuousAsymptoticSum_iff_isContinuousSmoothing_sub hm' (b' := fun _ => b')
  rwa [isContinuousAsymptoticSum_const_iff,
    show ((fun _ : Unit => b') - fun _ => b) = fun _ => b' - b from rfl,
    isContinuousSmoothing_const_iff] at h

/-- If a symbol `p` of order `μ`, included into order `m₀`, is an asymptotic sum of symbols `aⱼ`
whose orders tend to `-∞`, then a symbol `c` of order `μ' ≤ μ`, included into order `m₀`, is one
exactly when `p - c` is smoothing. -/
theorem IsAsymptoticSum.isAsymptoticSum_inclusion_iff_isSmoothing_sub {m : ℕ → ℝ} {μ μ' : ℝ}
    (hm' : Tendsto m atTop atBot) {a : ∀ j, Symbol n V W (m j)} {p : Symbol n V W μ}
    {c : Symbol n V W μ'} (hp : μ ≤ m 0) (hc : μ' ≤ m 0) (h : μ' ≤ μ)
    (hb : (inclusion hp p).IsAsymptoticSum a) :
    (inclusion hc c).IsAsymptoticSum a ↔ (p - inclusion h c).IsSmoothing := by
  rw [hb.isAsymptoticSum_iff_isSmoothing_sub hm',
    show inclusion hc c - inclusion hp p = -inclusion hp (p - inclusion h c) from
      Symbol.ext (funext fun _ ↦ by simp), isSmoothing_neg_iff, isSmoothing_inclusion_iff]

/-- **Asymptotic summation** (Borel). Let `m₀ ≥ m₁ ≥ ⋯` be real orders tending to `-∞`, and let
`aⱼ` be symbols of order `mⱼ`. Then there is a symbol `b` of order `m₀` such that for every `N` the
remainder `b - ∑_{j < N} aⱼ` is a symbol of order `m_N`. -/
theorem exists_asymptoticSum {m : ℕ → ℝ} (hm : Antitone m) (hm' : Tendsto m atTop atBot)
    (a : ∀ j, Symbol n V W (m j)) : ∃ b : Symbol n V W (m 0), b.IsAsymptoticSum a := by
  obtain ⟨b, hb⟩ := exists_continuous_asymptoticSum (T := Unit) hm hm' (a := fun j _ => a j)
    fun _ => continuous_const
  exact ⟨b (), hb.isAsymptoticSum ()⟩

/-- Asymptotic summation for the orders `μ - j`: symbols `aⱼ` of orders `μ - j` have an asymptotic
sum `b` of order `μ`. -/
theorem exists_asymptoticSum_sub_natCast {μ : ℝ} (a : ∀ j : ℕ, Symbol n V W (μ - j)) :
    ∃ b : Symbol n V W μ, IsAsymptoticSum (m := fun j : ℕ => μ - j) (inclusion (by simp) b) a := by
  obtain ⟨b, hb⟩ := exists_asymptoticSum (antitone_const_tsub.comp_monotone Nat.mono_cast)
    (tendsto_atBot_add_const_left atTop μ <|
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) a
  exact ⟨inclusion (by simp) b, fun N => by simpa using hb N⟩

/-- The successive approximations of `b₀`: if every `b` with `P N b` can be improved to
`P (N + 1)` by a correction `d` of order `μ - N` with `Q N d`, then there are corrections `c N`
with `Q N (c N)` such that each `b₀ + ∑_{j < N} c j` has the property `P N`. -/
private theorem exists_corrections_of_exists_add {μ : ℝ} (P : ℕ → Symbol n V W μ → Prop)
    (Q : ∀ N : ℕ, Symbol n V W (μ - N) → Prop) {b₀ : Symbol n V W μ} (h₀ : P 0 b₀)
    (hsucc : ∀ (N : ℕ) b, P N b →
      ∃ d : Symbol n V W (μ - N), Q N d ∧ P (N + 1) (b + inclusion (by simp) d)) :
    ∃ c : ∀ N : ℕ, Symbol n V W (μ - N), (∀ N, Q N (c N)) ∧ ∀ N, ∃ b, P N b ∧
      b.coefficient = b₀.coefficient + ∑ j ∈ Finset.range N, (c j).coefficient := by
  choose d hdQ hd using hsucc
  -- The successive approximations `s N`, with `P N (s N)`, and the corrections between them.
  let s : ∀ N, {b : Symbol n V W μ // P N b} := fun N ↦ Nat.rec ⟨b₀, h₀⟩
    (fun N b ↦ ⟨b.val + inclusion (by simp) (d N b.val b.property), hd N b.val b.property⟩) N
  refine ⟨fun N ↦ d N (s N).val (s N).property, fun N ↦ hdQ N _ _, fun N ↦ ⟨(s N).val,
      (s N).property, ?_⟩⟩
  induction N with
  | zero => simp [s]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    simp [s]

/-- **Asymptotic summation of successive corrections**, with a stronger property driving the
iteration. Let `Q N` be properties of symbols of order `μ` which are stable under changes by
symbols of order `μ - N`, and `P N` stronger properties which `b₀` has for `N = 0` and which can be
improved from `N` to `N + 1` by such a change. Then one symbol has all the properties `Q N`.

The properties `P N` need not be stable under changes of order `μ - N`: they may for instance
record where the successive approximations vanish, which an asymptotic sum does not preserve. -/
theorem exists_forall_of_exists_add_of_imp {μ : ℝ} (P Q : ℕ → Symbol n V W μ → Prop)
    {b₀ : Symbol n V W μ} (h₀ : P 0 b₀) (hPQ : ∀ N b, P N b → Q N b)
    (hcongr : ∀ (N : ℕ) b b' (d : Symbol n V W (μ - N)), Q N b →
      b'.coefficient = b.coefficient + d.coefficient → Q N b')
    (hsucc : ∀ (N : ℕ) b, P N b →
      ∃ d : Symbol n V W (μ - N), P (N + 1) (b + inclusion (by simp) d)) :
    ∃ b, ∀ N, Q N b := by
  obtain ⟨c, -, hc⟩ := exists_corrections_of_exists_add P (fun _ _ ↦ True) h₀
    fun N b hb ↦ (hsucc N b hb).imp fun _ hd ↦ ⟨trivial, hd⟩
  obtain ⟨B, hB⟩ := exists_asymptoticSum_sub_natCast c
  refine ⟨b₀ + B, fun N ↦ ?_⟩
  obtain ⟨r, hr⟩ := isAsymptoticSum_iff.1 hB N
  obtain ⟨b, hb, hbc⟩ := hc N
  refine hcongr N b _ r (hPQ N b hb) ?_
  rw [coefficient_add, ← hr, coefficient_inclusion, hbc]
  abel

/-- **Asymptotic summation of successive corrections.** Let `P N` be properties of symbols of
order `μ` which `b₀` has for `N = 0`, which are stable under changes by symbols of order `μ - N`,
and which can be improved from `N` to `N + 1` by such a change. Then one symbol has all of them. -/
theorem exists_forall_of_exists_add {μ : ℝ} (P : ℕ → Symbol n V W μ → Prop)
    {b₀ : Symbol n V W μ} (h₀ : P 0 b₀)
    (hcongr : ∀ (N : ℕ) b b' (d : Symbol n V W (μ - N)), P N b →
      b'.coefficient = b.coefficient + d.coefficient → P N b')
    (hsucc : ∀ (N : ℕ) b, P N b →
      ∃ d : Symbol n V W (μ - N), P (N + 1) (b + inclusion (by simp) d)) :
    ∃ b, ∀ N, P N b :=
  exists_forall_of_exists_add_of_imp P P h₀ (fun _ _ h ↦ h) hcongr hsucc

/-! ### Asymptotic sums of uniform symbols -/

/-- The dilated cutoff `χ(ξ / t) id` satisfies its estimates uniformly in the position. -/
private theorem isUniform_dilatedCutoff (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℝ}
    (ht : 1 ≤ t) : (dilatedCutoff (W := W) χ ht).IsUniform := isUniform_iff.2 fun α β => by
  obtain ⟨C, hC0, hC⟩ :=
    (isUniform_const (n := n) (ContinuousLinearMap.id ℂ W)).exists_norm_mixedDeriv_cutoff_smul_le
      χ α β
  exact ⟨C, hC0, fun x ξ => by
    simpa [funext (coefficient_dilatedCutoff χ ht)] using hC t ht 0 le_rfl x ξ⟩

/-- For `t ≥ 1`, the removed cutoff `(χ(ξ / t) - 1) a(x, ξ)` of a uniform symbol `a` is a uniform
symbol of every order `μ'`: it vanishes for `‖ξ‖ ≥ 2t`. -/
private theorem IsUniform.exists_isUniform_cutoff_smul_sub {μ : ℝ} {a : Symbol n V W μ}
    (ha : a.IsUniform) (χ : FrequencyCutoff (CoordinateSpace n)) {t : ℝ} (ht : 1 ≤ t) (μ' : ℝ) :
    ∃ E : Symbol n V W μ', E.IsUniform ∧
      E.coefficient = (fun p => χ (t⁻¹ • p.2) • a.coefficient p) - a.coefficient := by
  obtain ⟨E, hE, hEc⟩ := isUniformlySmoothing_iff.1 ((((isUniform_dilatedCutoff χ ht).sub
    (isUniform_const (ContinuousLinearMap.id ℂ W))).isUniformlySmoothing_of_coefficient_eq_zero
      (2 * t) fun x ξ hξ => by
        simp [χ.apply_inv_smul_eq_one (one_pos.trans_le ht) hξ]).comp_right ha) μ'
  refine ⟨E, hE, ?_⟩
  funext p
  simp [hEc]

/-- For large `t`, the cut-off term `χ(ξ / t) a(x, ξ)` of a uniform symbol `a` of order `μ` is at
most `2^{-j}` in the estimates of order `μ + 1` for the derivatives of length at most `j`, at
every position. -/
private theorem IsUniform.eventually_norm_mixedDeriv_cutoff_smul_le {μ : ℝ}
    {a : Symbol n V W μ} (ha : a.IsUniform) (χ : FrequencyCutoff (CoordinateSpace n)) (j : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ α ∈ {l : List (Fin n) | l.length ≤ j},
      ∀ β ∈ {l : List (Fin n) | l.length ≤ j}, ∀ x ∈ (univ : Set (CoordinateSpace n)), ∀ ξ,
        ‖mixedDeriv α β (fun p => χ (t⁻¹ • p.2) • a.coefficient p) x ξ‖ ≤
          (1 / 2) ^ j * (1 + ‖ξ‖ ^ 2) ^ ((μ + 1 - β.length) / 2) :=
  (eventually_norm_mixedDeriv_cutoff_smul_le_of_forall χ (fun _ : Unit => a) (K := univ) j
    fun α w => (isUniform_iff.1 ha α w).imp fun _ hD => ⟨hD.1, fun _ x _ ξ => hD.2 x ξ⟩).mono
      fun _ h α hα β hβ => h α hα β hβ ()

/-- A symbol `b` of order `m₀` is an *asymptotic sum with uniform remainders*, `b ∼ ∑ⱼ aⱼ`, of
symbols `aⱼ` of orders `mⱼ` if for every `N` the remainder `b - ∑_{j < N} aⱼ` is a symbol of order
`m_N` with estimates uniform in the position. -/
def IsUniformAsymptoticSum {m : ℕ → ℝ} (b : Symbol n V W (m 0)) (a : ∀ j, Symbol n V W (m j)) :
    Prop :=
  ∀ N, ∃ r : Symbol n V W (m N), r.IsUniform ∧
    b.coefficient - ∑ j ∈ Finset.range N, (a j).coefficient = r.coefficient

theorem isUniformAsymptoticSum_iff {m : ℕ → ℝ} {b : Symbol n V W (m 0)}
    {a : ∀ j, Symbol n V W (m j)} :
    b.IsUniformAsymptoticSum a ↔ ∀ N, ∃ r : Symbol n V W (m N), r.IsUniform ∧
      b.coefficient - ∑ j ∈ Finset.range N, (a j).coefficient = r.coefficient :=
  Iff.rfl

theorem IsUniformAsymptoticSum.isAsymptoticSum {m : ℕ → ℝ} {b : Symbol n V W (m 0)}
    {a : ∀ j, Symbol n V W (m j)} (h : b.IsUniformAsymptoticSum a) : b.IsAsymptoticSum a :=
  fun N => (h N).imp fun _ hr => hr.2

/-- An asymptotic sum with uniform remainders is uniform, being its remainder after no terms. -/
theorem IsUniformAsymptoticSum.isUniform {m : ℕ → ℝ} {b : Symbol n V W (m 0)}
    {a : ∀ j, Symbol n V W (m j)} (h : b.IsUniformAsymptoticSum a) : b.IsUniform := by
  obtain ⟨r, hr, hbr⟩ := h 0
  rw [Finset.sum_range_zero, sub_zero] at hbr
  rw [isUniform_iff, hbr]
  exact isUniform_iff.1 hr

/-- Asymptotic sums with uniform remainders are unique modulo uniformly smoothing symbols: if `b`
is an asymptotic sum with uniform remainders of symbols `aⱼ` whose orders tend to `-∞`, then `b'`
is one exactly when `b' - b` is uniformly smoothing. -/
theorem IsUniformAsymptoticSum.isUniformAsymptoticSum_iff_isUniformlySmoothing_sub {m : ℕ → ℝ}
    (hm' : Tendsto m atTop atBot) {a : ∀ j, Symbol n V W (m j)} {b b' : Symbol n V W (m 0)}
    (hb : b.IsUniformAsymptoticSum a) :
    b'.IsUniformAsymptoticSum a ↔ (b' - b).IsUniformlySmoothing := by
  refine ⟨fun hb' => isUniformlySmoothing_iff.2 fun m'' => ?_, fun h N => ?_⟩
  · obtain ⟨N, hN⟩ := (hm'.eventually (eventually_le_atBot m'')).exists
    obtain ⟨r, hr, hbr⟩ := hb N
    obtain ⟨r', hr', hbr'⟩ := hb' N
    refine ⟨inclusion hN (r' - r), (hr'.sub hr).inclusion hN, ?_⟩
    rw [coefficient_inclusion, coefficient_sub, ← hbr, ← hbr', coefficient_sub]
    abel
  · obtain ⟨r, hr, hbr⟩ := hb N
    obtain ⟨s, hs, hsc⟩ := isUniformlySmoothing_iff.1 h (m N)
    refine ⟨s + r, hs.add hr, ?_⟩
    rw [coefficient_add, hsc, ← hbr, coefficient_sub]
    abel

/-- **Asymptotic summation of uniform symbols** (Borel). Let `m₀ ≥ m₁ ≥ ⋯` be real orders tending
to `-∞`, and let `aⱼ` be symbols of order `mⱼ` with estimates uniform in the position. Then there
is a symbol `b` of order `m₀` such that for every `N` the remainder `b - ∑_{j < N} aⱼ` is a symbol
of order `m_N` with estimates uniform in the position. -/
theorem exists_isUniformAsymptoticSum {m : ℕ → ℝ} (hm : Antitone m)
    (hm' : Tendsto m atTop atBot) {a : ∀ j, Symbol n V W (m j)} (ha : ∀ j, (a j).IsUniform) :
    ∃ b : Symbol n V W (m 0), b.IsUniformAsymptoticSum a := by
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  -- Radii making the `j`-th cut-off term at most `2^{-j}` at every position.
  choose t ht using fun j : ℕ => ((eventually_ge_atTop ((j : ℝ) + 1)).and
    ((ha j).eventually_norm_mixedDeriv_cutoff_smul_le χ j)).exists
  have ht1 : ∀ j, 1 ≤ t j := fun j => by linarith [(ht j).1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  -- The remainders of the Borel sum satisfy their estimates on every set of positions.
  have hbound : ∀ N K α β, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (borelSum χ t a - ∑ j ∈ Finset.range N, (a j).coefficient) x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m N - β.length) / 2) := fun N K α β =>
    (exists_norm_mixedDeriv_borelSum_sub_le_of_forall χ hm hm' (fun _ : Unit => a)
      (fun j => (ht j).1) (S := fun _ => univ) (fun _ j => (ht j).2) N
      (.of_forall fun _ => subset_univ K) α β
      (fun j => by
        obtain ⟨E, hE, hEc⟩ := (ha j).exists_isUniform_cutoff_smul_sub χ (ht1 j) (m N)
        obtain ⟨D, hD0, hD⟩ := isUniform_iff.1 hE α β
        exact ⟨D, hD0, fun _ x _ ξ => hEc ▸ hD x ξ⟩)
      fun j => by
        obtain ⟨D, hD0, hD⟩ := (ha j).exists_norm_mixedDeriv_cutoff_smul_le χ α β
        exact ⟨D, hD0, fun s hs m' hm' _ x _ ξ => hD s hs m' hm' x ξ⟩).imp
      fun _ hC => ⟨hC.1, hC.2 ()⟩
  let r : ∀ N, Symbol n V W (m N) := fun N =>
    ⟨borelSum χ t a - ∑ j ∈ Finset.range N, (a j).coefficient,
      (contDiff_borelSum χ (fun j => (ht j).1) a).sub (contDiff_sum_coefficient _ a),
      fun K _ α β => hbound N K α β⟩
  have hr : ∀ N, (r N).IsUniform := fun N => isUniform_iff.2 fun α β => by
    obtain ⟨C, hC0, hC⟩ := hbound N univ α β
    exact ⟨C, hC0, fun x ξ => hC x (mem_univ x) ξ⟩
  refine ⟨r 0, fun N => ⟨r N, hr N, ?_⟩⟩
  simp only [r, Finset.sum_range_zero, sub_zero]

/-- **Asymptotic summation of successive uniform corrections.** Let `P N` be properties of symbols
of order `μ` which the uniform symbol `b₀` has for `N = 0`, which uniform symbols keep under
changes by uniform symbols of order `μ - N`, and which can be improved from `N` to `N + 1` by such
a change of a uniform symbol. Then one uniform symbol has all of them. -/
theorem exists_isUniform_forall_of_exists_add {μ : ℝ} (P : ℕ → Symbol n V W μ → Prop)
    {b₀ : Symbol n V W μ} (hb₀ : b₀.IsUniform) (h₀ : P 0 b₀)
    (hcongr : ∀ (N : ℕ) b b' (d : Symbol n V W (μ - N)), b.IsUniform → d.IsUniform → P N b →
      b'.coefficient = b.coefficient + d.coefficient → P N b')
    (hsucc : ∀ (N : ℕ) b, b.IsUniform → P N b →
      ∃ d : Symbol n V W (μ - N), d.IsUniform ∧ P (N + 1) (b + inclusion (by simp) d)) :
    ∃ b, b.IsUniform ∧ ∀ N, P N b := by
  obtain ⟨c, hcu, hc⟩ := exists_corrections_of_exists_add (fun N b ↦ b.IsUniform ∧ P N b)
    (fun _ d ↦ d.IsUniform) ⟨hb₀, h₀⟩ fun N b hb ↦
      (hsucc N b hb.1 hb.2).imp fun _ hd ↦ ⟨hd.1, hb.1.add (hd.1.inclusion _), hd.2⟩
  have hm' : Tendsto (fun j : ℕ => μ - j) atTop atBot :=
    tendsto_atBot_add_const_left atTop μ <| tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB⟩ :=
    exists_isUniformAsymptoticSum (antitone_const_tsub.comp_monotone Nat.mono_cast) hm' hcu
  refine ⟨b₀ + inclusion (by simp) B, hb₀.add (hB.isUniform.inclusion _), fun N ↦ ?_⟩
  obtain ⟨r, hr, hBr⟩ := hB N
  obtain ⟨b, hb, hbc⟩ := hc N
  refine hcongr N b _ r hb.1 hr hb.2 ?_
  rw [coefficient_add, coefficient_inclusion, ← hBr, hbc]
  abel

end Symbol

/-! ### Classical symbols with prescribed homogeneous terms -/

namespace ClassicalSymbol

open HomogeneousSymbol

variable {m : ℝ}

/-- **Borel summation of homogeneous terms.** Every sequence of homogeneous symbols `a_{m-j}` of
degrees `m - j` is the sequence of homogeneous terms of a classical symbol of order `m`. -/
theorem exists_term_eq
    (a : ∀ j : ℕ, HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W (m - j)) :
    ∃ b : ClassicalSymbol n V W m, b.term = a := by
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  -- An asymptotic sum of the cut-off terms `χ(ξ) a_{m-j}(x, ξ)` is the required full symbol.
  obtain ⟨b, hb⟩ := Symbol.exists_asymptoticSum_sub_natCast fun j => cutoffSymbol χ (a j)
  refine ⟨⟨b, a, χ, fun N => ?_⟩, rfl⟩
  obtain ⟨r, hr⟩ := hb N
  exact ⟨r, fun p => by simp [← hr, Finset.sum_apply]⟩

/-- Every sequence of homogeneous terms of degrees `m - j` is the expansion of a classical symbol of
order `m`. -/
theorem termsLinearMap_surjective : Function.Surjective (termsLinearMap n V W m) :=
  fun a => (exists_term_eq a).imp fun b hb => (termsLinearMap_apply b).trans hb

variable (n V W m) in
/-- Classical symbols of order `m` modulo smoothing symbols are the formal sums of homogeneous terms
of degrees `m - j`: the homogeneous terms identify the quotient by the kernel of
`TauCeti.ClassicalSymbol.termsLinearMap`, the smoothing classical symbols
(`TauCeti.ClassicalSymbol.mem_ker_termsLinearMap`), with all sequences of homogeneous terms. -/
def termsEquiv : (ClassicalSymbol n V W m ⧸ LinearMap.ker (termsLinearMap n V W m)) ≃ₗ[ℂ]
    ∀ j : ℕ, HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W (m - j) :=
  (termsLinearMap n V W m).quotKerEquivOfSurjective termsLinearMap_surjective

@[simp]
theorem termsEquiv_mk (a : ClassicalSymbol n V W m) :
    termsEquiv n V W m (Submodule.Quotient.mk a) = a.term :=
  (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ a).trans (termsLinearMap_apply a)

/-! ### Asymptotic sums of classical symbols -/

section OfIsAsymptoticSum

variable (c : (k : ℕ) → ClassicalSymbol n V W (m - k)) {b : Symbol n V W m}

/-- The remainder of an asymptotic sum `b ∼ ∑ₖ cₖ` of classical symbols `cₖ` of orders `m - k` after
the homogeneous terms `∑_{k ≤ j} (cₖ)_{j-k}`, `j < N`, has order `m - N`: it is the remainder of
the asymptotic sum after `N` terms, plus the remainder after `N - k` homogeneous terms of each
`cₖ`, `k < N`. -/
theorem exists_remainder_of_isAsymptoticSum
    (hb : (Symbol.inclusion (by simp) b : Symbol n V W (m - ((0 : ℕ) : ℝ))).IsAsymptoticSum
      fun k ↦ (c k).toSymbol)
    (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) :
    ∃ r : Symbol n V W (m - N), ∀ p, r.coefficient p = b.coefficient p -
      ∑ j ∈ Finset.range N, χ p.2 •
        ∑ k ∈ Finset.range (j + 1), ((c k).term (j - k)).coefficient p := by
  obtain ⟨r₀, hr₀⟩ := Symbol.isAsymptoticSum_iff.1 hb N
  -- The remainder of `cₖ` after `N - k` terms has order `m - N` for `k ≤ N`.
  have hord (k : ℕ) : m - k - ((N - k : ℕ) : ℝ) ≤ m - N := by
    have : (N : ℝ) ≤ k + ((N - k : ℕ) : ℝ) := by exact_mod_cast le_add_tsub
    linarith
  refine ⟨r₀ + ∑ k ∈ Finset.range N, Symbol.inclusion (hord k) ((c k).remainder χ (N - k)),
    fun p ↦ ?_⟩
  have hp := congrFun hr₀ p
  simp only [Pi.sub_apply, Finset.sum_apply, Symbol.coefficient_inclusion] at hp
  simp only [Symbol.coefficient_add, Symbol.coefficient_sum, Symbol.coefficient_inclusion,
    Pi.add_apply, Finset.sum_apply, ← hp, coefficient_remainder, Finset.smul_sum,
    Finset.sum_sub_distrib]
  -- Reindex the double sum over `k + i = j < N` by `k < N`, `i < N - k`.
  rw [Finset.sum_range_diag_flip N fun k i ↦ χ p.2 • ((c k).term i).coefficient p]
  abel

/-- **An asymptotic sum of classical symbols is classical.** If a symbol `b` of order `m` is an
asymptotic sum `b ∼ ∑ₖ cₖ` of classical symbols `cₖ` of orders `m - k`, then `b` is a classical
symbol of order `m`, whose homogeneous term of degree `m - j` is `∑_{k ≤ j} (cₖ)_{j-k}`, the sum
of the terms of degree `m - j` of the `cₖ`
(`TauCeti.ClassicalSymbol.coefficient_term_ofIsAsymptoticSum`). -/
def ofIsAsymptoticSum
    (hb : (Symbol.inclusion (by simp) b : Symbol n V W (m - ((0 : ℕ) : ℝ))).IsAsymptoticSum
      fun k ↦ (c k).toSymbol) :
    ClassicalSymbol n V W m where
  toSymbol := b
  term j := ∑ k ∈ Finset.range (j + 1),
    if h : k ≤ j then ((c k).term (j - k)).castDegree (by rw [Nat.cast_sub h]; ring) else 0
  exists_remainder' := ⟨default, fun N ↦ by
    obtain ⟨r, hr⟩ := exists_remainder_of_isAsymptoticSum c hb default N
    refine ⟨r, fun p ↦ ?_⟩
    rw [hr p, sub_right_inj]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (_ • ·) ?_
    simp only [HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)]⟩

@[simp]
theorem toSymbol_ofIsAsymptoticSum
    (hb : (Symbol.inclusion (by simp) b : Symbol n V W (m - ((0 : ℕ) : ℝ))).IsAsymptoticSum
      fun k ↦ (c k).toSymbol) :
    (ofIsAsymptoticSum c hb).toSymbol = b :=
  (rfl)

/-- The homogeneous term of degree `m - j` of an asymptotic sum `∑ₖ cₖ` of classical symbols is
`∑_{k ≤ j} (cₖ)_{j-k}`. -/
@[simp]
theorem coefficient_term_ofIsAsymptoticSum
    (hb : (Symbol.inclusion (by simp) b : Symbol n V W (m - ((0 : ℕ) : ℝ))).IsAsymptoticSum
      fun k ↦ (c k).toSymbol)
    (j : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    ((ofIsAsymptoticSum c hb).term j).coefficient p =
      ∑ k ∈ Finset.range (j + 1), ((c k).term (j - k)).coefficient p := by
  simp only [ofIsAsymptoticSum, HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)]

/-- The principal symbol of an asymptotic sum `∑ₖ cₖ` of classical symbols is that of `c₀`. -/
@[simp]
theorem coefficient_principal_ofIsAsymptoticSum
    (hb : (Symbol.inclusion (by simp) b : Symbol n V W (m - ((0 : ℕ) : ℝ))).IsAsymptoticSum
      fun k ↦ (c k).toSymbol)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (ofIsAsymptoticSum c hb).principal.coefficient p = (c 0).principal.coefficient p := by
  simp

/-- **Asymptotic summation of classical symbols** (Borel). Classical symbols `cₖ` of orders
`m - k` have an asymptotic sum `b ∼ ∑ₖ cₖ` which is a classical symbol of order `m` and whose
remainders `b - ∑_{k < N} cₖ` are classical symbols of order `m - N`. -/
theorem exists_asymptoticSum :
    ∃ b : ClassicalSymbol n V W m, ∀ N : ℕ, ∃ r : ClassicalSymbol n V W (m - N),
      r.toSymbol.coefficient =
        b.toSymbol.coefficient - ∑ k ∈ Finset.range N, (c k).toSymbol.coefficient := by
  obtain ⟨B, hB⟩ := Symbol.exists_asymptoticSum_sub_natCast fun k ↦ (c k).toSymbol
  choose R hR using hB
  simp only [Symbol.coefficient_inclusion] at hR
  -- The remainder `R N` of `B` after `N` terms is an asymptotic sum of `c_N, c_{N+1}, …`, so it is
  -- a classical symbol of order `m - N` (`ofIsAsymptoticSum`).
  have hRN (N : ℕ) : (Symbol.inclusion (le_of_eq (by simp)) (R N) :
      Symbol n V W (m - N - ((0 : ℕ) : ℝ))).IsAsymptoticSum
        fun j ↦ (inclusion 0 (by push_cast; ring) (c (N + j)) :
          ClassicalSymbol n V W (m - N - j)).toSymbol := fun M ↦
    ⟨Symbol.inclusion (le_of_eq (by push_cast; ring)) (R (N + M)), by
      simp only [Symbol.coefficient_inclusion, toSymbol_inclusion, ← hR, Finset.sum_range_add]
      abel⟩
  have hB : (Symbol.inclusion (by simp) B : Symbol n V W (m - ((0 : ℕ) : ℝ))).IsAsymptoticSum
      fun k ↦ (c k).toSymbol := fun N ↦ ⟨R N, by simp [hR]⟩
  refine ⟨ofIsAsymptoticSum c hB, fun N ↦ ⟨ofIsAsymptoticSum _ (hRN N), ?_⟩⟩
  rw [toSymbol_ofIsAsymptoticSum, toSymbol_ofIsAsymptoticSum]
  exact (hR N).symm

end OfIsAsymptoticSum

end ClassicalSymbol

end TauCeti
