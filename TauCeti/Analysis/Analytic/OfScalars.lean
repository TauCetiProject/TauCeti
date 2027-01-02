/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Analytic.Basic
import TauCeti.Analysis.Analytic.ConvergenceRadius
import TauCeti.Analysis.Normed.Field.NatCast
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.Data.Finset.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Scalar formal multilinear series

This file computes the formal composition of two scalar series in an arbitrary algebra. The
algebra need not be commutative: variables retain their original order inside every composition
block. It also evaluates the change-of-origin series of a scalar series on constant vectors, and
uses this to express the iterated derivatives of a scalar power series over a complete nontrivially
normed field, at any point of its ball of convergence, as the sum of the termwise differentiated
series (`TauCeti.hasSum_iteratedDeriv_tsum_mul_pow`); at zero they recover the coefficients.
Termwise differentiation of a scalar series represents the derivative on the same ball, and,
besides `f y = ∑ c n * y ^ n`, gives the Euler operator
`y * f' y` as `∑ n * c n * y ^ n` and `y ^ 2 * f'' y` as `∑ n * (n - 1) * c n * y ^ n`; with real
coefficients and a real argument the Euler operator is the real series
(`TauCeti.ofReal_mul_deriv_eq_tsum`). Inside
the disc of convergence, both `∑ c n * y ^ n` and `∑ n * c n * y ^ n` converge absolutely, and so
do the absolute moments `∑ n ^ k * ‖c n‖ * r ^ n` of every natural order for `r < radius`
(`FormalMultilinearSeries.summable_pow_mul_norm_mul_pow_of_lt_radius`). The
real majorant series `∑ (n + 1) ‖c (n + 1)‖ r ^ n` also converges for every radius `r ≥ 0` below
the convergence radius. In a possibly noncommutative normed algebra,
`FormalMultilinearSeries.derivSeries_ofScalars_apply` identifies each derivative-series term
with the derivative of the corresponding power. A real series summable on `[0, R)` remains
summable inside `R` when multiplied by the index `n`
(`TauCeti.summable_nat_mul_of_forall_lt`). It also computes the scalar series
of `z ↦ f (z ^ m)` on a ball of radius at most `1` from that of `f`, in any normed algebra.
Over a densely normed field, a scalar series that
converges at every nonzero point of a disk about the origin has radius at least that of the disk;
in particular a scalar series whose sum has no zero in such a disk converges on it, because the
sum is `0` wherever the series diverges. Correspondingly, a series in powers of `z - z₀` that
converges on the punctured disc `0 < ‖z - z₀‖ < r` has radius at least `r`
(`TauCeti.le_radius_ofScalars_of_summable_sub`). A scalar series with bounded coefficients has
radius at least `1` (`FormalMultilinearSeries.one_le_ofScalars_radius_of_bound`), the series with
coefficients `n!` has radius `0` (`FormalMultilinearSeries.ofScalars_factorial_radius_eq_zero`), and
two scalar series of positive radius whose sums agree near `0` have the same coefficients
(`FormalMultilinearSeries.ofScalars_coeff_eq_of_sum_eventuallyEq`); over any nontrivially normed
field, complete or not, two scalar series that converge on a punctured neighbourhood of `0`
(`FormalMultilinearSeries.ofScalars_coeff_eq_of_hasSum_nhdsNE`), on a disc `‖z‖ < r` with `r > 0`
(`TauCeti.eq_of_forall_norm_lt_hasSum_mul_pow`), or at every point
(`TauCeti.eq_of_forall_hasSum_mul_pow`) to the same function have the same coefficients.

Over a complete nontrivially normed field, the Taylor expansion at each `y` with `‖y‖ < R`
has coefficients `∑ₙ (n choose k) cₙ y^(n-k)`
(`TauCeti.hasFPowerSeriesOnBall_ofScalars_tsum_choose`). This expansion is adapted from
B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), file
`COMB/Asymptotics/Pringsheim.lean`, `hasFPowerSeriesOnBall_ofScalars_tsum_choose`.

In any normed `𝕜`-algebra `A` with summable geometric series (not necessarily commutative), the
higher geometric series `∑ₙ C(n + k, k) xⁿ` has convergence radius at least `1`
(`TauCeti.one_le_ofScalars_choose_radius`) and represents `(1 - x)⁻¹ʳ ^ (k + 1)` on the open unit
ball (`TauCeti.hasFPowerSeriesOnBall_inverse_one_sub_pow`), extending Mathlib's
`hasFPowerSeriesOnBall_inverse_one_sub` (`k = 0`). Every one-variable scalar-valued formal
multilinear series is `ofScalars` of its `coeff` sequence
(`FormalMultilinearSeries.ofScalars_coeff`). Over a topological field `𝕜`, the scalar series
`FormalMultilinearSeries.ofScalars 𝕜 c` agrees with `TauCeti.mkPiRingSeries 𝕜 c`
(`TauCeti.mkPiRingSeries_eq_ofScalars`). Shifting a scalar power series around a base point `z₀`
in a complete normed algebra yields a `HasFPowerSeriesOnBall` expansion around `z₀` whenever the
convergence radius is positive (`TauCeti.hasFPowerSeriesOnBall_ofScalarsSum_sub`); in
particular the scalar sum `∑ cₙ zⁿ` has its series as power series on every disc about the origin
of positive radius at most the radius of convergence
(`TauCeti.hasFPowerSeriesOnBall_tsum_mul_pow`). In any normed algebra over a nontrivially normed
field, dividing the coefficients by their index does not decrease the radius
(`TauCeti.radius_le_radius_ofScalars_div_natCast`), so over a complete nontrivially normed field
the termwise antiderivative `∑_{n ≥ 1} cₙ zⁿ / n` has its series as power series on the same discs
(`TauCeti.hasFPowerSeriesOnBall_tsum_div_mul_pow_succ`), with derivative `(∑ cₙ zⁿ - c₀) / z` at
every nonzero point of the disc of convergence in characteristic zero
(`TauCeti.hasDerivAt_tsum_div_mul_pow_succ`). The sum `∑' n, cₙ zⁿ` itself can
be differentiated termwise inside the disc of convergence (`TauCeti.hasDerivAt_tsum_mul_pow`).
Over a densely normed field, a scalar power series that converges on an open disc about the
origin converges absolutely at every point of that disc
(`TauCeti.summable_norm_mul_pow_of_summable`), and its sum has the scalar series as power series on
that disc (`TauCeti.hasFPowerSeriesOnBall_of_hasSum_mul_pow`). Over any nontrivially normed field,
a scalar series summable on a punctured neighbourhood of `0` has its scalar series as power series
at `0` (`TauCeti.hasFPowerSeriesAt_tsum_mul_pow`), converges absolutely near `0`
(`TauCeti.eventually_summable_norm_mul_pow`), and the sum of the norms of its terms at `z` tends to
`‖c₀‖` as `z → 0` (`TauCeti.tendsto_tsum_norm_mul_pow_zero`); over any normed field, a scalar series
summable on a punctured disc is continuous at zero (`TauCeti.continuousAt_tsum_mul_pow_zero`).
A real series with nonnegative coefficients and a nonzero constant term is positive at every `x ≥ 0`
where it converges (`TauCeti.tsum_mul_pow_pos`).
Shifting also yields
analyticity on the shifted open ball of convergence unconditionally, even when that ball is empty
(`TauCeti.analyticOnNhd_ofScalarsSum_sub`).

Over any nontrivially normed field, with no convergence hypothesis, the sum `∑ cₙ wⁿ` of a scalar
series is bounded near `0` (`TauCeti.tsum_mul_pow_isBigO_one`), so `∑ cₙ z^{m n + k}` is `O(zᵏ)`
(`TauCeti.tsum_mul_pow_mul_add_isBigO_pow`), and so is any function that the latter series
represents near `0` (`TauCeti.isBigO_pow_of_hasSum_mul_pow_mul_add`). In particular the tail
`∑_{s ≥ n} aₛ zˢ` is `O(zⁿ)` as `z → 0` (`TauCeti.tsum_tail_isBigO_pow`, DLMF 2.1.8), a
scalar-series form of Mathlib's `HasFPowerSeriesAt.isBigO_sub_partialSum_pow`. This follows the
lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/AsymptoticApproximations/Basics/OrderSymbols.lean`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-- Over any topological field `𝕜`, the one-variable series `TauCeti.mkPiRingSeries 𝕜 c` coincides
with `FormalMultilinearSeries.ofScalars 𝕜 c`. -/
theorem mkPiRingSeries_eq_ofScalars {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] (c : ℕ → 𝕜) :
    mkPiRingSeries 𝕜 c = FormalMultilinearSeries.ofScalars 𝕜 c := by
  ext1 n
  rw [mkPiRingSeries_def, ← (FormalMultilinearSeries.ofScalars 𝕜 c n).mkPiRing_apply_one_eq_self]
  simp [FormalMultilinearSeries.ofScalars]

end TauCeti

namespace FormalMultilinearSeries

/-- Every one-variable scalar-valued formal multilinear series equals `ofScalars` applied to its
scalar coefficient sequence. -/
@[simp]
theorem ofScalars_coeff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : FormalMultilinearSeries 𝕜 𝕜 𝕜) : ofScalars 𝕜 p.coeff = p := by
  ext n
  simp [ofScalars, mul_comm]

open scoped Topology in
/-- Taking the coefficients of a scalar series at indices `d * n + r` gives a series whose
radius of convergence is at least the `d`-th power of the original radius. -/
theorem radius_pow_le_radius_ofScalars_comp_mul_add {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing E] [NormOneClass E] [NormedAlgebra 𝕜 E] (c : ℕ → 𝕜) (d r : ℕ) :
    (ofScalars E c).radius ^ d ≤ (ofScalars E fun n ↦ c (d * n + r)).radius := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [pow_zero, ← ENNReal.coe_one]
    refine le_radius_of_bound (ofScalars E fun n ↦ c (0 * n + r)) ‖c r‖ (r := 1) fun _ ↦ ?_
    simp
  have hstep {ρ : ℝ≥0} (hρpos : 0 < ρ) (hρ : (ρ : ℝ≥0∞) < (ofScalars E c).radius) :
      ((ρ ^ d : ℝ≥0) : ℝ≥0∞) ≤ (ofScalars E fun n ↦ c (d * n + r)).radius := by
    obtain ⟨C, -, hC⟩ := (ofScalars E c).norm_mul_pow_le_of_lt_radius hρ
    have hρ' : 0 < (ρ : ℝ) := by exact_mod_cast hρpos
    refine le_radius_of_bound _ (C / (ρ : ℝ) ^ r) fun n ↦ (le_div_iff₀ (pow_pos hρ' _)).2 ?_
    simpa only [ofScalars_norm, NNReal.coe_pow, mul_assoc, ← pow_mul, ← pow_add] using
      hC (d * n + r)
  refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_
  by_cases htop : (ofScalars E c).radius = ⊤
  · let ρ : ℝ≥0 := max t 1
    have hρ1 : 1 ≤ ρ := le_max_right t 1
    have hle : t ≤ ρ ^ d := (le_max_left t 1).trans (le_self_pow₀ hρ1 hd)
    exact (ENNReal.coe_le_coe.mpr hle).trans
      (hstep (zero_lt_one.trans_le hρ1) (htop ▸ ENNReal.coe_lt_top))
  · set R₀ : ℝ≥0 := (ofScalars E c).radius.toNNReal
    have hR₀eq : (R₀ : ℝ≥0∞) = (ofScalars E c).radius := ENNReal.coe_toNNReal htop
    rw [← hR₀eq, ← ENNReal.coe_pow, ENNReal.coe_lt_coe] at ht
    have hR₀ : 0 < R₀ := pos_iff_ne_zero.mpr fun h ↦ by simp [h, zero_pow hd] at ht
    have : (𝓝[<] R₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hR₀⟩
    have htend : Filter.Tendsto (fun ρ : ℝ≥0 ↦ ρ ^ d) (𝓝[<] R₀) (𝓝 (R₀ ^ d)) :=
      ((continuous_pow d).tendsto R₀).mono_left nhdsWithin_le_nhds
    obtain ⟨ρ, hρt, hρlt⟩ :=
      ((htend.eventually (Ioi_mem_nhds ht)).and self_mem_nhdsWithin).exists
    have hρpos : 0 < ρ := pos_iff_ne_zero.mpr fun h ↦ by simp [h, zero_pow hd] at hρt
    exact (ENNReal.coe_le_coe.mpr (le_of_lt hρt)).trans
      (hstep hρpos (by rwa [← hR₀eq, ENNReal.coe_lt_coe]))

/-- Composing two scalar formal multilinear series gives the scalar series whose coefficients are
obtained by summing over compositions. This remains valid for noncommutative target algebras. -/
theorem ofScalars_comp_ofScalars {𝕜 E : Type*} [Field 𝕜] [Ring E] [Algebra 𝕜 E]
    [TopologicalSpace E] [IsTopologicalRing E] (c d : ℕ → 𝕜) :
    (ofScalars E c).comp (ofScalars E d) =
      ofScalars E fun n ↦ ∑ p : Composition n, c p.length * ∏ i, d (p.blocksFun i) := by
  have prod_ofFn_smul {m : ℕ} (a : Fin m → 𝕜) (b : Fin m → E) :
      (List.ofFn fun i ↦ a i • b i).prod = (∏ i, a i) • (List.ofFn b).prod := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, Fin.prod_univ_succ]
      simp only [List.prod_cons, ih]
      exact smul_mul_smul_comm _ _ _ _
  ext n v
  simp only [FormalMultilinearSeries.comp, ofScalars]
  rw [sum_apply, _root_.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hprod :
      (List.ofFn fun i : Fin p.length ↦ (ofScalars E d).applyComposition p v i).prod =
        (∏ i, d (p.blocksFun i)) • (List.ofFn v).prod := by
    simp only [applyComposition, ofScalars, _root_.smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    rw [prod_ofFn_smul]
    congr 1
    have hblocks :
        List.ofFn (fun i : Fin p.length ↦ (List.ofFn (v ∘ p.embedding i)).prod) =
          ((List.ofFn v).splitWrtComposition p).map List.prod := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_splitWrtComposition]
      refine congrArg List.prod (List.ext_getElem ?_ fun j hj₁ hj₂ ↦ by
        simpa using congrArg v (Fin.ext (p.coe_embedding _ _)))
      simpa [p.sizeUpTo_le] using
        (Nat.sub_eq_of_eq_add' (p.sizeUpTo_succ' ⟨i, by simpa using hi₁⟩)).symm
    rw [hblocks, ← List.prod_flatten, List.splitWrtComposition,
      List.flatten_splitWrtCompositionAux (by simp)]
  simp only [compAlongComposition_apply, ofScalars, _root_.smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  rw [hprod, smul_smul]

/-- Each term of the derivative series of a scalar power series in a normed algebra is the
scalar coefficient times the derivative of the corresponding power. The algebra need not be
commutative or complete. -/
theorem derivSeries_ofScalars_apply {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] (a : ℕ → 𝕜) (x : A) (n : ℕ) :
    (ofScalars A a).derivSeries n (fun _ ↦ x) =
      a (n + 1) • fderiv 𝕜 (fun y : A ↦ y ^ (n + 1)) x := by
  have h := (HasFDerivAt.multilinear_comp (f := ofScalars A a (1 + n))
    (fun _ ↦ hasFDerivAt_id x))
  have hf := (differentiableAt_pow (n + 1) (x := x) (𝕜 := 𝕜)).hasFDerivAt.const_smul (a (n + 1))
  have heq : (fun y : A ↦ ofScalars A a (1 + n) (fun _ ↦ y)) =
      (fun y : A ↦ a (n + 1) • y ^ (n + 1)) := by
    funext y
    simp only [ofScalars_apply_eq, Nat.add_comm]
  simp only [id_eq] at h
  rw [heq] at h
  rw [← h.unique hf]
  ext v
  -- The change-of-origin subsets omit one position, the index in `multilinear_comp`.
  simp only [derivSeries, ContinuousLinearMap.compFormalMultilinearSeries_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    changeOriginSeries, _root_.sum_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_coe]
  rw [continuousMultilinearCurryFin1_apply, _root_.sum_apply, Fin.snoc_zero]
  simp_rw [changeOriginSeriesTerm_apply]
  rw [TauCeti.sum_piecewise_eq_sum_update_of_card_eq_succ (by rw [Fintype.card_fin]; omega)]
  simp

/-- Evaluating a term of the change-of-origin series of a scalar series at two constant vectors
produces the corresponding binomial coefficient. -/
theorem changeOriginSeries_ofScalars_apply {𝕂 R : Type*} [NontriviallyNormedField 𝕂]
    [NormedCommRing R] [NormedAlgebra 𝕂 R] (c : ℕ → 𝕂) (x y : R) (n l : ℕ) :
    (((ofScalars R c).changeOriginSeries n l) (fun _ ↦ x)) (fun _ ↦ y) =
      Nat.choose (n + l) l • (c (n + l) • (x ^ l * y ^ n)) := by
  -- The change-of-origin API exposes this coefficient through its defining finite sum. After
  -- unfolding it, each summand places `x` at the `l` indices of its finset and `y` elsewhere.
  rw [changeOriginSeries]
  simp only [_root_.sum_apply]
  simp_rw [changeOriginSeriesTerm_apply]
  have hx (s : {s : Finset (Fin (n + l)) // s.card = l}) :
      ofScalars R c (n + l) (s.val.piecewise (fun _ ↦ x) (fun _ ↦ y)) =
        c (n + l) • (x ^ l * y ^ n) := by
    simp only [ofScalars, _root_.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      List.prod_ofFn, Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const,
      Finset.card_univ_sdiff, Fintype.card_fin, s.property, Nat.add_sub_cancel]
  simp_rw [hx]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin]

/-- Inside the ball of convergence of a scalar series, the binomially weighted coefficient
series sums to the corresponding coefficient after changing the origin to `y`. -/
theorem _root_.TauCeti.hasSum_choose_mul_mul_pow_changeOrigin_ofScalars
    {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂] {c : ℕ → 𝕂} {y : 𝕂}
    (hy : ‖y‖ₑ < (ofScalars 𝕂 c).radius) (k : ℕ) :
    HasSum (fun n ↦ (n.choose k : 𝕂) * c n * y ^ (n - k))
      ((ofScalars 𝕂 c).changeOrigin y k fun _ ↦ 1) := by
  have hsum := hasSum_apply
    (((ofScalars 𝕂 c).hasFPowerSeriesOnBall_changeOrigin k (pos_of_gt hy)).hasSum
      (mem_eball_zero_iff.mpr hy)) fun _ ↦ (1 : 𝕂)
  rw [zero_add] at hsum
  -- Reindex along `l ↦ l + k`; the binomial coefficient vanishes at indices below `k`.
  refine ((add_left_injective k).hasSum_iff fun n hn ↦ ?_).mp (hsum.congr_fun fun l ↦ ?_)
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp fun h ↦ hn ⟨n - k, Nat.sub_add_cancel h⟩)]
  · simp only [Function.comp_apply, changeOriginSeries_ofScalars_apply,
      Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, one_pow, mul_one]
    rw [add_comm l k, Nat.choose_symm_add]
    ring

/-- Inside its ball of convergence, the termwise differentiated series of a scalar power series
converges to its iterated derivative. -/
theorem _root_.HasFPowerSeriesOnBall.hasSum_iteratedDeriv_descFactorial_mul_pow
    {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂]
    {f : 𝕂 → 𝕂} {c : ℕ → 𝕂} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars 𝕂 c) 0 r) {y : 𝕂} (hy : ‖y‖ₑ < r) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k.descFactorial n : 𝕂) * c k * y ^ (k - n)) (iteratedDeriv n f y) := by
  set p := ofScalars 𝕂 c
  -- the `n`-th derivative at `y` is `n!` times the `n`-th coefficient of the series recentred
  -- at `y`, and that coefficient is the sum of the change-of-origin series
  have hderiv : iteratedDeriv n f y = (n.factorial : 𝕂) * p.changeOrigin y n fun _ ↦ 1 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa only [zero_add, nsmul_eq_mul] using ((hf.changeOrigin hy).factorial_smul 1 n).symm
  have hsum := TauCeti.hasSum_choose_mul_mul_pow_changeOrigin_ofScalars
    (hy.trans_le hf.r_le) n
  rw [hderiv]
  refine (hsum.mul_left (n.factorial : 𝕂)).congr_fun fun k ↦ ?_
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

/-- Inside its ball of convergence, the iterated derivatives of a scalar power series are
given by the termwise differentiated series. -/
theorem _root_.HasFPowerSeriesOnBall.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂]
    {f : 𝕂 → 𝕂} {c : ℕ → 𝕂} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars 𝕂 c) 0 r) {y : 𝕂} (hy : ‖y‖ₑ < r) (n : ℕ) :
    iteratedDeriv n f y = ∑' k : ℕ, (k.descFactorial n : 𝕂) * c k * y ^ (k - n) :=
  (hf.hasSum_iteratedDeriv_descFactorial_mul_pow hy n).tsum_eq.symm

/-- The iterated derivatives at zero of the sum of a scalar formal multilinear series over a
complete nontrivially normed field recover its coefficients, up to the factorial normalization. -/
theorem iteratedDeriv_ofScalarsSum_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (c : ℕ → 𝕜) (hc : 0 < (ofScalars 𝕜 c).radius) (n : ℕ) :
    iteratedDeriv n (ofScalarsSum (E := 𝕜) c) 0 = n.factorial * c n := by
  have h := ((ofScalars 𝕜 c).hasFPowerSeriesOnBall hc).iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := 0) (by simpa using hc) n
  rw [ofScalarsSum, h, tsum_eq_single n fun k hk ↦ ?_]
  · simp [Nat.descFactorial_self]
  · rcases hk.lt_or_gt with hk | hk
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hk]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hk)]

/-- **Termwise differentiation of a scalar power series.** If `f` is the sum of the scalar power
series `∑ c n * (z - x) ^ n` on the ball of radius `r` about `x`, then `deriv f` is the sum on
the same ball of the termwise differentiated series `∑ (n + 1) * c (n + 1) * (z - x) ^ n`. -/
theorem _root_.HasFPowerSeriesOnBall.deriv_ofScalars {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    [CompleteSpace 𝕂] {f : 𝕂 → 𝕂} {c : ℕ → 𝕂} {x : 𝕂} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars 𝕂 c) x r) :
    HasFPowerSeriesOnBall (deriv f) (ofScalars 𝕂 fun n ↦ (n + 1) * c (n + 1)) x r := by
  have h := (ContinuousLinearMap.apply 𝕂 𝕂 (1 : 𝕂)).comp_hasFPowerSeriesOnBall hf.fderiv
  convert h using 1
  · ext y
    exact fderiv_apply_one_eq_deriv.symm
  · -- both series are scalar, so it suffices to compare their coefficients
    ext n : 1
    ext
    rw [apply_eq_prod_smul_coeff, coeff_ofScalars, apply_eq_prod_smul_coeff]
    congr 1
    have h1 := derivSeries_coeff_one (ofScalars 𝕂 c) n
    rw [coeff_ofScalars, nsmul_eq_mul, Nat.cast_succ] at h1
    rw [← h1, coeff, coeff, ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply]

/-- If `f` is the sum of the scalar power series `∑ c n * z ^ n` on the ball of radius `r` about
`0`, then for `y` in that ball, `f y = ∑ c n * y ^ n`. -/
theorem _root_.HasFPowerSeriesOnBall.hasSum_ofScalars {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    {f : 𝕂 → 𝕂} {c : ℕ → 𝕂} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f (ofScalars 𝕂 c) 0 r)
    {y : 𝕂} (hy : ‖y‖ₑ < r) : HasSum (fun n : ℕ ↦ c n * y ^ n) (f y) := by
  simpa [ofScalars_apply_eq, mul_comm] using hf.hasSum (mem_eball_zero_iff.mpr hy)

/-- **The Euler operator on a scalar power series.** If `f` is the sum of the scalar power series
`∑ c n * z ^ n` on the ball of radius `r` about `0`, then for `y` in that ball,
`y * f' y = ∑ n * c n * y ^ n`. -/
theorem _root_.HasFPowerSeriesOnBall.hasSum_mul_deriv_ofScalars {𝕂 : Type*}
    [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂] {f : 𝕂 → 𝕂} {c : ℕ → 𝕂} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars 𝕂 c) 0 r) {y : 𝕂} (hy : ‖y‖ₑ < r) :
    HasSum (fun n : ℕ ↦ n * c n * y ^ n) (y * deriv f y) := by
  have h := (hf.deriv_ofScalars.hasSum (mem_eball_zero_iff.mpr hy)).mul_left y
  rw [zero_add] at h
  -- the term of index `0` vanishes, and the remaining terms are those of `h` shifted by one
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa [ofScalars_apply_eq, pow_succ, mul_comm, mul_left_comm, mul_assoc] using h

/-- **The second Euler operator on a scalar power series.** If `f` is the sum of the scalar power
series `∑ c n * z ^ n` on the ball of radius `r` about `0`, then for `y` in that ball,
`y ^ 2 * f'' y = ∑ n * (n - 1) * c n * y ^ n`. -/
theorem _root_.HasFPowerSeriesOnBall.hasSum_sq_mul_deriv_deriv_ofScalars {𝕂 : Type*}
    [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂] {f : 𝕂 → 𝕂} {c : ℕ → 𝕂} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars 𝕂 c) 0 r) {y : 𝕂} (hy : ‖y‖ₑ < r) :
    HasSum (fun n : ℕ ↦ n * (n - 1) * c n * y ^ n) (y ^ 2 * deriv (deriv f) y) := by
  have h := (hf.deriv_ofScalars.deriv_ofScalars.hasSum (mem_eball_zero_iff.mpr hy)).mul_left
    (y ^ 2)
  -- the terms of index `0` and `1` vanish, and the others are those of `h` shifted by two
  refine (hasSum_nat_add_iff' 2).mp ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_mul,
    sub_self, mul_zero, zero_add, sub_zero]
  convert h using 1
  · ext n
    simp only [ofScalars_apply_eq, smul_eq_mul]
    push_cast
    ring
  · simp

/-- Inside the disc of convergence of a scalar series `∑ c n * z ^ n`, the series converges
absolutely. -/
theorem summable_norm_mul_pow_of_lt_radius {𝕂 : Type*} [NontriviallyNormedField 𝕂] (c : ℕ → 𝕂)
    {y : 𝕂} (hy : ‖y‖ₑ < (ofScalars 𝕂 c).radius) : Summable fun n : ℕ ↦ ‖c n * y ^ n‖ := by
  refine ((ofScalars 𝕂 c).summable_norm_mul_pow hy).congr fun n ↦ ?_
  rw [ofScalars_norm, coe_nnNorm, norm_mul, norm_pow]

/-- Below the radius of convergence of a scalar series `∑ c n * z ^ n`, its absolute moments
`∑ n ^ k * ‖c n‖ * r ^ n` of every natural order `k` converge. -/
theorem summable_pow_mul_norm_mul_pow_of_lt_radius {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    (c : ℕ → 𝕂) (k : ℕ) {r : ℝ≥0} (hr : (r : ℝ≥0∞) < (ofScalars 𝕂 c).radius) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * ‖c n‖ * (r : ℝ) ^ n := by
  obtain ⟨a, ha, C, -, hC⟩ := (ofScalars 𝕂 c).norm_mul_pow_le_mul_pow_of_lt_radius hr
  -- compare with `C ∑ n ^ k * aⁿ` for the geometric ratio `a < 1` given by the radius
  refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one k (r := a)
      (by rw [Real.norm_of_nonneg ha.1.le]; exact ha.2)).mul_left C)
  have hn := hC n
  rw [ofScalars_norm] at hn
  calc (n : ℝ) ^ k * ‖c n‖ * (r : ℝ) ^ n = n ^ k * (‖c n‖ * (r : ℝ) ^ n) := mul_assoc _ _ _
    _ ≤ n ^ k * (C * a ^ n) := by gcongr
    _ = C * (n ^ k * a ^ n) := by ring

/-- Inside the disc of convergence of a scalar series `∑ c n * z ^ n`, the series
`∑ n * c n * y ^ n` of the Euler operator converges absolutely. -/
theorem summable_norm_natCast_mul_ofScalars {𝕂 : Type*} [NontriviallyNormedField 𝕂] (c : ℕ → 𝕂)
    {y : 𝕂} (hy : ‖y‖ₑ < (ofScalars 𝕂 c).radius) :
    Summable fun n : ℕ ↦ ‖(n : 𝕂) * c n * y ^ n‖ := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_pow_mul_norm_mul_pow_of_lt_radius c 1 (r := ‖y‖₊) hy)
  rw [norm_mul, norm_mul, norm_pow, pow_one, coe_nnNorm]
  gcongr
  exact (Nat.norm_cast_le n).trans_eq (by rw [norm_one, mul_one])

/-- Below the radius of convergence of the scalar series `∑ₖ aₖ zᵏ`, the series
`∑ₖ (k + 1) ‖aₖ₊₁‖ rᵏ` of the termwise derivative converges. -/
theorem summable_succ_mul_norm_mul_pow_of_lt_radius {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a : ℕ → 𝕜) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ * (r : ℝ) ^ k := by
  have hr' : (r : ℝ≥0∞) < (ofScalars 𝕜 fun k ↦ a (k + 1)).radius :=
    hr.trans_le (by simpa using radius_pow_le_radius_ofScalars_comp_mul_add (E := 𝕜) a 1 1)
  refine ((summable_pow_mul_norm_mul_pow_of_lt_radius _ 1 hr').add
    (summable_pow_mul_norm_mul_pow_of_lt_radius _ 0 hr')).congr fun k ↦ ?_
  push_cast
  ring

/-- Below the radius of convergence of the scalar series `∑ₖ aₖ zᵏ`, the majorant series
`∑ₙ n ‖aₙ‖ rⁿ⁻¹` of the termwise derivative, indexed from `n = 0`, converges. -/
theorem summable_natCast_mul_norm_mul_pow_pred {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a : ℕ → 𝕜) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    Summable fun n : ℕ ↦ (n : ℝ) * ‖a n‖ * (r : ℝ) ^ (n - 1) := by
  refine (summable_nat_add_iff 1).mp ?_
  simpa only [add_tsub_cancel_right] using summable_succ_mul_norm_mul_pow_of_lt_radius a hr

/-- **Substituting `z ^ m` into a scalar power series.** Let `A` be a normed algebra over `𝕂`.
If `f` is the sum of the scalar power series `∑ c k • z ^ k` on the ball of radius `r ≤ 1` about
`0` in `A`, then for `0 < m` the function `z ↦ f (z ^ m)` is the sum on the same ball of the
scalar power series with coefficient `c k` at the exponent `m * k`, and coefficient `0` at the
exponents not divisible by `m`. -/
theorem _root_.HasFPowerSeriesOnBall.comp_pow_ofScalars {𝕂 A : Type*} [NontriviallyNormedField 𝕂]
    [NormedRing A] [NormedAlgebra 𝕂 A] {f : A → A} {c : ℕ → 𝕂} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars A c) 0 r) (hr : r ≤ 1) {m : ℕ} (hm : 0 < m) :
    HasFPowerSeriesOnBall (fun z ↦ f (z ^ m))
      (ofScalars A fun n ↦ if m ∣ n then c (n / m) else 0) 0 r := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_, hf.r_pos, fun {y} hy ↦ ?_⟩
  · -- the expanded series is dominated termwise by the original one, as `ρ < r ≤ 1`
    obtain ⟨C, -, hC⟩ := (ofScalars A c).norm_mul_pow_le_of_lt_radius (hρ.trans_le hf.r_le)
    have hρ1 : (ρ : ℝ) ≤ 1 := by exact_mod_cast (hρ.trans_le hr).le
    refine le_radius_of_bound _ C fun n ↦ ?_
    rw [ofScalars_norm_eq_mul]
    split_ifs with hn
    · obtain ⟨k, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left _ hm]
      have hmk := ContinuousMultilinearMap.norm_mkPiAlgebraFin_antitone 𝕂 A
        (Nat.le_mul_of_pos_left k hm)
      calc ‖c k‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin 𝕂 (m * k) A‖ * (ρ : ℝ) ^ (m * k)
          ≤ ‖c k‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin 𝕂 k A‖ * (ρ : ℝ) ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmk (norm_nonneg _))
              (pow_le_pow_of_le_one ρ.val_nonneg hρ1 (Nat.le_mul_of_pos_left k hm))
              (by positivity)
              (mul_nonneg (norm_nonneg _) (ContinuousMultilinearMap.opNorm_nonneg _))
        _ = ‖ofScalars A c k‖ * (ρ : ℝ) ^ k := by rw [ofScalars_norm_eq_mul]
        _ ≤ C := hC k
    · simpa using (mul_nonneg (norm_nonneg _) (pow_nonneg ρ.val_nonneg 0)).trans (hC 0)
  · -- the series of `f` at `y ^ m`, reindexed along the multiples of `m`
    have hy1 : ‖y‖ₑ ≤ 1 := (mem_eball_zero_iff.mp hy).le.trans hr
    have hym : y ^ m ∈ Metric.eball (0 : A) r := by
      rw [mem_eball_zero_iff]
      calc ‖y ^ m‖ₑ ≤ ‖y‖ₑ ^ m := by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg y)]
            exact ENNReal.ofReal_le_ofReal (norm_pow_le' y hm)
        _ ≤ ‖y‖ₑ := pow_le_of_le_one zero_le hy1 hm.ne'
        _ < r := mem_eball_zero_iff.mp hy
    have hs := hf.hasSum hym
    simp only [ofScalars_apply_eq, zero_add] at hs ⊢
    refine ((TauCeti.hasSum_ite_dvd_iff hm.ne' (fun n ↦ c (n / m) • y ^ n) _).mp
      (hs.congr_fun fun k ↦ ?_)).congr_fun fun n ↦ ?_
    · simp [Nat.mul_div_cancel_left _ hm, ← pow_mul]
    · simp only [ite_smul, zero_smul]

open scoped Topology in
open Filter in
/-- If the terms of a scalar power series converge at `z`, then `‖z‖ₑ` is at most the radius
of convergence. -/
theorem _root_.Filter.Tendsto.le_radius_ofScalars {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {c : ℕ → 𝕜} {z l : 𝕜}
    (h : Tendsto (fun n ↦ c n * z ^ n) atTop (𝓝 l)) : ‖z‖ₑ ≤ (ofScalars 𝕜 c).radius := by
  have h' : Tendsto (fun n ↦ z ^ n • c n) atTop (𝓝 l) := by
    simpa only [smul_eq_mul, mul_comm] using h
  simpa only [TauCeti.mkPiRingSeries_eq_ofScalars] using
    TauCeti.le_radius_mkPiRingSeries_of_tendsto h'

/-- **Convergence at a point bounds the radius below.** If the scalar series converges at `z`,
then `‖z‖₊` is at most the radius of convergence. -/
theorem le_radius_ofScalars_of_summable_at {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {c : ℕ → 𝕜} {z : 𝕜} (h : Summable fun n ↦ c n * z ^ n) :
    (‖z‖₊ : ℝ≥0∞) ≤ (ofScalars 𝕜 c).radius :=
  h.tendsto_atTop_zero.le_radius_ofScalars

/-- **Convergence on a punctured disk bounds the radius.** Over a densely normed field, a scalar
series that converges at every nonzero point of a disk about the origin has radius of convergence
at least the radius of that disk. -/
theorem le_radius_ofScalars_of_summable {𝕜 : Type*} [DenselyNormedField 𝕜] (a : ℕ → 𝕜)
    {r : ℝ≥0∞} (h : ∀ z : 𝕜, z ≠ 0 → ‖z‖ₑ < r → Summable fun n : ℕ ↦ a n * z ^ n) :
    r ≤ (ofScalars 𝕜 a).radius := by
  rw [← TauCeti.mkPiRingSeries_eq_ofScalars]
  exact TauCeti.le_radius_mkPiRingSeries_of_summable a fun z hz0 hz ↦ by
    simpa only [smul_eq_mul, mul_comm] using h z hz0 hz

/-- **Zero-freeness of the analytic sum forces the disk into the disk of convergence.** Over a
densely normed field, if the sum of a scalar series, which is `0` where the series does not
converge, has no zero in a disk about the origin, then that disk lies in the disk of convergence. -/
theorem le_radius_ofScalars_of_ofScalarsSum_ne_zero {𝕜 : Type*} [DenselyNormedField 𝕜]
    (a : ℕ → 𝕜) {r : ℝ≥0∞} (hne : ∀ z : 𝕜, ‖z‖ₑ < r → ofScalarsSum (E := 𝕜) a z ≠ 0) :
    r ≤ (ofScalars 𝕜 a).radius := by
  refine le_radius_ofScalars_of_summable a fun z _ hz ↦ ?_
  by_contra h
  refine hne z hz ?_
  simpa only [ofScalarsSum_eq_tsum, smul_eq_mul] using tsum_eq_zero_of_not_summable h

/-- A scalar power series with bounded coefficients has radius of convergence at least `1`. -/
theorem one_le_ofScalars_radius_of_bound {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing E] [NormedAlgebra 𝕜 E] {c : ℕ → 𝕜} (C : ℝ) (h : ∀ n, ‖c n‖ ≤ C) :
    1 ≤ (ofScalars E c).radius :=
  (ofScalars E c).le_radius_of_bound (C * max 1 ‖(1 : E)‖) (r := 1) fun n ↦ by
    simpa only [ofScalars_norm_eq_mul, NNReal.coe_one, one_pow, mul_one] using
      mul_le_mul (h n) ContinuousMultilinearMap.norm_mkPiAlgebraFin_le
        (ContinuousMultilinearMap.opNorm_nonneg _) ((norm_nonneg (c 0)).trans (h 0))

open Filter in
/-- The scalar series with factorial coefficients has radius of convergence `0` in every normed
algebra with `‖1‖ = 1` over the real or complex numbers. -/
@[simp]
theorem ofScalars_factorial_radius_eq_zero (𝕂 A : Type*) [RCLike 𝕂] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕂 A] :
    (ofScalars A fun n ↦ (n.factorial : 𝕂)).radius = 0 := by
  refine ofScalars_radius_eq_zero_of_tendsto _ _ ?_
  refine (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [RCLike.norm_natCast, RCLike.norm_natCast, Nat.succ_eq_add_one, Nat.factorial_succ,
    Nat.cast_mul, mul_div_cancel_right₀ _ hn, Function.comp_apply]

open scoped Topology in
/-- **Uniqueness of scalar power series coefficients.** Two scalar power series with positive
radii of convergence whose sums agree near `0` have the same coefficients. -/
theorem ofScalars_coeff_eq_of_sum_eventuallyEq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {c c' : ℕ → 𝕜} (hc : 0 < (ofScalars 𝕜 c).radius)
    (hc' : 0 < (ofScalars 𝕜 c').radius) (h : (ofScalars 𝕜 c).sum =ᶠ[𝓝 0] (ofScalars 𝕜 c').sum) :
    c = c' :=
  ofScalars_series_injective 𝕜 𝕜 <|
    HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      ((ofScalars 𝕜 c).hasFPowerSeriesOnBall hc).hasFPowerSeriesAt
      ((ofScalars 𝕜 c').hasFPowerSeriesOnBall hc').hasFPowerSeriesAt h

open scoped Topology in
/-- Over any nontrivially normed field, a scalar power series that is summable on a punctured
neighbourhood of `0` has `ofScalars 𝕜 c` as its formal power series at `0`. -/
theorem _root_.TauCeti.hasFPowerSeriesAt_tsum_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {c : ℕ → 𝕜} (hc : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), Summable fun n ↦ c n * z ^ n) :
    HasFPowerSeriesAt (fun z ↦ ∑' n, c n * z ^ n) (ofScalars 𝕜 c) 0 := by
  refine hasFPowerSeriesAt_iff.mpr ?_
  rw [← nhdsNE_sup_pure, Filter.eventually_sup]
  refine ⟨hc.mono fun z hz ↦ ?_, ?_⟩
  · simpa only [coeff_ofScalars, zero_add, smul_eq_mul, mul_comm] using hz.hasSum
  · simpa only [Filter.eventually_pure, coeff_ofScalars, zero_add, smul_eq_mul, mul_comm] using
      (hasSum_single (f := fun n : ℕ ↦ c n * (0 : 𝕜) ^ n) 0
        fun n hn ↦ by simp [hn]).summable.hasSum

open scoped Topology in
/-- Over any nontrivially normed field, a scalar power series that is summable on a punctured
neighbourhood of `0` is absolutely summable near `0`. -/
theorem _root_.TauCeti.eventually_summable_norm_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {c : ℕ → 𝕜} (hc : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), Summable fun n ↦ c n * z ^ n) :
    ∀ᶠ z in 𝓝 (0 : 𝕜), Summable fun n ↦ ‖c n * z ^ n‖ :=
  Filter.mem_of_superset
    (Metric.eball_mem_nhds 0 (TauCeti.hasFPowerSeriesAt_tsum_mul_pow hc).radius_pos) fun _ hz ↦
      summable_norm_mul_pow_of_lt_radius c (mem_eball_zero_iff.1 hz)

open scoped Topology in
/-- Over any nontrivially normed field, if a scalar power series is summable on a punctured
neighbourhood of `0`, then the sum of the norms of its terms at `z` tends to `‖c 0‖` as `z → 0`. -/
theorem _root_.TauCeti.tendsto_tsum_norm_mul_pow_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {c : ℕ → 𝕜} (hc : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), Summable fun n ↦ c n * z ^ n) :
    Filter.Tendsto (fun z : 𝕜 ↦ ∑' n, ‖c n * z ^ n‖) (𝓝 0) (𝓝 ‖c 0‖) := by
  obtain ⟨z, hz, hz0⟩ := (((TauCeti.eventually_summable_norm_mul_pow hc).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : 𝕜)}ᶜ))).exists
  -- the real series `∑ ‖c n‖ x ^ n` converges for `|x| < ‖z‖`
  have hreal : ∀ᶠ x : ℝ in 𝓝[≠] 0, Summable fun n ↦ ‖c n‖ * x ^ n := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (norm_pos_iff.2 hz0))]
      with x hx
    refine .of_norm_bounded hz fun n ↦ ?_
    simp only [norm_mul, norm_pow, norm_norm]
    gcongr
    exact (mem_ball_zero_iff.1 hx).le
  have h := (TauCeti.hasFPowerSeriesAt_tsum_mul_pow hreal).continuousAt.tendsto.comp
    (tendsto_norm_zero (E := 𝕜))
  rw [tsum_eq_single 0 fun n hn ↦ by simp [hn], pow_zero, mul_one] at h
  simpa only [Function.comp_def, norm_mul, norm_pow] using h

open scoped Topology in
/-- **Coefficient uniqueness from a common punctured sum.** Over any nontrivially normed field,
two scalar power series that both sum to the same function on a punctured neighbourhood of `0`
have the same coefficients. -/
theorem ofScalars_coeff_eq_of_hasSum_nhdsNE {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {a b : ℕ → 𝕜} {f : 𝕜 → 𝕜}
    (ha : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), HasSum (fun n ↦ a n * z ^ n) (f z))
    (hb : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), HasSum (fun n ↦ b n * z ^ n) (f z)) :
    a = b := by
  have hp := TauCeti.hasFPowerSeriesAt_tsum_mul_pow (ha.mono fun _ h ↦ h.summable)
  have hq := TauCeti.hasFPowerSeriesAt_tsum_mul_pow (hb.mono fun _ h ↦ h.summable)
  have heq_ne : (fun z ↦ ∑' n, a n * z ^ n) =ᶠ[𝓝[≠] 0] fun z ↦ ∑' n, b n * z ^ n := by
    filter_upwards [ha, hb] with y hya hyb
    exact hya.tsum_eq.trans hyb.tsum_eq.symm
  exact ofScalars_series_injective 𝕜 𝕜 <| hp.eq_formalMultilinearSeries_of_eventually hq <|
    (hp.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hq.continuousAt).mp heq_ne

end FormalMultilinearSeries

namespace TauCeti

open scoped NNReal Ring

/-- Over a densely normed field, a series in powers of `z - z₀` that converges on the punctured
disc `0 < ‖z - z₀‖ < r` has radius of convergence at least `r`. -/
theorem le_radius_ofScalars_of_summable_sub {𝕜 : Type*} [DenselyNormedField 𝕜] {z₀ : 𝕜} {r : ℝ}
    (a : ℕ → 𝕜)
    (h : ∀ z, 0 < ‖z - z₀‖ → ‖z - z₀‖ < r → Summable fun n : ℕ ↦ a n * (z - z₀) ^ n) :
    ENNReal.ofReal r ≤ (FormalMultilinearSeries.ofScalars 𝕜 a).radius :=
  FormalMultilinearSeries.le_radius_ofScalars_of_summable a fun z hz0 hz ↦ by
    simpa using h (z + z₀) (by simpa using hz0) (by simpa using eNorm_lt_ofReal_iff.1 hz)

/-- Over a densely normed field, a scalar power series that converges on the open disc of radius
`R` about the origin converges absolutely at every point of that disc. -/
theorem summable_norm_mul_pow_of_summable {𝕜 : Type*} [DenselyNormedField 𝕜] {α : ℕ → 𝕜}
    {R : ℝ} (h : ∀ ξ ∈ Metric.ball (0 : 𝕜) R, Summable fun n ↦ α n * ξ ^ n)
    {ξ : 𝕜} (hξ : ξ ∈ Metric.ball (0 : 𝕜) R) : Summable fun n ↦ ‖α n‖ * ‖ξ‖ ^ n := by
  -- the disc lies in the disc of convergence
  have hR : ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars 𝕜 α).radius :=
    FormalMultilinearSeries.le_radius_ofScalars_of_summable α fun z _ hz ↦
      h z (mem_ball_zero_iff.2 (eNorm_lt_ofReal_iff.1 hz))
  simpa only [norm_mul, norm_pow] using
    FormalMultilinearSeries.summable_norm_mul_pow_of_lt_radius α
      ((eNorm_lt_ofReal_iff.2 (mem_ball_zero_iff.1 hξ)).trans_le hR)

open FormalMultilinearSeries in
/-- Over a densely normed field, a function that is the sum of a series in powers of `z` on a disc
of positive radius about the origin has the scalar series of the coefficients as its power series on
that disc. -/
theorem hasFPowerSeriesOnBall_of_hasSum_mul_pow {𝕜 : Type*} [DenselyNormedField 𝕜]
    {c : ℕ → 𝕜} {G : 𝕜 → 𝕜} {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hG : ∀ z ∈ Metric.eball (0 : 𝕜) ρ, HasSum (fun n ↦ c n * z ^ n) (G z)) :
    HasFPowerSeriesOnBall G (ofScalars 𝕜 c) 0 ρ := by
  rw [← mkPiRingSeries_eq_ofScalars]
  exact hasFPowerSeriesOnBall_mkPiRingSeries_of_hasSum hρ fun z hz ↦ by
    simpa only [smul_eq_mul, mul_comm, zero_add] using hG z hz

open scoped Topology in
open Filter in
/-- Over a normed field, a scalar series summable on a punctured disc is continuous
at zero. -/
theorem continuousAt_tsum_mul_pow_zero {𝕜 : Type*} [NormedField 𝕜]
    {r : ℝ} (hr : 0 < r) (c : ℕ → 𝕜)
    (hc : ∀ q : 𝕜, 0 < ‖q‖ → ‖q‖ < r → Summable (fun n ↦ c n * q ^ n)) :
    ContinuousAt (fun q : 𝕜 ↦ ∑' n, c n * q ^ n) 0 := by
  by_cases hn : ∃ q : 𝕜, 1 < ‖q‖
  · let : NontriviallyNormedField 𝕜 := { ‹NormedField 𝕜› with non_trivial := hn }
    refine (hasFPowerSeriesAt_tsum_mul_pow (c := c) ?_).continuousAt
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝕜) hr),
      self_mem_nhdsWithin] with z hz hz0
    exact hc z (norm_pos_iff.mpr hz0) (mem_ball_zero_iff.mp hz)
  · have hzero : ∀ z : 𝕜, ‖z‖ < 1 → z = 0 := by
      intro z hz
      by_contra hz0
      apply hn
      refine ⟨z⁻¹, ?_⟩
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz
    have heq : (fun z : 𝕜 ↦ ∑' n, c n * z ^ n) =ᶠ[𝓝 (0 : 𝕜)]
        fun _ ↦ ∑' n, c n * (0 : 𝕜) ^ n := by
      filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) zero_lt_one] with z hz
      have hz0 := hzero z (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
      rw [hz0]
    exact continuousAt_const.congr_of_eventuallyEq heq

section RealCoefficients

open FormalMultilinearSeries

/-- `‖aₙ‖ = |aₙ|` for the power series with real coefficients `aₙ`. -/
theorem norm_ofScalars_ofReal (a : ℕ → ℝ) (n : ℕ) :
    ‖ofScalars ℂ (fun n ↦ (a n : ℂ)) n‖ = |a n| := by
  rw [ofScalars_norm, Complex.norm_real, Real.norm_eq_abs]

/-- Weighting the norm of a real scalar-series coefficient by a nonnegative power gives
the absolute value of the corresponding real monomial. -/
theorem norm_ofScalars_ofReal_mul_pow (a : ℕ → ℝ) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    ‖ofScalars ℂ (fun n ↦ (a n : ℂ)) n‖ * (y.toNNReal : ℝ) ^ n = |a n * y ^ n| := by
  rw [norm_ofScalars_ofReal, Real.coe_toNNReal _ hy, abs_mul, abs_pow, abs_of_nonneg hy]

/-- A real power series with nonnegative coefficients and a nonzero constant term is positive at
every `x ≥ 0` where it converges. -/
theorem tsum_mul_pow_pos {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ha0 : a 0 ≠ 0) {x : ℝ} (hx : 0 ≤ x)
    (hs : Summable fun n ↦ a n * x ^ n) : 0 < ∑' n, a n * x ^ n :=
  hs.tsum_pos (fun n ↦ mul_nonneg (ha n) (pow_nonneg hx n)) 0
    (by simpa using (ha 0).lt_of_ne' ha0)

/-- If `∑ aₙ yⁿ` converges absolutely for a real `y`, then the radius of convergence of
`∑ aₙ zⁿ` is at least `y`. -/
theorem ofReal_le_radius_ofScalars_of_summable {a : ℕ → ℝ} {y : ℝ}
    (h : Summable fun n ↦ a n * y ^ n) :
    ENNReal.ofReal y ≤ (ofScalars ℂ fun n ↦ (a n : ℂ)).radius := by
  rcases le_or_gt y 0 with hy | hy
  · simp [ENNReal.ofReal_of_nonpos hy]
  · refine le_radius_of_summable _ (h.abs.congr fun n ↦ ?_)
    exact (norm_ofScalars_ofReal_mul_pow a hy.le n).symm

/-- For a real `x` inside the disc of convergence of `∑ aₙ zⁿ`, the series
`∑ₙ (n choose k) aₙ x^(n-k)` of the `k`-th Taylor coefficient at `x` converges. -/
theorem summable_choose_mul_mul_pow {a : ℕ → ℝ} {x : ℝ}
    (hxR : ENNReal.ofReal |x| < (ofScalars ℂ fun n ↦ (a n : ℂ)).radius) (k : ℕ) :
    Summable fun n ↦ (n.choose k : ℝ) * a n * x ^ (n - k) := by
  have hxn : ‖(x : ℂ)‖ₑ = ENNReal.ofReal |x| := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  have hf := (hasSum_choose_mul_mul_pow_changeOrigin_ofScalars
    (c := fun n ↦ (a n : ℂ)) (y := (x : ℂ)) (by rwa [hxn]) k).summable
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hf
  exact Complex.summable_ofReal.1 hf

/-- **Termwise differentiation on the real axis.** For a power series with real coefficients,
`r G′(r) = ∑ n aₙ rⁿ` at every real `r` in the disc of radius `ρ`. -/
theorem ofReal_mul_deriv_eq_tsum
    {a : ℕ → ℝ} {ρ : ℝ≥0∞} {G : ℂ → ℂ}
    (hG : ∀ z ∈ Metric.eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) {r : ℝ}
    (hz : (r : ℂ) ∈ Metric.eball (0 : ℂ) ρ) :
    (r : ℂ) * deriv G r = ((∑' n : ℕ, (n : ℝ) * a n * r ^ n : ℝ) : ℂ) := by
  have h := hasFPowerSeriesOnBall_of_hasSum_mul_pow
    (zero_le.trans_lt (mem_eball_zero_iff.mp hz)) hG
  rw [← (h.hasSum_mul_deriv_ofScalars (mem_eball_zero_iff.mp hz)).tsum_eq, Complex.ofReal_tsum]
  simp

end RealCoefficients

open FormalMultilinearSeries in
/-- Inside the ball of convergence of `∑ cₙ zⁿ` of radius `R`, the Taylor expansion at `y`
has coefficients `∑ₙ (n choose k) cₙ y^(n-k)` and represents the sum on the ball of radius
`R - ‖y‖` about `y`. -/
theorem hasFPowerSeriesOnBall_ofScalars_tsum_choose
    {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂] {c : ℕ → 𝕂} {y : 𝕂}
    (hy : ‖y‖ₑ < (ofScalars 𝕂 c).radius) :
    HasFPowerSeriesOnBall (fun z ↦ ∑' n, c n * z ^ n)
      (ofScalars 𝕂 fun k ↦ ∑' n, (n.choose k : 𝕂) * c n * y ^ (n - k)) y
      ((ofScalars 𝕂 c).radius - ‖y‖ₑ) := by
  set p := ofScalars 𝕂 c
  have h := (p.hasFPowerSeriesOnBall (pos_of_gt hy)).changeOrigin (y := y) hy
  rw [zero_add] at h
  convert h using 1
  · funext z
    simp only [FormalMultilinearSeries.sum, p, ofScalars_apply_eq, smul_eq_mul]
  rw [← ofScalars_coeff (p.changeOrigin y)]
  congr 1
  funext k
  exact (hasSum_choose_mul_mul_pow_changeOrigin_ofScalars hy k).tsum_eq

open FormalMultilinearSeries in
open scoped Topology in
/-- **Uniqueness of coefficients on a disc.** Two scalar power series that converge on the disc
`‖z‖ < r`, for some `r > 0`, to the same function have the same coefficients. -/
theorem eq_of_forall_norm_lt_hasSum_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {a b : ℕ → 𝕜} {f : 𝕜 → 𝕜} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z, ‖z‖ < r → HasSum (fun n ↦ a n * z ^ n) (f z))
    (hb : ∀ z, ‖z‖ < r → HasSum (fun n ↦ b n * z ^ n) (f z)) : a = b :=
  ofScalars_coeff_eq_of_hasSum_nhdsNE
    (Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr)) fun z hz ↦
      ha z (mem_ball_zero_iff.mp hz))
    (Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr)) fun z hz ↦
      hb z (mem_ball_zero_iff.mp hz))

/-- **Uniqueness of coefficients.** Two scalar power series that converge at every point of the
field to the same function have the same coefficients. Unlike
`FormalMultilinearSeries.ofScalars_coeff_eq_of_sum_eventuallyEq`, this needs no completeness of
the field. -/
theorem eq_of_forall_hasSum_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a b : ℕ → 𝕜}
    {f : 𝕜 → 𝕜} (ha : ∀ z, HasSum (fun n ↦ a n * z ^ n) (f z))
    (hb : ∀ z, HasSum (fun n ↦ b n * z ^ n) (f z)) : a = b :=
  eq_of_forall_norm_lt_hasSum_mul_pow one_pos (fun z _ ↦ ha z) fun z _ ↦ hb z

/-- The scalar multilinear series `∑ₙ C(n + k, k) xⁿ` in any normed `𝕜`-algebra `A` has radius of
convergence at least `1`. -/
theorem one_le_ofScalars_choose_radius (𝕜 A : Type*) [NontriviallyNormedField 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] (k : ℕ) :
    1 ≤ (FormalMultilinearSeries.ofScalars A fun n : ℕ ↦ ((n + k).choose k : 𝕜)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rw [ENNReal.coe_lt_one_iff] at hr
  apply FormalMultilinearSeries.le_radius_of_summable
  rw [← summable_nat_add_iff 1]
  have hmaj : Summable fun n : ℕ ↦ (((n + 1 + k).choose k : ℕ) : ℝ) * (r : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ (((m + k).choose k : ℕ) : ℝ) * (r : ℝ) ^ m) 1).2
      (summable_choose_mul_geometric_of_norm_lt_one k (by simpa using hr))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmaj
  gcongr
  refine (FormalMultilinearSeries.ofScalars_norm_le A _ (n + 1) (Nat.succ_pos n)).trans ?_
  simpa using Nat.norm_cast_le (α := 𝕜) ((n + 1 + k).choose k)

/-- In a normed `𝕜`-algebra `A` with summable geometric series, `(1 - x)⁻¹ʳ ^ (k + 1)` is
represented on the open unit ball by the scalar series `∑ₙ C(n + k, k) xⁿ`. -/
theorem hasFPowerSeriesOnBall_inverse_one_sub_pow (𝕜 A : Type*) [NontriviallyNormedField 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A] (k : ℕ) :
    HasFPowerSeriesOnBall (fun x : A ↦ (1 - x)⁻¹ʳ ^ (k + 1))
      (FormalMultilinearSeries.ofScalars A fun n : ℕ ↦ ((n + k).choose k : 𝕜)) 0 1 where
  r_le := one_le_ofScalars_choose_radius 𝕜 A k
  r_pos := zero_lt_one
  hasSum {y} hy := by
    simp only [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] at hy
    rw [zero_add]
    convert hasSum_choose_mul_geometric_of_norm_lt_one' k hy using 1
    ext n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- Multiplying a real sequence by the index `s` preserves weighted summability strictly inside
the radius `R`. -/
theorem summable_nat_mul_of_forall_lt {f : ℕ → ℝ} {R : ℝ}
    (hf : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun s : ℕ => f s * r ^ s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) :
    Summable fun s : ℕ => (s : ℝ) * f s * r ^ s := by
  have hR_pos : 0 < R := hr0.trans_lt hr
  have hrad : ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℝ f).radius := by
    refine FormalMultilinearSeries.le_radius_ofScalars_of_summable f fun z _ hz => ?_
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR_pos] at hz
    exact ((hf ‖z‖ (norm_nonneg z) hz).abs.congr fun s => by
      simp only [abs_mul, abs_pow, Real.norm_eq_abs, abs_abs]).of_abs
  have hnorm : ‖r‖ₑ < (FormalMultilinearSeries.ofScalars ℝ f).radius := by
    refine lt_of_lt_of_le ?_ hrad
    rwa [← ofReal_norm, Real.norm_of_nonneg hr0, ENNReal.ofReal_lt_ofReal_iff hR_pos]
  exact (FormalMultilinearSeries.summable_norm_natCast_mul_ofScalars f hnorm).of_norm

/-- Shifting a scalar power series `FormalMultilinearSeries.ofScalarsSum c` by `z₀` gives a
`HasFPowerSeriesOnBall` expansion around `z₀`, provided its convergence radius is positive. -/
theorem hasFPowerSeriesOnBall_ofScalarsSum_sub {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing E] [NormedAlgebra 𝕜 E] [CompleteSpace E] (c : ℕ → 𝕜) (z₀ : E)
    (hr : 0 < (FormalMultilinearSeries.ofScalars E c).radius) :
    HasFPowerSeriesOnBall (fun z : E ↦ FormalMultilinearSeries.ofScalarsSum c (z - z₀))
      (FormalMultilinearSeries.ofScalars E c) z₀
      (FormalMultilinearSeries.ofScalars E c).radius := by
  simpa only [FormalMultilinearSeries.ofScalarsSum, zero_add] using
    ((FormalMultilinearSeries.ofScalars E c).hasFPowerSeriesOnBall hr).comp_sub z₀

/-- Over a complete nontrivially normed field, the sum `∑ cₙ zⁿ` of a scalar series has that
series as power series on every disc about the origin of positive radius at most the radius of
convergence. -/
theorem hasFPowerSeriesOnBall_tsum_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (c : ℕ → 𝕜) {r : ℝ≥0∞} (hr : 0 < r)
    (hc : r ≤ (FormalMultilinearSeries.ofScalars 𝕜 c).radius) :
    HasFPowerSeriesOnBall (fun z ↦ ∑' n, c n * z ^ n)
      (FormalMultilinearSeries.ofScalars 𝕜 c) 0 r := by
  simpa [FormalMultilinearSeries.ofScalars_sum_eq] using
    (hasFPowerSeriesOnBall_ofScalarsSum_sub c (0 : 𝕜) (hr.trans_le hc)).mono hr hc

/-- In any normed algebra over a nontrivially normed field, dividing the coefficients of a scalar
series by their index does not decrease the radius of convergence. -/
theorem radius_le_radius_ofScalars_div_natCast {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing E] [NormedAlgebra 𝕜 E] (c : ℕ → 𝕜) :
    (FormalMultilinearSeries.ofScalars E c).radius ≤
      (FormalMultilinearSeries.ofScalars E fun n ↦ c n / n).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  obtain ⟨a, ha, C, -, hC⟩ :=
    (FormalMultilinearSeries.ofScalars E c).norm_mul_pow_le_mul_pow_of_lt_radius hr
  refine (FormalMultilinearSeries.ofScalars E fun n ↦ c n / n).le_radius_of_tendsto (l := 0) ?_
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
    (by simpa only [mul_zero] using
      (NormedField.tendsto_norm_inv_natCast_mul_pow 𝕜 ha.1.le ha.2).const_mul C)
  calc ‖FormalMultilinearSeries.ofScalars E (fun n ↦ c n / n) n‖ * (r : ℝ) ^ n
      = ‖(n : 𝕜)⁻¹‖ * (‖FormalMultilinearSeries.ofScalars E c n‖ * (r : ℝ) ^ n) := by
        simp only [FormalMultilinearSeries.ofScalars_norm_eq_mul, div_eq_mul_inv, norm_mul]
        ring
    _ ≤ ‖(n : 𝕜)⁻¹‖ * (C * a ^ n) := mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
    _ = C * (‖(n : 𝕜)⁻¹‖ * a ^ n) := by ring

/-- **The termwise antiderivative of a scalar power series.** Over a complete nontrivially normed
field, the sum `∑_{n ≥ 1} cₙ zⁿ / n` has the series `∑ (cₙ / n) zⁿ` as power series on every disc
about the origin of positive radius at most the radius of convergence of `∑ cₙ zⁿ`. -/
theorem hasFPowerSeriesOnBall_tsum_div_mul_pow_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (c : ℕ → 𝕜)
    {r : ℝ≥0∞} (hr : 0 < r) (hc : r ≤ (FormalMultilinearSeries.ofScalars 𝕜 c).radius) :
    HasFPowerSeriesOnBall (fun z ↦ ∑' n : ℕ, c (n + 1) / (n + 1) * z ^ (n + 1))
      (FormalMultilinearSeries.ofScalars 𝕜 fun n ↦ c n / n) 0 r := by
  -- the `(n + 1)`-indexed series is the series of `cₙ / n`, whose term of index `0` vanishes
  have h : (fun z ↦ ∑' n : ℕ, c (n + 1) / (n + 1) * z ^ (n + 1)) =
      fun z ↦ ∑' n : ℕ, c n / n * z ^ n := by
    funext z
    by_cases hz : Summable fun n : ℕ ↦ c (n + 1) / (n + 1 : ℕ) * z ^ (n + 1)
    · rw [tsum_eq_zero_add' (f := fun n : ℕ ↦ c n / n * z ^ n) hz]
      simp
    · rw [tsum_eq_zero_of_not_summable, tsum_eq_zero_of_not_summable]
      · exact fun h ↦ hz ((summable_nat_add_iff 1).2 h)
      · simpa using hz
  rw [h]
  exact hasFPowerSeriesOnBall_tsum_mul_pow _ hr
    (hc.trans (radius_le_radius_ofScalars_div_natCast c))

/-- **The derivative of the termwise antiderivative of a scalar power series.** Over a complete
nontrivially normed field of characteristic zero, at a point `z ≠ 0` of the disc of convergence of
`∑ cₙ zⁿ = F`, the sum `∑_{n ≥ 1} cₙ zⁿ / n` has derivative `(F - c₀) / z`. -/
theorem hasDerivAt_tsum_div_mul_pow_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {c : ℕ → 𝕜} {z F : 𝕜}
    (hz0 : z ≠ 0) (hz : ‖z‖ₑ < (FormalMultilinearSeries.ofScalars 𝕜 c).radius)
    (hF : HasSum (fun n ↦ c n * z ^ n) F) :
    HasDerivAt (fun z ↦ ∑' n : ℕ, c (n + 1) / (n + 1) * z ^ (n + 1)) ((F - c 0) / z) z := by
  have hS := hasFPowerSeriesOnBall_tsum_div_mul_pow_succ c (zero_le.trans_lt hz) le_rfl
  -- the Euler operator `z Φ'` has the coefficients `n (cₙ / n) = cₙ` for `n ≥ 1`
  have h1 := hS.hasSum_mul_deriv_ofScalars hz
  have h2 : HasSum (fun n : ℕ ↦ (n : 𝕜) * (c n / n) * z ^ n) (F - c 0) := by
    convert hF.sub (hasSum_ite_eq 0 (c 0)) using 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have : (n : 𝕜) ≠ 0 := by exact_mod_cast hn
      simp only [hn, ↓reduceIte, sub_zero]
      field_simp
  have hd := (hS.differentiableOn.differentiableAt
    (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hz))).hasDerivAt
  convert hd using 1
  rw [h2.unique h1]
  field_simp

/-- **The derivative of the sum of a scalar power series.** Over a complete nontrivially normed
field, inside the disc of convergence of `∑ cₙ zⁿ`, the sum `z ↦ ∑' n, cₙ zⁿ` has derivative
`∑' n, cₙ (n zⁿ⁻¹)`. -/
theorem hasDerivAt_tsum_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (c : ℕ → 𝕜) {t : 𝕜} (ht : ‖t‖ₑ < (FormalMultilinearSeries.ofScalars 𝕜 c).radius) :
    HasDerivAt (fun z ↦ ∑' n, c n * z ^ n) (∑' n, c n * (n * t ^ (n - 1))) t := by
  have hp := hasFPowerSeriesOnBall_tsum_mul_pow c (zero_le.trans_lt ht) le_rfl
  convert (hp.differentiableOn.differentiableAt
    (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr ht))).hasDerivAt using 1
  rw [← iteratedDeriv_one, hp.iteratedDeriv_eq_tsum_descFactorial_mul_pow ht 1]
  refine tsum_congr fun n ↦ ?_
  rw [Nat.descFactorial_one]
  ring

/-- At a nonzero point inside the disc of convergence, the derivative of a scalar power
series is the sum with each coefficient weighted by its index, multiplied by the inverse point. -/
theorem hasDerivAt_tsum_mul_pow_of_ne_zero {L : Type*} [NontriviallyNormedField L]
    [CompleteSpace L] (a : ℕ → L) {x : L} (hx : x ≠ 0)
    (hr : ‖x‖ₑ < (FormalMultilinearSeries.ofScalars L a).radius) :
    HasDerivAt (fun z ↦ ∑' n, a n * z ^ n)
      ((∑' n : ℕ, (n : L) * a n * x ^ n) * x⁻¹) x := by
  have hp := hasFPowerSeriesOnBall_tsum_mul_pow a (zero_le.trans_lt hr) le_rfl
  rw [(hp.hasSum_mul_deriv_ofScalars hr).tsum_eq, mul_comm x, mul_inv_cancel_right₀ hx]
  exact (hp.analyticAt_of_mem (mem_eball_zero_iff.mpr hr)).differentiableAt.hasDerivAt

/-- **The iterated derivatives of the sum of a scalar power series.** Over a complete nontrivially
normed field, inside the disc of convergence of `∑ cₙ zⁿ`, the `j`-th termwise derivative series
`∑ cₙ (n (n - 1) ⋯ (n - j + 1) zⁿ⁻ʲ)` converges to the `j`-th derivative of
`z ↦ ∑' n, cₙ zⁿ`. -/
theorem hasSum_iteratedDeriv_tsum_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (c : ℕ → 𝕜) {t : 𝕜}
    (ht : ‖t‖ₑ < (FormalMultilinearSeries.ofScalars 𝕜 c).radius) (j : ℕ) :
    HasSum (fun n ↦ c n * (n.descFactorial j * t ^ (n - j)))
      (iteratedDeriv j (fun z ↦ ∑' n, c n * z ^ n) t) :=
  (HasFPowerSeriesOnBall.hasSum_iteratedDeriv_descFactorial_mul_pow
    (hasFPowerSeriesOnBall_tsum_mul_pow c (zero_le.trans_lt ht) le_rfl) ht j).congr_fun
      fun n ↦ by ring

/-- A shifted scalar power series `z ↦ FormalMultilinearSeries.ofScalarsSum c (z - z₀)` is analytic
on its open ball of convergence around `z₀`. -/
theorem analyticOnNhd_ofScalarsSum_sub {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing E] [NormedAlgebra 𝕜 E] [CompleteSpace E] (c : ℕ → 𝕜) (z₀ : E) :
    AnalyticOnNhd 𝕜 (fun z : E ↦ FormalMultilinearSeries.ofScalarsSum c (z - z₀))
      (Metric.eball z₀ (FormalMultilinearSeries.ofScalars E c).radius) :=
  (FormalMultilinearSeries.ofScalars E c).analyticOnNhd.comp
    (analyticOnNhd_id.sub analyticOnNhd_const) fun z hz ↦ by
      simpa [Metric.mem_eball, edist_zero_right, eDist_eq_eNorm_sub] using hz

section Tail

open Filter Asymptotics
open scoped Topology

/-- The sum `∑ cₙ wⁿ` of any scalar series is bounded near `0`: inside a positive radius of
convergence the series converges absolutely, and wherever it does not converge its sum is `0`. -/
theorem tsum_mul_pow_isBigO_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] (c : ℕ → 𝕜) :
    (fun w : 𝕜 ↦ ∑' n, c n * w ^ n) =O[𝓝 0] fun _ ↦ (1 : 𝕜) := by
  rcases eq_or_ne (FormalMultilinearSeries.ofScalars 𝕜 c).radius 0 with h0 | h0
  · -- the series diverges at every `w ≠ 0`, so its sum is `c 0` at `0` and `0` elsewhere
    refine IsBigO.of_bound ‖c 0‖ (Eventually.of_forall fun w ↦ ?_)
    rcases eq_or_ne w 0 with rfl | hw
    · rw [tsum_eq_single 0 fun n hn ↦ by rw [zero_pow hn, mul_zero]]
      simp
    · have hs : ¬Summable fun n ↦ c n * w ^ n := fun hs ↦ by
        have h := FormalMultilinearSeries.le_radius_ofScalars_of_summable_at hs
        rw [h0, nonpos_iff_eq_zero, ENNReal.coe_eq_zero, nnNorm_eq_zero] at h
        exact hw h
      simp [tsum_eq_zero_of_not_summable hs]
  · -- inside a radius `0 < r < radius`, the sum is bounded by `∑ ‖cₙ‖ rⁿ`
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 h0)
    have hs : Summable fun n ↦ ‖c n‖ * (r : ℝ) ^ n := by
      simpa only [FormalMultilinearSeries.ofScalars_norm] using
        (FormalMultilinearSeries.ofScalars 𝕜 c).summable_norm_mul_pow hr
    refine IsBigO.of_bound (∑' n, ‖c n‖ * (r : ℝ) ^ n) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) (NNReal.coe_pos.2 (ENNReal.coe_pos.1 hr0))]
      with w hw
    rw [mem_ball_zero_iff] at hw
    rw [norm_one, mul_one]
    refine tsum_of_norm_bounded hs.hasSum fun n ↦ ?_
    rw [norm_mul, norm_pow]
    gcongr

/-- For all `m` and `k`, the sum `∑ cₙ z^{m n + k}` of any scalar series is `O(zᵏ)` as
`z → 0`. -/
theorem tsum_mul_pow_mul_add_isBigO_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] (c : ℕ → 𝕜)
    (m k : ℕ) : (fun z : 𝕜 ↦ ∑' n, c n * z ^ (m * n + k)) =O[𝓝 0] fun z ↦ z ^ k := by
  -- `∑ cₙ (z ^ m)ⁿ` is bounded near `0`
  have hGm : (fun z : 𝕜 ↦ ∑' n, c n * (z ^ m) ^ n) =O[𝓝 0] fun _ ↦ (1 : 𝕜) := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simpa using isBigO_const_const (∑' n, c n) (one_ne_zero (α := 𝕜)) (𝓝 (0 : 𝕜))
    · refine (tsum_mul_pow_isBigO_one c).comp_tendsto ?_
      simpa [zero_pow hm.ne'] using (continuous_pow m).tendsto (0 : 𝕜)
  refine (hGm.mul (isBigO_refl (fun z : 𝕜 ↦ z ^ k) _)).congr (fun z ↦ ?_) fun z ↦ one_mul _
  rw [← tsum_mul_right]
  simp_rw [pow_add, pow_mul, mul_assoc]

/-- DLMF 2.1.8: for each `n`, the tail `∑_{s ≥ n} aₛ zˢ` of any scalar series is `O(zⁿ)` as
`z → 0`; wherever the tail does not converge its sum is `0`. -/
theorem tsum_tail_isBigO_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] (a : ℕ → 𝕜) (n : ℕ) :
    (fun z : 𝕜 ↦ ∑' s, a (s + n) * z ^ (s + n)) =O[𝓝 0] fun z ↦ z ^ n := by
  simpa using tsum_mul_pow_mul_add_isBigO_pow (fun s ↦ a (s + n)) 1 n

/-- If `∑ cₙ z^{m n + k}` converges to `F z` for all `z` near `0`, then `F z = O(zᵏ)` as
`z → 0`. -/
theorem isBigO_pow_of_hasSum_mul_pow_mul_add {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {c : ℕ → 𝕜} {m k : ℕ} {F : 𝕜 → 𝕜}
    (hF : ∀ᶠ z in 𝓝 0, HasSum (fun n ↦ c n * z ^ (m * n + k)) (F z)) :
    F =O[𝓝 0] fun z ↦ z ^ k :=
  (tsum_mul_pow_mul_add_isBigO_pow c m k).congr' (hF.mono fun _ hz ↦ hz.tsum_eq) .rfl

end Tail

end TauCeti
