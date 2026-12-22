/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Analytic.MultiIndex.Coeff
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Multi-index Taylor coefficients of analytic functions

For a function `f : (ι → 𝕜) → F` on a finite product over a nontrivially normed field `𝕜`,
`TauCeti.mvTaylorCoeff f x α` is the multi-index Taylor coefficient of `f` at `x` of index
`α : ι → ℕ`: the coefficient `p.mvCoeff α` of `(z - x) ^ α` in any formal multilinear power series
`p` representing `f` around `x`, and `0` when `f` is not analytic at `x`. By the identity theorem
in multi-index form (`HasFPowerSeriesAt.mvCoeff_eq_of_eventuallyEq`), this value does not depend
on the choice of formal power series `p`.

Relating Taylor coefficients to iterated derivatives multiplies by the multi-index factorial
`∏ i, (α i)!` rather than dividing by it (`AnalyticAt.prod_factorial_smul_mvTaylorCoeff`), so the
formula holds in arbitrary characteristic. Under a continuous linear change of variables `A`,
vanishing of all Taylor coefficients of a fixed total degree `k` at `A x` transfers to `G ∘ A` at
`x` (`ContinuousLinearMap.mvTaylorCoeff_comp_eq_zero`), whereas coordinatewise bounds `α i < m` do
not.

## Main definitions and results

* `TauCeti.mvTaylorCoeff`: the multi-index Taylor coefficient of `f` at `x`, equal to `0` if `f`
  is not analytic at `x`.
* `HasFPowerSeriesAt.mvTaylorCoeff_eq` and `HasFPowerSeriesOnBall.mvTaylorCoeff_eq`: agreement
  with `FormalMultilinearSeries.mvCoeff` for any power series of `f` at `x`.
* `Filter.EventuallyEq.mvTaylorCoeff_eq`,
  `AnalyticAt.eventuallyEq_zero_iff_forall_mvTaylorCoeff_eq_zero`, and
  `AnalyticAt.eventuallyEq_iff_forall_mvTaylorCoeff_eq`: locality and analytic-germ extensionality.
* `TauCeti.mvTaylorCoeff_const`, `TauCeti.mvTaylorCoeff_zero`, `TauCeti.mvTaylorCoeff_one`,
  `TauCeti.mvTaylorCoeff_const_smul`, `TauCeti.mvTaylorCoeff_neg`,
  `AnalyticAt.mvTaylorCoeff_add`, `AnalyticAt.mvTaylorCoeff_sub`, `TauCeti.mvTaylorCoeff_sum`,
  `TauCeti.mvTaylorCoeff_comp_add_right`, `TauCeti.mvTaylorCoeff_comp_sub`: algebraic and
  translation properties.
* `AnalyticAt.exists_hasSum_mvTaylorCoeff` and `TauCeti.mvTaylorCoeff_eq_of_hasSum`: local
  normally convergent multi-index expansion on a polydisc and characterization of Taylor
  coefficients by such an expansion.
* `AnalyticAt.mvTaylorCoeff_comp_update`: fixing a coordinate at any value retains exactly the
  coefficients with exponent zero in that coordinate, based at the updated center.
* `AnalyticAt.mvTaylorCoeff_comp_mul_left` and `TauCeti.mvTaylorCoeff_comp_reindex`: rescaling
  the coordinates multiplies the coefficient of index `α` by `∏ i, s i ^ α i`, and reindexing the
  coordinates along an equivalence reindexes the multi-indices.
* `TauCeti.mvTaylorCoeff_prod_pow_smul`, `TauCeti.mvTaylorCoeff_prod_pow`,
  `TauCeti.mvTaylorCoeff_prod_sub_pow_smul`, `TauCeti.mvTaylorCoeff_prod_sub_pow`, and
  `TauCeti.mvTaylorCoeff_apply`: Taylor coefficients of monomials and coordinate projections.
* `AnalyticAt.mvTaylorCoeff_smul` and `AnalyticAt.mvTaylorCoeff_mul`: the Cauchy product rule
  over `Finset.Iic α` for normed-algebra actions and products.
* `AnalyticAt.prod_factorial_smul_mvTaylorCoeff`,
  `AnalyticAt.norm_prod_factorial_smul_mvTaylorCoeff_le`, and
  `AnalyticAt.factorial_smul_mvTaylorCoeff_of_unique`: agreement and norm bound with
  `iteratedFDeriv` and, in one variable, `iteratedDeriv`.
* `AnalyticOnNhd.mvTaylorCoeff`: in characteristic zero, each Taylor coefficient is analytic in
  the centre on the analytic locus of `f`.
* `ContinuousLinearMap.mvTaylorCoeff_comp_left`,
  `ContinuousLinearEquiv.mvTaylorCoeff_comp_left`, and
  `ContinuousLinearMap.mvTaylorCoeff_comp_eq_zero`: postcomposition with continuous linear maps and
  equivalences, and preservation of vanishing in a given total degree under precomposition.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, Chapter 4.
* Multi-index Taylor coefficients are also formalized in Michail Karatarakis's development of
  Baker's theorem (`mkaratarakis/mathlib4`, branch `baker`, commit `1d51891b5b`,
  `Mathlib/NumberTheory/Transcendental/Baker/TaylorCoeff.lean`, Apache 2.0).
-/

public section

open Filter Finset Topology
open scoped NNReal ENNReal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace TauCeti

open Classical in
/-- The **multi-index Taylor coefficient** of `f : (ι → 𝕜) → F` at `x` of index `α : ι → ℕ`: the
coefficient of `∏ i, (z i - x i) ^ α i` in the power series expansion of `f` about `x`, and `0` if
`f` is not analytic at `x`. -/
noncomputable def mvTaylorCoeff (f : (ι → 𝕜) → F) (x : ι → 𝕜) (α : ι → ℕ) : F :=
  if h : AnalyticAt 𝕜 f x then h.choose.mvCoeff α else 0

/-- Outside the analytic locus of `f`, every Taylor coefficient is `0` by convention. -/
theorem mvTaylorCoeff_of_not_analyticAt {f : (ι → 𝕜) → F} {x : ι → 𝕜}
    (h : ¬ AnalyticAt 𝕜 f x) (α : ι → ℕ) : mvTaylorCoeff f x α = 0 := by
  simp [mvTaylorCoeff, h]

end TauCeti

/-- **Independence of the chosen power series**: if `f` has the formal multilinear series `p` at
`x`, then `TauCeti.mvTaylorCoeff f x α = p.mvCoeff α`. -/
theorem HasFPowerSeriesAt.mvTaylorCoeff_eq {f : (ι → 𝕜) → F}
    {p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F} {x : ι → 𝕜} (hp : HasFPowerSeriesAt f p x)
    (α : ι → ℕ) : TauCeti.mvTaylorCoeff f x α = p.mvCoeff α := by
  have hf : AnalyticAt 𝕜 f x := ⟨p, hp⟩
  simp only [TauCeti.mvTaylorCoeff, hf, ↓reduceDIte]
  exact hf.choose_spec.mvCoeff_eq_of_eventuallyEq hp EventuallyEq.rfl α

/-- If `f` has the formal multilinear series `p` on a ball around `x`, its Taylor coefficients at
`x` are the multi-index coefficients of `p`. -/
theorem HasFPowerSeriesOnBall.mvTaylorCoeff_eq {f : (ι → 𝕜) → F}
    {p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F} {x : ι → 𝕜} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p x r) (α : ι → ℕ) :
    TauCeti.mvTaylorCoeff f x α = p.mvCoeff α :=
  hp.hasFPowerSeriesAt.mvTaylorCoeff_eq α

/-- **Locality**: functions that agree on a neighborhood of `x` have the same Taylor coefficients
at `x`, whether or not they are analytic there. -/
theorem Filter.EventuallyEq.mvTaylorCoeff_eq {f g : (ι → 𝕜) → F} {x : ι → 𝕜}
    (h : f =ᶠ[𝓝 x] g) (α : ι → ℕ) : TauCeti.mvTaylorCoeff f x α = TauCeti.mvTaylorCoeff g x α := by
  by_cases hf : AnalyticAt 𝕜 f x
  · have hg : AnalyticAt 𝕜 g x := (analyticAt_congr h).1 hf
    rw [hf.choose_spec.mvTaylorCoeff_eq, hg.choose_spec.mvTaylorCoeff_eq]
    exact hf.choose_spec.mvCoeff_eq_of_eventuallyEq hg.choose_spec h α
  · have hg : ¬ AnalyticAt 𝕜 g x := fun hg ↦ hf ((analyticAt_congr h).2 hg)
    rw [TauCeti.mvTaylorCoeff_of_not_analyticAt hf, TauCeti.mvTaylorCoeff_of_not_analyticAt hg]

namespace AnalyticAt

open TauCeti

/-- For `f` analytic at `x`, the Taylor coefficient of order `0` is `f x`. -/
theorem mvTaylorCoeff_zero {f : (ι → 𝕜) → F} {x : ι → 𝕜} (hf : AnalyticAt 𝕜 f x) :
    mvTaylorCoeff f x 0 = f x := by
  obtain ⟨p, hp⟩ := hf
  rw [hp.mvTaylorCoeff_eq, p.mvCoeff_zero_eq_apply 0, hp.coeff_zero 0]

/-- **Additivity** of Taylor coefficients for functions analytic at `x`. -/
@[to_fun mvTaylorCoeff_fun_add]
theorem mvTaylorCoeff_add {f g : (ι → 𝕜) → F} {x : ι → 𝕜} (hf : AnalyticAt 𝕜 f x)
    (hg : AnalyticAt 𝕜 g x) (α : ι → ℕ) :
    mvTaylorCoeff (f + g) x α = mvTaylorCoeff f x α + mvTaylorCoeff g x α := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  rw [(hp.add hq).mvTaylorCoeff_eq, hp.mvTaylorCoeff_eq, hq.mvTaylorCoeff_eq, p.mvCoeff_add]

/-- Taylor coefficients commute with subtraction for functions analytic at `x`. -/
@[to_fun mvTaylorCoeff_fun_sub]
theorem mvTaylorCoeff_sub {f g : (ι → 𝕜) → F} {x : ι → 𝕜} (hf : AnalyticAt 𝕜 f x)
    (hg : AnalyticAt 𝕜 g x) (α : ι → ℕ) :
    mvTaylorCoeff (f - g) x α = mvTaylorCoeff f x α - mvTaylorCoeff g x α := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  rw [(hp.sub hq).mvTaylorCoeff_eq, hp.mvTaylorCoeff_eq, hq.mvTaylorCoeff_eq, p.mvCoeff_sub]

/-- **Local multi-index expansion of an analytic function**: if `f` is analytic at `x`, then on
some polydisc of positive radius `ρ` its Taylor coefficients are normally summable and `f (x + y)`
is the sum of `(∏ i, y i ^ α i) • mvTaylorCoeff f x α`. -/
theorem exists_hasSum_mvTaylorCoeff {f : (ι → 𝕜) → F} {x : ι → 𝕜} (hf : AnalyticAt 𝕜 f x) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧
      Summable (fun α : ι → ℕ ↦ ‖mvTaylorCoeff f x α‖ * (ρ : ℝ) ^ (∑ i, α i)) ∧
      ∀ y : ι → 𝕜, ‖y‖ < ρ →
        HasSum (fun α : ι → ℕ ↦ (∏ i, y i ^ α i) • mvTaylorCoeff f x α) (f (x + y)) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr₀ : (0 : ℝ≥0) < r₀ := ENNReal.coe_pos.1 hr₀_pos
  let N : ℝ≥0 := max (Fintype.card ι) 1
  have hN1 : (1 : ℝ≥0) ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ≥0) < N := zero_lt_one.trans_le hN1
  let ρ : ℝ≥0 := r₀ / (2 * N)
  have hρ_pos : 0 < ρ := div_pos hr₀ (mul_pos two_pos hN_pos)
  -- Scale by `2 * max (card ι) 1` so `(card ι) * ρ < r₀ < r ≤ p.radius` even when `ι` is empty.
  have hcard_ρ_lt : (((Fintype.card ι : ℝ≥0) * ρ : ℝ≥0) : ℝ≥0∞) < p.radius := by
    have hle : (Fintype.card ι : ℝ≥0) * ρ ≤ r₀ / 2 := by
      calc (Fintype.card ι : ℝ≥0) * (r₀ / (2 * N))
          ≤ N * (r₀ / (2 * N)) := by gcongr; exact le_max_left _ _
        _ = r₀ / 2 := by
            rw [mul_div_assoc', mul_comm (2 : ℝ≥0) N, mul_div_mul_left _ _ hN_pos.ne']
    have hlt : r₀ / 2 < r₀ := NNReal.half_lt_self hr₀.ne'
    exact (ENNReal.coe_lt_coe.2 (hle.trans_lt hlt)).trans (hr₀_lt.trans_le hp.r_le)
  have hop : Summable fun k ↦ (Fintype.card ι : ℝ) ^ k * ‖p k‖ * (ρ : ℝ) ^ k := by
    refine (p.summable_norm_mul_pow hcard_ρ_lt).congr fun k ↦ ?_
    push_cast
    ring
  have hρ_lt_r : (ρ : ℝ≥0∞) < r := by
    have hle : ρ ≤ r₀ / 2 := by
      rw [div_le_div_iff_of_pos_left hr₀ (mul_pos two_pos hN_pos) two_pos]
      simpa using mul_le_mul_of_nonneg_left hN1 zero_le_two
    exact (ENNReal.coe_lt_coe.2 (hle.trans_lt (NNReal.half_lt_self hr₀.ne'))).trans hr₀_lt
  refine ⟨ρ, hρ_pos, ?_, fun y hy ↦ ?_⟩
  · simp_rw [hp.mvTaylorCoeff_eq]
    exact p.summable_norm_mvCoeff_mul_pow ρ.coe_nonneg hop
  · simp_rw [hp.mvTaylorCoeff_eq]
    have hy_ball : y ∈ Metric.eball (0 : ι → 𝕜) r := by
      have h1 : (‖y‖₊ : ℝ≥0∞) < ρ := ENNReal.coe_lt_coe.2 (by exact_mod_cast hy)
      simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using h1.trans hρ_lt_r
    refine hp.hasSum_mvCoeff hy_ball ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hop
    gcongr

/-- **Analytic-germ vanishing criterion**: an analytic function at `x` vanishes on a neighborhood of
`x` if and only if all of its multi-index Taylor coefficients at `x` vanish. No completeness
assumption on `F` is needed. -/
theorem eventuallyEq_zero_iff_forall_mvTaylorCoeff_eq_zero {f : (ι → 𝕜) → F} {x : ι → 𝕜}
    (hf : AnalyticAt 𝕜 f x) :
    f =ᶠ[𝓝 x] 0 ↔ ∀ α, mvTaylorCoeff f x α = 0 := by
  refine ⟨fun h α ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hf
    rw [hp.mvTaylorCoeff_eq]
    exact hp.mvCoeff_eq_zero_of_eventuallyEq_zero h α
  · obtain ⟨ρ, hρ, -, hexp⟩ := hf.exists_hasSum_mvTaylorCoeff
    filter_upwards [Metric.ball_mem_nhds x (NNReal.coe_pos.2 hρ)] with z hz
    have hy : ‖z - x‖ < ρ := by simpa [dist_eq_norm] using hz
    have hsum := hexp (z - x) hy
    simp_rw [h, smul_zero, add_sub_cancel] at hsum
    exact hsum.unique hasSum_zero

/-- **Analytic-germ extensionality**: two functions analytic at `x` agree on a neighborhood of `x`
if and only if they have the same multi-index Taylor coefficients at `x`. No completeness
assumption on `F` is needed. -/
theorem eventuallyEq_iff_forall_mvTaylorCoeff_eq {f g : (ι → 𝕜) → F} {x : ι → 𝕜}
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) :
    f =ᶠ[𝓝 x] g ↔ ∀ α, mvTaylorCoeff f x α = mvTaylorCoeff g x α := by
  refine ⟨fun h ↦ h.mvTaylorCoeff_eq, fun h ↦ ?_⟩
  have hsub : f - g =ᶠ[𝓝 x] 0 :=
    (hf.sub hg).eventuallyEq_zero_iff_forall_mvTaylorCoeff_eq_zero.2 fun α ↦ by
      rw [hf.mvTaylorCoeff_sub hg α, h α, sub_self]
  exact hsub.mono fun y hy ↦ sub_eq_zero.1 hy

/-- **Agreement with iterated Fréchet derivatives**: for `f` analytic at `x` and any tuple `v` of
basis coordinates in which each `i` appears `α i` times (such as the one provided by
`TauCeti.exists_forall_card_filter_eq`), `(∏ i, (α i)!) • mvTaylorCoeff f x α` equals
`iteratedFDeriv 𝕜 (∑ i, α i) f x` applied to `j ↦ Pi.single (v j) 1`. No factorial is inverted, so
this holds in arbitrary characteristic. -/
theorem prod_factorial_smul_mvTaylorCoeff [DecidableEq ι] [CompleteSpace F]
    {f : (ι → 𝕜) → F} {x : ι → 𝕜} (hf : AnalyticAt 𝕜 f x) (α : ι → ℕ) (v : Fin (∑ i, α i) → ι)
    (hv : ∀ i, (Finset.univ.filter fun j ↦ v j = i).card = α i) :
    (∏ i, (α i).factorial) • mvTaylorCoeff f x α =
      iteratedFDeriv 𝕜 (∑ i, α i) f x (fun j ↦ Pi.single (v j) 1) := by
  obtain ⟨p, r, hp⟩ := hf
  rw [hp.mvTaylorCoeff_eq, hp.iteratedFDeriv_eq_sum_of_completeSpace]
  exact p.prod_factorial_smul_mvCoeff v fun i ↦ by rw [Fintype.card_subtype, hv i]

/-- **Norm bound in terms of `iteratedFDeriv`**: for `f` analytic at `x`,
`‖(∏ i, (α i)!) • mvTaylorCoeff f x α‖` is at most the operator norm of the `(∑ i, α i)`-th
iterated Fréchet derivative of `f` at `x`. -/
theorem norm_prod_factorial_smul_mvTaylorCoeff_le [CompleteSpace F]
    {f : (ι → 𝕜) → F} {x : ι → 𝕜} (hf : AnalyticAt 𝕜 f x) (α : ι → ℕ) :
    ‖(∏ i, (α i).factorial) • mvTaylorCoeff f x α‖ ≤ ‖iteratedFDeriv 𝕜 (∑ i, α i) f x‖ := by
  classical
  obtain ⟨v, hv⟩ :=
    TauCeti.exists_forall_card_filter_eq (α := Fin (∑ i, α i)) (Fintype.card_fin _).symm
  rw [hf.prod_factorial_smul_mvTaylorCoeff α v hv]
  simpa [Pi.norm_single] using
    (iteratedFDeriv 𝕜 (∑ i, α i) f x).le_opNorm fun j ↦ Pi.single (v j) (1 : 𝕜)

/-- **One-variable iterated derivative formula**: when `ι` has a unique element, `(α default)!`
times the multi-index Taylor coefficient of `z ↦ f (z default)` is `iteratedDeriv (α default) f x`.
No factorial is inverted, so this holds in every characteristic. -/
theorem factorial_smul_mvTaylorCoeff_of_unique [Unique ι] [CompleteSpace F]
    {f : 𝕜 → F} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (α : ι → ℕ) :
    (α default).factorial • mvTaylorCoeff (fun z : ι → 𝕜 ↦ f (z default)) (fun _ ↦ x) α =
      iteratedDeriv (α default) f x := by
  let L : (ι → 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.proj default
  let s : 𝕜 →L[𝕜] (ι → 𝕜) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id 𝕜 𝕜
  have hfL : AnalyticAt 𝕜 (f ∘ L) (fun _ ↦ x) := hf.compContinuousLinearMap
  have hv : ∀ i : ι, (univ.filter fun _ : Fin (∑ j, α j) ↦ default = i).card = α i := fun i ↦ by
    rw [Subsingleton.elim i default]
    simp
  have hmain := hfL.prod_factorial_smul_mvTaylorCoeff α (fun _ ↦ default) hv
  rw [Fintype.prod_unique] at hmain
  have hcomp : (fun z : ι → 𝕜 ↦ f (z default)) = f ∘ L := by
    ext
    simp [L]
  have hLs : Function.RightInverse s L := fun y ↦ by
    simp [L, s]
  rw [hcomp, hmain,
    L.iteratedFDeriv_comp_right_of_rightInverse s hLs f (fun _ ↦ x),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have harg : (fun _ : Fin (∑ i, α i) ↦ L (Pi.single default (1 : 𝕜))) = fun _ ↦ 1 := by
    ext
    simp [L]
  rw [harg, ContinuousLinearMap.proj_apply, ← iteratedDeriv_eq_iteratedFDeriv,
    Fintype.sum_unique]

end AnalyticAt

/-- **Taylor coefficients are analytic in the centre.** If `f` is analytic on a neighborhood of
every point of `s`, then so is `x ↦ mvTaylorCoeff f x α`, for every multi-index `α`: near each
point it is a fixed evaluation of an iterated derivative of `f`, divided by `∏ i, (α i)!`. -/
theorem AnalyticOnNhd.mvTaylorCoeff [CharZero 𝕜] [CompleteSpace F] {f : (ι → 𝕜) → F}
    {s : Set (ι → 𝕜)} (hf : AnalyticOnNhd 𝕜 f s) (α : ι → ℕ) :
    AnalyticOnNhd 𝕜 (fun x ↦ TauCeti.mvTaylorCoeff f x α) s := by
  classical
  obtain ⟨v, hv⟩ :=
    TauCeti.exists_forall_card_filter_eq (α := Fin (∑ i, α i)) (Fintype.card_fin _).symm
  have hD : AnalyticOnNhd 𝕜 (fun x ↦ ((∏ i, (α i).factorial : ℕ) : 𝕜)⁻¹ •
      iteratedFDeriv 𝕜 (∑ i, α i) f x (fun j ↦ Pi.single (v j) 1)) s := fun x hx ↦
    ((ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin (∑ i, α i) ↦ ι → 𝕜) F
      (fun j ↦ Pi.single (v j) 1)).analyticAt _).comp (hf.iteratedFDeriv _ x hx) |>.const_smul
  refine fun x hx ↦ (hD x hx).congr ?_
  filter_upwards [(hf x hx).eventually_analyticAt] with y hy
  rw [← hy.prod_factorial_smul_mvTaylorCoeff α v hv, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦
      Nat.factorial_ne_zero _)), one_smul]

namespace TauCeti

/-- **Constant functions**: at any point `x`, the Taylor coefficient of a constant function `c` is
`c` at `0` and `0` at every nonzero multi-index. -/
@[simp]
theorem mvTaylorCoeff_const (c : F) (x : ι → 𝕜) (α : ι → ℕ) :
    mvTaylorCoeff (fun _ ↦ c) x α = if α = 0 then c else 0 := by
  simp [(hasFPowerSeriesAt_const (c := c) (e := x)).mvTaylorCoeff_eq]

/-- Every Taylor coefficient of the zero function is `0`. -/
@[simp]
theorem mvTaylorCoeff_zero (x : ι → 𝕜) (α : ι → ℕ) :
    mvTaylorCoeff (0 : (ι → 𝕜) → F) x α = 0 := by
  rw [Pi.zero_def, mvTaylorCoeff_const, ite_self]

/-- The Taylor coefficient of the constant function `1` is `1` at `0` and `0` elsewhere. -/
@[simp]
theorem mvTaylorCoeff_one [One F] (x : ι → 𝕜) (α : ι → ℕ) :
    mvTaylorCoeff (1 : (ι → 𝕜) → F) x α = if α = 0 then 1 else 0 := by
  rw [Pi.one_def, mvTaylorCoeff_const]

/-- **Constant scalar multiples** commute with `mvTaylorCoeff` unconditionally (whether or not `f`
is analytic at `x`). -/
@[to_fun (attr := simp) mvTaylorCoeff_fun_const_smul, simp]
theorem mvTaylorCoeff_const_smul (c : 𝕜) (f : (ι → 𝕜) → F) (x : ι → 𝕜) (α : ι → ℕ) :
    mvTaylorCoeff (c • f) x α = c • mvTaylorCoeff f x α := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul]
  · by_cases hf : AnalyticAt 𝕜 f x
    · obtain ⟨p, hp⟩ := hf
      rw [(hp.const_smul (c := c)).mvTaylorCoeff_eq, hp.mvTaylorCoeff_eq, p.mvCoeff_smul]
    · have hcf : ¬ AnalyticAt 𝕜 (c • f) x := fun h ↦ by
        have h' := h.const_smul (c := c⁻¹)
        exact hf (by simpa [inv_smul_smul₀ hc] using h')
      rw [mvTaylorCoeff_of_not_analyticAt hcf, mvTaylorCoeff_of_not_analyticAt hf, smul_zero]

/-- Negation commutes with `mvTaylorCoeff` unconditionally. -/
@[to_fun (attr := simp) mvTaylorCoeff_fun_neg, simp]
theorem mvTaylorCoeff_neg (f : (ι → 𝕜) → F) (x : ι → 𝕜) (α : ι → ℕ) :
    mvTaylorCoeff (-f) x α = -mvTaylorCoeff f x α := by
  simpa using mvTaylorCoeff_const_smul (-1 : 𝕜) f x α

/-- Taylor coefficients commute with finite sums of functions analytic at `x`. -/
@[to_fun mvTaylorCoeff_fun_sum]
theorem mvTaylorCoeff_sum {κ : Type*} (s : Finset κ) {f : κ → (ι → 𝕜) → F} {x : ι → 𝕜}
    (hf : ∀ j ∈ s, AnalyticAt 𝕜 (f j) x) (α : ι → ℕ) :
    mvTaylorCoeff (∑ j ∈ s, f j) x α = ∑ j ∈ s, mvTaylorCoeff (f j) x α := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha_an : AnalyticAt 𝕜 (f a) x := hf a (mem_insert_self a s)
    have hs_an : ∀ j ∈ s, AnalyticAt 𝕜 (f j) x := fun j hj ↦ hf j (mem_insert_of_mem hj)
    have hsum_an : AnalyticAt 𝕜 (∑ j ∈ s, f j) x := Finset.analyticAt_sum s hs_an
    rw [sum_insert ha, sum_insert ha, ha_an.mvTaylorCoeff_add hsum_an, ih hs_an]

/-- **Translation invariance** on the right: expanding `z ↦ f (z + y)` around `x` gives the Taylor
coefficients of `f` around `x + y`, whether or not `f` is analytic at `x + y`. -/
@[simp]
theorem mvTaylorCoeff_comp_add_right (f : (ι → 𝕜) → F) (x y : ι → 𝕜) (α : ι → ℕ) :
    mvTaylorCoeff (fun z ↦ f (z + y)) x α = mvTaylorCoeff f (x + y) α := by
  by_cases hf : AnalyticAt 𝕜 f (x + y)
  · obtain ⟨p, hp⟩ := hf
    have hp' : HasFPowerSeriesAt (fun z ↦ f (z + y)) p x := by
      simpa using hp.comp_sub (-y)
    rw [hp'.mvTaylorCoeff_eq, hp.mvTaylorCoeff_eq]
  · have hg : ¬ AnalyticAt 𝕜 (fun z ↦ f (z + y)) x := fun hg ↦
      hf (by simpa using hg.comp_sub y)
    rw [mvTaylorCoeff_of_not_analyticAt hg, mvTaylorCoeff_of_not_analyticAt hf]

/-- **Translation invariance** on the left: expanding `z ↦ f (y + z)` around `x` gives the Taylor
coefficients of `f` around `y + x`. -/
@[simp]
theorem mvTaylorCoeff_comp_add_left (f : (ι → 𝕜) → F) (x y : ι → 𝕜) (α : ι → ℕ) :
    mvTaylorCoeff (fun z ↦ f (y + z)) x α = mvTaylorCoeff f (y + x) α := by
  simpa [add_comm] using mvTaylorCoeff_comp_add_right f x y α

/-- **Translation invariance** under subtraction: expanding `z ↦ f (z - y)` around `x` gives the
Taylor coefficients of `f` around `x - y`, whether or not `f` is analytic at `x - y`. -/
@[simp]
theorem mvTaylorCoeff_comp_sub (f : (ι → 𝕜) → F) (x y : ι → 𝕜) (α : ι → ℕ) :
    mvTaylorCoeff (fun z ↦ f (z - y)) x α = mvTaylorCoeff f (x - y) α := by
  simpa only [sub_eq_add_neg] using mvTaylorCoeff_comp_add_right f x (-y) α

/-- **Coefficients from an expansion**: if `c` is normally summable on a polydisc of positive
radius `ρ` and `(∏ i, y i ^ α i) • c α` has sum `f (x + y)` for `‖y‖ < ρ`, then `c` is the family
of Taylor coefficients of `f` at `x`. No completeness assumption on `F` is needed. -/
theorem mvTaylorCoeff_eq_of_hasSum {f : (ι → 𝕜) → F} {x : ι → 𝕜}
    {c : (ι → ℕ) → F} {ρ : ℝ≥0} (hρ : 0 < ρ)
    (hsum : Summable fun α : ι → ℕ ↦ ‖c α‖ * (ρ : ℝ) ^ (∑ i, α i))
    (h : ∀ y : ι → 𝕜, ‖y‖ < ρ →
      HasSum (fun α : ι → ℕ ↦ (∏ i, y i ^ α i) • c α) (f (x + y)))
    (α : ι → ℕ) : mvTaylorCoeff f x α = c α := by
  obtain ⟨p, hp, hpc⟩ := exists_hasFPowerSeriesOnBall_of_hasSum hρ hsum h
  rw [hp.mvTaylorCoeff_eq, hpc]

/-- Fixing a coordinate at `ζ` keeps precisely the Taylor coefficients at the updated center
whose exponent in that coordinate is zero. Analyticity is needed only at the updated center. -/
@[simp]
theorem _root_.AnalyticAt.mvTaylorCoeff_comp_update [DecidableEq ι]
    {f : (ι → 𝕜) → F} {x : ι → 𝕜} {i : ι} {ζ : 𝕜}
    (hf : AnalyticAt 𝕜 f (Function.update x i ζ)) (α : ι → ℕ) :
    TauCeti.mvTaylorCoeff (fun z ↦ f (Function.update z i ζ)) x α =
      if α i = 0 then TauCeti.mvTaylorCoeff f (Function.update x i ζ) α else 0 := by
  obtain ⟨r, hr, hc, hsum⟩ := hf.exists_hasSum_mvTaylorCoeff
  apply TauCeti.mvTaylorCoeff_eq_of_hasSum hr (ρ := r) ?_ ?_ α
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun β ↦ ?_) hc
    split_ifs <;> simp [mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)]
  · intro y hy
    have hnorm : ‖Function.update y i 0‖ ≤ ‖y‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      simp_rw [Function.apply_update (fun _ (v : 𝕜) ↦ ‖v‖), norm_zero]
      exact (Function.forall_update_iff (fun j ↦ ‖y j‖) (fun _ n ↦ n ≤ ‖y‖)).2
        ⟨norm_nonneg y, fun j _ ↦ norm_le_pi_norm y j⟩
    have hupdate : Function.update x i ζ + Function.update y i 0 =
        Function.update (x + y) i ζ := by
      simpa only [add_zero] using (Function.update_add x y i ζ 0).symm
    rw [← hupdate]
    refine (hsum _ (hnorm.trans_lt hy)).congr_fun fun β ↦ ?_
    simp_rw [Function.apply_update (fun j (v : 𝕜) ↦ v ^ β j)]
    rw [Finset.prod_update_of_mem (mem_univ i),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i) (fun j ↦ y j ^ β j)]
    by_cases hβ : β i = 0 <;> simp [hβ]

/-- **Rescaling the coordinates**: expanding `z ↦ f (s * z)` around `x` gives the Taylor
coefficients of `f` around `s * x`, the coefficient of index `α` multiplied by `∏ i, s i ^ α i`.
Analyticity is needed only at `s * x`; it cannot be dropped when some `s i` vanishes. -/
theorem _root_.AnalyticAt.mvTaylorCoeff_comp_mul_left {f : (ι → 𝕜) → F} {s x : ι → 𝕜}
    (hf : AnalyticAt 𝕜 f (s * x)) (α : ι → ℕ) :
    TauCeti.mvTaylorCoeff (fun z ↦ f (s * z)) x α =
      (∏ i, s i ^ α i) • TauCeti.mvTaylorCoeff f (s * x) α := by
  obtain ⟨r, hr, hc, hsum⟩ := hf.exists_hasSum_mvTaylorCoeff
  set ρ : ℝ≥0 := r / (‖s‖₊ + 1) with hρ_def
  have hρ : 0 < ρ := div_pos hr (by positivity)
  have hsρ : ‖s‖ * ρ < r := by
    have hr' : (0 : ℝ) < r := hr
    rw [hρ_def, NNReal.coe_div, NNReal.coe_add, coe_nnNorm, NNReal.coe_one, mul_div_assoc',
      div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg s]
  refine mvTaylorCoeff_eq_of_hasSum (f := fun z ↦ f (s * z)) (x := x)
    (c := fun β ↦ (∏ i, s i ^ β i) • mvTaylorCoeff f (s * x) β) hρ ?_ (fun y hy ↦ ?_) α
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun β ↦ ?_) hc
    rw [norm_smul, norm_prod]
    simp_rw [norm_pow]
    calc (∏ i, ‖s i‖ ^ β i) * ‖mvTaylorCoeff f (s * x) β‖ * (ρ : ℝ) ^ (∑ i, β i)
        ≤ (∏ i, ‖s‖ ^ β i) * ‖mvTaylorCoeff f (s * x) β‖ * (ρ : ℝ) ^ (∑ i, β i) := by
          gcongr with i
          exact norm_le_pi_norm s i
      _ = ‖mvTaylorCoeff f (s * x) β‖ * (‖s‖ * ρ) ^ (∑ i, β i) := by
          rw [Finset.prod_pow_eq_pow_sum, mul_pow]
          ring
      _ ≤ ‖mvTaylorCoeff f (s * x) β‖ * (r : ℝ) ^ (∑ i, β i) := by
          gcongr
  · have hsy : ‖s * y‖ < r :=
      (norm_mul_le s y).trans_lt ((mul_le_mul_of_nonneg_left hy.le (norm_nonneg s)).trans_lt hsρ)
    rw [mul_add]
    refine (hsum _ hsy).congr_fun fun β ↦ ?_
    simp [smul_smul, mul_pow, Finset.prod_mul_distrib, mul_comm]

/-- **Reindexing the coordinates**: for an equivalence `e : ι ≃ κ`, expanding `y ↦ f (y ∘ e)`
around `x` gives the Taylor coefficients of `f` around `x ∘ e`, with the multi-index reindexed
along `e`, whether or not `f` is analytic at `x ∘ e`. -/
@[simp]
theorem mvTaylorCoeff_comp_reindex {κ : Type*} [Fintype κ] (e : ι ≃ κ) (f : (ι → 𝕜) → F)
    (x : κ → 𝕜) (α : κ → ℕ) :
    mvTaylorCoeff (fun y : κ → 𝕜 ↦ f (y ∘ e)) x α = mvTaylorCoeff f (x ∘ e) (α ∘ e) := by
  by_cases hf : AnalyticAt 𝕜 f (x ∘ e)
  · obtain ⟨r, hr, hc, hsum⟩ := hf.exists_hasSum_mvTaylorCoeff
    let E : (κ → ℕ) ≃ (ι → ℕ) := (e.arrowCongr (Equiv.refl ℕ)).symm
    have hE (β : κ → ℕ) : E β = β ∘ e := by
      funext i
      simp [E]
    refine mvTaylorCoeff_eq_of_hasSum (f := fun y : κ → 𝕜 ↦ f (y ∘ e)) (x := x)
      (c := fun β ↦ mvTaylorCoeff f (x ∘ e) (β ∘ e)) hr ((E.summable_iff.2 hc).congr fun β ↦ ?_)
      (fun y hy ↦ ?_) α
    · simp only [Function.comp_apply, hE, e.sum_comp β]
    · have hy' : ‖y ∘ e‖ < r := (pi_norm_lt_iff hr).2 fun i ↦ (norm_le_pi_norm y (e i)).trans_lt hy
      refine (E.hasSum_iff.2 (hsum _ hy')).congr_fun fun β ↦ ?_
      simp only [Function.comp_apply, hE, e.prod_comp fun j ↦ y j ^ β j]
  · let L : (ι → 𝕜) →L[𝕜] (κ → 𝕜) :=
      ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (e.symm j)
    have hg : ¬ AnalyticAt 𝕜 (fun y : κ → 𝕜 ↦ f (y ∘ e)) x := fun hg ↦ hf <|
      (hg.comp_of_eq (L.analyticAt _) (by funext j; simp [L])).congr
        (Eventually.of_forall fun y ↦ by simp [L, Function.comp_def])
    rw [mvTaylorCoeff_of_not_analyticAt hg, mvTaylorCoeff_of_not_analyticAt hf]

/-- **Monomial with a vector coefficient**: at the origin, `z ↦ (∏ i, z i ^ τ i) • v` has Taylor
coefficient `v` at `τ` and `0` at every other multi-index. -/
@[simp]
theorem mvTaylorCoeff_prod_pow_smul (τ : ι → ℕ) (v : F) (α : ι → ℕ) :
    mvTaylorCoeff (fun z : ι → 𝕜 ↦ (∏ i, z i ^ τ i) • v) 0 α = if α = τ then v else 0 := by
  let c : (ι → ℕ) → F := fun β ↦ if β = τ then v else 0
  refine mvTaylorCoeff_eq_of_hasSum (c := c) zero_lt_one ?_ (fun y _ ↦ ?_) α
  · refine summable_of_ne_finset_zero (s := {τ}) fun β hβ ↦ ?_
    simp [c, mem_singleton.not.1 hβ]
  · simpa [c] using hasSum_single τ (f := fun β ↦ (∏ i, y i ^ β i) • c β) fun β hβ ↦ by simp [c, hβ]

/-- **Scalar monomial**: at the origin, `z ↦ ∏ i, z i ^ τ i` has Taylor coefficient `1` at `τ`
and `0` at every other multi-index. -/
@[simp]
theorem mvTaylorCoeff_prod_pow (τ α : ι → ℕ) :
    mvTaylorCoeff (fun z : ι → 𝕜 ↦ ∏ i, z i ^ τ i) 0 α = if α = τ then 1 else 0 := by
  simpa using mvTaylorCoeff_prod_pow_smul (𝕜 := 𝕜) τ (1 : 𝕜) α

/-- **Centered monomial with a vector coefficient**: around `x`,
`z ↦ (∏ i, (z i - x i) ^ τ i) • v` has Taylor coefficient `v` at `τ` and `0` at every other
multi-index. -/
@[simp]
theorem mvTaylorCoeff_prod_sub_pow_smul (τ : ι → ℕ) (x : ι → 𝕜) (v : F) (α : ι → ℕ) :
    mvTaylorCoeff (fun z : ι → 𝕜 ↦ (∏ i, (z i - x i) ^ τ i) • v) x α =
      if α = τ then v else 0 := by
  let g : (ι → 𝕜) → F := fun w ↦ (∏ i, w i ^ τ i) • v
  have h : (fun z : ι → 𝕜 ↦ (∏ i, (z i - x i) ^ τ i) • v) = fun z ↦ g (z - x) := by
    ext z
    simp [g]
  rw [h, mvTaylorCoeff_comp_sub, sub_self]
  exact mvTaylorCoeff_prod_pow_smul τ v α

/-- **Centered scalar monomial**: around `x`, `z ↦ ∏ i, (z i - x i) ^ τ i` has Taylor coefficient
`1` at `τ` and `0` at every other multi-index. -/
@[simp]
theorem mvTaylorCoeff_prod_sub_pow (τ : ι → ℕ) (x : ι → 𝕜) (α : ι → ℕ) :
    mvTaylorCoeff (fun z : ι → 𝕜 ↦ ∏ i, (z i - x i) ^ τ i) x α = if α = τ then 1 else 0 := by
  simpa using mvTaylorCoeff_prod_sub_pow_smul (𝕜 := 𝕜) τ x (1 : 𝕜) α

/-- **Coordinate projections**: the Taylor coefficient of `z ↦ z i` at `x` is `1` at
`Pi.single i 1`, `x i` at `0`, and `0` at every other multi-index. -/
@[simp]
theorem mvTaylorCoeff_apply [DecidableEq ι] (i : ι) (x : ι → 𝕜) (α : ι → ℕ) :
    mvTaylorCoeff (fun z : ι → 𝕜 ↦ z i) x α =
      if α = Pi.single i 1 then 1 else if α = 0 then x i else 0 := by
  rw [← zero_add x, ← mvTaylorCoeff_comp_add_right]
  have hproj_eq : ∀ z : ι → 𝕜, ∏ j, z j ^ (Pi.single i 1 : ι → ℕ) j = z i := fun z ↦ by
    rw [Fintype.prod_eq_single i fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]
    simp
  have hfn : (fun z : ι → 𝕜 ↦ (z + x) i) =
      (fun _ : ι → 𝕜 ↦ x i) + fun z : ι → 𝕜 ↦ ∏ j, z j ^ (Pi.single i 1 : ι → ℕ) j := by
    ext z
    simp [hproj_eq, add_comm]
  have hproj : AnalyticAt 𝕜 (fun z : ι → 𝕜 ↦ ∏ j, z j ^ (Pi.single i 1 : ι → ℕ) j) 0 :=
    ((ContinuousLinearMap.proj (R := 𝕜) i).analyticAt 0).congr
      (Eventually.of_forall fun z ↦ by simp [hproj_eq])
  rw [hfn, analyticAt_const.mvTaylorCoeff_add hproj, mvTaylorCoeff_const, mvTaylorCoeff_prod_pow]
  split_ifs <;> simp_all

end TauCeti

namespace AnalyticAt

open TauCeti

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

/-- **Product rule for Taylor coefficients**: for an algebra-valued function `f : (ι → 𝕜) → A` and
a module-valued function `g : (ι → 𝕜) → F`, both analytic at `x`, the Taylor coefficient of `f • g`
at `α` is the Cauchy sum `∑ β ∈ Iic α, mvTaylorCoeff f x β • mvTaylorCoeff g x (α - β)`. No
completeness assumption on `F` is needed. -/
@[to_fun mvTaylorCoeff_fun_smul]
theorem mvTaylorCoeff_smul [Module A F] [IsBoundedSMul A F] [IsScalarTower 𝕜 A F] [DecidableEq ι]
    {f : (ι → 𝕜) → A} {g : (ι → 𝕜) → F} {x : ι → 𝕜}
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) (α : ι → ℕ) :
    mvTaylorCoeff (f • g) x α =
      ∑ β ∈ Iic α, mvTaylorCoeff f x β • mvTaylorCoeff g x (α - β) := by
  obtain ⟨ρ₁, hρ₁, hsum₁, hexp₁⟩ := hf.exists_hasSum_mvTaylorCoeff
  obtain ⟨ρ₂, hρ₂, hsum₂, hexp₂⟩ := hg.exists_hasSum_mvTaylorCoeff
  let ρ : ℝ≥0 := min ρ₁ ρ₂
  have hρ₁_le : (ρ : ℝ) ≤ ρ₁ := NNReal.coe_le_coe.2 (min_le_left ρ₁ ρ₂)
  have hρ₂_le : (ρ : ℝ) ≤ ρ₂ := NNReal.coe_le_coe.2 (min_le_right ρ₁ ρ₂)
  have hfρ : Summable fun β : ι → ℕ ↦ ‖mvTaylorCoeff f x β‖ * (ρ : ℝ) ^ (∑ i, β i) :=
    summable_mul_pow_of_le (fun _ ↦ norm_nonneg _) (min_le_left ρ₁ ρ₂) hsum₁
  have hgρ : Summable fun γ : ι → ℕ ↦ ‖mvTaylorCoeff g x γ‖ * (ρ : ℝ) ^ (∑ i, γ i) :=
    summable_mul_pow_of_le (fun _ ↦ norm_nonneg _) (min_le_right ρ₁ ρ₂) hsum₂
  have hconv := summable_norm_sum_Iic_smul_mul_pow ρ.coe_nonneg hfρ hgρ
  refine mvTaylorCoeff_eq_of_hasSum (lt_min hρ₁ hρ₂) hconv (fun y hy ↦ ?_) α
  have hu := hexp₁ y (hy.trans_le hρ₁_le)
  have hv := hexp₂ y (hy.trans_le hρ₂_le)
  have hu_norm := summable_norm_prod_pow_smul_of_le hfρ hy.le
  have hv_norm := summable_norm_prod_pow_smul_of_le hgρ hy.le
  exact hasSum_prod_pow_smul_sum_Iic_smul hu hv hu_norm hv_norm

/-- **Product rule for algebra-valued analytic functions**: the Taylor coefficient of `f * g` at
`α` is `∑ β ∈ Iic α, mvTaylorCoeff f x β * mvTaylorCoeff g x (α - β)`. -/
@[to_fun mvTaylorCoeff_fun_mul]
theorem mvTaylorCoeff_mul [DecidableEq ι] {f g : (ι → 𝕜) → A} {x : ι → 𝕜}
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) (α : ι → ℕ) :
    mvTaylorCoeff (f * g) x α =
      ∑ β ∈ Iic α, mvTaylorCoeff f x β * mvTaylorCoeff g x (α - β) :=
  hf.mvTaylorCoeff_smul hg α

end Algebra

end AnalyticAt

/-- Postcomposition with a continuous linear map commutes with `mvTaylorCoeff` for functions
analytic at `x`. -/
@[to_fun ContinuousLinearMap.mvTaylorCoeff_fun_comp_left]
theorem ContinuousLinearMap.mvTaylorCoeff_comp_left
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (g : F →L[𝕜] G) {f : (ι → 𝕜) → F} {x : ι → 𝕜} (hf : AnalyticAt 𝕜 f x) (α : ι → ℕ) :
    TauCeti.mvTaylorCoeff (g ∘ f) x α = g (TauCeti.mvTaylorCoeff f x α) := by
  obtain ⟨p, r, hp⟩ := hf
  rw [(g.comp_hasFPowerSeriesOnBall hp).mvTaylorCoeff_eq, hp.mvTaylorCoeff_eq,
    g.mvCoeff_compFormalMultilinearSeries]

/-- Postcomposition with a continuous linear equivalence commutes with `mvTaylorCoeff`
unconditionally (whether or not `f` is analytic at `x`). -/
@[to_fun (attr := simp) ContinuousLinearEquiv.mvTaylorCoeff_fun_comp_left, simp]
theorem ContinuousLinearEquiv.mvTaylorCoeff_comp_left
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (g : F ≃L[𝕜] G) (f : (ι → 𝕜) → F) (x : ι → 𝕜) (α : ι → ℕ) :
    TauCeti.mvTaylorCoeff (g ∘ f) x α = g (TauCeti.mvTaylorCoeff f x α) := by
  by_cases hf : AnalyticAt 𝕜 f x
  · exact (g : F →L[𝕜] G).mvTaylorCoeff_comp_left hf α
  · have hgf : ¬ AnalyticAt 𝕜 (g ∘ f) x := fun h ↦ hf <|
      (((g.symm : G →L[𝕜] F).analyticAt _).comp h).congr (Eventually.of_forall fun y ↦ by simp)
    rw [TauCeti.mvTaylorCoeff_of_not_analyticAt hgf, TauCeti.mvTaylorCoeff_of_not_analyticAt hf,
      map_zero]

/-- **Linear change of variables preserves vanishing in each total degree**: if `G` is analytic at
`A x` for a continuous linear map `A : (κ → 𝕜) →L[𝕜] (ι → 𝕜)` and every Taylor coefficient of `G`
at `A x` of total degree `k` vanishes, then every Taylor coefficient of `G ∘ A` at `x` of total
degree `k` vanishes. -/
theorem ContinuousLinearMap.mvTaylorCoeff_comp_eq_zero {κ : Type*} [Fintype κ] {G : (ι → 𝕜) → F}
    (A : (κ → 𝕜) →L[𝕜] (ι → 𝕜)) {x : κ → 𝕜} (hG : AnalyticAt 𝕜 G (A x)) {k : ℕ}
    (h : ∀ α : ι → ℕ, ∑ i, α i = k → TauCeti.mvTaylorCoeff G (A x) α = 0) :
    ∀ β : κ → ℕ, ∑ j, β j = k → TauCeti.mvTaylorCoeff (G ∘ A) x β = 0 := by
  obtain ⟨p, hp⟩ := hG
  intro β hβ
  rw [hp.compContinuousLinearMap.mvTaylorCoeff_eq]
  exact p.mvCoeff_compContinuousLinearMap_eq_zero A
    (fun α hα ↦ by rw [← hp.mvTaylorCoeff_eq]; exact h α hα) β hβ
