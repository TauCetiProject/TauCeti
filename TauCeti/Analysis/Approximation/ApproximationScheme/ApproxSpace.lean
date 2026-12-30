/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.ApproximationScheme.ApproxNorm
public import TauCeti.Analysis.Approximation.QuasiENorm.Complete
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Approximation spaces

For an approximation scheme `A` for a quasi-norm `N` on `X`, a smoothness `s : ℝ` and an exponent
`0 < q ≤ ∞`, Pietsch's *approximation space* `A^s_q` (`TauCeti.ApproximationScheme.approxSpace`)
consists of the `f : X` whose errors of best approximation `E_n(f)` decay so fast that the
approximation quasi-norm `‖((n + 1)^{s - 1/q} E_n(f))_{n ≥ 0}‖_{ℓ_q}`
(`TauCeti.ApproximationScheme.approxNorm`) is finite.

The approximation quasi-norm is a quasi-norm on `X`
(`TauCeti.ApproximationScheme.approxQuasiENorm`), with a quasi-triangle constant at most
`C * N.K`, where `C` depends only on `s` and `q`; so `A^s_q`, the set of elements at which it is
finite, is a submodule.

The space contains every level of the scheme, and for `s > 0` its elements are limits, for `N`, of
approximants. If `N` is complete then so is the approximation quasi-norm: this rests on a Fatou
property, that the approximation quasi-norm of a limit for `N` is at most `N.K` times any bound for
the approximation quasi-norms along the sequence.

## Main definitions

* `TauCeti.ApproximationScheme.approxQuasiENorm`: the approximation quasi-norm, as a
  `TauCeti.QuasiENorm`.
* `TauCeti.ApproximationScheme.approxSpace`: the approximation space `A^s_q`, as a submodule.

## Main results

* `TauCeti.ApproximationScheme.exists_K_approxQuasiENorm_le`: the quasi-triangle constant of the
  approximation quasi-norm is at most `C * N.K`, with `C` depending only on `s` and `q`.
* `TauCeti.ApproximationScheme.level_subset_approxSpace` and
  `TauCeti.ApproximationScheme.approxSpace_le_finiteSubmodule`: `A^s_q` contains every level and
  consists of elements of finite quasi-norm.
* `TauCeti.ApproximationScheme.tendsto_approxError_atTop_zero_of_mem_approxSpace` and
  `TauCeti.ApproximationScheme.approxSpace_subset_closure`: for `s > 0`, `E_n(f) → 0` for every
  `f` in `A^s_q`; in a seminormed space, `A^s_q` lies in the closure of `⋃ n, A.level n`.
* `TauCeti.ApproximationScheme.approxNorm_le_K_mul_of_tendsto`: the Fatou property.
* `TauCeti.ApproximationScheme.isComplete_approxQuasiENorm`: if `N` is complete, so is the
  approximation quasi-norm.

## References

* A. Pietsch, *Approximation spaces*, J. Approx. Theory 32 (1981), 115–134.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer,
  1993, Chapter 7.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Topology
open scoped ENNReal NNReal

namespace TauCeti

namespace ApproximationScheme

section QuasiENorm

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {N : QuasiENorm 𝕜 X}
  (A : ApproximationScheme N)

/-! ### The approximation quasi-norm is a quasi-norm -/

/-- **The approximation quasi-norm** `‖((n + 1)^{s - 1/q} E_n(f))_{n ≥ 0}‖_{ℓ_q}`
(`TauCeti.ApproximationScheme.approxNorm`), as a quasi-norm on `X`. Its quasi-triangle constant is
estimated in `TauCeti.ApproximationScheme.exists_K_approxQuasiENorm_le`. -/
def approxQuasiENorm (s : ℝ) (q : ℝ≥0∞) : QuasiENorm 𝕜 X where
  toFun := A.approxNorm s q
  map_smul' := A.approxNorm_smul s q
  exists_add_le' := by
    obtain ⟨C, hC⟩ := exists_approxNorm_add_le s q
    exact ⟨C * N.K, fun f g ↦ by simpa using hC A f g⟩

@[simp]
theorem approxQuasiENorm_apply (s : ℝ) (q : ℝ≥0∞) (f : X) :
    A.approxQuasiENorm s q f = A.approxNorm s q f :=
  (rfl)

/-- For every real `s` and every exponent `q` there is a constant `C`, depending only on `s` and
`q`, such that the quasi-triangle constant of the approximation quasi-norm of any approximation
scheme for any quasi-norm `N` is at most `C * N.K`. -/
theorem exists_K_approxQuasiENorm_le (s : ℝ) (q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N : QuasiENorm 𝕜 X} (A : ApproximationScheme N),
      (A.approxQuasiENorm s q).K ≤ C * N.K := by
  obtain ⟨C, hC⟩ := exists_approxNorm_add_le s q
  refine ⟨max 1 C, fun {_ _} _ _ _ {N} A ↦ ?_⟩
  rw [← ENNReal.coe_le_coe]
  refine (A.approxQuasiENorm s q).K_le ?_ fun f g ↦ ?_
  · exact_mod_cast one_le_mul (le_max_left 1 C) N.one_le_K
  · simp only [approxQuasiENorm_apply]
    refine (hC A f g).trans ?_
    push_cast
    gcongr
    exact le_max_right _ _

/-- For `q ≠ 0`, the approximation quasi-norm of a scheme for a definite quasi-norm is definite. -/
theorem isDefinite_approxQuasiENorm (hN : N.IsDefinite) (s : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) :
    (A.approxQuasiENorm s q).IsDefinite := QuasiENorm.isDefinite_iff _ |>.2 fun f hf ↦
  hN.eq_zero <| nonpos_iff_eq_zero.1 <| (A.le_approxNorm s hq f).trans_eq <|
    (A.approxQuasiENorm_apply s q f).symm.trans hf

/-! ### The approximation space -/

/-- **Pietsch's approximation space** `A^s_q`: the submodule of the `f : X` whose approximation
quasi-norm `‖((n + 1)^{s - 1/q} E_n(f))_{n ≥ 0}‖_{ℓ_q}` is finite. -/
def approxSpace (s : ℝ) (q : ℝ≥0∞) : Submodule 𝕜 X :=
  (A.approxQuasiENorm s q).finiteSubmodule

/-- The approximation space is the submodule of elements of finite approximation quasi-norm. -/
@[simp]
theorem finiteSubmodule_approxQuasiENorm (s : ℝ) (q : ℝ≥0∞) :
    (A.approxQuasiENorm s q).finiteSubmodule = A.approxSpace s q :=
  (rfl)

variable {A} {s : ℝ} {q : ℝ≥0∞} {f : X}

@[simp]
theorem mem_approxSpace_iff : f ∈ A.approxSpace s q ↔ A.approxNorm s q f < ∞ := by
  rw [← finiteSubmodule_approxQuasiENorm, QuasiENorm.mem_finiteSubmodule, approxQuasiENorm_apply]

/-- For `q ≠ 0`, the approximation space is also the finiteness domain of the dyadic approximation
quasi-norm. -/
theorem mem_approxSpace_iff_approxNormDyadic_lt_top (hq : q ≠ 0) :
    f ∈ A.approxSpace s q ↔ A.approxNormDyadic s q f < ∞ :=
  mem_approxSpace_iff.trans (A.approxNorm_lt_top_iff_approxNormDyadic_lt_top s hq f)

variable (A)

/-- For `q ≠ 0`, the elements of an approximation space have finite quasi-norm. -/
theorem approxSpace_le_finiteSubmodule (s : ℝ) (hq : q ≠ 0) :
    A.approxSpace s q ≤ N.finiteSubmodule := fun f hf ↦
  N.mem_finiteSubmodule.2 ((A.le_approxNorm s hq f).trans_lt (mem_approxSpace_iff.1 hf))

/-- At `s = 0` and `q = ∞`, the approximation space consists of all elements of finite
quasi-norm. -/
@[simp]
theorem approxSpace_zero_top : A.approxSpace 0 ∞ = N.finiteSubmodule := by
  ext f
  simp

/-- At the exponent `q = 0`, where the approximation quasi-norm vanishes, the approximation space is
all of `X`. -/
@[simp]
theorem approxSpace_exponent_zero (s : ℝ) : A.approxSpace s 0 = ⊤ := by
  ext f
  simp

/-- An approximation space contains every level of the scheme. -/
theorem level_subset_approxSpace (s : ℝ) (q : ℝ≥0∞) (n : ℕ) :
    A.level n ⊆ (A.approxSpace s q : Set X) := by
  intro f hf
  have hN : N f < ∞ := N.mem_finiteSubmodule.1 (A.level_subset_finiteSubmodule n hf)
  -- the errors vanish from index `n` on, and before `n` the weighted errors are at most `c`
  set c : ℝ≥0∞ := ∑ m ∈ Finset.range n, ((m : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * N f
  have hc : c < ∞ := ENNReal.sum_lt_top.2 fun m _ ↦ by finiteness
  have hle (m : ℕ) : ((m : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * A.approxError m f ≤
      (Finset.range n : Set ℕ).indicator (fun _ ↦ c) m := by
    by_cases hm : m ∈ Finset.range n
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hm)]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hm)
      gcongr
      exact A.approxError_le_self m f
    · rw [A.approxError_eq_zero_of_mem
        (A.monotone_level (not_lt.1 (Finset.mem_range.not.1 hm)) hf), mul_zero]
      exact zero_le
  rw [SetLike.mem_coe, mem_approxSpace_iff, approxNorm_def]
  calc eLpNorm (fun m : ℕ ↦ ((m : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * A.approxError m f) q count
      ≤ eLpNorm ((Finset.range n : Set ℕ).indicator fun _ ↦ c) q count :=
        eLpNorm_mono_eNorm .of_discrete (by simpa only [eNorm_eq_self] using hle)
    _ ≤ ‖c‖ₑ * count (Finset.range n : Set ℕ) ^ (1 / q.toReal) :=
        eLpNorm_indicator_const_le _ _ (Finset.measurableSet _).nullMeasurableSet
    _ < ∞ := ENNReal.mul_lt_top hc (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp))

/-- For `s > 0` and `q ≠ 0`, the errors of best approximation of an element of the approximation
space `A^s_q` tend to `0`: it is a limit of approximants, in the sense of
`TauCeti.ApproximationScheme.tendsto_approxError_atTop_zero_iff`. -/
theorem tendsto_approxError_atTop_zero_of_mem_approxSpace (hs : 0 < s) (hq : q ≠ 0)
    (hf : f ∈ A.approxSpace s q) : Tendsto (fun n ↦ A.approxError n f) atTop (𝓝 0) := by
  set M := A.approxNormDyadic s q f
  have hMtop : M < ∞ := (mem_approxSpace_iff_approxNormDyadic_lt_top hq).1 hf
  have hle (k : ℕ) : A.approxError (2 ^ k) f ≤ M * ((2 : ℝ≥0∞) ^ (-s)) ^ k := by
    have h := A.two_rpow_mul_approxError_le_approxNormDyadic s hq f k
    rw [ENNReal.rpow_neg, ← ENNReal.inv_pow, ← ENNReal.rpow_mul_natCast, ← div_eq_mul_inv]
    refine (ENNReal.le_div_iff_mul_le (.inl ?_) (.inl ?_)).2 (by rwa [mul_comm])
    · simp
    · finiteness
  have hgeom : Tendsto (fun k : ℕ ↦ M * ((2 : ℝ≥0∞) ^ (-s)) ^ k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.rpow_lt_one_of_one_lt_of_neg ENNReal.one_lt_two (by simpa using hs))) (.inr hMtop.ne)
  rw [ENNReal.tendsto_atTop_zero_iff_lt_of_antitone (A.approxError_antitone f)]
  intro ε hε
  obtain ⟨k, hk⟩ := (hgeom.eventually_lt_const hε).exists
  exact ⟨2 ^ k, (hle k).trans_lt hk⟩

/-! ### Completeness -/

/-- **The Fatou property of the approximation quasi-norm.** If `x i` converges to `y` for the
quasi-norm `N` and the approximation quasi-norms of the `x i` are frequently at most `R`, then the
approximation quasi-norm of `y` is at most `K * R`, with `K` the quasi-triangle constant of `N`. -/
theorem approxNorm_le_K_mul_of_tendsto {ι : Type*} {u : Filter ι} {x : ι → X} {y : X} {R : ℝ≥0∞}
    (hx : Tendsto (fun i ↦ N (x i - y)) u (𝓝 0))
    (hR : ∃ᶠ i in u, A.approxNorm s q (x i) ≤ R) : A.approxNorm s q y ≤ N.K * R := by
  -- the coarsest filter along which `N (x i - y)` tends to `0` is countably generated
  replace hR := hR.filter_mono hx.le_comap
  replace hx : Tendsto (fun i ↦ N (x i - y)) (comap (fun i ↦ N (x i - y)) (𝓝 0)) (𝓝 0) :=
    tendsto_comap
  have hK : Tendsto (fun i ↦ N.K * N (x i - y)) (comap (fun i ↦ N (x i - y)) (𝓝 0)) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hx (.inr ENNReal.coe_ne_top)
  -- `E_n(y) - K N (x i - y)` tends to `E_n(y)` and is at most `K E_n(x i)`
  rw [approxNorm_def]
  refine eLpNorm_ennreal_le_of_ae_tendsto
      (u := comap (fun i ↦ N (x i - y)) (𝓝 0)) (f := fun i (n : ℕ) ↦
      ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * (A.approxError n y - N.K * N (x i - y)))
    (fun _ ↦ .of_discrete) (.of_forall fun n ↦ ?_) (hR.mono fun i hi ↦ ?_)
  · refine ENNReal.Tendsto.const_mul ?_ (.inr (by finiteness))
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hK (.inr ENNReal.zero_ne_top)
  · calc eLpNorm (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) *
          (A.approxError n y - N.K * N (x i - y))) q count
        ≤ eLpNorm (fun n : ℕ ↦ N.K * (((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) *
          A.approxError n (x i))) q count := by
          refine eLpNorm_mono_eNorm .of_discrete fun n ↦ ?_
          simp only [eNorm_eq_self]
          rw [mul_left_comm]
          gcongr
          rw [tsub_le_iff_right, ← mul_add, N.map_sub_rev]
          exact A.approxError_le_mul_add n y (x i)
      _ = N.K * A.approxNorm s q (x i) := by
          rw [approxNorm_def]
          exact eLpNorm_const_mul_ennreal .of_discrete
      _ ≤ N.K * R := by gcongr

/-- **Approximation spaces are complete.** If the quasi-norm `N` is complete, then the
approximation quasi-norm is complete; equivalently, by
`TauCeti.QuasiENorm.isComplete_iff_forall_finiteSubmodule` and
`TauCeti.ApproximationScheme.finiteSubmodule_approxQuasiENorm`, every Cauchy sequence in the
approximation space `A^s_q` converges in `A^s_q`. -/
theorem isComplete_approxQuasiENorm (hN : N.IsComplete) (s : ℝ) (q : ℝ≥0∞) :
    (A.approxQuasiENorm s q).IsComplete := by
  refine QuasiENorm.isComplete_iff.2 fun x hx ↦ ?_
  simp only [approxQuasiENorm_apply] at hx ⊢
  -- at `q = 0` the approximation quasi-norm vanishes identically
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp⟩
  -- the sequence is Cauchy for `N`, hence converges for `N`
  obtain ⟨y, hy⟩ := hN.exists_tendsto <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hx (fun _ ↦ zero_le) fun _ ↦ A.le_approxNorm s hq _
  refine ⟨y, ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop_prod_self.1
    (hx.eventually_le_const (ENNReal.div_pos hε.ne' (ENNReal.coe_ne_top (r := N.K))))
  filter_upwards [eventually_ge_atTop M] with n hn
  -- `x n - x m` converges to `x n - y` for `N` as `m → ∞`
  have hlim : Tendsto (fun m ↦ N (x n - x m - (x n - y))) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_left, N.map_sub_rev y] using hy
  refine (A.approxNorm_le_K_mul_of_tendsto hlim ?_).trans ENNReal.mul_div_le
  exact ((eventually_ge_atTop M).mono fun m hm ↦ hM n m hn hm).frequently

end QuasiENorm

section ENorm

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [NormSMulClass 𝕜 E] (A : ApproximationScheme (QuasiENorm.ofENorm 𝕜 E))

/-- In a seminormed space, for `s > 0` and `q ≠ 0`, the approximation space `A^s_q` lies in the
closure of `⋃ n, A.level n`. -/
theorem approxSpace_subset_closure {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} (hq : q ≠ 0) :
    (A.approxSpace s q : Set E) ⊆ closure (⋃ n, A.level n) := fun f hf ↦
  (A.tendsto_approxError_atTop_zero_iff_mem_closure f).1
    (A.tendsto_approxError_atTop_zero_of_mem_approxSpace hs hq hf)

end ENorm

end ApproximationScheme

end TauCeti
