/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Admissible.ClassC
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Derivative

import TauCeti.NumberTheory.Padics.Basic

/-!
# The Amice–Vélu–Vishik theorem

Let `K` be a complete ultrametric nontrivially normed field with a contractive `ℤ_p`-algebra
structure, `r` a real number and `N` a natural number or `∞` with `⌊r⌋ ≤ N`, that is, `r < N + 1`.
The *Amice–Vélu–Vishik theorem* says that a distribution of order `r` on `ℤ_p` is the same as a
linear form `μ` on the locally polynomial functions of degree at most `N` with

`‖∫_{a + pʰℤ_p} ((x - a) / pʰ)ᵏ μ‖ ≤ C p ^ (r h)`   for all levels `h`, discs `a + pʰℤ_p` and
degrees `k ≤ N`.

Such a form extends to exactly one `r`-admissible distribution
(`TauCeti.LocallyAnalyticDistribution.existsUnique_mem_admissible_iff`) and, for `r ≥ 0`, to exactly
one continuous linear functional on the Banach space `C^r(ℤ_p, K)`
(`TauCeti.LocallyAnalyticDistribution.existsUnique_classC_extension_iff`). This is how `p`-adic
`L`-functions of non-ordinary forms are constructed: only the moments of degree at most `N`, for a
finite `N`, are given on each disc, and the growth condition produces all the others.

Both halves rest on Taylor expansion. Let `f` be analytic on the discs of level `h`, and let `f_l`
be the locally polynomial function given on each disc of level `l ≥ h` by the Taylor polynomial of
`f` of degree `d = max(0, ⌊r⌋)`. Then `f - f_l` has norm `O(p ^ (-(l - h) (d + 1)))` in `LA_l(K)`,
which is negligible against `p ^ (r l)` as `r < d + 1`. For `r ≥ 0` it follows that `f_l` tends to
`f` in `C^r(ℤ_p, K)`, so the locally polynomial functions of degree at most `d` are dense there
(`TauCeti.LocallyAnalytic.dense_map_toClassC_locallyPolynomial`) and determine a distribution of
order `r`, which extends continuously to `C^r(ℤ_p, K)`; only the zero distribution has negative
order. Conversely, for a linear form `μ` with the growth above the same estimate shows that the
generalized Riemann sums `μ(f_l)` converge, and their limit is the extension.

The threshold is sharp when `K` is moreover a normed `ℚ_p`-algebra, hence of characteristic zero.
For a nonzero distribution `μ` of order `0`, that is, a nonzero bounded measure, the `n`-th
transpose derivative `dⁿμ : f ↦ μ(f⁽ⁿ⁾)` is nonzero and kills every locally polynomial function of
degree less than `n`, and it has order exactly `n`
(`TauCeti.LocallyAnalyticDistribution.iterate_derivative_mem_admissible_iff`). For `n = N + 1` this
is a nonzero distribution of order `N + 1` vanishing on the locally polynomial functions of degree
at most `N`. The simplest example is `dⁿδ₀ : f ↦ f⁽ⁿ⁾(0)`, the case `μ = 1`, whose Amice transform
is `log (1 + T) ^ n` (`TauCeti.LocallyAnalyticDistribution.amiceTransform_iterate_derivative`).

## Main results

* `TauCeti.LocallyAnalyticDistribution.eq_of_mem_admissible_of_eqOn_locallyPolynomial`: two
  `r`-admissible distributions that agree on the locally polynomial functions of degree at most `N`
  are equal, for `⌊r⌋ ≤ N`.
* `TauCeti.LocallyAnalyticDistribution.existsUnique_mem_admissible_iff`: the
  **Amice–Vélu–Vishik theorem**.
* `TauCeti.LocallyAnalyticDistribution.existsUnique_classC_extension_iff`: the same theorem for
  functionals on `C^r(ℤ_p, K)`.
* `TauCeti.LocallyAnalyticDistribution.coe_iterate_derivative_apply_eq_zero` and
  `TauCeti.LocallyAnalyticDistribution.iterate_derivative_mem_admissible_iff`: the `n`-th
  derivatives of nonzero bounded measures, such as `dⁿδ₀`, show that the threshold is sharp.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), Theorem II.3.2 and its
  proof.
* Y. Amice and J. Vélu, *Distributions p-adiques associées aux séries de Hecke*, Astérisque 24–25
  (1975), 119–131.
* M. M. Vishik, *Non-archimedean measures connected with Dirichlet series*, Math. USSR Sb. 28
  (1976), 216–228.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

variable {r : ℝ} {N : ℕ∞} {μ ν : LocallyAnalyticDistribution p K}

/-! ### Uniqueness -/

/-- **A distribution of order `r` is determined by its Taylor polynomials.** An `r`-admissible
distribution vanishing on the locally polynomial functions of degree at most `N` is zero, if
`⌊r⌋ ≤ N`. -/
theorem eq_zero_of_mem_admissible_of_forall_locallyPolynomial (hN : (⌊r⌋₊ : ℕ∞) ≤ N)
    (hμ : μ ∈ admissible p K r)
    (h0 : ∀ f ∈ locallyPolynomial p K K N, (μ : Module.Dual K (LocallyAnalytic p K K)) f = 0) :
    μ = 0 := by
  obtain hr | hr := lt_or_ge r 0
  · rwa [admissible_eq_bot_of_neg hr, Submodule.mem_bot] at hμ
  lift r to ℝ≥0 using hr
  rw [show ⌊(r : ℝ)⌋₊ = ⌊r⌋₊ from Nonneg.nat_floor_coe r] at hN
  -- `μ` extends to a continuous functional on `C^r`, where these functions are dense.
  obtain ⟨L, rfl⟩ := exists_ofClassCDual_eq hμ
  have hL : ⇑L = ⇑(0 : ClassC p K r →L[K] K) :=
    L.continuous.ext_on (dense_map_toClassC_locallyPolynomial p K K hN) continuous_zero <| by
      rintro _ ⟨f, hf, rfl⟩
      simpa using h0 f hf
  rw [DFunLike.coe_injective hL, map_zero]

/-- **Uniqueness in the Amice–Vélu–Vishik theorem.** Two `r`-admissible distributions that agree on
the locally polynomial functions of degree at most `N` are equal, if `⌊r⌋ ≤ N`. -/
theorem eq_of_mem_admissible_of_eqOn_locallyPolynomial (hN : (⌊r⌋₊ : ℕ∞) ≤ N)
    (hμ : μ ∈ admissible p K r) (hν : ν ∈ admissible p K r)
    (h : Set.EqOn (μ : Module.Dual K (LocallyAnalytic p K K))
      (ν : Module.Dual K (LocallyAnalytic p K K)) (locallyPolynomial p K K N)) : μ = ν :=
  sub_eq_zero.mp <| eq_zero_of_mem_admissible_of_forall_locallyPolynomial hN (sub_mem hμ hν)
    fun f hf ↦ by simpa using sub_eq_zero.mpr (h hf)

/-! ### Existence -/

section Extension

variable {φ : Module.Dual K (LocallyAnalytic p K K)} {C : ℝ} {d : ℕ}

/-- A linear form of growth `C p ^ (r h)` on the coordinate functions of degree at most `d` has norm
at most `C p ^ (r h)` on the polynomial vectors of degree at most `d` of the stage `LA_h`. -/
private theorem norm_apply_ofStage_polynomialTruncation_le
    (hC : ∀ (h : ℕ) (a : ZMod (p ^ h)) (k : ℕ), k ≤ d →
      ‖φ (ofStage K h (ZeroAtInftyContinuousMap.single (a, k) 1))‖ ≤ C * (p : ℝ) ^ (r * h))
    {h : ℕ} (c : AnalyticStage p h K) :
    ‖φ (ofStage K h (polynomialTruncation K d c))‖ ≤ C * (p : ℝ) ^ (r * h) * ‖c‖ := by
  classical
  have hC0 : 0 ≤ C * (p : ℝ) ^ (r * h) := (norm_nonneg _).trans (hC h 0 0 (Nat.zero_le d))
  rw [polynomialTruncation_eq_sum, map_sum, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
  have hi' : i.2 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hi).2)
  rw [← ZeroAtInftyContinuousMap.smul_single_one, map_smul, map_smul, norm_smul, mul_comm]
  exact mul_le_mul (hC h i.1 i.2 hi') (c.norm_coe_le_norm i) (norm_nonneg _) hC0

variable (φ d) in
/-- The generalized Riemann sum of level `l` of a function `f` of level `h`: the value of `φ` on
the locally polynomial function given on each disc of level `l` by the Taylor polynomial of `f` of
degree `d`. It is `0` for `l < h`, where the Taylor polynomials are not defined. -/
private noncomputable def riemannSum (h l : ℕ) : AnalyticStage p h K →ₗ[K] K :=
  if hl : h ≤ l then
    φ ∘ₗ ofStage K l ∘ₗ (polynomialTruncation K d ∘L transitionLE K hl).toLinearMap
  else 0

private theorem riemannSum_apply {h l : ℕ} (hl : h ≤ l) (c : AnalyticStage p h K) :
    riemannSum φ d h l c = φ (ofStage K l (polynomialTruncation K d (transitionLE K hl c))) := by
  simp [riemannSum, hl]

/-- Consecutive Riemann sums differ by a term of a geometric sequence. -/
private theorem norm_riemannSum_succ_sub_le
    (hC : ∀ (h : ℕ) (a : ZMod (p ^ h)) (k : ℕ), k ≤ d →
      ‖φ (ofStage K h (ZeroAtInftyContinuousMap.single (a, k) 1))‖ ≤ C * (p : ℝ) ^ (r * h))
    {h : ℕ} (c : AnalyticStage p h K) (m : ℕ) :
    ‖riemannSum φ d h (m + 1 + h) c - riemannSum φ d h (m + h) c‖ ≤
      C * (p : ℝ) ^ r * (p : ℝ) ^ (r * h) * ‖c‖ * ((p : ℝ) ^ (r - (d + 1))) ^ m := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0 0 (Nat.zero_le d))
  have hp0 : (0 : ℝ) < p := natCast_p_pos
  have hl : h ≤ m + h := Nat.le_add_left h m
  rw [Nat.add_right_comm, riemannSum_apply (hl.trans (Nat.le_succ _)), riemannSum_apply hl]
  set T := transitionLE K hl c with hT
  -- The Taylor polynomials of level `m + h` are unchanged by re-expansion and truncation, so the
  -- difference is a Riemann sum of level `m + h + 1` of the Taylor remainder of level `m + h`.
  have hstep : ofStage K (m + h) (polynomialTruncation K d T) =
      ofStage K (m + h + 1) (polynomialTruncation K d
        (transition K (polynomialTruncation K d T))) := by
    rw [(polynomialTruncation_eq_self_iff K _).mpr
      (transition_mem_polynomialSubmodule K (polynomialTruncation_mem K T)), ofStage_transition]
  rw [hstep, ← transition_transitionLE K hl, ← hT, ← map_sub, ← map_sub, ← map_sub, ← map_sub]
  refine (norm_apply_ofStage_polynomialTruncation_le hC _).trans ?_
  have hrem := rpow_mul_norm_transitionLE_sub_polynomialTruncation_le K r hl d c
  rw [Nat.add_sub_cancel] at hrem
  calc C * (p : ℝ) ^ (r * (m + h + 1 : ℕ)) * ‖transition K (T - polynomialTruncation K d T)‖
      ≤ C * (p : ℝ) ^ (r * (m + h + 1 : ℕ)) * ‖T - polynomialTruncation K d T‖ :=
        mul_le_mul_of_nonneg_left (norm_transition_le K _) (by positivity)
    _ = C * (p : ℝ) ^ r * ((p : ℝ) ^ (r * (m + h : ℕ)) * ‖T - polynomialTruncation K d T‖) := by
        rw [Nat.cast_succ, mul_add, mul_one, Real.rpow_add hp0]
        ring
    _ ≤ C * (p : ℝ) ^ r *
          ((p : ℝ) ^ (r * h) * ((p : ℝ) ^ (r - (d + 1))) ^ m * ‖c‖) :=
        mul_le_mul_of_nonneg_left hrem (by positivity)
    _ = _ := by ring

/-- For `r < d + 1` the Riemann sums of a linear form of growth `O(p ^ (r h))` converge on every
stage `LA_h`, to a continuous linear functional of norm `O(p ^ (r h))` uniformly in `h`. -/
private theorem exists_tendsto_riemannSum (hr : r < d + 1)
    (hC : ∀ (h : ℕ) (a : ZMod (p ^ h)) (k : ℕ), k ≤ d →
      ‖φ (ofStage K h (ZeroAtInftyContinuousMap.single (a, k) 1))‖ ≤ C * (p : ℝ) ^ (r * h))
    (h : ℕ) : ∃ L : AnalyticStage p h K →L[K] K,
      (∀ c, Tendsto (fun l ↦ riemannSum φ d h l c) atTop (𝓝 (L c))) ∧
        ‖L‖ ≤ C * max 1 ((p : ℝ) ^ r) * (p : ℝ) ^ (r * h) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0 0 (Nat.zero_le d))
  have hq : (p : ℝ) ^ (r - (d + 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_natCast_p (sub_neg.mpr hr)
  -- The Riemann sums are Cauchy, since their differences are geometric.
  have hlim (c : AnalyticStage p h K) :
      ∃ y, Tendsto (fun l ↦ riemannSum φ d h l c) atTop (𝓝 y) := by
    refine (cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _
      (C * (p : ℝ) ^ r * (p : ℝ) ^ (r * h) * ‖c‖) hq fun m ↦ ?_)).imp
        fun y hy ↦ (tendsto_add_atTop_iff_nat h).mp hy
    rw [dist_comm, dist_eq_norm]
    exact norm_riemannSum_succ_sub_le hC c m
  choose L hL using hlim
  -- By the ultrametric inequality they are bounded by the first one and their differences.
  have hbound (c : AnalyticStage p h K) (m : ℕ) : ‖riemannSum φ d h (m + h) c‖ ≤
      C * max 1 ((p : ℝ) ^ r) * (p : ℝ) ^ (r * h) * ‖c‖ := by
    induction m with
    | zero =>
      rw [Nat.zero_add, riemannSum_apply le_rfl, transitionLE_self, ContinuousLinearMap.id_apply]
      refine (norm_apply_ofStage_polynomialTruncation_le hC c).trans ?_
      gcongr
      exact le_mul_of_one_le_right hC0 (le_max_left _ _)
    | succ m ih =>
      rw [← sub_add_cancel (riemannSum φ d h (m + 1 + h) c) (riemannSum φ d h (m + h) c)]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
      refine (norm_riemannSum_succ_sub_le hC c m).trans
        ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hq.le)).trans ?_)
      gcongr
      exact le_max_right _ _
  refine ⟨LinearMap.mkContinuous (linearMapOfTendsto L (fun l ↦ riemannSum φ d h l)
    (tendsto_pi_nhds.mpr hL)) _ fun c ↦ ?_, hL, LinearMap.mkContinuous_norm_le _ (by positivity) _⟩
  exact le_of_tendsto' ((tendsto_add_atTop_iff_nat h).mpr (hL c)).norm (hbound c)

/-- A linear form on the locally analytic functions with growth `O(p ^ (r h))` on the coordinate
functions of degree at most `d`, where `r < d + 1`, agrees with an `r`-admissible distribution on
the locally polynomial functions of degree at most `d`. -/
private theorem exists_mem_admissible_eqOn (hr : r < d + 1)
    (hC : ∀ (h : ℕ) (a : ZMod (p ^ h)) (k : ℕ), k ≤ d →
      ‖φ (ofStage K h (ZeroAtInftyContinuousMap.single (a, k) 1))‖ ≤ C * (p : ℝ) ^ (r * h)) :
    ∃ μ ∈ admissible p K r, Set.EqOn (μ : Module.Dual K (LocallyAnalytic p K K)) φ
      (locallyPolynomial p K K d) := by
  choose L hL hLC using exists_tendsto_riemannSum hr hC
  -- The limits are compatible with re-expansion, as the Riemann sums are.
  have hcompat : L ∈ compatibleStageFunctionals p K := by
    refine mem_compatibleStageFunctionals_iff.mpr fun h ↦ ContinuousLinearMap.ext fun c ↦ ?_
    refine tendsto_nhds_unique (hL (h + 1) (transition K c)) ((hL h c).congr' ?_)
    filter_upwards [eventually_ge_atTop (h + 1)] with l hl
    rw [riemannSum_apply hl, riemannSum_apply ((Nat.le_succ h).trans hl), transitionLE_transition]
  refine ⟨stagesEquiv.symm ⟨L, hcompat⟩,
    mem_admissible_iff.mpr ⟨C * max 1 ((p : ℝ) ^ r), fun h ↦ ?_⟩, ?_⟩
  · simpa using hLC h
  · intro f hf
    obtain ⟨h, k, hk, c, hc, rfl⟩ := mem_locallyPolynomial_iff.mp hf
    rw [coe_stagesEquiv_symm_apply_ofStage]
    -- The Riemann sums of a locally polynomial function are constant.
    refine tendsto_nhds_unique (hL h c) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop h] with l hl
    rw [riemannSum_apply hl, (polynomialTruncation_eq_self_iff K _).mpr
      (polynomialSubmodule_mono K (Nat.cast_le.mp hk)
        (transitionLE_mem_polynomialSubmodule K hl hc)), ofStage_transitionLE]

end Extension

/-- **The Amice–Vélu–Vishik theorem.** Let `⌊r⌋ ≤ N`, that is, `r < N + 1`, and let `μ` be a linear
form on the locally polynomial functions of degree at most `N` on `ℤ_p`. Then `μ` extends to a
unique `r`-admissible distribution exactly when its values on the coordinate functions of degree
`k ≤ N`, the integrals `∫_{a + pʰℤ_p} ((x - a) / pʰ)ᵏ μ`, are `O(p ^ (r h))` uniformly in the disc
and the degree. -/
theorem existsUnique_mem_admissible_iff (hN : (⌊r⌋₊ : ℕ∞) ≤ N)
    (μ : Module.Dual K (locallyPolynomial p K K N)) :
    (∃! ν : LocallyAnalyticDistribution p K, ν ∈ admissible p K r ∧
      ∀ f : locallyPolynomial p K K N, (ν : Module.Dual K (LocallyAnalytic p K K)) f = μ f) ↔
    ∃ C, ∀ (h : ℕ) (a : ZMod (p ^ h)) (k : ℕ) (hk : (k : ℕ∞) ≤ N),
      ‖μ ⟨ofStage K h (ZeroAtInftyContinuousMap.single (a, k) 1),
        ofStage_single_mem_locallyPolynomial hk a 1⟩‖ ≤ C * (p : ℝ) ^ (r * h) := by
  constructor
  · rintro ⟨ν, ⟨hν, hνμ⟩, -⟩
    obtain ⟨C, hC⟩ := mem_admissible_iff_norm_apply_ofStage_single_le.mp hν
    exact ⟨C, fun h a k hk ↦ by simpa only [← hνμ] using hC h a k⟩
  rintro ⟨C, hC⟩
  obtain ⟨φ, hφ⟩ := μ.exists_extend
  have hφμ (f : locallyPolynomial p K K N) : φ f = μ f := LinearMap.congr_fun hφ f
  have hφC {d : ℕ} (hd : (d : ℕ∞) ≤ N) (h : ℕ) (a : ZMod (p ^ h)) (k : ℕ) (hk : k ≤ d) :
      ‖φ (ofStage K h (ZeroAtInftyContinuousMap.single (a, k) 1))‖ ≤ C * (p : ℝ) ^ (r * h) := by
    have hkN : (k : ℕ∞) ≤ N := (Nat.cast_le.mpr hk).trans hd
    simpa only [← hφμ] using hC h a k hkN
  obtain ⟨ν, hν, hνφ⟩ := exists_mem_admissible_eqOn (Nat.lt_floor_add_one r) (hφC hN)
  refine ⟨ν, ⟨hν, fun ⟨f, hf⟩ ↦ ?_⟩, fun ν' ⟨hν', hν'μ⟩ ↦
    eq_of_mem_admissible_of_eqOn_locallyPolynomial le_rfl hν' hν fun f hf ↦ ?_⟩
  · -- The extension from a larger degree `d ≤ N` is the same distribution, by uniqueness.
    obtain ⟨h, k, hk, c, hc, rfl⟩ := mem_locallyPolynomial_iff.mp hf
    set d := max ⌊r⌋₊ k
    have hrd : r < d + 1 := (Nat.lt_floor_add_one r).trans_le
      (by exact_mod_cast Nat.succ_le_succ (le_max_left _ _))
    obtain ⟨ν', hν', hν'φ⟩ := exists_mem_admissible_eqOn hrd (hφC
      (max_rec' (fun j : ℕ ↦ (j : ℕ∞) ≤ N) hN hk))
    have hνν' : ν = ν' := eq_of_mem_admissible_of_eqOn_locallyPolynomial le_rfl hν hν' fun f hf ↦
      (hνφ hf).trans (hν'φ (locallyPolynomial_mono p K K
        (Nat.cast_le.mpr (le_max_left _ _)) hf)).symm
    rw [hνν', ← hφμ]
    exact hν'φ (ofStage_mem_locallyPolynomial (Nat.cast_le.mpr (le_max_right _ _)) hc)
  · have hfN := locallyPolynomial_mono p K K hN hf
    rw [hνφ hf, hφμ ⟨f, hfN⟩, ← hν'μ ⟨f, hfN⟩]

/-- **The Amice–Vélu–Vishik theorem for `C^r`.** Let `⌊r⌋ ≤ N`, that is, `r < N + 1`. A linear form
`μ` on the locally polynomial functions of degree at most `N` extends to a unique continuous linear
functional on `C^r(ℤ_p, K)` exactly when the integrals `∫_{a + pʰℤ_p} ((x - a) / pʰ)ᵏ μ`, `k ≤ N`,
are `O(p ^ (r h))` uniformly in the disc and the degree. -/
theorem existsUnique_classC_extension_iff {r : ℝ≥0} (hN : (⌊r⌋₊ : ℕ∞) ≤ N)
    (μ : Module.Dual K (locallyPolynomial p K K N)) :
    (∃! L : ClassC p K r →L[K] K,
      ∀ f : locallyPolynomial p K K N, L (LocallyAnalytic.toClassC K r f) = μ f) ↔
    ∃ C, ∀ (h : ℕ) (a : ZMod (p ^ h)) (k : ℕ) (hk : (k : ℕ∞) ≤ N),
      ‖μ ⟨ofStage K h (ZeroAtInftyContinuousMap.single (a, k) 1),
        ofStage_single_mem_locallyPolynomial hk a 1⟩‖ ≤ C * (p : ℝ) ^ ((r : ℝ) * h) := by
  have hr : ⌊(r : ℝ)⌋₊ = ⌊r⌋₊ := Nonneg.nat_floor_coe r
  rw [← existsUnique_mem_admissible_iff (by rwa [hr]) μ]
  simp only [← coe_ofClassCDual_apply]
  constructor
  · rintro ⟨L, hL, hLu⟩
    refine ⟨ofClassCDual r L, ⟨ofClassCDual_mem_admissible L, hL⟩, fun ν ⟨hν, hνμ⟩ ↦ ?_⟩
    obtain ⟨L', rfl⟩ := exists_ofClassCDual_eq hν
    rw [hLu L' hνμ]
  · rintro ⟨ν, ⟨hν, hνμ⟩, hνu⟩
    obtain ⟨L, rfl⟩ := exists_ofClassCDual_eq hν
    exact ⟨L, hνμ, fun L' hL' ↦ ofClassCDual_injective r
      (hνu _ ⟨ofClassCDual_mem_admissible L', hL'⟩)⟩

/-! ### Sharpness of the threshold -/

/-- The iterated transpose derivative `dⁿμ : f ↦ μ(f⁽ⁿ⁾)` vanishes on the locally polynomial
functions of degree at most `N`, for `N < n`. -/
theorem coe_iterate_derivative_apply_eq_zero [NeZero (p : K)]
    (μ : LocallyAnalyticDistribution p K) {n : ℕ} (hn : N < n)
    {f : LocallyAnalytic p K K} (hf : f ∈ locallyPolynomial p K K N) :
    (derivative^[n] μ : Module.Dual K (LocallyAnalytic p K K)) f = 0 := by
  simp [iterate_derivative_apply_eq_zero hn hf]

attribute [local instance] neZero_natCast_p in
/-- **The `n`-th derivative of a nonzero bounded measure has order exactly `n`.** If `μ ≠ 0` has
order `0`, then `dⁿμ : f ↦ μ(f⁽ⁿ⁾)` is `r`-admissible exactly when `n ≤ r`. For `n = N + 1` it is a
nonzero distribution of order `N + 1` that vanishes on the locally polynomial functions of degree
at most `N`, so the condition `r < N + 1` in the Amice–Vélu–Vishik theorem cannot be relaxed. The
point mass `μ = δ₀ = 1` (`one_mem_admissible_zero`) gives the `n`-th derivative at zero
`f ↦ f⁽ⁿ⁾(0)`, whose Amice transform is `log (1 + T) ^ n`. -/
theorem iterate_derivative_mem_admissible_iff [NormedAlgebra ℚ_[p] K] (hμ0 : μ ≠ 0)
    (hμ : μ ∈ admissible p K 0) {n : ℕ} :
    derivative^[n] μ ∈ admissible p K r ↔ (n : ℝ) ≤ r := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  refine ⟨fun hr ↦ ?_, fun hr ↦ admissible_mono hr (by
    simpa using iterate_derivative_mem_admissible n hμ)⟩
  by_contra! hrn
  refine iterate_derivative_ne_zero n hμ0 ?_
  rcases n with _ | n
  · rwa [admissible_eq_bot_of_neg (by simpa using hrn), Submodule.mem_bot] at hr
  · -- An order less than `n + 1` contradicts uniqueness from the degrees at most `n`.
    refine eq_zero_of_mem_admissible_of_forall_locallyPolynomial (N := n) ?_ hr fun f hf ↦
      coe_iterate_derivative_apply_eq_zero μ (by exact_mod_cast n.lt_succ_self) hf
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp ((Nat.floor_lt' n.succ_ne_zero).mpr hrn))

end LocallyAnalyticDistribution

end TauCeti
