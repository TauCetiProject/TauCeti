/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.MeromorphicBasis
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
import TauCeti.Analysis.ODE.Complex.LinearEquation
import TauCeti.Analysis.ODE.Complex.SolutionGerm
import TauCeti.Analysis.Analytic.Wronskian
import TauCeti.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Uniform pole bounds and trivial local monodromy for meromorphic solution bases

This file adds two consequences of the meromorphic solution-basis API in
`TauCeti/Analysis/ODE/Complex/MeromorphicBasis.lean` (Layer 0.5 of
`ConformalMappingPartII`), without duplicating that file's basis, span or meromorphy results:

* `poleBound_of_meromorphic_solutionBasis`: if `k : Fin n → ℕ` are prescribed pole bounds for
  the basis representatives `f j` --- meaning `(z - α)^(k j) • f j` has an analytic extension
  to `α` --- then `K = Finset.univ.sup k` is a pole bound for every punctured-analytic solution
  `g`: `(z - α)^K • g` has an analytic extension to `α` agreeing with it on a punctured
  neighbourhood.  In particular the maximum of the sharp basis pole orders suffices, so the
  bound is valid for genuine poles and no arbitrary choice of an existential exponent is
  involved.
* `exists_trivial_local_monodromy_of_meromorphic_solutionBasis`: under the meromorphic-basis
  hypothesis, every ordinary-point solution germ has trivial local monodromy around `α`: for
  such a germ, continuation along a sufficiently small circle around `α` returns the same germ.
  The proof uses `LinearEquation.initialJetGermEquiv` on a small punctured ball where the
  leading coefficient is nonvanishing to show that the basis germs at a point of the circle span
  all ordinary-point solution germs; each basis germ is single-valued on the punctured ball, so
  continuation acts identically on every such germ.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), §2, proof of Corollary 2.0.5, p. 636.
-/

public noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace
open scoped Topology
open unitInterval

namespace TauCeti

open meromorphicGerms

/-- Dividing the equation `∑ i, a i z * y⁽ⁱ⁾ z = 0` by a nonvanishing leading coefficient gives
the monic equation `y⁽ⁿ⁾ + ∑ k < n, (a k / a n) y⁽ᵏ⁾ = 0`. -/
private theorem normalized_eq_of_sum {n : ℕ} {a : Fin (n + 1) → ℂ → ℂ} {y : ℂ → ℂ} {z : ℂ}
    (hlead : a (Fin.last n) z ≠ 0)
    (hs : ∑ i, a i z * iteratedDeriv i y z = 0) :
    iteratedDeriv n y z + ∑ k : Fin n,
      (a k.castSucc z / a (Fin.last n) z) * iteratedDeriv k y z = 0 := by
  have hs' := hs
  rw [Fin.sum_univ_castSucc] at hs'
  simp only [Fin.val_castSucc, Fin.val_last] at hs'
  have h1 : iteratedDeriv n y z =
      - (∑ k : Fin n, a k.castSucc z * iteratedDeriv k y z) / a (Fin.last n) z := by
    field_simp [hlead]
    linear_combination hs'
  rw [h1]
  have h2 : ∀ k : Fin n,
      (a k.castSucc z / a (Fin.last n) z) * iteratedDeriv k y z =
        (a k.castSucc z * iteratedDeriv k y z) / a (Fin.last n) z := fun k => by ring
  rw [Finset.sum_congr rfl (fun k _ => h2 k)]
  rw [← Finset.sum_div]
  ring

/-- **Uniform pole bound.**  Let `f₁, …, fₙ` be linearly independent meromorphic solutions of
`∑ i, aᵢ y⁽ⁱ⁾ = 0` on a punctured neighbourhood of `α`, where the coefficients do not all vanish
there.  Suppose `k : Fin n → ℕ` are prescribed pole bounds for the basis: for each `j` the
product `(z - α)^(k j) • f j` extends analytically across `α`, i.e. agrees with an analytic
function on a punctured neighbourhood of `α`.  Then `K = max_j k j` bounds the pole order of
every punctured-analytic solution `g`: there is an analytic `G` at `α` with
`G =ᶠ[𝓝[≠] α] (z - α)^K • g`.  The sharp pole order of each `f j` is a valid choice of `k j`,
so the theorem covers genuine poles and not only functions already analytic at `α`. -/
theorem poleBound_of_meromorphic_solutionBasis {n : ℕ} {α : ℂ}
    {a : Fin (n + 1) → ℂ → ℂ} {f : Fin n → ℂ → ℂ}
    (ha : ∀ᶠ z in 𝓝[≠] α, ∃ i : Fin (n + 1), a i z ≠ 0)
    (hf : ∀ j, MeromorphicAt (f j) α)
    (hli : ∀ c : Fin n → ℂ,
      (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0)
    (hsol : ∀ j, ∀ᶠ z in 𝓝[≠] α,
      ∑ i, a i z * iteratedDeriv i (f j) z = 0)
    (k : Fin n → ℕ)
    (hk : ∀ j, ∃ G : ℂ → ℂ, AnalyticAt ℂ G α ∧
      ∀ᶠ z in 𝓝[≠] α, G z = (z - α) ^ k j • f j z) :
    ∀ g : ℂ → ℂ, (∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ g z) →
      (∀ᶠ z in 𝓝[≠] α, ∑ i, a i z * iteratedDeriv i g z = 0) →
      ∃ G : ℂ → ℂ, AnalyticAt ℂ G α ∧
        ∀ᶠ z in 𝓝[≠] α, G z = (z - α) ^ (Finset.univ.sup k) • g z := by
  intro g hg hgsol
  -- Main's span theorem: every punctured-analytic solution is a combination of the basis.
  obtain ⟨c, hc⟩ := exists_eventuallyEq_sum_of_eventually_analyticAt ha
    (fun j => (hf j).eventually_analyticAt) hli hsol hg hgsol
  -- Extract the analytic extensions of the cleared basis elements.
  choose G hG using hk
  have hG_an : ∀ j, AnalyticAt ℂ (G j) α := fun j => (hG j).1
  have hG_eq : ∀ j, ∀ᶠ z in 𝓝[≠] α, G j z = (z - α) ^ k j • f j z := fun j => (hG j).2
  let K : ℕ := Finset.univ.sup k
  -- The cleared combination is analytic at `α`.
  have hterm : ∀ j : Fin n, AnalyticAt ℂ
      (fun z : ℂ => c j * ((z - α) ^ (K - k j) * G j z)) α := by
    intro j
    have hpow : AnalyticAt ℂ (fun z : ℂ => (z - α) ^ (K - k j)) α := by fun_prop
    exact (analyticAt_const (v := c j)).mul (hpow.mul (hG_an j))
  have hsum : AnalyticAt ℂ
      (fun z : ℂ => ∑ j, c j * ((z - α) ^ (K - k j) * G j z)) α := by
    have h := Finset.analyticAt_sum Finset.univ
      (f := fun j z => c j * ((z - α) ^ (K - k j) * G j z))
      (fun j _ => hterm j)
    convert h using 1
    funext z
    simp only [Finset.sum_apply]
  refine ⟨fun z : ℂ => ∑ j, c j * ((z - α) ^ (K - k j) * G j z), hsum, ?_⟩
  · filter_upwards [hc, eventually_all.2 hG_eq] with z hzc hGz
    rw [hzc]
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle : k j ≤ K := Finset.le_sup (s := Finset.univ) (f := k) (Finset.mem_univ j)
    have hGj : G j z = (z - α) ^ k j * f j z := by
      simpa [smul_eq_mul] using hGz j
    have hpq : (z - α) ^ (K - k j) * (z - α) ^ (k j) = (z - α) ^ K := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hGj, ← hpq]
    ring

/-! ### Trivial local monodromy -/

/-- The small circle of radius `r` around `α`, parametrised by `unitInterval`. -/
def localCircle (α : ℂ) (r : ℝ) : unitInterval → ℂ :=
  fun t => α + (r : ℂ) * Complex.exp ((2 * Real.pi : ℂ) * Complex.I * (t : ℝ))

lemma localCircle_one (α : ℂ) (r : ℝ) : localCircle α r 1 = localCircle α r 0 := by
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  unfold localCircle
  rw [h1, h0]
  simp

/-- Under the meromorphic-basis hypothesis, the leading coefficient is eventually nonzero on
the punctured neighbourhood.  This is the ordinary-point condition needed to construct the monic
equation. -/
private theorem eventually_last_ne_of_meromorphic_solutionBasis {n : ℕ} {α : ℂ}
    {a : Fin (n + 1) → ℂ → ℂ} {f : Fin n → ℂ → ℂ}
    (ha0 : ∀ᶠ z in 𝓝[≠] α, ∃ i : Fin (n + 1), a i z ≠ 0)
    (ha : ∀ i, MeromorphicAt (a i) α)
    (hf : ∀ j, MeromorphicAt (f j) α)
    (hli : ∀ c : Fin n → ℂ,
      (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0)
    (hsol : ∀ j, ∀ᶠ z in 𝓝[≠] α,
      ∑ i, a i z * iteratedDeriv i (f j) z = 0) :
    ∀ᶠ z in 𝓝[≠] α, a (Fin.last n) z ≠ 0 := by
  rcases (ha (Fin.last n)).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    have hev : ∀ᶠ z in 𝓝[≠] α,
        (∃ i : Fin (n + 1), a i z ≠ 0) ∧ (∀ i, AnalyticAt ℂ (a i) z) ∧
          (∀ j, AnalyticAt ℂ (f j) z) ∧ a (Fin.last n) z = 0 ∧
            ∀ j, ∑ i, a i z * iteratedDeriv i (f j) z = 0 := by
      filter_upwards [ha0, eventually_all.2 fun i => (ha i).eventually_analyticAt,
        eventually_all.2 fun j => (hf j).eventually_analyticAt, hzero,
        eventually_all.2 hsol] with z h0 ha_an hf_an hz0 hsolz
      exact ⟨h0, ha_an, hf_an, hz0, hsolz⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    let U : Set ℂ := ball α r \ {α}
    have hUopen : IsOpen U := isOpen_ball.inter isOpen_compl_singleton
    have hUc : IsConnected U :=
      isConnected_ball_sdiff_singleton
        (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) α hr
    have hfli : LinearIndependent ℂ fun j => U.domRestrict (f j) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc0 : c = 0 := hli c (by
        filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds α hr) {α}]
          with z hz
        have := congrFun hc ⟨z, hz⟩
        simpa using this)
      exact congrFun hc0
    have hana : ∀ j, AnalyticOnNhd ℂ (f j) U := fun j z hz => (hball hz).2.2.1 j
    obtain ⟨z, hzU, hW⟩ := exists_derivWronskian_ne_zero hUopen hUc hana hfli
    have hW0 : derivWronskian f z = 0 := by
      rw [derivWronskian_apply, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨fun i : Fin n => a i.castSucc z, ?_, ?_⟩
      · intro hv
        have hv' : ∀ k : Fin n, a k.castSucc z = 0 := congrFun hv
        obtain ⟨i, hi⟩ := (hball hzU).1
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
        · exact hi (by simpa using hv' ⟨i.val, hlt⟩)
        · have hlast : i = Fin.last n := Fin.ext (by simpa [Fin.last] using heq)
          rw [hlast] at hi
          exact hi (hball hzU).2.2.2.1
      · funext j
        have hsum := (hball hzU).2.2.2.2 j
        rw [Fin.sum_univ_castSucc] at hsum
        simp only [Fin.val_castSucc, Fin.val_last] at hsum
        have hzero' := (hball hzU).2.2.2.1
        simp only [hzero', zero_mul, add_zero] at hsum
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hsum
    exact hW hW0
  · exact hne

/-- The small circle of radius `r < ε` stays in the punctured `ε`-ball around `α`. -/
private lemma localCircle_mem_punctured {α : ℂ} {r ε : ℝ} (hr0 : 0 < r) (hrε : r < ε) :
    ∀ t : unitInterval, localCircle α r t ∈ ball α ε \ {α} := by
    intro t
    have hdist : dist (localCircle α r t) α = r := by
      simp only [localCircle, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr0]
      have hre : (((2 * Real.pi : ℂ) * Complex.I * (t : ℝ)).re) = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
    have hne : localCircle α r t ≠ α := by
      intro h
      have hr0' : r = 0 := by
        rw [h, dist_self] at hdist
        exact hdist.symm
      linarith
    exact ⟨by simpa [mem_ball, hdist] using hrε, hne⟩

/-- A linear combination of local solutions of a monic equation is again a solution. -/
private lemma isSolution_combination {n : ℕ} {U : Opens ℂ} {E : LinearEquation U n}
    {f : Fin n → ℂ → ℂ} (hf : ∀ j, E.IsSolution (f j)) (c : Fin n → ℂ) :
    E.IsSolution (fun z => ∑ j, c j * f j z) := by
    have hsum : ∀ s : Finset (Fin n),
        E.IsSolution (fun z => ∑ j ∈ s, (c j • f j) z) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          convert E.isSolution_zero using 1
          funext z
          simp
      | insert a s ha ih =>
          have h1 : E.IsSolution (c a • f a) := (hf a).const_smul (c a)
          have h2 := h1.add ih
          convert h2 using 1
          funext z
          rw [Finset.sum_insert ha]
          simp [Pi.smul_apply, smul_eq_mul]
    simpa [Pi.smul_apply, smul_eq_mul] using hsum Finset.univ

/-- **Trivial local monodromy for all ordinary-point solution germs.**  Suppose the equation
`∑ i, aᵢ y⁽ⁱ⁾ = 0` has a full meromorphic solution basis at `α` and its coefficients do not all
vanish on a punctured neighbourhood.  Then there is `ε > 0` such that for every circle
`localCircle α r` with `0 < r < ε`, every solution germ `f` at the base point
`localCircle α r 0` (analytic on a neighbourhood of the base point and satisfying the equation
there) has trivial local monodromy around the circle: it continues along the circle, and every
analytic continuation `F` starting at the germ of `f` returns the germ of `f` at the endpoint.
The proof uses `LinearEquation.initialJetGermEquiv` to show that the basis germs at the base
point span all ordinary-point solution germs. -/
theorem exists_trivial_local_monodromy_of_meromorphic_solutionBasis
    {n : ℕ} {α : ℂ} {a : Fin (n + 1) → ℂ → ℂ}
    (hn : 0 < n) (ha : ∀ i, MeromorphicAt (a i) α)
    (hbasis : HasMeromorphicSolutionBasisAt fun i => mk (a i) (ha i))
    (ha0 : ∀ᶠ z in 𝓝[≠] α, ∃ i : Fin (n + 1), a i z ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ r : ℝ, 0 < r → r < ε → ∀ f : ℂ → ℂ,
        (∀ᶠ z in 𝓝 (localCircle α r 0), AnalyticAt ℂ f z ∧
          ∑ i, a i z * iteratedDeriv i f z = 0) →
        ContinuesAlong f (localCircle α r) ∧
          ∀ F : unitInterval → ℂ → ℂ, IsAnalyticContinuationAlong F (localCircle α r) Set.univ →
            F 0 =ᶠ[𝓝 (localCircle α r 0)] f →
              F 1 =ᶠ[𝓝 (localCircle α r 0)] f := by
  obtain ⟨f, hf, hli, hsol⟩ := (hasMeromorphicSolutionBasisAt_mk_iff ha).1 hbasis
  have hlast_ne := eventually_last_ne_of_meromorphic_solutionBasis ha0 ha hf hli hsol
  have hev : ∀ᶠ z in 𝓝[≠] α,
      (∀ i, AnalyticAt ℂ (a i) z) ∧ a (Fin.last n) z ≠ 0 ∧
        (∀ j, AnalyticAt ℂ (f j) z) ∧
          ∀ j, ∑ i, a i z * iteratedDeriv i (f j) z = 0 := by
    filter_upwards [eventually_all.2 fun i => (ha i).eventually_analyticAt, hlast_ne,
      eventually_all.2 fun j => (hf j).eventually_analyticAt,
      eventually_all.2 hsol] with z ha_an hz hf_an hsolz
    exact ⟨ha_an, hz, hf_an, hsolz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨ε, hε, ?_⟩
  intro r hr0 hrε
  -- The punctured ball on which the equation is monic and all basis functions are analytic.
  let U : Opens ℂ := ⟨ball α ε \ {α}, isOpen_ball.inter isOpen_compl_singleton⟩
  have hdiff_coeff (j : Fin n) :
      DifferentiableOn ℂ (fun z : ℂ => a j.castSucc z / a (Fin.last n) z) U := by
    intro z hz
    have hz' := hball hz
    exact ((hz'.1 j.castSucc).div (hz'.1 (Fin.last n)) hz'.2.1).differentiableAt
      |>.differentiableWithinAt
  let E : LinearEquation U n :=
    { order_pos := hn
      coeff := fun j => HolomorphicFunctions.of U
        (fun z : ℂ => a j.castSucc z / a (Fin.last n) z) (hdiff_coeff j) }
  have hcoeff_ext (j : Fin n) {z : ℂ} (hz : z ∈ U) :
      HolomorphicFunctions.extend (E.coeff j) z = a j.castSucc z / a (Fin.last n) z :=
    HolomorphicFunctions.extend_of (hdiff_coeff j) hz
  have hf_solE (j : Fin n) : E.IsSolution (f j) := by
    refine (E.isSolution_iff (f j)).mpr ⟨fun z hz => (hball hz).2.2.1 j, fun z hz => ?_⟩
    have hnorm := normalized_eq_of_sum (a := a) (y := f j) (z := z)
      (hball hz).2.1 ((hball hz).2.2.2 j)
    have hsum_eq : (∑ k : Fin n, HolomorphicFunctions.extend (E.coeff k) z *
          iteratedDeriv k (f j) z) =
        ∑ k : Fin n, (a k.castSucc z / a (Fin.last n) z) * iteratedDeriv k (f j) z := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcoeff_ext k hz]
    rw [hsum_eq]
    exact hnorm
  have hmem : ∀ t : unitInterval, localCircle α r t ∈ U :=
    by
      intro t
      change localCircle α r t ∈ (ball α ε \ {α})
      simpa [mem_ball] using
        localCircle_mem_punctured (α := α) (r := r) (ε := ε) hr0 hrε t
  have hz₀ : localCircle α r 0 ∈ U := hmem 0
  have hcont : Continuous (localCircle α r) := by
    unfold localCircle
    fun_prop
  have hcirc : localCircle α r 1 = localCircle α r 0 := localCircle_one α r
  have comb_deriv (c : Fin n → ℂ) (k : ℕ) :
      iteratedDeriv k (fun z => ∑ j, c j * f j z) (localCircle α r 0) =
        ∑ j, c j * iteratedDeriv k (f j) (localCircle α r 0) := by
    have hy_eq : (fun z => ∑ j, c j * f j z) =
        ∑ j ∈ Finset.univ, fun z => c j * f j z := by
      funext z
      simp [Finset.sum_apply]
    rw [hy_eq]
    have hsum_deriv : iteratedDeriv k (∑ j ∈ Finset.univ, fun z => c j * f j z)
        (localCircle α r 0) =
        ∑ j ∈ Finset.univ, iteratedDeriv k (fun z => c j * f j z)
          (localCircle α r 0) := by
      simpa using
        (@iteratedDeriv_sum ℂ _ ℂ _ _ (Fin n) k (localCircle α r 0)
          (fun j z => c j * f j z) Finset.univ
          (fun j _ => ((analyticAt_const (v := c j)).mul
            ((hf_solE j).analyticOnNhd _ hz₀)).contDiffAt))
    rw [hsum_deriv]
    simp [iteratedDeriv_const_mul_field]
  let φ : Fin n → E.solutionGerms hz₀ := fun j =>
    ⟨(f j : Germ (𝓝 (localCircle α r 0)) ℂ),
      (E.coe_mem_solutionGerms hz₀).mpr ((hf_solE j).isSolutionNear hz₀)⟩
  have hliφ : LinearIndependent ℂ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hjet_sum : (∑ j, c j • E.initialJetGerm hz₀ (φ j)) = 0 := by
      have h := congrArg (E.initialJetGerm hz₀) hc
      simpa [map_sum, map_smul] using h
    let y : ℂ → ℂ := fun z => ∑ j, c j * f j z
    have hy_sol : E.IsSolution y := by simpa [y] using isSolution_combination hf_solE c
    have hy_mem : (y : Germ (𝓝 (localCircle α r 0)) ℂ) ∈ E.solutionGerms hz₀ :=
      (E.coe_mem_solutionGerms hz₀).mpr (hy_sol.isSolutionNear hz₀)
    have hy_jet : E.initialJetGerm hz₀ ⟨(y : Germ (𝓝 (localCircle α r 0)) ℂ), hy_mem⟩ = 0 := by
      funext k
      rw [E.initialJetGerm_mk hz₀ hy_mem k]
      have hk := congrFun hjet_sum k
      have hderiv : iteratedDeriv k y (localCircle α r 0) =
          ∑ j, c j * iteratedDeriv k (f j) (localCircle α r 0) := by
        simpa [y] using comb_deriv c k
      rw [hderiv]
      simpa [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        E.initialJetGerm_mk hz₀] using hk
    have hzero_sub : (⟨(y : Germ (𝓝 (localCircle α r 0)) ℂ), hy_mem⟩ :
        E.solutionGerms hz₀) = 0 :=
      E.initialJetGerm_injective hz₀ (by
        rw [hy_jet]
        exact (map_zero (E.initialJetGerm hz₀)).symm)
    have hzero : (y : Germ (𝓝 (localCircle α r 0)) ℂ) = 0 := congrArg Subtype.val hzero_sub
    have hy_event : y =ᶠ[𝓝 (localCircle α r 0)] 0 := Germ.coe_eq.mp hzero
    have hy_an : AnalyticOnNhd ℂ y U := hy_sol.analyticOnNhd
    have hy_zero : Set.EqOn y 0 U :=
      hy_an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := 0))
        (isConnected_ball_sdiff_singleton
          (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)
          α hε).isPreconnected hz₀ hy_event
    have hc0 : c = 0 := hli c (by
      filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds α hε) {α}] with z hz
      exact hy_zero hz)
    exact congrFun hc0
  have hspan : Submodule.span ℂ (Set.range φ) = ⊤ := by
    have : FiniteDimensional ℂ (E.solutionGerms hz₀) :=
      Module.Finite.equiv (E.initialJetGermEquiv hz₀).symm
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hliφ, Fintype.card_fin, E.finrank_solutionGerms hz₀]
  intro g hg_near
  -- Normalize the equation satisfied by `g` to the monic equation `E`.
  have hg_solE : E.IsSolutionNear (localCircle α r 0) g := by
    have hUnhds : (U : Set ℂ) ∈ 𝓝 (localCircle α r 0) := U.isOpen.mem_nhds hz₀
    rw [E.isSolutionNear_iff]
    filter_upwards [hg_near, hUnhds] with z hz hzU'
    refine ⟨hzU', hz.1, ?_⟩
    have hnorm := normalized_eq_of_sum (a := a) (y := g) (z := z)
      (hball hzU').2.1 hz.2
    have hsum_eq : (∑ k : Fin n, HolomorphicFunctions.extend (E.coeff k) z *
          iteratedDeriv k g z) =
        ∑ k : Fin n, (a k.castSucc z / a (Fin.last n) z) * iteratedDeriv k g z := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcoeff_ext k hzU']
    rw [hsum_eq]
    exact hnorm
  let φf : E.solutionGerms hz₀ :=
    ⟨(g : Germ (𝓝 (localCircle α r 0)) ℂ), (E.coe_mem_solutionGerms hz₀).mpr hg_solE⟩
  have hφf_mem : φf ∈ Submodule.span ℂ (Set.range φ) := by
    rw [hspan]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hφf_mem
  let h : ℂ → ℂ := fun z => ∑ j, c j * f j z
  have hh_sol : E.IsSolution h := by simpa [h] using isSolution_combination hf_solE c
  have hh_an : AnalyticOnNhd ℂ h U := hh_sol.analyticOnNhd
  have hh_mem : (h : Germ (𝓝 (localCircle α r 0)) ℂ) ∈ E.solutionGerms hz₀ :=
    (E.coe_mem_solutionGerms hz₀).mpr (hh_sol.isSolutionNear hz₀)
  let φh : E.solutionGerms hz₀ :=
    ⟨(h : Germ (𝓝 (localCircle α r 0)) ℂ), hh_mem⟩
  have hg_h : g =ᶠ[𝓝 (localCircle α r 0)] h := by
    have hφh : φh = φf := by
      apply E.initialJetGerm_injective hz₀
      have hjet_hc : E.initialJetGerm hz₀ φf =
          ∑ j, c j • E.initialJetGerm hz₀ (φ j) := by
        rw [← hc, map_sum]
        simp [map_smul]
      rw [hjet_hc]
      funext k
      rw [E.initialJetGerm_mk hz₀ hh_mem k]
      have hL : iteratedDeriv k h (localCircle α r 0) =
          ∑ j, c j * iteratedDeriv k (f j) (localCircle α r 0) := by
        simpa [h] using comb_deriv c k
      rw [hL]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show E.initialJetGerm hz₀ (φ j) k =
          iteratedDeriv k (f j) (localCircle α r 0) by
        simp [φ]]
    have hgerm : (g : Germ (𝓝 (localCircle α r 0)) ℂ) =
        (h : Germ (𝓝 (localCircle α r 0)) ℂ) := by
      have := congrArg (fun ψ : E.solutionGerms hz₀ => (ψ : Germ (𝓝 (localCircle α r 0)) ℂ)) hφh
      simpa [φf, φh] using this.symm
    exact Germ.coe_eq.mp hgerm
  have hcont_h : ContinuesAlong h (localCircle α r) :=
    ContinuesAlong.of_analyticAt hcont (fun t => hh_an _ (hmem t))
  refine ⟨hcont_h.congr hg_h.symm, ?_⟩
  intro F hF hF0
  have hF0h : F 0 =ᶠ[𝓝 (localCircle α r 0)] h := hF0.trans hg_h
  have hF1h : F 1 =ᶠ[𝓝 (localCircle α r 1)] h :=
    hF.eventuallyEq_of_mapsTo isPreconnected_univ U.isOpen
      hh_an.differentiableOn (fun t _ => hmem t) (mem_univ 0) (mem_univ 1) hF0h
  have hF1h' : F 1 =ᶠ[𝓝 (localCircle α r 0)] h := by simpa [hcirc] using hF1h
  exact hF1h'.trans hg_h.symm

end TauCeti
