/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Meromorphic.PrincipalPart
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
import TauCeti.Analysis.ODE.Complex.RegularSingularPoint
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.RiemannEquation
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Fuchsian differential equations of the second order

This file develops the basic theory of second-order Fuchsian linear differential equations
`w'' + f(z) w' + g(z) w = 0` on the Riemann sphere, together with the classification of equations
with at most three regular singular points.

## Main results

* `TauCeti.fuchsian_partial_fractions`: **Fuchs' theorem in partial fractions.** If `f`, `g` are
  analytic off a finite set `A`, meromorphic of order at least `-1` and `-2` at each `c ∈ A`, and
  `z f(z)`, `z² g(z)` are bounded near `∞`, then `f` and `g` have the Fuchsian partial-fraction
  representation with residues of `g` summing to `0`.
* `TauCeti.fuchs_relation`: **The Fuchs relation.** For a Fuchsian equation with finite singular
  points `A`, the sum of all exponents (finite and at `∞`) equals `#A - 1`.
* `TauCeti.fuchsian_converse_finite`, `TauCeti.fuchsian_converse_infty`: the converse of Fuchs'
  theorem: partial-fraction coefficients with `∑ C₁(c) = 0` give regular singularities at each
  `c ∈ A` and at `∞` (after `z ↦ 1/z`) with the stated indicial polynomials.
* `TauCeti.fuchsian_two_finite_singular_points_coeff`,
  `TauCeti.fuchsian_two_finite_singular_points_residual_eq_mul_hypergeometric`,
  `TauCeti.fuchsian_three_finite_singular_points_eq_riemann`,
  `TauCeti.fuchsian_one_finite_singular_point_span`: classification and reduction of Fuchsian
  equations with at most three singular points.

## References

* Y. Haraoka, *Linear Differential Equations in the Complex Domain*, LNM 2271, Springer, 2020,
  Theorems 4.3 and 7.1, §7.2.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, Theorem 3.1.
* K. Iwasaki, H. Kimura, S. Shimomura and M. Yoshida, *From Gauss to Painlevé*, Vieweg, 1991,
  Ch. 1, Propositions 4.2–4.3; Ch. 2, Proposition 1.1.1.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 5, §4.1.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., §§10.6–10.8.
-/

public section

noncomputable section

open Complex Filter Finset Polynomial Set Topology
open scoped BigOperators

namespace TauCeti

/-! ### Section 1.1: Fuchs' theorem and the Fuchs relation -/

private theorem finset_compl_mem_codiscreteWithin_univ (A : Finset ℂ) :
    ((A : Set ℂ)ᶜ) ∈ codiscreteWithin (univ : Set ℂ) := by
  rw [mem_codiscreteWithin]
  intro x _
  rw [disjoint_principal_right]
  have hopen : IsOpen (((A.erase x : Finset ℂ) : Set ℂ)ᶜ) :=
    (A.erase x).finite_toSet.isClosed.isOpen_compl
  refine mem_nhdsWithin.mpr ⟨_, hopen, by simp, fun z hz ↦ ?_⟩
  simp only [mem_inter_iff, mem_compl_iff, Finset.mem_coe, Finset.mem_erase,
    mem_singleton_iff] at hz ⊢
  intro hzx
  exact hz.left ⟨hz.right, by simpa using hzx.right⟩

private theorem analyticAt_sum_div_sub {A : Finset ℂ} (A₁ : ℂ → ℂ) {z : ℂ} (hz : z ∉ A) :
    AnalyticAt ℂ (fun w ↦ ∑ c ∈ A, A₁ c / (w - c)) z := by
  refine Finset.analyticAt_fun_sum A fun c hc ↦ ?_
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr fun hzc ↦ hz (hzc ▸ hc))

private theorem analyticAt_sum_div_sub_sq_add {A : Finset ℂ} (B₁ C₁ : ℂ → ℂ) {z : ℂ}
    (hz : z ∉ A) :
    AnalyticAt ℂ (fun w ↦ ∑ c ∈ A, (B₁ c / (w - c) ^ 2 + C₁ c / (w - c))) z := by
  refine Finset.analyticAt_fun_sum A fun c hc ↦ ?_
  have hzc : z - c ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (h ▸ hc)
  exact (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2) (pow_ne_zero 2 hzc)).add
    (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hzc)

private theorem tendsto_zero_of_mul_bounded {h : ℂ → ℂ}
    (hb : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z * h z‖ ≤ C) :
    Tendsto h (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R, C, hC⟩ := hb
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [tendsto_norm_cocompact_atTop.eventually
    (eventually_gt_atTop (max R (max 1 (C / ε))))] with z hz
  have hR : R < ‖z‖ := (le_max_left _ _).trans_lt hz
  have hz1 : 1 < ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hz
  have hCε : C / ε < ‖z‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hz
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz1
  have h1 := hC z hR
  rw [norm_mul] at h1
  calc ‖h z‖ = ‖z‖ * ‖h z‖ / ‖z‖ := by field_simp
    _ ≤ C / ‖z‖ := by gcongr
    _ < ε := (div_lt_iff₀ hz0).mpr (by linarith [(div_lt_iff₀ hε).mp hCε])

private theorem tendsto_zero_of_sq_mul_bounded {h : ℂ → ℂ}
    (hb : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z ^ 2 * h z‖ ≤ C) :
    Tendsto h (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R, C, hC⟩ := hb
  refine tendsto_zero_of_mul_bounded ⟨max R 1, max C 0, fun z hz ↦ ?_⟩
  have hR : R < ‖z‖ := (le_max_left _ _).trans_lt hz
  have hz1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt hz
  have h2 := hC z hR
  rw [norm_mul, norm_pow] at h2
  rw [norm_mul]
  have hz_le : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
  calc ‖z‖ * ‖h z‖ ≤ ‖z‖ ^ 2 * ‖h z‖ := mul_le_mul_of_nonneg_right hz_le (norm_nonneg _)
    _ ≤ C := h2
    _ ≤ max C 0 := le_max_left _ _

private theorem tendsto_div_sub_cocompact (a c : ℂ) :
    Tendsto (fun z : ℂ ↦ a / (z - c)) (cocompact ℂ) (𝓝 0) := by
  refine tendsto_zero_of_mul_bounded ⟨2 * ‖c‖, 2 * ‖a‖, fun z hz ↦ ?_⟩
  have hzc_pos : 0 < ‖z‖ - ‖c‖ := by linarith [norm_nonneg c]
  have hz_pos : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have hzc_ge : ‖z‖ / 2 ≤ ‖z - c‖ := by
    calc ‖z‖ / 2 = ‖z‖ - ‖z‖ / 2 := by ring
      _ ≤ ‖z‖ - ‖c‖ := by linarith
      _ ≤ ‖z - c‖ := norm_sub_norm_le z c
  rw [norm_mul, norm_div]
  calc ‖z‖ * (‖a‖ / ‖z - c‖) ≤ ‖z‖ * (‖a‖ / (‖z‖ / 2)) := by gcongr
    _ = 2 * ‖a‖ := by field_simp

private theorem tendsto_div_sub_sq_cocompact (a c : ℂ) :
    Tendsto (fun z : ℂ ↦ a / (z - c) ^ 2) (cocompact ℂ) (𝓝 0) := by
  have h := (tendsto_div_sub_cocompact a c).mul (tendsto_div_sub_cocompact 1 c)
  simpa only [sq, mul_zero, div_mul_div_comm, mul_one] using h

/-- **Fuchs' theorem for second-order equations** (Haraoka Theorem 4.3, p. 31; Kristensson
Theorem 3.1, p. 32). If `f`, `g` are analytic off a finite set `A`, have poles of order at most
`1` and `2` at its points, and `z f(z)`, `z² g(z)` are bounded near `∞` (so every point of `A` and
`∞` is regular singular or ordinary), then `f` and `g` have the Fuchsian partial-fraction form,
with the residues of `g` summing to `0`. -/
theorem fuchsian_partial_fractions {A : Finset ℂ} {f g : ℂ → ℂ}
    (hf : ∀ z ∉ A, AnalyticAt ℂ f z) (hg : ∀ z ∉ A, AnalyticAt ℂ g z)
    (hfA : ∀ c ∈ A, MeromorphicAt f c ∧ (-1 : WithTop ℤ) ≤ meromorphicOrderAt f c)
    (hgA : ∀ c ∈ A, MeromorphicAt g c ∧ (-2 : WithTop ℤ) ≤ meromorphicOrderAt g c)
    (hf_inf : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z * f z‖ ≤ C)
    (hg_inf : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z ^ 2 * g z‖ ≤ C) :
    ∃ A₁ B₁ C₁ : ℂ → ℂ, ∑ c ∈ A, C₁ c = 0 ∧ ∀ z ∉ A,
      f z = ∑ c ∈ A, A₁ c / (z - c) ∧
      g z = ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)) := by
  classical
  -- Extract principal parts at each `c ∈ A`.
  let Pf (c : ℂ) : ℂ[X] :=
    if hc : c ∈ A then meromorphicGerms.principalPart (meromorphicGerms.mk f (hfA c hc).left)
    else 0
  let Pg (c : ℂ) : ℂ[X] :=
    if hc : c ∈ A then meromorphicGerms.principalPart (meromorphicGerms.mk g (hgA c hc).left)
    else 0
  let A₁ (c : ℂ) : ℂ := (Pf c).coeff 1
  let B₁ (c : ℂ) : ℂ := (Pg c).coeff 2
  let C₁ (c : ℂ) : ℂ := (Pg c).coeff 1
  have hPf_eval {c : ℂ} (hc : c ∈ A) (z : ℂ) :
      (Pf c).eval (z - c)⁻¹ = A₁ c / (z - c) := by
    have hdeg : (Pf c).natDegree ≤ 1 := by
      simpa [Pf, hc] using meromorphicGerms.natDegree_principalPart_mk_le (hfA c hc).left (N := 1)
        (by simpa using (hfA c hc).right)
    have h0 : (Pf c).coeff 0 = 0 := by
      simp [Pf, hc, meromorphicGerms.coeff_zero_principalPart]
    rw [eq_X_add_C_of_natDegree_le_one hdeg]
    simp [A₁, h0, div_eq_mul_inv]
  have hPg_eval {c : ℂ} (hc : c ∈ A) (z : ℂ) :
      (Pg c).eval (z - c)⁻¹ = B₁ c / (z - c) ^ 2 + C₁ c / (z - c) := by
    have hdeg : (Pg c).natDegree ≤ 2 := by
      simpa [Pg, hc] using meromorphicGerms.natDegree_principalPart_mk_le (hgA c hc).left (N := 2)
        (by simpa using (hgA c hc).right)
    have h0 : (Pg c).coeff 0 = 0 := by
      simp [Pg, hc, meromorphicGerms.coeff_zero_principalPart]
    have hPg_eq : Pg c = C (B₁ c) * X ^ 2 + C (C₁ c) * X := by
      ext k
      rcases k with _ | _ | _ | k
      · simp [h0]
      · simp [C₁]
      · simp [B₁]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Pg c).natDegree < k + 3)]
    rw [hPg_eq]
    simp [div_eq_mul_inv]
  -- Remainder functions `rf` and `rg` extend across `A` to entire functions tending to `0` at `∞`.
  let rf : ℂ → ℂ := fun z ↦ f z - ∑ c ∈ A, A₁ c / (z - c)
  let rg : ℂ → ℂ := fun z ↦ g z - ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))
  have hrf_diff : DifferentiableOn ℂ rf (univ \ (A : Set ℂ)) := fun z hz ↦
    ((hf z (by simpa using hz.right)).sub (analyticAt_sum_div_sub A₁ (by simpa using hz.right)))
      |>.differentiableAt.differentiableWithinAt
  have hrg_diff : DifferentiableOn ℂ rg (univ \ (A : Set ℂ)) := fun z hz ↦
    ((hg z (by simpa using hz.right)).sub
      (analyticAt_sum_div_sub_sq_add B₁ C₁ (by simpa using hz.right)))
      |>.differentiableAt.differentiableWithinAt
  have hrf_ext : ∀ c ∈ (univ : Set ℂ) ∩ (A : Set ℂ),
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ rf =ᶠ[𝓝[≠] c] h := by
    rintro c ⟨_, hc⟩
    obtain ⟨h, hh, hfh⟩ := meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart
      (meromorphicGerms.mk f (hfA c hc).left)
    have hother : AnalyticAt ℂ (fun z ↦ ∑ d ∈ A.erase c, A₁ d / (z - d)) c :=
      analyticAt_sum_div_sub A₁ (by simp)
    refine ⟨fun z ↦ h z - ∑ d ∈ A.erase c, A₁ d / (z - d), hh.sub hother, ?_⟩
    rw [AddSubgroupClass.coe_sub, meromorphicGerms.coe_mk, coe_evalInvSub, ← Germ.coe_sub,
      Germ.coe_eq] at hfh
    filter_upwards [hfh] with z hfz
    have hPf_eq :
        Pf c = meromorphicGerms.principalPart (meromorphicGerms.mk f (hfA c hc).left) := by
      dsimp [Pf]; split_ifs with hmem
      · rfl
      · exact absurd (Finset.mem_coe.mp hc) hmem
    have hfz' : f z - (Pf c).eval (z - c)⁻¹ = h z := by rw [hPf_eq]; exact hfz
    rw [hPf_eval hc z] at hfz'
    simp only [rf, ← Finset.add_sum_erase A (fun d ↦ A₁ d / (z - d)) hc]
    rw [← hfz']
    ring
  have hrg_ext : ∀ c ∈ (univ : Set ℂ) ∩ (A : Set ℂ),
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ rg =ᶠ[𝓝[≠] c] h := by
    rintro c ⟨_, hc⟩
    obtain ⟨h, hh, hgh⟩ := meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart
      (meromorphicGerms.mk g (hgA c hc).left)
    have hother :
        AnalyticAt ℂ (fun z ↦ ∑ d ∈ A.erase c, (B₁ d / (z - d) ^ 2 + C₁ d / (z - d))) c :=
      analyticAt_sum_div_sub_sq_add B₁ C₁ (by simp)
    refine ⟨fun z ↦ h z - ∑ d ∈ A.erase c, (B₁ d / (z - d) ^ 2 + C₁ d / (z - d)),
      hh.sub hother, ?_⟩
    rw [AddSubgroupClass.coe_sub, meromorphicGerms.coe_mk, coe_evalInvSub, ← Germ.coe_sub,
      Germ.coe_eq] at hgh
    filter_upwards [hgh] with z hgz
    have hPg_eq :
        Pg c = meromorphicGerms.principalPart (meromorphicGerms.mk g (hgA c hc).left) := by
      dsimp [Pg]; split_ifs with hmem
      · rfl
      · exact absurd (Finset.mem_coe.mp hc) hmem
    have hgz' : g z - (Pg c).eval (z - c)⁻¹ = h z := by rw [hPg_eq]; exact hgz
    rw [hPg_eval hc z] at hgz'
    simp only [rg, ← Finset.add_sum_erase A (fun d ↦ B₁ d / (z - d) ^ 2 + C₁ d / (z - d)) hc]
    rw [← hgz']
    ring
  obtain ⟨hf_ent_fun, hf_ent, hrf_eq⟩ := exists_differentiableOn_eqOn_of_analyticAt_nhdsNE
    (finset_compl_mem_codiscreteWithin_univ A) hrf_diff hrf_ext
  obtain ⟨hg_ent_fun, hg_ent, hrg_eq⟩ := exists_differentiableOn_eqOn_of_analyticAt_nhdsNE
    (finset_compl_mem_codiscreteWithin_univ A) hrg_diff hrg_ext
  have hf_all : Differentiable ℂ hf_ent_fun := differentiableOn_univ.mp hf_ent
  have hg_all : Differentiable ℂ hg_ent_fun := differentiableOn_univ.mp hg_ent
  have hev_compl : ∀ᶠ z in cocompact ℂ, z ∉ (A : Set ℂ) := by
    obtain ⟨R, hR⟩ := A.finite_toSet.isBounded.subset_closedBall 0
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)]
      with z hz hza
    have := hR hza
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hev_ne : ∀ c : ℂ, ∀ᶠ z in cocompact ℂ, z ≠ c := fun c ↦ by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop ‖c‖)]
      with z hz hzc
    subst hzc
    exact lt_irrefl _ hz
  have hrf_zero : ∀ z ∉ A, rf z = 0 := by
    have hlim : Tendsto hf_ent_fun (cocompact ℂ) (𝓝 0) := by
      have hrf_lim : Tendsto rf (cocompact ℂ) (𝓝 0) := by
        have hsum : Tendsto (fun z ↦ ∑ c ∈ A, A₁ c / (z - c)) (cocompact ℂ) (𝓝 0) := by
          simpa using tendsto_finsetSum A fun c _ ↦ tendsto_div_sub_cocompact (A₁ c) c
        simpa [rf] using (tendsto_zero_of_mul_bounded hf_inf).sub hsum
      refine hrf_lim.congr' ?_
      filter_upwards [hev_compl] with z hz
      exact hrf_eq ⟨mem_univ z, hz⟩
    intro z hz
    rw [hrf_eq ⟨mem_univ z, by simpa using hz⟩]
    exact hf_all.apply_eq_of_tendsto_cocompact z hlim
  have hrg_zero : ∀ z ∉ A, rg z = 0 := by
    have hlim : Tendsto hg_ent_fun (cocompact ℂ) (𝓝 0) := by
      have hrg_lim : Tendsto rg (cocompact ℂ) (𝓝 0) := by
        have hsum : Tendsto (fun z ↦ ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)))
            (cocompact ℂ) (𝓝 0) := by
          simpa using tendsto_finsetSum A fun c _ ↦
            (tendsto_div_sub_sq_cocompact (B₁ c) c).add (tendsto_div_sub_cocompact (C₁ c) c)
        simpa [rg] using (tendsto_zero_of_sq_mul_bounded hg_inf).sub hsum
      refine hrg_lim.congr' ?_
      filter_upwards [hev_compl] with z hz
      exact hrg_eq ⟨mem_univ z, hz⟩
    intro z hz
    rw [hrg_eq ⟨mem_univ z, by simpa using hz⟩]
    exact hg_all.apply_eq_of_tendsto_cocompact z hlim
  -- Deduce `∑ c ∈ A, C₁ c = 0` from the `O(1/z²)` decay of `g(z)` at infinity.
  have hsumC : ∑ c ∈ A, C₁ c = 0 := by
    have hzg : Tendsto (fun z ↦ z * g z) (cocompact ℂ) (𝓝 0) := by
      obtain ⟨R, C, hC⟩ := hg_inf
      exact tendsto_zero_of_mul_bounded ⟨R, C, fun z hz ↦ by simpa [sq, mul_assoc] using hC z hz⟩
    have hterm : ∀ c ∈ A, Tendsto (fun z : ℂ ↦ z * (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)))
        (cocompact ℂ) (𝓝 (C₁ c)) := by
      intro c _
      have hev : (fun z : ℂ ↦ z * (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) =ᶠ[cocompact ℂ]
          fun z : ℂ ↦ B₁ c * (z / (z - c)) * (1 / (z - c)) + C₁ c * (1 + c / (z - c)) := by
        filter_upwards [hev_ne c] with z hzc
        have hzc' : z - c ≠ 0 := sub_ne_zero.mpr hzc
        field_simp
        ring
      have hz_div : Tendsto (fun z : ℂ ↦ z / (z - c)) (cocompact ℂ) (𝓝 1) := by
        have hev' : (fun z : ℂ ↦ z / (z - c)) =ᶠ[cocompact ℂ] fun z : ℂ ↦ 1 + c / (z - c) := by
          filter_upwards [hev_ne c] with z hzc
          have hzc' : z - c ≠ 0 := sub_ne_zero.mpr hzc
          field_simp
          ring
        refine ((tendsto_const_nhds.add (tendsto_div_sub_cocompact c c)).congr' hev'.symm).trans ?_
        simp
      have h1 : Tendsto (fun z : ℂ ↦ B₁ c * (z / (z - c)) * (1 / (z - c)))
          (cocompact ℂ) (𝓝 0) := by
        simpa using ((tendsto_const_nhds.mul hz_div).mul (tendsto_div_sub_cocompact 1 c))
      have h2 : Tendsto (fun z : ℂ ↦ C₁ c * (1 + c / (z - c))) (cocompact ℂ) (𝓝 (C₁ c)) := by
        simpa using (tendsto_const_nhds (x := C₁ c)).mul
          ((tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_div_sub_cocompact c c))
      exact ((h1.add h2).congr' hev.symm).trans (by simp)
    have hsum_lim : Tendsto (fun z : ℂ ↦ z * g z) (cocompact ℂ) (𝓝 (∑ c ∈ A, C₁ c)) := by
      refine (tendsto_finsetSum A hterm).congr' ?_
      filter_upwards [hev_compl] with z hz
      have hgz := sub_eq_zero.mp (hrg_zero z (by simpa using hz))
      rw [hgz, Finset.mul_sum]
    exact tendsto_nhds_unique hsum_lim hzg
  exact ⟨A₁, B₁, C₁, hsumC, fun z hz ↦
    ⟨sub_eq_zero.mp (hrf_zero z hz), sub_eq_zero.mp (hrg_zero z hz)⟩⟩

/-- **The Fuchs relation** (Haraoka Theorem 7.1, p. 124; Kristensson (3.4), p. 32; IKSY Ch. 1,
Proposition 4.3, p. 11). For the Fuchsian form with finite singular points `A`, the exponents at
`c ∈ A` are the roots of `X² + (A₁(c) - 1) X + B₁(c)` and those at `∞` are the roots of
`X² + (1 - ∑ A₁) X + ∑ (B₁(c) + c C₁(c))`; all exponents together sum to `#A - 1`. -/
theorem fuchs_relation {A : Finset ℂ} (A₁ B₁ C₁ ρ ρ' : ℂ → ℂ) (σ σ' : ℂ)
    (hρ : ∀ c ∈ A, ∀ X : ℂ, X ^ 2 + (A₁ c - 1) * X + B₁ c = (X - ρ c) * (X - ρ' c))
    (hσ : ∀ X : ℂ, X ^ 2 + (1 - ∑ c ∈ A, A₁ c) * X + ∑ c ∈ A, (B₁ c + c * C₁ c)
      = (X - σ) * (X - σ')) :
    ∑ c ∈ A, (ρ c + ρ' c) + (σ + σ') = (A.card : ℂ) - 1 := by
  have hfin : ∀ c ∈ A, ρ c + ρ' c = 1 - A₁ c := fun c hc ↦ by
    linear_combination hρ c hc 1 - hρ c hc 0
  have hinf : σ + σ' = (∑ c ∈ A, A₁ c) - 1 := by
    linear_combination hσ 1 - hσ 0
  calc ∑ c ∈ A, (ρ c + ρ' c) + (σ + σ')
      = ∑ c ∈ A, (1 - A₁ c) + ((∑ c ∈ A, A₁ c) - 1) := by
          rw [Finset.sum_congr rfl hfin, hinf]
    _ = (A.card : ℂ) - 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          ring

/-- Uniqueness of the Fuchsian partial-fraction coefficients `(A₁, B₁, C₁)` on `A`. -/
theorem fuchsian_coeff_unique {A : Finset ℂ} {A₁ A₁' B₁ B₁' C₁ C₁' : ℂ → ℂ}
    (hf : ∀ z ∉ A, ∑ c ∈ A, A₁ c / (z - c) = ∑ c ∈ A, A₁' c / (z - c))
    (hg : ∀ z ∉ A, ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)) =
      ∑ c ∈ A, (B₁' c / (z - c) ^ 2 + C₁' c / (z - c))) :
    ∀ c ∈ A, A₁ c = A₁' c ∧ B₁ c = B₁' c ∧ C₁ c = C₁' c := by
  classical
  -- Apply `eq_zero_of_sum_div_sub_pow_eq` to the difference on `A` with multiplicity 1 (for `f`)
  -- and multiplicity 2 (for `g`).
  have hA₁ : ∀ c ∈ A, A₁ c = A₁' c := by
    let D : Multiset ℂ := A.val
    let coeff : D.ToType → ℂ := fun i ↦ A₁ i.fst - A₁' i.fst
    let e : A ≃ D.ToType :=
      { toFun := fun c ↦ ⟨c.val, 0, by simp [D, Multiset.count_eq_one_of_mem A.nodup c.property]⟩
        invFun := fun i ↦
          ⟨i.fst, Multiset.count_pos.mp (lt_of_le_of_lt (Nat.zero_le _) i.snd.isLt)⟩
        left_inv := fun c ↦ rfl
        right_inv := fun ⟨x, ⟨k, hk⟩⟩ ↦ by
          have hx : x ∈ A :=
            Multiset.count_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hk)
          have hcnt : D.count x = 1 := Multiset.count_eq_one_of_mem A.nodup hx
          have hk0 : k = 0 := by omega
          subst hk0
          rfl }
    have hzero : coeff = 0 := eq_zero_of_sum_div_sub_pow_eq (D := D) (g := 0)
      (fun _ _ ↦ continuousAt_const) fun z hz ↦ by
        have hzA : z ∉ A := fun h ↦ hz (by simpa [D] using h)
        have hsum := hf z hzA
        rw [← sub_eq_zero] at hsum
        simp only [Pi.zero_apply]
        have hsum_eq : (∑ i : D.ToType, coeff i / (z - i.fst) ^ (i.snd.val + 1)) =
            ∑ c : A, (A₁ c.val - A₁' c.val) / (z - c.val) := by
          refine (Fintype.sum_equiv e
            (fun c ↦ (A₁ c.val - A₁' c.val) / (z - c.val))
            (fun i ↦ coeff i / (z - i.fst) ^ (i.snd.val + 1)) fun c ↦ ?_).symm
          have h1 : (A₁ c.val - A₁' c.val) / (z - c.val) =
              (A₁ c.val - A₁' c.val) / (z - c.val) ^ (0 + 1) := by simp
          exact h1
        rw [hsum_eq, Finset.sum_coe_sort A (fun c ↦ (A₁ c - A₁' c) / (z - c)), ← hsum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring
    intro c hc
    exact sub_eq_zero.mp (congrFun hzero (e ⟨c, hc⟩))
  have hBC : ∀ c ∈ A, B₁ c = B₁' c ∧ C₁ c = C₁' c := by
    let D : Multiset ℂ := A.val + A.val
    let coeff : D.ToType → ℂ := fun i ↦
      if i.snd.val = 0 then C₁ i.fst - C₁' i.fst else B₁ i.fst - B₁' i.fst
    have hcnt : ∀ c ∈ A, D.count c = 2 := fun c hc ↦ by
      simp [D, Multiset.count_eq_one_of_mem A.nodup hc]
    let e : A × Fin 2 ≃ D.ToType :=
      { toFun := fun p ↦ ⟨p.fst.val, p.snd.val, by
          have := hcnt p.fst.val p.fst.property
          omega⟩
        invFun := fun i ↦
          let hc : i.fst ∈ A :=
            Multiset.mem_add.mp (Multiset.count_pos.mp
              (lt_of_le_of_lt (Nat.zero_le _) i.snd.isLt)) |>.elim id id
          ⟨⟨i.fst, hc⟩, ⟨i.snd.val, by have := hcnt i.fst hc; have := i.snd.isLt; omega⟩⟩
        left_inv := fun ⟨⟨_c, _hc⟩, _j⟩ ↦ rfl
        right_inv := fun _i ↦ by
          apply Sigma.ext rfl
          apply heq_of_eq
          ext
          rfl }
    have hzero : coeff = 0 := eq_zero_of_sum_div_sub_pow_eq (D := D) (g := 0)
      (fun _ _ ↦ continuousAt_const) fun z hz ↦ by
        have hzA : z ∉ A := fun h ↦ hz (Multiset.mem_add.mpr (Or.inl h))
        have hsum := hg z hzA
        rw [← sub_eq_zero] at hsum
        simp only [Pi.zero_apply]
        have hsum_eq : (∑ i : D.ToType, coeff i / (z - i.fst) ^ (i.snd.val + 1)) =
            ∑ p : A × Fin 2,
              (if p.snd.val = 0 then C₁ p.fst.val - C₁' p.fst.val
                else B₁ p.fst.val - B₁' p.fst.val) /
                (z - p.fst.val) ^ (p.snd.val + 1) := by
          refine (Fintype.sum_equiv e _ _ fun p ↦ ?_).symm
          rfl
        rw [hsum_eq, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, Fin.val_zero, zero_add, pow_one, ↓reduceIte, Fin.val_one,
          one_ne_zero]
        rw [Finset.sum_add_distrib,
          Finset.sum_coe_sort A (fun c ↦ (C₁ c - C₁' c) / (z - c)),
          Finset.sum_coe_sort A (fun c ↦ (B₁ c - B₁' c) / (z - c) ^ (1 + 1)),
          ← Finset.sum_add_distrib, ← hsum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring
    intro c hc
    have h0 := congrFun hzero (e (⟨c, hc⟩, 0))
    have h1 := congrFun hzero (e (⟨c, hc⟩, 1))
    dsimp [coeff, e] at h0 h1
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h0⟩
  intro c hc
  exact ⟨hA₁ c hc, (hBC c hc).left, (hBC c hc).right⟩

/-- **Converse of Fuchs' theorem at finite points.** For `f(z) = ∑_{d ∈ A} A₁(d)/(z - d)` and
`g(z) = ∑_{d ∈ A} (B₁(d)/(z - d)² + C₁(d)/(z - d))`, each `c ∈ A` is at worst a regular singular
point: `(z - c) f(z)` and `(z - c)² g(z)` extend analytically to `c` with values `A₁(c)` and
`B₁(c)`, and the indicial polynomial at `c` is `X² + (A₁(c) - 1) X + B₁(c)`. -/
theorem fuchsian_converse_finite {A : Finset ℂ} (A₁ B₁ C₁ : ℂ → ℂ) {c : ℂ} (hc : c ∈ A) :
    let f : ℂ → ℂ := fun z ↦ ∑ d ∈ A, A₁ d / (z - d)
    let g : ℂ → ℂ := fun z ↦ ∑ d ∈ A, (B₁ d / (z - d) ^ 2 + C₁ d / (z - d))
    let f₀ : ℂ → ℂ := fun z ↦ A₁ c + (z - c) * ∑ d ∈ A.erase c, A₁ d / (z - d)
    let g₀ : ℂ → ℂ := fun z ↦ B₁ c + C₁ c * (z - c) +
      (z - c) ^ 2 * ∑ d ∈ A.erase c, (B₁ d / (z - d) ^ 2 + C₁ d / (z - d))
    AnalyticAt ℂ f₀ c ∧ AnalyticAt ℂ g₀ c ∧ f₀ c = A₁ c ∧ g₀ c = B₁ c ∧
      (∀ z ≠ c, (z - c) * f z = f₀ z ∧ (z - c) ^ 2 * g z = g₀ z) ∧
      MeromorphicAt f c ∧ (-1 : WithTop ℤ) ≤ meromorphicOrderAt f c ∧
      MeromorphicAt g c ∧ (-2 : WithTop ℤ) ≤ meromorphicOrderAt g c := by
  classical
  intro f g f₀ g₀
  have hf_other : AnalyticAt ℂ (fun z ↦ ∑ d ∈ A.erase c, A₁ d / (z - d)) c :=
    analyticAt_sum_div_sub A₁ (by simp)
  have hg_other :
      AnalyticAt ℂ (fun z ↦ ∑ d ∈ A.erase c, (B₁ d / (z - d) ^ 2 + C₁ d / (z - d))) c :=
    analyticAt_sum_div_sub_sq_add B₁ C₁ (by simp)
  have hf₀_an : AnalyticAt ℂ f₀ c :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hf_other)
  have hg₀_an : AnalyticAt ℂ g₀ c :=
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))).add
      (((analyticAt_id.sub analyticAt_const).pow 2).mul hg_other)
  have heq : ∀ z ≠ c, (z - c) * f z = f₀ z ∧ (z - c) ^ 2 * g z = g₀ z := by
    intro z hzc
    have hzc' : z - c ≠ 0 := sub_ne_zero.mpr hzc
    constructor
    · simp only [f, f₀, ← Finset.add_sum_erase A _ hc, mul_add]
      congr 1
      field_simp
    · simp only [g, g₀, ← Finset.add_sum_erase A _ hc, mul_add]
      congr 1
      field_simp
  have hmf : MeromorphicAt f c := by
    have hev : f =ᶠ[𝓝[≠] c] fun z ↦ (z - c)⁻¹ * f₀ z := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ c)
      rw [← (heq z hz).left]
      field_simp [sub_ne_zero.mpr hz]
    exact (((MeromorphicAt.id c).sub (.const c c)).inv.mul hf₀_an.meromorphicAt).congr hev.symm
  have hmg : MeromorphicAt g c := by
    have hev : g =ᶠ[𝓝[≠] c] fun z ↦ ((z - c) ^ 2)⁻¹ * g₀ z := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ c)
      rw [← (heq z hz).right]
      field_simp [sub_ne_zero.mpr hz]
    exact ((((MeromorphicAt.id c).sub (.const c c)).pow 2).inv.mul
      hg₀_an.meromorphicAt).congr hev.symm
  have hsub_mer : MeromorphicAt (fun z : ℂ ↦ z - c) c := by fun_prop
  have hordf : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f c := by
    have hmul : 0 ≤ meromorphicOrderAt (fun z ↦ (z - c) * f z) c := by
      rw [meromorphicOrderAt_congr (eventually_nhdsWithin_of_forall fun z hz ↦ (heq z hz).left)]
      exact hf₀_an.meromorphicOrderAt_nonneg
    have h1 : meromorphicOrderAt (fun z ↦ z - c) c = 1 := meromorphicOrderAt_id_sub_const
    have hm : meromorphicOrderAt (fun z ↦ (z - c) * f z) c =
        meromorphicOrderAt (fun z ↦ z - c) c + meromorphicOrderAt f c := by
      simpa only [Pi.mul_def] using meromorphicOrderAt_mul hsub_mer hmf
    rw [hm, h1] at hmul
    cases hord : meromorphicOrderAt f c with
    | top => simp
    | coe n =>
      rw [hord] at hmul
      have hmul' : (0 : ℤ) ≤ 1 + n := WithTop.coe_le_coe.mp (by simpa using hmul)
      calc (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) := by norm_num
        _ ≤ (n : WithTop ℤ) := WithTop.coe_le_coe.mpr (by omega)
  have hordg : (-2 : WithTop ℤ) ≤ meromorphicOrderAt g c := by
    have hmul : 0 ≤ meromorphicOrderAt (fun z ↦ (z - c) ^ 2 * g z) c := by
      rw [meromorphicOrderAt_congr (eventually_nhdsWithin_of_forall fun z hz ↦ (heq z hz).right)]
      exact hg₀_an.meromorphicOrderAt_nonneg
    have h2 : meromorphicOrderAt (fun z ↦ (z - c) ^ 2) c = 2 := by
      have hm : meromorphicOrderAt (fun z ↦ (z - c) * (z - c)) c =
          meromorphicOrderAt (fun z ↦ z - c) c + meromorphicOrderAt (fun z ↦ z - c) c := by
        simpa only [Pi.mul_def] using meromorphicOrderAt_mul hsub_mer hsub_mer
      simp only [← sq, meromorphicOrderAt_id_sub_const] at hm
      exact hm.trans rfl
    have hm : meromorphicOrderAt (fun z ↦ (z - c) ^ 2 * g z) c =
        meromorphicOrderAt (fun z ↦ (z - c) ^ 2) c + meromorphicOrderAt g c := by
      have hpow_eq : ((fun z : ℂ ↦ z - c) ^ 2) = fun z : ℂ ↦ (z - c) ^ 2 := rfl
      have hm0 := meromorphicOrderAt_mul (hsub_mer.pow 2) hmg
      rw [Pi.mul_def, hpow_eq] at hm0
      exact hm0
    rw [hm, h2] at hmul
    cases hord : meromorphicOrderAt g c with
    | top => simp
    | coe n =>
      rw [hord] at hmul
      have hmul' : (0 : ℤ) ≤ 2 + n := WithTop.coe_le_coe.mp (by simpa using hmul)
      calc (-2 : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by norm_num
        _ ≤ (n : WithTop ℤ) := WithTop.coe_le_coe.mpr (by omega)
  refine ⟨hf₀_an, hg₀_an, by simp [f₀], by simp [g₀], heq, hmf, hordf, hmg, hordg⟩

/-- **Converse of Fuchs' theorem at `∞`.** Under the inversion `w(z) = u(1/z)` (`z ≠ 0`),
`w'' + f(z) w' + g(z) w = 0` becomes `u'' + f̃(t) u' + g̃(t) u = 0` (`t = 1/z`) with
`f̃(t) = 2/t - f(1/t)/t²` and `g̃(t) = g(1/t)/t⁴`. For the partial-fraction coefficients with
`∑ C₁(c) = 0`, `t f̃(t)` and `t² g̃(t)` extend analytically to `t = 0` with values `2 - ∑ A₁(c)`
and `∑ (B₁(c) + c C₁(c))`, so `∞` is at worst a regular singular point with indicial polynomial
`X(X + 1) - (∑ A₁) X + ∑ (B₁(c) + c C₁(c))`. -/
theorem fuchsian_converse_infty {A : Finset ℂ} (A₁ B₁ C₁ : ℂ → ℂ)
    (hsum : ∑ c ∈ A, C₁ c = 0) :
    let f : ℂ → ℂ := fun z ↦ ∑ c ∈ A, A₁ c / (z - c)
    let g : ℂ → ℂ := fun z ↦ ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))
    let fInf₀ : ℂ → ℂ := fun t ↦ 2 - ∑ c ∈ A, A₁ c / (1 - c * t)
    let gInf₀ : ℂ → ℂ := fun t ↦ ∑ c ∈ A, (B₁ c / (1 - c * t) ^ 2 + C₁ c * c / (1 - c * t))
    AnalyticAt ℂ fInf₀ 0 ∧ AnalyticAt ℂ gInf₀ 0 ∧
      fInf₀ 0 = 2 - ∑ c ∈ A, A₁ c ∧ gInf₀ 0 = ∑ c ∈ A, (B₁ c + c * C₁ c) ∧
      (∀ t ≠ 0, (∀ c ∈ A, 1 - c * t ≠ 0) →
        t * (2 / t - f t⁻¹ / t ^ 2) = fInf₀ t ∧ t ^ 2 * (g t⁻¹ / t ^ 4) = gInf₀ t) := by
  intro f g fInf₀ gInf₀
  have hden : ∀ c ∈ A, (1 - c * (0 : ℂ)) ≠ 0 := fun _ _ ↦ by simp
  have hlin : ∀ c : ℂ, AnalyticAt ℂ (fun t : ℂ ↦ 1 - c * t) 0 := fun c ↦
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hfInf_an : AnalyticAt ℂ fInf₀ 0 := by
    refine analyticAt_const.sub (Finset.analyticAt_fun_sum A fun c hc ↦ ?_)
    exact analyticAt_const.div (hlin c) (hden c hc)
  have hgInf_an : AnalyticAt ℂ gInf₀ 0 := by
    refine Finset.analyticAt_fun_sum A fun c hc ↦ ?_
    have h1 := (analyticAt_const (v := B₁ c)).div ((hlin c).pow 2) (pow_ne_zero 2 (hden c hc))
    have h2 := (analyticAt_const (v := C₁ c * c)).div (hlin c) (hden c hc)
    exact h1.add h2
  have hf0 : fInf₀ 0 = 2 - ∑ c ∈ A, A₁ c := by simp [fInf₀]
  have hg0 : gInf₀ 0 = ∑ c ∈ A, (B₁ c + c * C₁ c) := by
    simp [gInf₀, mul_comm]
  refine ⟨hfInf_an, hgInf_an, hf0, hg0, fun t ht0 hct ↦ ⟨?_, ?_⟩⟩
  · simp only [f, fInf₀]
    rw [mul_sub, mul_div_cancel₀ _ ht0, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have _ := hct c hc
    have hinv_sub : t⁻¹ - c = (1 - c * t) / t := by field_simp
    rw [hinv_sub]
    field_simp
  · simp only [g, gInf₀]
    have hinv_sub : ∀ c ∈ A, t⁻¹ - c = (1 - c * t) / t := fun c _ ↦ by field_simp
    have hsplit : (∑ c ∈ A, (B₁ c / (t⁻¹ - c) ^ 2 + C₁ c / (t⁻¹ - c))) =
        (∑ c ∈ A, (B₁ c * t ^ 2 / (1 - c * t) ^ 2 + C₁ c * c * t ^ 2 / (1 - c * t))) +
        t * ∑ c ∈ A, C₁ c := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have := hct c hc
      rw [hinv_sub c hc]
      field_simp
      ring
    rw [hsplit, hsum, mul_zero, add_zero, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have := hct c hc
    field_simp

/-- **Inversion of a second-order ODE under `w(z) = u(1/z)`.** On an open set avoiding `0`, if
`u` is twice differentiable near `z⁻¹`, then `w'' + f(z) w' + g(z) w = 0` at `z` holds iff
`u'' + (2/t - f(1/t)/t²) u' + (g(1/t)/t⁴) u = 0` at `t = z⁻¹`. -/
theorem ode_comp_inv_iff {f g u : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hu : DifferentiableAt ℂ u z⁻¹) (hdu : DifferentiableAt ℂ (deriv u) z⁻¹)
    (heu : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ u y⁻¹) :
    let t := z⁻¹
    (deriv (deriv (fun y ↦ u y⁻¹)) z + f z * deriv (fun y ↦ u y⁻¹) z + g z * u z⁻¹ = 0) ↔
      (deriv (deriv u) t + (2 / t - f t⁻¹ / t ^ 2) * deriv u t + (g t⁻¹ / t ^ 4) * u t = 0) := by
  intro t
  have hinv_d : HasDerivAt (fun y : ℂ ↦ y⁻¹) (-z⁻¹ ^ 2) z := by
    refine (hasDerivAt_inv hz).congr_deriv ?_
    field_simp
  have hd1 : deriv (fun y ↦ u y⁻¹) z = -z⁻¹ ^ 2 * deriv u t := by
    have := (hu.hasDerivAt.comp z hinv_d).deriv
    dsimp [Function.comp_def] at this
    rw [this]
    ring
  have hev : deriv (fun y ↦ u y⁻¹) =ᶠ[𝓝 z] fun y ↦ -y⁻¹ ^ 2 * deriv u y⁻¹ := by
    filter_upwards [eventually_ne_nhds hz, heu] with y hy0 hyu
    have hyinv : HasDerivAt (fun x : ℂ ↦ x⁻¹) (-y⁻¹ ^ 2) y := by
      refine (hasDerivAt_inv hy0).congr_deriv ?_
      field_simp
    have := (hyu.hasDerivAt.comp y hyinv).deriv
    dsimp [Function.comp_def] at this
    rw [this]
    ring
  have hd_pref : HasDerivAt (fun y : ℂ ↦ -y⁻¹ ^ 2) (2 * z⁻¹ ^ 3) z := by
    have h1 : HasDerivAt (fun y : ℂ ↦ -(y ^ 2)⁻¹) (-(-((2 * z) / (z ^ 2) ^ 2))) z := by
      convert (((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz)).neg) using 1
      · norm_num; ring
    refine (h1.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [inv_pow])).congr_deriv ?_
    field_simp
  have hd2 : deriv (deriv (fun y ↦ u y⁻¹)) z =
      2 * z⁻¹ ^ 3 * deriv u t + z⁻¹ ^ 4 * deriv (deriv u) t := by
    have hcomp := hdu.hasDerivAt.comp z hinv_d
    have hprod := (hd_pref.mul hcomp).congr_of_eventuallyEq hev
    rw [hprod.deriv]
    dsimp [Function.comp_def, t]
    ring
  rw [hd2, hd1]
  have htz : t⁻¹ = z := inv_inv z
  have ht0 : t ≠ 0 := inv_ne_zero hz
  rw [htz]
  constructor
  · intro h
    calc deriv (deriv u) t + (2 / t - f z / t ^ 2) * deriv u t + (g z / t ^ 4) * u t
        = (deriv (deriv u) t * t ^ 4 + (2 * t ^ 3 - f z * t ^ 2) * deriv u t + g z * u t) /
            t ^ 4 := by field_simp
      _ = (2 * z⁻¹ ^ 3 * deriv u t + z⁻¹ ^ 4 * deriv (deriv u) t + f z * (-z⁻¹ ^ 2 * deriv u t) +
            g z * u z⁻¹) / t ^ 4 := by simp only [t]; ring
      _ = 0 := by rw [h, zero_div]
  · intro h
    calc 2 * z⁻¹ ^ 3 * deriv u t + z⁻¹ ^ 4 * deriv (deriv u) t +
          f z * (-z⁻¹ ^ 2 * deriv u t) + g z * u z⁻¹
        = t ^ 4 *
            (deriv (deriv u) t + (2 / t - f z / t ^ 2) * deriv u t + (g z / t ^ 4) * u t) := by
          simp only [t]; field_simp; ring
      _ = 0 := by rw [h, mul_zero]

/-- **Check of 1.1 (`A = ∅`)**: the only Fuchsian equation with no finite singular points and `∞`
at worst regular singular is `w'' = 0`, whose exponents at `∞` are `{0, -1}`, summing to
`-1 = #∅ - 1`. -/
theorem fuchsian_empty_eq_zero {f g : ℂ → ℂ}
    (hf : ∀ z : ℂ, AnalyticAt ℂ f z) (hg : ∀ z : ℂ, AnalyticAt ℂ g z)
    (hf_inf : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z * f z‖ ≤ C)
    (hg_inf : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z ^ 2 * g z‖ ≤ C) :
    (∀ z, f z = 0 ∧ g z = 0) ∧
      ∀ X : ℂ, X ^ 2 + (1 - ∑ _c ∈ (∅ : Finset ℂ), (0 : ℂ)) * X +
        ∑ _c ∈ (∅ : Finset ℂ), (0 : ℂ) = (X - 0) * (X - (-1)) := by
  obtain ⟨A₁, B₁, C₁, _, hfg⟩ := fuchsian_partial_fractions (A := ∅)
    (fun z _ ↦ hf z) (fun z _ ↦ hg z) (fun c hc ↦ by simp at hc) (fun c hc ↦ by simp at hc)
    hf_inf hg_inf
  refine ⟨fun z ↦ ?_, fun X ↦ by simp; ring⟩
  simpa using hfg z (by simp)

/-- Indicial polynomial identity at `c ∈ A` and at `∞` matching `RegularSingularPoint`'s
convention `Q(X) = X(X - 1) + f₀ X + g₀`. -/
theorem fuchsian_indicial_eq {A : Finset ℂ} (A₁ B₁ C₁ : ℂ → ℂ) (c X : ℂ) :
    X * (X - 1) + A₁ c * X + B₁ c = X ^ 2 + (A₁ c - 1) * X + B₁ c ∧
      X * (X - 1) + (2 - ∑ d ∈ A, A₁ d) * X + ∑ d ∈ A, (B₁ d + d * C₁ d) =
        X ^ 2 + (1 - ∑ d ∈ A, A₁ d) * X + ∑ d ∈ A, (B₁ d + d * C₁ d) :=
  ⟨by ring, by ring⟩

/-! ### Section 1.2: Three singular points -/

/-- For distinct finite `c₁, c₂`, a Fuchsian equation with `A = {c₁, c₂}` and `∞` is uniquely
determined by its exponents `{ρ₁, ρ₁'}`, `{ρ₂, ρ₂'}`, `{σ, σ'}`: these satisfy the Fuchs relation
`ρ₁ + ρ₁' + ρ₂ + ρ₂' + σ + σ' = 1`, `A₁` and `B₁` are determined by Vieta's formulas, and `C₁` is
uniquely determined by `C₁ c₁ + C₁ c₂ = 0` and `c₁ C₁ c₁ + c₂ C₁ c₂ = σ σ' - B₁ c₁ - B₁ c₂`. -/
theorem fuchsian_two_finite_singular_points_coeff {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂)
    (A₁ B₁ C₁ : ℂ → ℂ) (ρ₁ ρ₁' ρ₂ ρ₂' σ σ' : ℂ)
    (hC : C₁ c₁ + C₁ c₂ = 0)
    (h1 : ∀ X : ℂ, X ^ 2 + (A₁ c₁ - 1) * X + B₁ c₁ = (X - ρ₁) * (X - ρ₁'))
    (h2 : ∀ X : ℂ, X ^ 2 + (A₁ c₂ - 1) * X + B₁ c₂ = (X - ρ₂) * (X - ρ₂'))
    (hinf : ∀ X : ℂ, X ^ 2 + (1 - (A₁ c₁ + A₁ c₂)) * X +
      (B₁ c₁ + c₁ * C₁ c₁ + (B₁ c₂ + c₂ * C₁ c₂)) = (X - σ) * (X - σ')) :
    ρ₁ + ρ₁' + ρ₂ + ρ₂' + σ + σ' = 1 ∧
      A₁ c₁ = 1 - ρ₁ - ρ₁' ∧ B₁ c₁ = ρ₁ * ρ₁' ∧
      A₁ c₂ = 1 - ρ₂ - ρ₂' ∧ B₁ c₂ = ρ₂ * ρ₂' ∧
      C₁ c₁ = -C₁ c₂ ∧
      c₁ * C₁ c₁ + c₂ * C₁ c₂ = σ * σ' - B₁ c₁ - B₁ c₂ ∧
      C₁ c₁ = (σ * σ' - ρ₁ * ρ₁' - ρ₂ * ρ₂') / (c₁ - c₂) ∧
      C₁ c₂ = (σ * σ' - ρ₁ * ρ₁' - ρ₂ * ρ₂') / (c₂ - c₁) := by
  have hA1 : A₁ c₁ = 1 - ρ₁ - ρ₁' := by linear_combination h1 1 - h1 0
  have hB1 : B₁ c₁ = ρ₁ * ρ₁' := by linear_combination h1 0
  have hA2 : A₁ c₂ = 1 - ρ₂ - ρ₂' := by linear_combination h2 1 - h2 0
  have hB2 : B₁ c₂ = ρ₂ * ρ₂' := by linear_combination h2 0
  have hSinf : 1 - (A₁ c₁ + A₁ c₂) = -(σ + σ') := by linear_combination hinf 1 - hinf 0
  have hPinf : B₁ c₁ + c₁ * C₁ c₁ + (B₁ c₂ + c₂ * C₁ c₂) = σ * σ' := by
    linear_combination hinf 0
  have hfuchs : ρ₁ + ρ₁' + ρ₂ + ρ₂' + σ + σ' = 1 := by linear_combination hSinf + hA1 + hA2
  have hCc : C₁ c₁ = -C₁ c₂ := eq_neg_of_add_eq_zero_left hC
  have hlin : c₁ * C₁ c₁ + c₂ * C₁ c₂ = σ * σ' - B₁ c₁ - B₁ c₂ := by linear_combination hPinf
  have h12 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
  have h21 : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hc.symm
  have hC1 : C₁ c₁ = (σ * σ' - ρ₁ * ρ₁' - ρ₂ * ρ₂') / (c₁ - c₂) := by
    rw [eq_div_iff h12]
    linear_combination hlin - c₂ * hC - hB1 - hB2
  have hC2 : C₁ c₂ = (σ * σ' - ρ₁ * ρ₁' - ρ₂ * ρ₂') / (c₂ - c₁) := by
    rw [eq_div_iff h21]
    linear_combination hlin - c₁ * hC - hB1 - hB2
  exact ⟨hfuchs, hA1, hB1, hA2, hB2, hCc, hlin, hC1, hC2⟩

/-- **Check of 1.2**: for `A = {0, 1}` with exponents `{0, 1 - c}`, `{0, c - a - b}`, `{a, b}`,
the reconstruction recovers `A₁(0) = c`, `A₁(1) = a + b + 1 - c`, `B₁ = 0`, `C₁(0) = -a b`,
`C₁(1) = a b`, i.e. the Gauss hypergeometric equation. -/
theorem fuchsian_two_finite_singular_points_hypergeometric_check (a b c : ℂ) :
    let A₁ : ℂ → ℂ := fun z ↦ if z = 0 then c else a + b + 1 - c
    let B₁ : ℂ → ℂ := fun _ ↦ 0
    let C₁ : ℂ → ℂ := fun z ↦ if z = 0 then -(a * b) else a * b
    (C₁ 0 + C₁ 1 = 0 ∧
      (∀ X : ℂ, X ^ 2 + (A₁ 0 - 1) * X + B₁ 0 = (X - 0) * (X - (1 - c))) ∧
      (∀ X : ℂ, X ^ 2 + (A₁ 1 - 1) * X + B₁ 1 = (X - 0) * (X - (c - a - b))) ∧
      (∀ X : ℂ, X ^ 2 + (1 - (A₁ 0 + A₁ 1)) * X + (B₁ 0 + 0 * C₁ 0 + (B₁ 1 + 1 * C₁ 1)) =
        (X - a) * (X - b))) ∧
      ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
        (A₁ 0 / z + A₁ 1 / (z - 1)) = (c - (a + b + 1) * z) / (z * (1 - z)) ∧
        ((B₁ 0 / z ^ 2 + C₁ 0 / z) + (B₁ 1 / (z - 1) ^ 2 + C₁ 1 / (z - 1))) =
          -(a * b) / (z * (1 - z)) := by
  intro A₁ B₁ C₁
  refine ⟨⟨by simp [C₁], fun X ↦ by simp [A₁, B₁]; ring,
    fun X ↦ by simp [A₁, B₁]; ring, fun X ↦ by simp [A₁, B₁, C₁]; ring⟩, fun z hz0 hz1 ↦ ?_⟩
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  simp only [A₁, B₁, C₁, ↓reduceIte, one_ne_zero]
  constructor
  · field_simp; ring
  · field_simp; ring

/-- **DLMF 15.11.7 (`γ = ∞` case)**: for distinct `c₁, c₂` and exponents satisfying
`ρ₁ + ρ₁' + ρ₂ + ρ₂' + σ + σ' = 1`, setting
`w(x) = (x - c₁)^{ρ₁} (x - c₂)^{ρ₂} u((x - c₁)/(c₂ - c₁))` transforms the Fuchsian equation on
`{c₁, c₂, ∞}` at `z` into `(c₂ - c₁)⁻² (ζ(1 - ζ))⁻¹` times the hypergeometric equation for `u` at
`ζ = (z - c₁)/(c₂ - c₁)` with `a = ρ₁ + ρ₂ + σ`, `b = ρ₁ + ρ₂ + σ'`, `c = 1 + ρ₁ - ρ₁'`. -/
theorem fuchsian_two_finite_singular_points_residual_eq_mul_hypergeometric
    {c₁ c₂ ρ₁ ρ₁' ρ₂ ρ₂' σ σ' : ℂ} (hc : c₁ ≠ c₂)
    (hfuchs : ρ₁ + ρ₁' + ρ₂ + ρ₂' + σ + σ' = 1)
    {u : ℂ → ℂ} {z : ℂ} (hz1 : z - c₁ ∈ slitPlane) (hz2 : z - c₂ ∈ slitPlane)
    (hu : AnalyticAt ℂ u ((z - c₁) / (c₂ - c₁))) :
    let ζ : ℂ := (z - c₁) / (c₂ - c₁)
    let w : ℂ → ℂ := fun x ↦ (x - c₁) ^ ρ₁ * (x - c₂) ^ ρ₂ * u ((x - c₁) / (c₂ - c₁))
    let fz : ℂ := (1 - ρ₁ - ρ₁') / (z - c₁) + (1 - ρ₂ - ρ₂') / (z - c₂)
    let C₁c := (σ * σ' - ρ₁ * ρ₁' - ρ₂ * ρ₂') / (c₁ - c₂)
    let gz : ℂ := (ρ₁ * ρ₁') / (z - c₁) ^ 2 + C₁c / (z - c₁) +
      ((ρ₂ * ρ₂') / (z - c₂) ^ 2 + (-C₁c) / (z - c₂))
    deriv (deriv w) z + fz * deriv w z + gz * w z =
      (z - c₁) ^ ρ₁ * (z - c₂) ^ ρ₂ / ((c₂ - c₁) ^ 2 * ζ * (1 - ζ)) *
        (ζ * (1 - ζ) * deriv (deriv u) ζ +
          (1 + ρ₁ - ρ₁' - ((ρ₁ + ρ₂ + σ) + (ρ₁ + ρ₂ + σ') + 1) * ζ) * deriv u ζ -
          (ρ₁ + ρ₂ + σ) * (ρ₁ + ρ₂ + σ') * u ζ) := by
  intro ζ w fz C₁c gz
  have hz1' : z - c₁ ≠ 0 := slitPlane_ne_zero hz1
  have hz2' : z - c₂ ≠ 0 := slitPlane_ne_zero hz2
  have h21 : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hc.symm
  let T : ℂ → ℂ := fun x ↦ (x - c₁) / (c₂ - c₁)
  let P : ℂ → ℂ := fun x ↦ (x - c₁) ^ ρ₁ * (x - c₂) ^ ρ₂
  let L : ℂ → ℂ := fun x ↦ ρ₁ / (x - c₁) + ρ₂ / (x - c₂)
  have hP_ev : ∀ᶠ x in 𝓝 z, x - c₁ ∈ slitPlane ∧ x - c₂ ∈ slitPlane :=
    ((continuousAt_id.sub continuousAt_const).eventually_mem (isOpen_slitPlane.mem_nhds hz1)).and
      ((continuousAt_id.sub continuousAt_const).eventually_mem (isOpen_slitPlane.mem_nhds hz2))
  have hP_d : ∀ {x : ℂ}, x - c₁ ∈ slitPlane → x - c₂ ∈ slitPlane →
      HasDerivAt P (P x * L x) x := fun {x} hx1 hx2 ↦ by
    have hx1' := slitPlane_ne_zero hx1
    have hx2' := slitPlane_ne_zero hx2
    have hd1 : HasDerivAt (fun y : ℂ ↦ (y - c₁) ^ ρ₁)
        ((x - c₁) ^ ρ₁ * (ρ₁ / (x - c₁))) x := by
      refine (((hasDerivAt_id x).sub_const c₁).cpow_const hx1).congr_deriv ?_
      dsimp only [id]
      rw [cpow_sub _ _ hx1', cpow_one]
      field_simp
    have hd2 : HasDerivAt (fun y : ℂ ↦ (y - c₂) ^ ρ₂)
        ((x - c₂) ^ ρ₂ * (ρ₂ / (x - c₂))) x := by
      refine (((hasDerivAt_id x).sub_const c₂).cpow_const hx2).congr_deriv ?_
      dsimp only [id]
      rw [cpow_sub _ _ hx2', cpow_one]
      field_simp
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [P, L]
    ring
  have hL_d : HasDerivAt L (-ρ₁ / (z - c₁) ^ 2 - ρ₂ / (z - c₂) ^ 2) z := by
    have hd1 := ((hasDerivAt_const z ρ₁).div ((hasDerivAt_id z).sub_const c₁) hz1')
    have hd2 := ((hasDerivAt_const z ρ₂).div ((hasDerivAt_id z).sub_const c₂) hz2')
    refine (hd1.add hd2).congr_deriv ?_
    simp only [id, zero_mul, zero_sub, mul_one]
    ring
  have hP_dd : HasDerivAt (deriv P)
      (P z * (L z ^ 2 + (-ρ₁ / (z - c₁) ^ 2 - ρ₂ / (z - c₂) ^ 2))) z :=
    hasDerivAt_deriv_of_eventually_hasDerivAt_mul (hP_ev.mono fun _ hx ↦ hP_d hx.left hx.right)
      hL_d
  have hPa : AnalyticAt ℂ P z :=
    (((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hz1).mul
      ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hz2))
  have hTa : AnalyticAt ℂ T z := (analyticAt_id.sub analyticAt_const).div analyticAt_const h21
  have hT_d : HasDerivAt T (c₂ - c₁)⁻¹ z :=
    (((hasDerivAt_id z).sub_const c₁).div_const (c₂ - c₁)).congr_deriv (one_div _)
  have hT_dd : HasDerivAt (deriv T) 0 z := by
    have hev : deriv T = fun _ ↦ (c₂ - c₁)⁻¹ := funext fun x ↦
      ((((hasDerivAt_id x).sub_const c₁).div_const (c₂ - c₁)).congr_deriv (one_div _)).deriv
    rw [hev]
    exact hasDerivAt_const z _
  have hw_eq : w = fun x ↦ P x * u (T x) := rfl
  rw [hw_eq, (hPa.hasDerivAt_deriv_mul_comp hTa hu).deriv,
    (hPa.deriv_mul_comp_eventuallyEq hTa hu).eq_of_nhds,
    hP_dd.deriv, (hP_d hz1 hz2).deriv, hT_dd.deriv, hT_d.deriv]
  have hσ2 : σ' = 1 - ρ₁ - ρ₁' - ρ₂ - ρ₂' - σ := by linear_combination hfuchs
  subst hσ2
  dsimp only
  have hζ_eq : T z = ζ := rfl
  have hP_eq : P z = (z - c₁) ^ ρ₁ * (z - c₂) ^ ρ₂ := rfl
  rw [hζ_eq, hP_eq]
  have h12' : c₁ - c₂ = -(c₂ - c₁) := by ring
  have hζ₁ : 1 - ζ = -(z - c₂) / (c₂ - c₁) := by dsimp only [ζ]; field_simp; ring
  have hden : (z - c₁) ^ ρ₁ * (z - c₂) ^ ρ₂ / ((c₂ - c₁) ^ 2 * ζ * (1 - ζ)) =
      -((z - c₁) ^ ρ₁ * (z - c₂) ^ ρ₂) / ((z - c₁) * (z - c₂)) := by
    rw [hζ₁]
    dsimp only [ζ]
    field_simp
  rw [hden, hζ₁]
  dsimp only [fz, C₁c, gz, L, ζ]
  rw [h12']
  generalize u ((z - c₁) / (c₂ - c₁)) = U0
  generalize deriv u ((z - c₁) / (c₂ - c₁)) = U1
  generalize deriv (deriv u) ((z - c₁) / (c₂ - c₁)) = U2
  generalize (z - c₁) ^ ρ₁ * (z - c₂) ^ ρ₂ = P0
  have hU2 : P0 * ((c₂ - c₁)⁻¹) ^ 2 =
      -P0 / ((z - c₁) * (z - c₂)) *
        ((z - c₁) / (c₂ - c₁) * (-(z - c₂) / (c₂ - c₁))) := by
    field_simp
  have hU1 : P0 * (2 * (ρ₁ / (z - c₁) + ρ₂ / (z - c₂)) * (c₂ - c₁)⁻¹) +
      ((1 - ρ₁ - ρ₁') / (z - c₁) + (1 - ρ₂ - ρ₂') / (z - c₂)) * (P0 * (c₂ - c₁)⁻¹) =
      -P0 / ((z - c₁) * (z - c₂)) * (1 + ρ₁ - ρ₁' -
        ((ρ₁ + ρ₂ + σ) + (ρ₁ + ρ₂ + (1 - ρ₁ - ρ₁' - ρ₂ - ρ₂' - σ)) + 1) *
          ((z - c₁) / (c₂ - c₁))) := by
    field_simp; ring
  have hU0 : P0 * ((ρ₁ / (z - c₁) + ρ₂ / (z - c₂)) ^ 2 +
        (-ρ₁ / (z - c₁) ^ 2 - ρ₂ / (z - c₂) ^ 2)) +
      ((1 - ρ₁ - ρ₁') / (z - c₁) + (1 - ρ₂ - ρ₂') / (z - c₂)) *
        (P0 * (ρ₁ / (z - c₁) + ρ₂ / (z - c₂))) +
      ((ρ₁ * ρ₁') / (z - c₁) ^ 2 +
          (σ * (1 - ρ₁ - ρ₁' - ρ₂ - ρ₂' - σ) - ρ₁ * ρ₁' - ρ₂ * ρ₂') / -(c₂ - c₁) / (z - c₁) +
        ((ρ₂ * ρ₂') / (z - c₂) ^ 2 +
          -((σ * (1 - ρ₁ - ρ₁' - ρ₂ - ρ₂' - σ) - ρ₁ * ρ₁' - ρ₂ * ρ₂') / -(c₂ - c₁)) /
            (z - c₂))) * P0 =
      -P0 / ((z - c₁) * (z - c₂)) *
        -((ρ₁ + ρ₂ + σ) * (ρ₁ + ρ₂ + (1 - ρ₁ - ρ₁' - ρ₂ - ρ₂' - σ))) := by
    field_simp; ring
  linear_combination U2 * hU2 + U1 * hU1 + U0 * hU0

/-- Vandermonde uniqueness and explicit reconstruction for three finite singular points `{α, β, γ}`
with `∞` ordinary: `∑ A₁ = 2`, `∑ C₁ = 0`, `∑ (B₁ + c C₁) = 0`, and `∑ (2 c B₁ + c^2 C₁) = 0`
force the equation to be Riemann's equation (DLMF 15.11.1–15.11.2). -/
theorem fuchsian_three_finite_singular_points_eq_riemann
    {α β γ : ℂ} (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    {A₁ B₁ C₁ : ℂ → ℂ} {a₁ a₂ b₁ b₂ c₁ c₂ : ℂ}
    (hAα : A₁ α = 1 - a₁ - a₂) (hBα : B₁ α = a₁ * a₂)
    (hAβ : A₁ β = 1 - b₁ - b₂) (hBβ : B₁ β = b₁ * b₂)
    (hAγ : A₁ γ = 1 - c₁ - c₂) (hBγ : B₁ γ = c₁ * c₂)
    (hinf1 : A₁ α + A₁ β + A₁ γ = 2)
    (hinf2 : C₁ α + C₁ β + C₁ γ = 0)
    (hinf3 : (B₁ α + α * C₁ α) + (B₁ β + β * C₁ β) + (B₁ γ + γ * C₁ γ) = 0)
    (hinf4 : (2 * α * B₁ α + α ^ 2 * C₁ α) + (2 * β * B₁ β + β ^ 2 * C₁ β) +
      (2 * γ * B₁ γ + γ ^ 2 * C₁ γ) = 0) :
    (a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1) ∧
      ∀ z : ℂ, z ≠ α → z ≠ β → z ≠ γ →
        (A₁ α / (z - α) + A₁ β / (z - β) + A₁ γ / (z - γ) =
          (1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)) ∧
        ((B₁ α / (z - α) ^ 2 + C₁ α / (z - α)) + (B₁ β / (z - β) ^ 2 + C₁ β / (z - β)) +
          (B₁ γ / (z - γ) ^ 2 + C₁ γ / (z - γ)) =
            ((α - β) * (α - γ) * a₁ * a₂ / (z - α) + (β - α) * (β - γ) * b₁ * b₂ / (z - β) +
              (γ - α) * (γ - β) * c₁ * c₂ / (z - γ)) / ((z - α) * (z - β) * (z - γ))) := by
  have hfuchs : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1 := by linear_combination -hinf1 + hAα + hAβ + hAγ
  refine ⟨hfuchs, fun z hzα hzβ hzγ ↦ ⟨by rw [hAα, hAβ, hAγ], ?_⟩⟩
  have h1 : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have h1' : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  have h2 : α - γ ≠ 0 := sub_ne_zero.mpr hαγ
  have h2' : γ - α ≠ 0 := sub_ne_zero.mpr hαγ.symm
  have h3 : β - γ ≠ 0 := sub_ne_zero.mpr hβγ
  have h3' : γ - β ≠ 0 := sub_ne_zero.mpr hβγ.symm
  have hzα' : z - α ≠ 0 := sub_ne_zero.mpr hzα
  have hzβ' : z - β ≠ 0 := sub_ne_zero.mpr hzβ
  have hzγ' : z - γ ≠ 0 := sub_ne_zero.mpr hzγ
  have hCα : C₁ α * ((α - β) * (α - γ)) =
      -(2 * α - β - γ) * B₁ α + (γ - β) * B₁ β + (β - γ) * B₁ γ := by
    linear_combination hinf4 - (β + γ) * hinf3 + β * γ * hinf2
  have hCβ : C₁ β * ((β - α) * (β - γ)) =
      (γ - α) * B₁ α - (2 * β - α - γ) * B₁ β + (α - γ) * B₁ γ := by
    linear_combination hinf4 - (α + γ) * hinf3 + α * γ * hinf2
  have hCγ : C₁ γ * ((γ - α) * (γ - β)) =
      (β - α) * B₁ α + (α - β) * B₁ β - (2 * γ - α - β) * B₁ γ := by
    linear_combination hinf4 - (α + β) * hinf3 + α * β * hinf2
  have hCα' : C₁ α = (-(2 * α - β - γ) * B₁ α + (γ - β) * B₁ β + (β - γ) * B₁ γ) /
      ((α - β) * (α - γ)) := (eq_div_iff (mul_ne_zero h1 h2)).mpr hCα
  have hCβ' : C₁ β = ((γ - α) * B₁ α - (2 * β - α - γ) * B₁ β + (α - γ) * B₁ γ) /
      ((β - α) * (β - γ)) := (eq_div_iff (mul_ne_zero h1' h3)).mpr hCβ
  have hCγ' : C₁ γ = ((β - α) * B₁ α + (α - β) * B₁ β - (2 * γ - α - β) * B₁ γ) /
      ((γ - α) * (γ - β)) := (eq_div_iff (mul_ne_zero h2' h3')).mpr hCγ
  rw [hCα', hCβ', hCγ', hBα, hBβ, hBγ]
  rw [← sub_eq_zero]
  field_simp
  ring

/-- For a Fuchsian equation with two singular points `c₁, ∞` (`A = {c₁}`), `C₁(c₁) = 0`, the
exponents `{ρ, ρ'}` at `c₁` and `{σ, σ'}` at `∞` satisfy `ρ + ρ' + σ + σ' = 0`, and
`{σ, σ'} = {-ρ, -ρ'}`. -/
theorem fuchsian_one_finite_singular_point_coeff {c₁ : ℂ} (A₁ B₁ C₁ : ℂ → ℂ)
    (ρ ρ' σ σ' : ℂ) (hC : C₁ c₁ = 0)
    (hfin : ∀ X : ℂ, X ^ 2 + (A₁ c₁ - 1) * X + B₁ c₁ = (X - ρ) * (X - ρ'))
    (hinf : ∀ X : ℂ, X ^ 2 + (1 - A₁ c₁) * X + (B₁ c₁ + c₁ * C₁ c₁) = (X - σ) * (X - σ')) :
    C₁ c₁ = 0 ∧ A₁ c₁ = 1 - ρ - ρ' ∧ B₁ c₁ = ρ * ρ' ∧
      ρ + ρ' + σ + σ' = 0 ∧ (σ = -ρ ∧ σ' = -ρ' ∨ σ = -ρ' ∧ σ' = -ρ) := by
  have hA : A₁ c₁ = 1 - ρ - ρ' := by linear_combination hfin 1 - hfin 0
  have hB : B₁ c₁ = ρ * ρ' := by linear_combination hfin 0
  have hS : ρ + ρ' + σ + σ' = 0 := by linear_combination hinf 1 - hinf 0 + hA
  have hP : σ * σ' = ρ * ρ' := by linear_combination -(hinf 0) + hB + c₁ * hC
  have hfac : (σ + ρ) * (σ + ρ') = 0 := by
    calc (σ + ρ) * (σ + ρ') = σ * (σ + ρ + ρ') + ρ * ρ' := by ring
      _ = σ * (-σ') + σ * σ' := by rw [show σ + ρ + ρ' = -σ' by linear_combination hS, hP]
      _ = 0 := by ring
  refine ⟨hC, hA, hB, hS, ?_⟩
  rcases mul_eq_zero.mp hfac with h | h
  · left; exact ⟨eq_neg_of_add_eq_zero_left h, by linear_combination hS - h⟩
  · right; exact ⟨eq_neg_of_add_eq_zero_left h, by linear_combination hS - h⟩

private theorem hasDerivAt_sub_cpow {c₁ ρ z : ℂ} (hz : z - c₁ ∈ slitPlane) :
    HasDerivAt (fun x : ℂ ↦ (x - c₁) ^ ρ) ((z - c₁) ^ ρ * (ρ / (z - c₁))) z := by
  have hz0 : z - c₁ ≠ 0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id z).sub_const c₁).cpow_const hz).congr_deriv ?_
  dsimp only [id]
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp

private theorem deriv_deriv_sub_cpow {c₁ ρ z : ℂ} (hz : z - c₁ ∈ slitPlane) :
    deriv (deriv (fun x : ℂ ↦ (x - c₁) ^ ρ)) z =
      (z - c₁) ^ ρ * (ρ * (ρ - 1) / (z - c₁) ^ 2) := by
  have hz0 : z - c₁ ≠ 0 := slitPlane_ne_zero hz
  have hev : ∀ᶠ x in 𝓝 z, HasDerivAt (fun y : ℂ ↦ (y - c₁) ^ ρ)
      ((x - c₁) ^ ρ * (ρ / (x - c₁))) x :=
    ((continuousAt_id.sub continuousAt_const).eventually_mem (isOpen_slitPlane.mem_nhds hz)).mono
      fun _ hx ↦ hasDerivAt_sub_cpow hx
  have hL : HasDerivAt (fun x : ℂ ↦ ρ / (x - c₁)) (-ρ / (z - c₁) ^ 2) z := by
    refine ((hasDerivAt_const z ρ).div ((hasDerivAt_id z).sub_const c₁) hz0).congr_deriv ?_
    simp only [id, zero_mul, zero_sub, mul_one]
  have hd2 := hasDerivAt_deriv_of_eventually_hasDerivAt_mul hev hL
  rw [hd2.deriv]
  field_simp
  ring

/-- The Frobenius basis functions `(z - c₁)^ρ` and `(z - c₁)^{ρ'}` solve the Fuchsian equation
with two singular points `{c₁, ∞}` (`C₁(c₁) = 0`) on `{z | z - c₁ ∈ slitPlane}`. -/
theorem fuchsian_one_finite_singular_point_basis_cpow {c₁ ρ ρ' : ℂ} :
    let w : ℂ → ℂ := fun z ↦ (z - c₁) ^ ρ
    DifferentiableOn ℂ w {z | z - c₁ ∈ slitPlane} ∧
      ∀ z, z - c₁ ∈ slitPlane →
        deriv (deriv w) z + ((1 - ρ - ρ') / (z - c₁)) * deriv w z +
          ((ρ * ρ') / (z - c₁) ^ 2) * w z = 0 := by
  intro w
  refine ⟨fun z hz ↦ (hasDerivAt_sub_cpow hz).differentiableAt.differentiableWithinAt,
    fun z hz ↦ ?_⟩
  have hz0 : z - c₁ ≠ 0 := slitPlane_ne_zero hz
  rw [deriv_deriv_sub_cpow hz, (hasDerivAt_sub_cpow hz).deriv]
  field_simp
  ring

/-- In the equal-exponent case `ρ' = ρ` for `{c₁, ∞}`, `w₂(z) = (z - c₁)^ρ * log (z - c₁)` also
solves the equation on `{z | z - c₁ ∈ slitPlane}`. -/
theorem fuchsian_one_finite_singular_point_basis_log {c₁ ρ : ℂ} :
    let w : ℂ → ℂ := fun z ↦ (z - c₁) ^ ρ * Complex.log (z - c₁)
    DifferentiableOn ℂ w {z | z - c₁ ∈ slitPlane} ∧
      ∀ z, z - c₁ ∈ slitPlane →
        deriv (deriv w) z + ((1 - 2 * ρ) / (z - c₁)) * deriv w z +
          (ρ ^ 2 / (z - c₁) ^ 2) * w z = 0 := by
  intro w
  refine ⟨fun z hz ↦ ((hasDerivAt_sub_cpow hz).mul
    (((hasDerivAt_id z).sub_const c₁).clog hz)).differentiableAt.differentiableWithinAt,
    fun z hz ↦ ?_⟩
  have hz0 : z - c₁ ≠ 0 := slitPlane_ne_zero hz
  let u : ℂ → ℂ := fun y ↦ y ^ ρ * Complex.log y
  have hw_eq : w = fun x ↦ u (x - c₁) := rfl
  have hu_diff : ∀ y ∈ slitPlane, DifferentiableAt ℂ (fun x : ℂ ↦ x ^ ρ) y := fun y hy ↦
    ((hasDerivAt_id y).cpow_const hy).differentiableAt
  have hU_ev : ∀ᶠ y in 𝓝 (z - c₁), DifferentiableAt ℂ (fun x : ℂ ↦ x ^ ρ) y :=
    Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) hu_diff
  have hu'_diff : DifferentiableAt ℂ (deriv (fun x : ℂ ↦ x ^ ρ)) (z - c₁) := by
    have hev : deriv (fun x : ℂ ↦ x ^ ρ) =ᶠ[𝓝 (z - c₁)] fun x ↦ x ^ ρ * (ρ / x) :=
      Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun y hy ↦ by
        simpa using (hasDerivAt_sub_cpow (c₁ := 0) (z := y) (by simpa using hy)).deriv
    have hd : DifferentiableAt ℂ (fun x : ℂ ↦ x ^ ρ * (ρ / x)) (z - c₁) :=
      (hu_diff _ hz).mul ((differentiableAt_const _).div differentiableAt_id hz0)
    exact hd.congr_of_eventuallyEq hev
  have hd1 : deriv w z = deriv u (z - c₁) := by
    rw [hw_eq, deriv_comp_sub_const u c₁ z]
  have hd2 : deriv (deriv w) z = deriv (deriv u) (z - c₁) := by
    have hfun : deriv w = fun x ↦ deriv u (x - c₁) := funext fun x ↦ by
      rw [hw_eq, deriv_comp_sub_const u c₁ x]
    rw [hfun, deriv_comp_sub_const (deriv u) c₁ z]
  have hu1 : deriv u (z - c₁) =
      deriv (fun x : ℂ ↦ x ^ ρ) (z - c₁) * Complex.log (z - c₁) +
        (z - c₁) ^ ρ * (z - c₁)⁻¹ :=
    Complex.deriv_mul_log (hu_diff _ hz) hz
  have hu2 : deriv (deriv u) (z - c₁) =
      deriv (deriv fun x : ℂ ↦ x ^ ρ) (z - c₁) * Complex.log (z - c₁) +
        2 * deriv (fun x : ℂ ↦ x ^ ρ) (z - c₁) * (z - c₁)⁻¹ -
        (z - c₁) ^ ρ * ((z - c₁) ^ 2)⁻¹ :=
    Complex.deriv_deriv_mul_log hU_ev hu'_diff hz
  have hp1 : deriv (fun x : ℂ ↦ x ^ ρ) (z - c₁) = (z - c₁) ^ ρ * (ρ / (z - c₁)) := by
    simpa using (hasDerivAt_sub_cpow (c₁ := 0) (z := z - c₁) (by simpa using hz)).deriv
  have hp2 : deriv (deriv fun x : ℂ ↦ x ^ ρ) (z - c₁) =
      (z - c₁) ^ ρ * (ρ * (ρ - 1) / (z - c₁) ^ 2) := by
    simpa using deriv_deriv_sub_cpow (c₁ := 0) (ρ := ρ) (z := z - c₁) (by simpa using hz)
  rw [hd2, hd1, hu2, hu1, hp2, hp1]
  dsimp only [w]
  field_simp
  ring

private theorem eqOn_linComb_of_wronskian_ne_zero {f g w w₁ w₂ : ℂ → ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hw : DifferentiableOn ℂ w U)
    (hode : ∀ z ∈ U, deriv (deriv w) z + f z * deriv w z + g z * w z = 0)
    (hw₁ : DifferentiableOn ℂ w₁ U)
    (hode₁ : ∀ z ∈ U, deriv (deriv w₁) z + f z * deriv w₁ z + g z * w₁ z = 0)
    (hw₂ : DifferentiableOn ℂ w₂ U)
    (hode₂ : ∀ z ∈ U, deriv (deriv w₂) z + f z * deriv w₂ z + g z * w₂ z = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hW : w₁ z₀ * deriv w₂ z₀ - w₂ z₀ * deriv w₁ z₀ ≠ 0) :
    ∃ α β : ℂ, ∀ z ∈ U, w z = α * w₁ z + β * w₂ z := by
  let W₀ : ℂ := w₁ z₀ * deriv w₂ z₀ - w₂ z₀ * deriv w₁ z₀
  let α : ℂ := (w z₀ * deriv w₂ z₀ - deriv w z₀ * w₂ z₀) / W₀
  let β : ℂ := (w₁ z₀ * deriv w z₀ - deriv w₁ z₀ * w z₀) / W₀
  refine ⟨α, β, fun z hz ↦ ?_⟩
  let u : ℂ → ℂ := fun x ↦ α * w₁ x + β * w₂ x
  have hu_diff : DifferentiableOn ℂ u U := (hw₁.const_mul α).add (hw₂.const_mul β)
  have hud : ∀ x ∈ U, deriv u x = α * deriv w₁ x + β * deriv w₂ x := fun x hx ↦ by
    have h1x := hw₁.differentiableAt (hUo.mem_nhds hx)
    have h2x := hw₂.differentiableAt (hUo.mem_nhds hx)
    exact ((h1x.hasDerivAt.const_mul α).add (h2x.hasDerivAt.const_mul β)).deriv
  have hudd : ∀ x ∈ U, deriv (deriv u) x =
      α * deriv (deriv w₁) x + β * deriv (deriv w₂) x := fun x hx ↦ by
    have hev : deriv u =ᶠ[𝓝 x] fun y ↦ α * deriv w₁ y + β * deriv w₂ y :=
      Filter.eventually_of_mem (hUo.mem_nhds hx) hud
    rw [hev.deriv_eq]
    have h1x := (hw₁.deriv hUo).differentiableAt (hUo.mem_nhds hx)
    have h2x := (hw₂.deriv hUo).differentiableAt (hUo.mem_nhds hx)
    exact ((h1x.hasDerivAt.const_mul α).add (h2x.hasDerivAt.const_mul β)).deriv
  have hu_ode : ∀ x ∈ U, deriv (deriv u) x + f x * deriv u x + g x * u x = 0 := fun x hx ↦ by
    rw [hudd x hx, hud x hx]
    linear_combination α * hode₁ x hx + β * hode₂ x hx
  have hu0 : u z₀ = w z₀ := by
    dsimp only [u, α, β]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hW]
    ring
  have hdu0 : deriv u z₀ = deriv w z₀ := by
    rw [hud z₀ hz₀]
    dsimp only [α, β]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hW]
    ring
  have hev_diff : ∀ᶠ x in 𝓝 z₀,
      deriv (deriv w) x + f x * deriv w x + g x * w x =
        deriv (deriv u) x + f x * deriv u x + g x * u x :=
    Filter.eventually_of_mem (hUo.mem_nhds hz₀) fun x hx ↦ (hode x hx).trans (hu_ode x hx).symm
  exact eqOn_of_deriv_deriv_add_mul_deriv_add_mul_eq hUo hUc hz₀ (hf z₀ hz₀) (hg z₀ hz₀)
    hw hu_diff hev_diff hu0.symm hdu0.symm hz

/-- **Classification of solutions with two singular points `{c₁, ∞}`** (Whittaker–Watson §10.8,
p. 208): on any open preconnected subset `U` of `{z | z - c₁ ∈ slitPlane}`, every solution of
`w'' + (1 - ρ - ρ')/(z - c₁) w' + (ρ ρ')/(z - c₁)² w = 0` is a linear combination of
`(z - c₁)^ρ` and `(z - c₁)^{ρ'}` when `ρ ≠ ρ'`, and of `(z - c₁)^ρ` and
`(z - c₁)^ρ log (z - c₁)` when `ρ = ρ'`. -/
theorem fuchsian_one_finite_singular_point_span {c₁ ρ ρ' : ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hU : U ⊆ {z | z - c₁ ∈ slitPlane})
    {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w U)
    (hode : ∀ z ∈ U, deriv (deriv w) z + ((1 - ρ - ρ') / (z - c₁)) * deriv w z +
      ((ρ * ρ') / (z - c₁) ^ 2) * w z = 0) :
    (ρ ≠ ρ' → ∃ α β : ℂ, ∀ z ∈ U, w z = α * (z - c₁) ^ ρ + β * (z - c₁) ^ ρ') ∧
      (ρ = ρ' → ∃ α β : ℂ, ∀ z ∈ U,
        w z = α * (z - c₁) ^ ρ + β * ((z - c₁) ^ ρ * Complex.log (z - c₁))) := by
  have hfan : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 - ρ - ρ') / (z - c₁)) U := fun z hz ↦
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (slitPlane_ne_zero (hU hz))
  have hgan : AnalyticOnNhd ℂ (fun z : ℂ ↦ (ρ * ρ') / (z - c₁) ^ 2) U := fun z hz ↦
    analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2)
      (pow_ne_zero 2 (slitPlane_ne_zero (hU hz)))
  constructor
  · intro hne
    rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · exact ⟨0, 0, fun _ h ↦ False.elim h⟩
    · rcases fuchsian_one_finite_singular_point_basis_cpow (c₁ := c₁) (ρ := ρ) (ρ' := ρ') with
        ⟨hb₁d, hb₁e⟩
      rcases fuchsian_one_finite_singular_point_basis_cpow (c₁ := c₁) (ρ := ρ') (ρ' := ρ) with
        ⟨hb₂d, hb₂e⟩
      have hz0' : z₀ - c₁ ≠ 0 := slitPlane_ne_zero (hU hz₀)
      have hW : (z₀ - c₁) ^ ρ * deriv (fun z ↦ (z - c₁) ^ ρ') z₀ -
          (z₀ - c₁) ^ ρ' * deriv (fun z ↦ (z - c₁) ^ ρ) z₀ ≠ 0 := by
        rw [(hasDerivAt_sub_cpow (hU hz₀)).deriv, (hasDerivAt_sub_cpow (hU hz₀)).deriv,
          show (z₀ - c₁) ^ ρ * ((z₀ - c₁) ^ ρ' * (ρ' / (z₀ - c₁))) -
              (z₀ - c₁) ^ ρ' * ((z₀ - c₁) ^ ρ * (ρ / (z₀ - c₁))) =
            (z₀ - c₁) ^ ρ * (z₀ - c₁) ^ ρ' * ((ρ' - ρ) / (z₀ - c₁)) by ring]
        exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hz0'))
          (cpow_ne_zero_iff.mpr (Or.inl hz0')))
          (div_ne_zero (sub_ne_zero.mpr hne.symm) hz0')
      exact eqOn_linComb_of_wronskian_ne_zero hUo hUc hfan hgan hw hode
        (hb₁d.mono hU) (fun z hz ↦ hb₁e z (hU hz))
        (hb₂d.mono hU) (fun z hz ↦ by
          have e2 := hb₂e z (hU hz)
          rwa [show 1 - ρ' - ρ = 1 - ρ - ρ' by ring, show ρ' * ρ = ρ * ρ' by ring] at e2)
        hz₀ hW
  · rintro rfl
    rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · exact ⟨0, 0, fun _ h ↦ False.elim h⟩
    · rcases fuchsian_one_finite_singular_point_basis_cpow (c₁ := c₁) (ρ := ρ) (ρ' := ρ) with
        ⟨hb₁d, hb₁e⟩
      rcases fuchsian_one_finite_singular_point_basis_log (c₁ := c₁) (ρ := ρ) with ⟨hb₂d, hb₂e⟩
      have hz0' : z₀ - c₁ ≠ 0 := slitPlane_ne_zero (hU hz₀)
      have h2d : deriv (fun z ↦ (z - c₁) ^ ρ * Complex.log (z - c₁)) z₀ =
          (z₀ - c₁) ^ ρ * (ρ / (z₀ - c₁)) * Complex.log (z₀ - c₁) +
            (z₀ - c₁) ^ ρ * (z₀ - c₁)⁻¹ := by
        simpa using ((hasDerivAt_sub_cpow (ρ := ρ) (hU hz₀)).fun_mul
          (((hasDerivAt_id z₀).sub_const c₁).clog (hU hz₀))).deriv
      have hW : (z₀ - c₁) ^ ρ * deriv (fun z ↦ (z - c₁) ^ ρ * Complex.log (z - c₁)) z₀ -
          ((z₀ - c₁) ^ ρ * Complex.log (z₀ - c₁)) * deriv (fun z ↦ (z - c₁) ^ ρ) z₀ ≠ 0 := by
        rw [(hasDerivAt_sub_cpow (hU hz₀)).deriv, h2d,
          show (z₀ - c₁) ^ ρ * ((z₀ - c₁) ^ ρ * (ρ / (z₀ - c₁)) * Complex.log (z₀ - c₁) +
              (z₀ - c₁) ^ ρ * (z₀ - c₁)⁻¹) -
              (z₀ - c₁) ^ ρ * Complex.log (z₀ - c₁) * ((z₀ - c₁) ^ ρ * (ρ / (z₀ - c₁))) =
            ((z₀ - c₁) ^ ρ) ^ 2 * (z₀ - c₁)⁻¹ by ring]
        exact mul_ne_zero (pow_ne_zero 2 (cpow_ne_zero_iff.mpr (Or.inl hz0'))) (inv_ne_zero hz0')
      exact eqOn_linComb_of_wronskian_ne_zero hUo hUc hfan hgan hw hode
        (hb₁d.mono hU) (fun z hz ↦ hb₁e z (hU hz))
        (hb₂d.mono hU) (fun z hz ↦ by
          have e2 := hb₂e z (hU hz)
          rwa [show 1 - 2 * ρ = 1 - ρ - ρ by ring, show ρ ^ 2 = ρ * ρ by ring] at e2)
        hz₀ hW

end TauCeti
