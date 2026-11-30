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
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.Meromorphic.PrincipalPart
import TauCeti.Analysis.Normed.Field.AtInfinity
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Deriv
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
* `TauCeti.fuchsian_coeff_unique`: uniqueness of the partial-fraction coefficients `(A₁, B₁, C₁)`.
* `TauCeti.fuchsian_converse_finite`, `TauCeti.fuchsian_converse_infty`,
  `TauCeti.ode_comp_inv_iff`, `TauCeti.secondOrderODE_eq_of_eventuallyEq`: converse regularity at
  finite singularities and at `∞` under `z ↦ 1/z`, and inversion/germ-congruence of second-order
  linear ODEs.
* `TauCeti.fuchsian_two_finite_singular_points_coeff`,
  `TauCeti.fuchsian_two_finite_singular_points_coeff_eq_hypergeometric`,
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

/-! ### Fuchs' theorem and the Fuchs relation -/

private theorem exists_analyticAt_sub_principalPart {f P : ℂ → ℂ} {c : ℂ}
    (hfc : MeromorphicAt f c) (Ppart : ℂ[X]) (Pother : ℂ → ℂ)
    (hPother : AnalyticAt ℂ Pother c)
    (hpart_eq : Ppart = meromorphicGerms.principalPart (meromorphicGerms.mk f hfc))
    (hPsplit : ∀ z, P z = Ppart.eval (z - c)⁻¹ + Pother z) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ (fun z ↦ f z - P z) =ᶠ[𝓝[≠] c] h := by
  obtain ⟨h, hh, hfh⟩ :=
    meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart (meromorphicGerms.mk f hfc)
  refine ⟨fun z ↦ h z - Pother z, hh.sub hPother, ?_⟩
  rw [AddSubgroupClass.coe_sub, meromorphicGerms.coe_mk, coe_evalInvSub, ← Germ.coe_sub,
    Germ.coe_eq] at hfh
  filter_upwards [hfh] with z hfz
  rw [← hpart_eq] at hfz
  dsimp only [Pi.sub_apply] at hfz
  rw [hPsplit z, ← hfz]; ring

private theorem fuchsian_partial_fractions_f {A : Finset ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∉ A, AnalyticAt ℂ f z)
    (hfA : ∀ c ∈ A, MeromorphicAt f c ∧ (-1 : WithTop ℤ) ≤ meromorphicOrderAt f c)
    (hf_inf : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z * f z‖ ≤ C) :
    ∃ A₁ : ℂ → ℂ, ∀ z ∉ A, f z = ∑ c ∈ A, A₁ c / (z - c) := by
  classical
  -- Extract the order-1 principal part coefficient `A₁(c)` at each `c ∈ A`.
  let Pf (c : ℂ) : ℂ[X] :=
    if hc : c ∈ A then meromorphicGerms.principalPart (meromorphicGerms.mk f (hfA c hc).left)
    else 0
  let A₁ (c : ℂ) : ℂ := (Pf c).coeff 1
  have hPf_eval {c : ℂ} (hc : c ∈ A) (z : ℂ) : (Pf c).eval (z - c)⁻¹ = A₁ c / (z - c) := by
    have hdeg : (Pf c).natDegree ≤ 1 := by
      simpa [Pf, hc] using meromorphicGerms.natDegree_principalPart_mk_le (hfA c hc).left (N := 1)
        (by simpa using (hfA c hc).right)
    have h0 : (Pf c).coeff 0 = 0 := by simp [Pf, hc, meromorphicGerms.coeff_zero_principalPart]
    rw [eq_X_add_C_of_natDegree_le_one hdeg]; simp [A₁, h0, div_eq_mul_inv]
  have han (B : Finset ℂ) {z : ℂ} (hz : z ∉ B) :
      AnalyticAt ℂ (fun w ↦ ∑ c ∈ B, A₁ c / (w - c)) z :=
    Finset.analyticAt_fun_sum B fun c hc ↦ (analyticAt_const (v := A₁ c)).div
      (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr fun h ↦ hz (h ▸ hc))
  -- The difference `f - ∑ A₁(c)/(z - c)` extends across `A` and tends to `0` at `∞`.
  have hf_lim : Tendsto f (cocompact ℂ) (𝓝 0) := by
    obtain ⟨R, C, hC⟩ := hf_inf
    refine tendsto_zero_of_isBoundedUnder_smul_of_tendsto_cobounded
      ⟨C, eventually_map.mpr ?_⟩
      (by rw [← Metric.cobounded_eq_cocompact]; exact tendsto_id)
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually (eventually_gt_atTop R)]
      with z hz
    simpa using hC z hz
  have hdiv (a c : ℂ) : Tendsto (fun z : ℂ ↦ a / (z - c)) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    simpa [div_eq_mul_inv] using
      ((tendsto_inv₀_cobounded).comp (tendsto_sub_const_cobounded c)).const_mul a
  have hrf := eqOn_const_of_differentiableOn_compl_finite_tendsto (S := (A : Set ℂ))
    A.finite_toSet (r := fun z ↦ f z - ∑ c ∈ A, A₁ c / (z - c)) (l := 0)
    (fun z hz ↦ ((hf z (by simpa using hz)).sub (han A (by simpa using hz))).differentiableAt
      |>.differentiableWithinAt)
    (fun c hc ↦ exists_analyticAt_sub_principalPart (hfA c hc).left (Pf c) _
      (han (A.erase c) (Finset.notMem_erase c A))
      (by dsimp only [Pf]; split_ifs <;> [rfl; exact absurd (Finset.mem_coe.mp hc) ‹_›])
      fun z ↦ by rw [hPf_eval hc z, Finset.add_sum_erase A (fun d ↦ A₁ d / (z - d)) hc])
    (by simpa using hf_lim.sub (tendsto_finsetSum A fun c _ ↦ hdiv (A₁ c) c))
  exact ⟨A₁, fun z hz ↦ sub_eq_zero.mp (hrf hz)⟩

private lemma fuchsian_principalPart_eval {g : ℂ → ℂ} {c : ℂ} (hg : MeromorphicAt g c)
    (hord : (-2 : WithTop ℤ) ≤ meromorphicOrderAt g c) (z : ℂ) :
    let Pg := meromorphicGerms.principalPart (meromorphicGerms.mk g hg)
    Pg.eval (z - c)⁻¹ = Pg.coeff 2 / (z - c) ^ 2 + Pg.coeff 1 / (z - c) := by
  intro Pg
  have hdeg : Pg.natDegree ≤ 2 := by
    simpa [Pg] using
      meromorphicGerms.natDegree_principalPart_mk_le hg (N := 2) (by simpa using hord)
  have h0 : Pg.coeff 0 = 0 := by simp [Pg, meromorphicGerms.coeff_zero_principalPart]
  have hPg_eq : Pg = C (Pg.coeff 2) * X ^ 2 + C (Pg.coeff 1) * X := by
    ext k; rcases k with _ | _ | _ | k
    · simp [h0]
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Pg.natDegree < k + 3)]
  rw [hPg_eq]; simp [div_eq_mul_inv]

private theorem fuchsian_partial_fractions_g {A : Finset ℂ} {g : ℂ → ℂ}
    (hg : ∀ z ∉ A, AnalyticAt ℂ g z)
    (hgA : ∀ c ∈ A, MeromorphicAt g c ∧ (-2 : WithTop ℤ) ≤ meromorphicOrderAt g c)
    (hg_inf : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z ^ 2 * g z‖ ≤ C) :
    ∃ B₁ C₁ : ℂ → ℂ,
      (∀ z ∉ A, g z = ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) ∧
      Tendsto (fun z ↦ z * g z) (cocompact ℂ) (𝓝 0) := by
  classical
  -- Extract the order-2 principal part coefficients `B₁(c), C₁(c)` at each `c ∈ A`.
  let Pg (c : ℂ) : ℂ[X] :=
    if hc : c ∈ A then meromorphicGerms.principalPart (meromorphicGerms.mk g (hgA c hc).left)
    else 0
  let B₁ (c : ℂ) : ℂ := (Pg c).coeff 2
  let C₁ (c : ℂ) : ℂ := (Pg c).coeff 1
  have hPg_eval {c : ℂ} (hc : c ∈ A) (z : ℂ) :
      (Pg c).eval (z - c)⁻¹ = B₁ c / (z - c) ^ 2 + C₁ c / (z - c) := by
    simpa only [Pg, B₁, C₁, hc, ↓reduceDIte] using
      fuchsian_principalPart_eval (hgA c hc).left (hgA c hc).right z
  have han (B : Finset ℂ) {z : ℂ} (hz : z ∉ B) :
      AnalyticAt ℂ (fun w ↦ ∑ c ∈ B, (B₁ c / (w - c) ^ 2 + C₁ c / (w - c))) z :=
    Finset.analyticAt_fun_sum B fun c hc ↦ by
      have hzc : z - c ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (h ▸ hc)
      exact (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2)
        (pow_ne_zero 2 hzc)).add (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hzc)
  -- Boundedness of `z² g(z)` gives `z g(z) → 0` and `g(z) → 0` at `∞`.
  have hzg : Tendsto (fun z ↦ z * g z) (cocompact ℂ) (𝓝 0) := by
    obtain ⟨R, C, hC⟩ := hg_inf
    refine tendsto_zero_of_isBoundedUnder_smul_of_tendsto_cobounded
      ⟨C, eventually_map.mpr ?_⟩
      (by rw [← Metric.cobounded_eq_cocompact]; exact tendsto_id)
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually (eventually_gt_atTop R)]
      with z hz
    simpa [id, smul_eq_mul, sq, mul_assoc] using hC z hz
  have hg_lim : Tendsto g (cocompact ℂ) (𝓝 0) :=
    tendsto_zero_of_tendsto_mul_cobounded Metric.cobounded_eq_cocompact.ge hzg
  have hdiv (a c : ℂ) : Tendsto (fun z : ℂ ↦ a / (z - c)) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    simpa [div_eq_mul_inv] using
      ((tendsto_inv₀_cobounded).comp (tendsto_sub_const_cobounded c)).const_mul a
  have hdiv2 (a c : ℂ) : Tendsto (fun z : ℂ ↦ a / (z - c) ^ 2) (cocompact ℂ) (𝓝 0) := by
    simpa only [sq, mul_zero, div_mul_div_comm, mul_one] using (hdiv a c).mul (hdiv 1 c)
  have hrg := eqOn_const_of_differentiableOn_compl_finite_tendsto (S := (A : Set ℂ))
    A.finite_toSet (r := fun z ↦ g z - ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) (l := 0)
    (fun z hz ↦ ((hg z (by simpa using hz)).sub (han A (by simpa using hz))).differentiableAt
      |>.differentiableWithinAt)
    (fun c hc ↦ exists_analyticAt_sub_principalPart (hgA c hc).left (Pg c) _
      (han (A.erase c) (Finset.notMem_erase c A))
      (by dsimp only [Pg]; split_ifs <;> [rfl; exact absurd (Finset.mem_coe.mp hc) ‹_›])
      fun z ↦ by
        rw [hPg_eval hc z, Finset.add_sum_erase A (fun d ↦ B₁ d / (z - d) ^ 2 + C₁ d / (z - d)) hc])
    (by simpa using hg_lim.sub (tendsto_finsetSum A fun c _ ↦ (hdiv2 (B₁ c) c).add (hdiv (C₁ c) c)))
  exact ⟨B₁, C₁, fun z hz ↦ sub_eq_zero.mp (hrg hz), hzg⟩

private theorem fuchsian_partial_fractions_sumC {A : Finset ℂ} {g B₁ C₁ : ℂ → ℂ}
    (hg_eq : ∀ z ∉ A, g z = ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)))
    (hzg : Tendsto (fun z ↦ z * g z) (cocompact ℂ) (𝓝 0)) :
    ∑ c ∈ A, C₁ c = 0 := by
  have hdiv (a c : ℂ) : Tendsto (fun z : ℂ ↦ a / (z - c)) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    simpa [div_eq_mul_inv] using
      ((tendsto_inv₀_cobounded).comp (tendsto_sub_const_cobounded c)).const_mul a
  have hterm (c : ℂ) :
      Tendsto (fun z : ℂ ↦ z * (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) (cocompact ℂ) (𝓝 (C₁ c)) := by
    have hev_ne : ∀ᶠ z in cocompact ℂ, z ≠ c := by
      filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop ‖c‖)]
        with z hz hzc; exact absurd hzc (by rintro rfl; exact lt_irrefl _ hz)
    have hz_div : Tendsto (fun z : ℂ ↦ z / (z - c)) (cocompact ℂ) (𝓝 1) := by
      have hev' : (fun z : ℂ ↦ z / (z - c)) =ᶠ[cocompact ℂ] fun z : ℂ ↦ 1 + c / (z - c) :=
        hev_ne.mono fun z hzc ↦ by have := sub_ne_zero.mpr hzc; field_simp; ring
      simpa using (tendsto_const_nhds.add (hdiv c c)).congr' hev'.symm
    have hev : (fun z : ℂ ↦ z * (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))) =ᶠ[cocompact ℂ]
        fun z : ℂ ↦ B₁ c * (z / (z - c)) * (1 / (z - c)) + C₁ c * (z / (z - c)) :=
      hev_ne.mono fun z hzc ↦ by have := sub_ne_zero.mpr hzc; field_simp
    have h1 := ((tendsto_const_nhds (x := B₁ c)).mul hz_div).mul (hdiv 1 c)
    have h2 := (tendsto_const_nhds (x := C₁ c)).mul hz_div
    exact ((h1.add h2).congr' hev.symm).trans (by simp)
  have hsum_lim : Tendsto (fun z : ℂ ↦ z * g z) (cocompact ℂ) (𝓝 (∑ c ∈ A, C₁ c)) :=
    (tendsto_finsetSum A fun c _ ↦ hterm c).congr'
      (Eventually.mono A.finite_toSet.isCompact.compl_mem_cocompact fun z hz ↦ by
        dsimp only; rw [hg_eq z hz, Finset.mul_sum])
  exact tendsto_nhds_unique hsum_lim hzg

/-- **Fuchs' theorem for second-order equations** (Haraoka Theorem 4.3, p. 31; Kristensson
Theorem 3.1, p. 32). If `f`, `g` are analytic off a finite set `A`, have poles of order at most
`1` and `2` at its points, and `z f(z)`, `z² g(z)` are bounded near `∞` (so every point of `A`
and `∞` is regular singular or ordinary), then `f` and `g` have the Fuchsian partial-fraction
form, with the residues of `g` summing to `0`. -/
theorem fuchsian_partial_fractions {A : Finset ℂ} {f g : ℂ → ℂ}
    (hf : ∀ z ∉ A, AnalyticAt ℂ f z) (hg : ∀ z ∉ A, AnalyticAt ℂ g z)
    (hfA : ∀ c ∈ A, MeromorphicAt f c ∧ (-1 : WithTop ℤ) ≤ meromorphicOrderAt f c)
    (hgA : ∀ c ∈ A, MeromorphicAt g c ∧ (-2 : WithTop ℤ) ≤ meromorphicOrderAt g c)
    (hf_inf : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z * f z‖ ≤ C)
    (hg_inf : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z ^ 2 * g z‖ ≤ C) :
    ∃ A₁ B₁ C₁ : ℂ → ℂ, ∑ c ∈ A, C₁ c = 0 ∧ ∀ z ∉ A,
      f z = ∑ c ∈ A, A₁ c / (z - c) ∧
      g z = ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)) := by
  obtain ⟨A₁, hf_eq⟩ := fuchsian_partial_fractions_f hf hfA hf_inf
  obtain ⟨B₁, C₁, hg_eq, hzg⟩ := fuchsian_partial_fractions_g hg hgA hg_inf
  exact ⟨A₁, B₁, C₁, fuchsian_partial_fractions_sumC hg_eq hzg, fun z hz ↦ ⟨hf_eq z hz, hg_eq z hz⟩⟩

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
  have hinf : σ + σ' = (∑ c ∈ A, A₁ c) - 1 := by linear_combination hσ 1 - hσ 0
  rw [Finset.sum_congr rfl hfin, hinf, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  ring

/-- Uniqueness of the Fuchsian partial-fraction coefficients `(A₁, B₁, C₁)` on `A`. -/
theorem fuchsian_coeff_unique {A : Finset ℂ} {A₁ A₁' B₁ B₁' C₁ C₁' : ℂ → ℂ}
    (hf : ∀ z ∉ A, ∑ c ∈ A, A₁ c / (z - c) = ∑ c ∈ A, A₁' c / (z - c))
    (hg : ∀ z ∉ A, ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)) =
      ∑ c ∈ A, (B₁' c / (z - c) ^ 2 + C₁' c / (z - c))) :
    ∀ c ∈ A, A₁ c = A₁' c ∧ B₁ c = B₁' c ∧ C₁ c = C₁' c := by
  have hA₁ : ∀ c ∈ A, ∀ j < 1, (fun c _ ↦ A₁ c - A₁' c) c j = 0 :=
    eq_zero_of_sum_sum_div_sub_pow_eq (A := A) (N := 1) (g := 0) (fun _ _ ↦ continuousAt_const)
      fun z hz ↦ by
        simpa [← Finset.sum_sub_distrib, sub_div] using sub_eq_zero.mpr (hf z hz)
  have hBC : ∀ c ∈ A, ∀ j < 2,
      (fun c j ↦ if j = 0 then C₁ c - C₁' c else B₁ c - B₁' c) c j = 0 :=
    eq_zero_of_sum_sum_div_sub_pow_eq (A := A) (N := 2) (g := 0) (fun _ _ ↦ continuousAt_const)
      fun z hz ↦ by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.one_ne_zero, ↓reduceIte, pow_one, Pi.zero_apply]
        rw [← sub_eq_zero.mpr (hg z hz), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
  exact fun c hc ↦
    ⟨sub_eq_zero.mp (hA₁ c hc 0 (by omega)), sub_eq_zero.mp (hBC c hc 1 (by omega)),
      sub_eq_zero.mp (hBC c hc 0 (by omega))⟩

/-- **Converse of Fuchs' theorem at finite points.** For `f(z) = ∑_{d ∈ A} A₁(d)/(z - d)`
and `g(z) = ∑_{d ∈ A} (B₁(d)/(z - d)² + C₁(d)/(z - d))`, each `c ∈ A` is at worst a
regular singular point: `(z - c) f(z)` and `(z - c)² g(z)` extend analytically to `c` with
values `A₁(c)` and `B₁(c)`, and the indicial polynomial at `c` is
`X² + (A₁(c) - 1) X + B₁(c)`. -/
theorem fuchsian_converse_finite {A : Finset ℂ} (A₁ B₁ C₁ : ℂ → ℂ) {c : ℂ}
    (hc : c ∈ A) :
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
  have hsub_ne : ∀ d ∈ A.erase c, c - d ≠ 0 :=
    fun d hd ↦ sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm
  have hf₀_an : AnalyticAt ℂ f₀ c :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul
      (Finset.analyticAt_fun_sum (A.erase c) fun d hd ↦
        analyticAt_const.div (analyticAt_id.sub analyticAt_const) (hsub_ne d hd)))
  have hg₀_an : AnalyticAt ℂ g₀ c :=
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))).add
      (((analyticAt_id.sub analyticAt_const).pow 2).mul
        (Finset.analyticAt_fun_sum (A.erase c) fun d hd ↦
          (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2)
            (pow_ne_zero 2 (hsub_ne d hd))).add
            (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (hsub_ne d hd))))
  have heq : ∀ z ≠ c, (z - c) * f z = f₀ z ∧ (z - c) ^ 2 * g z = g₀ z := fun z hzc ↦ by
    have hzc' : z - c ≠ 0 := sub_ne_zero.mpr hzc
    constructor
    · simp only [f, f₀, ← Finset.add_sum_erase A _ hc, mul_add]; congr 1; field_simp
    · simp only [g, g₀, ← Finset.add_sum_erase A _ hc, mul_add]; congr 1; field_simp
  obtain ⟨hmf, hordf⟩ := meromorphicAt_and_neg_le_meromorphicOrderAt_of_pow_sub_mul 1 hf₀_an
    (eventually_nhdsWithin_of_forall fun z hz ↦ by simpa using (heq z hz).left)
  obtain ⟨hmg, hordg⟩ := meromorphicAt_and_neg_le_meromorphicOrderAt_of_pow_sub_mul 2 hg₀_an
    (eventually_nhdsWithin_of_forall fun z hz ↦ (heq z hz).right)
  exact ⟨hf₀_an, hg₀_an, by simp [f₀], by simp [g₀], heq, hmf, hordf, hmg, hordg⟩

/-- **Converse of Fuchs' theorem at `∞`.** Under the inversion `w(z) = u(1/z)` (`z ≠ 0`),
`w'' + f(z) w' + g(z) w = 0` becomes `u'' + fInf(t) u' + gInf(t) u = 0` (`t = 1/z`) with
`fInf(t) = 2/t - f(1/t)/t²` and `gInf(t) = g(1/t)/t⁴`. For the partial-fraction coefficients
with `∑ C₁(c) = 0`, `t fInf(t)` and `t² gInf(t)` extend analytically to `t = 0` with values
`2 - ∑ A₁(c)` and `∑ (B₁(c) + c C₁(c))`, so `∞` is at worst a regular singular point
with indicial polynomial `X(X + 1) - (∑ A₁) X + ∑ (B₁(c) + c C₁(c))`. -/
theorem fuchsian_converse_infty {A : Finset ℂ} (A₁ B₁ C₁ : ℂ → ℂ)
    (hsum : ∑ c ∈ A, C₁ c = 0) :
    let f : ℂ → ℂ := fun z ↦ ∑ c ∈ A, A₁ c / (z - c)
    let g : ℂ → ℂ := fun z ↦ ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c))
    let fInf₀ : ℂ → ℂ := fun t ↦ 2 - ∑ c ∈ A, A₁ c / (1 - c * t)
    let gInf₀ : ℂ → ℂ :=
      fun t ↦ ∑ c ∈ A, (B₁ c / (1 - c * t) ^ 2 + C₁ c * c / (1 - c * t))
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

/-- **Inversion of a second-order ODE under `w(z) = u(1/z)`.** At a point `z ≠ 0`, if `u` is
complex differentiable near `z⁻¹`, then `w'' + f(z) w' + g(z) w = 0` at `z` holds iff
`u'' + (2/t - f(1/t)/t²) u' + (g(1/t)/t⁴) u = 0` at `t = z⁻¹`. -/
theorem ode_comp_inv_iff {f g u : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (heu : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ u y⁻¹) :
    let t := z⁻¹
    (deriv (deriv (fun y ↦ u y⁻¹)) z + f z * deriv (fun y ↦ u y⁻¹) z +
        g z * u z⁻¹ = 0) ↔
      (deriv (deriv u) t + (2 / t - f t⁻¹ / t ^ 2) * deriv u t +
        (g t⁻¹ / t ^ 4) * u t = 0) := by
  intro t
  have hu : DifferentiableAt ℂ u z⁻¹ := heu.self_of_nhds
  have hdu : DifferentiableAt ℂ (deriv u) z⁻¹ := by
    have hu_ev : ∀ᶠ w in 𝓝 z⁻¹, DifferentiableAt ℂ u w := by
      have ht : Tendsto (fun w : ℂ ↦ w⁻¹) (𝓝 z⁻¹) (𝓝 z) := by
        simpa only [inv_inv] using (continuousAt_inv₀ (inv_ne_zero hz)).tendsto
      filter_upwards [ht.eventually heu] with w hw
      simpa only [inv_inv] using hw
    exact (Complex.analyticAt_iff_eventually_differentiableAt.mpr hu_ev).deriv.differentiableAt
  have hinv_d : HasDerivAt (fun y : ℂ ↦ y⁻¹) (-z⁻¹ ^ 2) z :=
    (hasDerivAt_inv hz).congr_deriv (by field_simp)
  have hd1 : deriv (fun y ↦ u y⁻¹) z = -z⁻¹ ^ 2 * deriv u t := by
    have := (hu.hasDerivAt.comp z hinv_d).deriv; dsimp [Function.comp_def] at this; rw [this]; ring
  have hev : deriv (fun y ↦ u y⁻¹) =ᶠ[𝓝 z] fun y ↦ -y⁻¹ ^ 2 * deriv u y⁻¹ := by
    filter_upwards [eventually_ne_nhds hz, heu] with y hy0 hyu
    have hyinv : HasDerivAt (fun x : ℂ ↦ x⁻¹) (-y⁻¹ ^ 2) y :=
      (hasDerivAt_inv hy0).congr_deriv (by field_simp)
    have := (hyu.hasDerivAt.comp y hyinv).deriv; dsimp [Function.comp_def] at this; rw [this]; ring
  have hd_pref : HasDerivAt (fun y : ℂ ↦ -y⁻¹ ^ 2) (2 * z⁻¹ ^ 3) z := by
    refine (((hasDerivAt_inv hz).pow 2).neg).congr_deriv ?_
    simp [inv_pow]; ring
  have hd2 : deriv (deriv (fun y ↦ u y⁻¹)) z =
      2 * z⁻¹ ^ 3 * deriv u t + z⁻¹ ^ 4 * deriv (deriv u) t := by
    have hprod := (hd_pref.mul (hdu.hasDerivAt.comp z hinv_d)).congr_of_eventuallyEq hev
    rw [hprod.deriv]; dsimp [Function.comp_def, t]; ring
  have ht0 : t ≠ 0 := inv_ne_zero hz
  have hrel :
      deriv (deriv (fun y ↦ u y⁻¹)) z + f z * deriv (fun y ↦ u y⁻¹) z + g z * u z⁻¹ =
      t ^ 4 * (deriv (deriv u) t + (2 / t - f t⁻¹ / t ^ 2) * deriv u t +
        (g t⁻¹ / t ^ 4) * u t) := by
    rw [hd2, hd1, inv_inv z]; dsimp only [t]; field_simp; ring
  rw [hrel, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (pow_ne_zero 4 ht0), fun h ↦ Or.inr h⟩

/-- Pointwise congruence for second-order linear differential operators: if `w₁ =ᶠ[𝓝 z] w₂`,
then `w₁''(z) + f w₁'(z) + g w₁(z) = w₂''(z) + f w₂'(z) + g w₂(z)`. -/
theorem secondOrderODE_eq_of_eventuallyEq {f g : ℂ} {w₁ w₂ : ℂ → ℂ} {z : ℂ}
    (hev : w₁ =ᶠ[𝓝 z] w₂) :
    deriv (deriv w₁) z + f * deriv w₁ z + g * w₁ z =
      deriv (deriv w₂) z + f * deriv w₂ z + g * w₂ z := by
  rw [hev.deriv.deriv.eq_of_nhds, hev.deriv.eq_of_nhds, hev.eq_of_nhds]

/-- **Trivial Fuchsian case (`A = ∅`)**: the only Fuchsian equation with no finite singular points
and `∞` at worst regular singular is `w'' = 0`, whose exponents at `∞` are `{0, -1}`, summing to
`-1 = #∅ - 1`. -/
theorem fuchsian_empty_eq_zero {f g : ℂ → ℂ}
    (hf : ∀ z : ℂ, AnalyticAt ℂ f z) (hg : ∀ z : ℂ, AnalyticAt ℂ g z)
    (hf_inf : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z * f z‖ ≤ C)
    (hg_inf : ∃ R C : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖z ^ 2 * g z‖ ≤ C) :
    (∀ z, f z = 0 ∧ g z = 0) ∧
      ∀ X : ℂ, X ^ 2 + (1 - ∑ _c ∈ (∅ : Finset ℂ), (0 : ℂ)) * X +
        ∑ _c ∈ (∅ : Finset ℂ), (0 : ℂ) = (X - 0) * (X - (-1)) := by
  obtain ⟨_, _, _, _, hfg⟩ := fuchsian_partial_fractions (A := ∅)
    (fun z _ ↦ hf z) (fun z _ ↦ hg z) (fun c hc ↦ by simp at hc) (fun c hc ↦ by simp at hc)
    hf_inf hg_inf
  exact ⟨fun z ↦ by simpa using hfg z (by simp), fun X ↦ by simp; ring⟩

/-! ### Three singular points -/

/-- For finite `c₁, c₂`, a Fuchsian equation with `A = {c₁, c₂}` and `∞` satisfies
the Fuchs relation `ρ₁ + ρ₁' + ρ₂ + ρ₂' + σ + σ' = 1`, with `A₁` and `B₁` determined by
Vieta's formulas, and `C₁` satisfying `C₁ c₁ + C₁ c₂ = 0`,
`c₁ C₁ c₁ + c₂ C₁ c₂ = σ σ' - B₁ c₁ - B₁ c₂`, and the explicit quotient formulas (both sides
vanish when `c₁ = c₂`). -/
theorem fuchsian_two_finite_singular_points_coeff {c₁ c₂ : ℂ}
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
  have hlin : c₁ * C₁ c₁ + c₂ * C₁ c₂ = σ * σ' - B₁ c₁ - B₁ c₂ := by
    linear_combination hPinf
  refine ⟨by linear_combination hSinf + hA1 + hA2, hA1, hB1, hA2, hB2,
    eq_neg_of_add_eq_zero_left hC, hlin, ?_, ?_⟩
  · by_cases hc : c₁ = c₂
    · subst hc; simp [div_zero]; linear_combination (1 / 2 : ℂ) * hC
    · rw [eq_div_iff (sub_ne_zero.mpr hc)]; linear_combination hlin - c₂ * hC - hB1 - hB2
  · by_cases hc : c₁ = c₂
    · subst hc; simp [div_zero]; linear_combination (1 / 2 : ℂ) * hC
    · rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hc))]; linear_combination hlin - c₁ * hC - hB1 - hB2

/-- Reconstruction of the Gauss hypergeometric coefficients: for `A = {0, 1}` with exponents
`{0, 1 - c}`, `{0, c - a - b}`, `{a, b}`, one recovers `A₁(0) = c`, `A₁(1) = a + b + 1 - c`,
`B₁ = 0`, `C₁(0) = -a b`, `C₁(1) = a b`, giving `(c - (a + b + 1)z)/(z(1 - z))` and
`-ab/(z(1 - z))`. -/
theorem fuchsian_two_finite_singular_points_coeff_eq_hypergeometric (a b c : ℂ) :
    let A₁ : ℂ → ℂ := fun z ↦ if z = 0 then c else a + b + 1 - c
    let B₁ : ℂ → ℂ := fun _ ↦ 0
    let C₁ : ℂ → ℂ := fun z ↦ if z = 0 then -(a * b) else a * b
    (C₁ 0 + C₁ 1 = 0 ∧
      (∀ X : ℂ, X ^ 2 + (A₁ 0 - 1) * X + B₁ 0 = (X - 0) * (X - (1 - c))) ∧
      (∀ X : ℂ, X ^ 2 + (A₁ 1 - 1) * X + B₁ 1 = (X - 0) * (X - (c - a - b))) ∧
      (∀ X : ℂ,
        X ^ 2 + (1 - (A₁ 0 + A₁ 1)) * X + (B₁ 0 + 0 * C₁ 0 + (B₁ 1 + 1 * C₁ 1)) =
          (X - a) * (X - b))) ∧
      ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
        (A₁ 0 / z + A₁ 1 / (z - 1)) = (c - (a + b + 1) * z) / (z * (1 - z)) ∧
        ((B₁ 0 / z ^ 2 + C₁ 0 / z) + (B₁ 1 / (z - 1) ^ 2 + C₁ 1 / (z - 1))) =
          -(a * b) / (z * (1 - z)) := by
  intro A₁ B₁ C₁
  refine ⟨⟨by simp [C₁], fun X ↦ by simp [A₁, B₁]; ring,
    fun X ↦ by simp [A₁, B₁]; ring,
    fun X ↦ by simp [A₁, B₁, C₁]; ring⟩, fun z hz0 hz1 ↦ ?_⟩
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  simp only [A₁, B₁, C₁, ↓reduceIte, one_ne_zero]
  exact ⟨by field_simp; ring, by field_simp; ring⟩

private theorem fuchsian_two_finite_singular_points_alg
    {c₁ c₂ z ρ₁ ρ₁' ρ₂ ρ₂' σ P0 U0 U1 U2 : ℂ}
    (hz1' : z - c₁ ≠ 0) (hz2' : z - c₂ ≠ 0) (h21 : c₂ - c₁ ≠ 0) :
    let L := ρ₁ / (z - c₁) + ρ₂ / (z - c₂)
    let fz := (1 - ρ₁ - ρ₁') / (z - c₁) + (1 - ρ₂ - ρ₂') / (z - c₂)
    let C₁c := (σ * (1 - ρ₁ - ρ₁' - ρ₂ - ρ₂' - σ) - ρ₁ * ρ₁' - ρ₂ * ρ₂') / -(c₂ - c₁)
    let gz := (ρ₁ * ρ₁') / (z - c₁) ^ 2 + C₁c / (z - c₁) +
      ((ρ₂ * ρ₂') / (z - c₂) ^ 2 + (-C₁c) / (z - c₂))
    P0 * (L ^ 2 + (-ρ₁ / (z - c₁) ^ 2 - ρ₂ / (z - c₂) ^ 2)) * U0 +
        2 * (P0 * L) * (U1 * (c₂ - c₁)⁻¹) +
        P0 * (U2 * (c₂ - c₁)⁻¹ ^ 2 + U1 * 0) +
      fz * (P0 * L * U0 + P0 * (U1 * (c₂ - c₁)⁻¹)) +
      gz * (P0 * U0) =
      -P0 / ((z - c₁) * (z - c₂)) *
        ((z - c₁) / (c₂ - c₁) * (-(z - c₂) / (c₂ - c₁)) * U2 +
          (1 + ρ₁ - ρ₁' -
            ((ρ₁ + ρ₂ + σ) + (ρ₁ + ρ₂ + (1 - ρ₁ - ρ₁' - ρ₂ - ρ₂' - σ)) + 1) *
              ((z - c₁) / (c₂ - c₁))) * U1 -
          (ρ₁ + ρ₂ + σ) * (ρ₁ + ρ₂ + (1 - ρ₁ - ρ₁' - ρ₂ - ρ₂' - σ)) * U0) := by
  intro L fz C₁c gz
  have hU2 : P0 * ((c₂ - c₁)⁻¹) ^ 2 = -P0 / ((z - c₁) * (z - c₂)) *
      ((z - c₁) / (c₂ - c₁) * (-(z - c₂) / (c₂ - c₁))) := by field_simp
  have hU1 : 2 * (P0 * L) * (c₂ - c₁)⁻¹ + fz * (P0 * (c₂ - c₁)⁻¹) =
      -P0 / ((z - c₁) * (z - c₂)) * (1 + ρ₁ - ρ₁' -
        ((ρ₁ + ρ₂ + σ) + (ρ₁ + ρ₂ + (1 - ρ₁ - ρ₁' - ρ₂ - ρ₂' - σ)) + 1) *
          ((z - c₁) / (c₂ - c₁))) := by
    dsimp only [L, fz]; field_simp; ring
  have hU0 : P0 * (L ^ 2 + (-ρ₁ / (z - c₁) ^ 2 - ρ₂ / (z - c₂) ^ 2)) +
      fz * (P0 * L) + gz * P0 =
      -P0 / ((z - c₁) * (z - c₂)) *
        -((ρ₁ + ρ₂ + σ) * (ρ₁ + ρ₂ + (1 - ρ₁ - ρ₁' - ρ₂ - ρ₂' - σ))) := by
    dsimp only [L, fz, C₁c, gz]; field_simp; ring
  linear_combination U2 * hU2 + U1 * hU1 + U0 * hU0

private lemma cpow_mul_cpow_derivs {c₁ c₂ ρ₁ ρ₂ z : ℂ}
    (hz1 : z - c₁ ∈ slitPlane) (hz2 : z - c₂ ∈ slitPlane) :
    let P : ℂ → ℂ := fun x ↦ (x - c₁) ^ ρ₁ * (x - c₂) ^ ρ₂
    let L : ℂ → ℂ := fun x ↦ ρ₁ / (x - c₁) + ρ₂ / (x - c₂)
    HasDerivAt P (P z * L z) z ∧
      HasDerivAt (deriv P) (P z * (L z ^ 2 + (-ρ₁ / (z - c₁) ^ 2 - ρ₂ / (z - c₂) ^ 2))) z := by
  intro P L
  have hz1' := slitPlane_ne_zero hz1; have hz2' := slitPlane_ne_zero hz2
  have hP_ev : ∀ᶠ x in 𝓝 z, x - c₁ ∈ slitPlane ∧ x - c₂ ∈ slitPlane :=
    ((continuousAt_id.sub continuousAt_const).eventually_mem (isOpen_slitPlane.mem_nhds hz1)).and
      ((continuousAt_id.sub continuousAt_const).eventually_mem (isOpen_slitPlane.mem_nhds hz2))
  have hP_d : ∀ {x : ℂ}, x - c₁ ∈ slitPlane → x - c₂ ∈ slitPlane →
      HasDerivAt P (P x * L x) x := fun hx1 hx2 ↦
    ((hasDerivAt_sub_cpow hx1).mul (hasDerivAt_sub_cpow hx2)).congr_deriv
      (by dsimp only [P, L]; ring)
  have hL_d : HasDerivAt L (-ρ₁ / (z - c₁) ^ 2 - ρ₂ / (z - c₂) ^ 2) z :=
    (((hasDerivAt_const z ρ₁).div ((hasDerivAt_id z).sub_const c₁) hz1').add
      ((hasDerivAt_const z ρ₂).div ((hasDerivAt_id z).sub_const c₂) hz2')).congr_deriv
        (by simp only [id, zero_mul, zero_sub, mul_one]; ring)
  exact ⟨hP_d hz1 hz2,
    hasDerivAt_deriv_of_eventually_hasDerivAt_mul (hP_ev.mono fun _ hx ↦ hP_d hx.1 hx.2) hL_d⟩

/-- **DLMF 15.11.7 (`γ = ∞` case)**: for distinct `c₁, c₂` and exponents satisfying
`ρ₁ + ρ₁' + ρ₂ + ρ₂' + σ + σ' = 1`, setting
`w(x) = (x - c₁)^{ρ₁} (x - c₂)^{ρ₂} u((x - c₁)/(c₂ - c₁))` transforms the Fuchsian
equation on `{c₁, c₂, ∞}` at `z` into `(c₂ - c₁)⁻² (ζ(1 - ζ))⁻¹` times the
hypergeometric equation for `u` at `ζ = (z - c₁)/(c₂ - c₁)` with `a = ρ₁ + ρ₂ + σ`,
`b = ρ₁ + ρ₂ + σ'`, `c = 1 + ρ₁ - ρ₁'`. -/
theorem fuchsian_two_finite_singular_points_residual_eq_mul_hypergeometric
    {c₁ c₂ ρ₁ ρ₁' ρ₂ ρ₂' σ σ' : ℂ} (hc : c₁ ≠ c₂)
    (hfuchs : ρ₁ + ρ₁' + ρ₂ + ρ₂' + σ + σ' = 1)
    {u : ℂ → ℂ} {z : ℂ} (hz1 : z - c₁ ∈ slitPlane) (hz2 : z - c₂ ∈ slitPlane)
    (hu : AnalyticAt ℂ u ((z - c₁) / (c₂ - c₁))) :
    let ζ : ℂ := (z - c₁) / (c₂ - c₁)
    let w : ℂ → ℂ :=
      fun x ↦ (x - c₁) ^ ρ₁ * (x - c₂) ^ ρ₂ * u ((x - c₁) / (c₂ - c₁))
    let fz : ℂ := (1 - ρ₁ - ρ₁') / (z - c₁) + (1 - ρ₂ - ρ₂') / (z - c₂)
    let C₁c := (σ * σ' - ρ₁ * ρ₁' - ρ₂ * ρ₂') / (c₁ - c₂)
    let gz : ℂ := (ρ₁ * ρ₁') / (z - c₁) ^ 2 + C₁c / (z - c₁) +
      ((ρ₂ * ρ₂') / (z - c₂) ^ 2 + (-C₁c) / (z - c₂))
    deriv (deriv w) z + fz * deriv w z + gz * w z =
      (z - c₁) ^ ρ₁ * (z - c₂) ^ ρ₂ / ((c₂ - c₁) ^ 2 * ζ * (1 - ζ)) *
        (ζ * (1 - ζ) * deriv (deriv u) ζ +
          (1 + ρ₁ - ρ₁' -
            ((ρ₁ + ρ₂ + σ) + (ρ₁ + ρ₂ + σ') + 1) * ζ) * deriv u ζ -
          (ρ₁ + ρ₂ + σ) * (ρ₁ + ρ₂ + σ') * u ζ) := by
  intro ζ w fz C₁c gz
  have hz1' := slitPlane_ne_zero hz1
  have hz2' := slitPlane_ne_zero hz2
  have h21 : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hc.symm
  let T : ℂ → ℂ := fun x ↦ (x - c₁) / (c₂ - c₁)
  let P : ℂ → ℂ := fun x ↦ (x - c₁) ^ ρ₁ * (x - c₂) ^ ρ₂
  let L : ℂ → ℂ := fun x ↦ ρ₁ / (x - c₁) + ρ₂ / (x - c₂)
  obtain ⟨hP_d, hP_dd⟩ := cpow_mul_cpow_derivs (ρ₁ := ρ₁) (ρ₂ := ρ₂) hz1 hz2
  have hPa : AnalyticAt ℂ P z :=
    ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hz1).mul
      ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hz2)
  have hTa : AnalyticAt ℂ T z := (analyticAt_id.sub analyticAt_const).div analyticAt_const h21
  have hT_d : HasDerivAt T (c₂ - c₁)⁻¹ z :=
    (((hasDerivAt_id z).sub_const c₁).div_const (c₂ - c₁)).congr_deriv (one_div _)
  have hT_dd : HasDerivAt (deriv T) 0 z := by
    have hev : deriv T = fun _ ↦ (c₂ - c₁)⁻¹ := funext fun x ↦
      ((((hasDerivAt_id x).sub_const c₁).div_const (c₂ - c₁)).congr_deriv (one_div _)).deriv
    rw [hev]; exact hasDerivAt_const z _
  -- Apply the product/chain second-derivative formula and reduce to the algebraic identity.
  rw [show w = fun x ↦ P x * u (T x) from rfl, (hPa.hasDerivAt_deriv_mul_comp hTa hu).deriv,
    (hPa.deriv_mul_comp_eventuallyEq hTa hu).eq_of_nhds,
    hP_dd.deriv, hP_d.deriv, hT_dd.deriv, hT_d.deriv]
  have hσ2 : σ' = 1 - ρ₁ - ρ₁' - ρ₂ - ρ₂' - σ := by linear_combination hfuchs
  subst hσ2
  have hζ₁ : 1 - ζ = -(z - c₂) / (c₂ - c₁) := by dsimp only [ζ]; field_simp; ring
  have hden : (z - c₁) ^ ρ₁ * (z - c₂) ^ ρ₂ / ((c₂ - c₁) ^ 2 * ζ * (1 - ζ)) =
      -((z - c₁) ^ ρ₁ * (z - c₂) ^ ρ₂) / ((z - c₁) * (z - c₂)) := by
    rw [hζ₁]; dsimp only [ζ]; field_simp
  rw [hden, hζ₁]
  dsimp only [fz, C₁c, gz, L, P, T, ζ]
  rw [show c₁ - c₂ = -(c₂ - c₁) by ring]
  exact fuchsian_two_finite_singular_points_alg hz1' hz2' h21

/-- Vandermonde uniqueness and explicit reconstruction for three finite singular points
`{α, β, γ}` with `∞` ordinary: `∑ A₁ = 2`, `∑ C₁ = 0`, `∑ (B₁ + c C₁) = 0`, and
`∑ (2 c B₁ + c^2 C₁) = 0` force the equation to be Riemann's equation
(DLMF 15.11.1–15.11.2). -/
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
          (1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) +
            (1 - c₁ - c₂) / (z - γ)) ∧
        ((B₁ α / (z - α) ^ 2 + C₁ α / (z - α)) +
            (B₁ β / (z - β) ^ 2 + C₁ β / (z - β)) +
            (B₁ γ / (z - γ) ^ 2 + C₁ γ / (z - γ)) =
          ((α - β) * (α - γ) * a₁ * a₂ / (z - α) +
              (β - α) * (β - γ) * b₁ * b₂ / (z - β) +
              (γ - α) * (γ - β) * c₁ * c₂ / (z - γ)) /
            ((z - α) * (z - β) * (z - γ))) := by
  refine ⟨by linear_combination -hinf1 + hAα + hAβ + hAγ,
    fun z hzα hzβ hzγ ↦ ⟨by rw [hAα, hAβ, hAγ], ?_⟩⟩
  have h1 := sub_ne_zero.mpr hαβ; have h1' := sub_ne_zero.mpr hαβ.symm
  have h2 := sub_ne_zero.mpr hαγ; have h2' := sub_ne_zero.mpr hαγ.symm
  have h3 := sub_ne_zero.mpr hβγ; have h3' := sub_ne_zero.mpr hβγ.symm
  have hzα' := sub_ne_zero.mpr hzα; have hzβ' := sub_ne_zero.mpr hzβ
  have hzγ' := sub_ne_zero.mpr hzγ
  have hCα' : C₁ α =
      (-(2 * α - β - γ) * B₁ α + (γ - β) * B₁ β + (β - γ) * B₁ γ) /
        ((α - β) * (α - γ)) := (eq_div_iff (mul_ne_zero h1 h2)).mpr
    (by linear_combination hinf4 - (β + γ) * hinf3 + β * γ * hinf2)
  have hCβ' : C₁ β =
      ((γ - α) * B₁ α - (2 * β - α - γ) * B₁ β + (α - γ) * B₁ γ) /
        ((β - α) * (β - γ)) := (eq_div_iff (mul_ne_zero h1' h3)).mpr
    (by linear_combination hinf4 - (α + γ) * hinf3 + α * γ * hinf2)
  have hCγ' : C₁ γ =
      ((β - α) * B₁ α + (α - β) * B₁ β - (2 * γ - α - β) * B₁ γ) /
        ((γ - α) * (γ - β)) := (eq_div_iff (mul_ne_zero h2' h3')).mpr
    (by linear_combination hinf4 - (α + β) * hinf3 + α * β * hinf2)
  rw [hCα', hCβ', hCγ', hBα, hBβ, hBγ, ← sub_eq_zero]
  field_simp; ring

/-- For a Fuchsian equation with two singular points `c₁, ∞` (`A = {c₁}`), `C₁(c₁) = 0`,
the exponents `{ρ, ρ'}` at `c₁` and `{σ, σ'}` at `∞` satisfy `ρ + ρ' + σ + σ' = 0`, and
`{σ, σ'} = {-ρ, -ρ'}`. -/
theorem fuchsian_one_finite_singular_point_coeff {c₁ : ℂ} (A₁ B₁ C₁ : ℂ → ℂ)
    (ρ ρ' σ σ' : ℂ) (hC : C₁ c₁ = 0)
    (hfin : ∀ X : ℂ, X ^ 2 + (A₁ c₁ - 1) * X + B₁ c₁ = (X - ρ) * (X - ρ'))
    (hinf : ∀ X : ℂ,
      X ^ 2 + (1 - A₁ c₁) * X + (B₁ c₁ + c₁ * C₁ c₁) = (X - σ) * (X - σ')) :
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
  rw [deriv_deriv_sub_cpow hz, (hasDerivAt_sub_cpow hz).deriv]; field_simp; ring

/-- In the equal-exponent case `ρ' = ρ` for `{c₁, ∞}`,
`w₂(z) = (z - c₁)^ρ * log (z - c₁)` also solves the equation on
`{z | z - c₁ ∈ slitPlane}`. -/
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
  have hu_diff : ∀ y ∈ slitPlane, DifferentiableAt ℂ (fun x : ℂ ↦ x ^ ρ) y :=
    fun y hy ↦ ((hasDerivAt_id y).cpow_const hy).differentiableAt
  have hU_ev : ∀ᶠ y in 𝓝 (z - c₁), DifferentiableAt ℂ (fun x : ℂ ↦ x ^ ρ) y :=
    Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) hu_diff
  have hu'_diff : DifferentiableAt ℂ (deriv (fun x : ℂ ↦ x ^ ρ)) (z - c₁) :=
    ((hu_diff _ hz).mul
      ((differentiableAt_const _).div differentiableAt_id hz0)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun y hy ↦ by
        simpa using (hasDerivAt_sub_cpow (c₁ := 0) (z := y) (by simpa using hy)).deriv)
  have hd1 : deriv w z = deriv u (z - c₁) := deriv_comp_sub_const u c₁ z
  have hd2 : deriv (deriv w) z = deriv (deriv u) (z - c₁) := by
    have hfun : deriv w = fun x ↦ deriv u (x - c₁) := funext (deriv_comp_sub_const u c₁)
    rw [hfun, deriv_comp_sub_const (deriv u) c₁ z]
  have hp1 : deriv (fun x : ℂ ↦ x ^ ρ) (z - c₁) = (z - c₁) ^ ρ * (ρ / (z - c₁)) := by
    simpa using (hasDerivAt_sub_cpow (c₁ := 0) (z := z - c₁) (by simpa using hz)).deriv
  have hp2 : deriv (deriv fun x : ℂ ↦ x ^ ρ) (z - c₁) =
      (z - c₁) ^ ρ * (ρ * (ρ - 1) / (z - c₁) ^ 2) := by
    simpa using deriv_deriv_sub_cpow (c₁ := 0) (ρ := ρ) (z := z - c₁) (by simpa using hz)
  rw [hd2, hd1, Complex.deriv_deriv_mul_log hU_ev hu'_diff hz,
    Complex.deriv_mul_log (hu_diff _ hz) hz, hp2, hp1]
  dsimp only [w]; field_simp; ring

private theorem fuchsian_one_finite_singular_point_span_ne {c₁ ρ ρ' : ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hU : U ⊆ {z | z - c₁ ∈ slitPlane})
    {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w U)
    (hode : ∀ z ∈ U, deriv (deriv w) z + ((1 - ρ - ρ') / (z - c₁)) * deriv w z +
      ((ρ * ρ') / (z - c₁) ^ 2) * w z = 0) (hne : ρ ≠ ρ') :
    ∃ α β : ℂ, ∀ z ∈ U, w z = α * (z - c₁) ^ ρ + β * (z - c₁) ^ ρ' := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, 0, fun _ h ↦ False.elim h⟩
  rcases fuchsian_one_finite_singular_point_basis_cpow (c₁ := c₁) (ρ := ρ)
    (ρ' := ρ') with ⟨hb₁d, hb₁e⟩
  rcases fuchsian_one_finite_singular_point_basis_cpow (c₁ := c₁) (ρ := ρ')
    (ρ' := ρ) with ⟨hb₂d, hb₂e⟩
  have hz0' := slitPlane_ne_zero (hU hz₀)
  have hW : (z₀ - c₁) ^ ρ * deriv (fun z ↦ (z - c₁) ^ ρ') z₀ -
      deriv (fun z ↦ (z - c₁) ^ ρ) z₀ * (z₀ - c₁) ^ ρ' ≠ 0 := by
    rw [(hasDerivAt_sub_cpow (hU hz₀)).deriv, (hasDerivAt_sub_cpow (hU hz₀)).deriv,
      show (z₀ - c₁) ^ ρ * ((z₀ - c₁) ^ ρ' * (ρ' / (z₀ - c₁))) -
          (z₀ - c₁) ^ ρ * (ρ / (z₀ - c₁)) * (z₀ - c₁) ^ ρ' =
        (z₀ - c₁) ^ ρ * (z₀ - c₁) ^ ρ' * ((ρ' - ρ) / (z₀ - c₁)) by ring]
    exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hz0'))
      (cpow_ne_zero_iff.mpr (Or.inl hz0'))) (div_ne_zero (sub_ne_zero.mpr hne.symm) hz0')
  exact hUo.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ
    (P := fun _ ↦ 1) (fun _ _ ↦ one_ne_zero) (hb₁d.mono hU) (hb₂d.mono hU) hw
    (fun z hz ↦ by simpa using hb₁e z (hU hz.1))
    (fun z hz ↦ by
      have e2 := hb₂e z (hU hz.1)
      rw [show 1 - ρ' - ρ = 1 - ρ - ρ' by ring, show ρ' * ρ = ρ * ρ' by ring] at e2
      simpa using e2)
    (fun z hz ↦ by simpa using hode z hz.1) hz₀ hW

private theorem fuchsian_one_finite_singular_point_span_eq {c₁ ρ : ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hU : U ⊆ {z | z - c₁ ∈ slitPlane})
    {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w U)
    (hode : ∀ z ∈ U, deriv (deriv w) z + ((1 - ρ - ρ) / (z - c₁)) * deriv w z +
      ((ρ * ρ) / (z - c₁) ^ 2) * w z = 0) :
    ∃ α β : ℂ, ∀ z ∈ U,
      w z = α * (z - c₁) ^ ρ + β * ((z - c₁) ^ ρ * Complex.log (z - c₁)) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, 0, fun _ h ↦ False.elim h⟩
  rcases fuchsian_one_finite_singular_point_basis_cpow (c₁ := c₁) (ρ := ρ)
    (ρ' := ρ) with ⟨hb₁d, hb₁e⟩
  rcases fuchsian_one_finite_singular_point_basis_log (c₁ := c₁) (ρ := ρ) with ⟨hb₂d, hb₂e⟩
  have hz0' := slitPlane_ne_zero (hU hz₀)
  have h2d : deriv (fun z ↦ (z - c₁) ^ ρ * Complex.log (z - c₁)) z₀ =
      (z₀ - c₁) ^ ρ * (ρ / (z₀ - c₁)) * Complex.log (z₀ - c₁) +
        (z₀ - c₁) ^ ρ * (z₀ - c₁)⁻¹ := by
    simpa using ((hasDerivAt_sub_cpow (ρ := ρ) (hU hz₀)).fun_mul
      (((hasDerivAt_id z₀).sub_const c₁).clog (hU hz₀))).deriv
  have hW : (z₀ - c₁) ^ ρ * deriv (fun z ↦ (z - c₁) ^ ρ * Complex.log (z - c₁)) z₀ -
      deriv (fun z ↦ (z - c₁) ^ ρ) z₀ * ((z₀ - c₁) ^ ρ * Complex.log (z₀ - c₁)) ≠ 0 := by
    rw [(hasDerivAt_sub_cpow (hU hz₀)).deriv, h2d,
      show (z₀ - c₁) ^ ρ * ((z₀ - c₁) ^ ρ * (ρ / (z₀ - c₁)) * Complex.log (z₀ - c₁) +
            (z₀ - c₁) ^ ρ * (z₀ - c₁)⁻¹) - (z₀ - c₁) ^ ρ * (ρ / (z₀ - c₁)) *
          ((z₀ - c₁) ^ ρ * Complex.log (z₀ - c₁)) = ((z₀ - c₁) ^ ρ) ^ 2 * (z₀ - c₁)⁻¹ by ring]
    exact mul_ne_zero (pow_ne_zero 2 (cpow_ne_zero_iff.mpr (Or.inl hz0'))) (inv_ne_zero hz0')
  exact hUo.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ
    (P := fun _ ↦ 1) (fun _ _ ↦ one_ne_zero) (hb₁d.mono hU) (hb₂d.mono hU) hw
    (fun z hz ↦ by simpa using hb₁e z (hU hz.1))
    (fun z hz ↦ by
      have e2 := hb₂e z (hU hz.1)
      rw [show 1 - 2 * ρ = 1 - ρ - ρ by ring, show ρ ^ 2 = ρ * ρ by ring] at e2
      simpa using e2)
    (fun z hz ↦ by simpa using hode z hz.1) hz₀ hW

/-- **Classification of solutions with two singular points `{c₁, ∞}`**
(Whittaker–Watson §10.8, p. 208): on any open preconnected subset `U` of
`{z | z - c₁ ∈ slitPlane}`, every solution of
`w'' + (1 - ρ - ρ')/(z - c₁) w' + (ρ ρ')/(z - c₁)² w = 0` is a linear combination of
`(z - c₁)^ρ` and `(z - c₁)^{ρ'}` when `ρ ≠ ρ'`, and of `(z - c₁)^ρ` and
`(z - c₁)^ρ log (z - c₁)` when `ρ = ρ'`. -/
theorem fuchsian_one_finite_singular_point_span {c₁ ρ ρ' : ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hU : U ⊆ {z | z - c₁ ∈ slitPlane})
    {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w U)
    (hode : ∀ z ∈ U, deriv (deriv w) z + ((1 - ρ - ρ') / (z - c₁)) * deriv w z +
      ((ρ * ρ') / (z - c₁) ^ 2) * w z = 0) :
    (ρ ≠ ρ' →
        ∃ α β : ℂ, ∀ z ∈ U, w z = α * (z - c₁) ^ ρ + β * (z - c₁) ^ ρ') ∧
      (ρ = ρ' → ∃ α β : ℂ, ∀ z ∈ U,
        w z = α * (z - c₁) ^ ρ + β * ((z - c₁) ^ ρ * Complex.log (z - c₁))) :=
  ⟨fuchsian_one_finite_singular_point_span_ne hUo hUc hU hw hode,
    fun h ↦ h ▸ fuchsian_one_finite_singular_point_span_eq hUo hUc hU hw (h ▸ hode)⟩

end TauCeti
