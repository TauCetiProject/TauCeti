/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Puiseux.Nonmonic.Basic
public import TauCeti.Analysis.Polynomial.Puiseux.Laurent.Basic
import TauCeti.Analysis.Analytic.Laurent.Global

/-!
# Construction of nonmonic Puiseux Laurent factorizations

A polynomial family with analytic coefficients and nonzero discriminant off a distinguished
hyperplane splits after substitution by the factorial of its degree. When its leading and
constant coefficients are powers of the distinguished coordinate times analytic units,
the roots have Laurent power times unit forms on the whole parameter product.
Both the integer exponents and the analytic units are global throughout the simply connected base,
and their pole orders are bounded by the substituted leading-coefficient exponent. Degree drops
and nullified fibers on the hyperplane are allowed.

The construction joins `exists_analyticOnNhd_nonmonic_powerSubstitution`, which constructs
roots and removes their poles, with `TauCeti.exists_root_eq_zpow_mul_unit`, which extracts
unit forms from the analytic roots of integral normalization. Neither a root labelling nor
a splitting is an input. The trailing-coefficient hypothesis prevents roots from vanishing
identically or acquiring a parameter-dependent order.

## References

* S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
  construction*, Journal of Symbolic Computation 92 (2019), §4, Corollary 4.2.
-/

public section

open Filter Function Metric Polynomial Set Topology

namespace TauCeti.Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U : Set E} [SimplyConnectedSpace U] {F : E × ℂ → ℂ[X]} {d a c : ℕ} {R : ℝ}
  {u v : E × ℂ → ℂ}

/-- **Laurent forms at a point of the hyperplane.** Suppose that near `(x, 0)` the leading and
constant coefficients of `F` are powers of `y` times analytic units, and that, after the
substitution `y = t ^ n`, analytic functions `s i` split the integral normalization off `t = 0`
and are the multiples of the branches `r i` by the leading coefficient there. Then near `(x, 0)`
each branch is `t ^ e * w` off `t = 0`, for an analytic unit `w` and some `e ≥ -(n * a)`. -/
private theorem exists_eventually_eq_zpow_mul_of_powerSubstitution
    {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : E × 𝕜 → Polynomial 𝕜} {u v : E × 𝕜 → 𝕜}
    {d a c n : ℕ} {x : E} {r s : Fin d → E × 𝕜 → 𝕜} (hn : n ≠ 0)
    (hu : AnalyticAt 𝕜 u (x, 0)) (hu0 : u (x, 0) ≠ 0)
    (hv : AnalyticAt 𝕜 v (x, 0)) (hv0 : v (x, 0) ≠ 0)
    (hlead : ∀ᶠ b in 𝓝 (x, (0 : 𝕜)), (F b).coeff d = b.2 ^ a * u b)
    (hconst : ∀ᶠ b in 𝓝 (x, (0 : 𝕜)), (F b).coeff 0 = b.2 ^ c * v b)
    (hs : ∀ i, AnalyticAt 𝕜 (s i) (x, 0))
    (hscale : ∀ᶠ b in 𝓝 (x, (0 : 𝕜)), b.2 ≠ 0 → ∀ i,
      (F (b.1, b.2 ^ n)).coeff d * r i b = s i b)
    (hnorm : ∀ᶠ b in 𝓝 (x, (0 : 𝕜)), b.2 ≠ 0 →
      (F (b.1, b.2 ^ n)).integralNormalization = ∏ i, (X - C (s i b)))
    (i : Fin d) :
    ∃ e : ℤ, -(n * a : ℤ) ≤ e ∧ ∃ w : E × 𝕜 → 𝕜, AnalyticAt 𝕜 w (x, 0) ∧ w (x, 0) ≠ 0 ∧
      ∀ᶠ b in 𝓝 (x, (0 : 𝕜)), b.2 ≠ 0 → r i b = b.2 ^ e * w b := by
  let q : E × 𝕜 → E × 𝕜 := fun b ↦ (b.1, b.2 ^ n)
  have hq : AnalyticAt 𝕜 q (x, 0) := analyticAt_fst.prod (analyticAt_snd.pow n)
  have hqx : q (x, 0) = (x, 0) := by simp only [q, zero_pow hn]
  have hqt : Tendsto q (𝓝 (x, 0)) (𝓝 (x, 0)) := by simpa only [hqx] using hq.continuousAt.tendsto
  -- The trailing coefficient forces each normalized root to have constant finite
  -- order. Dividing by the leading coefficient gives the Laurent exponent and bound.
  obtain ⟨m, w, hw, hw0, hform⟩ := TauCeti.exists_root_eq_zpow_mul_unit
    (P := fun b ↦ F (q b)) (r := r) (a := n * c) (c := n * a) hs
    (hv.comp_of_eq hq hqx) (by simpa only [comp_apply, hqx] using hv0)
    (hu.comp_of_eq hq hqx) (by simpa only [comp_apply, hqx] using hu0) hnorm
    ((hqt.eventually hlead).mono fun b hb ↦ by
      simpa only [q, comp_apply, sub_zero, ← pow_mul] using hb)
    ((hqt.eventually hconst).mono fun b hb ↦ by
      simpa only [q, comp_apply, sub_zero, ← pow_mul] using hb) hscale
  refine ⟨(m i : ℤ) - (n * a : ℕ), ?_, w i, hw i, hw0 i, ?_⟩
  · push_cast
    omega
  · simpa only [sub_zero] using hform.mono fun b hb hb0 ↦ hb.2 hb0 i

/-- **Nonmonic Puiseux Laurent factorization with parameters.** Analytic coefficients,
constant degree and nonzero discriminant off `y = 0`, and power-times-unit leading and
constant coefficients suffice to construct a complete distinct splitting after `y = t ^ d!`.
All roots simultaneously have the form `t ^ e * w` throughout the punctured product, with one
integer exponent vector `e ≥ -(d! * a)` and one analytic nowhere-zero unit per label on the
entire product, including `t = 0`.
The same root labels have analytic extensions after multiplication by `t ^ (d! * a)`.
The original fibers on the hyperplane may drop degree or be zero. Degree zero is included. -/
theorem exists_analyticOnNhd_nonmonic_laurent
    (hU : IsOpen U) (hR : 0 < R)
    (hF : ∀ i ≤ d, AnalyticOnNhd ℂ (fun b ↦ (F b).coeff i) (U ×ˢ ball 0 R))
    (hdeg : ∀ b ∈ U ×ˢ (ball 0 R \ {0}), (F b).natDegree = d)
    (hdiscr : ∀ b ∈ U ×ˢ (ball 0 R \ {0}), (F b).discr ≠ 0)
    (hu : AnalyticOnNhd ℂ u (U ×ˢ ball 0 R))
    (hu0 : ∀ b ∈ U ×ˢ ball 0 R, u b ≠ 0)
    (hv : AnalyticOnNhd ℂ v (U ×ˢ ball 0 R))
    (hv0 : ∀ b ∈ U ×ˢ ball 0 R, v b ≠ 0)
    (hlead : ∀ b ∈ U ×ˢ ball 0 R, (F b).coeff d = b.2 ^ a * u b)
    (hconst : ∀ b ∈ U ×ˢ ball 0 R, (F b).coeff 0 = b.2 ^ c * v b) :
    ∃ R' : ℝ, 0 < R' ∧ R' ^ d.factorial ≤ R ∧
      ∃ r g : Fin d → E × ℂ → ℂ,
        (∀ i, AnalyticOnNhd ℂ (r i) (U ×ˢ (ball 0 R' \ {0}))) ∧
        (∀ i, AnalyticOnNhd ℂ (g i) (U ×ˢ ball 0 R') ∧
          EqOn (g i) (fun b ↦ b.2 ^ (d.factorial * a) * r i b)
            (U ×ˢ (ball 0 R' \ {0}))) ∧
        (∀ b ∈ U ×ˢ (ball 0 R' \ {0}),
          Injective (fun i ↦ r i b) ∧
          F (b.1, b.2 ^ d.factorial) =
            C ((F (b.1, b.2 ^ d.factorial)).coeff d) * ∏ i, (X - C (r i b))) ∧
        ∃ e : Fin d → ℤ, ∃ w : Fin d → E × ℂ → ℂ,
          (∀ i, -(d.factorial * a : ℤ) ≤ e i) ∧
          (∀ i, AnalyticOnNhd ℂ (w i) (U ×ˢ ball 0 R')) ∧
          (∀ i, ∀ b ∈ U ×ˢ ball 0 R', w i b ≠ 0) ∧
          ∀ b ∈ U ×ˢ (ball 0 R' \ {0}), ∀ i, r i b = b.2 ^ e i * w i b := by
  -- Choose a substituted disc and construct roots with analytically removable poles.
  let R' := min R 1 / 2
  have hR' : 0 < R' := by dsimp only [R']; positivity
  have hR'R : R' ≤ R := by dsimp only [R']; linarith [min_le_left R 1]
  have hR'1 : R' ≤ 1 := by dsimp only [R']; linarith [min_le_right R 1]
  have hfit : R' ^ d.factorial ≤ R :=
    (pow_le_of_le_one hR'.le hR'1 d.factorial_ne_zero).trans hR'R
  obtain ⟨r, g, hra, hg, hr⟩ := exists_analyticOnNhd_nonmonic_powerSubstitution
    hU d.factorial_ne_zero hfit (dvd_refl _) hF hdeg hdiscr hu hu0
    (fun b hb ↦ hlead b ⟨hb.1, hb.2.1⟩)
  obtain ⟨s, hsa, hscale, hnorm⟩ :=
    exists_analyticOnNhd_integralNormalization_eq_prod_X_sub_C_powerSubstitution
      d.factorial_ne_zero hfit hdeg hu (fun b hb ↦ hu0 b ⟨hb.1, hb.2.1⟩)
      (fun b hb ↦ hlead b ⟨hb.1, hb.2.1⟩) hg (fun b hb ↦ (hr b hb).2)
  refine ⟨R', hR', hfit, r, g, hra, hg, hr, ?_⟩
  have hlocal (i : Fin d) (x : E) (hx : x ∈ U) := by
    have hxR : (x, (0 : ℂ)) ∈ U ×ˢ ball 0 R := ⟨hx, mem_ball_self hR⟩
    have hx' : (x, (0 : ℂ)) ∈ U ×ˢ ball 0 R' := ⟨hx, mem_ball_self hR'⟩
    have hnR := (hU.prod isOpen_ball).eventually_mem hxR
    have hnR' := (hU.prod isOpen_ball).eventually_mem hx'
    exact exists_eventually_eq_zpow_mul_of_powerSubstitution d.factorial_ne_zero
      (hu _ hxR) (hu0 _ hxR) (hv _ hxR) (hv0 _ hxR) (hnR.mono hlead) (hnR.mono hconst)
      (fun i ↦ hsa i _ hx') (hnR'.mono fun b hb hb0 ↦ hscale b ⟨hb.1, hb.2, hb0⟩)
      (hnR'.mono fun b hb hb0 ↦ hnorm b ⟨hb.1, hb.2, hb0⟩) i
  have hr0 (i : Fin d) (b : E × ℂ) (hb : b ∈ U ×ˢ (ball 0 R' \ {0})) :
      r i b ≠ 0 := by
    have hroot : (F (b.1, b.2 ^ d.factorial)).IsRoot (r i b) := by
      rw [(hr b hb).2, IsRoot, eval_mul]
      simp [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
    have hconst0 : (F (b.1, b.2 ^ d.factorial)).coeff 0 ≠ 0 := by
      rw [hconst (b.1, b.2 ^ d.factorial)
        ⟨hb.1, mapsTo_pow_ball_zero d.factorial_ne_zero hfit hb.2.1⟩]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hb.2.2))
        (hv0 _ ⟨hb.1, mapsTo_pow_ball_zero d.factorial_ne_zero hfit hb.2.1⟩)
    exact fun hri ↦ hconst0 (by simpa only [coeff_zero_eq_eval_zero, hri, IsRoot] using hroot)
  -- Globalize each branch's Laurent unit germs using nonvanishing off the hyperplane.
  have hglobal (i : Fin d) := TauCeti.exists_analyticOnNhd_eq_zpow_mul
    hU (isConnected_iff_connectedSpace.mpr inferInstance) isOpen_ball (hra i) (hr0 i) (fun x hx ↦
      let ⟨e, _, w, hw⟩ := hlocal i x hx
      ⟨e, w, hw⟩)
  choose e w hw hw0 hform using hglobal
  refine ⟨e, w, ?_, hw, hw0, fun b hb i ↦ hform i b hb⟩
  -- Uniqueness identifies the global exponent with a bounded local exponent.
  obtain ⟨x₀, hx₀⟩ := (inferInstance : Nonempty U)
  intro i
  obtain ⟨n, hn, v, hv, hv0, hvform⟩ := hlocal i x₀ hx₀
  have hx₀' : (x₀, (0 : ℂ)) ∈ U ×ˢ ball 0 R' := ⟨hx₀, mem_ball_self hR'⟩
  have heq : e i = n := ((hw i _ hx₀').eventually_analyticAt_curry_right.mono
    fun _ h ↦ h.continuousAt).eq_and_eventuallyEq_of_eventually_zpow_smul_eq (hw0 i _ hx₀')
    (hv.eventually_analyticAt_curry_right.mono fun _ h ↦ h.continuousAt) hv0 (by
      filter_upwards [(hU.prod isOpen_ball).mem_nhds hx₀', hvform] with b hb hvb hb0
      simpa only [smul_eq_mul] using (hform i b ⟨hb.1, hb.2, hb0⟩).symm.trans (hvb hb0)) |>.1
  rwa [heq]

end TauCeti.Polynomial
