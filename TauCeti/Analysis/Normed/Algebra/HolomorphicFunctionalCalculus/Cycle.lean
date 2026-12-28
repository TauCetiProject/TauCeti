/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Polynomial
public import TauCeti.Algebra.Algebra.Resolvent
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Contour.Cycle.Fubini
public import TauCeti.Analysis.Contour.Cycle.Residue
public import TauCeti.Analysis.Normed.Algebra.Resolvent
import TauCeti.Analysis.Contour.Cycle.Grid

/-!
# Resolvent integrals over contour cycles

Let `a` be an element of a complex Banach algebra `A`. The holomorphic functional calculus defines

`f(a) = (2πi)⁻¹ ∫_Γ f(z) (z1 - a)⁻¹ dz`

for `f` holomorphic on an open neighbourhood `U` of the spectrum `σ(a)` and `Γ` a cycle in
`U \ σ(a)` that is null-homologous in `U` and winds once around every point of `σ(a)`. This file
proves the basic properties of these resolvent integrals, written with Mathlib's
`resolvent a z = (z1 - a)⁻¹` as `Cycle.integral (fun z ↦ f z • resolvent a z) Γ`.

* The integral does not depend on `Γ`: by the homology Cauchy theorem, two such cycles give the
  same value.
* For a polynomial `p`, the integral of `p(z) (z1 - a)⁻¹` is `2πi · p(a)`. The case `p = 1` is
  obtained by comparing `Γ` with a large circle, where `(z1 - a)⁻¹ - z⁻¹ 1` is small; the general
  case then follows from `z (z1 - a)⁻¹ = 1 + a (z1 - a)⁻¹`, since the integrals of polynomials
  vanish.
* Every element commuting with `a` commutes with the integral.
* The integrals are multiplicative: for cycles `Γ₁` and `Γ₂` with `Γ₂` winding once around `Γ₁`
  and `Γ₁` not winding around `Γ₂`, the product of the integrals of `f(z) (z1 - a)⁻¹` over `Γ₁`
  and of `g(z) (z1 - a)⁻¹` over `Γ₂` is `2πi` times the integral of `f(z) g(z) (z1 - a)⁻¹` over
  `Γ₁`.

No normalization `‖1‖ = 1` of the norm is assumed.

## Main results

* `TauCeti.Contour.Cycle.exists_separating_cycle_of_disjoint_spectrum`: a cycle avoiding
  two disjoint spectra with winding numbers one and zero, respectively.
* `TauCeti.Contour.Cycle.integral_smul_resolvent_eq_of_windingNumber_eq`: independence of the
  cycle.
* `TauCeti.Contour.Cycle.integral_resolvent`: `∫_Γ (z1 - a)⁻¹ dz = 2πi · 1`.
* `TauCeti.Contour.Cycle.integral_resolvent_of_windingNumber_eq_int`: a constant integer
  winding number multiplies the resolvent integral by that integer.
* `TauCeti.Contour.Cycle.integral_pow_smul_resolvent`: `∫_Γ zⁿ (z1 - a)⁻¹ dz = 2πi · aⁿ`.
* `TauCeti.Contour.Cycle.integral_eval_smul_resolvent`: `∫_Γ p(z) (z1 - a)⁻¹ dz = 2πi · p(a)`.
* `TauCeti.circleIntegral_pow_smul_resolvent` and
  `TauCeti.circleIntegral_pow_succ_smul_resolvent_sq`: over a circle `|z| = R` enclosing the
  spectrum, `∮ zⁿ (z1 - a)⁻¹ dz = 2πi · aⁿ` and, integrating by parts,
  `∮ zⁿ⁺¹ (z1 - a)⁻² dz = 2πi (n + 1) · aⁿ`.
* `TauCeti.Contour.Cycle.integral_smul_resolvent_mul_integral_smul_resolvent`: multiplicativity
  over nested cycles.
* `Commute.integral_smul_resolvent_right`: elements commuting with `a` commute with the resolvent
  integral.

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, §2.4.
* J. B. Conway, *A Course in Functional Analysis*, second edition, VII.4.
-/

public section

noncomputable section

open Complex Metric Set Filter

open scoped Real

namespace TauCeti.Contour.Cycle

/-- Suppose geometric series with ratio of norm less than one converge in each of two
complex normed algebras, as in Banach algebras. If two elements have disjoint spectra, there
is a cycle avoiding both spectra with winding number one at every point of the first and
zero at every point of the second. -/
theorem exists_separating_cycle_of_disjoint_spectrum {E F : Type*}
    [NormedRing E] [NormedAlgebra ℂ E] [HasSummableGeomSeries E]
    [NormedRing F] [NormedAlgebra ℂ F] [HasSummableGeomSeries F] {A : E} {B : F}
    (h : Disjoint (spectrum ℂ A) (spectrum ℂ B)) :
    ∃ Γ : Cycle, Γ.IsIn (resolventSet ℂ A) ∧ Γ.IsIn (resolventSet ℂ B) ∧
      (∀ z ∈ spectrum ℂ A, windingNumber z Γ = 1) ∧
      ∀ z ∈ spectrum ℂ B, windingNumber z Γ = 0 := by
  have hs : spectrum ℂ A ⊆ resolventSet ℂ B :=
    fun _ hz => spectrum.notMem_iff.mp (h.notMem_of_mem_left hz)
  obtain ⟨Γ, hi, hn, hw⟩ := (spectrum.isCompact (𝕜 := ℂ) A).exists_cycle_windingNumber_eq_one
    (isOpen_resolventSet ℂ B) hs
  exact ⟨Γ, hi.mono (fun _ hz => spectrum.notMem_iff.mp hz.2), hi.mono Set.sdiff_subset, hw,
    fun z hz => isNullHomologous_iff.mp hn z hz⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} {Γ : Cycle}

/-- The resolvent of `a` is continuous on the trace of a cycle avoiding the spectrum. -/
theorem continuousOn_resolvent (hΓ : IsIn Γ (resolventSet ℂ a)) :
    ContinuousOn (resolvent a) (trace Γ) :=
  (spectrum.differentiableOn_resolvent a).continuousOn.mono (isIn_iff.mp hΓ)

/-- **Independence of the cycle.** Let `f` be holomorphic on an open set `U`, and let `Γ₁` and `Γ₂`
be cycles in `U \ σ(a)` that are null-homologous in `U` and have the same winding number about each
point of the spectrum `σ(a)`, typically `1`. Then `∫ f(z) (z1 - a)⁻¹ dz` is the same over `Γ₁` and
over `Γ₂`. -/
theorem integral_smul_resolvent_eq_of_windingNumber_eq {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {Γ₁ Γ₂ : Cycle} (h₁ : IsIn Γ₁ (U \ spectrum ℂ a))
    (h₂ : IsIn Γ₂ (U \ spectrum ℂ a)) (hU₁ : IsNullHomologous Γ₁ U)
    (hU₂ : IsNullHomologous Γ₂ U)
    (h : ∀ z ∈ spectrum ℂ a, windingNumber z Γ₁ = windingNumber z Γ₂) :
    integral (fun z ↦ f z • resolvent a z) Γ₁ = integral (fun z ↦ f z • resolvent a z) Γ₂ :=
  integral_eq_of_windingNumber_eq hU (spectrum.isClosed ℂ a)
    ((hf.mono sdiff_subset).smul ((spectrum.differentiableOn_resolvent a).mono
      fun _ hz ↦ spectrum.notMem_iff.mp hz.2)) h₁ h₂ hU₁ hU₂ h

/-- If the spectrum of `a` lies in the open disc of radius `R` about `0`, and a cycle `Γ` avoids
the spectrum and winds once around each of its points, then the resolvent has the same integral
over `Γ` as over the circle of radius `R`. -/
private theorem integral_resolvent_eq_circleIntegral (hΓ : IsIn Γ (resolventSet ℂ a))
    (hwind : ∀ z ∈ spectrum ℂ a, windingNumber z Γ = 1) {R : ℝ}
    (hR : spectrum ℂ a ⊆ ball 0 R) :
    integral (resolvent a) Γ = ∮ z in C(0, R), resolvent a z := by
  rw [← integral_circleCycle]
  refine integral_eq_of_windingNumber_eq isOpen_univ (spectrum.isClosed ℂ a)
    ((spectrum.differentiableOn_resolvent a).mono fun z hz ↦ spectrum.notMem_iff.mp hz.2) ?_ ?_
    (isNullHomologous_univ _) (isNullHomologous_univ _) fun z hz ↦ ?_
  · exact isIn_iff.mpr fun z hz ↦ ⟨trivial, fun hσ ↦
      spectrum.mem_iff.mp hσ (spectrum.mem_resolventSet_iff.mp (isIn_iff.mp hΓ hz))⟩
  · rw [isIn_iff, trace_circleCycle]
    exact fun z hz ↦ ⟨trivial, fun hσ ↦ spectrum.mem_iff.mp hσ (spectrum.mem_resolventSet_iff.mp
      (spectrum.sphere_subset_resolventSet hR (le_abs_self R) hz))⟩
  · rw [hwind z hz, windingNumber_circleCycle_eq_one_of_dist_lt (hR hz)]

/-- **The resolvent integral of the constant function `1`.** If a cycle `Γ` avoids the spectrum
of `a` and winds once around each of its points, then `∫_Γ (z1 - a)⁻¹ dz = 2πi · 1`. -/
theorem integral_resolvent (hΓ : IsIn Γ (resolventSet ℂ a))
    (hwind : ∀ z ∈ spectrum ℂ a, windingNumber z Γ = 1) :
    integral (resolvent a) Γ = (2 * π * I) • (1 : A) := by
  obtain ⟨R₀, hR₀pos, hR₀⟩ := (spectrum.isCompact (𝕜 := ℂ) a).isBounded.subset_ball_lt 0 0
  -- Comparing with a large circle, the difference from `2πi · 1` is the circle integral of
  -- `z⁻¹ a (z1 - a)⁻¹`.
  have hdiff : ∀ R, R₀ ≤ R → integral (resolvent a) Γ - (2 * π * I) • (1 : A) =
      ∮ z in C(0, R), z⁻¹ • (a * resolvent a z) := by
    intro R hR
    have hR0 : 0 < R := hR₀pos.trans_le hR
    have hinv : (∮ z in C(0, R), z⁻¹) = 2 * π * I := by
      simpa using circleIntegral.integral_sub_center_inv 0 hR0.ne'
    rw [integral_resolvent_eq_circleIntegral hΓ hwind (hR₀.trans (ball_subset_ball hR)), ← hinv,
      ← circleIntegral.integral_smul_const,
      ← circleIntegral.integral_sub (f := resolvent a) (g := fun z ↦ z⁻¹ • (1 : A))
        (((spectrum.differentiableOn_resolvent a).continuousOn.mono
          (spectrum.sphere_subset_resolventSet hR₀ hR)).circleIntegrable hR0.le)
        (((continuousOn_inv₀.mono fun z hz ↦ ne_zero_of_mem_sphere hR0.ne' ⟨z, hz⟩).smul
          continuousOn_const).circleIntegrable hR0.le)]
    exact circleIntegral.integral_congr hR0.le fun z hz ↦
      spectrum.resolvent_sub_inv_smul_one (spectrum.sphere_subset_resolventSet hR₀ hR hz)
        (ne_zero_of_mem_sphere hR0.ne' ⟨z, hz⟩)
  -- That circle integral is small for large radii, since the resolvent tends to `0` at infinity.
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c := 2 * π * ‖a‖ + 1 with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨r, -, hr⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
    ((resolvent_tendsto_cobounded (𝕜 := ℂ) a).eventually
      (closedBall_mem_nhds (0 : A) (div_pos hε hc)))
  set R := max R₀ r
  have hR0 : 0 < R := hR₀pos.trans_le (le_max_left _ _)
  rw [hdiff R (le_max_left _ _), zero_add]
  calc ‖∮ z in C(0, R), z⁻¹ • (a * resolvent a z)‖
      ≤ 2 * π * R * (R⁻¹ * (‖a‖ * (ε / c))) := by
        refine circleIntegral.norm_integral_le_of_norm_le_const hR0.le fun z hz ↦ ?_
        have hzR : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        have hrz : r ≤ ‖z‖ := hzR ▸ le_max_right R₀ r
        have hsmall : ‖resolvent a z‖ ≤ ε / c := by simpa using hr hrz
        rw [norm_smul, norm_inv, hzR]
        gcongr
        exact (norm_mul_le _ _).trans (by gcongr)
    _ = ε * (2 * π * ‖a‖ / c) := by field_simp
    _ ≤ ε := by
        refine mul_le_of_le_one_right hε.le ((div_le_one hc).mpr ?_)
        rw [hc_def]
        linarith

/-- If a cycle avoids the spectrum of `a` and has constant winding number `j : ℤ` there,
the integral of the resolvent is `j • ((2 * π * I) • 1)`. -/
theorem integral_resolvent_of_windingNumber_eq_int (hΓ : IsIn Γ (resolventSet ℂ a))
    {j : ℤ} (hw : ∀ z ∈ spectrum ℂ a, windingNumber z Γ = j) :
    integral (resolvent a) Γ = j • ((2 * π * I) • (1 : A)) := by
  obtain ⟨R, -, hR⟩ := (spectrum.isCompact (𝕜 := ℂ) a).isBounded.subset_ball_lt 0 0
  let Δ := circleCycle 0 R
  have hd : IsIn Δ (resolventSet ℂ a) := by
    rw [isIn_iff, show Δ = circleCycle 0 R from rfl, trace_circleCycle]
    exact spectrum.sphere_subset_resolventSet hR (le_abs_self R)
  have hδ : ∀ z ∈ spectrum ℂ a, windingNumber z Δ = 1 :=
    fun _ hz ↦ windingNumber_circleCycle_eq_one_of_dist_lt (hR hz)
  have hs : resolventSet ℂ a ⊆ univ \ spectrum ℂ a :=
    fun _ hz ↦ ⟨trivial, spectrum.notMem_iff.mpr hz⟩
  have he := integral_smul_resolvent_eq_of_windingNumber_eq (a := a) isOpen_univ
    (f := fun _ ↦ 1) (differentiableOn_const _) (hΓ.mono hs) ((hd.mono hs).zsmul j)
    (isNullHomologous_univ _) (isNullHomologous_univ _) (fun z hz ↦ by
      rw [hw z hz, map_zsmul, hδ z hz, zsmul_eq_mul, mul_one])
  simpa only [one_smul, map_zsmul, integral_resolvent hd hδ] using he

/-- **The resolvent integral of a power.** If a cycle `Γ` avoids the spectrum of `a` and winds
once around each of its points, then `∫_Γ zⁿ (z1 - a)⁻¹ dz = 2πi · aⁿ`. -/
theorem integral_pow_smul_resolvent (hΓ : IsIn Γ (resolventSet ℂ a))
    (hwind : ∀ z ∈ spectrum ℂ a, windingNumber z Γ = 1) (n : ℕ) :
    integral (fun z ↦ z ^ n • resolvent a z) Γ = (2 * π * I) • a ^ n := by
  induction n with
  | zero => simpa using integral_resolvent hΓ hwind
  | succ n ih =>
    have hcont : ContinuousOn (fun z ↦ z ^ n • resolvent a z) (trace Γ) :=
      (continuous_pow n).continuousOn.smul (continuousOn_resolvent hΓ)
    -- Multiplying by `z` shifts the power onto `a`, up to the integral of a polynomial.
    have hshift := integral_comp_comm (f := fun z ↦ z ^ n • resolvent a z)
      (fun _ ↦ intervalIntegrable_of_mem_support hcont) (ContinuousLinearMap.mul ℂ A a)
    simp only [ContinuousLinearMap.mul_apply'] at hshift
    calc integral (fun z ↦ z ^ (n + 1) • resolvent a z) Γ
        = integral (fun z ↦ z ^ n • (1 : A) + a * (z ^ n • resolvent a z)) Γ :=
          integral_congr fun z hz ↦ by
            rw [pow_succ, mul_smul,
              spectrum.smul_resolvent_eq_one_add_mul_resolvent (isIn_iff.mp hΓ hz), smul_add,
              mul_smul_comm]
      _ = integral (fun z ↦ z ^ n • (1 : A)) Γ +
            integral (fun z ↦ a * (z ^ n • resolvent a z)) Γ :=
          integral_add ((continuous_pow n).continuousOn.smul continuousOn_const)
            (continuousOn_const.mul hcont)
      _ = (2 * π * I) • a ^ (n + 1) := by
          rw [homologyCauchyTheorem isOpen_univ (isIn_iff.mpr (subset_univ _))
            ((differentiable_pow n).smul_const _).differentiableOn
            (isNullHomologous_univ _), zero_add, hshift, ih,
            mul_smul_comm, pow_succ']

/-- **The resolvent integral of a polynomial.** If a cycle `Γ` avoids the spectrum of `a` and
winds once around each of its points, then `∫_Γ p(z) (z1 - a)⁻¹ dz = 2πi · p(a)` for every complex
polynomial `p`. -/
theorem integral_eval_smul_resolvent (hΓ : IsIn Γ (resolventSet ℂ a))
    (hwind : ∀ z ∈ spectrum ℂ a, windingNumber z Γ = 1) (p : Polynomial ℂ) :
    integral (fun z ↦ p.eval z • resolvent a z) Γ = (2 * π * I) • Polynomial.aeval a p := by
  have hres := continuousOn_resolvent hΓ
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_smul, map_add, smul_add]
    rw [integral_add (f := fun z ↦ p.eval z • resolvent a z) (g := fun z ↦ q.eval z • resolvent a z)
      (p.continuous.continuousOn.smul hres) (q.continuous.continuousOn.smul hres), hp, hq]
  | monomial n c =>
    simp only [Polynomial.eval_monomial, mul_smul c, Polynomial.aeval_monomial,
      ← Algebra.smul_def]
    rw [integral_smul, integral_pow_smul_resolvent hΓ hwind, smul_comm]

/-- Integrating the resolvent identity over a cycle `Γ₂` that winds once around `z` evaluates the
part of the double integrand carrying the resolvent at the point of `Γ₂`. -/
private theorem integral_div_sub_smul_smul_resolvent {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) {Γ₂ : Cycle} (c : ℂ) {z : ℂ}
    (hzR : z ∈ resolventSet ℂ a) (hΓ₂U : IsIn Γ₂ U) (hR₂ : IsIn Γ₂ (resolventSet ℂ a))
    (hU₂ : IsNullHomologous Γ₂ U) (hz₂ : z ∉ trace Γ₂) (hw₂ : windingNumber z Γ₂ = 1) :
    integral (fun w ↦ (c / (w - z)) • (g w • resolvent a w)) Γ₂ =
      (2 * π * I * g z) • (c • resolvent a z) -
        (c • resolvent a z) * integral (fun w ↦ g w • resolvent a w) Γ₂ := by
  have hsub : ∀ w ∈ trace Γ₂, w - z ≠ 0 := fun w hw ↦ sub_ne_zero.mpr fun h ↦ hz₂ (h ▸ hw)
  have hg₂ : ContinuousOn g (trace Γ₂) := hg.continuousOn.mono (isIn_iff.mp hΓ₂U)
  have hgR₂ : ContinuousOn (fun w ↦ g w • resolvent a w) (trace Γ₂) :=
    hg₂.smul (continuousOn_resolvent hR₂)
  have hgz : ContinuousOn (fun w ↦ g w / (w - z)) (trace Γ₂) :=
    hg₂.div (continuousOn_id.sub continuousOn_const) hsub
  have hBz : ContinuousOn (fun w ↦ (c / (w - z)) • (g w • resolvent a w)) (trace Γ₂) :=
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const) hsub).smul hgR₂
  have hmul := integral_comp_comm (f := fun w ↦ g w • resolvent a w)
    (fun _ ↦ intervalIntegrable_of_mem_support hgR₂)
    (ContinuousLinearMap.mul ℂ A (c • resolvent a z))
  simp only [ContinuousLinearMap.mul_apply'] at hmul
  have hsplit : integral (fun w ↦ (c • resolvent a z) * (g w • resolvent a w)) Γ₂ =
      integral (fun w ↦ (g w / (w - z)) • (c • resolvent a z)) Γ₂ -
        integral (fun w ↦ (c / (w - z)) • (g w • resolvent a w)) Γ₂ := by
    rw [← integral_sub (f := fun w ↦ (g w / (w - z)) • (c • resolvent a z))
      (g := fun w ↦ (c / (w - z)) • (g w • resolvent a w)) (hgz.smul continuousOn_const) hBz]
    refine integral_congr fun w hw ↦ ?_
    have hres : resolvent a z * resolvent a w =
        (w - z)⁻¹ • (resolvent a z - resolvent a w) := by
      rw [spectrum.resolvent_sub_resolvent_eq_smul_mul hzR (isIn_iff.mp hR₂ hw), smul_smul,
        inv_mul_cancel₀ (hsub w hw), one_smul]
    rw [smul_mul_smul_comm, hres]
    module
  rw [← hmul, hsplit, integral_smul_const,
    cauchyIntegralFormula_nullHomologous hU hg hΓ₂U hU₂ hz₂, hw₂, mul_one, sub_sub_cancel]

/-- Integrating the part of the double integrand carrying the resolvent at the point of `Γ₂` over
`Γ₂` first and `Γ₁` second gives zero, since `Γ₁` does not wind around any point of `Γ₂`. -/
private theorem integral_integral_div_sub_smul_smul_resolvent {U : Set ℂ} (hU : IsOpen U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {Γ₁ Γ₂ : Cycle}
    (hΓ₁U : IsIn Γ₁ U) (hΓ₂U : IsIn Γ₂ U) (hR₂ : IsIn Γ₂ (resolventSet ℂ a))
    (hU₁ : IsNullHomologous Γ₁ U) (h₁₂ : Disjoint (trace Γ₁) (trace Γ₂))
    (hw₁ : ∀ w ∈ trace Γ₂, windingNumber w Γ₁ = 0) :
    integral (fun z ↦ integral (fun w ↦ (f z / (w - z)) • (g w • resolvent a w)) Γ₂) Γ₁ = 0 := by
  have hf₁ : ContinuousOn f (trace Γ₁) := hf.continuousOn.mono (isIn_iff.mp hΓ₁U)
  have hg₂ : ContinuousOn g (trace Γ₂) := hg.continuousOn.mono (isIn_iff.mp hΓ₂U)
  have hgR₂ : ContinuousOn (fun w ↦ g w • resolvent a w) (trace Γ₂) :=
    hg₂.smul (continuousOn_resolvent hR₂)
  have hne : ∀ p ∈ trace Γ₁ ×ˢ trace Γ₂, p.2 - p.1 ≠ 0 := fun p hp ↦
    sub_ne_zero.mpr fun h ↦ disjoint_left.mp h₁₂ (mem_prod.mp hp).1 (h ▸ (mem_prod.mp hp).2)
  have hcont : ContinuousOn (Function.uncurry fun z w ↦ (f z / (w - z)) • (g w • resolvent a w))
      (trace Γ₁ ×ˢ trace Γ₂) :=
    ((hf₁.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1).div
      (continuousOn_snd.sub continuousOn_fst) hne).smul
      (hgR₂.comp continuousOn_snd fun _ hp ↦ (mem_prod.mp hp).2)
  rw [integral_integral_swap hcont]
  have hzero : ∀ w ∈ trace Γ₂, integral (fun z ↦ (f z / (w - z)) • (g w • resolvent a w)) Γ₁ =
      (0 : ℂ) • (g w • resolvent a w) := by
    intro w hw
    have hw₁' : w ∉ trace Γ₁ := disjoint_right.mp h₁₂ hw
    have hcauchy : integral (fun z ↦ f z / (w - z)) Γ₁ = 0 := by
      rw [integral_congr (g := fun z ↦ (-1 : ℂ) • (f z / (z - w))) fun z _ ↦ by
          simp only [smul_eq_mul, ← neg_sub z w, div_neg, neg_one_mul], integral_smul,
        cauchyIntegralFormula_nullHomologous hU hf hΓ₁U hU₁ hw₁',
        hw₁ w hw]
      simp
    rw [← hcauchy, ← integral_smul_const]
  rw [integral_congr hzero, integral_smul, zero_smul]

/-- **Multiplicativity of resolvent integrals over nested cycles.** Let `f` and `g` be holomorphic
on an open set `U`, and let `Γ₁` and `Γ₂` be cycles in `U \ σ(a)` that are null-homologous in `U`,
with disjoint traces, such that `Γ₂` winds once around each point of `Γ₁` and `Γ₁` does not wind
around any point of `Γ₂`. Then

`(∫_Γ₁ f(z) (z1 - a)⁻¹ dz) (∫_Γ₂ g(w) (w1 - a)⁻¹ dw) = 2πi ∫_Γ₁ f(z) g(z) (z1 - a)⁻¹ dz`.

After normalization by `(2πi)⁻¹`, this is the multiplicativity of the holomorphic functional
calculus. No winding condition around the spectrum is needed for this identity. -/
theorem integral_smul_resolvent_mul_integral_smul_resolvent {U : Set ℂ} (hU : IsOpen U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {Γ₁ Γ₂ : Cycle}
    (h₁ : IsIn Γ₁ (U \ spectrum ℂ a)) (h₂ : IsIn Γ₂ (U \ spectrum ℂ a))
    (hU₁ : IsNullHomologous Γ₁ U) (hU₂ : IsNullHomologous Γ₂ U)
    (h₁₂ : Disjoint (trace Γ₁) (trace Γ₂)) (hw₁ : ∀ w ∈ trace Γ₂, windingNumber w Γ₁ = 0)
    (hw₂ : ∀ z ∈ trace Γ₁, windingNumber z Γ₂ = 1) :
    integral (fun z ↦ f z • resolvent a z) Γ₁ * integral (fun w ↦ g w • resolvent a w) Γ₂ =
      (2 * π * I) • integral (fun z ↦ (f z * g z) • resolvent a z) Γ₁ := by
  have hΓ₁U : IsIn Γ₁ U := isIn_iff.mpr fun z hz ↦ (isIn_iff.mp h₁ hz).1
  have hΓ₂U : IsIn Γ₂ U := isIn_iff.mpr fun w hw ↦ (isIn_iff.mp h₂ hw).1
  have hR₁ : IsIn Γ₁ (resolventSet ℂ a) :=
    isIn_iff.mpr fun z hz ↦ spectrum.notMem_iff.mp (isIn_iff.mp h₁ hz).2
  have hR₂ : IsIn Γ₂ (resolventSet ℂ a) :=
    isIn_iff.mpr fun w hw ↦ spectrum.notMem_iff.mp (isIn_iff.mp h₂ hw).2
  have hg₁ : ContinuousOn g (trace Γ₁) := hg.continuousOn.mono (isIn_iff.mp hΓ₁U)
  have hfR₁ : ContinuousOn (fun z ↦ f z • resolvent a z) (trace Γ₁) :=
    (hf.continuousOn.mono (isIn_iff.mp hΓ₁U)).smul (continuousOn_resolvent hR₁)
  -- The product is a double integral over both cycles, which the first resolvent identity splits
  -- into two parts; Fubini's theorem for cycles and Cauchy's integral formula evaluate each.
  set I₂ := integral (fun w ↦ g w • resolvent a w) Γ₂
  -- Integrating out `w`: by the resolvent identity and Cauchy's formula over `Γ₂`, around which
  -- every point of `Γ₁` has winding number one.
  have hinner : ∀ z ∈ trace Γ₁,
      integral (fun w ↦ (f z / (w - z)) • (g w • resolvent a w)) Γ₂ =
        (2 * π * I * g z) • (f z • resolvent a z) - (f z • resolvent a z) * I₂ := fun z hz ↦
    integral_div_sub_smul_smul_resolvent hU hg (f z)
      (isIn_iff.mp hR₁ hz) hΓ₂U hR₂ hU₂ (disjoint_left.mp h₁₂ hz) (hw₂ z hz)
  -- Integrating out `z` first instead gives zero, by Cauchy's formula over `Γ₁`, which does not
  -- wind around any point of `Γ₂`.
  have hB₀ := integral_integral_div_sub_smul_smul_resolvent hU hf hg hΓ₁U hΓ₂U hR₂ hU₁ h₁₂ hw₁
  -- Comparing the two evaluations of the double integral gives the identity.
  have hI₁ := integral_comp_comm (f := fun z ↦ f z • resolvent a z)
    (fun _ ↦ intervalIntegrable_of_mem_support hfR₁) ((ContinuousLinearMap.mul ℂ A).flip I₂)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hI₁
  have hJ : integral (fun z ↦ (2 * π * I * g z) • (f z • resolvent a z)) Γ₁ =
      (2 * π * I) • integral (fun z ↦ (f z * g z) • resolvent a z) Γ₁ := by
    rw [← integral_smul]
    exact integral_congr fun z _ ↦ by module
  rw [integral_congr hinner,
    integral_sub (f := fun z ↦ (2 * π * I * g z) • (f z • resolvent a z))
      (g := fun z ↦ (f z • resolvent a z) * I₂) ((continuousOn_const.mul hg₁).smul hfR₁)
      (hfR₁.mul continuousOn_const), hJ, hI₁, sub_eq_zero] at hB₀
  exact hB₀.symm

end TauCeti.Contour.Cycle

open TauCeti.Contour

/-- Every element commuting with `a` commutes with the resolvent integral
`∫_Γ f(z) (z1 - a)⁻¹ dz`, for `f` continuous on the trace of a cycle `Γ` avoiding the spectrum. -/
theorem Commute.integral_smul_resolvent_right {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a b : A} (hb : Commute b a) {Γ : Cycle} {f : ℂ → ℂ}
    (hf : ContinuousOn f (Cycle.trace Γ)) (hΓ : Cycle.IsIn Γ (resolventSet ℂ a)) :
    Commute b (Cycle.integral (fun z ↦ f z • resolvent a z) Γ) := by
  have hint : ∀ γ ∈ FreeAddCommGroup.support Γ,
      IntervalIntegrable (fun t ↦ deriv γ t • (f (γ t) • resolvent a (γ t)))
        MeasureTheory.volume γ.a γ.b :=
    fun _ ↦ Cycle.intervalIntegrable_of_mem_support (hf.smul (Cycle.continuousOn_resolvent hΓ))
  have hl := Cycle.integral_comp_comm (f := fun z ↦ f z • resolvent a z) hint
    (ContinuousLinearMap.mul ℂ A b)
  have hr := Cycle.integral_comp_comm (f := fun z ↦ f z • resolvent a z) hint
    ((ContinuousLinearMap.mul ℂ A).flip b)
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
  rw [Commute, SemiconjBy, ← hl, ← hr]
  exact Cycle.integral_congr fun z _ ↦ by
    rw [mul_smul_comm, smul_mul_assoc, (hb.resolvent_right z).eq]

namespace TauCeti

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {a : A}

/-- **The resolvent integral of a power over a circle.** If the spectrum of `a` lies in the open
disc of radius `R` about `0`, then `∮_{|z| = R} zⁿ (z1 - a)⁻¹ dz = 2πi · aⁿ`. -/
theorem circleIntegral_pow_smul_resolvent {R : ℝ} (hR : spectrum ℂ a ⊆ ball 0 R) (n : ℕ) :
    (∮ z in C(0, R), z ^ n • resolvent a z) = (2 * π * I) • a ^ n := by
  rw [← Contour.Cycle.integral_circleCycle]
  refine Contour.Cycle.integral_pow_smul_resolvent ?_ (fun z hz ↦ ?_) n
  · rw [Contour.Cycle.isIn_iff, Contour.Cycle.trace_circleCycle]
    exact spectrum.sphere_subset_resolventSet hR (le_abs_self R)
  · exact Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (hR hz)

/-- **The squared-resolvent integral of a power over a circle.** If the spectrum of `a` lies in
the open disc of radius `R` about `0`, then
`∮_{|z| = R} zⁿ⁺¹ (z1 - a)⁻² dz = 2πi (n + 1) · aⁿ`. This is `circleIntegral_pow_smul_resolvent`
integrated by parts, since `z ↦ -(z1 - a)⁻²` is the derivative of the resolvent. -/
theorem circleIntegral_pow_succ_smul_resolvent_sq {R : ℝ} (hR : spectrum ℂ a ⊆ ball 0 R)
    (n : ℕ) :
    (∮ z in C(0, R), z ^ (n + 1) • resolvent a z ^ 2) = (2 * π * I * (n + 1)) • a ^ n := by
  have hS : sphere (0 : ℂ) |R| ⊆ resolventSet ℂ a :=
    spectrum.sphere_subset_resolventSet hR (le_abs_self R)
  have hres : ContinuousOn (resolvent a) (sphere (0 : ℂ) |R|) :=
    (spectrum.differentiableOn_resolvent a).continuousOn.mono hS
  -- The integrand is `(n + 1) zⁿ (z1 - a)⁻¹` minus the derivative of `zⁿ⁺¹ (z1 - a)⁻¹`.
  have hderiv : (∮ z in C(0, R),
      (((n + 1 : ℂ) * z ^ n) • resolvent a z - z ^ (n + 1) • resolvent a z ^ 2)) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt' fun z hz ↦ by
      convert ((hasDerivAt_pow (n + 1) z).smul
        (hasDerivAt_resolvent_const_left (hS hz))).hasDerivWithinAt using 1
      simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, smul_neg]
      abel
  rw [circleIntegral.integral_sub (f := fun z ↦ ((n + 1 : ℂ) * z ^ n) • resolvent a z)
    (g := fun z ↦ z ^ (n + 1) • resolvent a z ^ 2)
    (((continuous_const.mul (continuous_pow n)).continuousOn.smul hres).circleIntegrable')
    (((continuous_pow (n + 1)).continuousOn.smul (hres.pow 2)).circleIntegrable'),
    sub_eq_zero] at hderiv
  rw [← hderiv]
  simp_rw [mul_smul]
  rw [circleIntegral.integral_smul, circleIntegral_pow_smul_resolvent hR]
  module

end TauCeti
