/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.Wp
import TauCeti.Analysis.Sobolev.DifferentialForm.LocallyIntegrable
import TauCeti.Analysis.Sobolev.WeakDeriv.Hyperplane
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.Truncation

/-!
# Hyperplane jumps of differential forms

A jump from `-α` to `α` across `⟪n, x⟫ = c` has a weak exterior derivative exactly when
`n♭ ∧ α = 0`, provided the open domain meets the plane. In that case the derivative is zero
almost everywhere.
In particular, for `1 ≤ k ≤ dim V`, the form `sign x₁ dx₁ ∧ ⋯ ∧ dxₖ` is weakly closed but
has no weak Fréchet derivative on an open set meeting `x₁ = 0`. On a finite-measure domain
it represents a closed element of `TauCeti.WpForm` for every `1 ≤ p ≤ ∞`.

The scalar primitive `|⟪n, x⟫ - c|` has weak gradient `sign (⟪n, x⟫ - c) n` by
`TauCeti.HasWeakFDerivOn.abs`. Symmetry of its distributional second derivatives makes the
testing integral of the jump proportional to `n♭ ∧ α`. A nonzero coefficient would therefore
give a weak Fréchet derivative of a scalar jump, excluded by
`TauCeti.not_hasWeakFDerivOn_sign_smul`.
-/

public section

open LineDeriv MeasureTheory TopologicalSpace exteriorPower
open scoped Distributions RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure] {Ω : Opens V} {k : ℕ}
  {n : V} {c : ℝ} {α : Covector V k}

private theorem hasWeakFDerivOn_abs_inner_sub (n : V) (c : ℝ) :
    HasWeakFDerivOn μ Ω (fun x ↦ |⟪n, x⟫ - c|)
      (fun x ↦ (SignType.sign (⟪n, x⟫ - c) : ℝ) • innerSL ℝ n) := by
  have h : HasWeakFDerivOn μ Ω (innerSL ℝ n) (fun _ ↦ innerSL ℝ n) :=
    hasWeakFDerivOn_of_eqOn_continuousLinearMap (Set.eqOn_refl _ _)
  simpa using (h.sub (hasWeakFDerivOn_const c)).abs

/-- Testing the jump in a frame and multiplying by the normal component of `v` gives the
scalar directional test in direction `v` times the corresponding coefficient of `n♭ ∧ α`. -/
private theorem integral_sign_smul_sum (n : V) (c : ℝ) (α : Covector V k) (φ : 𝓓(Ω, ℝ))
    (τ : Fin (k + 1) → V) (v : V) :
    ⟪n, v⟫ * (∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
      ∫ x, lineDeriv ℝ (φ : V → ℝ) x (τ i) •
        ((SignType.sign (⟪n, x⟫ - c) : ℝ) • α).ofCovector (i.removeNth τ) ∂μ) =
    (∫ x, lineDeriv ℝ (φ : V → ℝ) x v * (SignType.sign (⟪n, x⟫ - c) : ℝ) ∂μ) *
      wedgeCovector n k α.ofCovector τ := by
  have h := hasWeakFDerivOn_abs_inner_sub (μ := μ) (Ω := Ω) n c
  rw [wedgeCovector_apply_eq_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (h.hasWeakLineDerivOn v).integral_inner_lineDeriv_comm
    (h.hasWeakLineDerivOn (τ i)) φ
  simp only [Real.inner_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, ← mul_assoc, integral_mul_const] at hi
  simp only [Covector.ofCovector_smul, smul_apply,
    smul_eq_mul, ← mul_assoc, integral_mul_const]
  linear_combination (-1 : ℝ) ^ (i : ℕ) * α.ofCovector (i.removeNth τ) * hi

/-- A sign jump across a hyperplane is weakly closed if wedging its amplitude with the
normal covector gives zero. The domain need not intersect the plane. -/
theorem hasWeakExtDerivOn_sign_smul_of_wedgeCovector_eq_zero
    (hα : wedgeCovector n k α.ofCovector = 0) (c : ℝ) :
    HasWeakExtDerivOn μ Ω (fun x ↦ (SignType.sign (⟪n, x⟫ - c) : ℝ) • α) 0 := by
  by_cases hn : n = 0
  · subst n
    simpa [Pi.zero_def, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply] using
      (hasWeakFDerivOn_const (μ := μ) (Ω := Ω)
        ((SignType.sign (0 - c) : ℝ) • α)).hasWeakExtDerivOn
  refine hasWeakExtDerivOn_iff_testFunction.mpr ⟨?_, locallyIntegrableOn_zero, fun φ τ ↦ ?_⟩
  · -- The derivative in the normal direction is the sign times the nonzero factor ⟪n, n⟫.
    have h := (hasWeakFDerivOn_abs_inner_sub (μ := μ) (Ω := Ω) n c).hasWeakLineDerivOn n
    have hs : LocallyIntegrableOn (fun x ↦ (SignType.sign (⟪n, x⟫ - c) : ℝ)) Ω μ := by
      refine ((locallyIntegrableOn_smul_iff ⟪n, n⟫).mp ?_).resolve_left (inner_self_ne_zero.mpr hn)
      simpa only [Pi.smul_def, smul_apply, innerSL_apply_apply, smul_eq_mul, mul_comm] using
        h.locallyIntegrableOn_deriv
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.id ℝ ℝ).smulRight α).locallyIntegrableOn_comp hs
  have h := integral_sign_smul_sum (μ := μ) n c α φ τ n
  rw [hα, zero_apply, mul_zero] at h
  rw [(mul_eq_zero.mp h).resolve_left (inner_self_ne_zero.mpr hn)]
  simp

/-- If the domain meets the jump plane, a weak exterior derivative forces the tangential
jump to vanish, equivalently `n♭ ∧ α = 0`. -/
theorem HasWeakExtDerivOn.wedgeCovector_eq_zero_of_sign_smul
    {w : V → Covector V (k + 1)}
    (h : HasWeakExtDerivOn μ Ω (fun x ↦ (SignType.sign (⟪n, x⟫ - c) : ℝ) • α) w)
    {x₀ : V} (hx₀ : x₀ ∈ Ω) (hc : ⟪n, x₀⟫ = c) :
    wedgeCovector n k α.ofCovector = 0 := by
  by_cases hn : n = 0
  · simp [hn, wedgeCovector_zero]
  have hℓ : innerSL ℝ n ≠ 0 := by
    intro he
    exact hn (innerSL_inj.mp (he.trans (map_zero _).symm))
  ext τ
  by_contra hτ
  let W x := (innerSL ℝ n).smulRight ((w x).ofCovector τ)
  refine not_hasWeakFDerivOn_sign_smul (μ := μ) hℓ hx₀ hc hτ W
    (hasWeakFDerivOn_iff.mpr fun v ↦ ?_)
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, ?_, ?_, fun φ ↦ ?_⟩
  · have hw := (wedgeCovector n k).locallyIntegrableOn_comp
      h.locallyIntegrableOn.covector_ofCovector
    simpa [Function.comp_def] using
      (ContinuousAlternatingMap.apply ℝ V ℝ τ).locallyIntegrableOn_comp hw
  · simpa only [W, ContinuousLinearMap.smulRight_apply, Pi.smul_def, innerSL_apply_apply] using
      (h.locallyIntegrableOn_deriv.covector_coefficient τ).smul ⟪n, v⟫
  have ht := h.integral_testFunction φ τ
  simp only [W, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    ← mul_assoc, integral_mul_const]
  simp only [smul_eq_mul] at ht
  simp_rw [mul_right_comm (φ _ : ℝ) ⟪n, v⟫, integral_mul_const, ht]
  simpa [smul_eq_mul, mul_comm ⟪n, v⟫] using
    (integral_sign_smul_sum (μ := μ) n c α φ τ v).symm

/-- **Jump criterion for a constant form.** On a domain meeting the jump plane, the
sign multiple of `α` admits `w` as weak exterior derivative exactly when the wedge of the
normal with `α` vanishes and `w` is zero almost everywhere. -/
theorem hasWeakExtDerivOn_sign_smul_iff {x₀ : V} (hx₀ : x₀ ∈ Ω) (hc : ⟪n, x₀⟫ = c)
    {w : V → Covector V (k + 1)} :
    HasWeakExtDerivOn μ Ω (fun x ↦ (SignType.sign (⟪n, x⟫ - c) : ℝ) • α) w ↔
      wedgeCovector n k α.ofCovector = 0 ∧ w =ᵐ[μ.restrict Ω] 0 := by
  constructor
  · intro h
    have hα := h.wedgeCovector_eq_zero_of_sign_smul hx₀ hc
    exact ⟨hα, h.ae_eq (hasWeakExtDerivOn_sign_smul_of_wedgeCovector_eq_zero hα c)⟩
  · rintro ⟨hα, hw⟩
    exact (hasWeakExtDerivOn_sign_smul_of_wedgeCovector_eq_zero hα c).congr_ae_deriv hw.symm

/-- **Weak closedness does not imply weak differentiability.** For any independent family
`v₀, …, vₖ`, multiply the wedge of its metric duals by the sign of `⟪v₀, x⟫ - c`. On every
open set crossing this hyperplane the result is weakly closed but has no weak Fréchet
derivative. Taking the first coordinate vectors and `c = 0` gives
`sign x₁ dx₁ ∧ ⋯ ∧ dxₖ₊₁`. -/
theorem hasWeakExtDerivOn_sign_smul_ιMulti_and_not_hasWeakFDerivOn
    {v : Fin (k + 1) → V} (hv : LinearIndependent ℝ v) {x₀ : V} (hx₀ : x₀ ∈ Ω)
    (hc : ⟪v 0, x₀⟫ = c) :
    let α := Covector.toCovector (alternatingFormEquiv V (k + 1) (ιMulti ℝ (k + 1) v))
    let u := fun x ↦ (SignType.sign (⟪v 0, x⟫ - c) : ℝ) • α
    HasWeakExtDerivOn μ Ω u 0 ∧ ∀ Du, ¬ HasWeakFDerivOn μ Ω u Du := by
  intro α u
  constructor
  · apply hasWeakExtDerivOn_sign_smul_of_wedgeCovector_eq_zero
    rw [Covector.ofCovector_toCovector, wedgeCovector_alternatingFormEquiv,
      ExteriorAlgebra.wedgeLeft_ιMulti]
    have he : ιMulti ℝ (k + 2) (Fin.cons (v 0) v) = 0 :=
      AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) (by simp) (by simp)
    rw [he, map_zero]
  · have hα : α ≠ 0 := by
      intro he
      have hz := congrArg Covector.ofCovector he
      simp [α, (ιMulti_ne_zero_iff v).mpr hv] at hz
    have hn : innerSL ℝ (v 0) ≠ 0 := by
      intro he
      exact hv.ne_zero 0 (innerSL_inj.mp (he.trans (map_zero _).symm))
    exact not_hasWeakFDerivOn_sign_smul hn hx₀ hc hα

/-- A jump with vanishing tangential component represents a closed Sobolev form for all
exponents on a domain of finite measure, and for `p = ∞` on any domain. -/
theorem WpForm.exists_value_ae_eq_sign_smul {p : ENNReal} [Fact (1 ≤ p)]
    (hp : μ Ω < ⊤ ∨ p = ⊤) (hα : wedgeCovector n k α.ofCovector = 0) (c : ℝ) :
    ∃ u : WpForm μ Ω p k,
      (value u : V → Covector V k) =ᵐ[μ.restrict Ω]
        (fun x ↦ (SignType.sign (⟪n, x⟫ - c) : ℝ) • α) ∧ extDeriv u = 0 := by
  have hd := hasWeakExtDerivOn_sign_smul_of_wedgeCovector_eq_zero (μ := μ) (Ω := Ω) hα c
  have hconst : MemLp (fun _ ↦ ‖α‖) p (μ.restrict Ω) := by
    rcases hp with hΩ | rfl
    · have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩ.ne
      exact memLp_const _
    · exact memLp_top_const _
  have hu := hconst.mono' hd.locallyIntegrableOn.aestronglyMeasurable
    (.of_forall fun x ↦ by cases SignType.sign (⟪n, x⟫ - c) <;> simp)
  have hd' := (hd.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv (Lp.coeFn_zero _ p _).symm
  exact ⟨mk _ _ hd', by rw [value_mk]; exact hu.coeFn_toLp, extDeriv_mk _ _ _⟩

end TauCeti
