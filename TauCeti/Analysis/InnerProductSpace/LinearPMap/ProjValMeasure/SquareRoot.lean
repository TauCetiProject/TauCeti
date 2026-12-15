/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Commutant
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Mul


/-!
# Square roots of positive parts of self-adjoint operators

For every self-adjoint `A`, `A.sqrtPosPart` has the full finite-first-moment domain of
`max(t, 0)` against the vector's diagonal spectral measure and nonnegative diagonal forms.
For positive self-adjoint `A`, its adjoint product equals `A`, and it is the unique positive
self-adjoint operator with that adjoint product. For positive `A`, its squared norm on every
original-domain vector equals the original real diagonal form. Domain membership and the
spectral norm formula are available independently of positivity of `A`.

The bounded-commutant results below isolate the square-root descent used in the normal
polar-decomposition step: once the bounded polar partial isometry intertwines `N†N` with
itself, it also intertwines `|N| = sqrt(N†N)` with itself, including preservation of the
full square-root domain.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  Graduate Texts in Mathematics 265, Springer (2012), §§4.3.2–4.3.3,
  pp. 75–83 (unbounded spectral integrals), and §5.3, pp. 91–98.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TauCeti
open scoped ENNReal

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem measurable_sqrt_max_zero :
    Measurable (fun t : ℝ ↦ Real.sqrt (max t 0)) :=
  (measurable_id.max measurable_const).sqrt

private theorem measurable_sqrtPosPart_multiplier :
    Measurable (fun t : ℝ ↦ (Real.sqrt (max t 0) : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp measurable_sqrt_max_zero

private theorem norm_sqrtPosPart_multiplier_sq (t : ℝ) :
    ‖(Real.sqrt (max t 0) : ℂ)‖ ^ 2 = max t 0 := by
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_max_right t 0)]

private theorem enorm_sqrtPosPart_multiplier_sq (t : ℝ) :
    ‖(Real.sqrt (max t 0) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (max t 0) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sqrtPosPart_multiplier_sq]

/-- The full spectral square root of the positive part of a self-adjoint operator. -/
def sqrtPosPart (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : H →ₗ.[ℂ] H :=
  (A.spectralPVM hA).spectralIntegral (fun t : ℝ ↦ (Real.sqrt (max t 0) : ℂ))
    measurable_sqrtPosPart_multiplier

/-- The full root is the spectral integral of the real square-root multiplier. -/
theorem _root_.IsSelfAdjoint.sqrtPosPart_eq_spectralIntegral_ofReal {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    A.sqrtPosPart hA = (A.spectralPVM hA).spectralIntegral
      (fun t ↦ (Real.sqrt (max t 0) : ℂ))
      (by fun_prop) := (rfl)

private theorem sqrtPosPart_mem_spectralIntegral_domain {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.sqrtPosPart hA).domain) :
    (x : H) ∈ ((A.spectralPVM hA).spectralIntegral
      (fun t : ℝ ↦ (Real.sqrt (max t 0) : ℂ))
      measurable_sqrtPosPart_multiplier).domain := by
  rw [← hA.sqrtPosPart_eq_spectralIntegral_ofReal]
  exact x.property

private theorem sqrtPosPart_apply_eq_spectralIntegral_apply {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.sqrtPosPart hA).domain) :
    A.sqrtPosPart hA x = (A.spectralPVM hA).spectralIntegral
      (fun t : ℝ ↦ (Real.sqrt (max t 0) : ℂ))
      measurable_sqrtPosPart_multiplier
      ⟨x, sqrtPosPart_mem_spectralIntegral_domain hA x⟩ :=
  LinearPMap.congr_fun hA.sqrtPosPart_eq_spectralIntegral_ofReal x.property
    (sqrtPosPart_mem_spectralIntegral_domain hA x)

/-- The positive-part square root is self-adjoint for every self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.isSelfAdjoint_sqrtPosPart {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (A.sqrtPosPart hA) := by
  rw [hA.sqrtPosPart_eq_spectralIntegral_ofReal]
  exact (A.spectralPVM hA).isSelfAdjoint_spectralIntegral_ofReal
    measurable_sqrt_max_zero

/-- Matrix elements are the explicit real square-root multiplier's polarized spectral integral. -/
theorem _root_.IsSelfAdjoint.inner_sqrtPosPart_apply {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.sqrtPosPart hA).domain) (y : H) :
    inner ℂ y (A.sqrtPosPart hA x) =
      ∫ᵛ t, (Real.sqrt (max t 0) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
        (A.spectralPVM hA).polarizedComplexMeasure y x] := by
  rw [sqrtPosPart_apply_eq_spectralIntegral_apply hA x]
  exact (A.spectralPVM hA).inner_spectralIntegral_apply measurable_sqrtPosPart_multiplier
    ⟨x, sqrtPosPart_mem_spectralIntegral_domain hA x⟩ y

/-- Nonnegative diagonal forms do not require positivity of the original operator. -/
theorem _root_.IsSelfAdjoint.re_inner_sqrtPosPart_apply_nonneg {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.sqrtPosPart hA).domain) :
    0 ≤ (inner ℂ (A.sqrtPosPart hA x) (x : H)).re := by
  rw [hA.isSelfAdjoint_sqrtPosPart.isFormalAdjoint x x,
    sqrtPosPart_apply_eq_spectralIntegral_apply hA x]
  exact (A.spectralPVM hA).re_inner_spectralIntegral_ofReal_nonneg
    measurable_sqrt_max_zero
    ⟨x, sqrtPosPart_mem_spectralIntegral_domain hA x⟩
    (Eventually.of_forall fun t ↦ Real.sqrt_nonneg _)

/-- The full adjoint product of the root is the positive-part spectral multiplier,
without assuming positivity of the original self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.adjointComp_sqrtPosPart_eq_spectralIntegral_max
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    (A.sqrtPosPart hA).adjointComp = (A.spectralPVM hA).spectralIntegral
      (fun t ↦ ((max t 0 : ℝ) : ℂ))
      (Complex.continuous_ofReal.measurable.comp (measurable_id.max measurable_const)) := by
  rw [hA.sqrtPosPart_eq_spectralIntegral_ofReal]
  refine ((A.spectralPVM hA).adjointComp_spectralIntegral_ofReal
    measurable_sqrt_max_zero).trans ?_
  apply (A.spectralPVM hA).spectralIntegral_congr_ae _ _
  exact Eventually.of_forall fun t ↦ congrArg Complex.ofReal (Real.sq_sqrt (le_max_right t 0))

/-- The full adjoint product equals the original positive self-adjoint operator. -/
@[simp]
theorem _root_.IsSelfAdjoint.adjointComp_sqrtPosPart {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) :
    (A.sqrtPosPart hA).adjointComp = A := by
  rw [hA.adjointComp_sqrtPosPart_eq_spectralIntegral_max]
  refine ((A.spectralPVM hA).spectralIntegral_congr_ae _ _ ?_).trans
    hA.spectralIntegral_ofReal_spectralPVM
  filter_upwards [hA.spectralPVM_ae_nonneg hpos] with t ht
  rw [max_eq_left ht]

/-- Domain membership is finiteness of the first moment of the positive part `max(t, 0)`
against the original vector's diagonal measure, without original second-moment admission. -/
theorem _root_.IsSelfAdjoint.mem_sqrtPosPart_domain_iff {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : H) :
    x ∈ (A.sqrtPosPart hA).domain ↔
      (∫⁻ t, ENNReal.ofReal (max t 0) ∂(A.spectralPVM hA).diag x) < ∞ := by
  rw [hA.sqrtPosPart_eq_spectralIntegral_ofReal, ProjValMeasure.mem_spectralIntegral_domain_iff]
  simp only [enorm_sqrtPosPart_multiplier_sq]

/-- The original second-moment domain is contained in the positive-part first-moment domain,
without assuming positivity of the original self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.domain_le_sqrtPosPart_domain {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) : A.domain ≤ (A.sqrtPosPart hA).domain := by
  let P := A.spectralPVM hA
  have hd := P.spectralIntegral_domain_le_of_ae_norm_sq_le
    Complex.continuous_ofReal.measurable measurable_sqrtPosPart_multiplier (a := 1) (b := 1)
    (Eventually.of_forall fun t ↦ by
      rw [norm_sqrtPosPart_multiplier_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht]
        exact le_trans (sq_nonneg t) (by linarith)
      · rw [max_eq_left ht]
        nlinarith [sq_nonneg (t - 1 / 2)])
  rw [hA.sqrtPosPart_eq_spectralIntegral_ofReal]
  intro x hx
  apply hd
  rwa [hA.spectralIntegral_ofReal_spectralPVM]

/-- The squared root norm is the finite real value of the first moment of `max(t, 0)`
against the original vector's diagonal measure. -/
theorem _root_.IsSelfAdjoint.norm_sq_sqrtPosPart_apply {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (x : (A.sqrtPosPart hA).domain) :
    ‖A.sqrtPosPart hA x‖ ^ 2 =
      (∫⁻ t, ENNReal.ofReal (max t 0) ∂(A.spectralPVM hA).diag x).toReal := by
  rw [sqrtPosPart_apply_eq_spectralIntegral_apply hA x]
  have hi : Integrable (fun t : ℝ ↦ max t 0) ((A.spectralPVM hA).diag x) := by
    simpa only [norm_sqrtPosPart_multiplier_sq] using
      ((A.spectralPVM hA).mem_spectralIntegral_domain_iff_integrable_norm_sq
        measurable_sqrtPosPart_multiplier (x : H)).1 (sqrtPosPart_mem_spectralIntegral_domain hA x)
  have hI := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun t ↦ le_max_right t 0)
  rw [← hI, ENNReal.toReal_ofReal (integral_nonneg fun t ↦ le_max_right t 0),
    (A.spectralPVM hA).norm_sq_spectralIntegral_apply]
  simp only [norm_sqrtPosPart_multiplier_sq]

/-- For positive `A`, the root's squared norm on each original-domain vector equals the
original real diagonal form. -/
theorem _root_.IsSelfAdjoint.norm_sq_sqrtPosPart_apply_eq_re_inner {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) (x : A.domain) :
    ‖A.sqrtPosPart hA ⟨x, hA.domain_le_sqrtPosPart_domain x.property⟩‖ ^ 2 =
      (inner ℂ (A x) (x : H)).re := by
  have hx : (x : H) ∈ (A.sqrtPosPart hA).adjointComp.domain := by
    rw [hA.adjointComp_sqrtPosPart hpos]
    exact x.property
  have hv := LinearPMap.congr_fun (hA.adjointComp_sqrtPosPart hpos) hx x.property
  have hi := LinearPMap.inner_adjointComp hA.isSelfAdjoint_sqrtPosPart.dense_domain
    ⟨x, hx⟩ (hA.domain_le_sqrtPosPart_domain x.property)
  calc
    _ = (inner ℂ (A.sqrtPosPart hA ⟨x, hA.domain_le_sqrtPosPart_domain x.property⟩)
        (A.sqrtPosPart hA ⟨x, hA.domain_le_sqrtPosPart_domain x.property⟩)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = (inner ℂ ((A.sqrtPosPart hA).adjointComp ⟨x, hx⟩) (x : H)).re :=
      (congrArg Complex.re hi).symm
    _ = (inner ℂ (A x) (x : H)).re := by rw [hv]

/-- Every positive self-adjoint operator with the same full adjoint product equals the root.
Positivity of the competitor is necessary: on `H = ℂ`, the full-domain operator `Q = -1` is
self-adjoint with `Q.adjointComp = 1`, but its quadratic form at `1` equals `-1`.
Thus this operator cannot equal the positive root. -/
theorem _root_.IsSelfAdjoint.sqrtPosPart_eq_of_adjointComp_eq {A Q : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hQ : IsSelfAdjoint Q)
    (hposQ : ∀ x : Q.domain, 0 ≤ (inner ℂ (Q x) (x : H)).re)
    (hsq : Q.adjointComp = A) : A.sqrtPosPart hA = Q := by
  let P := Q.spectralPVM hQ
  have hF : P.map (fun t : ℝ ↦ t ^ 2) (measurable_id.pow_const 2) = A.spectralPVM hA := by
    subst A
    exact hQ.spectralPVM_adjointComp_eq_map_sq.symm
  have hae : (fun t : ℝ ↦ (Real.sqrt (max t 0) : ℂ)) ∘
      (fun t : ℝ ↦ t ^ 2) =ᶠ[P.ae]
      (fun t : ℝ ↦ (t : ℂ)) := by
    filter_upwards [hQ.spectralPVM_ae_nonneg hposQ] with t ht
    simp only [Function.comp_apply]
    rw [max_eq_left (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_nonneg ht]
  rw [hA.sqrtPosPart_eq_spectralIntegral_ofReal, ← hF]
  calc
    _ = P.spectralIntegral
        ((fun t : ℝ ↦ (Real.sqrt (max t 0) : ℂ)) ∘ (fun t : ℝ ↦ t ^ 2))
        (measurable_sqrtPosPart_multiplier.comp (measurable_id.pow_const 2)) :=
      P.spectralIntegral_map _ _ _
    _ = P.spectralIntegral (fun t : ℝ ↦ (t : ℂ)) Complex.continuous_ofReal.measurable :=
      P.spectralIntegral_congr_ae _ _ hae
    _ = Q := hQ.spectralIntegral_ofReal_spectralPVM

/-- A positive self-adjoint operator has a unique positive self-adjoint root with the original
full adjoint product, including equality of domains. -/
theorem _root_.IsSelfAdjoint.existsUnique_sqrtPosPart {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) :
    ∃! Q : H →ₗ.[ℂ] H, IsSelfAdjoint Q ∧
      (∀ x : Q.domain, 0 ≤ (inner ℂ (Q x) (x : H)).re) ∧ Q.adjointComp = A := by
  refine ⟨A.sqrtPosPart hA,
    ⟨hA.isSelfAdjoint_sqrtPosPart, hA.re_inner_sqrtPosPart_apply_nonneg,
      hA.adjointComp_sqrtPosPart hpos⟩, fun Q hQ ↦ ?_⟩
  exact (hA.sqrtPosPart_eq_of_adjointComp_eq hQ.1 hQ.2.1 hQ.2.2).symm

private theorem intertwines_of_spectralPVM_eq_map {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {f : ℝ → ℝ} (hf : Measurable f)
    (hmap : B.spectralPVM hB = (A.spectralPVM hA).map f hf) (X : H →L[ℂ] H)
    (h : A.Intertwines A X) : B.Intertwines B X := by
  have hc := (hA.intertwines_iff_forall_commute_spectralPVM_proj X).mp h
  apply (hB.intertwines_iff_forall_commute_spectralPVM_proj X).mpr
  intro C hC
  rw [hmap, ProjValMeasure.map_proj]
  exact hc _ _

/-- A bounded operator intertwining a self-adjoint operator also intertwines its positive-part
square root. No positivity hypothesis on the original operator is needed. In the normal
polar-decomposition application, this is the descent from intertwining `N†N` to intertwining
`|N| = sqrt(N†N)`, including preservation of the full square-root domain. -/
theorem _root_.IsSelfAdjoint.intertwines_sqrtPosPart_of_intertwines {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (X : H →L[ℂ] H) (h : A.Intertwines A X) :
    (A.sqrtPosPart hA).Intertwines (A.sqrtPosPart hA) X := by
  rw [hA.sqrtPosPart_eq_spectralIntegral_ofReal]
  apply ProjValMeasure.intertwines_spectralIntegral_of_commute
  intro B hB
  exact ((hA.intertwines_iff_forall_commute_spectralPVM_proj X).mp h B hB).symm

/-- A positive self-adjoint operator and its positive square root have the same bounded
commutant, with domain preservation and action equality on their respective full domains. -/
theorem _root_.IsSelfAdjoint.intertwines_sqrtPosPart_iff {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (A x) (x : H)).re) (X : H →L[ℂ] H) :
    (A.sqrtPosPart hA).Intertwines (A.sqrtPosPart hA) X ↔ A.Intertwines A X := by
  let Q := A.sqrtPosPart hA
  have hQ : IsSelfAdjoint Q := hA.isSelfAdjoint_sqrtPosPart
  have hsq : Q.adjointComp = A := hA.adjointComp_sqrtPosPart hpos
  have hsquare : A.spectralPVM hA = (Q.spectralPVM hQ).map
      (fun t : ℝ ↦ t ^ 2) (measurable_id.pow_const 2) := by
    simpa only [hsq] using hQ.spectralPVM_adjointComp_eq_map_sq
  constructor
  · intro h
    exact intertwines_of_spectralPVM_eq_map hQ hA (measurable_id.pow_const 2) hsquare X h
  · exact hA.intertwines_sqrtPosPart_of_intertwines X

end LinearPMap
