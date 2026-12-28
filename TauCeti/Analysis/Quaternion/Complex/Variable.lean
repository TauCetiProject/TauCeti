/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quaternion.QuotientDeriv
import TauCeti.Algebra.Quaternion.ComplexSubfield
import TauCeti.Analysis.Quaternion.PartialDeriv

/-!
# Quotient derivatives of functions of `t + i x`

Write `q = t + i x + j y + k z`. For any `g : ℂ → ℍ`, the function `g (t + i x)` has a left or
right quotient slope at `q` only in the degenerate way: the slope is `0` and the real derivative of
`g` at `t + i x` vanishes. The reason is that the real derivative of `g (t + i x)` vanishes at `j`,
whereas `j * b` and `b * j` are nonzero for every `b ≠ 0`. In particular `t + i x` itself has no
one-sided quotient slope at any point.

The statements and their left and right forms are modelled on those for real-valued functions in
`TauCeti.Analysis.Quaternion.RealValued`, the family of
`TauCeti.hasLeftQuotientFDerivAt_coe_comp_iff`.

## Main results

* `TauCeti.hasLeftQuotientFDerivAt_comp_re_imI_iff` and its right counterpart: `g (t + i x)` has
  slope `b` at `q` exactly when `b = 0` and `g` has real derivative `0` at `q.re + q.imI * I`.
* `TauCeti.leftQuotientDifferentiableAt_comp_re_imI_iff` and its right counterpart: some slope
  exists at `q` exactly when the real derivative of `g` at `q.re + q.imI * I` is `0`.
* `HasFDerivAt.not_leftQuotientDifferentiableAt_comp_re_imI` and its right counterpart: a nonzero
  real derivative of `g` at `q.re + q.imI * I` excludes every one-sided slope at `q`.
* `Quaternion.not_leftQuotientDifferentiableAt_coeComplex`,
  `Quaternion.not_hasLeftQuotientFDerivAt_coeComplex` and their right counterparts: `t + i x` has
  no one-sided slope at any point.

## References

* O. Dzagnidze, *On the differentiability of quaternion functions*, arXiv:1203.5619v1, §1, p. 2,
  for the one-sided quotient derivatives.
-/

public section

open scoped Quaternion

namespace TauCeti

variable {g : ℂ → ℍ} {q b : ℍ}

/-- Let `M` be a continuous real bilinear map on `ℍ` such that `M b j = 0` only for `b = 0`. For any
`g : ℂ → ℍ`, the function `x ↦ g (x.re + x.imI * I)` has real derivative `M b` at `q` exactly when
`b = 0` and the real derivative of `g` at `q.re + q.imI * I` is `0`. -/
private theorem hasFDerivAt_comp_re_imI_bilinear_iff {M : ℍ →L[ℝ] ℍ →L[ℝ] ℍ}
    (hM : ∀ b, M b ⟨0, 0, 1, 0⟩ = 0 → b = 0) :
    HasFDerivAt (fun x : ℍ ↦ g ⟨x.re, x.imI⟩) (M b) q ↔
      b = 0 ∧ HasFDerivAt g (0 : ℂ →L[ℝ] ℍ) ⟨q.re, q.imI⟩ := by
  have h0 := hasFDerivAt_comp_re_imI_iff (g := g) (g' := 0) (q := q)
  rw [ContinuousLinearMap.zero_comp] at h0
  refine ⟨fun h ↦ ?_, fun ⟨hb, hg⟩ ↦ by rw [hb, map_zero]; exact h0.mpr hg⟩
  obtain rfl := hM b h.apply_j_eq_zero_of_comp_re_imI
  exact ⟨rfl, h0.mp (by rwa [map_zero] at h)⟩

/-- For any `g : ℂ → ℍ`, the function `x ↦ g (x.re + x.imI * I)` has left slope `b` at `q` exactly
when `b = 0` and the real derivative of `g` at `q.re + q.imI * I` is `0`. -/
theorem hasLeftQuotientFDerivAt_comp_re_imI_iff :
    HasLeftQuotientFDerivAt (fun x : ℍ ↦ g ⟨x.re, x.imI⟩) q b ↔
      b = 0 ∧ HasFDerivAt g (0 : ℂ →L[ℝ] ℍ) ⟨q.re, q.imI⟩ :=
  hasLeftQuotientFDerivAt_iff_hasFDerivAt.trans <|
    hasFDerivAt_comp_re_imI_bilinear_iff fun b hb ↦ by simpa [← Quaternion.coe_jUnit] using hb

/-- For any `g : ℂ → ℍ`, the function `x ↦ g (x.re + x.imI * I)` has right slope `b` at `q` exactly
when `b = 0` and the real derivative of `g` at `q.re + q.imI * I` is `0`. -/
theorem hasRightQuotientFDerivAt_comp_re_imI_iff :
    HasRightQuotientFDerivAt (fun x : ℍ ↦ g ⟨x.re, x.imI⟩) q b ↔
      b = 0 ∧ HasFDerivAt g (0 : ℂ →L[ℝ] ℍ) ⟨q.re, q.imI⟩ :=
  hasRightQuotientFDerivAt_iff_hasFDerivAt.trans <|
    hasFDerivAt_comp_re_imI_bilinear_iff fun b hb ↦ by simpa [← Quaternion.coe_jUnit] using hb

/-- For any `g : ℂ → ℍ`, the function `x ↦ g (x.re + x.imI * I)` is left quotient differentiable at
`q` exactly when the real derivative of `g` at `q.re + q.imI * I` is `0`. -/
theorem leftQuotientDifferentiableAt_comp_re_imI_iff :
    LeftQuotientDifferentiableAt (fun x : ℍ ↦ g ⟨x.re, x.imI⟩) q ↔
      HasFDerivAt g (0 : ℂ →L[ℝ] ℍ) ⟨q.re, q.imI⟩ :=
  ⟨fun h ↦ (hasLeftQuotientFDerivAt_comp_re_imI_iff.mp h.hasLeftQuotientFDerivAt).2,
    fun hg ↦ (hasLeftQuotientFDerivAt_comp_re_imI_iff.mpr ⟨rfl, hg⟩).leftQuotientDifferentiableAt⟩

/-- For any `g : ℂ → ℍ`, the function `x ↦ g (x.re + x.imI * I)` is right quotient differentiable at
`q` exactly when the real derivative of `g` at `q.re + q.imI * I` is `0`. -/
theorem rightQuotientDifferentiableAt_comp_re_imI_iff :
    RightQuotientDifferentiableAt (fun x : ℍ ↦ g ⟨x.re, x.imI⟩) q ↔
      HasFDerivAt g (0 : ℂ →L[ℝ] ℍ) ⟨q.re, q.imI⟩ :=
  ⟨fun h ↦ (hasRightQuotientFDerivAt_comp_re_imI_iff.mp h.hasRightQuotientFDerivAt).2, fun hg ↦
    (hasRightQuotientFDerivAt_comp_re_imI_iff.mpr ⟨rfl, hg⟩).rightQuotientDifferentiableAt⟩

/-- If `g : ℂ → ℍ` has a nonzero real derivative at `q.re + q.imI * I`, then
`x ↦ g (x.re + x.imI * I)` has no left quotient slope at `q`. -/
theorem _root_.HasFDerivAt.not_leftQuotientDifferentiableAt_comp_re_imI {g' : ℂ →L[ℝ] ℍ}
    (hg : HasFDerivAt g g' ⟨q.re, q.imI⟩) (hg' : g' ≠ 0) :
    ¬LeftQuotientDifferentiableAt (fun x : ℍ ↦ g ⟨x.re, x.imI⟩) q := fun h ↦
  hg' (hg.unique (leftQuotientDifferentiableAt_comp_re_imI_iff.mp h))

/-- If `g : ℂ → ℍ` has a nonzero real derivative at `q.re + q.imI * I`, then
`x ↦ g (x.re + x.imI * I)` has no right quotient slope at `q`. -/
theorem _root_.HasFDerivAt.not_rightQuotientDifferentiableAt_comp_re_imI {g' : ℂ →L[ℝ] ℍ}
    (hg : HasFDerivAt g g' ⟨q.re, q.imI⟩) (hg' : g' ≠ 0) :
    ¬RightQuotientDifferentiableAt (fun x : ℍ ↦ g ⟨x.re, x.imI⟩) q := fun h ↦
  hg' (hg.unique (rightQuotientDifferentiableAt_comp_re_imI_iff.mp h))

/-- The function `t + i x` has no left quotient slope at any point. -/
@[simp]
theorem _root_.Quaternion.not_leftQuotientDifferentiableAt_coeComplex (q : ℍ) :
    ¬LeftQuotientDifferentiableAt (fun x : ℍ ↦ ((⟨x.re, x.imI⟩ : ℂ) : ℍ)) q := fun h ↦
  Complex.not_hasFDerivAt_zero_coeComplex _ (leftQuotientDifferentiableAt_comp_re_imI_iff.mp h)

/-- The function `t + i x` has no left quotient slope `b` at any point. -/
@[simp]
theorem _root_.Quaternion.not_hasLeftQuotientFDerivAt_coeComplex (q b : ℍ) :
    ¬HasLeftQuotientFDerivAt (fun x : ℍ ↦ ((⟨x.re, x.imI⟩ : ℂ) : ℍ)) q b := fun h ↦
  Quaternion.not_leftQuotientDifferentiableAt_coeComplex q h.leftQuotientDifferentiableAt

/-- The function `t + i x` has no right quotient slope at any point. -/
@[simp]
theorem _root_.Quaternion.not_rightQuotientDifferentiableAt_coeComplex (q : ℍ) :
    ¬RightQuotientDifferentiableAt (fun x : ℍ ↦ ((⟨x.re, x.imI⟩ : ℂ) : ℍ)) q := fun h ↦
  Complex.not_hasFDerivAt_zero_coeComplex _ (rightQuotientDifferentiableAt_comp_re_imI_iff.mp h)

/-- The function `t + i x` has no right quotient slope `b` at any point. -/
@[simp]
theorem _root_.Quaternion.not_hasRightQuotientFDerivAt_coeComplex (q b : ℍ) :
    ¬HasRightQuotientFDerivAt (fun x : ℍ ↦ ((⟨x.re, x.imI⟩ : ℂ) : ℍ)) q b := fun h ↦
  Quaternion.not_rightQuotientDifferentiableAt_coeComplex q h.rightQuotientDifferentiableAt

end TauCeti
