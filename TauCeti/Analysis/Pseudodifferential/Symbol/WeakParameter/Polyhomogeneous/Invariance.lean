/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.FrameChange
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Polyhomogeneous.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.InnerProductSpace.Adjoint.LeftInverse
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Dilation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Weakly homogeneous expansions under changes of coordinates and frame

Changes of coordinates and changes of bundle frame map weakly parameter-dependent symbols to weakly
parameter-dependent symbols (`TauCeti.WeakParameterSymbol.coordinateChange`,
`TauCeti.WeakParameterSymbol.frameChange`). This file proves that they preserve the weakly
homogeneous expansions of Grubb and Seeley: if `a ∼ ∑ⱼ aⱼ` with `aⱼ` quasi-homogeneous of degree
`μ - j` under the dilations `(ξ, r) ↦ (t ξ, t ^ (-d) r)` at large frequencies, then the changed
symbol has an expansion of the same kind, with the same degree `μ`. For the diffeomorphism `κ`, with
cutoffs `φ` and `ψ`, its terms are

`∑_{j + k = l} φ Tₖ(aⱼ)`,

for the terms `Tₖ` of the expansion of a change of coordinates (`TauCeti.kuranishiTerm`), and the
leading term is the pullback `φ(x) ψ(x) a₀(κ x, (Dκ(x)*)⁻¹ ξ, r)` by the cotangent map of `κ`. For
the frame change by `Φ` and `Ψ` they are

`∑_{j + k = l} ((-i)^k / k!) ∑_{|w| = k} Φ ∘ ∂_ξ^w aⱼ ∘ ∂_x^w Ψ`,

with leading term `Φ a₀ Ψ`. So weak polyhomogeneity of degree `μ` is preserved by the changes of
coordinates localized by the cutoffs `φ` and `ψ`, and by the changes of frame with `Ψ` compactly
supported. This is the local ingredient for operators between sections of vector bundles; that
their weakly homogeneous expansions do not depend on charts and trivializations is not proved here.

The point is that `Tₖ` and the terms of the frame change lower the degree of quasi-homogeneity by
exactly `k`: the parameter `r` is not affected by these operations, the cotangent map is linear in
`ξ`, and each term contains `k` frequency derivatives. The radius above which the terms are
homogeneous changes by a factor bounded by the norm of `Dκ` on the support of `φ`.

## Main results

* `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.coordinateChangeTerm`,
  `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.frameChangeTerm`: the terms of a change of
  coordinates or frame lower the degree by their index.
* `TauCeti.WeakParameterSymbol.IsPolyhomogeneous.coordinateChange`,
  `TauCeti.WeakParameterSymbol.IsPolyhomogeneous.frameChange`: weak polyhomogeneity is invariant.
  The terms of the changed symbols are given by
  `TauCeti.WeakParameterSymbol.IsAsymptoticSum.coordinateChange_diagonalTerms` and
  `TauCeti.WeakParameterSymbol.IsAsymptoticSum.frameChange_diagonalTerms`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1,
  Theorem 18.1.17.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Distributions Topology

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {d m μ ρ ρ' : ℝ}

/-! ### Changes of coordinates -/

section CoordinateChange

variable [CompleteSpace V] [CompleteSpace W]
  {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)}
  (hκ : ContDiffOn ℝ ∞ κ κ.source) (hκ' : ContDiffOn ℝ ∞ κ.symm κ.target)
  (φ ψ : 𝓓(⟨κ.source, κ.open_source⟩, ℝ))

/-- **The terms of a change of coordinates lower the degree of quasi-homogeneity by their index.**
If `a` is quasi-homogeneous of degree `μ` above the radius `ρ`, the term `φ Tₖ(a)` is
quasi-homogeneous of degree `μ - k` above every radius `ρ'` larger than `‖Dκ(x)‖ ρ` for all `x` with
`φ x ≠ 0`. -/
theorem IsQuasiHomogeneousAbove.coordinateChangeTerm {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hρ : ∀ x, φ x ≠ 0 → ‖fderiv ℝ κ x‖ * ρ < ρ') (k : ℕ) :
    (coordinateChangeTerm hκ hκ' φ ψ k a).IsQuasiHomogeneousAbove (μ - k) ρ' := by
  refine isQuasiHomogeneousAbove_iff.2 fun x ξ hξ r hr t ht htr ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [coefficient_coordinateChangeTerm, coefficient_coordinateChangeTerm]
  by_cases hx : φ x = 0
  · simp [hx]
  have hxs : x ∈ κ.source := φ.tsupport_subset (subset_tsupport _ hx)
  set A := fderiv ℝ κ x
  have hA : IsUnit A := ContinuousLinearMap.isInvertible_iff_isUnit.1
    (κ.isInvertible_fderiv_of_contDiffOn hκ hκ' (by simp) hxs)
  -- The frequency `η = (A*)⁻¹ ξ` has norm larger than `ρ`, since `ξ = A* η`.
  have hη : ρ < ‖ContinuousLinearMap.adjoint (Ring.inverse A) ξ‖ := by
    by_contra! h
    have hle := A.norm_le_mul_norm_adjoint_apply_of_leftInverse
      (ContinuousLinearMap.ringInverse_apply_apply hA) ξ
    linarith [hρ x hx, mul_le_mul_of_nonneg_left h (norm_nonneg A)]
  have key := pow_smul_kuranishiTerm_smul hκ hκ' ψ.contDiff
    (f := (a.eval r).coefficient) (a.eval (((t ^ d)⁻¹ : ℝ) • r)).contDiff_coefficient hxs
    (t := t) (c := t ^ μ) (ξ := ξ) (by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_snd.norm : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
          ‖p.2‖)).mem_nhds hη] with p hp
      simpa using isQuasiHomogeneousAbove_iff.1 ha p.1 p.2 (le_of_lt hp) r hr t ht htr) k
  rw [Real.rpow_sub_natCast ht0.ne', div_eq_inv_mul, mul_smul, smul_comm (t ^ μ) (φ x), ← key,
    smul_comm (φ x), inv_smul_smul₀ (pow_ne_zero k ht0.ne')]

/-- **Weakly homogeneous expansions are invariant under changes of coordinates.** The change of
coordinates of a weakly polyhomogeneous symbol of degree `μ` is weakly polyhomogeneous of degree
`μ`. -/
theorem IsPolyhomogeneous.coordinateChange {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsPolyhomogeneous μ) :
    (WeakParameterSymbol.coordinateChange hκ hκ' φ ψ a).IsPolyhomogeneous μ := by
  obtain ⟨ρ, t, ht, hat⟩ := isPolyhomogeneous_iff.1 ha
  -- The derivative of `κ` is bounded on the compact support of `φ`.
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    ((hκ.continuousOn_fderiv_of_isOpen κ.open_source (by simp)).mono φ.tsupport_subset)
  have hρ (x : CoordinateSpace n) (hx : φ x ≠ 0) : ‖fderiv ℝ κ x‖ * ρ < C * |ρ| + 1 := calc
    ‖fderiv ℝ κ x‖ * ρ ≤ ‖fderiv ℝ κ x‖ * |ρ| := by gcongr; exact le_abs_self ρ
    _ ≤ C * |ρ| := by gcongr; exact hC x (subset_tsupport _ hx)
    _ < C * |ρ| + 1 := lt_add_one _
  exact isPolyhomogeneous_iff.2 ⟨_, _, isQuasiHomogeneousAbove_diagonalTerms fun j k ↦
    (ht j).coordinateChangeTerm hκ hκ' φ ψ hρ k, hat.coordinateChange_diagonalTerms hκ hκ' φ ψ⟩

end CoordinateChange

/-! ### Changes of frame -/

section FrameChange

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W'] [CompleteSpace W]
  {Φ : CoordinateSpace n → W →L[ℂ] W'} {Ψ : CoordinateSpace n → V' →L[ℂ] V}
  (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)

/-- **The terms of a change of frame lower the degree of quasi-homogeneity by their index.** If `a`
is quasi-homogeneous of degree `μ` above the radius `ρ`, the term
`((-i)^k / k!) ∑_{|w| = k} Φ ∘ ∂_ξ^w a ∘ ∂_x^w Ψ` is quasi-homogeneous of degree `μ - k` above every
larger radius `ρ'`. -/
theorem IsQuasiHomogeneousAbove.frameChangeTerm {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hρ : ρ < ρ') (k : ℕ) :
    (frameChangeTerm hΦ hΨ k a).IsQuasiHomogeneousAbove (μ - k) ρ' := by
  refine isQuasiHomogeneousAbove_iff.2 fun x ξ hξ r hr t ht htr ↦ ?_
  simp only [coefficient_frameChangeTerm_eq_sum,
    ha.mixedDeriv_nil_eval_smul hρ _ x hξ hr ht htr, List.length_ofFn,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← Finset.smul_sum]
  rw [smul_comm]

variable [CompleteSpace V] (hΨc : HasCompactSupport Ψ)

/-- **Weakly homogeneous expansions are invariant under changes of frame.** The change of frame of
a weakly polyhomogeneous symbol of degree `μ` is weakly polyhomogeneous of degree `μ`. -/
theorem IsPolyhomogeneous.frameChange {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsPolyhomogeneous μ) :
    (WeakParameterSymbol.frameChange hΦ hΨ hΨc a).IsPolyhomogeneous μ := by
  obtain ⟨ρ, t, ht, hat⟩ := isPolyhomogeneous_iff.1 ha
  exact isPolyhomogeneous_iff.2 ⟨ρ + 1, _, isQuasiHomogeneousAbove_diagonalTerms fun j k ↦
    (ht j).frameChangeTerm hΦ hΨ (lt_add_one ρ) k, hat.frameChange_diagonalTerms hΦ hΨ hΨc⟩

end FrameChange

end WeakParameterSymbol

end TauCeti
