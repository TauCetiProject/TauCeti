/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.FrameChange
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Polyhomogeneous.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Dilation
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Parametrix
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

with leading term `Φ a₀ Ψ`. So having a weakly homogeneous expansion of degree `μ` does not depend
on the chart and the trivializations in which an operator between sections of vector bundles is
read, and the leading term transforms like a `Hom`-valued function on the cotangent bundle.

The point is that `Tₖ` and the terms of the frame change lower the degree of quasi-homogeneity by
exactly `k`: the parameter `r` is not affected by these operations, the cotangent map is linear in
`ξ`, and each term contains `k` frequency derivatives. The radius above which the terms are
homogeneous changes by a factor bounded by the norm of `Dκ` on the support of `φ`.

## Main results

* `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.coordinateChangeTerm`,
  `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.frameChangeTerm`: the terms of a change of
  coordinates or frame lower the degree by their index.
* `TauCeti.WeakParameterSymbol.IsAsymptoticSum.coordinateChange_diagonalTerms`,
  `TauCeti.WeakParameterSymbol.IsAsymptoticSum.frameChange_diagonalTerms`: the expansion of the
  changed symbol in terms of an expansion of the symbol.
* `TauCeti.WeakParameterSymbol.IsPolyhomogeneous.coordinateChange`,
  `TauCeti.WeakParameterSymbol.IsPolyhomogeneous.frameChange`: weak polyhomogeneity is invariant.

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
    have hinv : ContinuousLinearMap.adjoint A (ContinuousLinearMap.adjoint (Ring.inverse A) ξ) =
        ξ := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp]
      have : (Ring.inverse A).comp A = ContinuousLinearMap.id ℝ _ := Ring.inverse_mul_cancel A hA
      rw [this, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    have hle : ‖ξ‖ ≤ ‖A‖ * ρ := calc
      ‖ξ‖ = ‖ContinuousLinearMap.adjoint A (ContinuousLinearMap.adjoint (Ring.inverse A) ξ)‖ := by
        rw [hinv]
      _ ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖ContinuousLinearMap.adjoint (Ring.inverse A) ξ‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A‖ * ρ := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
    linarith [hρ x hx]
  have key := pow_smul_kuranishiTerm_smul hκ hκ' ψ.contDiff (a.eval r).contDiff_coefficient
    (a.eval (((t ^ d)⁻¹ : ℝ) • r)).contDiff_coefficient hxs (t := t) (c := t ^ μ) (ξ := ξ) (by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_snd.norm : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
          ‖p.2‖)).mem_nhds hη] with p hp
      simpa using isQuasiHomogeneousAbove_iff.1 ha p.1 p.2 (le_of_lt hp) r hr t ht htr) k
  rw [Real.rpow_sub_natCast ht0.ne', div_eq_inv_mul, mul_smul, smul_comm (t ^ μ) (φ x), ← key,
    smul_comm (φ x), inv_smul_smul₀ (pow_ne_zero k ht0.ne')]

/-- **The change of coordinates of an expansion.** If `a ∼ ∑ⱼ aⱼ` with `aⱼ` of order `m - j`, the
change of coordinates of `a` is an asymptotic sum of the symbols `∑_{j + k = l} φ Tₖ(aⱼ)` of orders
`m - l`. -/
theorem IsAsymptoticSum.coordinateChange_diagonalTerms {a : WeakParameterSymbol n R V W d m}
    {t : ∀ j : ℕ, WeakParameterSymbol n R V W d (m - j)}
    (h : IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (inclusion (by simp) le_rfl a) t) :
    IsAsymptoticSum (m := fun l : ℕ ↦ m - l)
      (inclusion (by simp) le_rfl (WeakParameterSymbol.coordinateChange hκ hκ' φ ψ a))
      (WeakParameterSymbol.diagonalTerms fun j k ↦ coordinateChangeTerm hκ hκ' φ ψ k (t j)) :=
  IsAsymptoticSum.diagonalTerms
    (by simpa only [coordinateChange_inclusion] using h.coordinateChange hκ hκ' φ ψ)
    fun j ↦ isAsymptoticSum_coordinateChange hκ hκ' φ ψ (t j)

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
  [NormedSpace ℂ W'] [CompleteSpace V] [CompleteSpace W]
  {Φ : CoordinateSpace n → W →L[ℂ] W'} {Ψ : CoordinateSpace n → V' →L[ℂ] V}
  (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)

/-- **The terms of a change of frame lower the degree of quasi-homogeneity by their index.** If `a`
is quasi-homogeneous of degree `μ` above the radius `ρ`, the term
`((-i)^k / k!) ∑_{|w| = k} Φ ∘ ∂_ξ^w a ∘ ∂_x^w Ψ` is quasi-homogeneous of degree `μ - k` above every
larger radius `ρ'`. -/
theorem IsQuasiHomogeneousAbove.frameChangeTerm {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hρ : ρ < ρ') (k : ℕ) :
    (frameChangeTerm hΦ hΨ k a).IsQuasiHomogeneousAbove (μ - k) ρ' := by
  have hΨ0 : (Symbol.ofSpatial Ψ hΨ).IsHomogeneousAbove 0 ρ :=
    Symbol.isHomogeneousAbove_iff.2 fun x ξ _ t _ ↦ by simp
  have h := (ha.sharpTerm (isQuasiHomogeneousAbove_ofSymbol hΨ0) hρ k).congr_degree
    (μ' := μ - k) (by ring)
  refine isQuasiHomogeneousAbove_iff.2 fun x ξ hξ r hr t ht htr ↦ ?_
  have h' := isQuasiHomogeneousAbove_iff.1 h x ξ hξ r hr t ht htr
  rw [coefficient_sharpTerm_ofSymbol _ _ _ hr, coefficient_sharpTerm_ofSymbol _ _ _ htr] at h'
  rw [coefficient_frameChangeTerm, coefficient_frameChangeTerm, eval_eq_toSymbol _ hr,
    eval_eq_toSymbol _ htr, h', ContinuousLinearMap.comp_smul]

variable (hΨc : HasCompactSupport Ψ)

/-- **The change of frame of an expansion.** If `a ∼ ∑ⱼ aⱼ` with `aⱼ` of order `m - j`, the change
of frame of `a` is an asymptotic sum of the diagonal sums of the terms of the changes of frame of
the `aⱼ`, of orders `m - l`. -/
theorem IsAsymptoticSum.frameChange_diagonalTerms {a : WeakParameterSymbol n R V W d m}
    {t : ∀ j : ℕ, WeakParameterSymbol n R V W d (m - j)}
    (h : IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (inclusion (by simp) le_rfl a) t) :
    IsAsymptoticSum (m := fun l : ℕ ↦ m - l)
      (inclusion (by simp) le_rfl (WeakParameterSymbol.frameChange hΦ hΨ hΨc a))
      (WeakParameterSymbol.diagonalTerms fun j k ↦ frameChangeTerm hΦ hΨ k (t j)) :=
  IsAsymptoticSum.diagonalTerms
    (by simpa only [frameChange_inclusion] using h.frameChange hΦ hΨ hΨc)
    fun j ↦ isAsymptoticSum_frameChange hΦ hΨ hΨc (t j)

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
