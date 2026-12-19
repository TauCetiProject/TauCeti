/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
import Mathlib.Order.Filter.AtTopBot.Field
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The principal symbol of a sum of chart quantizations

Let `M` be a manifold modelled on `ℝⁿ`, let `eᵢ` be finitely many charts of its maximal atlas with
cutoffs `θᵢ` and `φᵢ` on their targets, and let `cᵢ` be classical symbols of order `m` on `ℝⁿ`.
Operators built chart by chart, such as Seeley's description `∑ᵢ θᵢ Op(cᵢ) φᵢ` of the powers of
a positive elliptic operator, are sums `∑ᵢ Op_{eᵢ}(cᵢ)` of chart quantizations localized by `θᵢ`
on the left and `φᵢ` on the right (`OpenPartialHomeomorph.chartQuantization`). This file computes
their principal symbols from those of the `cᵢ` when the cutoffs `φᵢ`, read on `M`, add up to `1`.

The principal symbol of `Op_{eᵢ}(cᵢ)` at `(x, ξ)` is `θᵢ(eᵢ x) φᵢ(eᵢ x) σ(cᵢ)(eᵢ x, ηᵢ)`, where
`ηᵢ` is the frequency dual to `ξ ∘ (deᵢ)ₓ⁻¹`
(`OpenPartialHomeomorph.classicalPrincipalSymbol_chartQuantization`). So if
`θᵢ(eᵢ x) σ(cᵢ)(eᵢ x, ηᵢ) = z` in every chart at `x` where `φᵢ` does not vanish, the sum has
principal symbol `∑ᵢ φᵢ(eᵢ x) z = z` at `(x, ξ)`
(`TauCeti.classicalPrincipalSymbol_sum_chartQuantization_of_forall_eq`).

The symbols `cᵢ` produced by parametrix constructions are usually known only at large frequencies,
where they agree with homogeneous symbols. Principal symbols are positively homogeneous in the
covector (`TauCeti.classicalPrincipalSymbol_smul_covector`), and scaling a nonzero covector makes
its frequencies in finitely many charts as large as we like
(`TauCeti.exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul`). Hence it suffices
that the weighted chart principal symbols read a positively homogeneous function `s` of degree `m`
at frequencies of norm greater than some `R`: then the sum has principal symbol `s` off the zero
section (`TauCeti.classicalPrincipalSymbol_sum_chartQuantization_eq`).

## Main results

* `TauCeti.exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul`: a nonzero covector,
  scaled by a large `t > 0`, has frequencies of norm greater than `R` in finitely many given
  charts, on any manifold modelled on a real Hilbert space.
* `TauCeti.classicalPrincipalSymbol_sum_chartQuantization_of_forall_eq`: the principal symbol of
  `∑ᵢ Op_{eᵢ}(cᵢ)` at one covector.
* `TauCeti.classicalPrincipalSymbol_sum_chartQuantization_eq`: the principal symbol of
  `∑ᵢ Op_{eᵢ}(cᵢ)` from the chart principal symbols at large frequencies.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (principal
  symbols as functions on the cotangent bundle).
-/

public section

noncomputable section

open Filter
open scoped ContDiff Distributions Manifold

namespace TauCeti

/-- **Scaling a covector makes its chart frequencies large.** For finitely many charts `eᵢ` of the
`C¹` maximal atlas of a manifold modelled on a real Hilbert space `E`, a nonzero covector
`ξ ∈ T*ₓM` and a real `R`, there is `t > 0` such that in every chart `eᵢ` whose source contains
`x`, the frequency dual to `(t ξ) ∘ (deᵢ)ₓ⁻¹` has norm greater than `R`. -/
theorem exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] {ι : Type*} [Finite ι]
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {x : M} {ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (R : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, x ∈ (e i).source →
      R < ‖(InnerProductSpace.toDual ℝ E).symm
        ((t • ξ).comp (mvfderiv 𝓘(ℝ, E) (e i) x).inverse)‖ := by
  -- The frequency of `t ξ` is `t` times the nonzero frequency of `ξ`, so its norm tends to `∞`.
  refine ((eventually_gt_atTop 0).and (eventually_all.2 fun i ↦ ?_)).exists
  by_cases hx : x ∈ (e i).source
  · have hη := norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero (he i) hx hξ)
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_id.atTop_mul_const hη).eventually_gt_atTop R] with t ht htR _
    rwa [ContinuousLinearMap.smul_comp, LinearIsometryEquiv.map_smul, norm_smul,
      Real.norm_of_nonneg ht.le]
  · exact Eventually.of_forall fun _ h ↦ absurd h hx

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ} {ι : Type*} [Fintype ι]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {θ φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) (c : ι → ClassicalSymbol n ℂ ℂ m)

include hφ

/-- **The principal symbol of a sum of chart quantizations at one covector.** Let the cutoffs
`φᵢ`, read on `M`, add up to `1`. Suppose that in every chart `eᵢ` whose source contains `x` and
where `φᵢ(eᵢ x) ≠ 0`, the principal symbol of `cᵢ` at the frequency of `ξ`, weighted by
`θᵢ(eᵢ x)`, is `z`. Then the sum `∑ᵢ Op_{eᵢ}(cᵢ)` of the chart quantizations localized by `θᵢ` and
`φᵢ` has principal symbol `z` at `(x, ξ)`. -/
theorem classicalPrincipalSymbol_sum_chartQuantization_of_forall_eq {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {z : ℂ}
    (hc : ∀ i, x ∈ (e i).source → φ i (e i x) ≠ 0 →
      (θ i (e i x) : ℂ) * (c i).principal.coefficient (e i x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)) 1 = z) :
    classicalPrincipalSymbol m (∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (c i)) x ξ = z := by
  -- The `i`-th chart contributes `φᵢ(eᵢ x) z`, and the `φᵢ` add up to `1`.
  have hterm (i : ι) :
      classicalPrincipalSymbol m ((e i).chartQuantization (he i) (θ i) (φ i) (c i)) x ξ =
        ((e i).cutoffPullback (he i) (φ i) 1 x : ℂ) * z := by
    by_cases hx : x ∈ (e i).source
    · rw [(e i).classicalPrincipalSymbol_chartQuantization (he i) _ _ _ hx,
        (e i).cutoffPullback_one_apply_of_mem (he i) _ hx]
      by_cases hφx : φ i (e i x) = 0
      · simp [hφx]
      rw [← hc i hx hφx]
      push_cast
      ring
    · rw [(e i).classicalPrincipalSymbol_chartQuantization_of_notMem (he i) _ _ _ hx,
        (e i).cutoffPullback_apply_of_notMem (he i) _ _ hx]
      simp
  rw [classicalPrincipalSymbol_sum _ (fun i _ ↦
      (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ _) x ξ,
    Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, ← Complex.ofReal_sum, hφ x,
    Complex.ofReal_one, one_mul]

/-- **The principal symbol of a sum of chart quantizations.** Let the cutoffs `φᵢ`, read on `M`,
add up to `1`, and let `s` be a positively homogeneous function of degree `m` on the nonzero
covectors of `M`. Suppose that at frequencies of norm greater than `R`, in every chart `eᵢ` at a
point `x` with `φᵢ(eᵢ x) ≠ 0`, the principal symbol of `cᵢ`, weighted by `θᵢ(eᵢ x)`, reads `s`.
Then the sum `∑ᵢ Op_{eᵢ}(cᵢ)` of the chart quantizations localized by `θᵢ` and `φᵢ` has principal
symbol `s` at every nonzero covector. -/
theorem classicalPrincipalSymbol_sum_chartQuantization_eq
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (hs : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ t : ℝ, 0 < t →
      s x (t • ξ) = (t ^ m : ℝ) * s x ξ) {R : ℝ}
    (hc : ∀ i x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), x ∈ (e i).source →
      φ i (e i x) ≠ 0 → R < ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)‖ →
      (θ i (e i x) : ℂ) * (c i).principal.coefficient (e i x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)) 1 = s x ξ)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol m (∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (c i)) x ξ =
      s x ξ := by
  -- Scale `ξ` by `t > 0` so that its frequencies in all charts at `x` exceed `R`; both sides are
  -- homogeneous of degree `m` in `ξ`.
  obtain ⟨t, ht, htR⟩ := exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul
    (fun i ↦ IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hξ R
  have h := classicalPrincipalSymbol_sum_chartQuantization_of_forall_eq he hφ c
    fun i hx hφx ↦ hc i x (t • ξ) hx hφx (htR i hx)
  rw [classicalPrincipalSymbol_smul_covector x ξ ht, hs x ξ hξ t ht] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos ht m).ne') h

end TauCeti
