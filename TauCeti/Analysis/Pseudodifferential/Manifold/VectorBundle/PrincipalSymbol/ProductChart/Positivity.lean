/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.Prod
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# One cut-off scalar of the product-chart approximations is positive

Let `M` and `N` be manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by the
product charts (`TauCeti.prodEuclideanChartedSpace`). The sums over pairs of charts `(eᵢ, e'ⱼ)` of
the product-chart approximations of `P ⊗ 1` and of `1 ⊗ Q` have principal symbols `c₁ σ_P ⊗ 1` and
`c₂ 1 ⊗ σ_Q` with real scalars `c₁`, `c₂` built from nonnegative weights and conic cutoffs in the
chart frequencies
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`).

**Positivity relative to the uncut block.** At a nonzero covector `ζ`, the two scalars, summed
over the same pairs of charts with possibly different nonnegative weights, cannot both vanish on
the relevant component: if `0 < |ε| ≤ 1` and the weights of some pair of charts around `p` are
positive, then either `ξ ≠ 0` and `c₁ > 0`, or `η ≠ 0` and `c₂ > 0`
(`TauCeti.prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos`),
because in that pair of charts one of the two ratios in the cutoffs is at least `1 / 2`. So for
`σ_P` and `σ_Q` bijective at nonzero covectors, a block of these sums whose entries have the
principal symbols `c₁ σ_P ⊗ 1`, `-c₂ 1 ⊗ σ_Q†`, `c₂ 1 ⊗ σ_Q` and `c₁ σ_P† ⊗ 1` at `ζ` is positive
relative to the uncut block there
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos`, in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Block`).
For common weights, see also
`TauCeti.pos_and_prodCotangentFst_ne_zero_or_pos_and_prodCotangentSnd_ne_zero`.

## Main results

* `TauCeti.prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos`:
  at a nonzero covector, one of the scalars of these sums is positive on a nonzero component.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

section Positivity

attribute [local instance] prodEuclideanChartedSpace

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) 1 M] [IsManifold 𝓘(ℝ, CoordinateSpace n') 1 N]

/-- **At a nonzero covector, one of the conic cutoffs of the product-chart approximations is
positive on a nonzero component.** Let `eᵢ` be charts of `M`, `e'ⱼ` charts of `N`, and `uᵢⱼ`,
`vᵢⱼ ≥ 0` weights. At a covector `ζ` of `M × N` at `p` with components `ξ` and `η` and frequencies
`ξᵢ` and `ηⱼ` in the charts `eᵢ` and `e'ⱼ`, put

`c₁ = ∑ᵢ ∑ⱼ uᵢⱼ χ(‖ξᵢ‖² / (ε² (‖ξᵢ‖² + ‖ηⱼ‖²)))`, `c₂ = ∑ᵢ ∑ⱼ vᵢⱼ χ(‖ηⱼ‖² / (ε² (‖ξᵢ‖² + ‖ηⱼ‖²)))`,

the form of the scalars of the principal symbols of the sums of the product-chart approximations
of `P ⊗ 1` and of `1 ⊗ Q` over the same pairs of charts, with `uᵢⱼ = ρᵢ(p.1) θⱼ(p.2) θ'ⱼ(p.2)`
and `vᵢⱼ = θᵢ(p.1) θ'ᵢ(p.1) ρⱼ(p.2)`
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`).
If `0 < |ε| ≤ 1` and some pair of charts whose sources contain `p.1` and `p.2` carries positive
weights `uᵢⱼ` and `vᵢⱼ`, then at every nonzero `ζ`, either `ξ ≠ 0` and `c₁ > 0`, or `η ≠ 0` and
`c₂ > 0`. -/
theorem prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') 1 N)
    (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1) {u v : ι → κ → ℝ}
    (hu : ∀ i j, 0 ≤ u i j) (hv : ∀ i j, 0 ≤ v i j) {p : M × N}
    (hp : ∃ i j, 0 < u i j ∧ 0 < v i j ∧ p.1 ∈ (e i).source ∧ p.2 ∈ (e' j).source)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    (prodCotangentFst p ζ ≠ 0 ∧ 0 < ∑ i, ∑ j, u i j *
      χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 /
        (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
          ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
            ((prodCotangentSnd p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) ∨
    (prodCotangentSnd p ζ ≠ 0 ∧ 0 < ∑ i, ∑ j, v i j *
      χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2 /
        (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
          ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
            ((prodCotangentSnd p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) := by
  obtain ⟨i, j, hui, hvj, hx, hy⟩ := hp
  -- The frequencies of `ζ` in the charts `eᵢ` and `e'ⱼ`.
  set ξ' := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)
  set η' := (InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
    ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)
  -- A cutoff whose ratio is at least `1 / 2` is still `1` after division by `ε² ≤ 1`.
  have hone {r d : ℝ} (h : 1 / 2 ≤ r / d) : χ (r / (ε ^ 2 * d)) = 1 := by
    rw [mul_comm]
    exact χ.apply_div_mul_sq_eq_one hε hε₁ h
  -- In the charts `eᵢ` and `e'ⱼ`, the frequency `(ξ', η')` of `ζ` is nonzero.
  have hne : (ξ', η') ≠ 0 := by
    intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h
    refine hζ (prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff.1 ⟨?_, ?_⟩)
    · by_contra hξ
      exact toDual_symm_comp_inverse_mvfderiv_ne_zero (he i) hx hξ h₁
    · by_contra hη
      exact toDual_symm_comp_inverse_mvfderiv_ne_zero (he' j) hy hη h₂
  rcases ne_zero_and_one_half_le_norm_fst_sq_div_or hne with ⟨h0, h⟩ | ⟨h0, h⟩
  · refine .inl ⟨fun hξ ↦ h0 (by simp [ξ', hξ]), ?_⟩
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu i j) (χ.nonneg _))
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ mul_nonneg (hu i j) (χ.nonneg _))
        ⟨j, Finset.mem_univ _, ?_⟩⟩
    exact mul_pos hui (lt_of_lt_of_eq one_pos (hone h).symm)
  · refine .inr ⟨fun hη ↦ h0 (by simp [η', hη]), ?_⟩
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv i j) (χ.nonneg _))
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ mul_nonneg (hv i j) (χ.nonneg _))
        ⟨j, Finset.mem_univ _, ?_⟩⟩
    exact mul_pos hvj (lt_of_lt_of_eq one_pos (hone h).symm)

end Positivity

end TauCeti
