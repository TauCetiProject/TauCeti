/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.ExternalProduct
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart.Frequency

/-!
# One of the two small-cone cutoffs of a product is uncut

Let `M` and `N` be manifolds modelled on finite-dimensional real inner product spaces `E` and `E'`.
The product-chart approximations of the operators `P ⊗ 1` and `1 ⊗ Q` on `M × N` cut off the
principal symbols of `P` and `Q` in small cones of angular size `ε` around the axes `ξ = 0` and
`η = 0`, and they read these cones in charts. At a covector `(ξ, η)` of `M × N` at `(x, y)`, the
principal symbol of a sum of such approximations of `P ⊗ 1` is `c₁ · σ_P(x, ξ) ⊗ 1`, and that of a
sum of approximations of `1 ⊗ Q` is `c₂ · 1 ⊗ σ_Q(y, η)`, with the real scalars

`c₁ = ∑ᵢ ∑ⱼ wᵢⱼ χ(‖ξ_{eᵢ}‖² / (ε² (‖ξ_{eᵢ}‖² + ‖η_{e'ⱼ}‖²)))`,
`c₂ = ∑ₖ ∑ₗ w'ₖₗ χ(‖η_{f'ₗ}‖² / (ε² (‖ξ_{fₖ}‖² + ‖η_{f'ₗ}‖²)))`

(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor` and
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`).
Here `χ` is a conic cutoff (`TauCeti.ConicCutoff`), `ξ_e` is the frequency of `ξ` in the chart `e`
of `M`, the vector of `E` dual to `ξ ∘ (de_x)⁻¹`, and likewise for `η` in charts of `N`, and the
weights `wᵢⱼ`, `w'ₖₗ` are products of cutoffs of the two factors, which vanish unless `x` and `y`
lie in compact subsets of the sources of the charts involved. Without the cutoffs `χ`, the scalars
would be the sums `∑ᵢ ∑ⱼ wᵢⱼ` and `∑ₖ ∑ₗ w'ₖₗ` of the weights, which are `1` for partitions of
unity.

This file shows that for small `ε` the two cutoffs never act at the same covector
(`TauCeti.exists_pos_forall_sum_sum_mul_apply_eq_sum_sum_or`): there is `ε₀ > 0` such that for
`0 < |ε| ≤ ε₀`, at every nonzero covector `(ξ, η)`, either `ξ ≠ 0` and `c₁ = ∑ᵢ ∑ⱼ wᵢⱼ`, or
`η ≠ 0` and `c₂ = ∑ₖ ∑ₗ w'ₖₗ`. The bound `ε₀` depends only on the charts and the compact sets,
not on the cutoff `χ`, the covector or the weights. For partitions of unity, in the principal
symbol of an approximation of the even-to-odd block `D⁺` of `D_P ⊗ 1 + Γ ⊗ D_Q` assembled from
such sums, one of the two factors therefore has its uncut value, with scalar `1`, at a covector
where it is invertible when `σ_P` and `σ_Q` are elliptic. Blocks of `c₁ σ_P` and `c₂ σ_Q` with
nonnegative scalars, one of which is positive on an invertible factor, are positive relative to
the uncut block `[[σ_P ⊗ 1, -(1 ⊗ σ_Q*)], [1 ⊗ σ_Q, σ_P* ⊗ 1]]`
(`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left` and
`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_right`). This relative
positivity is the hypothesis under which equivariant indices are compared along a continuous
homotopy of symbols starting at the uncut block
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy_of_re_inner_pos`).

## The argument

The frequencies of a covector in two charts are comparable over a compact set in both sources
(`TauCeti.exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul`), and there are finitely
many pairs of charts, so one constant `C ≥ 1` compares them all. Take `ε₀ = C⁻¹`. If a term of
`c₁` with nonzero weight is cut, `2 ‖ξ_{eᵢ}‖² < ε² (‖ξ_{eᵢ}‖² + ‖η_{e'ⱼ}‖²)`, then
`‖ξ_{eᵢ}‖² < ε² ‖η_{e'ⱼ}‖²`, so `η ≠ 0`. In every term of `c₂` with nonzero weight,
`|ε| ‖ξ_{fₖ}‖ ≤ |ε| C ‖ξ_{eᵢ}‖ ≤ ε² C ‖η_{e'ⱼ}‖ ≤ (ε C)² ‖η_{f'ₗ}‖ ≤ ‖η_{f'ₗ}‖`, hence
`ε² (‖ξ_{fₖ}‖² + ‖η_{f'ₗ}‖²) ≤ 2 ‖η_{f'ₗ}‖²`, and that term is uncut. If `ξ = 0`, every
`ξ_{fₖ}` vanishes and every term of `c₂` is uncut for `ε² ≤ 1`.

## Main results

* `TauCeti.exists_pos_forall_sum_sum_mul_apply_eq_sum_sum_or`: for small `ε`, at every nonzero
  covector one of the two cut-off sums equals the sum of its weights, on a factor whose covector is
  nonzero.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product and their index).
-/

public section

open scoped Manifold

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E' N] [T2Space N]

/-- Weighted sums of cut-off terms whose cutoffs are `1` wherever the weight is nonzero: if
`0 < rᵢⱼ ≤ dᵢⱼ` and `ε² dᵢⱼ ≤ 2 rᵢⱼ` wherever `wᵢⱼ ≠ 0`, then
`∑ᵢ ∑ⱼ wᵢⱼ χ(rᵢⱼ / (ε² dᵢⱼ)) = ∑ᵢ ∑ⱼ wᵢⱼ`. -/
private theorem sum_sum_mul_apply_div_eq_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0) {w r d : ι → κ → ℝ}
    (h : ∀ i j, w i j ≠ 0 → 0 < r i j ∧ r i j ≤ d i j ∧ ε ^ 2 * d i j ≤ 2 * r i j) :
    ∑ i, ∑ j, w i j * χ (r i j / (ε ^ 2 * d i j)) = ∑ i, ∑ j, w i j := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne (w i j) 0 with h0 | h0
  · rw [h0, zero_mul]
  obtain ⟨hr, hrd, hle⟩ := h i j h0
  have hd : 0 < ε ^ 2 * d i j := mul_pos (by positivity) (hr.trans_le hrd)
  rw [χ.apply_eq_one_of_one_div_two_le ((le_div_iff₀ hd).2 (by linarith)), mul_one]

/-- For `C ≥ 1` and `|ε| ≤ C⁻¹`, both `ε²` and `(ε C)²` are at most `1`. -/
private theorem sq_le_one_and_mul_sq_le_one {ε C : ℝ} (hC : 1 ≤ C) (hεC : |ε| ≤ C⁻¹) :
    ε ^ 2 ≤ 1 ∧ (ε * C) ^ 2 ≤ 1 := by
  have hCpos : 0 < C := one_pos.trans_le hC
  have h := mul_le_mul_of_nonneg_right hεC hCpos.le
  rw [inv_mul_cancel₀ hCpos.ne'] at h
  have hεC' : (ε * C) ^ 2 ≤ 1 := by
    rw [← sq_abs, abs_mul, abs_of_pos hCpos]
    exact pow_le_one₀ (by positivity) h
  refine ⟨hεC'.trans' ?_, hεC'⟩
  rw [mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg ε) (one_le_pow₀ hC)

/-- The comparison step: if a term with frequencies `B`, `P` is cut,
`2 B² < ε² (B² + P²)`, and the frequencies `A`, `D` of another term satisfy `A ≤ C B` and
`P ≤ C D` with `(ε C)² ≤ 1`, then the other term is uncut: `ε² (A² + D²) ≤ 2 D²`. -/
private theorem sq_mul_add_sq_le_two_mul_sq {ε C A B P D : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hAB : A ≤ C * B) (hPD : P ≤ C * D) (hεC : (ε * C) ^ 2 ≤ 1) (hε : ε ^ 2 ≤ 1)
    (hlt : 2 * B ^ 2 < ε ^ 2 * (B ^ 2 + P ^ 2)) : ε ^ 2 * (A ^ 2 + D ^ 2) ≤ 2 * D ^ 2 := by
  have hBP : B ^ 2 ≤ ε ^ 2 * P ^ 2 := by nlinarith [mul_le_of_le_one_left (sq_nonneg B) hε]
  have hA2 : A ^ 2 ≤ C ^ 2 * B ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hA hAB 2
  have hP2 : P ^ 2 ≤ C ^ 2 * D ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hP hPD 2
  have hAD : ε ^ 2 * A ^ 2 ≤ D ^ 2 :=
    calc ε ^ 2 * A ^ 2 ≤ ε ^ 2 * (C ^ 2 * (ε ^ 2 * (C ^ 2 * D ^ 2))) := by
          gcongr
          exact hA2.trans (by gcongr; exact hBP.trans (by gcongr))
      _ = ((ε * C) ^ 2) ^ 2 * D ^ 2 := by ring
      _ ≤ D ^ 2 := mul_le_of_le_one_left (sq_nonneg D) (pow_le_one₀ (sq_nonneg _) hεC)
  nlinarith [mul_le_of_le_one_left (sq_nonneg D) hε]

/-- **For small `ε`, one of the two small-cone cutoffs of a product is uncut.** Let `eᵢ`, `fₖ` be
finitely many charts of `M` and `e'ⱼ`, `f'ₗ` finitely many charts of `N`, all of the `C¹` maximal
atlases, with compact sets `Kᵢ ⊆ eᵢ.source`, `Lₖ ⊆ fₖ.source`, `K'ⱼ ⊆ e'ⱼ.source` and
`L'ₗ ⊆ f'ₗ.source`. There is `ε₀ > 0` with the following property. Let `χ` be a conic cutoff,
`0 < |ε| ≤ ε₀`, let `ξ ∈ T*ₓM` and `η ∈ T*_yN` be covectors that are not both zero, that is, a
nonzero covector `(ξ, η)` of `M × N` at `(x, y)`, and let `wᵢⱼ`, `w'ₖₗ` be real weights with
`x ∈ Kᵢ`, `y ∈ K'ⱼ` where `wᵢⱼ ≠ 0` and `x ∈ Lₖ`, `y ∈ L'ₗ` where `w'ₖₗ ≠ 0`. Then either `ξ ≠ 0`
and

`∑ᵢ ∑ⱼ wᵢⱼ χ(‖ξ_{eᵢ}‖² / (ε² (‖ξ_{eᵢ}‖² + ‖η_{e'ⱼ}‖²))) = ∑ᵢ ∑ⱼ wᵢⱼ`,

or `η ≠ 0` and

`∑ₖ ∑ₗ w'ₖₗ χ(‖η_{f'ₗ}‖² / (ε² (‖ξ_{fₖ}‖² + ‖η_{f'ₗ}‖²))) = ∑ₖ ∑ₗ w'ₖₗ`,

where `ξ_e` is the frequency of `ξ` in the chart `e`, dual to `ξ ∘ (de_x)⁻¹`. -/
theorem exists_pos_forall_sum_sum_mul_apply_eq_sum_sum_or {ι κ ι' κ' : Type*} [Fintype ι]
    [Fintype κ] [Fintype ι'] [Fintype κ'] {e : ι → OpenPartialHomeomorph M E}
    {e' : κ → OpenPartialHomeomorph N E'} {f : ι' → OpenPartialHomeomorph M E}
    {f' : κ' → OpenPartialHomeomorph N E'} (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 N)
    (hf : ∀ k, f k ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hf' : ∀ l, f' l ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 N) {K : ι → Set M} {K' : κ → Set N}
    {L : ι' → Set M} {L' : κ' → Set N} (hK : ∀ i, IsCompact (K i))
    (hKe : ∀ i, K i ⊆ (e i).source) (hK' : ∀ j, IsCompact (K' j))
    (hKe' : ∀ j, K' j ⊆ (e' j).source) (hL : ∀ k, IsCompact (L k))
    (hLf : ∀ k, L k ⊆ (f k).source) (hL' : ∀ l, IsCompact (L' l))
    (hLf' : ∀ l, L' l ⊆ (f' l).source) :
    ∃ ε₀ > 0, ∀ (χ : ConicCutoff) {ε : ℝ}, ε ≠ 0 → |ε| ≤ ε₀ →
      ∀ {x : M} {y : N} (ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
        (η : TangentSpace 𝓘(ℝ, E') y →L[ℝ] ℝ), ξ ≠ 0 ∨ η ≠ 0 →
      ∀ (w : ι → κ → ℝ) (w' : ι' → κ' → ℝ), (∀ i j, w i j ≠ 0 → x ∈ K i ∧ y ∈ K' j) →
        (∀ k l, w' k l ≠ 0 → x ∈ L k ∧ y ∈ L' l) →
        (ξ ≠ 0 ∧ ∑ i, ∑ j, w i j *
            χ (‖(InnerProductSpace.toDual ℝ E).symm
                (ξ.comp (mvfderiv 𝓘(ℝ, E) (e i) x).inverse)‖ ^ 2 /
              (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ E).symm
                  (ξ.comp (mvfderiv 𝓘(ℝ, E) (e i) x).inverse)‖ ^ 2 +
                ‖(InnerProductSpace.toDual ℝ E').symm
                  (η.comp (mvfderiv 𝓘(ℝ, E') (e' j) y).inverse)‖ ^ 2))) =
          ∑ i, ∑ j, w i j) ∨
        (η ≠ 0 ∧ ∑ k, ∑ l, w' k l *
            χ (‖(InnerProductSpace.toDual ℝ E').symm
                (η.comp (mvfderiv 𝓘(ℝ, E') (f' l) y).inverse)‖ ^ 2 /
              (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ E).symm
                  (ξ.comp (mvfderiv 𝓘(ℝ, E) (f k) x).inverse)‖ ^ 2 +
                ‖(InnerProductSpace.toDual ℝ E').symm
                  (η.comp (mvfderiv 𝓘(ℝ, E') (f' l) y).inverse)‖ ^ 2))) =
          ∑ k, ∑ l, w' k l) := by
  -- One constant `C ≥ 1` compares the frequencies in `eᵢ` and `fₖ` over `Kᵢ ∩ Lₖ`, and those in
  -- `f'ₗ` and `e'ⱼ` over `L'ₗ ∩ K'ⱼ`.
  obtain ⟨C₁, -, hC₁⟩ :=
    exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul_of_finite he hf hK hL hKe hLf
  obtain ⟨C₂, -, hC₂⟩ :=
    exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul_of_finite hf' he' hL' hK' hLf' hKe'
  set C := max 1 (max C₁ C₂)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C⁻¹, inv_pos.2 (one_pos.trans_le hC), fun χ ε hε hεC x y ξ η hξη w w' hw hw' ↦ ?_⟩
  obtain ⟨hε1, hεC'⟩ := sq_le_one_and_mul_sq_le_one hC hεC
  -- Either every term of the first sum with nonzero weight is uncut, at a covector with `ξ ≠ 0`,
  -- or some term is cut, and then every term of the second sum is uncut and `η ≠ 0`.
  by_cases hP : ξ ≠ 0 ∧ ∀ i j, w i j ≠ 0 →
      ε ^ 2 * (‖(InnerProductSpace.toDual ℝ E).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, E) (e i) x).inverse)‖ ^ 2 +
        ‖(InnerProductSpace.toDual ℝ E').symm
          (η.comp (mvfderiv 𝓘(ℝ, E') (e' j) y).inverse)‖ ^ 2) ≤
      2 * ‖(InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) (e i) x).inverse)‖ ^ 2
  · refine Or.inl ⟨hP.1, sum_sum_mul_apply_div_eq_sum_sum χ hε fun i j h0 ↦
      ⟨pow_pos (norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero (he i)
        (hKe i (hw i j h0).1) hP.1)) 2, le_add_of_nonneg_right (sq_nonneg _), hP.2 i j h0⟩⟩
  rcases not_and_or.1 hP with hξ | hP
  · -- At `ξ = 0` every frequency of `ξ` vanishes, so every term of the second sum is uncut.
    rw [not_not] at hξ
    subst hξ
    have hη := hξη.resolve_left (not_not.2 rfl)
    refine Or.inr ⟨hη, sum_sum_mul_apply_div_eq_sum_sum χ hε fun k l h0 ↦ ?_⟩
    simp only [ContinuousLinearMap.zero_comp, map_zero, norm_zero]
    exact ⟨pow_pos (norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero (hf' l)
      (hLf' l (hw' k l h0).2) hη)) 2, by simp, by nlinarith [sq_nonneg (‖(InnerProductSpace.toDual
        ℝ E').symm (η.comp (mvfderiv 𝓘(ℝ, E') (f' l) y).inverse)‖)]⟩
  push Not at hP
  obtain ⟨i, j, hij, hlt⟩ := hP
  -- A cut term of the first sum has `‖ξ_{eᵢ}‖² < ε² ‖η_{e'ⱼ}‖²`, so `η ≠ 0`.
  have hη : η ≠ 0 := by
    rintro rfl
    simp only [ContinuousLinearMap.zero_comp, map_zero, norm_zero] at hlt
    nlinarith [mul_le_of_le_one_left (sq_nonneg (‖(InnerProductSpace.toDual ℝ E).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, E) (e i) x).inverse)‖)) hε1]
  refine Or.inr ⟨hη, sum_sum_mul_apply_div_eq_sum_sum χ hε fun k l hkl ↦
    ⟨pow_pos (norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero (hf' l)
      (hLf' l (hw' k l hkl).2) hη)) 2, le_add_of_nonneg_left (sq_nonneg _),
      sq_mul_add_sq_le_two_mul_sq (norm_nonneg _) (norm_nonneg _)
        ((hC₁ i k x ⟨(hw i j hij).1, (hw' k l hkl).1⟩ ξ).trans (mul_le_mul_of_nonneg_right
          (le_max_of_le_right (le_max_left _ _)) (norm_nonneg _)))
        ((hC₂ l j y ⟨(hw' k l hkl).2, (hw i j hij).2⟩ η).trans (mul_le_mul_of_nonneg_right
          (le_max_of_le_right (le_max_right _ _)) (norm_nonneg _)))
        hεC' hε1 hlt⟩⟩

end TauCeti
