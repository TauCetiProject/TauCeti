/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.Calculus.DifferentialForm.SliceMoment
public import TauCeti.Analysis.Complex.Wirtinger.MixedMoment
public import TauCeti.Analysis.Polynomial.PrescribedPowerSums

/-!
# The Newton combination of the moment defects of a closed two-form

Let `T` be a closed two-form on `V × ℂ`, for a complex normed space `V`, vanishing outside
`V × K` for a compact set `K` of the closed disc of radius `R`. Its normal slices
`μ_z = T(z, w)(∂_x, ∂_y) dx dy` have moments `M_k = ∫ wᵏ dμ_z` and mixed moments
`Q_ℓ = ∫ w^ℓ \bar w dμ_z` (`TauCeti.sliceMoment`). Let `D = \bar∂ + ν W + μ \bar W` be a real
Cauchy–Riemann operator on the normal line, with `(0,1)`-forms `ν(z)` and `μ(z)` on `V`, and
`L(z, w)` the complex structure of `V × ℂ` whose holomorphic graphs solve `D`:

`L(z, w) (v, 0) = (i v, 2 i (ν(z) v w + μ(z) v \bar w))`,  `L(z, w) (0, n) = (0, i n)`.

The defects of the moment equations of `D`,

`E_k = \bar∂ M_k + k M_k ν + k Q_{k-1} μ`,

are fibre integrals of the part of `T` anti-invariant under `L`
(`TauCeti.conjWirtingerDeriv_sliceMoment_pow_add_add_apply`). Write
`Δ(z) = ∫ ‖T(z, w) - L(z, w)^* T(z, w)‖ dw` for the fibre integral of twice the norm of that
anti-invariant part, where `L^* T (u, u') = T(L u, L u')`. This file bounds:

* each defect by it, `‖E_k(z)‖ ≤ k R^(k-1) Δ(z)`
  (`TauCeti.norm_conjWirtingerDeriv_sliceMoment_pow_add_add_le`);
* the Newton combination `A_j = ∑_{k=1}^{j} (-1)^(k-1) b_{j-k} E_k / k` of the defects, where
  `b_i` are the Newton coefficients of the moments, the coefficients of the monic polynomial whose
  roots have power sums `M_1, …, M_j`. If the slices over a set `S` of the base have total
  variation `∫ |T(z, w)(∂_x, ∂_y)| dw ≤ B`, then on `S`,
  `‖A_j(z)‖ ≤ j ((B + 1) max(1, R))^(j-1) Δ(z)`
  (`TauCeti.norm_sum_newtonCoeff_sliceMoment_smul_le`), and the same bound holds between the
  `Lᵖ(S)` norms of `A_j` and `Δ` (`TauCeti.eLpNorm_sum_newtonCoeff_sliceMoment_smul_le`).

The `A_j` drive the equation of the Newton coefficients: `\bar∂ b_j + j ν b_j` plus the
`μ`-term of the elementary symmetric functions of the roots differs from `A_j` only by the
mixed-moment errors (`TauCeti.conjWirtingerDeriv_add_esymm_erase_eq_of_newton`), and its `Lᵖ`
norm is that of `A_j` up to these errors when the fibre measures are nearly atomic
(`TauCeti.exists_forall_eLpNorm_conjWirtingerDeriv_add_esymm_erase_le`). The slice `μ_z` is the
difference of the measures with densities its positive and negative parts, so this applies to the
slices of `T`. Hence, if the slices have flux `m` and their negative parts and Newton variances are
small enough on `S`, the remainder of the equation of the Newton coefficients is bounded in
`Lᵖ(S)` by `j ((m + 3) max(1, R))^(j-1) ‖Δ‖_{Lᵖ(S)} + ε |S|^(1/p)`
(`TauCeti.exists_forall_eLpNorm_conjWirtingerDeriv_add_esymm_erase_sliceMoment_le`).

In Taubes's analysis of Seiberg–Witten solutions concentrating along a pseudoholomorphic curve,
`T` is the rescaled cutoff curvature form and `L` the normal linearization of the almost complex
structure. The results here reduce the `L^{p_m}` estimate of `A_j`, and with it that of the
remainder, to an `L^{p_m}` estimate of the fibre integral of the anti-invariant part of the
curvature form, its failure to have type `(1,1)`. That estimate is not made here.

## Main results

* `TauCeti.norm_conjWirtingerDeriv_sliceMoment_pow_add_add_le`: `‖E_k(z)‖ ≤ k R^(k-1) Δ(z)`.
* `TauCeti.norm_sliceMoment_pow_le`: the moments are bounded by the total variation of the slice,
  `‖M_k(z)‖ ≤ (∫ |T(z, w)(∂_x, ∂_y)| dw) Rᵏ`.
* `TauCeti.norm_sum_newtonCoeff_sliceMoment_smul_le`: the pointwise bound of `A_j` by `Δ`.
* `TauCeti.eLpNorm_sum_newtonCoeff_sliceMoment_smul_le`: the `Lᵖ` bound of `A_j` by `Δ`.
* `TauCeti.exists_forall_eLpNorm_conjWirtingerDeriv_add_esymm_erase_sliceMoment_le`: the `Lᵖ`
  bound of the remainder of the equation of the Newton coefficients of the slices by `Δ`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open MeasureTheory Filter Complex Metric Finset
open scoped ComplexConjugate ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {T : V × ℂ → (V × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {K : Set ℂ} {R : ℝ}

/-- The complex structures `L w` of a normal Cauchy–Riemann operator depend Lipschitz
continuously on the fibre coordinate `w`, with constant `2 (‖ν‖ + ‖μ‖)`. -/
private theorem norm_sub_le_of_apply_eq {L : ℂ → V × ℂ →L[ℝ] V × ℂ} {ν μ : V →L⋆[ℂ] ℂ}
    (hL₁ : ∀ w v, L w (v, 0) = (I • v, 2 * I * (ν v * w + μ v * conj w)))
    (hL₂ : ∀ w n, L w (0, n) = (0, I * n)) (w w' : ℂ) :
    ‖L w - L w'‖ ≤ 2 * (‖ν‖ + ‖μ‖) * ‖w - w'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨v, n⟩ ↦ ?_
  have hv : ‖v‖ ≤ ‖(v, n)‖ := norm_fst_le (v, n)
  have hc : ‖conj w - conj w'‖ = ‖w - w'‖ := by rw [← map_sub, RCLike.norm_conj]
  have h : (L w - L w') (v, n) = (0, 2 * I * (ν v * (w - w') + μ v * (conj w - conj w'))) := by
    rw [show ((v, n) : V × ℂ) = (v, 0) + (0, n) by simp, sub_apply, map_add,
      map_add, hL₁, hL₁, hL₂, hL₂]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.snd_sub]
    ring
  rw [h, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  calc ‖2 * I * (ν v * (w - w') + μ v * (conj w - conj w'))‖
      = 2 * ‖ν v * (w - w') + μ v * (conj w - conj w')‖ := by
        rw [norm_mul, norm_mul, Complex.norm_two, norm_I, mul_one]
    _ ≤ 2 * (‖ν‖ * ‖v‖ * ‖w - w'‖ + ‖μ‖ * ‖v‖ * ‖w - w'‖) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, hc]
        gcongr
        · exact ν.le_opNorm v
        · exact μ.le_opNorm v
    _ ≤ 2 * (‖ν‖ + ‖μ‖) * ‖w - w'‖ * ‖(v, n)‖ := by
        have : 0 ≤ ‖w - w'‖ := norm_nonneg _
        nlinarith [norm_nonneg ν, norm_nonneg μ, mul_le_mul_of_nonneg_left hv this,
          mul_nonneg (norm_nonneg ν) this, mul_nonneg (norm_nonneg μ) this]

/-- Twice the anti-invariant part `w ↦ T(z, w) - L(w)^* T(z, w)` of a continuous form `T`, for the
complex structures of a normal Cauchy–Riemann operator, is continuous along the fibre. -/
private theorem continuous_sub_compContinuousLinearMap (hTc : Continuous T) (z : V)
    {L : ℂ → V × ℂ →L[ℝ] V × ℂ} {ν μ : V →L⋆[ℂ] ℂ}
    (hL₁ : ∀ w v, L w (v, 0) = (I • v, 2 * I * (ν v * w + μ v * conj w)))
    (hL₂ : ∀ w n, L w (0, n) = (0, I * n)) :
    Continuous fun w ↦ T (z, w) - (T (z, w)).compContinuousLinearMap (L w) := by
  have hL : Continuous L :=
    (LipschitzWith.of_dist_le_mul (K := (2 * (‖ν‖ + ‖μ‖)).toNNReal) fun w w' ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact norm_sub_le_of_apply_eq hL₁ hL₂ w w').continuous
  have hTz : Continuous fun w ↦ T (z, w) := hTc.comp (Continuous.prodMk_right z)
  refine hTz.sub ?_
  have := (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp hL).clm_apply hTz
  simpa only [Function.comp_def, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
    using this

/-- A coefficient of `θ - L^* θ` on a horizontal vector `(v, 0)` and a unit vertical vector is at
most `‖θ - L^* θ‖ ‖v‖`. -/
private theorem abs_apply_sub_apply_le (θ : (V × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (L : V × ℂ →L[ℝ] V × ℂ)
    (v : V) {n : ℂ} (hn : ‖n‖ = 1) :
    |θ ![(v, 0), (0, n)] - θ ![L (v, 0), L (0, n)]| ≤ ‖θ - θ.compContinuousLinearMap L‖ * ‖v‖ := by
  have h := (θ - θ.compContinuousLinearMap L).le_opNorm ![(v, 0), (0, n)]
  have hm : ![L (v, 0), L (0, n)] = L ∘ ![(v, 0), (0, n)] := by
    ext i : 1
    fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Fin.prod_univ_two] at h
  rw [Real.norm_eq_abs, ← hm] at h
  refine h.trans_eq ?_
  simp [Prod.norm_def, hn]

/-- **The moment defects of a normal Cauchy–Riemann operator are bounded by the anti-invariant
part.** Let `T` be a `C¹` two-form on `V × ℂ` vanishing outside `V × K`, for a compact set `K` of
the closed disc of radius `R`, and closed at every point of the fibre over `z`. Let `ν` and `μ` be
`(0,1)`-forms on `V` and `L w` the complex structure of `V × ℂ` whose holomorphic graphs solve
`D = \bar∂ + ν W + μ \bar W`. Then the defect `E_k = \bar∂ M_k + k M_k ν + k Q_{k-1} μ` of the
moment equation of `D` at `z` satisfies

`‖E_k(z)‖ ≤ k R^(k-1) ∫ ‖T(z, w) - L(w)^* T(z, w)‖ dw`,

where `T(z, w) - L(w)^* T(z, w)` is twice the part of `T(z, w)` anti-invariant under `L w`. -/
theorem norm_conjWirtingerDeriv_sliceMoment_pow_add_add_le (hK : IsCompact K)
    (hKR : K ⊆ closedBall 0 R) (hTc : ContDiff ℝ 1 T) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : V}
    (hdT : ∀ w, extDeriv T (z, w) = 0) {L : ℂ → V × ℂ →L[ℝ] V × ℂ} (ν μ : V →L⋆[ℂ] ℂ)
    (hL₁ : ∀ w v, L w (v, 0) = (I • v, 2 * I * (ν v * w + μ v * conj w)))
    (hL₂ : ∀ w n, L w (0, n) = (0, I * n)) (k : ℕ) :
    ‖conjWirtingerDeriv (sliceMoment T (· ^ k)) z + (k * sliceMoment T (· ^ k) z) • ν +
        (k * sliceMoment T (fun w ↦ w ^ (k - 1) * conj w) z) • μ‖ ≤
      k * R ^ (k - 1) * ∫ w, ‖T (z, w) - (T (z, w)).compContinuousLinearMap (L w)‖ := by
  set D := fun w ↦ T (z, w) - (T (z, w)).compContinuousLinearMap (L w)
  have hDc : Continuous D := continuous_sub_compContinuousLinearMap hTc.continuous z hL₁ hL₂
  have hD0 : ∀ w ∉ K, D w = 0 := fun w hw ↦ by
    ext m
    simp [D, hT z w hw]
  have hDi : Integrable fun w ↦ ‖D w‖ :=
    hDc.norm.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun w hw ↦ by
      simp [hD0 w hw])
  have hRk (w : ℂ) (hw : w ∈ K) : ‖w‖ ^ (k - 1) ≤ R ^ (k - 1) :=
    pow_le_pow_left₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 (hKR hw)) _
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun v ↦ ?_
  · rcases K.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · have h0 (w : ℂ) : ‖T (z, w) - (T (z, w)).compContinuousLinearMap (L w)‖ = 0 := by
        rw [show T (z, w) - (T (z, w)).compContinuousLinearMap (L w) = 0 from
          hD0 w (Set.notMem_empty w), norm_zero]
      simp [h0]
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        ((pow_nonneg (norm_nonneg w₀) _).trans (hRk w₀ hw₀)))
        (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [conjWirtingerDeriv_sliceMoment_pow_add_add_apply hK hTc hT hdT ν μ hL₁ hL₂ k v,
    mul_assoc, mul_assoc, ← integral_mul_const, ← integral_const_mul, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hDi.mul_const _).const_mul _).const_mul _)
    (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ K
  · have h₁ := abs_apply_sub_apply_le (T (z, w)) (L w) v (n := 1) (by simp)
    have h₂ := abs_apply_sub_apply_le (T (z, w)) (L w) v (n := I) (by simp)
    calc _ = k * ‖w‖ ^ (k - 1) *
          ‖I * (((T (z, w) ![(v, 0), (0, 1)] - T (z, w) ![L w (v, 0), L w (0, 1)]) / 2 : ℝ) : ℂ) -
            (((T (z, w) ![(v, 0), (0, I)] - T (z, w) ![L w (v, 0), L w (0, I)]) / 2 : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      _ ≤ k * R ^ (k - 1) * (‖D w‖ * ‖v‖) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hRk w hw) (Nat.cast_nonneg _)) ?_
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
              ((pow_nonneg (norm_nonneg w) _).trans (hRk w hw)))
          refine (norm_sub_le _ _).trans ?_
          simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_two]
          linarith
      _ = _ := by ring
  · rw [show T (z, w) - (T (z, w)).compContinuousLinearMap (L w) = 0 from hD0 w hw]
    simp [hT z w hw]

/-- The slice density of a continuous form is continuous along each fibre. -/
private theorem continuous_slice (hTc : Continuous T) (z : V) :
    Continuous fun w ↦ T (z, w) ![(0, 1), (0, I)] :=
  (ContinuousAlternatingMap.apply ℝ (V × ℂ) ℝ _).continuous.comp
    (hTc.comp (Continuous.prodMk_right z))

/-- A continuous function of the slice density of a continuous form `T` vanishing outside `V × K`,
for a compact `K`, is integrable along each fibre, if it vanishes where the density does. -/
private theorem integrable_comp_slice (hK : IsCompact K) (hTc : Continuous T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : V) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    Integrable fun w ↦ f (T (z, w) ![(0, 1), (0, I)]) :=
  (hf.comp (continuous_slice hTc z)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun w hw ↦ by simp [hT z w hw, hf0])

/-- **The moments of a slice are bounded by its total variation.** If `T` vanishes outside `V × K`
for a compact set `K` of the closed disc of radius `R`, then the moment `M_k(z) = ∫ wᵏ dμ_z` is at
most `(∫ |T(z, w)(∂_x, ∂_y)| dw) Rᵏ`. -/
theorem norm_sliceMoment_pow_le (hK : IsCompact K) (hKR : K ⊆ closedBall 0 R)
    (hTc : Continuous T) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : V) (k : ℕ) :
    ‖sliceMoment T (· ^ k) z‖ ≤ (∫ w, |T (z, w) ![(0, 1), (0, I)]|) * R ^ k := by
  rw [sliceMoment_def, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((integrable_comp_slice hK hTc hT z continuous_abs abs_zero).mul_const _)
    (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ K
  · rw [norm_smul, Real.norm_eq_abs, norm_pow]
    gcongr
    exact mem_closedBall_zero_iff.1 (hKR hw)
  · simp [hT z w hw]

/-- The Newton combination of quantities `E_k` with `‖E_k‖ ≤ k cᵏ⁻¹ Δ`, by coefficients
`‖b_i‖ ≤ c^i`, is at most `j c^(j-1) Δ`, for `c ≥ 0`. -/
private theorem norm_sum_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {b : ℕ → ℂ} {E : ℕ → F} {c Δ : ℝ} (hc : 0 ≤ c) (j : ℕ)
    (hb : ∀ i < j, ‖b i‖ ≤ c ^ i) (hE : ∀ k ∈ Icc 1 j, ‖E k‖ ≤ k * c ^ (k - 1) * Δ) :
    ‖∑ k ∈ Icc 1 j, ((-1) ^ (k - 1) * b (j - k) / k) • E k‖ ≤ j * c ^ (j - 1) * Δ := by
  refine (norm_sum_le_of_le (n := fun _ ↦ c ^ (j - 1) * Δ) _ fun k hk ↦ ?_).trans_eq
    (by simp [mul_assoc])
  have hk' := mem_Icc.1 hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  rw [norm_smul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  calc ‖b (j - k)‖ / k * ‖E k‖ ≤ c ^ (j - k) / k * (k * c ^ (k - 1) * Δ) := by
        gcongr
        · exact hb _ (by omega)
        · exact hE k hk
    _ = c ^ (j - k + (k - 1)) * Δ := by
        rw [pow_add]
        field_simp
    _ = c ^ (j - 1) * Δ := by rw [show j - k + (k - 1) = j - 1 by omega]

/-- **The Newton combination of the moment defects is bounded by the anti-invariant part.** Let
`T` be a `C¹` two-form on `V × ℂ` vanishing outside `V × K`, for a compact set `K` of the closed
disc of radius `R ≥ 0`, and closed at every point of the fibre over `z`, whose slice over `z` has
total variation `∫ |T(z, w)(∂_x, ∂_y)| dw ≤ B`. Let `L(z, w)` be the complex structures whose
holomorphic graphs solve `\bar∂ + ν(z) W + μ(z) \bar W`. Then the Newton combination
`A_j = ∑_{k=1}^{j} (-1)^(k-1) b_{j-k} E_k / k` of the moment defects
`E_k = \bar∂ M_k + k M_k ν + k Q_{k-1} μ` satisfies

`‖A_j(z)‖ ≤ j ((B + 1) max(1, R))^(j-1) ∫ ‖T(z, w) - L(z, w)^* T(z, w)‖ dw`. -/
theorem norm_sum_newtonCoeff_sliceMoment_smul_le (hK : IsCompact K) (hKR : K ⊆ closedBall 0 R)
    (hR : 0 ≤ R) (hTc : ContDiff ℝ 1 T) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : V}
    (hdT : ∀ w, extDeriv T (z, w) = 0) {L : V × ℂ → V × ℂ →L[ℝ] V × ℂ}
    {ν μ : V → V →L⋆[ℂ] ℂ}
    (hL₁ : ∀ w v, L (z, w) (v, 0) = (I • v, 2 * I * (ν z v * w + μ z v * conj w)))
    (hL₂ : ∀ w n, L (z, w) (0, n) = (0, I * n)) {B : ℝ}
    (hB : ∫ w, |T (z, w) ![(0, 1), (0, I)]| ≤ B) (j : ℕ) :
    ‖∑ k ∈ Icc 1 j,
        ((-1) ^ (k - 1) * newtonCoeff (fun k ↦ sliceMoment T (· ^ k) z) (j - k) / k) •
          (conjWirtingerDeriv (sliceMoment T (· ^ k)) z + (k * sliceMoment T (· ^ k) z) • ν z +
            (k * sliceMoment T (fun w ↦ w ^ (k - 1) * conj w) z) • μ z)‖ ≤
      j * ((B + 1) * max 1 R) ^ (j - 1) *
        ∫ w, ‖T (z, w) - (T (z, w)).compContinuousLinearMap (L (z, w))‖ := by
  have hB₀ : 0 ≤ B := (integral_nonneg fun _ ↦ abs_nonneg _).trans hB
  have hR₁ : R ≤ (B + 1) * max 1 R :=
    (le_max_right 1 R).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  refine norm_sum_smul_le (by positivity) j
    (fun i _ ↦ ?_) fun k _ ↦ ?_
  · refine (norm_newtonCoeff_le hB₀ hR fun k _ _ ↦ ?_).trans
      (pow_le_pow_left₀ (by positivity) ?_ i)
    · exact (norm_sliceMoment_pow_le hK hKR hTc.continuous hT z k).trans
        (mul_le_mul_of_nonneg_right hB (pow_nonneg hR k))
    · exact mul_le_mul_of_nonneg_left (le_max_right 1 R) (by linarith)
  · refine (norm_conjWirtingerDeriv_sliceMoment_pow_add_add_le hK hKR hTc hT hdT (ν z) (μ z)
      hL₁ hL₂ k).trans ?_
    gcongr

/-- **The Newton combination of the moment defects in `Lᵖ`.** Let `T` be a `C¹` two-form on
`V × ℂ` vanishing outside `V × K`, for a compact set `K` of the closed disc of radius `R ≥ 0`,
closed along the fibres over a measurable set `S` of the base, over which its slices have total
variation `∫ |T(z, w)(∂_x, ∂_y)| dw ≤ B`. Let `L(z, w)` be the complex structures whose
holomorphic graphs solve `\bar∂ + ν(z) W + μ(z) \bar W`. Then for every measure `ρ` on the base and
every `p`, the Newton combination `A_j` of the moment defects, if it is almost everywhere strongly
measurable on `S`, satisfies

`‖A_j‖_{Lᵖ(S)} ≤ j ((B + 1) max(1, R))^(j-1) ‖z ↦ ∫ ‖T(z, w) - L(z, w)^* T(z, w)‖ dw‖_{Lᵖ(S)}`.

So an `Lᵖ` bound on the fibre integral of the anti-invariant part of `T`, its failure to have
type `(1,1)` for `L`, bounds `A_j` in `Lᵖ`. -/
theorem eLpNorm_sum_newtonCoeff_sliceMoment_smul_le [MeasurableSpace V] (hK : IsCompact K)
    (hKR : K ⊆ closedBall 0 R) (hR : 0 ≤ R) (hTc : ContDiff ℝ 1 T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {S : Set V} (hS : MeasurableSet S)
    (hdT : ∀ z ∈ S, ∀ w, extDeriv T (z, w) = 0) {L : V × ℂ → V × ℂ →L[ℝ] V × ℂ}
    {ν μ : V → V →L⋆[ℂ] ℂ}
    (hL₁ : ∀ z w v, L (z, w) (v, 0) = (I • v, 2 * I * (ν z v * w + μ z v * conj w)))
    (hL₂ : ∀ z w n, L (z, w) (0, n) = (0, I * n)) {B : ℝ}
    (hB : ∀ z ∈ S, ∫ w, |T (z, w) ![(0, 1), (0, I)]| ≤ B) (j : ℕ)
    (p : ℝ≥0∞) (ρ : Measure V)
    (hA : AEStronglyMeasurable (fun z ↦ ∑ k ∈ Icc 1 j,
        ((-1) ^ (k - 1) * newtonCoeff (fun k ↦ sliceMoment T (· ^ k) z) (j - k) / k) •
          (conjWirtingerDeriv (sliceMoment T (· ^ k)) z + (k * sliceMoment T (· ^ k) z) • ν z +
            (k * sliceMoment T (fun w ↦ w ^ (k - 1) * conj w) z) • μ z)) (ρ.restrict S)) :
    eLpNorm (fun z ↦ ∑ k ∈ Icc 1 j,
        ((-1) ^ (k - 1) * newtonCoeff (fun k ↦ sliceMoment T (· ^ k) z) (j - k) / k) •
          (conjWirtingerDeriv (sliceMoment T (· ^ k)) z + (k * sliceMoment T (· ^ k) z) • ν z +
            (k * sliceMoment T (fun w ↦ w ^ (k - 1) * conj w) z) • μ z)) p (ρ.restrict S) ≤
      ENNReal.ofReal (j * ((B + 1) * max 1 R) ^ (j - 1)) *
        eLpNorm (fun z ↦ ∫ w, ‖T (z, w) - (T (z, w)).compContinuousLinearMap (L (z, w))‖) p
          (ρ.restrict S) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hA ((ae_restrict_mem hS).mono fun z hz ↦ ?_) p
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact norm_sum_newtonCoeff_sliceMoment_smul_le hK hKR hR hTc hT (hdT z hz) (hL₁ z) (hL₂ z)
    (hB z hz) j

/-- Integration against the measure with density the positive part `max f 0` of a continuous
function `f`. -/
private theorem integral_withDensity_toNNReal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℂ → ℝ} (hf : Continuous f) (g : ℂ → F) :
    ∫ w, g w ∂volume.withDensity (fun w ↦ ((f w).toNNReal : ℝ≥0∞)) = ∫ w, max (f w) 0 • g w := by
  rw [integral_withDensity_eq_integral_smul hf.measurable.real_toNNReal]
  simp [NNReal.smul_def, Real.coe_toNNReal']

/-- The slice `μ_z = T(z, w)(∂_x, ∂_y) dw` of a continuous form `T` vanishing outside `V × K` is the
difference of the measures with densities its positive and negative parts: the integral of a
continuous weight `g` against them is the slice moment `∫ g dμ_z`. -/
private theorem integral_withDensity_sub_integral_withDensity {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hK : IsCompact K) (hTc : Continuous T) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0)
    (z : V) {g : ℂ → F} (hg : Continuous g) :
    ∫ w, g w ∂volume.withDensity (fun w ↦ ((T (z, w) ![(0, 1), (0, I)]).toNNReal : ℝ≥0∞)) -
        ∫ w, g w ∂volume.withDensity
          (fun w ↦ ((-T (z, w) ![(0, 1), (0, I)]).toNNReal : ℝ≥0∞)) =
      sliceMoment T g z := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) (hf0 : f 0 = 0) :
      Integrable fun w ↦ f (T (z, w) ![(0, 1), (0, I)]) • g w :=
    ((hf.comp (continuous_slice hTc z)).smul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun w hw ↦ by simp [hT z w hw, hf0])
  rw [integral_withDensity_toNNReal (continuous_slice hTc z),
    integral_withDensity_toNNReal (f := fun w ↦ -T (z, w) ![(0, 1), (0, I)])
      (continuous_slice hTc z).neg,
    ← integral_sub (hi _ (continuous_id'.max continuous_const) (by simp))
      (hi _ (continuous_neg.max continuous_const) (by simp)), sliceMoment_def]
  simp only [← sub_smul, max_zero_sub_eq_self]

/-- The measure with density `f(T(z, w)(∂_x, ∂_y))`, for `f 0 = 0`, gives no mass to the
complement of a closed disc outside which `T` vanishes. -/
private theorem withDensity_compl_closedBall_eq_zero (hKR : K ⊆ closedBall 0 R)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : V) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    volume.withDensity (fun w ↦ ((f (T (z, w) ![(0, 1), (0, I)])).toNNReal : ℝ≥0∞))
      (closedBall 0 R)ᶜ = 0 := by
  rw [withDensity_apply _ isClosed_closedBall.measurableSet.compl]
  refine (setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun w hw ↦ ?_).trans
    (lintegral_zero (μ := volume.restrict (closedBall 0 R)ᶜ))
  simp [hT z w fun h ↦ hw (hKR h), hf0]

/-- A slice of flux `m` whose negative part has mass at most `δ` has total variation at most
`m + 2 δ`. -/
private theorem integral_abs_slice_le (hK : IsCompact K) (hTc : Continuous T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : V) {m δ : ℝ}
    (hm : ∫ w, T (z, w) ![(0, 1), (0, I)] = m)
    (hneg : ∫ w, max (-T (z, w) ![(0, 1), (0, I)]) 0 ≤ δ) :
    ∫ w, |T (z, w) ![(0, 1), (0, I)]| ≤ m + 2 * δ := by
  have habs (r : ℝ) : |r| = r + 2 * max (-r) 0 := by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]
      ring
  simp only [habs]
  rw [integral_add (integrable_comp_slice hK hTc hT z continuous_id' rfl)
    ((integrable_comp_slice hK hTc hT z (continuous_neg.max continuous_const)
      (by simp)).const_mul 2), integral_const_mul, hm]
  linarith

variable [MeasurableSpace V]

/-- **The remainder of the equation of the Newton coefficients of the slices of a closed form.**
Fix a degree `m`, a radius `R ≥ 0`, a bound `Λ`, an order `0 < j ≤ m` and `ε > 0`. There is
`δ > 0` with the following property. Let `T` be a `C¹` two-form on `V × ℂ` vanishing outside
`V × K`, for a compact set `K` of the closed disc of radius `R`, and closed along the fibres over a
measurable set `S` of the base, over which its slices `μ_z = T(z, w)(∂_x, ∂_y) dw` have flux `m`,
negative part of mass at most `δ` and Newton variance `∫ |P_z|² dμ_z⁺` at most `δ`, where `P_z` is
the Newton polynomial of degree `m` of the moments `M_k = ∫ wᵏ dμ_z`. Let `L(z, w)` be the complex
structures whose holomorphic graphs solve `\bar∂ + ν(z) W + μ(z) \bar W`, with `‖μ‖ ≤ Λ` on `S`.
Then for `p ≥ 1` and every measure `ρ` on the base, the remainder
`\bar∂ b_j + j ν b_j + μ ∑_{V ∈ R_z} \bar V e_{j-1}(R_z ∖ V)` of the equation of the Newton
coefficients `b_j` of the moments, with `R_z` the roots of `P_z`, satisfies

`‖remainder‖_{Lᵖ(S)} ≤ j ((m + 3) max(1, R))^(j-1) ‖Δ‖_{Lᵖ(S)} + ε |S|^(1/p)`,

where `Δ(z) = ∫ ‖T(z, w) - L(z, w)^* T(z, w)‖ dw` is the fibre integral of twice the part of `T`
anti-invariant under `L`, provided the remainder and the Newton combination `A_j` of the moment
defects are almost everywhere strongly measurable on `S`. -/
theorem exists_forall_eLpNorm_conjWirtingerDeriv_add_esymm_erase_sliceMoment_le (m : ℕ)
    (hR : 0 ≤ R) (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : 0 < j) (hjm : j ≤ m) :
    ∃ δ > 0, ∀ {T : V × ℂ → (V × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {K : Set ℂ}
      {L : V × ℂ → V × ℂ →L[ℝ] V × ℂ} {ν μ : V → V →L⋆[ℂ] ℂ} {S : Set V},
      IsCompact K → K ⊆ closedBall 0 R → ContDiff ℝ 1 T → (∀ z, ∀ w ∉ K, T (z, w) = 0) →
      MeasurableSet S → (∀ z ∈ S, ∀ w, extDeriv T (z, w) = 0) →
      (∀ z w v, L (z, w) (v, 0) = (I • v, 2 * I * (ν z v * w + μ z v * conj w))) →
      (∀ z w n, L (z, w) (0, n) = (0, I * n)) →
      (∀ z ∈ S, ∫ w, T (z, w) ![(0, 1), (0, I)] = m) →
      (∀ z ∈ S, ∫ w, max (-T (z, w) ![(0, 1), (0, I)]) 0 ≤ δ) →
      (∀ z ∈ S, ∫ w, max (T (z, w) ![(0, 1), (0, I)]) 0 *
        ‖(newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).eval w‖ ^ 2 ≤ δ) →
      (∀ z ∈ S, ‖μ z‖ ≤ Λ) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ ρ : Measure V,
      AEStronglyMeasurable (fun z ↦
        conjWirtingerDeriv (fun y ↦ newtonCoeff (fun k ↦ sliceMoment T (· ^ k) y) j) z +
          (j * newtonCoeff (fun k ↦ sliceMoment T (· ^ k) z) j) • ν z +
          ((newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).roots.map fun w ↦
            conj w * ((newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).roots.erase
              w).esymm (j - 1)).sum • μ z) (ρ.restrict S) →
      AEStronglyMeasurable (fun z ↦ ∑ k ∈ Icc 1 j,
        ((-1) ^ (k - 1) * newtonCoeff (fun k ↦ sliceMoment T (· ^ k) z) (j - k) / k) •
          (conjWirtingerDeriv (sliceMoment T (· ^ k)) z + (k * sliceMoment T (· ^ k) z) • ν z +
            (k * sliceMoment T (fun w ↦ w ^ (k - 1) * conj w) z) • μ z)) (ρ.restrict S) →
      eLpNorm (fun z ↦
          conjWirtingerDeriv (fun y ↦ newtonCoeff (fun k ↦ sliceMoment T (· ^ k) y) j) z +
            (j * newtonCoeff (fun k ↦ sliceMoment T (· ^ k) z) j) • ν z +
            ((newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).roots.map fun w ↦
              conj w * ((newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).roots.erase
                w).esymm (j - 1)).sum • μ z) p (ρ.restrict S) ≤
        ENNReal.ofReal (j * ((m + 3) * max 1 R) ^ (j - 1)) *
          eLpNorm (fun z ↦ ∫ w, ‖T (z, w) - (T (z, w)).compContinuousLinearMap (L (z, w))‖) p
            (ρ.restrict S) +
          ρ S ^ p.toReal⁻¹ * ENNReal.ofReal ε := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_forall_eLpNorm_conjWirtingerDeriv_add_esymm_erase_le (V := V) m hR
    Λ hε hj hjm
  refine ⟨min δ₀ 1, by positivity, fun {T K L ν μ S} hK hKR hTc hT hS hdT hL₁ hL₂ hm hneg hvar hμ
    p hp ρ hrem hA ↦ ?_⟩
  -- The slices are the differences of the measures with densities their positive and negative
  -- parts.
  set σ : V → Measure ℂ := fun z ↦
    volume.withDensity (fun w ↦ ((T (z, w) ![(0, 1), (0, I)]).toNNReal : ℝ≥0∞))
  set τ : V → Measure ℂ := fun z ↦
    volume.withDensity (fun w ↦ ((-T (z, w) ![(0, 1), (0, I)]).toNNReal : ℝ≥0∞))
  have hc := hTc.continuous
  have hσf (z : V) : IsFiniteMeasure (σ z) :=
    isFiniteMeasure_withDensity_ofReal
      (integrable_comp_slice hK hc hT z continuous_id' rfl).hasFiniteIntegral
  have hτf (z : V) : IsFiniteMeasure (τ z) :=
    isFiniteMeasure_withDensity_ofReal
      (integrable_comp_slice hK hc hT z continuous_neg neg_zero).hasFiniteIntegral
  have hreal (ν' : Measure ℂ) [IsFiniteMeasure ν'] : ν'.real Set.univ = ∫ _, (1 : ℝ) ∂ν' := by
    simp
  -- The slices have total variation at most `m + 2`.
  have htv : ∀ z ∈ S, ∫ w, |T (z, w) ![(0, 1), (0, I)]| ≤ m + 2 := fun z hz ↦
    (integral_abs_slice_le hK hc hT z (hm z hz) (hneg z hz)).trans
      (by linarith [min_le_right δ₀ 1])
  have key := H (M := fun k ↦ sliceMoment T (· ^ k))
    (Q := fun ℓ ↦ sliceMoment T (fun w ↦ w ^ ℓ * conj w)) (ν := ν) (μ := μ) σ τ hS
    (fun z _ ↦ hσf z) (fun z _ ↦ hτf z)
    (fun z _ ↦ withDensity_compl_closedBall_eq_zero (f := fun r ↦ r) hKR hT z rfl)
    (fun z _ ↦ withDensity_compl_closedBall_eq_zero (f := Neg.neg) hKR hT z neg_zero)
    (fun z hz ↦ by
      rw [hreal, hreal, integral_withDensity_sub_integral_withDensity hK hc hT z
        continuous_const, sliceMoment_def, ← hm z hz]
      simp)
    (fun z hz ↦ by
      rw [hreal, integral_withDensity_toNNReal (f := fun w ↦ -T (z, w) ![(0, 1), (0, I)])
        (continuous_slice hc z).neg]
      simpa using (hneg z hz).trans (min_le_left δ₀ 1))
    (fun z _ k ↦ (integral_withDensity_sub_integral_withDensity hK hc hT z
      (continuous_pow k)).symm)
    (fun z _ ℓ ↦ (integral_withDensity_sub_integral_withDensity hK hc hT z
      ((continuous_pow ℓ).mul continuous_conj)).symm)
    (fun z hz ↦ by
      rw [integral_withDensity_toNNReal (continuous_slice hc z)]
      simpa [smul_eq_mul] using (hvar z hz).trans (min_le_left δ₀ 1))
    (fun z _ k _ ↦ ((contDiff_sliceMoment hK hTc (contDiff_id.pow k) hT).differentiable
      one_ne_zero) z)
    hμ hp ρ hrem
  refine key.trans (add_le_add_left ?_ _)
  have h := eLpNorm_sum_newtonCoeff_sliceMoment_smul_le hK hKR hR hTc hT hS hdT hL₁ hL₂ htv j p ρ
    hA
  rwa [show (m : ℝ) + 2 + 1 = m + 3 by ring] at h

end TauCeti
