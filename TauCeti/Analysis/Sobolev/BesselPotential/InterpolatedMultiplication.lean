/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bilinear
public import TauCeti.Analysis.Sobolev.BesselPotential.OrderInterpolation
public import TauCeti.Analysis.Sobolev.BesselPotential.SupercriticalMultiplication
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.BilinOfAeEq
import TauCeti.MeasureTheory.Function.Lp.Closed

/-!
# Products in Bessel-potential spaces of real order above `n / p`

Let `E` be a real inner product space of dimension `n`, let `1 < p < ∞` and let `s ≥ 1` be a real
number with `s p > n`. This file proves that the Bessel-potential space `H^{s,p}(E)` is closed
under pointwise products of vector-valued functions: if `F` and `G` are finite-dimensional complex
inner product spaces, `K` is a complex Hilbert space, `B : F →L[ℂ] G →L[ℂ] K` is complex bilinear,
and `u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)` are `Lᵖ` functions, then `x ↦ B (u x) (v x)` is
again an `Lᵖ` function in `H^{s,p}(E, K)`
(`TemperedDistribution.MemSobolev.exists_memSobolev_bilin_of_one_le`). The product is a bounded
bilinear map `H^{s,p}(E, F) × H^{s,p}(E, G) → H^{s,p}(E, K)`
(`BesselPotentialSpace.bilinOfOneLeOfFinrankLtL`), so that

`‖B (u, v)‖_{H^{s,p}} ≤ C ‖u‖_{H^{s,p}} ‖v‖_{H^{s,p}}`.

For `B` the multiplication of `ℂ` this is the algebra property of `H^{s,p}(E)`. When `p ≤ n` the
condition `s p > n` already forces `s > 1`, so then every order `s > n / p` is covered. The
orders `0 < s < 1`, which satisfy `s p > n` only for `p > n`, are not treated here.

## The argument

For an integer `s` this is `TemperedDistribution.MemSobolev.exists_memSobolev_bilin`. Otherwise put
`k = ⌊s⌋ ≥ 1` and `θ = s - k ∈ (0, 1)`, and choose exponents `1 < p₀, p₁ < ∞` with
`k p₀ > n`, `(k + 1) p₁ > n` and `1 / p = (1 - θ) / p₀ + θ / p₁`. Such exponents exist because
`(1 - θ) k + θ (k + 1) = s > n / p`; when `s p > k + 1` the choice
`1 / p₀ = k / (s p)`, `1 / p₁ = (k + 1) / (s p)` works, and otherwise `n < s p ≤ k + 1`, so
`n ≤ k` and `p₀ = p₁ = p` does. Pointwise products are bounded `H^{k,p₀} × H^{k,p₀} → H^{k,p₀}` and
`H^{k+1,p₁} × H^{k+1,p₁} → H^{k+1,p₁}` (`BesselPotentialSpace.bilinOfFinrankLtL`), hence on the
intersections `H^{k,p₀} ∩ H^{k+1,p₁}`. Calderón's bilinear interpolation theorem
(`TauCeti.CompatibleCouple.ComplexMethodSpace.bilin`) gives a bounded bilinear map of the complex
interpolation spaces, and these are `H^{s,p}` by
`TauCeti.CompatibleCouple.besselPotentialSpaceComplexMethodContinuousLinearEquiv`. The
interpolated map is the pointwise product on the dense intersections, and the pointwise product
relation is closed in `Lᵖ` (`TauCeti.isClosed_setOf_ae_eq_apply_apply`), so it is the pointwise
product everywhere.

## References

* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, Theorems 4.4.1 and 6.4.5 (7).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39.
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti TauCeti.CompatibleCouple
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

namespace BesselPotentialSpace

open TemperedDistribution

/-! ### The interpolation exponents -/

/-- Reciprocal exponents for the interpolation: for `0 < r < 1`, an integer `k ≥ 1`,
`0 < θ < 1` and `r n < k + θ`, there are `0 < a, b < 1` with `a n < k`, `b n < k + 1` and
`(1 - θ) a + θ b = r`. -/
private theorem exists_interpolation_inv_exponents {n k : ℕ} (hk : 1 ≤ k) {θ r : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hr₀ : 0 < r) (hr₁ : r < 1) (hrn : r * n < k + θ) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ a * n < k ∧ 0 < b ∧ b < 1 ∧ b * n < k + 1 ∧
      (1 - θ) * a + θ * b = r := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨hθ₀, hθ₁⟩ := hθ
  have hkθ : 0 < (k : ℝ) + θ := by linarith
  by_cases h : r * (k + 1) < k + θ
  · -- `a = r k / (k + θ)` and `b = r (k + 1) / (k + θ)`.
    refine ⟨r * k / (k + θ), r * (k + 1) / (k + θ), by positivity, ?_, ?_, by positivity, ?_, ?_,
      ?_⟩
    · rw [div_lt_one hkθ]
      nlinarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hkθ]
      nlinarith
    · rwa [div_lt_one hkθ]
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hkθ]
      nlinarith
    · field_simp
      ring
  · -- Then `n ≤ k`, and `a = b = r` works.
    have hnk : (n : ℝ) ≤ k := by
      by_contra hnk
      have : (k : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast (not_le.1 hnk))
      nlinarith
    exact ⟨r, r, hr₀, hr₁, by nlinarith, hr₀, hr₁, by nlinarith, by ring⟩

/-- Exponents for the interpolation: for `1 < p`, an integer `k ≥ 1`, `0 < θ < 1` and
`n < (k + θ) p`, there are `p₀, p₁ > 1` with `n < k p₀`, `n < (k + 1) p₁` and
`1 / p = (1 - θ) / p₀ + θ / p₁`. -/
private theorem exists_interpolation_exponents {n k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {p : ℝ≥0} (hp : 1 < p) (hkp : (n : ℝ) < (k + θ) * p) :
    ∃ p₀ p₁ : ℝ≥0, 1 < p₀ ∧ 1 < p₁ ∧ (n : ℝ) < k * p₀ ∧ (n : ℝ) < (k + 1 : ℕ) * p₁ ∧
      (p : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - θ) * (p₀ : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (p₁ : ℝ≥0∞)⁻¹ := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := by linarith
  obtain ⟨a, b, ha₀, ha₁, han, hb₀, hb₁, hbn, hab⟩ :=
    exists_interpolation_inv_exponents (n := n) hk hθ (r := (p : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hp') (by rw [inv_mul_lt_iff₀ hp₀]; linarith)
  -- The exponent of reciprocal `c > 0`, as a real number.
  have hcoe {c : ℝ} (hc : 0 < c) : (((Real.toNNReal c)⁻¹ : ℝ≥0) : ℝ) = c⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_toNNReal _ hc.le]
  refine ⟨(Real.toNNReal a)⁻¹, (Real.toNNReal b)⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · exact (one_lt_inv₀ (by simpa using ha₀)).2 (Real.toNNReal_lt_one.2 ha₁)
  · exact (one_lt_inv₀ (by simpa using hb₀)).2 (Real.toNNReal_lt_one.2 hb₁)
  · rw [hcoe ha₀, ← div_eq_mul_inv, lt_div_iff₀ ha₀]
    linarith
  · rw [hcoe hb₀, ← div_eq_mul_inv, lt_div_iff₀ hb₀]
    push_cast
    linarith
  · refine inv_eq_of_inv_toReal_eq (by simpa using hp₀.ne') (by simpa using ha₀)
      (by simpa using hb₀) (Ioo_subset_Icc_self hθ) ?_
    simpa [hcoe ha₀, hcoe hb₀] using hab.symm

/-! ### Products on the intersections of two integer-order spaces -/

section Intersection

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
  {k : ℕ} {p₀ p₁ : ℝ≥0} [Fact (1 ≤ (p₀ : ℝ≥0∞))] [Fact (1 ≤ (p₁ : ℝ≥0∞))]

/-- The pointwise product of a complex bilinear map `B` on the intersections
`H^{k,p₀} ∩ H^{k+1,p₁}`, as a bounded complex bilinear map. -/
private def interBilin (hp₀ : 1 < p₀)
    (hkp₀ : (finrank ℝ E : ℝ) < k * p₀) (hp₁ : 1 < p₁)
    (hkp₁ : (finrank ℝ E : ℝ) < (k + 1 : ℕ) * p₁) (B : F →L[ℂ] G →L[ℂ] K) :
    (besselPotentialSpace E F k p₀ (k + 1 : ℕ) p₁).inter →L[ℂ]
      (besselPotentialSpace E G k p₀ (k + 1 : ℕ) p₁).inter →L[ℂ]
        (besselPotentialSpace E K k p₀ (k + 1 : ℕ) p₁).inter :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun x y ↦ ⟨(bilinOfFinrankLtL k hp₀ hkp₀ (B.bilinearRestrictScalars ℝ ℝ)
          ((besselPotentialSpace E F k p₀ (k + 1 : ℕ) p₁).interFst x)
          ((besselPotentialSpace E G k p₀ (k + 1 : ℕ) p₁).interFst y),
        bilinOfFinrankLtL (k + 1) hp₁ hkp₁ (B.bilinearRestrictScalars ℝ ℝ)
          ((besselPotentialSpace E F k p₀ (k + 1 : ℕ) p₁).interSnd x)
          ((besselPotentialSpace E G k p₀ (k + 1 : ℕ) p₁).interSnd y)),
        (CompatibleCouple.mem_inter_iff _).2 <| by
          simpa using toDistr_bilinOfFinrankLtL_eq_toDistr_bilinOfFinrankLtL hp₀ hkp₀ hp₁ hkp₁
            (B.bilinearRestrictScalars ℝ ℝ) (by simpa using embed₀_interFst _ x)
            (by simpa using embed₀_interFst _ y)⟩)
      (fun x x' y ↦ by ext <;> simp)
      (fun c x y ↦ by ext <;> simp [bilinOfFinrankLtL_bilinearRestrictScalars_smul_left])
      (fun x y y' ↦ by ext <;> simp)
      (fun c x y ↦ by ext <;> simp [bilinOfFinrankLtL_bilinearRestrictScalars_smul_right]))
    (max ‖bilinOfFinrankLtL k hp₀ hkp₀ (B.bilinearRestrictScalars ℝ ℝ)‖
      ‖bilinOfFinrankLtL (k + 1) hp₁ hkp₁ (B.bilinearRestrictScalars ℝ ℝ)‖)
    fun x y ↦ by
      rw [norm_inter]
      refine max_le ?_ ?_
      · refine ((bilinOfFinrankLtL k hp₀ hkp₀ _).le_opNorm₂ _ _).trans ?_
        gcongr
        exacts [le_max_left _ _, norm_interFst_le _ _, norm_interFst_le _ _]
      · refine ((bilinOfFinrankLtL (k + 1) hp₁ hkp₁ _).le_opNorm₂ _ _).trans ?_
        gcongr
        exacts [le_max_right _ _, norm_interSnd_le _ _, norm_interSnd_le _ _]

/-- The first component of `interBilin` is the product in `H^{k,p₀}`. -/
private theorem interFst_interBilin
    (hp₀ : 1 < p₀) (hkp₀ : (finrank ℝ E : ℝ) < k * p₀) (hp₁ : 1 < p₁)
    (hkp₁ : (finrank ℝ E : ℝ) < (k + 1 : ℕ) * p₁) (B : F →L[ℂ] G →L[ℂ] K) (x y) :
    (besselPotentialSpace E K k p₀ (k + 1 : ℕ) p₁).interFst (interBilin hp₀ hkp₀ hp₁ hkp₁ B x y) =
      bilinOfFinrankLtL k hp₀ hkp₀ (B.bilinearRestrictScalars ℝ ℝ)
        ((besselPotentialSpace E F k p₀ (k + 1 : ℕ) p₁).interFst x)
        ((besselPotentialSpace E G k p₀ (k + 1 : ℕ) p₁).interFst y) := by
  simp [interBilin, interFst_apply]

/-- The second component of `interBilin` is the product in `H^{k+1,p₁}`. -/
private theorem interSnd_interBilin
    (hp₀ : 1 < p₀) (hkp₀ : (finrank ℝ E : ℝ) < k * p₀) (hp₁ : 1 < p₁)
    (hkp₁ : (finrank ℝ E : ℝ) < (k + 1 : ℕ) * p₁) (B : F →L[ℂ] G →L[ℂ] K) (x y) :
    (besselPotentialSpace E K k p₀ (k + 1 : ℕ) p₁).interSnd (interBilin hp₀ hkp₀ hp₁ hkp₁ B x y) =
      bilinOfFinrankLtL (k + 1) hp₁ hkp₁ (B.bilinearRestrictScalars ℝ ℝ)
        ((besselPotentialSpace E F k p₀ (k + 1 : ℕ) p₁).interSnd x)
        ((besselPotentialSpace E G k p₀ (k + 1 : ℕ) p₁).interSnd y) := by
  simp [interBilin, interSnd_apply]

/-- The bound of the product `interBilin` on the first endpoint space `H^{k,p₀}`. -/
private theorem norm_interFst_interBilin_le (hp₀ : 1 < p₀)
    (hkp₀ : (finrank ℝ E : ℝ) < k * p₀) (hp₁ : 1 < p₁)
    (hkp₁ : (finrank ℝ E : ℝ) < (k + 1 : ℕ) * p₁) (B : F →L[ℂ] G →L[ℂ] K) (x y) :
    ‖(besselPotentialSpace E K k p₀ (k + 1 : ℕ) p₁).interFst (interBilin hp₀ hkp₀ hp₁ hkp₁ B x y)‖ ≤
      ‖bilinOfFinrankLtL k hp₀ hkp₀ (B.bilinearRestrictScalars ℝ ℝ)‖ *
        (‖(besselPotentialSpace E F k p₀ (k + 1 : ℕ) p₁).interFst x‖ *
          ‖(besselPotentialSpace E G k p₀ (k + 1 : ℕ) p₁).interFst y‖) := by
  rw [interFst_interBilin, ← mul_assoc]
  exact ContinuousLinearMap.le_opNorm₂ _ _ _

/-- The bound of the product `interBilin` on the second endpoint space `H^{k+1,p₁}`. -/
private theorem norm_interSnd_interBilin_le (hp₀ : 1 < p₀)
    (hkp₀ : (finrank ℝ E : ℝ) < k * p₀) (hp₁ : 1 < p₁)
    (hkp₁ : (finrank ℝ E : ℝ) < (k + 1 : ℕ) * p₁) (B : F →L[ℂ] G →L[ℂ] K) (x y) :
    ‖(besselPotentialSpace E K k p₀ (k + 1 : ℕ) p₁).interSnd (interBilin hp₀ hkp₀ hp₁ hkp₁ B x y)‖ ≤
      ‖bilinOfFinrankLtL (k + 1) hp₁ hkp₁ (B.bilinearRestrictScalars ℝ ℝ)‖ *
        (‖(besselPotentialSpace E F k p₀ (k + 1 : ℕ) p₁).interSnd x‖ *
          ‖(besselPotentialSpace E G k p₀ (k + 1 : ℕ) p₁).interSnd y‖) := by
  rw [interSnd_interBilin, ← mul_assoc]
  exact ContinuousLinearMap.le_opNorm₂ _ _ _

end Intersection

/-! ### Products in `H^{s,p}` by interpolation -/

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Products of real order by interpolation.** Let `k ≥ 1` be an integer, `0 < θ < 1`,
`1 < p` and `n < (k + θ) p`. For `u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)` with
`s = (1 - θ) k + θ (k + 1)`, the pointwise product `B (u, v)` is the `Lᵖ` function of an element
of `H^{s,p}(E, K)`. -/
private theorem exists_inclusionLp_ae_eq_bilin_of_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (hkp : (finrank ℝ E : ℝ) < (k + θ) * p) (B : F →L[ℂ] G →L[ℂ] K)
    (hs : 0 ≤ (1 - θ) * k + θ * (k + 1 : ℕ))
    (u : H^{(1 - θ) * k + θ * (k + 1 : ℕ), p}(E, F))
    (v : H^{(1 - θ) * k + θ * (k + 1 : ℕ), p}(E, G)) :
    ∃ w : H^{(1 - θ) * k + θ * (k + 1 : ℕ), p}(E, K),
      inclusionLp hs w =ᵐ[volume] fun x ↦ B (inclusionLp hs u x) (inclusionLp hs v x) := by
  obtain ⟨p₀, p₁, hp₀, hp₁, hkp₀, hkp₁, hpp⟩ := exists_interpolation_exponents hk hθ hp hkp
  have : Fact (1 ≤ (p₀ : ℝ≥0∞)) := ⟨by exact_mod_cast hp₀.le⟩
  have : Fact (1 ≤ (p₁ : ℝ≥0∞)) := ⟨by exact_mod_cast hp₁.le⟩
  have hp₀' : (1 : ℝ≥0∞) < p₀ := by exact_mod_cast hp₀
  have hp₁' : (1 : ℝ≥0∞) < p₁ := by exact_mod_cast hp₁
  set eF := besselPotentialSpaceComplexMethodContinuousLinearEquiv E F k (k + 1 : ℕ) p₀ p₁ hp₀'
    ENNReal.coe_ne_top hp₁' ENNReal.coe_ne_top hθ hpp
  set eG := besselPotentialSpaceComplexMethodContinuousLinearEquiv E G k (k + 1 : ℕ) p₀ p₁ hp₀'
    ENNReal.coe_ne_top hp₁' ENNReal.coe_ne_top hθ hpp
  set eK := besselPotentialSpaceComplexMethodContinuousLinearEquiv E K k (k + 1 : ℕ) p₀ p₁ hp₀'
    ENNReal.coe_ne_top hp₁' ENNReal.coe_ne_top hθ hpp
  set T := interBilin hp₀ hkp₀ hp₁ hkp₁ B
  set Φ := ComplexMethodSpace.bilin θ T
  -- On the dense intersections, the interpolated map is the pointwise product.
  have hinter (x y) : inclusionLp hs (eK (Φ (ComplexMethodSpace.ofInter θ x)
      (ComplexMethodSpace.ofInter θ y))) =ᵐ[volume] fun t ↦
        B (inclusionLp hs (eF (ComplexMethodSpace.ofInter θ x)) t)
          (inclusionLp hs (eG (ComplexMethodSpace.ofInter θ y)) t) := by
    rw [ComplexMethodSpace.bilin_ofInter_ofInter (Ioo_subset_Icc_self hθ)
      (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
      (norm_interFst_interBilin_le hp₀ hkp₀ hp₁ hkp₁ B)
      (norm_interSnd_interBilin_le hp₀ hkp₀ hp₁ hkp₁ B)]
    have hK := coeFn_inclusionLp_besselPotentialSpaceComplexMethodContinuousLinearEquiv_ofInter
      hp₀' ENNReal.coe_ne_top hp₁' ENNReal.coe_ne_top hθ hpp hs (Nat.cast_nonneg k) (T x y)
    have hF := coeFn_inclusionLp_besselPotentialSpaceComplexMethodContinuousLinearEquiv_ofInter
      hp₀' ENNReal.coe_ne_top hp₁' ENNReal.coe_ne_top hθ hpp hs (Nat.cast_nonneg k) x
    have hG := coeFn_inclusionLp_besselPotentialSpaceComplexMethodContinuousLinearEquiv_ofInter
      hp₀' ENNReal.coe_ne_top hp₁' ENNReal.coe_ne_top hθ hpp hs (Nat.cast_nonneg k) y
    rw [interFst_interBilin] at hK
    filter_upwards [hK, hF, hG, coeFn_inclusionLp_bilinOfFinrankLtL hp₀ hkp₀
      (B.bilinearRestrictScalars ℝ ℝ) _ _] with t h₁ h₂ h₃ h₄
    rw [h₁, h₄, h₂, h₃, ContinuousLinearMap.bilinearRestrictScalars_apply,
      ContinuousLinearMap.coe_restrictScalars']
  -- The pointwise product relation is closed, so it holds everywhere.
  have hall : ∀ ab : (besselPotentialSpace E F k p₀ (k + 1 : ℕ) p₁).ComplexMethodSpace θ ×
      (besselPotentialSpace E G k p₀ (k + 1 : ℕ) p₁).ComplexMethodSpace θ,
      inclusionLp hs (eK (Φ ab.1 ab.2)) =ᵐ[volume] fun t ↦
        B (inclusionLp hs (eF ab.1) t) (inclusionLp hs (eG ab.2) t) := by
    refine fun ab ↦ ((ComplexMethodSpace.denseRange_ofInter θ).prodMap
      (ComplexMethodSpace.denseRange_ofInter θ)).induction_on ab ?_ fun xy ↦ hinter xy.1 xy.2
    exact (isClosed_setOf_ae_eq_apply_apply _ _ _ B.continuous₂).preimage
      (((inclusionLp hs).continuous.comp (eF.continuous.comp continuous_fst)).prodMk
        (((inclusionLp hs).continuous.comp (eG.continuous.comp continuous_snd)).prodMk
          ((inclusionLp hs).continuous.comp (eK.continuous.comp Φ.continuous₂))))
  exact ⟨eK (Φ (eF.symm u) (eG.symm v)), by simpa using hall (eF.symm u, eG.symm v)⟩

end BesselPotentialSpace

namespace TemperedDistribution

open BesselPotentialSpace

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- **Products in Bessel-potential spaces of real order `s > n / p`.** Let `1 < p`, `s ≥ 1` and
`s p > n`, where `n` is the dimension of `E`. Let `B` be a complex bilinear map from
finite-dimensional complex inner product spaces `F` and `G` to a complex Hilbert space `K`. For
`Lᵖ` functions `u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)`, the function `x ↦ B (u x) (v x)` is an
`Lᵖ` function in `H^{s,p}(E, K)`. -/
theorem MemSobolev.exists_memSobolev_bilin_of_one_le (hp : 1 < p) (hs : 1 ≤ s)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) {u : Lp F p (volume : Measure E)}
    {v : Lp G p (volume : Measure E)} (hu : MemSobolev s p (u : 𝓢'(E, F)))
    (hv : MemSobolev s p (v : 𝓢'(E, G))) :
    ∃ w : Lp K p (volume : Measure E), (w =ᵐ[volume] fun x ↦ B (u x) (v x)) ∧
      MemSobolev s p (w : 𝓢'(E, K)) := by
  rcases (Nat.floor_le (zero_le_one.trans hs)).eq_or_lt with h | h
  · -- An integer order `s = ⌊s⌋`.
    rw [← h] at hu hv hsp ⊢
    simpa using hu.exists_memSobolev_bilin hp hsp (B.bilinearRestrictScalars ℝ ℝ) hv
  -- A fractional order `s = (1 - θ) k + θ (k + 1)` with `k = ⌊s⌋ ≥ 1` and `θ = s - k`.
  obtain ⟨k, hk, θ, hθ, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ ∃ θ ∈ Ioo (0 : ℝ) 1,
      s = (1 - θ) * k + θ * (k + 1 : ℕ) :=
    ⟨⌊s⌋₊, Nat.le_floor (by simpa using hs), s - ⌊s⌋₊,
      ⟨by linarith, by linarith [Nat.lt_floor_add_one s]⟩, by push_cast; ring⟩
  have hs₀ : 0 ≤ (1 - θ) * k + θ * (k + 1 : ℕ) := zero_le_one.trans hs
  obtain ⟨w, hw⟩ := exists_inclusionLp_ae_eq_bilin_of_mem_Ioo hk hθ hp
    (by convert hsp using 2; push_cast; ring) B hs₀ hu.toBesselPotentialSpace
    hv.toBesselPotentialSpace
  refine ⟨inclusionLp hs₀ w, ?_, memSobolev_inclusionLp hs₀ w⟩
  rwa [(inclusionLp_eq_iff hs₀).2 hu.toBesselPotentialSpace_toDistr.symm,
    (inclusionLp_eq_iff hs₀).2 hv.toBesselPotentialSpace_toDistr.symm] at hw

end TemperedDistribution

namespace BesselPotentialSpace

open TemperedDistribution

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The products of elements of `H^{s,p}(E, F)` and `H^{s,p}(E, G)` lie in `H^{s,p}(E, K)`, read
through their `Lᵖ` functions. -/
private theorem exists_inclusionLp_ae_eq_bilin_of_one_le (hp : 1 < p) (hs : 1 ≤ s)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F))
    (v : H^{s, p}(E, G)) :
    ∃ w : H^{s, p}(E, K), inclusionLp (zero_le_one.trans hs) w =ᵐ[volume]
      fun x ↦ B (inclusionLp (zero_le_one.trans hs) u x)
        (inclusionLp (zero_le_one.trans hs) v x) := by
  obtain ⟨w, hw, hwS⟩ := (memSobolev_inclusionLp (zero_le_one.trans hs) u)
    |>.exists_memSobolev_bilin_of_one_le hp hs hsp B
      (memSobolev_inclusionLp (zero_le_one.trans hs) v)
  refine ⟨hwS.toBesselPotentialSpace, ?_⟩
  rw [(inclusionLp_eq_iff (zero_le_one.trans hs)).2 hwS.toBesselPotentialSpace_toDistr.symm]
  exact hw

variable (s) in
/-- **Multiplication in Bessel-potential spaces of real order `s > n / p`.** Let `1 < p`,
`s ≥ 1` and `s p > n`, where `n` is the dimension of `E`. A complex bilinear map `B : F × G → K`,
with `F` and `G` finite-dimensional, acts on `H^{s,p}(E, F) × H^{s,p}(E, G)` by pointwise
application, `(u, v) ↦ (x ↦ B (u x) (v x))`, as a bounded complex bilinear map into
`H^{s,p}(E, K)`. It is characterized by
`BesselPotentialSpace.coeFn_inclusionLp_bilinOfOneLeOfFinrankLtL` and
`BesselPotentialSpace.eq_bilinOfOneLeOfFinrankLtL_iff`. -/
def bilinOfOneLeOfFinrankLtL (hp : 1 < p) (hs : 1 ≤ s) (hsp : (finrank ℝ E : ℝ) < s * p)
    (B : F →L[ℂ] G →L[ℂ] K) : H^{s, p}(E, F) →L[ℂ] H^{s, p}(E, G) →L[ℂ] H^{s, p}(E, K) :=
  ContinuousLinearMap.bilinOfAeEq B (inclusionLp (zero_le_one.trans hs))
    (inclusionLp (zero_le_one.trans hs)) (inclusionLp_injective (zero_le_one.trans hs))
    (exists_inclusionLp_ae_eq_bilin_of_one_le hp hs hsp B)

/-- The `Lᵖ` function of the product `bilinOfOneLeOfFinrankLtL s hp hs hsp B u v` is the pointwise
application of `B` to the `Lᵖ` functions of `u` and `v`. -/
theorem coeFn_inclusionLp_bilinOfOneLeOfFinrankLtL (hp : 1 < p) (hs : 1 ≤ s)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F))
    (v : H^{s, p}(E, G)) :
    inclusionLp (zero_le_one.trans hs) (bilinOfOneLeOfFinrankLtL s hp hs hsp B u v) =ᵐ[volume]
      fun x ↦ B (inclusionLp (zero_le_one.trans hs) u x) (inclusionLp (zero_le_one.trans hs) v x) :=
  ContinuousLinearMap.coeFn_bilinOfAeEq (hiZ := inclusionLp_injective _)
    (h := exists_inclusionLp_ae_eq_bilin_of_one_le hp hs hsp B) u v

/-- The product `bilinOfOneLeOfFinrankLtL s hp hs hsp B u v` is the unique element of
`H^{s,p}(E, K)` whose `Lᵖ` function is the pointwise application of `B` to those of `u` and
`v`. -/
theorem eq_bilinOfOneLeOfFinrankLtL_iff (hp : 1 < p) (hs : 1 ≤ s)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) {u : H^{s, p}(E, F)}
    {v : H^{s, p}(E, G)} {w : H^{s, p}(E, K)} :
    w = bilinOfOneLeOfFinrankLtL s hp hs hsp B u v ↔
      inclusionLp (zero_le_one.trans hs) w =ᵐ[volume]
        fun x ↦ B (inclusionLp (zero_le_one.trans hs) u x)
          (inclusionLp (zero_le_one.trans hs) v x) :=
  ContinuousLinearMap.eq_bilinOfAeEq_iff (hiZ := inclusionLp_injective _)
    (h := exists_inclusionLp_ae_eq_bilin_of_one_le hp hs hsp B)

/-- Exchanging the factors: the product of `v` and `u` for the flipped map `B.flip` is the product
of `u` and `v` for `B`. -/
theorem bilinOfOneLeOfFinrankLtL_flip (hp : 1 < p) (hs : 1 ≤ s)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F))
    (v : H^{s, p}(E, G)) :
    bilinOfOneLeOfFinrankLtL s hp hs hsp B.flip v u = bilinOfOneLeOfFinrankLtL s hp hs hsp B u v :=
  (eq_bilinOfOneLeOfFinrankLtL_iff hp hs hsp B).2 <| by
    simpa using coeFn_inclusionLp_bilinOfOneLeOfFinrankLtL hp hs hsp B.flip v u

/-- At an integer order `k`, the product `bilinOfOneLeOfFinrankLtL k hp hk hkp B` is the product
`bilinOfFinrankLtL k hp hkp` of the underlying real bilinear map. -/
theorem bilinOfOneLeOfFinrankLtL_natCast {k : ℕ} (hp : 1 < p) (hk : 1 ≤ (k : ℝ))
    (hkp : (finrank ℝ E : ℝ) < k * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{k, p}(E, F))
    (v : H^{k, p}(E, G)) :
    bilinOfOneLeOfFinrankLtL k hp hk hkp B u v =
      bilinOfFinrankLtL k hp hkp (B.bilinearRestrictScalars ℝ ℝ) u v :=
  ((eq_bilinOfOneLeOfFinrankLtL_iff hp hk hkp B).2 <| by
    simpa using coeFn_inclusionLp_bilinOfFinrankLtL hp hkp (B.bilinearRestrictScalars ℝ ℝ) u v).symm

/-- The products of two orders and exponents agree: if `u₀ ∈ H^{s₀,p₀}` and `u₁ ∈ H^{s₁,p₁}` are
the same tempered distribution, and so are `v₀` and `v₁`, then so are the products
`bilinOfOneLeOfFinrankLtL s₀ hp₀ hs₀ hsp₀ B u₀ v₀` and
`bilinOfOneLeOfFinrankLtL s₁ hp₁ hs₁ hsp₁ B u₁ v₁`. -/
theorem toDistr_bilinOfOneLeOfFinrankLtL_eq_toDistr_bilinOfOneLeOfFinrankLtL {s₀ s₁ : ℝ}
    {p₀ p₁ : ℝ≥0} [Fact (1 ≤ (p₀ : ℝ≥0∞))] [Fact (1 ≤ (p₁ : ℝ≥0∞))] (hp₀ : 1 < p₀) (hs₀ : 1 ≤ s₀)
    (hsp₀ : (finrank ℝ E : ℝ) < s₀ * p₀) (hp₁ : 1 < p₁) (hs₁ : 1 ≤ s₁)
    (hsp₁ : (finrank ℝ E : ℝ) < s₁ * p₁) (B : F →L[ℂ] G →L[ℂ] K) {u₀ : H^{s₀, p₀}(E, F)}
    {u₁ : H^{s₁, p₁}(E, F)} {v₀ : H^{s₀, p₀}(E, G)} {v₁ : H^{s₁, p₁}(E, G)}
    (hu : u₀.toDistr = u₁.toDistr) (hv : v₀.toDistr = v₁.toDistr) :
    (bilinOfOneLeOfFinrankLtL s₀ hp₀ hs₀ hsp₀ B u₀ v₀).toDistr =
      (bilinOfOneLeOfFinrankLtL s₁ hp₁ hs₁ hsp₁ B u₁ v₁).toDistr := by
  rw [toDistr_eq_toDistr_iff_inclusionLp_ae_eq (zero_le_one.trans hs₀)
    (zero_le_one.trans hs₁)] at hu hv ⊢
  filter_upwards [coeFn_inclusionLp_bilinOfOneLeOfFinrankLtL hp₀ hs₀ hsp₀ B u₀ v₀,
    coeFn_inclusionLp_bilinOfOneLeOfFinrankLtL hp₁ hs₁ hsp₁ B u₁ v₁, hu, hv] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

end BesselPotentialSpace
