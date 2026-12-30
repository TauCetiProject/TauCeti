/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Complex.CauchyRiemann.AreaMonotonicity
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.MeasureTheory.Integral.SublevelGrowth
import TauCeti.Analysis.RCLike.OperatorNorm

/-!
# The monotonicity lemma for pseudoholomorphic curves in a vector space

Let `J` be a locally Lipschitz almost complex structure on an open subset `W` of a
finite-dimensional real normed space `E`, and let `K ⊆ W` be compact. This file proves the
monotonicity lemma for `J`-holomorphic curves, the solutions `u` on an open set `U ⊆ ℂ`, with
coordinate `z = s + i t`, of the Cauchy–Riemann equation

`∂ₜu = J(u) ∂ₛu`.

There are constants `c > 0` and `r₀ > 0`, depending only on `J` and `K`, such that a curve through a
point `u z₀ ∈ K` which is proper over the ball of radius `r ≤ r₀` around that point, and is not
constant near `z₀`, satisfies `∫ ‖∂ₛu‖² ≥ c r²` over the preimage of the ball. The curve may be
critical at `z₀`, and nothing is assumed about it outside the preimage of the ball. This is the form
of the lemma in a coordinate chart; the version on a manifold is deduced from it.

* **Freezing the structure.** For a point `p` near `K`, a linear map `T` from `E` to a fixed
  complex Euclidean space with `T (J(p) v) = i T v` makes `T ∘ u` holomorphic up to an error of
  size `C ‖T u - T p‖ ‖∂ₛ(T u)‖`, because `J` is Lipschitz. The maps `T` can be chosen with bounds
  uniform in `p`, so `C` does not depend on `p`.
* **Immersed centres.** If `u z₁ = p` and `∂ₛu(z₁) ≠ 0`, the area bound for approximately
  holomorphic maps, `TauCeti.pi_mul_sq_le_exp_mul_setIntegral_norm_fderiv_sq`, gives the estimate
  around `p`.
* **General centres.** Points `z₁` with `∂ₛu(z₁) ≠ 0` accumulate at `z₀`, since `u` is not constant
  near `z₀`. The balls around `u z₁` contained in the given ball exhaust it as `z₁ → z₀`.

## Main results

* `TauCeti.exists_pos_forall_ofReal_mul_sq_le_setLIntegral_enorm_fderiv_sq`: the monotonicity lemma,
  uniformly over a compact set of centres.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Chapter 4 (the monotonicity lemma).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform complex frames.** Every linear complex structure `A` on `E` with `‖A‖ ≤ R` is
intertwined with multiplication by `i` by an injective real-linear map into a fixed complex
Euclidean space, with bounds depending only on `R`. The map is `v ↦ Λ v - i Λ (A v)`, for a linear
isomorphism `Λ` from `E` to a real Euclidean space. -/
private theorem exists_intertwining_bounds (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (R : ℝ) :
    ∃ m > 0, ∃ B > 0, ∀ A : E →L[ℝ] E, A ∘L A = -ContinuousLinearMap.id ℝ E → ‖A‖ ≤ R →
      ∃ T : E →L[ℝ] EuclideanSpace ℂ (Fin (Module.finrank ℝ E)),
        (∀ v, T (A v) = Complex.I • T v) ∧ ∀ v, m * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ B * ‖v‖ := by
  set Λ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  set Λ' : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := Λ.toContinuousLinearMap
  set e := complexEuclideanEquivRealProd (Fin (Module.finrank ℝ E))
  refine ⟨(‖Λ.symm.toContinuousLinearMap‖ + 1)⁻¹, by positivity,
    (‖Λ'‖ + 1) * (1 + |R|), by positivity, fun A hA hAR ↦
    ⟨e.symm.toContinuousLinearMap ∘L Λ'.prod (-(Λ' ∘L A)), fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · have hAv : A (A v) = -v := by simpa using congr($hA v)
    ext i
    simp only [e, hAv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, neg_apply,
      map_neg, neg_neg, ContinuousLinearEquiv.coe_coe, PiLp.smul_apply, PiLp.neg_apply,
      complexEuclideanEquivRealProd_symm_apply, smul_eq_mul, Complex.ofReal_neg]
    linear_combination ((Λ' (A v) i) : ℂ) * Complex.I_mul_I
  · have hsq : ‖(e.symm.toContinuousLinearMap ∘L Λ'.prod (-(Λ' ∘L A))) v‖ ^ 2 =
        ‖Λ' v‖ ^ 2 + ‖Λ' (A v)‖ ^ 2 := by
      simpa using norm_complexEuclideanEquivRealProd_symm_sq (Λ' v, -Λ' (A v))
    constructor
    · rw [inv_mul_le_iff₀ (by positivity)]
      calc ‖v‖ = ‖Λ.symm.toContinuousLinearMap (Λ' v)‖ := by simp [Λ']
        _ ≤ ‖Λ.symm.toContinuousLinearMap‖ * ‖Λ' v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by
          gcongr
          · linarith
          · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [hsq]; nlinarith)
    · have h1 : ‖Λ' v‖ ≤ (‖Λ'‖ + 1) * ‖v‖ := (Λ'.le_opNorm v).trans (by gcongr; linarith)
      have h2 : ‖Λ' (A v)‖ ≤ (‖Λ'‖ + 1) * (|R| * ‖v‖) := by
        refine (Λ'.le_opNorm _).trans ?_
        gcongr
        · linarith
        · exact (A.le_opNorm v).trans (by gcongr; exact hAR.trans (le_abs_self R))
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [hsq]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2,
        mul_nonneg (sq_nonneg ((‖Λ'‖ + 1) * ‖v‖)) (abs_nonneg R)]

omit [FiniteDimensional ℝ E] in
/-- Let `T` be bounded by `B` and intertwine `A` with multiplication by `i`. If `A'` is at distance
at most `ℓ` from `A`, then `T (A' a)` is `i T a` up to an error of size `B ℓ ‖a‖`. -/
private theorem norm_apply_add_I_smul_apply_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {A A' : E →L[ℝ] E} {T : E →L[ℝ] F} {B ℓ : ℝ} (hB : 0 ≤ B)
    (hT : ∀ v, T (A v) = Complex.I • T v) (hTb : ∀ v, ‖T v‖ ≤ B * ‖v‖) (hA : ‖A' - A‖ ≤ ℓ) (a : E) :
    ‖T a + Complex.I • T (A' a)‖ ≤ B * (ℓ * ‖a‖) := by
  have h : T a + Complex.I • T (A' a) = Complex.I • T ((A' - A) a) := by
    rw [sub_apply, map_sub, hT, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  rw [h, norm_smul, Complex.norm_I, one_mul]
  exact (hTb _).trans (by gcongr; exact ContinuousLinearMap.le_of_opNorm_le _ hA _)

omit [FiniteDimensional ℝ E] in
/-- The monotonicity estimate at an immersed point `z₀`, in terms of the bounds `m`, `B` of a map
`T` intertwining `J (u z₀)` with `i` and a Lipschitz constant `L` of `J` at `u z₀` along `u`: the
lower area bound for the approximately holomorphic map `T ∘ u`. -/
private theorem pi_mul_sq_le_exp_mul_setIntegral_of_fderiv_ne_zero {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {J : E → E →L[ℝ] E} {T : E →L[ℝ] F} {U : Set ℂ}
    {u : ℂ → E} {z₀ : ℂ} {m B L r ρ : ℝ} (hm : 0 < m) (hB : 0 < B) (hL : 0 ≤ L)
    (hT : ∀ v, T (J (u z₀) v) = Complex.I • T v) (hTb : ∀ v, m * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ B * ‖v‖)
    (hJL : ∀ z ∈ U, ‖J (u z) - J (u z₀)‖ ≤ L * ‖u z - u z₀‖) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hCR : ∀ z ∈ U, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1))
    (hz₀ : z₀ ∈ U) (hne : fderiv ℝ u z₀ 1 ≠ 0)
    (hK : ∀ t < r, IsCompact {z ∈ U | ‖u z - u z₀‖ ≤ t}) (hρ : ρ ∈ Ioo 0 r) :
    π * (m * ρ) ^ 2 ≤ Real.exp (4 * (B * L / m ^ 2) * (m * ρ)) *
      ∫ z in {z ∈ U | ‖T (u z) - T (u z₀)‖ < m * ρ}, ‖T (fderiv ℝ u z 1)‖ ^ 2 := by
  have hρ0 : 0 < ρ := hρ.1
  have hd {z : ℂ} (hz : z ∈ U) (v : ℂ) : fderiv ℝ (fun z ↦ T (u z)) z v = T (fderiv ℝ u z v) := by
    have h : HasFDerivAt (fun z ↦ T (u z)) (T ∘L fderiv ℝ u z) z := T.hasFDerivAt.comp z
      ((hu.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt
    rw [h.fderiv, ContinuousLinearMap.comp_apply]
  have hlow (z : ℂ) : m * ‖u z - u z₀‖ ≤ ‖T (u z) - T (u z₀)‖ := by
    rw [← map_sub]; exact (hTb _).1
  have hTu : ContinuousOn (fun z ↦ ‖T (u z) - T (u z₀)‖) U :=
    ((T.continuous.comp_continuousOn hu.continuousOn).sub continuousOn_const).norm
  refine (pi_mul_sq_le_exp_mul_setIntegral_norm_fderiv_sq (u := fun z ↦ T (u z))
    (C := B * L / m ^ 2) (r := m * r) hU
    (T.contDiff.comp_contDiffOn hu) (by positivity) (fun z hz ↦ ?_) hz₀ ?_ (fun t ht ↦ ?_)
    ⟨by positivity, by gcongr; exact hρ.2⟩).trans_eq ?_
  · -- `T ∘ u` is holomorphic up to an error proportional to the distance from `T (u z₀)`.
    rw [hd hz, hd hz, hCR z hz]
    calc ‖T (fderiv ℝ u z 1) + Complex.I • T (J (u z) (fderiv ℝ u z 1))‖
        ≤ B * (L * ‖u z - u z₀‖ * ‖fderiv ℝ u z 1‖) :=
          norm_apply_add_I_smul_apply_le hB.le hT (fun v ↦ (hTb v).2) (hJL z hz) _
      _ = B * L / m ^ 2 * (m * ‖u z - u z₀‖) * (m * ‖fderiv ℝ u z 1‖) := by field_simp
      _ ≤ _ := by gcongr; exacts [hlow z, (hTb _).1]
  · rw [hd hz₀]
    exact norm_pos_iff.1 ((mul_pos hm (norm_pos_iff.2 hne)).trans_le (hTb _).1)
  · exact isCompact_sep_le_of_forall_mem (hK (t / m) ((div_lt_iff₀ hm).2 (by linarith)))
      (sep_subset _ _) (hTu.mono (sep_subset _ _)) fun z hz hzt ↦
        ⟨hz, (le_div_iff₀' hm).2 ((hlow z).trans hzt)⟩
  · congr 1
    exact setIntegral_congr_fun (hTu.isOpen_inter_preimage hU isOpen_Iio).measurableSet
      fun z hz ↦ by simp only [hd hz.1]

omit [FiniteDimensional ℝ E] in
/-- The estimate `TauCeti.pi_mul_sq_le_exp_mul_setIntegral_of_fderiv_ne_zero` read on `E`, with a
constant that does not depend on the radius `ρ ≤ 1`. -/
private theorem ofReal_le_setLIntegral_of_fderiv_ne_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {J : E → E →L[ℝ] E} {T : E →L[ℝ] F} {U : Set ℂ} {u : ℂ → E} {z₀ : ℂ}
    {m B L r ρ : ℝ} (hm : 0 < m) (hB : 0 < B) (hL : 0 ≤ L)
    (hT : ∀ v, T (J (u z₀) v) = Complex.I • T v) (hTb : ∀ v, m * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ B * ‖v‖)
    (hJL : ∀ z ∈ U, ‖J (u z) - J (u z₀)‖ ≤ L * ‖u z - u z₀‖) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hCR : ∀ z ∈ U, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1))
    (hz₀ : z₀ ∈ U) (hne : fderiv ℝ u z₀ 1 ≠ 0)
    (hK : ∀ t < r, IsCompact {z ∈ U | ‖u z - u z₀‖ ≤ t}) (hρ : ρ ∈ Ioo 0 r) (hρ1 : ρ ≤ 1) :
    ENNReal.ofReal (π * m ^ 2 / (Real.exp (4 * (B * L / m)) * B ^ 2) * ρ ^ 2) ≤
      ∫⁻ z in {z ∈ U | ‖u z - u z₀‖ < ρ}, ‖fderiv ℝ u z 1‖ₑ ^ 2 := by
  have hρ0 : 0 < ρ := hρ.1
  have hdu : ContinuousOn (fun z ↦ fderiv ℝ u z 1) U :=
    (hu.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply continuousOn_const
  have hint : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) {z ∈ U | ‖u z - u z₀‖ < ρ} :=
    (((hdu.norm.pow 2).mono (sep_subset _ _)).integrableOn_compact (hK ρ hρ.2)).mono_set
      fun _ hz ↦ ⟨hz.1, hz.2.le⟩
  have hsub : {z ∈ U | ‖T (u z) - T (u z₀)‖ < m * ρ} ⊆ {z ∈ U | ‖u z - u z₀‖ < ρ} :=
    fun z hz ↦ ⟨hz.1, lt_of_mul_lt_mul_left
      ((by rw [← map_sub]; exact (hTb _).1 : _ ≤ ‖T (u z) - T (u z₀)‖).trans_lt hz.2) hm.le⟩
  have harea : ∫ z in {z ∈ U | ‖T (u z) - T (u z₀)‖ < m * ρ}, ‖T (fderiv ℝ u z 1)‖ ^ 2 ≤
      B ^ 2 * ∫ z in {z ∈ U | ‖u z - u z₀‖ < ρ}, ‖fderiv ℝ u z 1‖ ^ 2 := by
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hint.mono_set hsub).const_mul _) (Eventually.of_forall fun z ↦ ?_)).trans
      (setIntegral_mono_set (hint.const_mul _) (Eventually.of_forall fun _ ↦ by positivity)
        (ae_of_all _ hsub))
    simp only [← mul_pow]
    gcongr
    exact (hTb _).2
  have hexp : 4 * (B * L / m ^ 2) * (m * ρ) ≤ 4 * (B * L / m) := by
    calc 4 * (B * L / m ^ 2) * (m * ρ) = 4 * (B * L / m) * ρ := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hρ1
  calc ENNReal.ofReal (π * m ^ 2 / (Real.exp (4 * (B * L / m)) * B ^ 2) * ρ ^ 2)
      ≤ ENNReal.ofReal (∫ z in {z ∈ U | ‖u z - u z₀‖ < ρ}, ‖fderiv ℝ u z 1‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        calc π * m ^ 2 * ρ ^ 2 = π * (m * ρ) ^ 2 := by ring
          _ ≤ _ := pi_mul_sq_le_exp_mul_setIntegral_of_fderiv_ne_zero hm hB hL hT hTb hJL hU hu hCR
            hz₀ hne hK hρ
          _ ≤ Real.exp (4 * (B * L / m)) *
              (B ^ 2 * ∫ z in {z ∈ U | ‖u z - u z₀‖ < ρ}, ‖fderiv ℝ u z 1‖ ^ 2) := by gcongr
          _ = _ := by ring
    _ = _ := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [FiniteDimensional ℝ E] in
/-- A solution of the Cauchy–Riemann equation that is not locally constant at `z₀` is immersed at
points arbitrarily close to `z₀`. -/
private theorem frequently_fderiv_apply_one_ne_zero {J : E → E →L[ℝ] E} {U : Set ℂ} {u : ℂ → E}
    {z₀ : ℂ} (hU : IsOpen U) (hu : DifferentiableOn ℝ u U)
    (hCR : ∀ z ∈ U, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1)) (hz₀ : z₀ ∈ U)
    (hne : ¬ ∀ᶠ z in 𝓝 z₀, u z = u z₀) : ∃ᶠ z in 𝓝 z₀, fderiv ℝ u z 1 ≠ 0 := by
  refine fun h ↦ hne ?_
  simp only [not_not] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hU.mem_nhds hz₀))
  refine Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ, fun z hz ↦ ?_⟩
  exact isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball z₀ δ).isPreconnected
    (hu.mono fun w hw ↦ (hball w hw).2)
    (fun w hw ↦ (ContinuousLinearMap.eq_zero_iff_apply_one_eq_zero_of_apply_I_eq (K := ℂ)
      (hCR w (hball w hw).2)).2 (hball w hw).1) hz (mem_ball_self hδ)

/-- **The monotonicity lemma for pseudoholomorphic curves in a vector space.** Let `J` be a locally
Lipschitz almost complex structure on an open set `W` and `K ⊆ W` compact. There are `c > 0` and
`r₀ > 0` with the following property. Let `u` be a `C²` map on an open set `U ⊆ ℂ`, `z₀ ∈ U` a point
with `u z₀ ∈ K` near which `u` is not constant, and `0 < r ≤ r₀`. If `∂ₜu = J(u) ∂ₛu` over the open
ball of radius `r` around `u z₀`, and the sets `{z ∈ U | ‖u z - u z₀‖ ≤ t}`, `t < r`, are compact,
then the integral of `‖∂ₛu‖²` over the preimage of the ball is at least `c r²`. -/
theorem exists_pos_forall_ofReal_mul_sq_le_setLIntegral_enorm_fderiv_sq {J : E → E →L[ℝ] E}
    {W K : Set E} (hW : IsOpen W) (hJ : LocallyLipschitzOn W J)
    (hJJ : ∀ x ∈ W, J x ∘L J x = -ContinuousLinearMap.id ℝ E) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ c > 0, ∃ r₀ > 0, ∀ ⦃U : Set ℂ⦄ ⦃u : ℂ → E⦄ ⦃z₀ : ℂ⦄ ⦃r : ℝ⦄, IsOpen U →
      ContDiffOn ℝ 2 u U → z₀ ∈ U → u z₀ ∈ K → r ∈ Ioc 0 r₀ →
      (∀ z ∈ U, ‖u z - u z₀‖ < r → fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1)) →
      (∀ t < r, IsCompact {z ∈ U | ‖u z - u z₀‖ ≤ t}) → (¬ ∀ᶠ z in 𝓝 z₀, u z = u z₀) →
      ENNReal.ofReal (c * r ^ 2) ≤
        ∫⁻ z in {z ∈ U | ‖u z - u z₀‖ < r}, ‖fderiv ℝ u z 1‖ₑ ^ 2 := by
  -- The structure is bounded and Lipschitz on a compact neighbourhood `K'` of `K`.
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
  set K' := cthickening δ K
  have hK' : IsCompact K' := hK.cthickening
  obtain ⟨L, hL⟩ := (hJ.mono hδW).exists_lipschitzOnWith_of_compact hK'
  obtain ⟨R, hR⟩ := hK'.exists_bound_of_continuousOn (hJ.continuousOn.mono hδW)
  obtain ⟨m, hm, B, hB, hT⟩ := exists_intertwining_bounds E R
  set c := π * m ^ 2 / (Real.exp (4 * (B * L / m)) * B ^ 2)
  refine ⟨c, by positivity, min 1 δ, by positivity, ?_⟩
  intro U u z₀ r hU hu hz₀ hz₀K hr hCR hKc hne
  have hmem {x : E} (hx : ‖x - u z₀‖ < r) : x ∈ K' :=
    mem_cthickening_of_dist_le x (u z₀) δ K hz₀K
      (by rw [dist_eq_norm]; exact hx.le.trans (hr.2.trans (min_le_right _ _)))
  have hcu : ContinuousOn (fun z ↦ ‖u z - u z₀‖) U :=
    (hu.continuousOn.sub continuousOn_const).norm
  -- Restrict to the preimage of the ball.
  set V := {z ∈ U | ‖u z - u z₀‖ < r}
  have hV : IsOpen V := hcu.isOpen_inter_preimage hU isOpen_Iio
  have hVU : V ⊆ U := sep_subset _ _
  have hCRV : ∀ z ∈ V, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1) :=
    fun z hz ↦ hCR z hz.1 hz.2
  have hz₀V : z₀ ∈ V := ⟨hz₀, by simpa using hr.1⟩
  -- It suffices to bound the area below by `c ρ²` for every `ρ < r`.
  have hlim : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (c * ρ ^ 2)) (𝓝[<] r)
      (𝓝 (ENNReal.ofReal (c * r ^ 2))) :=
    ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun ρ : ℝ ↦ c * ρ ^ 2)).tendsto
      r).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr.1] with ρ hρ
  -- Move the centre to a nearby point `z₁` at which `u` is immersed.
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ V ∧ ‖u z - u z₀‖ < r - ρ :=
    (hV.eventually_mem hz₀V).and ((hcu.continuousAt (hU.mem_nhds hz₀)).eventually
      (gt_mem_nhds (by simpa using hρ.2)))
  obtain ⟨z₁, hne₁, hz₁V, hz₁ρ⟩ := ((frequently_fderiv_apply_one_ne_zero hV
    ((hu.mono hVU).differentiableOn two_ne_zero) hCRV hz₀V hne).and_eventually hnear).exists
  set s := ‖u z₁ - u z₀‖
  have htri (z : ℂ) : ‖u z - u z₀‖ ≤ ‖u z - u z₁‖ + s := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hcu₁ : ContinuousOn (fun z ↦ ‖u z - u z₁‖) U :=
    (hu.continuousOn.sub continuousOn_const).norm
  have hKc₁ : ∀ t < r - s, IsCompact {z ∈ V | ‖u z - u z₁‖ ≤ t} := fun t ht ↦ by
    have hts : t + s < r := by linarith
    exact isCompact_sep_le_of_forall_mem (hKc (t + s) hts) (fun z hz ↦ ⟨hz.1, hz.2.trans_lt hts⟩)
      (hcu₁.mono (sep_subset _ _)) fun z hz hzt ↦ ⟨hVU hz, (htri z).trans (by gcongr)⟩
  obtain ⟨T, hTJ, hTb⟩ := hT (J (u z₁)) (hJJ _ (hδW (hmem hz₁V.2))) (hR _ (hmem hz₁V.2))
  refine (ofReal_le_setLIntegral_of_fderiv_ne_zero (U := V) hm hB L.coe_nonneg hTJ hTb
    (fun z hz ↦ hL.norm_sub_le (hmem hz.2) (hmem hz₁V.2)) hV (hu.mono hVU)
    hCRV hz₁V hne₁ hKc₁ ⟨hρ.1, by linarith⟩
    (hρ.2.le.trans (hr.2.trans (min_le_left _ _)))).trans ?_
  exact lintegral_mono_set (sep_subset _ _)

end TauCeti
