/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Compactness
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
public import TauCeti.Analysis.Complex.RootsOfUnity.Descent
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Theorem
public import TauCeti.Analysis.Contour.Residue.SimplePole
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.ChangeScaling
public import TauCeti.Data.Matrix.DotProduct
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
/-!
# The all-cusp residue pairing obstruction
This file proves the residue obstruction for a vector-valued modular function and its dual.
* Opposite matrix-exponential gauges cancel, including nonzero nilpotent blocks.
* Two lower cutoffs give the explicit finite constant-coefficient range `p ≤ n ≤ -q`.
* The compact-surface residue theorem gives the all-cusp relation with effective cusp widths.
-/
public noncomputable section
open scoped Complex.UnitDisc ComplexConjugate Manifold Matrix MatrixGroups Real Topology
  UpperHalfPlane
open Complex Filter Matrix MulAction NormedSpace Set Topology UpperHalfPlane
namespace TauCeti.Terry
section Gauge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Pair a vector-valued function with its independently supplied contragredient dual. -/
public abbrev pairedScalar {Y : Type*} (F G : Y → ι → ℂ) (y : Y) : ℂ :=
  ∑ i, F y i * G y i
omit [DecidableEq ι] in
/-- The scalar pairing of two componentwise analytic vector functions is analytic. -/
theorem analyticAt_pairedScalar (F G : ℂ → ι → ℂ) (z : ℂ)
    (hF : ∀ i, AnalyticAt ℂ (fun w ↦ F w i) z)
    (hG : ∀ i, AnalyticAt ℂ (fun w ↦ G w i) z) :
    AnalyticAt ℂ (pairedScalar F G) z := by
  apply (Finset.analyticAt_sum Finset.univ fun i _ ↦ (hF i).mul (hG i)).congr
  exact Filter.Eventually.of_forall fun w ↦ by
    simp only [pairedScalar, Finset.sum_apply, Pi.mul_apply]
/-- Opposite transpose exponential gauges preserve the dot product without semisimplicity. -/
theorem dotProduct_exp_mulVec_exp_neg_transpose_mulVec (A : Matrix ι ι ℂ)
    (a b : ι → ℂ) :
    (exp A *ᵥ a) ⬝ᵥ (exp (-Aᵀ) *ᵥ b) = a ⬝ᵥ b := by
  have hunitT : IsUnit (exp Aᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp Aᵀ)
  have hcancel : (exp A)ᵀ * exp (-Aᵀ) = 1 := by
    rw [← Matrix.exp_transpose, Matrix.exp_neg, Matrix.mul_nonsing_inv _ hunitT]
  calc
    (exp A *ᵥ a) ⬝ᵥ (exp (-Aᵀ) *ᵥ b) =
        a ⬝ᵥ (((exp A)ᵀ * 1 * exp (-Aᵀ)) *ᵥ b) := by
      simpa only [Matrix.one_mulVec] using
        (Matrix.dotProduct_transpose_mul_mul_mulVec (exp A) 1 (exp (-Aᵀ)) a b).symm
    _ = a ⬝ᵥ b := by simp only [Matrix.mul_one, hcancel, Matrix.one_mulVec]
/-- Gauge cancellation with the scalar in a cusp exponential made explicit. -/
theorem dotProduct_cuspGauge_mulVec_dualCuspGauge_mulVec (A : Matrix ι ι ℂ)
    (z width : ℂ) (a b : ι → ℂ) :
    (exp ((2 * π * I * z / width) • A) *ᵥ a) ⬝ᵥ
        (exp (-((2 * π * I * z / width) • A)ᵀ) *ᵥ b) = a ⬝ᵥ b :=
  dotProduct_exp_mulVec_exp_neg_transpose_mulVec _ _ _
/-- Pointwise opposite cusp gauges cancel in the paired scalar function. -/
theorem pairedScalar_cuspGauge {Y : Type*} (A : Matrix ι ι ℂ) (z width : Y → ℂ)
    (a b : Y → ι → ℂ) (y : Y) :
    pairedScalar
        (fun x ↦ exp ((2 * π * I * z x / width x) • A) *ᵥ a x)
        (fun x ↦ exp (-((2 * π * I * z x / width x) • A)ᵀ) *ᵥ b x) y =
      pairedScalar a b y :=
  dotProduct_cuspGauge_mulVec_dualCuspGauge_mulVec A (z y) (width y) (a y) (b y)
/-- Opposite cusp gauges cancel before passing to the native cusp function, including for nonzero
nilpotent blocks; eventual equality at `im z → +∞` suffices near the puncture `q = 0`. -/
theorem cuspFunction_pairedScalar_eq_of_opposite_gauges (A : Matrix ι ι ℂ)
    (width : ℝ) (hwidth : 0 < width) (F G a b : ℂ → ι → ℂ)
    (hF : ∀ᶠ z in Filter.comap Complex.im atTop,
      F z = exp ((2 * π * I * z / (width : ℂ)) • A) *ᵥ
        a (Function.Periodic.qParam width z))
    (hG : ∀ᶠ z in Filter.comap Complex.im atTop,
      G z = exp (-((2 * π * I * z / (width : ℂ)) • A)ᵀ) *ᵥ
        b (Function.Periodic.qParam width z)) :
    Function.Periodic.cuspFunction width (pairedScalar F G) =ᶠ[𝓝[≠] 0]
      pairedScalar a b := by
  have hfg := (Function.Periodic.invQParam_tendsto hwidth).eventually (hF.and hG)
  filter_upwards [hfg, self_mem_nhdsWithin] with q hq hq0
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq0
  rw [Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
  change F (Function.Periodic.invQParam width q) ⬝ᵥ
      G (Function.Periodic.invQParam width q) = a q ⬝ᵥ b q
  rw [hq.1, hq.2]
  calc
    pairedScalar
        (fun z ↦ exp ((2 * π * I * z / (width : ℂ)) • A) *ᵥ
          a (Function.Periodic.qParam width z))
        (fun z ↦ exp (-((2 * π * I * z / (width : ℂ)) • A)ᵀ) *ᵥ
          b (Function.Periodic.qParam width z))
        (Function.Periodic.invQParam width q) =
        pairedScalar
          (fun z ↦ a (Function.Periodic.qParam width z))
          (fun z ↦ b (Function.Periodic.qParam width z))
          (Function.Periodic.invQParam width q) :=
      pairedScalar_cuspGauge A id (fun _ ↦ (width : ℂ))
        (fun z ↦ a (Function.Periodic.qParam width z))
        (fun z ↦ b (Function.Periodic.qParam width z)) _
    _ = pairedScalar a b q := by
      unfold pairedScalar
      change a (Function.Periodic.qParam width (Function.Periodic.invQParam width q)) ⬝ᵥ
        b (Function.Periodic.qParam width (Function.Periodic.invQParam width q)) = a q ⬝ᵥ b q
      rw [Function.Periodic.qParam_right_inv hwidth.ne' hq0]
/-- Rewrite a gauged cusp-chart coefficient into the ungauged residue pairing. -/
theorem cuspChartCoeff_eventuallyEq_of_opposite_gauges (A : Matrix ι ι ℂ)
    (width : ℝ) (hwidth : 0 < width) (F G a b : ℂ → ι → ℂ) (scale : ℂ)
    (hF : ∀ᶠ z in Filter.comap Complex.im atTop,
      F z = exp ((2 * π * I * z / (width : ℂ)) • A) *ᵥ
        a (Function.Periodic.qParam width z))
    (hG : ∀ᶠ z in Filter.comap Complex.im atTop,
      G z = exp (-((2 * π * I * z / (width : ℂ)) • A)ᵀ) *ᵥ
        b (Function.Periodic.qParam width z))
    {f : ℂ → ℂ}
    (hf : f =ᶠ[𝓝[≠] 0] fun q ↦
      scale * Function.Periodic.cuspFunction width (pairedScalar F G) q / q) :
    f =ᶠ[𝓝[≠] 0] fun q ↦ scale * pairedScalar a b q / q := by
  filter_upwards [hf,
    cuspFunction_pairedScalar_eq_of_opposite_gauges A width hwidth F G a b hF hG]
    with q hq hp
  rw [hq, hp]
end Gauge
section Coefficients
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The finite coefficient pairing selected by lower cutoffs `p` and `q`. -/
public noncomputable abbrev finiteCoefficientPairing (p q : ℤ) (a b : ℤ → ι → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc p (-q), a n ⬝ᵥ b (-n)
omit [DecidableEq ι] in
theorem finiteCoefficientPairing_eq_sum (p q : ℤ) (a b : ℤ → ι → ℂ) :
    finiteCoefficientPairing p q a b = ∑ n ∈ Finset.Icc p (-q), a n ⬝ᵥ b (-n) :=
  by rw [finiteCoefficientPairing]
omit [DecidableEq ι] in
/-- Terms outside the explicit finite interval vanish under the two lower-cutoff conditions. -/
theorem dotProduct_coeff_eq_zero_of_notMem_Icc
    {p q n : ℤ} {a b : ℤ → ι → ℂ}
    (ha : ∀ m < p, a m = 0) (hb : ∀ m < q, b m = 0)
    (hn : n ∉ Finset.Icc p (-q)) : a n ⬝ᵥ b (-n) = 0 := by
  rw [Finset.mem_Icc, not_and_or] at hn
  rcases hn with hn | hn
  · rw [ha n (not_le.mp hn), zero_dotProduct]
  · have hneg : -n < q := by omega
    rw [hb (-n) hneg, dotProduct_zero]
omit [DecidableEq ι] in
/-- On a finite carrier containing the cutoff interval, convolution equals the finite pairing. -/
theorem sum_dotProduct_coeff_eq_finiteCoefficientPairing (p q : ℤ)
    (a b : ℤ → ι → ℂ) (ha : ∀ n < p, a n = 0) (hb : ∀ n < q, b n = 0)
    (s : Finset ℤ) (hs : Finset.Icc p (-q) ⊆ s) :
    (∑ n ∈ s, a n ⬝ᵥ b (-n)) = finiteCoefficientPairing p q a b := by
  rw [finiteCoefficientPairing]; symm; apply Finset.sum_subset hs
  intro n _hns hn
  exact dotProduct_coeff_eq_zero_of_notMem_Icc ha hb hn
/-- Simultaneous coefficient and contragredient frame changes preserve the pairing. -/
theorem dotProduct_mulVec_invTranspose_mulVec (P : Matrix ι ι ℂ) (hP : IsUnit P.det)
    (a b : ι → ℂ) :
    (P *ᵥ a) ⬝ᵥ ((P⁻¹)ᵀ *ᵥ b) = a ⬝ᵥ b := by
  calc
    (P *ᵥ a) ⬝ᵥ ((P⁻¹)ᵀ *ᵥ b) =
        a ⬝ᵥ ((Pᵀ * 1 * (P⁻¹)ᵀ) *ᵥ b) := by
      simpa only [Matrix.one_mulVec] using
        (Matrix.dotProduct_transpose_mul_mul_mulVec P 1 (P⁻¹)ᵀ a b).symm
    _ = a ⬝ᵥ b := by
      rw [Matrix.mul_one, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul P hP,
        Matrix.transpose_one, Matrix.one_mulVec]
/-- Pairing weights `k` and `2 - k` through contragredient data produces scalar weight `2`. -/
theorem dotProduct_weight_contragredient (P : Matrix ι ι ℂ) (hP : IsUnit P.det)
    (j : ℂ) (k : ℤ) (a b : ι → ℂ) :
    ((j ^ k) • (P *ᵥ a)) ⬝ᵥ ((j ^ (2 - k)) • ((P⁻¹)ᵀ *ᵥ b)) =
      j ^ (2 : ℤ) * (a ⬝ᵥ b) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_mulVec_invTranspose_mulVec P hP]
  by_cases hj : j = 0
  · subst j
    by_cases hk : k = 0
    · subst k; norm_num
    · rw [show (0 : ℂ) ^ k = 0 from zero_zpow k hk]; norm_num
  calc
    j ^ k * (j ^ (2 - k) * (a ⬝ᵥ b)) =
        (j ^ k * j ^ (2 - k)) * (a ⬝ᵥ b) := by ring
    _ = j ^ (k + (2 - k)) * (a ⬝ᵥ b) := by rw [← zpow_add₀ hj]
    _ = j ^ (2 : ℤ) * (a ⬝ᵥ b) := by congr 2; omega
/-- Contragredient vector functions of weights `k` and `2-k` pair to scalar weight `2`. -/
theorem pairedScalar_transform_weight_two {Y : Type*} (F G : Y → ι → ℂ) (y y' : Y)
    (P : Matrix ι ι ℂ) (hP : IsUnit P.det) (j : ℂ) (k : ℤ)
    (hF : F y' = (j ^ k) • (P *ᵥ F y))
    (hG : G y' = (j ^ (2 - k)) • ((P⁻¹)ᵀ *ᵥ G y)) :
    pairedScalar F G y' = j ^ (2 : ℤ) * pairedScalar F G y := by
  rw [pairedScalar, pairedScalar, hF, hG]
  exact dotProduct_weight_contragredient P hP j k (F y) (G y)
/-- Over `SL₂(ℤ)`, opposite representations make the pairing transform by `(cτ+d)²`. -/
theorem pairedScalar_transform_weight_two_SL
    {Γ : Subgroup SL(2, ℤ)} (F G : ℍ → ι → ℂ) (ρ : Γ → Matrix ι ι ℂ)
    (hρ : ∀ γ, IsUnit (ρ γ).det) (k : ℤ) (γ : Γ) (τ : ℍ)
    (hF : F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) •
        (ρ γ *ᵥ F τ))
    (hG : G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 - k)) •
        (((ρ γ)⁻¹)ᵀ *ᵥ G τ)) :
    pairedScalar F G (γ • τ) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 : ℤ) *
        pairedScalar F G τ := by
  exact pairedScalar_transform_weight_two F G τ (γ • τ) (ρ γ) (hρ γ) _ k hF hG
/-- The Möbius derivative cancels weight two, descending `h(τ) dτ` through effective `PSL₂(ℝ)`. -/
theorem pairedScalar_mul_smulDeriv_SL
    {Γ : Subgroup SL(2, ℤ)} (F G : ℍ → ι → ℂ) (ρ : Γ → Matrix ι ι ℂ)
    (hρ : ∀ γ, IsUnit (ρ γ).det) (k : ℤ) (γ : Γ) (τ : ℍ)
    (hF : F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) •
        (ρ γ *ᵥ F τ))
    (hG : G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 - k)) •
        (((ρ γ)⁻¹)ᵀ *ᵥ G τ)) :
    pairedScalar F G (γ • τ) *
      Matrix.ProjectiveSpecialLinearGroup.smulDeriv (sl2zToPSL2R γ) τ =
        pairedScalar F G τ := by
  rw [pairedScalar_transform_weight_two_SL F G ρ hρ k γ τ hF hG,
    sl2zToPSL2R_apply, Matrix.SpecialLinearGroup.smulDeriv_coe]
  simp only [zpow_ofNat]
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (denom_ne_zero _ τ)
  calc
    (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2 *
        pairedScalar F G τ) *
        (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2)⁻¹ =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2 *
        (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2)⁻¹) *
          pairedScalar F G τ := by ring
    _ = pairedScalar F G τ := by rw [mul_inv_cancel₀ hd, one_mul]
/-- The covector identity descends from `Γ ≤ SL₂(ℤ)` to its effective image in `PSL₂(ℝ)`;
an image element is lifted only to apply the original transformation laws. -/
theorem pairedScalar_mul_smulDeriv_effectiveImage
    {Γ : Subgroup SL(2, ℤ)} (F G : ℍ → ι → ℂ) (ρ : Γ → Matrix ι ι ℂ)
    (hρ : ∀ γ, IsUnit (ρ γ).det) (k : ℤ)
    (hF : ∀ (γ : Γ) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) •
        (ρ γ *ᵥ F τ))
    (hG : ∀ (γ : Γ) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 - k)) •
        (((ρ γ)⁻¹)ᵀ *ᵥ G τ))
    (q : Γ.map sl2zToPSL2R) (τ : ℍ) :
    pairedScalar F G (q • τ) *
      Matrix.ProjectiveSpecialLinearGroup.smulDeriv (q : PSL(2, ℝ)) τ =
        pairedScalar F G τ := by
  obtain ⟨γ, hγ, hmap⟩ := Subgroup.mem_map.mp q.property
  let γΓ : Γ := ⟨γ, hγ⟩
  change pairedScalar F G ((q : PSL(2, ℝ)) • τ) *
      Matrix.ProjectiveSpecialLinearGroup.smulDeriv (q : PSL(2, ℝ)) τ = _
  rw [← hmap, UpperHalfPlane.sl2zToPSL2R_smul]
  simpa only [γΓ, Subgroup.smul_def] using
    pairedScalar_mul_smulDeriv_SL F G ρ hρ k γΓ τ (hF γΓ τ) (hG γΓ τ)
/-- The entire finite cutoff pairing is invariant under an invertible coordinate change. -/
theorem finiteCoefficientPairing_mulVec_invTranspose_mulVec (p q : ℤ)
    (P : Matrix ι ι ℂ) (hP : IsUnit P.det) (a b : ℤ → ι → ℂ) :
    finiteCoefficientPairing p q (fun n ↦ P *ᵥ a n) (fun n ↦ (P⁻¹)ᵀ *ᵥ b n) =
      finiteCoefficientPairing p q a b := by
  simp only [finiteCoefficientPairing, dotProduct_mulVec_invTranspose_mulVec P hP]
end Coefficients
section Descent
open RiemannSurface
/-- The inverse disc coordinate is differentiable near `0`; its rational extension has a pole. -/
theorem eventually_differentiableAt_discCoordinateInv (z : ℍ) :
    ∀ᶠ u in 𝓝[≠] 0, DifferentiableAt ℂ
      (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with u hu
  rw [mem_ball_zero_iff] at hu
  apply (UpperHalfPlane.hasDerivAt_discCoordinateHomeomorph_symm z ?_).differentiableAt
  intro h
  subst u
  simp at hu
/-- Roots of unity preserve the neighbourhood where the inverse disc coordinate is smooth. -/
theorem eventually_differentiableAt_discCoordinateInv_rotation
    (z : ℍ) (m : ℕ) [NeZero m] :
    ∀ᶠ u in 𝓝[≠] 0, ∀ ζ : rootsOfUnity m ℂ, DifferentiableAt ℂ
      (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) ((ζ.val : ℂ) * u) := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with u hu ζ
  rw [mem_ball_zero_iff] at hu
  apply (UpperHalfPlane.hasDerivAt_discCoordinateHomeomorph_symm z ?_).differentiableAt
  intro h
  have hnorm := congrArg norm h
  rw [norm_mul, Complex.norm_eq_one_of_mem_rootsOfUnity ζ.property, one_mul, norm_one] at hnorm
  exact (ne_of_lt hu) hnorm
/-- The inverse disc coordinate conjugates stabilizer rotation to the native Möbius action. -/
theorem eventuallyEq_discCoordinateInv_rotation_smul
    {Γ : Subgroup PSL(2, ℝ)} (z : ℍ) [Finite (stabilizer Γ z)] :
    ∀ᶠ u in 𝓝[≠] 0, ∀ q : stabilizer Γ z,
      (fun v ↦ ((z : ℂ) - conj (z : ℂ) *
        (Subgroup.stabilizerRotationEquiv Γ z q).val * v) /
          (1 - (Subgroup.stabilizerRotationEquiv Γ z q).val * v)) =ᶠ[𝓝 u]
        fun v ↦ ((q • UpperHalfPlane.ofComplex
          (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)) : ℍ) : ℂ) := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with u hu q
  filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
  rw [mem_ball_zero_iff] at hv
  let ζ : rootsOfUnity (Nat.card (stabilizer Γ z)) ℂ :=
    Subgroup.stabilizerRotationEquiv Γ z q
  have hζnorm : ‖(ζ.val : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity ζ.property
  have hrot : ‖(ζ.val : ℂ) * v‖ < 1 := by
    rw [norm_mul, hζnorm, one_mul]
    exact hv
  let w : 𝔻 := ⟨v, (Subsemigroup.mem_unitBall ℂ).2 hv⟩
  let wrot : 𝔻 := ⟨ζ.val * v, (Subsemigroup.mem_unitBall ℂ).2 hrot⟩
  let τ : ℍ := (UpperHalfPlane.discCoordinateHomeomorph z).symm w
  let τrot : ℍ := (UpperHalfPlane.discCoordinateHomeomorph z).symm wrot
  have hτ : (τ : ℂ) = ((z : ℂ) - conj (z : ℂ) * v) / (1 - v) := by
    exact UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply z w
  have hτrot : (τrot : ℂ) =
      ((z : ℂ) - conj (z : ℂ) * (ζ.val * v)) / (1 - ζ.val * v) := by
    exact UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply z wrot
  have heq : τrot = q • τ := by
    apply UpperHalfPlane.discCoordinate_injective z
    calc
      UpperHalfPlane.discCoordinate z τrot = (wrot : ℂ) := by
        exact UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm z wrot
      _ = (ζ.val : ℂ) * v := rfl
      _ = Subgroup.stabilizerRotation Γ z q • UpperHalfPlane.discCoordinate z τ := by
        rw [show UpperHalfPlane.discCoordinate z τ = (w : ℂ) by
          exact UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm z w]
        change (ζ.val : ℂ) * v =
          (Subgroup.stabilizerRotation Γ z q).val * v
        dsimp only [ζ]
        rw [Subgroup.coe_stabilizerRotationEquiv]
      _ = UpperHalfPlane.discCoordinate z (q • τ) :=
        (Subgroup.discCoordinate_smul_eq_rotation_smul Γ z q τ).symm
  calc
    ((z : ℂ) - conj (z : ℂ) * (Subgroup.stabilizerRotationEquiv Γ z q).val * v) /
        (1 - (Subgroup.stabilizerRotationEquiv Γ z q).val * v) =
        ((z : ℂ) - conj (z : ℂ) * (ζ.val * v)) / (1 - ζ.val * v) := by
          simp only [ζ]
          ring
    _ = (τrot : ℂ) := hτrot.symm
    _ = ((q • τ : ℍ) : ℂ) := congrArg ((↑·) : ℍ → ℂ) heq
    _ = ((q • UpperHalfPlane.ofComplex
        (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)) : ℍ) : ℂ) := by
      rw [← hτ, UpperHalfPlane.ofComplex_apply]
/-- The native Möbius action is differentiable along the inverse disc coordinate near `0`. -/
theorem eventually_differentiableAt_smul_discCoordinateInv
    {Γ : Subgroup PSL(2, ℝ)} (z : ℍ) :
    ∀ᶠ u in 𝓝[≠] 0, ∀ q : stabilizer Γ z, DifferentiableAt ℂ
      (fun w : ℂ ↦ ((q • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
        (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)) := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with u hu q
  rw [mem_ball_zero_iff] at hu
  let w : 𝔻 := ⟨u, (Subsemigroup.mem_unitBall ℂ).2 hu⟩
  let τ : ℍ := (UpperHalfPlane.discCoordinateHomeomorph z).symm w
  have hτ : (τ : ℂ) = ((z : ℂ) - conj (z : ℂ) * u) / (1 - u) := by
    calc
      (τ : ℂ) = ((z : ℂ) - conj (z : ℂ) * (w : ℂ)) / (1 - (w : ℂ)) :=
        UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply z w
      _ = ((z : ℂ) - conj (z : ℂ) * u) / (1 - u) := rfl
  rw [← hτ]
  exact (Matrix.ProjectiveSpecialLinearGroup.hasStrictDerivAt_coe_smul
    (q : PSL(2, ℝ)) τ).hasDerivAt.differentiableAt
/-- Pullback through a coordinate conjugating multiplication by `ζ` gives the cyclic covector law
and the derivative supplies the extra factor `ζ` needed for elliptic descent. -/
theorem cyclicCovectorLaw_of_conjugacy (h ψ T : ℂ → ℂ) (u ζ : ℂ)
    (hψu : DifferentiableAt ℂ ψ u)
    (hψrot : DifferentiableAt ℂ ψ (ζ * u))
    (hT : DifferentiableAt ℂ T (ψ u))
    (hconj : (fun v ↦ ψ (ζ * v)) =ᶠ[𝓝 u] fun v ↦ T (ψ v))
    (hcov : h (T (ψ u)) * deriv T (ψ u) = h (ψ u)) :
    ζ * (h (ψ (ζ * u)) * deriv ψ (ζ * u)) = h (ψ u) * deriv ψ u := by
  have hleft : HasDerivAt (fun v ↦ ψ (ζ * v)) (deriv ψ (ζ * u) * ζ) u := by
    have hζ : HasDerivAt (fun v : ℂ ↦ ζ * v) ζ u := by
      exact hasDerivAt_const_mul ζ
    exact hψrot.hasDerivAt.comp u hζ
  have hright : HasDerivAt (fun v ↦ T (ψ v))
      (deriv T (ψ u) * deriv ψ u) u :=
    hT.hasDerivAt.comp u hψu.hasDerivAt
  have hderiv : deriv ψ (ζ * u) * ζ = deriv T (ψ u) * deriv ψ u := by
    calc
      deriv ψ (ζ * u) * ζ = deriv (fun v ↦ ψ (ζ * v)) u := hleft.deriv.symm
      _ = deriv (fun v ↦ T (ψ v)) u := hconj.deriv_eq
      _ = deriv T (ψ u) * deriv ψ u := hright.deriv
  have hconj_at : ψ (ζ * u) = T (ψ u) := hconj.self_of_nhds
  rw [hconj_at]
  calc
    ζ * (h (T (ψ u)) * deriv ψ (ζ * u)) =
        h (T (ψ u)) * (deriv ψ (ζ * u) * ζ) := by ring
    _ = (h (T (ψ u)) * deriv T (ψ u)) * deriv ψ u := by rw [hderiv]; ring
    _ = h (ψ u) * deriv ψ u := by rw [hcov]
/-- Local analytic descent of a covector through `u ↦ u ^ m`: rotation invariance descends
`u * g u`, whose vanishing linear factor is removed to obtain the descended coefficient. -/
theorem exists_analyticAt_descendedCovector (m : ℕ) [NeZero m] (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0)
    (hcov : ∀ᶠ u in 𝓝[≠] 0, ∀ ζ : rootsOfUnity m ℂ,
      ζ.val * g (ζ • u) = g u) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ u in 𝓝[≠] 0,
      G (u ^ m) * (m : ℂ) * u ^ (m - 1) = g u := by
  let f : ℂ → ℂ := fun u ↦ u * g u
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.mul hg
  have hfinv : ∀ᶠ u in 𝓝[≠] 0, ∀ ζ : rootsOfUnity m ℂ, f (ζ • u) = f u := by
    filter_upwards [hcov] with u hu ζ
    change (ζ • u) * g (ζ • u) = u * g u
    rw [rootsOfUnity.smul_eq_mul]
    calc
      ζ.val * u * g (ζ • u) = u * (ζ.val * g (ζ • u)) := by ring
      _ = u * g u := by rw [hu ζ]
  let H : ℂ → ℂ := descendPow m f
  have hH : AnalyticAt ℂ H 0 := analyticAt_descendPow hf hfinv
  have hH0 : H 0 = 0 := by
    calc
      H 0 = H ((0 : ℂ) ^ m) := by rw [zero_pow (NeZero.ne m)]
      _ = f 0 := descendPow_pow (by intro ζ; simp [f])
      _ = 0 := by simp [f]
  obtain ⟨L, hL, hfactor⟩ := hH.exists_eq_sum_add_pow_mul 1
  have hfactor' : ∀ w, H w = w * L w := by
    intro w
    simpa [hH0] using hfactor w
  refine ⟨fun w ↦ (m : ℂ)⁻¹ * L w, analyticAt_const.mul hL, ?_⟩
  filter_upwards [hfinv, self_mem_nhdsWithin] with u hu hune
  simp only [mem_compl_iff, mem_singleton_iff] at hune
  have hpull : H (u ^ m) = f u := by
    exact descendPow_pow (hu)
  have hm : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
  have hcancel : u ^ (m - 1) * L (u ^ m) = g u := by
    apply mul_left_cancel₀ hune
    change u * (u ^ (m - 1) * L (u ^ m)) = f u
    rw [← hpull, hfactor']
    calc
      u * (u ^ (m - 1) * L (u ^ m)) = (u * u ^ (m - 1)) * L (u ^ m) :=
        (mul_assoc _ _ _).symm
      _ = u ^ (m - 1 + 1) * L (u ^ m) := by rw [pow_succ']
      _ = u ^ m * L (u ^ m) := by rw [hm]
  calc
    ((m : ℂ)⁻¹ * L (u ^ m)) * (m : ℂ) * u ^ (m - 1) =
        ((m : ℂ)⁻¹ * (m : ℂ)) * (L (u ^ m) * u ^ (m - 1)) := by ring
    _ = u ^ (m - 1) * L (u ^ m) := by
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)), one_mul, mul_comm]
    _ = g u := hcancel
/-- A coefficient obtained by cyclic covector descent is unique on the punctured pulled-back
germ.  Consequently independent local choices cannot disagree after pullback to the disc. -/
theorem descendedCovector_unique_on_punctured (m : ℕ) [NeZero m]
    (G₁ G₂ g : ℂ → ℂ)
    (h₁ : ∀ᶠ u in 𝓝[≠] 0, G₁ (u ^ m) * (m : ℂ) * u ^ (m - 1) = g u)
    (h₂ : ∀ᶠ u in 𝓝[≠] 0, G₂ (u ^ m) * (m : ℂ) * u ^ (m - 1) = g u) :
    ∀ᶠ u in 𝓝[≠] 0, G₁ (u ^ m) = G₂ (u ^ m) := by
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with u hu₁ hu₂ hu
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu
  apply mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m))
    (pow_ne_zero (m - 1) hu))
  simpa only [mul_assoc] using hu₁.trans hu₂.symm
/-- Analytic cyclic descents with the same pulled-back covector agree as germs, including at the
branch point.  The isolated-zero dichotomy rules out disagreement on the target punctured germ,
since the power map carries the source punctured germ into it. -/
theorem descendedCovector_unique (m : ℕ) [NeZero m] (G₁ G₂ g : ℂ → ℂ)
    (hG₁ : AnalyticAt ℂ G₁ 0) (hG₂ : AnalyticAt ℂ G₂ 0)
    (h₁ : ∀ᶠ u in 𝓝[≠] 0, G₁ (u ^ m) * (m : ℂ) * u ^ (m - 1) = g u)
    (h₂ : ∀ᶠ u in 𝓝[≠] 0, G₂ (u ^ m) * (m : ℂ) * u ^ (m - 1) = g u) :
    G₁ =ᶠ[𝓝 0] G₂ := by
  rcases hG₁.eventually_eq_or_eventually_ne hG₂ with heq | hne
  · exact heq
  have hpow : Tendsto (fun u : ℂ ↦ u ^ m) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : ContinuousAt (fun u : ℂ ↦ u ^ m) 0 := continuousAt_id.pow m
      have hs : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 := inf_le_left
      simpa [zero_pow (NeZero.ne m)] using hc.tendsto.mono_left hs
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, pow_ne_zero_iff (NeZero.ne m)] using hu
  have heq' : ∀ᶠ u in 𝓝[≠] 0, G₁ (u ^ m) = G₂ (u ^ m) :=
    descendedCovector_unique_on_punctured m G₁ G₂ g h₁ h₂
  have hne' : ∀ᶠ u in 𝓝[≠] 0, G₁ (u ^ m) ≠ G₂ (u ^ m) := hpow.eventually hne
  rcases (heq'.and hne').exists with ⟨u, heq, hne⟩
  exact (hne heq).elim
/-- The cyclic descent theorem in the native elliptic chart of a Fuchsian quotient.  The native
equivalence from the point stabilizer to the roots of unity turns covariance under every actual
stabilizer element into the rotation hypothesis of `exists_analyticAt_descendedCovector`. -/
theorem exists_analyticAt_descendedCovector_of_stabilizer
    {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} [Finite (stabilizer Γ z)] (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0)
    (hcov : ∀ᶠ u in 𝓝[≠] 0, ∀ q : stabilizer Γ z,
      (Subgroup.stabilizerRotationEquiv Γ z q).val *
          g (Subgroup.stabilizerRotationEquiv Γ z q • u) = g u) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ u in 𝓝[≠] 0,
      G (u ^ Nat.card (stabilizer Γ z)) * (Nat.card (stabilizer Γ z) : ℂ) *
        u ^ (Nat.card (stabilizer Γ z) - 1) = g u := by
  let m := Nat.card (stabilizer Γ z)
  let e := Subgroup.stabilizerRotationEquiv Γ z
  have : NeZero m := ⟨Nat.card_pos.ne'⟩
  apply exists_analyticAt_descendedCovector m g hg
  filter_upwards [hcov] with u hu ζ
  let q : stabilizer Γ z := e.symm ζ
  simpa [m, e, q] using hu q
/-- Elliptic descent directly from an original covector transformation law in a local coordinate.
Unlike `exists_analyticAt_descendedCovector_of_stabilizer`, this theorem does not ask callers to
prove the cyclic covariance of the pulled-back coefficient separately: it derives that law from
the coordinate conjugacy by the chain rule. -/
theorem exists_analyticAt_descendedCovector_of_stabilizer_conjugacy
    {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} [Finite (stabilizer Γ z)]
    (h ψ : ℂ → ℂ) (T : stabilizer Γ z → ℂ → ℂ)
    (hg : AnalyticAt ℂ (fun u ↦ h (ψ u) * deriv ψ u) 0)
    (hψ : ∀ᶠ u in 𝓝[≠] 0, DifferentiableAt ℂ ψ u)
    (hψrot : ∀ᶠ u in 𝓝[≠] 0, ∀ q,
      DifferentiableAt ℂ ψ
        ((Subgroup.stabilizerRotationEquiv Γ z q).val * u))
    (hT : ∀ᶠ u in 𝓝[≠] 0, ∀ q, DifferentiableAt ℂ (T q) (ψ u))
    (hconj : ∀ᶠ u in 𝓝[≠] 0, ∀ q,
      (fun v ↦ ψ ((Subgroup.stabilizerRotationEquiv Γ z q).val * v)) =ᶠ[𝓝 u]
        fun v ↦ T q (ψ v))
    (hcov : ∀ᶠ u in 𝓝[≠] 0, ∀ q,
      h (T q (ψ u)) * deriv (T q) (ψ u) = h (ψ u)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ u in 𝓝[≠] 0,
      G (u ^ Nat.card (stabilizer Γ z)) * (Nat.card (stabilizer Γ z) : ℂ) *
        u ^ (Nat.card (stabilizer Γ z) - 1) = h (ψ u) * deriv ψ u := by
  apply exists_analyticAt_descendedCovector_of_stabilizer
    (fun u ↦ h (ψ u) * deriv ψ u) hg
  filter_upwards [hψ, hψrot, hT, hconj, hcov] with u huψ huψrot huT huconj hucov q
  simpa only [rootsOfUnity.smul_eq_mul] using
    cyclicCovectorLaw_of_conjugacy h ψ (T q) u
      (Subgroup.stabilizerRotationEquiv Γ z q).val
      huψ (huψrot q) (huT q) (huconj q) (hucov q)
/-- Elliptic descent in the native inverse disc coordinate.  The two local differentiability
obligations for the rational inverse chart are discharged internally, including after every
stabilizer rotation. -/
theorem exists_analyticAt_descendedCovector_discCoordinateInv
    {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} [Finite (stabilizer Γ z)]
    (h : ℂ → ℂ) (T : stabilizer Γ z → ℂ → ℂ)
    (hg : AnalyticAt ℂ (fun u ↦
      h (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)) *
        deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u) 0)
    (hT : ∀ᶠ u in 𝓝[≠] 0, ∀ q, DifferentiableAt ℂ (T q)
      (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)))
    (hconj : ∀ᶠ u in 𝓝[≠] 0, ∀ q,
      (fun v ↦ ((z : ℂ) - conj (z : ℂ) *
        ((Subgroup.stabilizerRotationEquiv Γ z q).val * v)) /
          (1 - (Subgroup.stabilizerRotationEquiv Γ z q).val * v)) =ᶠ[𝓝 u]
        fun v ↦ T q (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)))
    (hcov : ∀ᶠ u in 𝓝[≠] 0, ∀ q,
      h (T q (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) *
          deriv (T q) (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)) =
        h (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ u in 𝓝[≠] 0,
      G (u ^ Nat.card (stabilizer Γ z)) * (Nat.card (stabilizer Γ z) : ℂ) *
        u ^ (Nat.card (stabilizer Γ z) - 1) =
          h (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)) *
            deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u := by
  let m := Nat.card (stabilizer Γ z)
  have : NeZero m := ⟨Nat.card_pos.ne'⟩
  apply exists_analyticAt_descendedCovector_of_stabilizer_conjugacy
    h (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) T hg
    (eventually_differentiableAt_discCoordinateInv z) ?_ hT hconj hcov
  filter_upwards [eventually_differentiableAt_discCoordinateInv_rotation z m] with u hu q
  simpa only [m] using hu (Subgroup.stabilizerRotationEquiv Γ z q)
/-- Native elliptic descent with no abstract coordinate action: the transformation is the actual
Möbius action of the point stabilizer, and its conjugacy and differentiability in the inverse
disc coordinate are supplied by the preceding native-chart lemmas. -/
theorem exists_analyticAt_descendedCovector_nativeStabilizer
    {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} [Finite (stabilizer Γ z)] (h : ℂ → ℂ)
    (hg : AnalyticAt ℂ (fun u ↦
      h (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)) *
        deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u) 0)
    (hcov : ∀ᶠ u in 𝓝[≠] 0, ∀ q : stabilizer Γ z,
      h (((q • UpperHalfPlane.ofComplex
          (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)) : ℍ) : ℂ)) *
          deriv (fun w : ℂ ↦ ((q • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
            (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)) =
        h (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ u in 𝓝[≠] 0,
      G (u ^ Nat.card (stabilizer Γ z)) * (Nat.card (stabilizer Γ z) : ℂ) *
        u ^ (Nat.card (stabilizer Γ z) - 1) =
          h (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)) *
            deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u := by
  let T : stabilizer Γ z → ℂ → ℂ :=
    fun q w ↦ ((q • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
  have hT : ∀ᶠ u in 𝓝[≠] 0, ∀ q, DifferentiableAt ℂ (T q)
      (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)) := by
    simpa only [T] using eventually_differentiableAt_smul_discCoordinateInv (Γ := Γ) z
  have hconj := eventuallyEq_discCoordinateInv_rotation_smul (Γ := Γ) z
  have hconj' : ∀ᶠ u in 𝓝[≠] 0, ∀ q,
      (fun v ↦ ((z : ℂ) - conj (z : ℂ) *
        ((Subgroup.stabilizerRotationEquiv Γ z q).val * v)) /
          (1 - (Subgroup.stabilizerRotationEquiv Γ z q).val * v)) =ᶠ[𝓝 u]
        fun v ↦ T q (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)) := by
    filter_upwards [hconj] with u hu q
    filter_upwards [hu q] with v hv
    change ((z : ℂ) - conj (z : ℂ) *
        ((Subgroup.stabilizerRotationEquiv Γ z q).val * v)) /
          (1 - (Subgroup.stabilizerRotationEquiv Γ z q).val * v) =
      ((q • UpperHalfPlane.ofComplex
        (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)) : ℍ) : ℂ)
    rw [← hv]
    ring
  apply exists_analyticAt_descendedCovector_discCoordinateInv (Γ := Γ) (z := z) h T hg hT hconj'
  simpa only [T] using hcov
/-- A holomorphic scalar function on `ℍ` remains analytic after composition with the native
inverse disc coordinate near its centre. -/
theorem analyticAt_comp_ofComplex_discCoordinateInv (f : ℍ → ℂ) (z : ℍ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    AnalyticAt ℂ (fun u ↦ f (UpperHalfPlane.ofComplex
      (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)))) 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with u hu
  rw [mem_ball_zero_iff] at hu
  let w : 𝔻 := ⟨u, (Subsemigroup.mem_unitBall ℂ).2 hu⟩
  let τ : ℍ := (UpperHalfPlane.discCoordinateHomeomorph z).symm w
  have hτ : (τ : ℂ) = ((z : ℂ) - conj (z : ℂ) * u) / (1 - u) := by
    calc
      (τ : ℂ) = ((z : ℂ) - conj (z : ℂ) * (w : ℂ)) / (1 - (w : ℂ)) :=
        UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply z w
      _ = ((z : ℂ) - conj (z : ℂ) * u) / (1 - u) := rfl
  have him : 0 < (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)).im := by
    rw [← hτ, UpperHalfPlane.coe_im]
    exact τ.im_pos
  have hψ : DifferentiableAt ℂ
      (fun v : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * v) / (1 - v)) u :=
    (UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm z u
      (mem_ball_zero_iff.mpr hu)).differentiableAt
  exact mdifferentiableAt_iff_differentiableAt.1
    ((hf _).comp u ((UpperHalfPlane.mdifferentiableAt_ofComplex him).comp u
      (mdifferentiableAt_iff_differentiableAt.2 hψ)))
/-- Componentwise analyticity of `F` and `G` in the inverse disc coordinate makes the pulled-back
paired differential coefficient analytic. -/
theorem analyticAt_pulledBackPairedScalar_discCoordinateInv
    {ι : Type*} [Fintype ι] (F G : ℍ → ι → ℂ) (z : ℍ)
    (hF : ∀ i, AnalyticAt ℂ (fun u ↦ F (UpperHalfPlane.ofComplex
      (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) i) 0)
    (hG : ∀ i, AnalyticAt ℂ (fun u ↦ G (UpperHalfPlane.ofComplex
      (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) i) 0) :
    AnalyticAt ℂ (fun u ↦
      pairedScalar F G (UpperHalfPlane.ofComplex
        (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) *
        deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u) 0 := by
  have hψ : AnalyticAt ℂ
      (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) 0 :=
    UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm z 0
      (Metric.mem_ball_self zero_lt_one)
  exact (analyticAt_pairedScalar
    (fun u ↦ F (UpperHalfPlane.ofComplex
      (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))))
    (fun u ↦ G (UpperHalfPlane.ofComplex
      (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)))) 0 hF hG).mul hψ.deriv
/-- The actual paired scalar of vector-valued modular data is holomorphic after elliptic descent
at a point of the effective image.  The stabilizer covector law is derived from the original
`SL₂(ℤ)` transformation laws rather than supplied as an extra hypothesis. -/
theorem exists_analyticAt_descendedPairedScalar_effectiveImage
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Subgroup SL(2, ℤ)} {z : ℍ}
    [Finite (stabilizer (Γ.map sl2zToPSL2R) z)]
    (F G : ℍ → ι → ℂ) (ρ : Γ → Matrix ι ι ℂ)
    (hρ : ∀ γ, IsUnit (ρ γ).det) (k : ℤ)
    (hF : ∀ (γ : Γ) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) •
        (ρ γ *ᵥ F τ))
    (hG : ∀ (γ : Γ) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 - k)) •
        (((ρ γ)⁻¹)ᵀ *ᵥ G τ))
    (hg : AnalyticAt ℂ (fun u ↦
      pairedScalar F G (UpperHalfPlane.ofComplex
        (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) *
        deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u) 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ u in 𝓝[≠] 0,
      H (u ^ Nat.card (stabilizer (Γ.map sl2zToPSL2R) z)) *
          (Nat.card (stabilizer (Γ.map sl2zToPSL2R) z) : ℂ) *
          u ^ (Nat.card (stabilizer (Γ.map sl2zToPSL2R) z) - 1) =
        pairedScalar F G (UpperHalfPlane.ofComplex
          (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) *
          deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u := by
  apply exists_analyticAt_descendedCovector_nativeStabilizer
    (fun w ↦ pairedScalar F G (UpperHalfPlane.ofComplex w)) hg
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with u hu q
  rw [mem_ball_zero_iff] at hu
  let w : 𝔻 := ⟨u, (Subsemigroup.mem_unitBall ℂ).2 hu⟩
  let τ : ℍ := (UpperHalfPlane.discCoordinateHomeomorph z).symm w
  have hτ : (τ : ℂ) = ((z : ℂ) - conj (z : ℂ) * u) / (1 - u) := by
    calc
      (τ : ℂ) = ((z : ℂ) - conj (z : ℂ) * (w : ℂ)) / (1 - (w : ℂ)) :=
        UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply z w
      _ = ((z : ℂ) - conj (z : ℂ) * u) / (1 - u) := rfl
  rw [← hτ, UpperHalfPlane.ofComplex_apply, UpperHalfPlane.ofComplex_apply]
  change pairedScalar F G (q • τ) *
      deriv (fun w : ℂ ↦ (((q.val : PSL(2, ℝ)) • UpperHalfPlane.ofComplex w : ℍ) : ℂ))
        (τ : ℂ) = _
  rw [Matrix.ProjectiveSpecialLinearGroup.deriv_coe_smul]
  exact pairedScalar_mul_smulDeriv_effectiveImage F G ρ hρ k hF hG q.val τ
/-- Fully componentwise form of the effective elliptic endpoint: the analytic pullback hypothesis
is derived from the local component functions of `F` and `G`. -/
theorem exists_analyticAt_descendedPairedScalar_effectiveImage_of_componentwise
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Subgroup SL(2, ℤ)} {z : ℍ}
    [Finite (stabilizer (Γ.map sl2zToPSL2R) z)]
    (F G : ℍ → ι → ℂ) (ρ : Γ → Matrix ι ι ℂ)
    (hρ : ∀ γ, IsUnit (ρ γ).det) (k : ℤ)
    (hFtransform : ∀ (γ : Γ) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) •
        (ρ γ *ᵥ F τ))
    (hGtransform : ∀ (γ : Γ) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 - k)) •
        (((ρ γ)⁻¹)ᵀ *ᵥ G τ))
    (hF : ∀ i, AnalyticAt ℂ (fun u ↦ F (UpperHalfPlane.ofComplex
      (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) i) 0)
    (hG : ∀ i, AnalyticAt ℂ (fun u ↦ G (UpperHalfPlane.ofComplex
      (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) i) 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ u in 𝓝[≠] 0,
      H (u ^ Nat.card (stabilizer (Γ.map sl2zToPSL2R) z)) *
          (Nat.card (stabilizer (Γ.map sl2zToPSL2R) z) : ℂ) *
          u ^ (Nat.card (stabilizer (Γ.map sl2zToPSL2R) z) - 1) =
        pairedScalar F G (UpperHalfPlane.ofComplex
          (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) *
          deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u :=
  exists_analyticAt_descendedPairedScalar_effectiveImage F G ρ hρ k
    hFtransform hGtransform
    (analyticAt_pulledBackPairedScalar_discCoordinateInv F G z hF hG)
/-- Effective elliptic holomorphy for actual globally holomorphic vector functions. -/
theorem exists_analyticAt_descendedPairedScalar_effectiveImage_of_holomorphic
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Subgroup SL(2, ℤ)} {z : ℍ}
    [Finite (stabilizer (Γ.map sl2zToPSL2R) z)]
    (F G : ℍ → ι → ℂ) (ρ : Γ → Matrix ι ι ℂ)
    (hρ : ∀ γ, IsUnit (ρ γ).det) (k : ℤ)
    (hFtransform : ∀ (γ : Γ) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) •
        (ρ γ *ᵥ F τ))
    (hGtransform : ∀ (γ : Γ) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 - k)) •
        (((ρ γ)⁻¹)ᵀ *ᵥ G τ))
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ F τ i))
    (hG : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ G τ i)) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ u in 𝓝[≠] 0,
      H (u ^ Nat.card (stabilizer (Γ.map sl2zToPSL2R) z)) *
          (Nat.card (stabilizer (Γ.map sl2zToPSL2R) z) : ℂ) *
          u ^ (Nat.card (stabilizer (Γ.map sl2zToPSL2R) z) - 1) =
        pairedScalar F G (UpperHalfPlane.ofComplex
          (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) *
          deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u :=
  exists_analyticAt_descendedPairedScalar_effectiveImage_of_componentwise
    F G ρ hρ k hFtransform hGtransform
    (fun i ↦ analyticAt_comp_ofComplex_discCoordinateInv (fun τ ↦ F τ i) z (hF i))
    (fun i ↦ analyticAt_comp_ofComplex_discCoordinateInv (fun τ ↦ G τ i) z (hG i))
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) 1 X]
/-- Glue a system of chart coefficients into a genuine `1`-form.  The transformation law is
stated separately in `coeff_ofChartCoefficients`; the definition uses the preferred chart at
each point and therefore makes no choice of representatives. -/
noncomputable def OneForm.ofChartCoefficients
    (f : OpenPartialHomeomorph X ℂ → ℂ → ℂ) : OneForm X :=
  fun x ↦ f (chartAt ℂ x) (chartAt ℂ x x) • mvfderiv 𝓘(ℂ) (chartAt ℂ x) x
/-- The coefficient of the glued `1`-form is the prescribed coefficient in every chart, provided
the prescribed functions satisfy the covector transition law on chart overlaps. -/
theorem OneForm.coeff_ofChartCoefficients
    (f : OpenPartialHomeomorph X ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph X ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {z : ℂ} (hz : z ∈ e.target) :
    (OneForm.ofChartCoefficients f).coeff e z = f e z := by
  rw [← e.right_inv hz]
  let y := e.symm z
  have hy : y ∈ e.source := e.map_target hz
  have hc : chartAt ℂ y ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X :=
    IsManifold.chart_mem_maximalAtlas y
  have hcy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  apply (OneForm.coeff_eq_iff _ he hy).2
  change f e (e y) • mvfderiv 𝓘(ℂ) e y =
    f (chartAt ℂ y) (chartAt ℂ y y) • mvfderiv 𝓘(ℂ) (chartAt ℂ y) y
  have hcoeff := htrans (chartAt ℂ y) e hc he y hcy hy
  have hdiff := OneForm.mvfderiv_eq_deriv_smul (e := e)
    (f := chartAt ℂ y) he hy
  rw [hdiff, smul_smul, ← hcoeff]
/-- Analytic prescribed chart coefficients produce a holomorphic glued `1`-form. -/
theorem OneForm.holomorphicAt_ofChartCoefficients
    (f : OpenPartialHomeomorph X ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph X ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    {x : X}
    (hanalytic : AnalyticAt ℂ (f (chartAt ℂ x)) (chartAt ℂ x x)) :
    (OneForm.ofChartCoefficients f).HolomorphicAt x := by
  rw [OneForm.holomorphicAt_def]
  apply hanalytic.congr
  have hx : chartAt ℂ x x ∈ (chartAt ℂ x).target :=
    (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds hx] with z hz
  exact (OneForm.coeff_ofChartCoefficients f htrans
    (IsManifold.chart_mem_maximalAtlas x) hz).symm
end Descent
section Residues
open RiemannSurface
/-- Compactness of the native cusp compactification supplies the finite type of cusp orbits used
by all-cusp sums.  This removes a redundant `Fintype` hypothesis from the obstruction API. -/
noncomputable instance fintypeCuspOrbitOfCompact
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [CompactSpace Γ.CompactifiedQuotient] : Fintype Γ.CuspOrbit := by
  letI : Finite Γ.CuspOrbit := Subgroup.CompactifiedQuotient.finite_cuspOrbit
  exact Fintype.ofFinite Γ.CuspOrbit
variable {X C : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) 1 X] [Fintype C]
/-- In a chart sending x to zero, a coefficient scale * H(q) / q with H analytic has at most
a simple pole and residue scale * H(0). With scale = width / (2πi) and H(0) = coeff₀, this gives
the effective-width cusp formula. -/
theorem OneForm.residue_eq_scale_mul_of_coeff_eventuallyEq_div
    {ω : OneForm X} {x : X} {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source)
    (hzero : e x = 0) (scale : ℂ) (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0)
    (hcoeff : ω.coeff e =ᶠ[nhdsWithin 0 {0}ᶜ] fun q ↦ scale * H q / q) :
    ω.residue x = scale * H 0 := by
  rw [ω.residue_eq_of_mem_maximalAtlas he hx, hzero]
  apply Contour.residue_eq_of_eventuallyEq_div_sub
    (analyticAt_const.mul hH)
  filter_upwards [hcoeff] with q hq
  simpa using hq
/-- A coefficient of the form `scale * H(q) / q`, with `H` analytic, is meromorphic at the
corresponding point, with at most a simple pole; this does not treat arbitrary principal parts. -/
theorem OneForm.meromorphicAt_of_coeff_eventuallyEq_div
    {ω : OneForm X} {x : X} {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source)
    (hzero : e x = 0) (scale : ℂ) (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0)
    (hcoeff : ω.coeff e =ᶠ[nhdsWithin 0 {0}ᶜ] fun q ↦ scale * H q / q) :
    ω.MeromorphicAt x := by
  rw [OneForm.meromorphicAt_iff_of_mem_maximalAtlas he hx, hzero]
  have hmeromorphic : _root_.MeromorphicAt (fun q ↦ scale * H q / q) 0 := by
    change _root_.MeromorphicAt ((fun _ : ℂ ↦ scale) * H / id) 0
    exact ((MeromorphicAt.const scale 0).mul hH.meromorphicAt).div (MeromorphicAt.id 0)
  exact hmeromorphic.congr hcoeff.symm
variable [CompactSpace X] [T2Space X]
/-- The compact-surface residue theorem in the form used for normalized effective cusp widths. -/
theorem sum_effectiveWidth_mul_constantCoeff_eq_zero
    (ω : OneForm X) (cuspPoint : C → X) (hcuspPoint : Function.Injective cuspPoint)
    (width : C → ℝ) (constantCoeff : C → ℂ)
    (hmeromorphic : ∀ x, ω.MeromorphicAt x)
    (hsupport : Function.support ω.residue ⊆ Set.range cuspPoint)
    (hresidue : ∀ c, ω.residue (cuspPoint c) =
      (width c : ℂ) / (2 * π * I) * constantCoeff c) :
    ∑ c, (width c : ℂ) * constantCoeff c = 0 := by
  classical
  let s : Finset X := Finset.univ.image cuspPoint
  have hs : Function.support ω.residue ⊆ s := by
    intro x hx
    obtain ⟨c, rfl⟩ := hsupport hx
    simp [s]
  have hsum := OneForm.sum_residue_eq_zero_of_support_subset hmeromorphic hs
  rw [show s = Finset.univ.image cuspPoint from rfl,
    Finset.sum_image hcuspPoint.injOn] at hsum
  simp_rw [hresidue] at hsum
  calc
    ∑ c, (width c : ℂ) * constantCoeff c =
        (2 * π * I) * ∑ c, (width c : ℂ) / (2 * π * I) * constantCoeff c := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          field_simp
    _ = 0 := by rw [hsum, mul_zero]
/-- The same theorem for actual normalized cusp data of a Fuchsian group. -/
theorem sum_cuspDatum_width_mul_constantCoeff_eq_zero
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [CompactSpace Γ.CompactifiedQuotient]
    (ω : OneForm Γ.CompactifiedQuotient)
    (D : ∀ c : Γ.CuspOrbit, {D : Γ.CuspDatum // D.cuspOrbit = c})
    (constantCoeff : Γ.CuspOrbit → ℂ)
    (hmeromorphic : ∀ x, ω.MeromorphicAt x)
    (hsupport : Function.support ω.residue ⊆
      Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ)))
    (hresidue : ∀ c, ω.residue (.ofCusp c) =
      ((D c).val.width : ℂ) / (2 * π * I) * constantCoeff c) :
    ∑ c, ((D c).val.width : ℂ) * constantCoeff c = 0 := by
  apply sum_effectiveWidth_mul_constantCoeff_eq_zero ω
    (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ))
    (fun _ _ h ↦ Subgroup.CompactifiedQuotient.ofCusp.inj h)
    (fun c ↦ (D c).val.width) constantCoeff hmeromorphic hsupport hresidue
/-- All-cusp residue obstruction from local holomorphic factors H in normalized coefficients
H(q)/q, allowing at most a simple pole. This version derives every residue formula
`Res_c = width_c / (2πi) * coeff₀,c`. -/
theorem sum_cuspDatum_width_mul_constantCoeff_eq_zero_of_coeff
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [CompactSpace Γ.CompactifiedQuotient]
    (ω : OneForm Γ.CompactifiedQuotient)
    (D : ∀ c : Γ.CuspOrbit, {D : Γ.CuspDatum // D.cuspOrbit = c})
    (constantCoeff : Γ.CuspOrbit → ℂ) (H : Γ.CuspOrbit → ℂ → ℂ)
    (hH : ∀ c, AnalyticAt ℂ (H c) 0)
    (hconstantCoeff : ∀ c, H c 0 = constantCoeff c)
    (hcoeff : ∀ c,
      let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
      ω.coeff e =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) * H c q / q)
    (hmeromorphic : ∀ x, ω.MeromorphicAt x)
    (hsupport : Function.support ω.residue ⊆
      Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ))) :
    ∑ c, ((D c).val.width : ℂ) * constantCoeff c = 0 := by
  apply sum_cuspDatum_width_mul_constantCoeff_eq_zero ω D constantCoeff hmeromorphic hsupport
  intro c
  let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient :=
    IsManifold.subset_maximalAtlas
      (Subgroup.CompactifiedQuotient.cuspChart_mem_atlas (D c).val le_rfl)
  have hx : .ofCusp c ∈ e.source := by simp [e, (D c).property]
  have hzero : e (.ofCusp c) = 0 := by
    change Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl (.ofCusp c) = 0
    simpa only [(D c).property] using
      Subgroup.CompactifiedQuotient.cuspChart_ofCusp (D c).val le_rfl
  rw [OneForm.residue_eq_scale_mul_of_coeff_eventuallyEq_div he hx hzero _ _ (hH c)
    (hcoeff c), hconstantCoeff c]
/-- The all-cusp relation for a differential holomorphic away from cusps, with coefficient
H(q)/q and H holomorphic at every cusp, allowing at most a simple pole. Meromorphy at cusps
and vanishing of the residue away from cusps are derived rather than supplied as separate
assumptions. -/
theorem sum_cuspDatum_width_mul_constantCoeff_eq_zero_of_coeff_of_holomorphic
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [CompactSpace Γ.CompactifiedQuotient]
    (ω : OneForm Γ.CompactifiedQuotient)
    (D : ∀ c : Γ.CuspOrbit, {D : Γ.CuspDatum // D.cuspOrbit = c})
    (constantCoeff : Γ.CuspOrbit → ℂ) (H : Γ.CuspOrbit → ℂ → ℂ)
    (hH : ∀ c, AnalyticAt ℂ (H c) 0)
    (hconstantCoeff : ∀ c, H c 0 = constantCoeff c)
    (hcoeff : ∀ c,
      let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
      ω.coeff e =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) * H c q / q)
    (hholomorphic : ∀ x, x ∉
      Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ)) → ω.HolomorphicAt x) :
    ∑ c, ((D c).val.width : ℂ) * constantCoeff c = 0 := by
  apply sum_cuspDatum_width_mul_constantCoeff_eq_zero_of_coeff ω D constantCoeff H hH
    hconstantCoeff hcoeff
  · intro x
    by_cases hx : x ∈ Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ))
    · obtain ⟨c, rfl⟩ := hx
      let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
      have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient :=
        IsManifold.subset_maximalAtlas
          (Subgroup.CompactifiedQuotient.cuspChart_mem_atlas (D c).val le_rfl)
      have hsource : .ofCusp c ∈ e.source := by simp [e, (D c).property]
      have hzero : e (.ofCusp c) = 0 := by
        change Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl (.ofCusp c) = 0
        simpa only [(D c).property] using
          Subgroup.CompactifiedQuotient.cuspChart_ofCusp (D c).val le_rfl
      exact OneForm.meromorphicAt_of_coeff_eventuallyEq_div he hsource hzero _ _ (hH c)
        (hcoeff c)
    · exact (hholomorphic x hx).meromorphicAt
  · intro x hx
    by_contra hxcusp
    exact hx ((hholomorphic x hxcusp).residue_eq_zero)
end Residues
section Obstruction
variable {C ι : Type*} [Fintype C] [Fintype ι] [DecidableEq ι]
/-- The effective-width weighted sum of the finite coefficient pairings at every cusp. -/
public noncomputable abbrev allCuspObstruction (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (a b : C → ℤ → ι → ℂ) : ℂ :=
  ∑ c, (width c : ℂ) * finiteCoefficientPairing (lowerF c) (lowerG c) (a c) (b c)
omit [DecidableEq ι] in
theorem allCuspObstruction_eq_zero_of_constantCoeff
    (width : C → ℝ) (lowerF lowerG : C → ℤ) (a b : C → ℤ → ι → ℂ)
    (constantCoeff : C → ℂ)
    (hcoeff : ∀ c, constantCoeff c =
      finiteCoefficientPairing (lowerF c) (lowerG c) (a c) (b c))
    (hsum : ∑ c, (width c : ℂ) * constantCoeff c = 0) :
    allCuspObstruction width lowerF lowerG a b = 0 := by
  simpa only [allCuspObstruction, hcoeff] using hsum
omit [DecidableEq ι] in
/-- For fixed dual data, only the displayed finite intervals of coefficients are read. -/
theorem allCuspObstruction_congr_left
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    {a a' b : C → ℤ → ι → ℂ}
    (h : ∀ c n, n ∈ Finset.Icc (lowerF c) (-lowerG c) → a c n = a' c n) :
    allCuspObstruction width lowerF lowerG a b =
      allCuspObstruction width lowerF lowerG a' b := by
  apply Finset.sum_congr rfl
  intro c _hc
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [h c n hn]
omit [DecidableEq ι] in
/-- If the fixed dual datum is cuspidal, the obstruction reads only polar coefficients of the
first datum. -/
theorem allCuspObstruction_congr_left_of_dual_cuspidal
    (width : C → ℝ) (lowerF lowerG : C → ℤ) {a a' b : C → ℤ → ι → ℂ}
    (hG : ∀ c, 0 < lowerG c)
    (h : ∀ c n, n < 0 → a c n = a' c n) :
    allCuspObstruction width lowerF lowerG a b =
      allCuspObstruction width lowerF lowerG a' b := by
  apply allCuspObstruction_congr_left
  intro c n hn
  apply h c n
  have hnupper := (Finset.mem_Icc.mp hn).2
  have hGpos := hG c
  omega
/-- Scaling a normalized cusp coordinate scales its effective width and inversely scales the
constant coefficient, leaving its residue contribution unchanged. -/
theorem effectiveWidth_mul_constantCoeff_invariant {width width' scale : ℝ}
    {constantCoeff constantCoeff' : ℂ} (hscale : scale ≠ 0)
    (hwidth : width' = scale * width)
    (hcoeff : constantCoeff' = (scale : ℂ)⁻¹ * constantCoeff) :
    (width' : ℂ) * constantCoeff' = (width : ℂ) * constantCoeff := by
  rw [hwidth, hcoeff]
  push_cast
  calc
    (scale : ℂ) * (width : ℂ) * ((scale : ℂ)⁻¹ * constantCoeff) =
        ((scale : ℂ) * (scale : ℂ)⁻¹) * ((width : ℂ) * constantCoeff) := by ring
    _ = (width : ℂ) * constantCoeff := by
      rw [mul_inv_cancel₀ (ofReal_ne_zero.mpr hscale), one_mul]
/-- Replacing a cusp representative without changing its normalized local data leaves its
contribution unchanged. -/
theorem cuspRepresentative_invariant {width width' : ℝ}
    {constantCoeff constantCoeff' : ℂ} (hwidth : width' = width)
    (hcoeff : constantCoeff' = constantCoeff) :
    (width' : ℂ) * constantCoeff' = (width : ℂ) * constantCoeff := by
  rw [hwidth, hcoeff]
omit [DecidableEq ι] in
/-- The obstruction is additive in the first coefficient family. -/
theorem allCuspObstruction_add_left
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (a a' b : C → ℤ → ι → ℂ) :
    allCuspObstruction width lowerF lowerG (fun c n ↦ a c n + a' c n) b =
      allCuspObstruction width lowerF lowerG a b +
        allCuspObstruction width lowerF lowerG a' b := by
  simp only [allCuspObstruction, finiteCoefficientPairing, add_dotProduct,
    Finset.sum_add_distrib, mul_add]
omit [DecidableEq ι] in
/-- The obstruction is additive in the independently supplied dual coefficient family. -/
theorem allCuspObstruction_add_right
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (a b b' : C → ℤ → ι → ℂ) :
    allCuspObstruction width lowerF lowerG a (fun c n ↦ b c n + b' c n) =
      allCuspObstruction width lowerF lowerG a b +
        allCuspObstruction width lowerF lowerG a b' := by
  simp only [allCuspObstruction, finiteCoefficientPairing, dotProduct_add,
    Finset.sum_add_distrib, mul_add]
/-- For cusp coefficients H(q)/q with H holomorphic, hence at most simple poles, local normalized
expansions identify the analytic constant term with the finite contragredient coefficient pairing.
The native compact residue theorem forces their effective-width weighted sum to vanish. -/
theorem allCuspObstruction_eq_zero_of_cusp_coeff
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [CompactSpace Γ.CompactifiedQuotient]
    {ι : Type*} [Fintype ι]
    (ω : RiemannSurface.OneForm Γ.CompactifiedQuotient)
    (D : ∀ c : Γ.CuspOrbit, {D : Γ.CuspDatum // D.cuspOrbit = c})
    (lowerF lowerG : Γ.CuspOrbit → ℤ)
    (a b : Γ.CuspOrbit → ℤ → ι → ℂ) (H : Γ.CuspOrbit → ℂ → ℂ)
    (hH : ∀ c, AnalyticAt ℂ (H c) 0)
    (hconstant : ∀ c, H c 0 =
      finiteCoefficientPairing (lowerF c) (lowerG c) (a c) (b c))
    (hcoeff : ∀ c,
      let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
      ω.coeff e =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) * H c q / q)
    (hmeromorphic : ∀ x, ω.MeromorphicAt x)
    (hsupport : Function.support ω.residue ⊆
      Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ))) :
    allCuspObstruction (fun c ↦ (D c).val.width) lowerF lowerG a b = 0 := by
  apply allCuspObstruction_eq_zero_of_constantCoeff
    (fun c ↦ (D c).val.width) lowerF lowerG a b
    (fun c ↦ finiteCoefficientPairing (lowerF c) (lowerG c) (a c) (b c))
    (fun _ ↦ rfl)
  exact sum_cuspDatum_width_mul_constantCoeff_eq_zero_of_coeff ω D _ H hH hconstant hcoeff
    hmeromorphic hsupport
/-- The complete obstruction endpoint with the regularity assumptions in their geometric form:
the descended differential is holomorphic off the cusps, while its normalized cusp-chart
coefficients are H(q)/q with H holomorphic at each cusp, so at most a simple pole is allowed.
Meromorphy and residue support are consequences. -/
theorem allCuspObstruction_eq_zero_of_cusp_coeff_of_holomorphic
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [CompactSpace Γ.CompactifiedQuotient]
    {ι : Type*} [Fintype ι]
    (ω : RiemannSurface.OneForm Γ.CompactifiedQuotient)
    (D : ∀ c : Γ.CuspOrbit, {D : Γ.CuspDatum // D.cuspOrbit = c})
    (lowerF lowerG : Γ.CuspOrbit → ℤ)
    (a b : Γ.CuspOrbit → ℤ → ι → ℂ) (H : Γ.CuspOrbit → ℂ → ℂ)
    (hH : ∀ c, AnalyticAt ℂ (H c) 0)
    (hconstant : ∀ c, H c 0 =
      finiteCoefficientPairing (lowerF c) (lowerG c) (a c) (b c))
    (hcoeff : ∀ c,
      let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
      ω.coeff e =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) * H c q / q)
    (hholomorphic : ∀ x, x ∉
      Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ)) → ω.HolomorphicAt x) :
    allCuspObstruction (fun c ↦ (D c).val.width) lowerF lowerG a b = 0 := by
  apply allCuspObstruction_eq_zero_of_constantCoeff
    (fun c ↦ (D c).val.width) lowerF lowerG a b
    (fun c ↦ finiteCoefficientPairing (lowerF c) (lowerG c) (a c) (b c))
    (fun _ ↦ rfl)
  exact sum_cuspDatum_width_mul_constantCoeff_eq_zero_of_coeff_of_holomorphic
    ω D _ H hH hconstant hcoeff hholomorphic
/-- Construct the descended differential from compatible chart coefficients and apply the
all-cusp obstruction theorem. Gluing uses `OneForm.ofChartCoefficients`, not a pre-existing form.
Every cusp coefficient is H(q)/q with H holomorphic, allowing at most a simple pole. -/
theorem allCuspObstruction_eq_zero_of_chartCoefficients
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [CompactSpace Γ.CompactifiedQuotient]
    {ι : Type*} [Fintype ι]
    (f : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    (D : ∀ c : Γ.CuspOrbit, {D : Γ.CuspDatum // D.cuspOrbit = c})
    (lowerF lowerG : Γ.CuspOrbit → ℤ)
    (a b : Γ.CuspOrbit → ℤ → ι → ℂ) (H : Γ.CuspOrbit → ℂ → ℂ)
    (hH : ∀ c, AnalyticAt ℂ (H c) 0)
    (hconstant : ∀ c, H c 0 =
      finiteCoefficientPairing (lowerF c) (lowerG c) (a c) (b c))
    (hcusp : ∀ c,
      let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
      f e =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) * H c q / q)
    (hoff : ∀ x, x ∉
      Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ)) →
      AnalyticAt ℂ (f (chartAt ℂ x)) (chartAt ℂ x x)) :
    allCuspObstruction (fun c ↦ (D c).val.width) lowerF lowerG a b = 0 := by
  apply allCuspObstruction_eq_zero_of_cusp_coeff_of_holomorphic
    (OneForm.ofChartCoefficients f) D lowerF lowerG a b H hH hconstant
  · intro c
    let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
    have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient :=
      IsManifold.subset_maximalAtlas
        (Subgroup.CompactifiedQuotient.cuspChart_mem_atlas (D c).val le_rfl)
    have hsource : .ofCusp c ∈ e.source := by simp [e, (D c).property]
    have hzero : e (.ofCusp c) = 0 := by
      change Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl (.ofCusp c) = 0
      simpa only [(D c).property] using
        Subgroup.CompactifiedQuotient.cuspChart_ofCusp (D c).val le_rfl
    have htarget : 0 ∈ e.target := by
      rw [← hzero]
      exact e.map_source hsource
    filter_upwards [hcusp c,
      nhdsWithin_le_nhds (e.open_target.mem_nhds htarget)] with q hq hqtarget
    rw [OneForm.coeff_ofChartCoefficients f htrans he hqtarget, hq]
  · intro x hx
    exact OneForm.holomorphicAt_ofChartCoefficients f htrans (hoff x hx)
/-- The chart-coefficient endpoint with its constant term derived from a finite convolution
carrier: the lower cutoffs force terms outside `Icc lowerF (-lowerG)` to vanish. The scalar H
must be holomorphic at every cusp, so H(q)/q has at most a simple pole; the analytic constant
term is not assumed to equal the finite pairing. -/
theorem allCuspObstruction_eq_zero_of_chartCoefficients_of_cutoffs
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [CompactSpace Γ.CompactifiedQuotient]
    {ι : Type*} [Fintype ι]
    (f : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    (D : ∀ c : Γ.CuspOrbit, {D : Γ.CuspDatum // D.cuspOrbit = c})
    (lowerF lowerG : Γ.CuspOrbit → ℤ)
    (a b : Γ.CuspOrbit → ℤ → ι → ℂ) (H : Γ.CuspOrbit → ℂ → ℂ)
    (hH : ∀ c, AnalyticAt ℂ (H c) 0)
    (ha : ∀ c n, n < lowerF c → a c n = 0)
    (hb : ∀ c n, n < lowerG c → b c n = 0)
    (carrier : Γ.CuspOrbit → Finset ℤ)
    (hcarrier : ∀ c, Finset.Icc (lowerF c) (-lowerG c) ⊆ carrier c)
    (hconstant : ∀ c, H c 0 = ∑ n ∈ carrier c, a c n ⬝ᵥ b c (-n))
    (hcusp : ∀ c,
      let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
      f e =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) * H c q / q)
    (hoff : ∀ x, x ∉
      Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ)) →
      AnalyticAt ℂ (f (chartAt ℂ x)) (chartAt ℂ x x)) :
    allCuspObstruction (fun c ↦ (D c).val.width) lowerF lowerG a b = 0 := by
  apply allCuspObstruction_eq_zero_of_chartCoefficients f htrans D lowerF lowerG a b H hH
  · intro c
    rw [hconstant c]
    exact sum_dotProduct_coeff_eq_finiteCoefficientPairing
      (lowerF c) (lowerG c) (a c) (b c) (ha c) (hb c) (carrier c) (hcarrier c)
  · exact hcusp
  · exact hoff
/-- The all-cusp endpoint for scaled vector functions with opposite matrix-exponential gauges.
The cusp function and its constant term are derived from the ungauged scalar pairing, which
must be holomorphic at every cusp; the differential coefficient has at most a simple pole. -/
theorem allCuspObstruction_eq_zero_of_gaugedCuspFunctions
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [CompactSpace Γ.CompactifiedQuotient]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    (D : ∀ c : Γ.CuspOrbit, {D : Γ.CuspDatum // D.cuspOrbit = c})
    (A : Γ.CuspOrbit → Matrix ι ι ℂ)
    (F G localF localG : Γ.CuspOrbit → ℂ → ι → ℂ)
    (hF : ∀ c, ∀ᶠ z in Filter.comap Complex.im atTop,
      F c z = exp ((2 * π * I * z / ((D c).val.width : ℂ)) • A c) *ᵥ
        localF c (Function.Periodic.qParam (D c).val.width z))
    (hG : ∀ c, ∀ᶠ z in Filter.comap Complex.im atTop,
      G c z = exp (-((2 * π * I * z / ((D c).val.width : ℂ)) • A c)ᵀ) *ᵥ
        localG c (Function.Periodic.qParam (D c).val.width z))
    (hlocal : ∀ c, AnalyticAt ℂ (pairedScalar (localF c) (localG c)) 0)
    (lowerF lowerG : Γ.CuspOrbit → ℤ)
    (coeffF coeffG : Γ.CuspOrbit → ℤ → ι → ℂ)
    (ha : ∀ c n, n < lowerF c → coeffF c n = 0)
    (hb : ∀ c n, n < lowerG c → coeffG c n = 0)
    (carrier : Γ.CuspOrbit → Finset ℤ)
    (hcarrier : ∀ c, Finset.Icc (lowerF c) (-lowerG c) ⊆ carrier c)
    (hconstant : ∀ c, pairedScalar (localF c) (localG c) 0 =
      ∑ n ∈ carrier c, coeffF c n ⬝ᵥ coeffG c (-n))
    (hcusp : ∀ c,
      let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
      f e =ᶠ[𝓝[≠] 0] fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) *
        Function.Periodic.cuspFunction (D c).val.width (pairedScalar (F c) (G c)) q / q)
    (hoff : ∀ x, x ∉ Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ)) →
      AnalyticAt ℂ (f (chartAt ℂ x)) (chartAt ℂ x x)) :
    allCuspObstruction (fun c ↦ (D c).val.width) lowerF lowerG coeffF coeffG = 0 := by
  apply allCuspObstruction_eq_zero_of_chartCoefficients_of_cutoffs
    f htrans D lowerF lowerG coeffF coeffG
      (fun c ↦ pairedScalar (localF c) (localG c)) hlocal ha hb carrier hcarrier hconstant
  · intro c
    exact cuspChartCoeff_eventuallyEq_of_opposite_gauges (A c) (D c).val.width
      (D c).val.width_pos (F c) (G c) (localF c) (localG c)
      ((D c).val.width / (2 * π * I)) (hF c) (hG c) (hcusp c)
  · exact hoff
/-- The chart-coefficient theorem with compactness supplied by compact representatives for the
complements of arbitrary cusp horodiscs, rather than a separate `CompactSpace` instance.
As in the other chart-coefficient endpoints, every cusp factor H is holomorphic: H(q)/q allows
at most a simple pole. -/
theorem allCuspObstruction_eq_zero_of_chartCoefficients_of_cutoffs_of_compactTruncations
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [Finite Γ.CuspOrbit]
    {ι : Type*} [Fintype ι]
    (D : ∀ c : Γ.CuspOrbit, {D : Γ.CuspDatum // D.cuspOrbit = c})
    (htrunc : ∀ A : Γ.CuspOrbit → ℝ, ∃ K : Set ℍ, IsCompact K ∧
      ∀ q : MulAction.orbitRel.Quotient Γ ℍ,
        q ∈ (Quotient.mk (MulAction.orbitRel Γ ℍ)) '' K ∨
          ∃ c : Γ.CuspOrbit,
            q ∈ (Quotient.mk (MulAction.orbitRel Γ ℍ)) ''
              Subgroup.CuspDatum.horodisc (D c).val (A c))
    (f : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    (lowerF lowerG : Γ.CuspOrbit → ℤ)
    (a b : Γ.CuspOrbit → ℤ → ι → ℂ) (H : Γ.CuspOrbit → ℂ → ℂ)
    (hH : ∀ c, AnalyticAt ℂ (H c) 0)
    (ha : ∀ c n, n < lowerF c → a c n = 0)
    (hb : ∀ c n, n < lowerG c → b c n = 0)
    (carrier : Γ.CuspOrbit → Finset ℤ)
    (hcarrier : ∀ c, Finset.Icc (lowerF c) (-lowerG c) ⊆ carrier c)
    (hconstant : ∀ c, H c 0 = ∑ n ∈ carrier c, a c n ⬝ᵥ b c (-n))
    (hcusp : ∀ c,
      let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
      f e =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) * H c q / q)
    (hoff : ∀ x, x ∉
      Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ)) →
      AnalyticAt ℂ (f (chartAt ℂ x)) (chartAt ℂ x x)) :
    letI := Fintype.ofFinite Γ.CuspOrbit
    allCuspObstruction (fun c ↦ (D c).val.width) lowerF lowerG a b = 0 := by
  let _ : CompactSpace Γ.CompactifiedQuotient :=
    Subgroup.CompactifiedQuotient.compactSpace_of_compact_truncations
      (fun c ↦ (D c).val) (fun c ↦ (D c).property) htrunc
  exact allCuspObstruction_eq_zero_of_chartCoefficients_of_cutoffs
    f htrans D lowerF lowerG a b H hH ha hb carrier hcarrier hconstant hcusp hoff
end Obstruction
end TauCeti.Terry
