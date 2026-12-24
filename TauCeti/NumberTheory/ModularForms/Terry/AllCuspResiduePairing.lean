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
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
/-!
# The all-cusp residue pairing obstruction
This file develops the cusp gauge cancellation, elliptic descent of local coefficients, and
finite coefficient pairings used in the residue obstruction.
* Opposite matrix-exponential gauges cancel, including nonzero nilpotent blocks.
* Two lower cutoffs give the explicit finite constant-coefficient range `p ≤ n ≤ -q`.
* The sum of width-weighted coefficient pairings is invariant under compatible framing changes.

The global residue theorem is applied in the finite-index compactification module.
The bilinear dual convention follows Terry Gannon, *The theory of vector-valued modular forms
for the modular group*, arXiv:1310.4458v1, Section 3.5, Proposition 3.4 and Theorem 3.5:
the dual representation is the inverse transpose and its weight is two minus the original weight.
-/
public noncomputable section
open scoped Complex.UnitDisc ComplexConjugate Manifold Matrix MatrixGroups Real Topology
  UpperHalfPlane
open Complex Filter Matrix MulAction NormedSpace Set Topology UpperHalfPlane
namespace TauCeti.Terry
section Gauge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    Function.Periodic.cuspFunction width (fun y ↦ F y ⬝ᵥ G y) =ᶠ[𝓝[≠] 0]
      (fun y ↦ a y ⬝ᵥ b y) := by
  have hfg := (Function.Periodic.invQParam_tendsto hwidth).eventually (hF.and hG)
  filter_upwards [hfg, self_mem_nhdsWithin] with q hq hq0
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq0
  rw [Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
  rw [hq.1, hq.2]
  rw [dotProduct_exp_mulVec_exp_neg_transpose_mulVec,
    Function.Periodic.qParam_right_inv hwidth.ne' hq0]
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
      scale * Function.Periodic.cuspFunction width (fun y ↦ F y ⬝ᵥ G y) q / q) :
    f =ᶠ[𝓝[≠] 0] fun q ↦ scale * (fun y ↦ a y ⬝ᵥ b y) q / q := by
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
    (fun y ↦ F y ⬝ᵥ G y) (γ • τ) *
      Matrix.ProjectiveSpecialLinearGroup.smulDeriv (sl2zToPSL2R γ) τ =
        (fun y ↦ F y ⬝ᵥ G y) τ := by
  dsimp only
  rw [hF, hG,
    dotProduct_weight_contragredient (ρ γ) (hρ γ) _ k,
    sl2zToPSL2R_apply, Matrix.SpecialLinearGroup.smulDeriv_coe]
  simp only [zpow_ofNat]
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (denom_ne_zero _ τ)
  calc
    (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2 *
        (fun y ↦ F y ⬝ᵥ G y) τ) *
        (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2)⁻¹ =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2 *
        (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2)⁻¹) *
          (fun y ↦ F y ⬝ᵥ G y) τ := by ring
    _ = (fun y ↦ F y ⬝ᵥ G y) τ := by rw [mul_inv_cancel₀ hd, one_mul]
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
    (fun y ↦ F y ⬝ᵥ G y) (q • τ) *
      Matrix.ProjectiveSpecialLinearGroup.smulDeriv (q : PSL(2, ℝ)) τ =
        (fun y ↦ F y ⬝ᵥ G y) τ := by
  obtain ⟨γ, hγ, hmap⟩ := Subgroup.mem_map.mp q.property
  let γΓ : Γ := ⟨γ, hγ⟩
  change (fun y ↦ F y ⬝ᵥ G y) ((q : PSL(2, ℝ)) • τ) *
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
private theorem exists_discCoordinateInv_lift (z : ℍ) {u : ℂ} (hu : ‖u‖ < 1) :
    ∃ τ : ℍ, (τ : ℂ) = ((z : ℂ) - conj (z : ℂ) * u) / (1 - u) ∧
      UpperHalfPlane.discCoordinate z τ = u := by
  let w : 𝔻 := ⟨u, (Subsemigroup.mem_unitBall ℂ).2 hu⟩
  exact ⟨(UpperHalfPlane.discCoordinateHomeomorph z).symm w,
    UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply z w,
    UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm z w⟩

/-- The inverse disc coordinate is differentiable near `0`; its rational extension has a pole. -/
theorem eventually_differentiableAt_discCoordinateInv (z : ℍ) :
    ∀ᶠ u in 𝓝[≠] 0, DifferentiableAt ℂ
      (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with u hu
  rw [mem_ball_zero_iff] at hu
  exact (UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm z u
    (mem_ball_zero_iff.mpr hu)).differentiableAt
/-- Roots of unity preserve the neighbourhood where the inverse disc coordinate is smooth. -/
theorem eventually_differentiableAt_discCoordinateInv_rotation
    (z : ℍ) (m : ℕ) [NeZero m] :
    ∀ᶠ u in 𝓝[≠] 0, ∀ ζ : rootsOfUnity m ℂ, DifferentiableAt ℂ
      (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) ((ζ.val : ℂ) * u) := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with u hu ζ
  rw [mem_ball_zero_iff] at hu
  apply (UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm
    z (ζ.val * u) ?_).differentiableAt
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_eq_one_of_mem_rootsOfUnity ζ.property, one_mul]
  exact hu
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
  obtain ⟨τ, hτ, hτdisc⟩ := exists_discCoordinateInv_lift z hv
  obtain ⟨τrot, hτrot, hτrotdisc⟩ := exists_discCoordinateInv_lift z hrot
  have heq : τrot = q • τ := by
    apply UpperHalfPlane.discCoordinate_injective z
    calc
      UpperHalfPlane.discCoordinate z τrot = (ζ.val : ℂ) * v := hτrotdisc
      _ = Subgroup.stabilizerRotation Γ z q • UpperHalfPlane.discCoordinate z τ := by
        rw [hτdisc]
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
  obtain ⟨τ, hτ, -⟩ := exists_discCoordinateInv_lift z hu
  rw [← hτ]
  exact (Matrix.ProjectiveSpecialLinearGroup.hasStrictDerivAt_coe_smul
    (q : PSL(2, ℝ)) τ).hasDerivAt.differentiableAt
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
  obtain ⟨τ, hτ, -⟩ := exists_discCoordinateInv_lift z hu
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
      (fun y ↦ F y ⬝ᵥ G y) (UpperHalfPlane.ofComplex
        (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) *
        deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u) 0 := by
  have hψ : AnalyticAt ℂ
      (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) 0 :=
    UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm z 0
      (Metric.mem_ball_self zero_lt_one)
  have hpair : AnalyticAt ℂ (fun u ↦
      F (UpperHalfPlane.ofComplex (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) ⬝ᵥ
        G (UpperHalfPlane.ofComplex (((z : ℂ) - conj (z : ℂ) * u) / (1 - u)))) 0 := by
    apply (Finset.analyticAt_sum Finset.univ fun i _ ↦ (hF i).mul (hG i)).congr
    exact Filter.Eventually.of_forall fun u ↦ by
      simp only [dotProduct, Finset.sum_apply, Pi.mul_apply]
  exact hpair.mul hψ.deriv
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
      (fun y ↦ F y ⬝ᵥ G y) (UpperHalfPlane.ofComplex
        (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) *
        deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u) 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ u in 𝓝[≠] 0,
      H (u ^ Nat.card (stabilizer (Γ.map sl2zToPSL2R) z)) *
          (Nat.card (stabilizer (Γ.map sl2zToPSL2R) z) : ℂ) *
          u ^ (Nat.card (stabilizer (Γ.map sl2zToPSL2R) z) - 1) =
        (fun y ↦ F y ⬝ᵥ G y) (UpperHalfPlane.ofComplex
          (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) *
          deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u := by
  apply exists_analyticAt_descendedCovector_nativeStabilizer
    (fun w ↦ (fun y ↦ F y ⬝ᵥ G y) (UpperHalfPlane.ofComplex w)) hg
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with u hu q
  rw [mem_ball_zero_iff] at hu
  obtain ⟨τ, hτ, -⟩ := exists_discCoordinateInv_lift z hu
  rw [← hτ, UpperHalfPlane.ofComplex_apply, UpperHalfPlane.ofComplex_apply]
  change (fun y ↦ F y ⬝ᵥ G y) (q • τ) *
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
        (fun y ↦ F y ⬝ᵥ G y) (UpperHalfPlane.ofComplex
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
        (fun y ↦ F y ⬝ᵥ G y) (UpperHalfPlane.ofComplex
          (((z : ℂ) - conj (z : ℂ) * u) / (1 - u))) *
          deriv (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)) u :=
  exists_analyticAt_descendedPairedScalar_effectiveImage_of_componentwise
    F G ρ hρ k hFtransform hGtransform
    (fun i ↦ analyticAt_comp_ofComplex_discCoordinateInv (fun τ ↦ F τ i) z (hF i))
    (fun i ↦ analyticAt_comp_ofComplex_discCoordinateInv (fun τ ↦ G τ i) z (hG i))
end Descent
section Obstruction
variable {C ι : Type*} [Fintype C] [Fintype ι] [DecidableEq ι]
/-- The effective-width weighted sum of the finite coefficient pairings at every cusp. -/
public noncomputable abbrev allCuspObstruction (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (a b : C → ℤ → ι → ℂ) : ℂ :=
  ∑ c, (width c : ℂ) * finiteCoefficientPairing (lowerF c) (lowerG c) (a c) (b c)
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
end Obstruction
end TauCeti.Terry
