/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear.Bilinear
public import TauCeti.Analysis.PDE.YangMills.Rough.GaugeAction
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Characteristic numbers of rough connection potentials

Let `S` be a compact matrix structure group with Lie algebra `𝔤`, let `E` be a real inner product
space of dimension `d = 2k`, and let `f` be a `k`-linear form on `𝔤`. A potential `A` on an open set
`Ω ⊆ E` with weak curvature `F` has the **characteristic number**

`χ_f(A) = ∫_Ω f(F ∧ ⋯ ∧ F)`

(`TauCeti.CompactMatrixStructureGroup.characteristicNumber`). The integral of the form
`f(F ∧ ⋯ ∧ F)` of top degree is the Lebesgue integral of its value on an orthonormal basis `e` of
`E`, which fixes the orientation: orthonormal bases with the same orientation give the same number,
and those with opposite orientations give opposite numbers
(`TauCeti.CompactMatrixStructureGroup.characteristicNumber_eq_of_orientation_eq`,
`TauCeti.CompactMatrixStructureGroup.characteristicNumber_eq_neg_of_orientation_ne`). On `ℝ^{2k}`
the basis is the standard one.

If the curvature is in `L^{d/2} = L^k`, then the integral converges absolutely
(`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.integrableOn_bilinearWedgePow`), and
`|χ_f(A)| ≤ C_f ‖F‖ᵏ` for the `L^k` norm of `F`, where `C_f = (2k)! / 2ᵏ ‖f‖` for the operator norm
of `F`. The characteristic number is invariant under translations and dilations. If `f` is
`Ad(G)`-invariant, it is also invariant under gauge transformations of class `G^{2,d/2}_loc`.

In Chern–Weil theory `f` is moreover symmetric. The results of this file do not need this.

## Main definitions

* `TauCeti.CompactMatrixStructureGroup.characteristicNumber`: the number `χ_f(A)`, computed from
  any version of the curvature by
  `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.characteristicNumber_eq`.

## Main results

* `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.abs_characteristicNumber_le`: the bound
  by the `L^{d/2}` norm of the curvature.
* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.characteristicNumber_eq`: gauge
  invariance.
* `TauCeti.CompactMatrixStructureGroup.characteristicNumber_dilate`,
  `TauCeti.CompactMatrixStructureGroup.characteristicNumber_comp_add_right`: invariance under
  dilations and translations.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

namespace CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {k : ℕ}

open Classical in
/-- The **characteristic number** `χ_f(A) = ∫_Ω f(F ∧ ⋯ ∧ F)` on `Ω` of a potential `A` with values
in the Lie algebra of `S`, where `F` is the weak curvature of `A`, `f` is a `k`-linear form on the
Lie algebra, and the space has dimension `2 * k`. The top form `f(F ∧ ⋯ ∧ F)` is integrated for the
orientation of the orthonormal basis `e`.

It does not depend on the choice of `F` among the functions that agree almost everywhere
(`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.characteristicNumber_eq`). It is `0` by
convention if `A` has no weak curvature on `Ω` or the integral does not converge. -/
def characteristicNumber (Ω : Opens E) (e : OrthonormalBasis (Fin (2 * k)) ℝ E)
    (f : S.NormedLieAlgebra [×k]→L[ℝ] ℝ) (A : E → E →L[ℝ] S.NormedLieAlgebra)
    (μ : Measure E := by volume_tac) : ℝ :=
  if h : ∃ F, S.HasCurvatureOn Ω A F μ then
    ∫ x in Ω, f.bilinearWedgePow (h.choose x) e ∂μ else 0

variable {S} {μ : Measure E} {Ω Ω' : Opens E} {e e' : OrthonormalBasis (Fin (2 * k)) ℝ E}
  {f f' : S.NormedLieAlgebra [×k]→L[ℝ] ℝ} {A A' : E → E →L[ℝ] S.NormedLieAlgebra}
  {F F' : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

/-- The characteristic number of a potential without a weak curvature is `0`. -/
theorem characteristicNumber_eq_zero (h : ¬∃ F, S.HasCurvatureOn Ω A F μ) :
    S.characteristicNumber Ω e f A μ = 0 :=
  dite_eq_right h

variable [FiniteDimensional ℝ E]

/-- The density `f(F ∧ ⋯ ∧ F)` of a characteristic number is almost everywhere strongly
measurable. -/
theorem HasCurvatureOn.aestronglyMeasurable_bilinearWedgePow (h : S.HasCurvatureOn Ω A F μ)
    (e : OrthonormalBasis (Fin (2 * k)) ℝ E) (f : S.NormedLieAlgebra [×k]→L[ℝ] ℝ) :
    AEStronglyMeasurable (fun x => f.bilinearWedgePow (F x) e) (μ.restrict Ω) :=
  ((ContinuousAlternatingMap.apply ℝ E ℝ (e : Fin (2 * k) → E)).continuous.comp
    f.continuous_bilinearWedgePow).comp_aestronglyMeasurable h.aestronglyMeasurable

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
/-- **The pointwise bound** `|f(F ∧ ⋯ ∧ F)| ≤ (2k)! / 2ᵏ ‖f‖ ‖F‖ᵏ` for the value on an orthonormal
basis. -/
theorem abs_bilinearWedgePow_apply_le (e : OrthonormalBasis (Fin (2 * k)) ℝ E)
    (f : S.NormedLieAlgebra [×k]→L[ℝ] ℝ) (T : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) :
    |f.bilinearWedgePow T e| ≤ (2 * k).factorial / 2 ^ k * ‖f‖ * ‖T‖ ^ k := by
  have h := (f.bilinearWedgePow T).le_opNorm e
  simp only [e.norm_eq_one, Finset.prod_const_one, mul_one, Real.norm_eq_abs] at h
  exact h.trans (f.norm_bilinearWedgePow_le T)

/-- **Absolute convergence of the characteristic number**: if the curvature is in `L^k = L^{d/2}`,
then `f(F ∧ ⋯ ∧ F)` is integrable. -/
theorem HasCurvatureOn.integrableOn_bilinearWedgePow (h : S.HasCurvatureOn Ω A F μ)
    (hF : MemLp F k (μ.restrict Ω)) (hk : k ≠ 0) (e : OrthonormalBasis (Fin (2 * k)) ℝ E)
    (f : S.NormedLieAlgebra [×k]→L[ℝ] ℝ) :
    IntegrableOn (fun x => f.bilinearWedgePow (F x) e) Ω μ := by
  have hint := MemLp.integrable_norm_pow (f := F) hF hk
  exact (hint.const_mul ((2 * k).factorial / 2 ^ k * ‖f‖)).mono'
    (h.aestronglyMeasurable_bilinearWedgePow e f)
    (.of_forall fun x => abs_bilinearWedgePow_apply_le e f (F x))

variable [BorelSpace E]

/-- **The characteristic number is `∫_Ω f(F ∧ ⋯ ∧ F)`** for every version `F` of the curvature. -/
theorem HasCurvatureOn.characteristicNumber_eq (h : S.HasCurvatureOn Ω A F μ) :
    S.characteristicNumber Ω e f A μ = ∫ x in Ω, f.bilinearWedgePow (F x) e ∂μ := by
  have h' : ∃ F, S.HasCurvatureOn Ω A F μ := ⟨F, h⟩
  rw [characteristicNumber, dite_eq_left h']
  exact integral_congr_ae ((h'.choose_spec.ae_eq h).mono fun x hx => by simp only [hx])

/-- The characteristic number only depends on the almost-everywhere class of the potential. -/
theorem characteristicNumber_congr_ae (h : A =ᵐ[μ.restrict Ω] A') :
    S.characteristicNumber Ω e f A μ = S.characteristicNumber Ω e f A' μ := by
  by_cases hF : ∃ F, S.HasCurvatureOn Ω A F μ
  · obtain ⟨F, hF⟩ := hF
    rw [hF.characteristicNumber_eq, (hF.congr_ae h).characteristicNumber_eq]
  · rw [characteristicNumber_eq_zero hF, characteristicNumber_eq_zero]
    exact fun ⟨F, hF'⟩ => hF ⟨F, hF'.congr_ae h.symm⟩

/-- A potential with zero curvature has characteristic number `0`. -/
theorem HasCurvatureOn.characteristicNumber_eq_zero (h : S.HasCurvatureOn Ω A 0 μ) (hk : k ≠ 0) :
    S.characteristicNumber Ω e f A μ = 0 := by
  simp [h.characteristicNumber_eq, f.bilinearWedgePow_zero hk]

/-- The zero potential has characteristic number `0`. -/
theorem characteristicNumber_zero (hk : k ≠ 0) : S.characteristicNumber Ω e f 0 μ = 0 :=
  hasCurvatureOn_zero.characteristicNumber_eq_zero hk

/-- The characteristic number is homogeneous in the multilinear form. -/
@[simp]
theorem characteristicNumber_smul_left (c : ℝ) :
    S.characteristicNumber Ω e (c • f) A μ = c * S.characteristicNumber Ω e f A μ := by
  by_cases hF : ∃ F, S.HasCurvatureOn Ω A F μ
  · obtain ⟨F, hF⟩ := hF
    simp [hF.characteristicNumber_eq, integral_const_mul]
  · simp [CompactMatrixStructureGroup.characteristicNumber_eq_zero hF]

/-- The characteristic number changes sign with the multilinear form. -/
@[simp]
theorem characteristicNumber_neg_left :
    S.characteristicNumber Ω e (-f) A μ = -S.characteristicNumber Ω e f A μ := by
  rw [← neg_one_smul ℝ f, characteristicNumber_smul_left, neg_one_mul]

/-- The characteristic number of a potential with curvature in `L^{d/2}` is additive in the
multilinear form. -/
theorem HasCurvatureOn.characteristicNumber_add_left (h : S.HasCurvatureOn Ω A F μ)
    (hF : MemLp F k (μ.restrict Ω)) (hk : k ≠ 0) :
    S.characteristicNumber Ω e (f + f') A μ =
      S.characteristicNumber Ω e f A μ + S.characteristicNumber Ω e f' A μ := by
  simp only [h.characteristicNumber_eq, ContinuousMultilinearMap.add_bilinearWedgePow,
    _root_.add_apply]
  exact integral_add (h.integrableOn_bilinearWedgePow hF hk e f)
    (h.integrableOn_bilinearWedgePow hF hk e f')

/-- **The characteristic number is bounded by the critical norm of the curvature**:
`|χ_f(A)| ≤ (2k)! / 2ᵏ ‖f‖ ‖F‖ᵏ`, with the `L^k = L^{d/2}` norm of the operator norm of `F`. -/
theorem HasCurvatureOn.abs_characteristicNumber_le (h : S.HasCurvatureOn Ω A F μ)
    (hF : MemLp F k (μ.restrict Ω)) (hk : k ≠ 0) :
    |S.characteristicNumber Ω e f A μ| ≤
      (2 * k).factorial / 2 ^ k * ‖f‖ * lpNorm F k (μ.restrict Ω) ^ k := by
  have hint := MemLp.integrable_norm_pow (f := F) hF hk
  rw [h.characteristicNumber_eq, lpNorm_natCast_pow_eq_integral_norm_pow h.aestronglyMeasurable hk,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hint.const_mul _) (.of_forall fun x => ?_)
  exact abs_bilinearWedgePow_apply_le e f (F x)

/-- **The bound of the characteristic number in terms of `|F|`**:
`|χ_f(A)| ≤ (2k)! / 2ᵏ ‖f‖ (√2 ‖|F|‖)ᵏ`, with the `L^k = L^{d/2}` norm of
`|F| = (½ ∑_{i,j} |F_{ij}|²)^{1/2}`. -/
theorem HasCurvatureOn.abs_characteristicNumber_le_sqrt_half_bilinearHilbertSchmidtEnergy
    (h : S.HasCurvatureOn Ω A F μ) (hF : MemLp F k (μ.restrict Ω)) (hk : k ≠ 0) :
    |S.characteristicNumber Ω e f A μ| ≤ (2 * k).factorial / 2 ^ k * ‖f‖ *
      (√2 * lpNorm (fun x => √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) k
        (μ.restrict Ω)) ^ k := by
  refine (h.abs_characteristicNumber_le hF hk).trans ?_
  have hle : lpNorm F k (μ.restrict Ω) ≤
      √2 * lpNorm (fun x => √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) k (μ.restrict Ω) := by
    refine lpNorm_le_mul_lpNorm_of_ae_le_mul (Real.sqrt_nonneg _)
      hF.sqrt_half_bilinearHilbertSchmidtEnergy (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul zero_le_two,
      mul_inv_cancel_left₀ two_ne_zero]
    exact Real.le_sqrt_of_sq_le (F x).sq_norm_le_bilinearHilbertSchmidtEnergy
  gcongr
  exact lpNorm_nonneg

/-! ### The orientation -/

/-- **Orthonormal bases with the same orientation give the same characteristic number.** -/
theorem characteristicNumber_eq_of_orientation_eq
    (h : e.toBasis.orientation = e'.toBasis.orientation) :
    S.characteristicNumber Ω e f A μ = S.characteristicNumber Ω e' f A μ := by
  by_cases hF : ∃ F, S.HasCurvatureOn Ω A F μ
  · obtain ⟨F, hF⟩ := hF
    rw [hF.characteristicNumber_eq, hF.characteristicNumber_eq]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h' := congrArg (· e') ((f.bilinearWedgePow (F x)).toAlternatingMap.eq_smul_basis_det
      e.toBasis)
    simpa [e.det_to_matrix_orthonormalBasis_of_same_orientation e' h] using h'.symm
  · simp [CompactMatrixStructureGroup.characteristicNumber_eq_zero hF]

/-- **Reversing the orientation changes the sign of the characteristic number.** -/
theorem characteristicNumber_eq_neg_of_orientation_ne
    (h : e.toBasis.orientation ≠ e'.toBasis.orientation) :
    S.characteristicNumber Ω e' f A μ = -S.characteristicNumber Ω e f A μ := by
  by_cases hF : ∃ F, S.HasCurvatureOn Ω A F μ
  · obtain ⟨F, hF⟩ := hF
    rw [hF.characteristicNumber_eq, hF.characteristicNumber_eq, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h' := congrArg (· e') ((f.bilinearWedgePow (F x)).toAlternatingMap.eq_smul_basis_det
      e.toBasis)
    simpa [e.det_to_matrix_orthonormalBasis_of_opposite_orientation e' h] using h'
  · simp [CompactMatrixStructureGroup.characteristicNumber_eq_zero hF]

/-! ### Invariance -/

section HaarMeasure

variable [μ.IsAddHaarMeasure]

/-- **The characteristic number is invariant under translations**: that of `x ↦ A (x + b)` on
`Ω - b` is that of `A` on `Ω`. -/
theorem characteristicNumber_comp_add_right {b : E} (hΩ : (Ω' : Set E) = (· + b) ⁻¹' Ω) :
    S.characteristicNumber Ω' e f (fun x => A (x + b)) μ = S.characteristicNumber Ω e f A μ := by
  by_cases hF : ∃ F, S.HasCurvatureOn Ω A F μ
  · obtain ⟨F, hF⟩ := hF
    rw [hF.characteristicNumber_eq, (hF.comp_add_right hΩ.subset).characteristicNumber_eq, hΩ]
    exact (measurePreserving_add_right μ b).setIntegral_preimage_emb
      (measurableEmbedding_addRight b) (fun x => f.bilinearWedgePow (F x) e) Ω
  · rw [CompactMatrixStructureGroup.characteristicNumber_eq_zero hF,
      CompactMatrixStructureGroup.characteristicNumber_eq_zero
        (mt (exists_hasCurvatureOn_comp_add_right_iff hΩ).1 hF)]

/-- **The characteristic number is invariant under dilations**: that of `x ↦ c A(c x)` on `c⁻¹ Ω`
is that of `A` on `Ω`, for every `c ≠ 0`. The density `f(F ∧ ⋯ ∧ F)` scales by `c^{2k} = c^d`. -/
theorem characteristicNumber_dilate {c : ℝ} (hc : c ≠ 0) (hΩ : (Ω' : Set E) = (c • ·) ⁻¹' Ω) :
    S.characteristicNumber Ω' e f (fun x => c • A (c • x)) μ =
      S.characteristicNumber Ω e f A μ := by
  by_cases hF : ∃ F, S.HasCurvatureOn Ω A F μ
  · obtain ⟨F, hF⟩ := hF
    rw [hF.characteristicNumber_eq, (hF.dilate hΩ.subset).characteristicNumber_eq, hΩ]
    have h := Measure.setIntegral_comp_add_smul μ (fun x => f.bilinearWedgePow (F x) e) 0 c Ω
    simp only [zero_add, finrank_eq_card_basis e.toBasis, Fintype.card_fin, smul_eq_mul] at h
    simp only [ContinuousMultilinearMap.bilinearWedgePow_smul, _root_.smul_apply, smul_eq_mul,
      integral_const_mul]
    rw [h, ← mul_assoc, ← pow_mul, abs_inv, abs_of_nonneg ((even_two_mul k).pow_nonneg c),
      mul_inv_cancel₀ (pow_ne_zero _ hc), one_mul]
  · rw [CompactMatrixStructureGroup.characteristicNumber_eq_zero hF,
      CompactMatrixStructureGroup.characteristicNumber_eq_zero
        (mt (exists_hasCurvatureOn_dilate_iff hc hΩ).1 hF)]

end HaarMeasure

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For an `Ad(g)`-invariant form `f`, replacing `T` by `Ad(g) T` does not change
`f(T ∧ ⋯ ∧ T)`. -/
theorem bilinearWedgePow_eq_of_forall_eq_Ad {g : S.group}
    (hf : ∀ X : Fin k → S.NormedLieAlgebra, f (fun i ↦ S.Ad g (X i)) = f X)
    {T T' : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hT : ∀ v w, T' v w = S.Ad g (T v w)) :
    f.bilinearWedgePow T' = f.bilinearWedgePow T := by
  have hT' : T' = ContinuousLinearMap.compL ℝ E _ _
      (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L T := by
    ext1 v; ext1 w
    simp [hT]
  have hAd : f.compContinuousLinearMap (fun _ ↦
      (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap) = f :=
    ContinuousMultilinearMap.ext fun X ↦ by simpa using hf X
  rw [hT', f.bilinearWedgePow_compL_comp, hAd]

/-- **The characteristic number of an `Ad(g)`-invariant form is invariant under the constant gauge
transformation `g`.** -/
theorem characteristicNumber_Ad {g : S.group}
    (hf : ∀ X : Fin k → S.NormedLieAlgebra, f (fun i ↦ S.Ad g (X i)) = f X) :
    S.characteristicNumber Ω e f
        (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ =
      S.characteristicNumber Ω e f A μ := by
  by_cases hF : ∃ F, S.HasCurvatureOn Ω A F μ
  · obtain ⟨F, hF⟩ := hF
    rw [hF.characteristicNumber_eq, (hF.Ad g).characteristicNumber_eq]
    exact integral_congr_ae (.of_forall fun x =>
      congrArg (· e) (bilinearWedgePow_eq_of_forall_eq_Ad hf fun v w => by simp))
  · rw [CompactMatrixStructureGroup.characteristicNumber_eq_zero hF,
      CompactMatrixStructureGroup.characteristicNumber_eq_zero
        (mt (exists_hasCurvatureOn_Ad_iff g).1 hF)]

/-- **Gauge invariance of characteristic numbers.** Let `f` be an `Ad(G)`-invariant form. In
dimension at least three, a gauge transformation `O` of class `G^{2,d/2}_loc` does not change the
characteristic number `χ_f` of a rough potential. -/
theorem IsGaugeTransformOn.characteristicNumber_eq [μ.IsAddHaarMeasure] {O : E → Matrix n n ℂ}
    (h : S.IsGaugeTransformOn Ω O A A' μ) (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ)
    (hd : 3 ≤ finrank ℝ E) (hA : S.IsRoughPotential Ω A μ)
    (hf : ∀ (g : S.group) (X : Fin k → S.NormedLieAlgebra), f (fun i ↦ S.Ad g (X i)) = f X) :
    S.characteristicNumber Ω e f A' μ = S.characteristicNumber Ω e f A μ := by
  obtain ⟨F, hF⟩ := hA.exists_hasCurvatureOn
  obtain ⟨F', hF'⟩ := (h.isRoughPotential hO hd hA).exists_hasCurvatureOn
  rw [hF.characteristicNumber_eq, hF'.characteristicNumber_eq]
  refine integral_congr_ae ((h.ae_exists_curvature_eq_Ad hO hd hA hF hF').mono ?_)
  rintro x ⟨g, -, hx⟩
  exact congrArg (· e) (bilinearWedgePow_eq_of_forall_eq_Ad (hf g) hx)

end CompactMatrixStructureGroup

end TauCeti
