/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.LaurentPairing
public import TauCeti.NumberTheory.ModularForms.WeakForm.WeightTwoDifferential
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.LevelOne.WeightTwoDifferential

/-!
# Full-group vector differentials and the finite constant-term pairing

Actual holomorphic vector functions of complementary integral weights give a meromorphic
one-form on the compactified full modular-group quotient. Opposite exponential gauges cancel.
Its unique cusp residue identifies the finite coefficient pairing over −N ≤ n ≤ 0, and the
native residue theorem forces that pairing to vanish. No scalar vanishing provider, supplied
chart system or finite-index vector endpoint is introduced.

The matrix gauge identities apply to arbitrary complex matrices, including nilpotent ones;
this does not prove the existence of an exponent or of admissible modular data. It does not
establish perfectness, principal-part reconstruction or sufficiency of the obstruction.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, Section 3.5, Proposition 3.4 and Theorem 3.5.
-/

public noncomputable section

open Complex Filter Matrix Matrix.ProjectiveSpecialLinearGroup ModularForm Set Topology
  UpperHalfPlane
open NormedSpace _root_.MulAction TauCeti.RiemannSurface
open _root_.Subgroup.CompactifiedQuotient TauCeti.ModularGroup
open scoped Manifold MatrixGroups

namespace TauCeti.Terry

/-- Package a holomorphic scalar with full-group slash invariance and a meromorphic cusp. -/
private theorem weakForm_certificate {H : ℍ → ℂ} (hhol : MDiff H)
    (hinv : ∀ γ : SL(2, ℤ), H ∣[(2 : ℤ)] γ = H)
    (hmero : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 H) 0) :
    IsWeakForm (⊤ : Subgroup SL(2, ℤ)) 2 H := by
  apply TauCeti.isWeakForm_iff_meromorphicAt_cuspFunction.mpr
  refine ⟨hhol, fun γ _ ↦ hinv γ, fun γ ↦ ?_⟩
  refine ⟨1, by omega, ?_, ?_⟩
  · simpa only [Subgroup.strictLevel_top, Nat.cast_one] using
      TauCeti.periodic_slash_comp_ofComplex (Γ := ⊤) (fun g _ ↦ hinv g) γ
  · simpa only [hinv γ, Nat.cast_one] using hmero

/-- Complementary full-group vector weights give a scalar weak weight-two form. -/
private theorem pairedScalar_weakForm_fullGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : SL(2, ℤ) → Matrix ι ι ℂ) (k : ℤ) (F G : ℍ → ι → ℂ)
    (hFhol : ∀ i, MDiff (fun τ ↦ F τ i)) (hGhol : ∀ i, MDiff (fun τ ↦ G τ i))
    (hFaut : ∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k) • ((ρ γ) *ᵥ F τ))
    (hGaut : ∀ (γ : SL(2, ℤ)) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (2 - k)) •
        ((((ρ γ))⁻¹)ᵀ *ᵥ G τ))
    (hmero : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 (fun τ ↦ F τ ⬝ᵥ G τ)) 0) :
    IsWeakForm (⊤ : Subgroup SL(2, ℤ)) 2 (fun τ ↦ F τ ⬝ᵥ G τ) := by
  apply weakForm_certificate
  · change MDiff (fun τ ↦ ∑ i, F τ i * G τ i)
    convert MDifferentiable.sum (t := Finset.univ) (fun i _ ↦ (hFhol i).mul (hGhol i)) using 1
    ext τ
    simp only [Finset.sum_apply, Pi.mul_apply]
  · intro γ
    funext τ
    have h := TauCeti.Terry.pairedScalar_mul_smulDeriv_effectiveImage
      F G ρ k hFaut hGaut ⟨sl2zToPSL2R γ, ⟨γ, rfl⟩⟩ τ
    -- Convert the actual effective-group covariance identity to the scalar SL₂ slash identity.
    change (F (sl2zToPSL2R γ • τ) ⬝ᵥ G (sl2zToPSL2R γ • τ)) *
      Matrix.ProjectiveSpecialLinearGroup.smulDeriv (sl2zToPSL2R γ) τ = F τ ⬝ᵥ G τ at h
    rw [UpperHalfPlane.sl2zToPSL2R_smul, sl2zToPSL2R_apply,
      Matrix.SpecialLinearGroup.smulDeriv_coe, Matrix.SpecialLinearGroup.mapGL_eq_toGL] at h
    simpa only [ModularForm.SL_slash_apply, _root_.zpow_neg, zpow_ofNat] using h
  · exact hmero

/-- Opposite exponential gauges give a meromorphic scalar cusp germ. -/
private theorem pairedScalar_cusp_meromorphic_of_gauges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (F G : ℍ → ι → ℂ) (U V : ℂ → ι → ℂ)
    (hU : ∀ i, _root_.MeromorphicAt (fun q ↦ U q i) 0)
    (hV : ∀ i, _root_.MeromorphicAt (fun q ↦ V q i) 0)
    (hF : ∀ᶠ z in Filter.comap Complex.im atTop,
      F (ofComplex z) = NormedSpace.exp ((2 * Real.pi * I * z / (1 : ℂ)) • A) *ᵥ
        U (Function.Periodic.qParam 1 z))
    (hG : ∀ᶠ z in Filter.comap Complex.im atTop,
      G (ofComplex z) = NormedSpace.exp (-((2 * Real.pi * I * z / (1 : ℂ)) • A)ᵀ) *ᵥ
        V (Function.Periodic.qParam 1 z)) :
    _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 (fun τ ↦ F τ ⬝ᵥ G τ)) 0 := by
  let U₀ : ℍ → ι → ℂ := fun τ ↦ U (Function.Periodic.qParam 1 τ)
  let V₀ : ℍ → ι → ℂ := fun τ ↦ V (Function.Periodic.qParam 1 τ)
  have hU₀ (i : ι) : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 (fun τ ↦ U₀ τ i)) 0 :=
    (hU i).congr ((TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
      (by norm_num : (0 : ℝ) < 1)).symm)
  have hV₀ (i : ι) : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 (fun τ ↦ V₀ τ i)) 0 :=
    (hV i).congr ((TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
      (by norm_num : (0 : ℝ) < 1)).symm)
  have hnorm : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 (fun τ ↦ U₀ τ ⬝ᵥ V₀ τ)) 0 := by
    have heqFn : (fun τ ↦ U₀ τ ⬝ᵥ V₀ τ) =
        ∑ i, (fun τ ↦ U₀ τ i) * (fun τ ↦ V₀ τ i) := by
      ext τ
      simp only [dotProduct, Finset.sum_apply, Pi.mul_apply]
    rw [heqFn]
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sum
      (s := Finset.univ) (fun i _ ↦ TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
        (hU₀ i) (hV₀ i))
  have hpair : UpperHalfPlane.cuspFunction 1 (fun τ ↦ F τ ⬝ᵥ G τ) =ᶠ[𝓝[≠] 0]
      (fun q ↦ U q ⬝ᵥ V q) := by
    exact TauCeti.Terry.cuspFunction_pairedScalar_eq_of_opposite_gauges A 1
      (by norm_num) (fun z ↦ F (ofComplex z)) (fun z ↦ G (ofComplex z)) U V hF hG
  have heq := TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
    (ψ := fun q ↦ U q ⬝ᵥ V q) (by norm_num : (0 : ℝ) < 1)
  exact hnorm.congr (hpair.trans heq.symm).symm

/-- Actual full-group vectors with opposite cusp gauges determine a meromorphic differential,
holomorphic in the interior, with the native pullback and normalized cusp coefficients. -/
theorem exists_pairedScalarDifferential_of_fullGroup_gauges
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : SL(2, ℤ) → Matrix ι ι ℂ)
    (k : ℤ) (A : Matrix ι ι ℂ) (F G : ℍ → ι → ℂ) (U V : ℂ → ι → ℂ)
    (hFhol : ∀ i, MDiff (fun τ ↦ F τ i)) (hGhol : ∀ i, MDiff (fun τ ↦ G τ i))
    (hFaut : ∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k) • ((ρ γ) *ᵥ F τ))
    (hGaut : ∀ (γ : SL(2, ℤ)) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (2 - k)) •
        ((((ρ γ))⁻¹)ᵀ *ᵥ G τ))
    (hU : ∀ i, _root_.MeromorphicAt (fun q ↦ U q i) 0)
    (hV : ∀ i, _root_.MeromorphicAt (fun q ↦ V q i) 0)
    (hF : ∀ᶠ z in Filter.comap Complex.im atTop,
      F (ofComplex z) = NormedSpace.exp ((2 * Real.pi * I * z / (1 : ℂ)) • A) *ᵥ
        U (Function.Periodic.qParam 1 z))
    (hG : ∀ᶠ z in Filter.comap Complex.im atTop,
      G (ofComplex z) = NormedSpace.exp (-((2 * Real.pi * I * z / (1 : ℂ)) • A)ᵀ) *ᵥ
        V (Function.Periodic.qParam 1 z))
:
    ∃ ω : OneForm psl2zToPSL2R.range.CompactifiedQuotient,
      (∀ x, ω.MeromorphicAt x) ∧
      (∀ q : orbitRel.Quotient psl2zToPSL2R.range ℍ, ω.HolomorphicAt (ofQuotient q)) ∧
      pullbackCoeff ω = (fun τ ↦ F τ ⬝ᵥ G τ) ∧
      ∀ D : psl2zToPSL2R.range.CuspDatum,
        ω.coeff (cuspChart D le_rfl) =ᶠ[𝓝[≠] 0]
          weightTwoCuspCoeff (fun τ ↦ F τ ⬝ᵥ G τ) D := by
  have hm := pairedScalar_cusp_meromorphic_of_gauges A F G U V hU hV hF hG
  have hw := pairedScalar_weakForm_fullGroup ρ k F G hFhol hGhol hFaut hGaut hm
  exact hw.exists_weightTwoDifferential

/-- The degree-zero-inclusive finite pairing of full-group vectors and their
inverse-transposed dual vanishes. The normalized dual coefficients have no negative powers. -/
theorem finiteCoefficientPairing_eq_zero_of_fullGroup_gauges
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : SL(2, ℤ) → Matrix ι ι ℂ)
    (k : ℤ) (A : Matrix ι ι ℂ) (F G : ℍ → ι → ℂ) (U V : ℂ → ι → ℂ)
    (N : ℕ) (a b : ℤ → ι → ℂ)
    (hFhol : ∀ i, MDiff (fun τ ↦ F τ i)) (hGhol : ∀ i, MDiff (fun τ ↦ G τ i))
    (hFaut : ∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k) • ((ρ γ) *ᵥ F τ))
    (hGaut : ∀ (γ : SL(2, ℤ)) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (2 - k)) •
        ((((ρ γ))⁻¹)ᵀ *ᵥ G τ))
    (hU : ∀ i, _root_.MeromorphicAt (fun q ↦ U q i) 0)
    (hV : ∀ i, _root_.MeromorphicAt (fun q ↦ V q i) 0)
    (hF : ∀ᶠ z in Filter.comap Complex.im atTop,
      F (ofComplex z) = NormedSpace.exp ((2 * Real.pi * I * z / (1 : ℂ)) • A) *ᵥ
        U (Function.Periodic.qParam 1 z))
    (hG : ∀ᶠ z in Filter.comap Complex.im atTop,
      G (ofComplex z) = NormedSpace.exp (-((2 * Real.pi * I * z / (1 : ℂ)) • A)ᵀ) *ᵥ
        V (Function.Periodic.qParam 1 z))
    (ha : ∀ n < -(N : ℤ), a n = 0) (hb : ∀ n < 0, b n = 0)
    (hcU : ∀ i n, (UpperHalfPlane.laurentQExpansion 1
      (fun τ ↦ U (Function.Periodic.qParam 1 τ) i)).coeff n = a n i)
    (hcV : ∀ i n, (UpperHalfPlane.laurentQExpansion 1
      (fun τ ↦ V (Function.Periodic.qParam 1 τ) i)).coeff n = b n i) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) 0, a n ⬝ᵥ b (-n) = 0 := by
  classical
  let U₀ : ℍ → ι → ℂ := fun τ ↦ U (Function.Periodic.qParam 1 τ)
  let V₀ : ℍ → ι → ℂ := fun τ ↦ V (Function.Periodic.qParam 1 τ)
  have hm := pairedScalar_cusp_meromorphic_of_gauges A F G U V hU hV hF hG
  have hw := pairedScalar_weakForm_fullGroup ρ k F G hFhol hGhol hFaut hGaut hm
  obtain ⟨ω, _, hhol, _, hcoeff⟩ := hw.exists_weightTwoDifferential
  have hres := OneForm.sum_residue_eq_zero_of_forall_notMem (ω := ω)
    {ofCusp cuspOrbitInfty} (by
      intro x hx
      cases x with
      | ofQuotient q => exact hhol q
      | ofCusp c =>
        exact (hx (Finset.mem_singleton.mpr (congrArg ofCusp (Subsingleton.elim c _)))).elim)
  have hzero : ω.residue (ofCusp cuspOrbitInfty) = 0 := by
    simpa only [Finset.sum_singleton] using hres
  rw [TauCeti.ModularGroup.residue_infty_eq_laurentQExpansion_coeff_zero (fun τ ↦ F τ ⬝ᵥ G τ) ω hm
    (hcoeff cuspDatumInfty)] at hzero
  have hμ : (1 / (2 * (Real.pi : ℂ) * I)) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have hcoeff₀ := (mul_eq_zero.mp hzero).resolve_left hμ
  have hpair : UpperHalfPlane.cuspFunction 1 (fun τ ↦ F τ ⬝ᵥ G τ) =ᶠ[𝓝[≠] 0]
      (fun q ↦ U q ⬝ᵥ V q) :=
    TauCeti.Terry.cuspFunction_pairedScalar_eq_of_opposite_gauges A 1
      (by norm_num) (fun z ↦ F (ofComplex z)) (fun z ↦ G (ofComplex z)) U V hF hG
  have heq := TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
    (ψ := fun q ↦ U q ⬝ᵥ V q) (by norm_num : (0 : ℝ) < 1)
  have hfinite :=
    TauCeti.Terry.laurentQExpansion_pairedScalar_coeff_zero_eq_finiteCoefficientPairing
    1 U₀ V₀ (-(N : ℤ)) 0 a b
    (fun i ↦ (hU i).congr ((TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
      (by norm_num : (0 : ℝ) < 1)).symm))
    (fun i ↦ (hV i).congr ((TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
      (by norm_num : (0 : ℝ) < 1)).symm)) ha hb hcU hcV
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_congr (hpair.trans heq.symm), hfinite] at hcoeff₀
  simpa only [TauCeti.Terry.finiteCoefficientPairing, neg_zero] using hcoeff₀

end TauCeti.Terry
