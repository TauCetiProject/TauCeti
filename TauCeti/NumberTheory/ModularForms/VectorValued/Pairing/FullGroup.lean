/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.Pairing.Laurent
public import TauCeti.NumberTheory.ModularForms.WeakForm.WeightTwoDifferential.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.LevelOne.WeightTwoDifferential

/-!
# Full-group vector differentials and the finite constant-term pairing

Actual holomorphic vector functions of complementary integral weights give a meromorphic
one-form on the compactified full modular-group quotient. Opposite exponential gauges cancel.
Its unique cusp residue identifies the finite coefficient pairing over −N ≤ n ≤ 0, and the
native residue theorem forces that pairing to vanish.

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

namespace TauCeti.VectorValuedModularForm

/-- Complementary full-group vector weights give a scalar weak weight-two form. -/
private theorem isWeakForm_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : SL(2, ℤ) → Matrix ι ι ℂ) (k : ℤ) (F G : ℍ → ι → ℂ)
    (hFhol : ∀ i, MDiff (fun τ ↦ F τ i)) (hGhol : ∀ i, MDiff (fun τ ↦ G τ i))
    (hFaut : ∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k) • ((ρ γ) *ᵥ F τ))
    (hGaut : ∀ (γ : SL(2, ℤ)) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (2 - k)) •
        ((((ρ γ))⁻¹)ᵀ *ᵥ G τ))
    (hmero : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 (fun τ ↦ F τ ⬝ᵥ G τ)) 0) :
    IsWeakForm (⊤ : Subgroup SL(2, ℤ)) 2 (fun τ ↦ F τ ⬝ᵥ G τ) := by
  apply TauCeti.isWeakForm_top_of_meromorphicAt_cuspFunction
  · simpa only [dotProduct, Finset.sum_fn, Finset.sum_apply, Pi.mul_apply] using
      MDifferentiable.sum (t := Finset.univ) (fun i _ ↦ (hFhol i).mul (hGhol i))
  · exact dotProduct_slash_eq F G ρ k hFaut hGaut
  · exact hmero

/-- Opposite exponential gauges give a meromorphic scalar cusp germ. -/
private theorem meromorphicAt_cuspFunction_dotProduct_of_exp_gauges {ι : Type*}
    [Fintype ι] [DecidableEq ι]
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
  have hpair : UpperHalfPlane.cuspFunction 1 (fun τ ↦ F τ ⬝ᵥ G τ) =ᶠ[𝓝[≠] 0]
      (fun q ↦ U q ⬝ᵥ V q) := by
    exact TauCeti.VectorValuedModularForm.cuspFunction_dotProduct_eventuallyEq_of_exp_gauges A 1
      (by norm_num) (fun z ↦ F (ofComplex z)) (fun z ↦ G (ofComplex z)) U V hF hG
  exact (MeromorphicAt.fun_sum fun i _ ↦ (hU i).mul (hV i)).congr
    (by simpa only [dotProduct, Pi.mul_apply] using hpair.symm)

/-- Actual full-group vectors with opposite cusp gauges determine a meromorphic differential,
holomorphic in the interior, with the native pullback and normalized cusp coefficients. -/
theorem exists_oneForm_pullbackCoeff_eq_dotProduct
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
  have hm := meromorphicAt_cuspFunction_dotProduct_of_exp_gauges A F G U V hU hV hF hG
  have hw := isWeakForm_dotProduct ρ k F G hFhol hGhol hFaut hGaut hm
  exact hw.exists_weightTwoDifferential

/-- Assume full-group vectors have opposite exponential cusp gauges with meromorphic normalized
parts, whose coefficients `a` and `b` vanish below `-N` and below `0`, respectively.
Then the degree-zero-inclusive pairing over `-N ≤ n ≤ 0` vanishes. -/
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
  have hm := meromorphicAt_cuspFunction_dotProduct_of_exp_gauges A F G U V hU hV hF hG
  have hw := isWeakForm_dotProduct ρ k F G hFhol hGhol hFaut hGaut hm
  obtain ⟨ω, _, hhol, _, hcoeff⟩ := hw.exists_weightTwoDifferential
  have hzero := TauCeti.ModularGroup.residue_infty_eq_zero ω hhol
  rw [TauCeti.ModularGroup.residue_infty_eq_laurentQExpansion_coeff_zero (fun τ ↦ F τ ⬝ᵥ G τ) ω hm
    (hcoeff cuspDatumInfty)] at hzero
  have hμ : (1 / (2 * (Real.pi : ℂ) * I)) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have hcoeff₀ := (mul_eq_zero.mp hzero).resolve_left hμ
  have hpair : UpperHalfPlane.cuspFunction 1 (fun τ ↦ F τ ⬝ᵥ G τ) =ᶠ[𝓝[≠] 0]
      (fun q ↦ U q ⬝ᵥ V q) :=
    TauCeti.VectorValuedModularForm.cuspFunction_dotProduct_eventuallyEq_of_exp_gauges A 1
      (by norm_num) (fun z ↦ F (ofComplex z)) (fun z ↦ G (ofComplex z)) U V hF hG
  have heq := TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
    (ψ := fun q ↦ U q ⬝ᵥ V q) (by norm_num : (0 : ℝ) < 1)
  have hfinite :=
    TauCeti.VectorValuedModularForm.laurentQExpansion_dotProduct_coeff_zero
    1 U₀ V₀ (-(N : ℤ)) 0 a b
    (fun i ↦ (hU i).congr ((TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
      (by norm_num : (0 : ℝ) < 1)).symm))
    (fun i ↦ (hV i).congr ((TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
      (by norm_num : (0 : ℝ) < 1)).symm)) ha hb hcU hcV
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_congr (hpair.trans heq.symm), hfinite] at hcoeff₀
  simpa only [TauCeti.VectorValuedModularForm.finiteCoefficientPairing, neg_zero] using hcoeff₀

end TauCeti.VectorValuedModularForm
