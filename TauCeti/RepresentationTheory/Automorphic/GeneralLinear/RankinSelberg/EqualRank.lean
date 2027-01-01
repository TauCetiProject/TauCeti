/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.RankinSelberg.EqualRank
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.Whittaker
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.RankinSelberg.Unfolding
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant
import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.FourierExpansion

/-!
# The global Rankin–Selberg integral of `GLₙ × GLₙ`

Let `K` be a number field with adeles `𝔸` and let `ψ` be a nontrivial continuous character of `𝔸`
trivial on `K`. For a cuspidal function `φ` and a function `φ'` on `GLₙ(𝔸)`, both left invariant
under `GLₙ(K)`, and a function `Φ` on `𝔸ⁿ`, the main result is

`∫_{GLₙ(K) \ GLₙ(𝔸)} φ(g) φ'(g) (∑_{ξ ∈ Kⁿ ∖ {0}} Φ(ξ g)) |det g| ^ s dg
  = ∫_{N(𝔸) \ GLₙ(𝔸)} W_φ(g) W'_φ'(g) Φ(eₙ g) |det g| ^ s dg`,

up to the volume of `N(K) \ N(𝔸)`, where `W_φ` and `W'_φ'` are the Whittaker coefficients for `ψ`
and `ψ⁻¹`, and `eₙ g` is the last row of `g`. The right side is the integral
`TauCeti.RankinSelberg.equalRankIntegral`, which is used over local fields, here over `𝔸`.

The factor `|det g| ^ s ∑_ξ Φ(ξ g)` on the left is the theta series whose integral over the centre
is the mirabolic Eisenstein series (`TauCeti.GlobalNumberFields.mirabolicEisenstein`). So the left
side is the integral of `φ φ'` against that series, before the integration over the centre is
separated. This last step is not carried out here.

For the proof, the vectors `ξ` are the last rows of the elements of `GLₙ(K)`. The sum over `ξ` and
the Fourier expansion of `φ`, over `Nₙ₋₁(K) \ GLₙ₋₁(K)`, combine to the sum over `γ` in
`N(K) \ GLₙ(K)` of `W_φ(γ g) Φ(eₙ γ g)`, which is then unfolded
(`TauCeti.GlobalNumberFields.integral_tsum_map_out_mul_of_isWhittakerFunction`).

The absolute convergence of the unfolded integral is a hypothesis. It is known for cusp forms,
Schwartz–Bruhat functions `Φ` and large `Re s`, and is not proved in this file.

## Main results

* `TauCeti.GlobalNumberFields.integral_mul_tsum_eq_equalRankIntegral`: the unfolding of the global
  integral for `m = n`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 5.
-/

public section

open Matrix Matrix.GeneralLinearGroup NumberField MeasureTheory MeasureTheory.Measure
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {ψ : AddChar 𝔸[K] Circle}
  {φ φ' : GL (Fin (n + 1)) 𝔸[K] → ℂ} {Φ : (Fin (n + 1) → 𝔸[K]) → ℂ}

/-- The last row of `γ g` is `ξ g`, for the last row `ξ` of a matrix `γ` over `K`. -/
private theorem row_last_map_mul (γ : GL (Fin (n + 1)) K) (g : GL (Fin (n + 1)) 𝔸[K]) :
    (map (algebraMap K 𝔸[K]) γ * g : GL (Fin (n + 1)) 𝔸[K]).val.row (Fin.last n) =
      (algebraMap K 𝔸[K] ∘ γ.val.row (Fin.last n)) ᵥ* g.val := by
  rw [Units.val_mul, row_mul_eq_vecMul_row]
  rfl

/-- The value at `γ g` of a left `N(K)`-invariant function, for the representative `γ` of the coset
in `N(K) \ GLₙ(K)` with last row `ξ` and remaining coset `p`. -/
private theorem apply_map_out_lastRowEquiv_mul {X : Type*} {f : GL (Fin (n + 1)) 𝔸[K] → X}
    (hf : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      f (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = f g)
    {t : {ξ : Fin (n + 1) → K // ξ ≠ 0} → GL (Fin (n + 1)) K}
    (ht : ∀ ξ, (t ξ).val.row (Fin.last n) = ξ) (p : UpperUnitriangularQuotient (Fin n) K) (ξ)
    (g : GL (Fin (n + 1)) 𝔸[K]) :
    f (map (algebraMap K 𝔸[K]) (UpperUnitriangularQuotient.lastRowEquiv t ht (p, ξ)).out * g) =
      f (leftCornerGL (map (algebraMap K 𝔸[K]) p.out) 0 * (map (algebraMap K 𝔸[K]) (t ξ) * g)) := by
  obtain ⟨u, hu, h⟩ := UpperUnitriangularQuotient.mk_eq_mk_iff.1
    ((Quotient.out_eq _).trans (by rw [← UpperUnitriangularQuotient.lastRowEquiv_mk t ht p.out ξ,
      Quotient.out_eq]))
  rw [← h, map_mul, map_mul, mul_assoc, mul_assoc, ← UpperUnitriangularGroup.coe_map _ ⟨u, hu⟩, hf]
  simp [Function.comp_def, ← Pi.zero_def]

/-- **The sum over `N(K) \ GLₙ(K)` as a sum over the last rows**: `∑_γ W_φ(γ g) Φ(eₙ γ g)` is
`φ(g) ∑_ξ Φ(ξ g)`, by the Fourier expansion of `φ` at the points `γ g`. -/
private theorem tsum_whittakerCoefficient_mul_row (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : ∀ (γ : GL (Fin (n + 1)) K) g, φ (map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (hcusp : HasVanishingConstantTerms φ) (g : GL (Fin (n + 1)) 𝔸[K])
    (hsum : Summable fun p : UpperUnitriangularQuotient (Fin (n + 1)) K ↦
      whittakerCoefficient ψ φ (map (algebraMap K 𝔸[K]) p.out * g) *
        Φ ((map (algebraMap K 𝔸[K]) p.out * g : GL (Fin (n + 1)) 𝔸[K]).val.row (Fin.last n))) :
    ∑' p : UpperUnitriangularQuotient (Fin (n + 1)) K,
      whittakerCoefficient ψ φ (map (algebraMap K 𝔸[K]) p.out * g) *
        Φ ((map (algebraMap K 𝔸[K]) p.out * g : GL (Fin (n + 1)) 𝔸[K]).val.row (Fin.last n)) =
      φ g * ∑' ξ : {ξ : Fin (n + 1) → K // ξ ≠ 0}, Φ ((algebraMap K 𝔸[K] ∘ ξ.val) ᵥ* g.val) := by
  have hφm := IsLeftMirabolicInvariant.of_forall hφ
  choose t ht using fun ξ : {ξ : Fin (n + 1) → K // ξ ≠ 0} ↦
    exists_row_eq_of_ne_zero ξ.property (Fin.last n)
  set e := UpperUnitriangularQuotient.lastRowEquiv t ht
  -- the terms, indexed by the remaining coset and the last row
  have hterm (p : UpperUnitriangularQuotient (Fin n) K) (ξ) :
      whittakerCoefficient ψ φ (map (algebraMap K 𝔸[K]) (e (p, ξ)).out * g) *
          Φ ((map (algebraMap K 𝔸[K]) (e (p, ξ)).out * g : GL (Fin (n + 1)) 𝔸[K]).val.row
            (Fin.last n)) =
        whittakerCoefficient ψ φ (leftCornerGL (map (algebraMap K 𝔸[K]) p.out) 0 *
          (map (algebraMap K 𝔸[K]) (t ξ) * g)) * Φ ((algebraMap K 𝔸[K] ∘ ξ.val) ᵥ* g.val) := by
    have hrow : (leftCornerGL (map (algebraMap K 𝔸[K]) p.out) 0 *
        (map (algebraMap K 𝔸[K]) (t ξ) * g)).val.row (Fin.last n) =
        (algebraMap K 𝔸[K] ∘ ξ.val) ᵥ* g.val := by
      rw [← ht ξ, ← row_last_map_mul]
      exact funext fun j ↦ coe_leftCornerGL_mul_apply_last ..
    rw [← hrow]
    refine apply_map_out_lastRowEquiv_mul (f := fun g ↦
      whittakerCoefficient ψ φ g * Φ (g.val.row (Fin.last n))) (fun γ g ↦ ?_) ht p ξ g
    rw [whittakerCoefficient_upperUnitriangularGroupMap_mul hK hφm.upperUnitriangularGroupMap_mul,
      Units.val_mul, UpperUnitriangularGroup.row_coe_mul_of_isTop _ _ Fin.le_last]
  have hsum' := (e.summable_iff.2 hsum).prod_symm
  rw [← e.tsum_eq, ← (Equiv.prodComm _ _).tsum_eq]
  refine (hsum'.tsum_prod.trans (tsum_congr fun ξ ↦ ?_)).trans tsum_mul_left
  have hξ := hsum'.prod_factor ξ
  simp only [Function.comp_apply, Prod.swap_prod_mk, hterm] at hξ ⊢
  rw [tsum_mul_right]
  obtain h0 | h0 := eq_or_ne (Φ ((algebraMap K 𝔸[K] ∘ ξ.val) ᵥ* g.val)) 0
  · rw [h0, mul_zero, mul_zero]
  rw [summable_mul_right_iff h0] at hξ
  rw [(hasSum_whittakerCoefficient hψ h1 hK hc hφm hcusp Quotient.out_eq _ hξ).tsum_eq, hφ]

variable (μ : Measure (GL (Fin (n + 1)) 𝔸[K])) [μ.IsHaarMeasure]
  (ν : Measure (upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])) [ν.IsHaarMeasure]

/-- **Unfolding the global Rankin–Selberg integral of `GLₙ × GLₙ`.** Let `ψ` be a nontrivial
continuous character of `𝔸` trivial on `K`. Let `φ` be continuous, left invariant under `GLₙ(K)` and
with vanishing constant terms, let `φ'` be measurable and left invariant under `GLₙ(K)`, and let `Φ`
be a measurable function on `𝔸ⁿ`. Then
`∫_{GLₙ(K) \ GLₙ(𝔸)} φ(g) φ'(g) (∑_{ξ ∈ Kⁿ ∖ {0}} Φ(ξ g)) |det g| ^ s dg`
is the volume of `N(K) \ N(𝔸)` times the integral over `N(𝔸) \ GLₙ(𝔸)` of
`W_φ(g) W'_φ'(g) Φ(eₙ g) |det g| ^ s`, if the integral over `N(𝔸) \ GLₙ(𝔸)` of
`|W_φ(g) Φ(eₙ g) |det g| ^ s| ∫_{N(K) \ N(𝔸)} |φ'(u g)| du` is finite. -/
theorem integral_mul_tsum_eq_equalRankIntegral (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : ∀ (γ : GL (Fin (n + 1)) K) g, φ (map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (hcusp : HasVanishingConstantTerms φ) (hφ'm : Measurable φ')
    (hφ' : ∀ (γ : GL (Fin (n + 1)) K) g, φ' (map (algebraMap K 𝔸[K]) γ * g) = φ' g)
    (hΦ : Measurable Φ) (s : ℂ)
    (hfin : ∫⁻ q, ‖whittakerCoefficient ψ φ q.out * Φ (q.out.val.row (Fin.last n)) *
        ((absDet q.out : ℝ) : ℂ) ^ s‖ₑ *
      ∫⁻ u in upperUnitriangularFundamentalDomain K (Fin (n + 1)), ‖φ' (u * q.out)‖ₑ ∂ν
        ∂ν.quotientMeasure μ ≠ ∞) :
    ∫ q, φ q.out * φ' q.out *
        (∑' ξ : {ξ : Fin (n + 1) → K // ξ ≠ 0}, Φ ((algebraMap K 𝔸[K] ∘ ξ.val) ᵥ* q.out.val)) *
        ((absDet q.out : ℝ) : ℂ) ^ s
        ∂(count : Measure (map (n := Fin (n + 1)) (algebraMap K 𝔸[K])).range).quotientMeasure μ =
      ν.real (upperUnitriangularFundamentalDomain K (Fin (n + 1))) *
        RankinSelberg.equalRankIntegral (ν.quotientMeasure μ)
          (whittakerCoefficient ψ φ) (whittakerCoefficient ψ⁻¹ φ') Φ s := by
  have hWφ := isWhittakerFunction_whittakerCoefficient hK
    (IsLeftMirabolicInvariant.of_forall hφ).upperUnitriangularGroupMap_mul
  have hWΦ := hWφ.mul_of_invariant (F := fun g ↦ Φ (g.val.row (Fin.last n))) fun u g ↦ by
    rw [Units.val_mul, UpperUnitriangularGroup.row_coe_mul_of_isTop u _ Fin.le_last]
  have hW := hWΦ.mul_of_invariant (F := fun g ↦ ((absDet g : ℝ) : ℂ) ^ s) fun u g ↦ by simp
  have hWm : Measurable fun g : GL (Fin (n + 1)) 𝔸[K] ↦ whittakerCoefficient ψ φ g *
      Φ (g.val.row (Fin.last n)) * ((absDet g : ℝ) : ℂ) ^ s := by
    simp only [absDet_eq_ideleNorm_det]
    have hrow : Measurable fun g : GL (Fin (n + 1)) 𝔸[K] ↦ g.val.row (Fin.last n) :=
      (GeneralLinearGroup.continuous_apply _ continuous_id (Fin.last n)).measurable
    exact ((continuous_whittakerCoefficient hψ hc).measurable.mul (hΦ.comp hrow)).mul
      (continuous_ideleNorm_det_cpow s).measurable
  have h := integral_tsum_map_out_mul_of_isWhittakerFunction μ ν hK hW hWm hφ' hφ'm hfin
  rw [RankinSelberg.equalRankIntegral_def]
  refine Eq.trans (integral_congr_ae ?_) (h.trans ?_)
  · filter_upwards [ae_summable_norm_map_out_mul_of_isWhittakerFunction μ ν hK hW hWm hφ' hφ'm
      hfin] with q hq
    by_cases hq0 : φ' q.out = 0
    · simp [hq0]
    have hsum := (hq hq0).of_norm
    simp only [map_mul absDet, absDet_map_algebraMap, one_mul] at hsum ⊢
    rw [summable_mul_right_iff (Complex.cpow_ne_zero_iff.2 (.inl (coe_absDet_ne_zero _)))] at hsum
    rw [tsum_mul_right, tsum_whittakerCoefficient_mul_row hψ h1 hK hc hφ hcusp _ hsum]
    ring
  · congr 1
    exact integral_congr_ae (.of_forall fun q ↦ by
      simp only [RankinSelberg.equalRankIntegrand_def]; ring)

end TauCeti.GlobalNumberFields
