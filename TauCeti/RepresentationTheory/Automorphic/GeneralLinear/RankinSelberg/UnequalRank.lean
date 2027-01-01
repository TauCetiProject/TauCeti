/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.RankinSelberg.UnequalRank
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.MirabolicProjection
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.RankinSelberg.Unfolding
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant
import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.FourierExpansion
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Stable

/-!
# The global Rankin–Selberg integral of `GLₙ × GLₘ` for `m < n`

Let `K` be a number field with adeles `𝔸`, let `ψ` be a nontrivial continuous character of `𝔸`
trivial on `K` and let `m < n`. For a cuspidal function `φ` on `GLₙ(𝔸)` and a function `φ'` on
`GLₘ(𝔸)` left invariant under `GLₘ(K)`, the global Rankin–Selberg integral is

`I(s, φ, φ') = ∫_{GLₘ(K) \ GLₘ(𝔸)} (ℙ φ)(diag(h, 1)) φ'(h) |det h| ^ (s - (n - m) / 2) dh`,

where `ℙ φ` is the projection of `φ` to `GLₘ₊₁(𝔸)`
(`TauCeti.GlobalNumberFields.mirabolicProjection`); for `m = n - 1` it is `φ` itself. The main
result unfolds it to an integral of Whittaker functions,

`I(s, φ, φ') = ∫_{Nₘ(𝔸) \ GLₘ(𝔸)} W_φ(diag(h, I)) W'_φ'(h) |det h| ^ (s - (n - m) / 2) dh`,

up to the volume of `Nₘ(K) \ Nₘ(𝔸)`, where `W_φ` and `W'_φ'` are the Whittaker coefficients for `ψ`
and `ψ⁻¹`. The right side is the integral `TauCeti.RankinSelberg.unequalRankIntegral`, which is used
over local fields, here over `𝔸`.

The proof replaces `ℙ φ` by its Fourier expansion, a sum over `Nₘ(K) \ GLₘ(K)`, and unfolds that sum
(`TauCeti.GlobalNumberFields.integral_tsum_map_out_mul_of_isWhittakerFunction`).

The function `φ` need not be smooth or of moderate growth: it is continuous, mirabolic invariant,
and has vanishing constant terms. The absolute convergence of the unfolded integral is a hypothesis.
It is known for cusp forms and large `Re s`, and is not proved in this file. It implies the absolute
convergence of the Fourier expansion at almost every `h` with `φ'(h) ≠ 0`.

## Main results

* `TauCeti.GlobalNumberFields.integral_mirabolicProjection_mul_eq_unequalRankIntegral`: the
  unfolding of the global integral for `m < n`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 5.
-/

public section

open Matrix Matrix.GeneralLinearGroup NumberField MeasureTheory MeasureTheory.Measure
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {m k : ℕ} {ψ : AddChar 𝔸[K] Circle}
  {φ : GL (Fin (m + 1 + k + 1)) 𝔸[K] → ℂ} {φ' : GL (Fin (m + 1)) 𝔸[K] → ℂ}

/-- The Fourier expansion of the projection of `φ` at `[[g, 0], [0, 1]]`, for `g ∈ GLₘ(𝔸)`. -/
private theorem hasSum_mirabolicProjection (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ)
    (g : GL (Fin (m + 1)) 𝔸[K])
    (hsum : Summable fun p : UpperUnitriangularQuotient (Fin (m + 1)) K ↦ whittakerCoefficient ψ φ
      (stabilizeGL 𝔸[K] (by omega) (map (algebraMap K 𝔸[K]) p.out * g))) :
    HasSum (fun p : UpperUnitriangularQuotient (Fin (m + 1)) K ↦ whittakerCoefficient ψ φ
      (stabilizeGL 𝔸[K] (by omega) (map (algebraMap K 𝔸[K]) p.out * g)))
      (mirabolicProjection ψ k φ (leftCornerGL g 0)) := by
  have hW (p : UpperUnitriangularQuotient (Fin (m + 1)) K) :
      whittakerCoefficient ψ (mirabolicProjection (m := m + 1) ψ k φ)
        (leftCornerGL (map (algebraMap K 𝔸[K]) p.out) 0 * leftCornerGL g 0) =
      whittakerCoefficient ψ φ
        (stabilizeGL 𝔸[K] (by omega) (map (algebraMap K 𝔸[K]) p.out * g)) := by
    rw [whittakerCoefficient_mirabolicProjection hψ hK hc hφ, leftCornerGL_zero, leftCornerGL_zero,
      ← map_mul, stabilizeGL_stabilizeGL]
  simp only [← hW] at hsum ⊢
  exact hasSum_whittakerCoefficient hψ h1 hK (continuous_mirabolicProjection hψ hK hc hφ)
    (isLeftMirabolicInvariant_mirabolicProjection hK hφ)
    (hasVanishingConstantTerms_mirabolicProjection hψ hK hc hφ hcusp) Quotient.out_eq _ hsum

variable (μ : Measure (GL (Fin (m + 1)) 𝔸[K])) [μ.IsHaarMeasure]
  (ν : Measure (upperUnitriangularGroup (Fin (m + 1)) 𝔸[K])) [ν.IsHaarMeasure]

/-- **Unfolding the global Rankin–Selberg integral of `GLₙ × GLₘ`, `m < n`.** Let `ψ` be a
nontrivial continuous character of `𝔸` trivial on `K`. Let `φ` be a continuous, mirabolic invariant
function on `GLₙ(𝔸)` with vanishing constant terms, and `φ'` a measurable function on `GLₘ(𝔸)` left
invariant under `GLₘ(K)`. Then
`∫_{GLₘ(K) \ GLₘ(𝔸)} (ℙ φ)(diag(h, 1)) φ'(h) |det h| ^ (s - (n - m) / 2) dh`
is the volume of `Nₘ(K) \ Nₘ(𝔸)` times the integral over `Nₘ(𝔸) \ GLₘ(𝔸)` of
`W_φ(diag(h, I)) W'_φ'(h) |det h| ^ (s - (n - m) / 2)`, if the integral over `Nₘ(𝔸) \ GLₘ(𝔸)` of
`|W_φ(diag(h, I)) |det h| ^ (s - (n - m) / 2)| ∫_{Nₘ(K) \ Nₘ(𝔸)} |φ'(u h)| du` is finite. In the
statement `m` and `n` are `m + 1` and `m + 1 + k + 1`, so that `n - m = k + 1`. -/
theorem integral_mirabolicProjection_mul_eq_unequalRankIntegral (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hc : Continuous φ)
    (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ)
    (hφ'm : Measurable φ')
    (hφ' : ∀ (γ : GL (Fin (m + 1)) K) g, φ' (map (algebraMap K 𝔸[K]) γ * g) = φ' g) (s : ℂ)
    (hfin : ∫⁻ q, ‖whittakerCoefficient ψ φ (stabilizeGL 𝔸[K] (by omega) q.out) *
        ((absDet q.out : ℝ) : ℂ) ^ (s - (k + 1) / 2)‖ₑ *
      ∫⁻ u in upperUnitriangularFundamentalDomain K (Fin (m + 1)), ‖φ' (u * q.out)‖ₑ ∂ν
        ∂ν.quotientMeasure μ ≠ ∞) :
    ∫ q, mirabolicProjection ψ k φ (leftCornerGL q.out 0) * φ' q.out *
        ((absDet q.out : ℝ) : ℂ) ^ (s - (k + 1) / 2)
        ∂(count : Measure (map (n := Fin (m + 1)) (algebraMap K 𝔸[K])).range).quotientMeasure μ =
      ν.real (upperUnitriangularFundamentalDomain K (Fin (m + 1))) *
        RankinSelberg.unequalRankIntegral (j := 0) (by omega) (ν.quotientMeasure μ) (dirac 0)
          (whittakerCoefficient ψ φ) (whittakerCoefficient ψ⁻¹ φ') s := by
  have hWφ := isWhittakerFunction_whittakerCoefficient hK hφ.upperUnitriangularGroupMap_mul
  have hW := (hWφ.comp_stabilizeGL (m := m) (by omega)).mul_of_invariant
    (F := fun g ↦ ((absDet g : ℝ) : ℂ) ^ (s - (k + 1) / 2)) fun u g ↦ by simp
  have hWm : Measurable fun g : GL (Fin (m + 1)) 𝔸[K] ↦ whittakerCoefficient ψ φ
      (stabilizeGL 𝔸[K] (by omega) g) * ((absDet g : ℝ) : ℂ) ^ (s - (k + 1) / 2) := by
    simp only [absDet_eq_ideleNorm_det]
    exact (((continuous_whittakerCoefficient hψ hc).comp (continuous_stabilizeGL _)).mul
      (continuous_ideleNorm_det_cpow _)).measurable
  have h := integral_tsum_map_out_mul_of_isWhittakerFunction μ ν hK hW hWm hφ' hφ'm hfin
  rw [RankinSelberg.unequalRankIntegral_index_zero, probReal_univ, Complex.ofReal_one, one_mul]
  have hexp : s - (((m + 1 + k + 1 : ℕ) : ℂ) - (m + 1 : ℕ)) / 2 = s - (k + 1) / 2 := by
    push_cast; ring
  simp only [hexp]
  refine Eq.trans (integral_congr_ae ?_) (h.trans ?_)
  · filter_upwards [ae_summable_norm_map_out_mul_of_isWhittakerFunction μ ν hK hW hWm hφ' hφ'm
      hfin] with q hq
    by_cases hq0 : φ' q.out = 0
    · simp [hq0]
    have hsum := (hq hq0).of_norm
    simp only [map_mul absDet, absDet_map_algebraMap, one_mul] at hsum ⊢
    rw [summable_mul_right_iff (Complex.cpow_ne_zero_iff.2 (.inl (coe_absDet_ne_zero _)))] at hsum
    rw [tsum_mul_right, (hasSum_mirabolicProjection hψ h1 hK hc hφ hcusp _ hsum).tsum_eq]
    ring
  · congr 1
    exact integral_congr_ae (.of_forall fun q ↦ by ring)

end TauCeti.GlobalNumberFields
