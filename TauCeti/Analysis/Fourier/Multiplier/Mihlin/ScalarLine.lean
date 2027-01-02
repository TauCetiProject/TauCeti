/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.ImaginaryPower
public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Fourier.Multiplier.LinearChangeOfVariables
import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Isotropic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison

/-!
# Scalar line multipliers with a prescribed UMD bound

For a complex cube bound `C`, a scalar symbol of Mihlin bound `B` acts on the line with
multiplier bound `324 C⁴ B`. This form of the isotropic theorem is uniform over families
of spaces sharing the same cube bound. The factor is twice the one-dimensional shape
constant `162`, since the Hilbert transform has bound `2 C²`.

The odd imaginary powers used in spectral Schur multipliers have Mihlin bound
`1 + |σ|`. Multiplying by the sign does not increase the bound, since the sign is
constant on each open half-line.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 5.3.18, Corollary 5.3.19 and §5.4.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

/-- A scalar Mihlin bound on one-dimensional Euclidean space gives a multiplier bound
on `Lᵖ(ℝ; X)` depending only on the complex UMD cube bound of `X`. The scalar bound may
be tested on any nonzero fibre at any positive exponent. -/
theorem MihlinBound.fourierMultiplierBound_line_of_cubeBound
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [Nontrivial Z]
    {p q : ℝ} {C B : ℝ≥0} {m : ℝ → ℂ}
    (hm : MihlinBound q (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      m (ξ 0) • ContinuousLinearMap.id ℂ Z) B) (hq : 0 < q) (hp : 1 < p)
    (hX : UMD.CubeBound ℂ X (.ofReal p) C) :
    FourierMultiplierBound (.ofReal p) (fun t ↦ m t • ContinuousLinearMap.id ℂ X)
      (324 * C ^ 4 * B) := by
  have hp1 := ENNReal.one_le_ofReal.mpr hp.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  have hr := hX.randomBound hp1 ENNReal.ofReal_ne_top
  have hH := fourierMultiplierBound_hilbert_two_mul_of_randomBound
    (hr false) (hr true) ENNReal.ofReal_ne_top
  have hp' := Real.HolderConjugate.conjExponent hp
  have hD := (hH.hilbert_and_cubeBound_dual hX hp').2
  have h := (hm.smul_id (Y := X) hq hp.le).fourierMultiplierBound_of_steinhausCubeUpperBound
    hp' (.inl hH) hX.steinhausCubeUpperBound hD.steinhausCubeUpperBound
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toLinearEquiv
      norm_map' := fun x ↦ PiLp.norm_apply_eq_norm two_ne_zero x 0 }
  have he (ξ : EuclideanSpace ℝ (Fin 1)) : e ξ = ξ 0 :=
    PiLp.equivOfUnique_apply 2 ℝ (fun _ : Fin 1 ↦ ℝ) ξ
  rw [← fourierMultiplierBound_comp_linearIsometryEquiv_iff _ e]
  simp only [Function.comp_def, he]
  apply h.mono
  norm_num
  exact le_of_eq (by ring)

/-- The odd homogeneous imaginary power `sgn(t) |t|^(iσ)` has one-dimensional Mihlin
bound `1 + |σ|` at every exponent at least one. -/
theorem mihlinBound_sign_mul_normCpow_mul_I (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] {p : ℝ} (hp : 1 ≤ p) (σ : ℝ) :
    MihlinBound p (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      ((SignType.sign (ξ 0) : ℂ) * normCpow (σ * Complex.I) (ξ 0)) •
        ContinuousLinearMap.id ℂ X) (1 + ‖σ‖₊) := by
  have hs : MihlinBound p (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      (SignType.sign (ξ 0) : ℂ) • ContinuousLinearMap.id ℂ X) 1 := by
    refine mihlinBound_of_sign_eq (fun ξ η _ h ↦ by rw [h 0]) fun ξ _ ↦ ?_
    cases SignType.sign (ξ 0) <;> simp [ContinuousLinearMap.norm_id_le]
  have hnorm (ξ : EuclideanSpace ℝ (Fin 1)) :
      normCpow (σ * Complex.I) (ξ 0) = normCpow (σ * Complex.I) ξ := by
    rw [normCpow_def, normCpow_def, PiLp.norm_apply_eq_norm two_ne_zero]
  simpa only [hnorm, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
    smul_smul, Fintype.card_fin, Nat.cast_one, pow_one, one_mul, add_comm ‖σ‖₊] using
    hs.comp hp (mihlinBound_normCpow_mul_I X hp σ)

end TauCeti
