/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.ScalarLine
public import TauCeti.Analysis.Normed.Module.UMD.Schatten
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.SpectralSchur
import Mathlib.Topology.Instances.Sign

/-!
# Spectral Mihlin estimates from finite matrix UMD bounds

A common time-two UMD bound `C` on the square Schatten matrices of exponent `p` gives
a line multiplier estimate on `L²(ℝ; S_p(K,H))` uniform in both Hilbert spaces. The
Schatten exponent is independent of the time exponent. Using the cube estimates on
rectangular classes lets us apply the multiplier theorem directly on that fibre.

The spectral transference theorem in
`TauCeti.Analysis.OperatorIdeal.Family.Schatten.SpectralSchur` now applies with
constant `324 C⁴ B` for scalar Mihlin bound `B`. In particular the off-diagonal odd
imaginary powers on finite spectra cost at most `648 C⁴ (1 + |σ|)`. Linear growth
in the order allows their use under the Fourier integral for divided differences.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.3–5.4.
* D. Potapov and F. Sukochev, *Operator-Lipschitz functions in Schatten–von Neumann
  classes*, Acta Math. 207 (2011), 375–389.
-/

public section

open scoped ENNReal NNReal Function StarRing

namespace TauCeti

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Time-two Mihlin estimate on rectangular Schatten classes.** A common complex
UMD cube bound at exponent two on the finite square matrices suffices, with no
dependence on the dimensions of `H` and `K`. -/
theorem MihlinBound.fourierMultiplierBound_schattenClass_of_forall_euclideanSpace
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [Nontrivial Z]
    {q : ℝ} {m : ℝ → ℂ} {B : ℝ≥0}
    (hm : MihlinBound q (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      m (ξ 0) • ContinuousLinearMap.id ℂ Z) B) (hq : 0 < q)
    (hC : ∀ n : ℕ, UMD.CubeBound ℂ
      (SchattenClass ℂ p (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))) 2 C) :
    FourierMultiplierBound 2
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) (324 * C ^ 4 * B) := by
  have hX : UMD.CubeBound ℂ (SchattenClass ℂ p K H) (.ofReal 2) C := by
    rw [ENNReal.ofReal_ofNat]
    exact UMD.cubeBound_schattenClass_of_forall_euclideanSpace hC
  simpa only [ENNReal.ofReal_ofNat] using
    hm.fourierMultiplierBound_line_of_cubeBound (m := m) hq one_lt_two hX

/-- **Odd imaginary powers of spectral differences.** For two finite orthogonal families
with arbitrary real labels, a common matrix cube bound gives linear growth in the order
`σ`, uniformly in the labels and ranks. Blocks with equal labels are deleted. -/
theorem schattenGauge_sum_sum_ite_ne_sign_mul_normCpow_smul_comp_comp_le
    {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    {P : ι → H →L[ℂ] H} {Q : κ → K →L[ℂ] K}
    (hC : ∀ n : ℕ, UMD.CubeBound ℂ
      (SchattenClass ℂ p (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))) 2 C)
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    (hQ : ∀ j ∈ t, IsStarProjection (Q j)) (hQo : (t : Set κ).Pairwise ((· ⋆⟂ ·) on Q))
    (a : ι → ℝ) (b : κ → ℝ) (σ : ℝ) {A : K →L[ℂ] H} (hA : schattenGauge p A < ∞) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if a i ≠ b j then
      ((SignType.sign (a i - b j) : ℂ) * normCpow (σ * Complex.I) (a i - b j)) •
        P i ∘L A ∘L Q j else 0) ≤
      648 * (C : ℝ≥0∞) ^ 4 * (1 + ‖σ‖ₑ) * schattenGauge p A := by
  let m (x : ℝ) := (SignType.sign x : ℂ) * normCpow (σ * Complex.I) x
  have hm : ContinuousOn m {0}ᶜ := by
    intro x hx
    have hx0 : x ≠ 0 := hx
    have hs : ContinuousAt (fun t : ℝ ↦ (SignType.sign t : ℂ)) x :=
      (continuous_of_discreteTopology (f := fun s : SignType ↦ (s : ℂ))).continuousAt.comp
        (continuousAt_sign_of_ne_zero hx0)
    have hpow := (contDiffAt_normCpow (σ * Complex.I) hx0 (n := 1)).continuousAt
    exact (hs.mul hpow).continuousWithinAt
  have h := (mihlinBound_sign_mul_normCpow_mul_I ℂ (p := 2) one_le_two σ)
    |>.fourierMultiplierBound_schattenClass_of_forall_euclideanSpace
      (K := K) (H := H) (m := m) zero_lt_two hC
  refine (h.schattenGauge_sum_sum_ite_ne_smul_comp_comp_le hP hPo hQ hQo
    one_le_two hm a b hA).trans_eq ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_add,
    ENNReal.coe_one, eNorm_eq_nnNorm]
  ring

end TauCeti
