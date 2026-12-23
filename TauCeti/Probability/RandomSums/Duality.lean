/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.Independence.Biorthogonal
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.RademacherSum.Signs
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Probability.RandomSums.Norm.Sign
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Pairing finite random sums

Biorthogonal scalar coordinates recover the diagonal pairing of vector and dual-vector
tuples. Hölder's inequality bounds this pairing by the two conjugate random moments,
including the exponents one and infinity. For independent centered coefficients with
second absolute moment one, the dual sum uses conjugated coefficients. Its coefficient
law is the conjugate pushforward of the primal law.

Independent coordinates with a common unit probability law, such as real signs or uniform
complex phases, are their own biorthogonal tests at every exponent, including both endpoints
(`MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_self`). Independent coordinates with a common
standard Gaussian law are their own tests for `1 < p < ∞`
(`MeasureTheory.Measure.IsStandardGaussianLaw.biorthogonalAt_self`); at either endpoint one of
the two exponents is infinite, and a Gaussian coordinate is not essentially bounded.

In particular, for `1 ≤ p` and a Banach target, the finite coordinate operator
`TauCeti.finiteBiorthogonalProjection` with such unit probability law coordinates as their own
tests is a bounded projection onto the finite coefficient sums, the Rademacher projection over
the reals; `TauCeti.BiorthogonalAt.integral_toLp_mul_conj` supplies its biorthogonality
hypothesis.

These Hölder and biorthogonal pairing estimates give dual cotype from primal type without
assuming completeness or norm attainment by the dual functionals.

For a sign-symmetric unimodular probability law and `1 ≤ p`, a uniform bound `B` on all
unimodular sums of operators `Vᵢ` gives `‖∑ i, Vᵢ yᵢ‖ ≤ B * lawNorm ν p y`
(`MeasureTheory.Measure.eNorm_sum_apply_le_mul_lawNorm`). This operator-valued pairing estimate
also holds at `p = ∞`. It is the pairing step of the R-bound estimates for unconditional
decompositions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, p. 56, dual cotype inequality, and Lemma 8.4.5, p. 214.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti.BiorthogonalAt

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  {μ : Measure Ω} {a b : ι → Ω → 𝕜} {r : ℝ≥0∞} [Fact (1 ≤ r)]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Integrating two finite sums against biorthogonal scalar coordinates recovers their
diagonal dual pairing. The dual sum uses conjugated tests. -/
theorem integral_sum_apply (h : BiorthogonalAt a b r μ)
    (f : ι → StrongDual 𝕜 E) (x : ι → E) :
    (∫ ω, (∑ j, conj (b j ω) • f j) (∑ i, a i ω • x i) ∂μ) = ∑ i, f i (x i) := by
  classical
  have hint (j i : ι) : Integrable
      (fun ω ↦ (a i ω * conj (b j ω)) * f j (x i)) μ :=
    ((h.memLp_left i).integrable_mul (h.memLp_right j).star).mul_const _
  have hexpand (ω : Ω) :
      (∑ j, conj (b j ω) • f j) (∑ i, a i ω • x i) =
        ∑ j, ∑ i, (a i ω * conj (b j ω)) * f j (x i) := by
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [integral_congr_ae (.of_forall hexpand),
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint j i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ hint j i]
  simp_rw [integral_mul_const, h.integral_mul_conj]
  simp

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Hölder's inequality for the diagonal pairing of tuples with biorthogonal random
coordinates, including the moment exponents one and infinity. -/
theorem enorm_sum_apply_le (h : BiorthogonalAt a b r μ)
    (f : ι → StrongDual 𝕜 E) (x : ι → E) :
    ‖∑ i, f i (x i)‖ₑ ≤
      eLpNorm (fun ω ↦ ∑ i, conj (b i ω) • f i) r.conjExponent μ *
        eLpNorm (fun ω ↦ ∑ i, a i ω • x i) r μ := by
  rw [← h.integral_sum_apply f x]
  exact TauCeti.enorm_integral_clm_apply_le

end TauCeti.BiorthogonalAt

namespace MeasureTheory.Measure

variable {ι 𝕜 E : Type*} [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {r s : ℝ≥0∞}

variable (ν) in
/-- A random sum with the conjugate pushforward law is a sum of conjugated independent
coefficients with the original law, at every moment. -/
theorem lawNorm_map_star (x : ι → E) :
    lawNorm (ν.map star) s x =
      eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, conj (z i) • x i) s (Measure.pi fun _ : ι ↦ ν) := by
  have hm : Measurable (fun z : ι → 𝕜 ↦ fun i ↦ star (z i)) := by fun_prop
  have hsum : Continuous (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) := by fun_prop
  rw [lawNorm_def, ← Measure.pi_map_pi
    (fun _ : ι ↦ (continuous_star.measurable : Measurable (star : 𝕜 → 𝕜)).aemeasurable)]
  simpa only [Function.comp_def, RCLike.star_def] using
    eLpNorm_map_measure hsum.aestronglyMeasurable hm.aemeasurable

/-- Centered independent coefficients of second absolute moment one give a dual pairing
bound with conjugate moments. Conjugation of the coefficient law is required on the dual
side unless the law is conjugation invariant. -/
theorem _root_.MeasureTheory.MemLp.enorm_sum_apply_le_lawNorm_mul [r.HolderConjugate s]
    (hr : MemLp id r ν) (hs : MemLp id s ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (f : ι → StrongDual 𝕜 E) (x : ι → E) :
    ‖∑ i, f i (x i)‖ₑ ≤ lawNorm (ν.map star) s f * lawNorm ν r x := by
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r s⟩
  have hind : iIndepFun (fun i (z : ι → 𝕜) ↦ z i) (Measure.pi fun _ : ι ↦ ν) :=
    iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z) fun _ ↦ aemeasurable_id
  have hb : TauCeti.BiorthogonalAt (fun i (z : ι → 𝕜) ↦ z i)
      (fun i (z : ι → 𝕜) ↦ z i) r (Measure.pi fun _ : ι ↦ ν) :=
    Pairwise.biorthogonalAt_self_of_hasLaw (fun _ _ hij ↦ hind.indepFun hij)
      (fun i ↦ (measurePreserving_eval _ i).hasLaw) hr
      (by rwa [ENNReal.HolderConjugate.conjExponent_eq (p := r) (q := s)]) hmean hsecond
  rw [lawNorm_map_star ν, lawNorm_def]
  simpa only [ENNReal.HolderConjugate.conjExponent_eq (p := r) (q := s)] using
    hb.enorm_sum_apply_le f x

end MeasureTheory.Measure

namespace MeasureTheory.Measure

/-! ### Standard coefficient laws -/

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {μ : Measure Ω} {ν : Measure 𝕜} {ξ : ι → Ω → 𝕜}

/-- Pairwise independent coordinates with a common unit probability law, such as independent
real signs or uniform complex phases, are their own biorthogonal tests at every exponent,
including both endpoints. -/
theorem IsUnitLaw.biorthogonalAt_self [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    (hi : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ) (hξ : ∀ i, HasLaw (ξ i) ν μ) (p : ℝ≥0∞) :
    TauCeti.BiorthogonalAt ξ ξ p μ :=
  hi.biorthogonalAt_self_of_hasLaw hξ (hν.memLp_id p) (hν.memLp_id _) hν.integral_id
    hν.integral_norm_sq

/-- Pairwise independent coordinates with a common standard Gaussian law are their own
biorthogonal tests at every exponent strictly between one and infinity. At either endpoint one
of the two exponents is infinite, and a Gaussian coordinate is not essentially bounded. -/
theorem IsStandardGaussianLaw.biorthogonalAt_self (hν : IsStandardGaussianLaw ν)
    (hi : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ) (hξ : ∀ i, HasLaw (ξ i) ν μ)
    {p : ℝ≥0∞} (hp₁ : 1 < p) (hp : p ≠ ∞) :
    TauCeti.BiorthogonalAt ξ ξ p μ :=
  hi.biorthogonalAt_self_of_hasLaw hξ (hν.memLp_id hp)
    (hν.memLp_id (ENNReal.conjExponent_ne_top hp₁)) hν.integral_id hν.integral_norm_sq

end MeasureTheory.Measure

namespace MeasureTheory.Measure

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p : ℝ≥0∞}

/-- For nonzero scalars `zᵢ`, averaging `(∑ m, wₘ zₘ⁻¹ • Vₘ) (∑ n, zₙ wₙ • yₙ)` over all sign
vectors `w` recovers `∑ i, Vᵢ yᵢ`. -/
private theorem card_smul_sum_apply_eq [DecidableEq ι] (V : ι → E →L[𝕜] F) (y : ι → E)
    {z : ι → 𝕜} (hz : ∀ i, z i ≠ 0) :
    (Fintype.card (ι → ℤˣ) : 𝕜) • ∑ i, V i (y i) =
      ∑ w : ι → ℤˣ, (∑ m, (((w m : ℤ) : 𝕜) * (z m)⁻¹) • V m)
        (∑ n, z n • (((w n : ℤ) : 𝕜) • y n)) := by
  calc
    (Fintype.card (ι → ℤˣ) : 𝕜) • ∑ i, V i (y i) =
        ∑ m, (Fintype.card (ι → ℤˣ) : 𝕜) • V m (y m) := Finset.smul_sum
    _ = ∑ m, ∑ n, ∑ w : ι → ℤˣ,
          w m • w n • (((z m)⁻¹ * z n) • V m (y n)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [TauCeti.sum_units_smul_units_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, inv_mul_cancel₀ (hz m), one_smul,
        Nat.cast_smul_eq_nsmul 𝕜]
    _ = ∑ w : ι → ℤˣ, ∑ m, ∑ n,
          w m • w n • (((z m)⁻¹ * z n) • V m (y n)) :=
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [_root_.sum_apply, _root_.smul_apply, _root_.map_sum, _root_.map_smul,
        Finset.smul_sum, Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      ring

/-- For unimodular scalars `zᵢ`, the bound `B` on unimodular sums of the `Vᵢ` bounds
`‖∑ i, Vᵢ yᵢ‖`, times the number of sign vectors, by the sum over sign vectors `w` of
`B * ‖∑ i, zᵢ wᵢ • yᵢ‖`. -/
private theorem card_mul_eNorm_sum_apply_le [DecidableEq ι] {V : ι → E →L[𝕜] F} {B : ℝ≥0∞}
    (hV : ∀ a : ι → 𝕜, (∀ i, ‖a i‖ = 1) → ‖∑ i, a i • V i‖ₑ ≤ B) (y : ι → E) {z : ι → 𝕜}
    (hz : ∀ i, ‖z i‖ = 1) :
    (Fintype.card (ι → ℤˣ) : ℝ≥0∞) * ‖∑ i, V i (y i)‖ₑ ≤
      ∑ w : ι → ℤˣ, B * ‖∑ i, z i • (((w i : ℤ) : 𝕜) • y i)‖ₑ := by
  have hz0 (i : ι) : z i ≠ 0 := fun h ↦ by simpa [h] using hz i
  have hunit (w : ι → ℤˣ) (m : ι) : ‖((w m : ℤ) : 𝕜) * (z m)⁻¹‖ = 1 := by
    rcases Int.units_eq_one_or (w m) with h | h <;> simp [h, hz m]
  calc
    (Fintype.card (ι → ℤˣ) : ℝ≥0∞) * ‖∑ i, V i (y i)‖ₑ =
        ‖(Fintype.card (ι → ℤˣ) : 𝕜) • ∑ i, V i (y i)‖ₑ := by
      rw [eNorm_smul, RCLike.eNorm_natCast]
    _ ≤ ∑ w : ι → ℤˣ, ‖(∑ m, (((w m : ℤ) : 𝕜) * (z m)⁻¹) • V m)
          (∑ n, z n • (((w n : ℤ) : 𝕜) • y n))‖ₑ := by
      rw [card_smul_sum_apply_eq V y hz0]
      exact eNorm_sum_le _ _
    _ ≤ ∑ w : ι → ℤˣ, B * ‖∑ i, z i • (((w i : ℤ) : 𝕜) • y i)‖ₑ :=
      Finset.sum_le_sum fun w _ ↦ (ContinuousLinearMap.le_opENorm _ _).trans
        (mul_le_mul_left (hV _ (hunit w)) _)

/-- **Sums of operators with unimodular coefficients.** For a sign-symmetric unimodular probability
law, such as uniform signs or phases, and `1 ≤ p`, if every sum `∑ i, aᵢ • Vᵢ` of the operators
`Vᵢ` with coefficients of norm one has norm at most `B`, then `‖∑ i, Vᵢ yᵢ‖` is at most `B` times
the random norm of the vectors `yᵢ`. This holds at every exponent, including `p = ∞`. -/
theorem eNorm_sum_apply_le_mul_lawNorm [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hp : 1 ≤ p)
    {V : ι → E →L[𝕜] F} {B : ℝ≥0∞}
    (hV : ∀ a : ι → 𝕜, (∀ i, ‖a i‖ = 1) → ‖∑ i, a i • V i‖ₑ ≤ B) (y : ι → E) :
    ‖∑ i, V i (y i)‖ₑ ≤ B * lawNorm ν p y := by
  classical
  set N := Fintype.card (ι → ℤˣ)
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp [N]
  set f : (ι → ℤˣ) → (ι → 𝕜) → ℝ≥0∞ := fun w z ↦ B * ‖∑ i, z i • (((w i : ℤ) : 𝕜) • y i)‖ₑ
  -- Bound the constant `N * ‖∑ i, Vᵢ yᵢ‖` pointwise in the unimodular coefficients `zᵢ`, then
  -- take the `Lᵖ` norm in the `zᵢ`; each sign vector contributes `B * lawNorm ν p y`.
  have hpt : ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ ν), (N : ℝ≥0∞) * ‖∑ i, V i (y i)‖ₑ ≤
      (∑ w : ι → ℤˣ, f w) z := by
    filter_upwards [Measure.ae_pi_of_ae (p := fun _ c ↦ ‖c‖ = 1) fun _ ↦ hν] with z hz
    simpa [Finset.sum_apply, f, N] using card_mul_eNorm_sum_apply_le hV y hz
  have hw (w : ι → ℤˣ) : eLpNorm (f w) p (Measure.pi fun _ : ι ↦ ν) = B * lawNorm ν p y := by
    rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hp),
      eLpNorm_eNorm _ (by fun_prop : Continuous fun z : ι → 𝕜 ↦
        ∑ i, z i • (((w i : ℤ) : 𝕜) • y i)).aestronglyMeasurable, ← lawNorm_def]
    simpa [Units.smul_def, Int.cast_smul_eq_zsmul] using
      congrArg (B * ·) (lawNorm_units_smul (ν := ν) (p := p) w y)
  refine (ENNReal.mul_le_mul_iff_right hN0 (ENNReal.natCast_ne_top N)).1 ?_
  calc
    (N : ℝ≥0∞) * ‖∑ i, V i (y i)‖ₑ =
        eLpNorm (fun _ : ι → 𝕜 ↦ (N : ℝ≥0∞) * ‖∑ i, V i (y i)‖ₑ) p
          (Measure.pi fun _ : ι ↦ ν) := by
      rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero _)]
      simp
    _ ≤ eLpNorm (∑ w : ι → ℤˣ, f w) p (Measure.pi fun _ : ι ↦ ν) :=
      eLpNorm_mono_eNorm_ae aestronglyMeasurable_const (hpt.mono fun z hz ↦ by simpa using hz)
    _ ≤ ∑ w : ι → ℤˣ, eLpNorm (f w) p (Measure.pi fun _ : ι ↦ ν) := eLpNorm_sum_le hp
    _ = N * (B * lawNorm ν p y) := by simp [hw, N]

end MeasureTheory.Measure
