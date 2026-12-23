/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Orbit
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.Analysis.Normed.Operator.RBounded.Moment
import TauCeti.Probability.RandomSums.Integral
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Integral means of operator fields against bounded weights

Let `A` be a field of bounded operators `X →L[𝕜] Y` on a measure space, and let `T` be a family
of integral means of `A` against weights of modulus at most one:

`F x = ∫ φ(t) • A(t) x dμ(t)` for every `x`, with `‖φ‖ ≤ 1` almost everywhere,

for instance the means against the closed unit ball of `L∞(μ)`. Such a family is R-bounded in two
situations, with explicit constants, for every field-symmetric coefficient law, such as uniform
signs or phases (R-bounds) or standard Gaussians (γ-bounds).

* `TauCeti.RBounded.familyBound_le_lintegral_eNorm_of_forall_eq_integral_smul`: if the orbits
  `t ↦ A(t) x` are almost everywhere strongly measurable, then at every finite equal moment
  `1 ≤ p < ∞` the family bound of `T` is at most `∫⁻ ‖A(t)‖ₑ dμ`. The operator norm need not be
  measurable, so any integrable majorant of `‖A(t)‖` gives a bound.
* `TauCeti.RBounded.familyBound_one_le_of_forall_eq_integral_smul`: if the orbits are almost
  everywhere strongly measurable with `∫ ‖A(t) x‖ dμ ≤ C ‖x‖`, then the family bound from any
  input moment `1 ≤ q` to the output moment `1` is at most `C`. No bound on the operator norms is
  needed.
* `TauCeti.RBounded.familyBound_le_mul_of_forall_eq_integral_smul`: consequently a moment
  comparison `MomentBound ν Y p 1 a` on the output space gives the bound `a * C` at output moment
  `p`. For Banach spaces the orbit map `X → L¹(μ; Y)` is bounded by the closed graph theorem, and
  its norm is an admissible `C` (`TauCeti.RBounded.familyBound_le_mul_eNorm_orbitLpCLM`).

The measure `μ` is arbitrary: the finitely many orbits in a test vanish outside a set on which
`μ` is σ-finite. On that set Minkowski's integral inequality for random sums
(`MeasureTheory.Measure.lawNorm_integral_le_lintegral_lawNorm`) and the contraction principle
(`MeasureTheory.Measure.lawNorm_smul_le_of_forall_norm_le`) bound the random sum of the means by
the integral of the random sums of the values `A(t) xᵢ`. Under a norm majorant, each of these is
at most `‖A(t)‖ₑ` times the random sum of the `xᵢ`. At moment one, Tonelli's theorem instead
integrates the orbit of the random sum of the `xᵢ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.5.a, pp. 217–220.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.RBounded

variable {Ω 𝕜 X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p q : ℝ≥0∞} {T : Set (X →L[𝕜] Y)}

/-- One finite test for integral means against weights of modulus at most one: on a set carrying
the finitely many orbits, on which `μ` is σ-finite, the random norm of the means is at most the
integral of the random norms of the values of the orbits. -/
private theorem exists_lawNorm_integral_smul_le (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (A : Ω → X →L[𝕜] Y) {k : ℕ} (x : Fin k → X)
    (hA : ∀ i, Integrable (fun t ↦ A t (x i)) μ) (φ : Fin k → Ω → 𝕜)
    (hφm : ∀ i, AEStronglyMeasurable (φ i) μ) (hφ : ∀ i, ∀ᵐ t ∂μ, ‖φ i t‖ ≤ 1) :
    ∃ s, SigmaFinite (μ.restrict s) ∧
      lawNorm ν p (fun i ↦ ∫ t, φ i t • A t (x i) ∂μ) ≤
        ∫⁻ t in s, lawNorm ν p (fun i ↦ A t (x i)) ∂μ := by
  -- The finitely many integrable orbits vanish outside a set on which `μ` is σ-finite.
  have hg : MemLp (fun t i ↦ A t (x i)) 1 μ :=
    memLp_pi_iff.2 fun i ↦ memLp_one_iff_integrable.2 (hA i)
  obtain ⟨s, hs, hzero, hσ⟩ :=
    (hg.aefinStronglyMeasurable ENNReal.one_ne_top).exists_set_sigmaFinite
  have h0 (i : Fin k) : ∀ᵐ t ∂μ, t ∉ s → φ i t • A t (x i) = 0 := by
    filter_upwards [(ae_restrict_iff' hs.compl).1 hzero] with t ht hts
    simp [congrFun (ht hts) i]
  have hint (i : Fin k) : Integrable (fun t ↦ φ i t • A t (x i)) μ :=
    (hA i).bdd_smul 1 (hφm i) (hφ i)
  refine ⟨s, hσ, ?_⟩
  calc lawNorm ν p (fun i ↦ ∫ t, φ i t • A t (x i) ∂μ)
      = lawNorm ν p (fun i ↦ ∫ t in s, φ i t • A t (x i) ∂μ) := by
        simp only [setIntegral_eq_integral_of_ae_compl_eq_zero (h0 _)]
    _ ≤ ∫⁻ t in s, lawNorm ν p (fun i ↦ φ i t • A t (x i)) ∂μ :=
        lawNorm_integral_le_lintegral_lawNorm hp hp' fun i ↦ (hint i).restrict
    _ ≤ ∫⁻ t in s, lawNorm ν p (fun i ↦ A t (x i)) ∂μ := by
        -- The contraction principle removes the weights at almost every point.
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hφ)] with t ht
        exact (lawNorm_smul_le_of_forall_norm_le hν hp (M := 1) ht (fun i ↦ A t (x i))).trans
          (by rw [ENNReal.coe_one, one_mul])

/-- **Integral means against bounded weights under a norm majorant.** Let the operators of `T` be
integral means `F x = ∫ φ(t) • A(t) x dμ(t)` of an operator field `A` with almost everywhere
strongly measurable orbits, against weights with `‖φ‖ ≤ 1` almost everywhere. Then at every
finite equal moment `1 ≤ p < ∞` and for every field-symmetric coefficient law, the family bound of
`T` is at most `∫⁻ ‖A(t)‖ₑ dμ`. The measure is arbitrary and the operator norm need not be
measurable. -/
theorem familyBound_le_lintegral_eNorm_of_forall_eq_integral_smul (hν : SymmetricLaw 𝕜 id ν)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {A : Ω → X →L[𝕜] Y}
    (hA : ∀ x, AEStronglyMeasurable (fun t ↦ A t x) μ)
    (hT : ∀ F ∈ T, ∃ φ : Ω → 𝕜, AEStronglyMeasurable φ μ ∧ (∀ᵐ t ∂μ, ‖φ t‖ ≤ 1) ∧
      ∀ x, F x = ∫ t, φ t • A t x ∂μ) :
    familyBound ν p p T ≤ ∫⁻ t, ‖A t‖ₑ ∂μ := by
  rcases eq_or_ne (∫⁻ t, ‖A t‖ₑ ∂μ) ∞ with h | h
  · exact h ▸ le_top
  -- Every orbit is integrable, with the operator norm as a majorant.
  have hint (x : X) : Integrable (fun t ↦ A t x) μ := by
    refine ⟨hA x, ?_⟩
    calc ∫⁻ t, ‖A t x‖ₑ ∂μ ≤ ∫⁻ t, ‖A t‖ₑ * ‖x‖ₑ ∂μ :=
          lintegral_mono fun t ↦ (A t).le_opENorm x
      _ = (∫⁻ t, ‖A t‖ₑ ∂μ) * ‖x‖ₑ := lintegral_mul_const' _ _ eNorm_ne_top
      _ < ∞ := ENNReal.mul_lt_top h.lt_top eNorm_lt_top
  refine familyBound_le_of_forall_of_ne_top fun k F hF x hx ↦ ?_
  choose φ hφm hφ hFφ using fun i ↦ hT (F i) (hF i)
  obtain ⟨s, -, hle⟩ :=
    exists_lawNorm_integral_smul_le hν hp hp' A x (fun i ↦ hint (x i)) φ hφm hφ
  simp only [hFφ]
  calc lawNorm ν p (fun i ↦ ∫ t, φ i t • A t (x i) ∂μ)
      ≤ ∫⁻ t in s, lawNorm ν p (fun i ↦ A t (x i)) ∂μ := hle
    _ ≤ ∫⁻ t, ‖A t‖ₑ * lawNorm ν p x ∂μ := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t ↦ ?_)
        have h := (A t).toLinearMap.lawNorm_comp_le (ν := ν) (s := p) (A t).le_opNorm x
        rw [ofReal_norm] at h
        exact h
    _ = (∫⁻ t, ‖A t‖ₑ ∂μ) * lawNorm ν p x := lintegral_mul_const' _ _ hx

/-- **Integral means against bounded weights of integrable orbits.** Let the operators of `T` be
integral means `F x = ∫ φ(t) • A(t) x dμ(t)` of an operator field `A` with almost everywhere
strongly measurable orbits, against weights with `‖φ‖ ≤ 1` almost everywhere. If
`∫⁻ ‖A(t) x‖ₑ dμ ≤ C ‖x‖ₑ` for every `x`, so that the orbits are integrable when `C < ∞`, then
for every field-symmetric coefficient law the family bound of `T` from any input moment `1 ≤ q` to
the output moment `1` is at most `C`. The measure is arbitrary, and no bound on the operator norms
is needed. -/
theorem familyBound_one_le_of_forall_eq_integral_smul (hν : SymmetricLaw 𝕜 id ν) (hq : 1 ≤ q)
    {A : Ω → X →L[𝕜] Y} (hA : ∀ x, AEStronglyMeasurable (fun t ↦ A t x) μ) {C : ℝ≥0∞}
    (hC : ∀ x, ∫⁻ t, ‖A t x‖ₑ ∂μ ≤ C * ‖x‖ₑ)
    (hT : ∀ F ∈ T, ∃ φ : Ω → 𝕜, AEStronglyMeasurable φ μ ∧ (∀ᵐ t ∂μ, ‖φ t‖ ≤ 1) ∧
      ∀ x, F x = ∫ t, φ t • A t x ∂μ) :
    familyBound ν 1 q T ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hCtop
  · exact le_top
  -- The bound on the orbit integrals makes every orbit integrable.
  have hint (x : X) : Integrable (fun t ↦ A t x) μ :=
    ⟨hA x, (hC x).trans_lt (ENNReal.mul_lt_top hCtop.lt_top eNorm_lt_top)⟩
  refine (familyBound_mono_exponent le_rfl hq).trans
    (familyBound_le_of_forall fun k F hF x ↦ ?_)
  choose φ hφm hφ hFφ using fun i ↦ hT (F i) (hF i)
  obtain ⟨s, hσ, hle⟩ :=
    exists_lawNorm_integral_smul_le hν le_rfl ENNReal.one_ne_top A x (fun i ↦ hint (x i)) φ hφm
      hφ
  simp only [hFφ]
  refine hle.trans ?_
  -- Tonelli's theorem integrates the orbit of each random sum of the inputs.
  have hm : AEMeasurable (Function.uncurry fun t (z : Fin k → 𝕜) ↦ ‖∑ i, z i • A t (x i)‖ₑ)
      ((μ.restrict s).prod (Measure.pi fun _ ↦ ν)) :=
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_snd).aestronglyMeasurable.smul
        ((hA (x i)).restrict.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).eNorm
  have hsum (t : Ω) (z : Fin k → 𝕜) : ∑ i, z i • A t (x i) = A t (∑ i, z i • x i) := by
    simp only [_root_.map_sum, map_smul]
  calc ∫⁻ t in s, lawNorm ν 1 (fun i ↦ A t (x i)) ∂μ
      = ∫⁻ t in s, ∫⁻ z, ‖∑ i, z i • A t (x i)‖ₑ ∂(Measure.pi fun _ ↦ ν) ∂μ := by
        refine lintegral_congr fun t ↦ ?_
        rw [lawNorm_def, eLpNorm_one_eq_lintegral_eNorm (by fun_prop : Continuous fun z :
          Fin k → 𝕜 ↦ ∑ i, z i • A t (x i)).aestronglyMeasurable]
    _ = ∫⁻ z, ∫⁻ t in s, ‖∑ i, z i • A t (x i)‖ₑ ∂μ ∂(Measure.pi fun _ ↦ ν) :=
        haveI := hσ
        lintegral_lintegral_swap hm
    _ ≤ ∫⁻ z, C * ‖∑ i, z i • x i‖ₑ ∂(Measure.pi fun _ ↦ ν) := by
        refine lintegral_mono fun z ↦ ?_
        simp only [hsum]
        exact (setLIntegral_le_lintegral _ _).trans (hC _)
    _ = C * lawNorm ν 1 x := by
        rw [lintegral_const_mul'' _ (by fun_prop : Continuous fun z : Fin k → 𝕜 ↦
          ‖∑ i, z i • x i‖ₑ).aemeasurable, lawNorm_def, eLpNorm_one_eq_lintegral_eNorm
          (by fun_prop : Continuous fun z : Fin k → 𝕜 ↦ ∑ i, z i • x i).aestronglyMeasurable]

/-- **Integral means against bounded weights at higher moments.** Under the hypotheses of
`TauCeti.RBounded.familyBound_one_le_of_forall_eq_integral_smul`, a moment comparison
`MomentBound ν Y p 1 a` on the output space bounds the family bound of the integral means from
any input moment `1 ≤ q` to the output moment `p` by `a * C`. -/
theorem familyBound_le_mul_of_forall_eq_integral_smul (hν : SymmetricLaw 𝕜 id ν) (hq : 1 ≤ q)
    {a : ℝ≥0} (ha : MomentBound ν Y p 1 a) {A : Ω → X →L[𝕜] Y}
    (hA : ∀ x, AEStronglyMeasurable (fun t ↦ A t x) μ) {C : ℝ≥0∞}
    (hC : ∀ x, ∫⁻ t, ‖A t x‖ₑ ∂μ ≤ C * ‖x‖ₑ)
    (hT : ∀ F ∈ T, ∃ φ : Ω → 𝕜, AEStronglyMeasurable φ μ ∧ (∀ᵐ t ∂μ, ‖φ t‖ ≤ 1) ∧
      ∀ x, F x = ∫ t, φ t • A t x ∂μ) :
    familyBound ν p q T ≤ a * C := by
  have hin : MomentBound ν X q q 1 :=
    momentBound_iff.2 fun n x ↦ by rw [ENNReal.coe_one, one_mul]
  calc familyBound ν p q T ≤ a * familyBound ν 1 q T * (1 : ℝ≥0) :=
        familyBound_le_mul_of_momentBound (.inl one_ne_zero) ha hin
    _ ≤ a * C := by
        rw [ENNReal.coe_one, mul_one]
        exact mul_le_mul_right (familyBound_one_le_of_forall_eq_integral_smul hν hq hA hC hT) _

/-- **Integral means against bounded weights and the orbit map.** For Banach spaces and an
operator field with integrable orbits, the orbit map `X → L¹(μ; Y)` is bounded
(`TauCeti.orbitLpCLM`). Under a moment comparison `MomentBound ν Y p 1 a`, the integral means of
the field against weights with `‖φ‖ ≤ 1` almost everywhere have family bound at most `a` times the
norm of the orbit map, from any input moment `1 ≤ q` to the output moment `p`. -/
theorem familyBound_le_mul_eNorm_orbitLpCLM [CompleteSpace X] [CompleteSpace Y]
    (hν : SymmetricLaw 𝕜 id ν) (hq : 1 ≤ q) {a : ℝ≥0} (ha : MomentBound ν Y p 1 a)
    {A : Ω → X →L[𝕜] Y} (hA : ∀ x, MemLp (fun t ↦ A t x) 1 μ)
    (hT : ∀ F ∈ T, ∃ φ : Ω → 𝕜, AEStronglyMeasurable φ μ ∧ (∀ᵐ t ∂μ, ‖φ t‖ ≤ 1) ∧
      ∀ x, F x = ∫ t, φ t • A t x ∂μ) :
    familyBound ν p q T ≤ a * ‖orbitLpCLM A hA‖ₑ := by
  refine familyBound_le_mul_of_forall_eq_integral_smul hν hq ha
    (fun x ↦ (hA x).aestronglyMeasurable) (fun x ↦ ?_) hT
  calc ∫⁻ t, ‖A t x‖ₑ ∂μ = ‖orbitLpCLM A hA x‖ₑ := by
        rw [orbitLpCLM_apply, Lp.eNorm_toLp,
          eLpNorm_one_eq_lintegral_eNorm (hA x).aestronglyMeasurable]
    _ ≤ ‖orbitLpCLM A hA‖ₑ * ‖x‖ₑ := (orbitLpCLM A hA).le_opENorm x

end TauCeti.RBounded
