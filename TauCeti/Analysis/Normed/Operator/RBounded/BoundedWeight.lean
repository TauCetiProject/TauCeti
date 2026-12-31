/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Orbit
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.Analysis.Normed.Operator.RBounded.Moment
import TauCeti.Probability.RandomSums.Norm.Integral
import TauCeti.Probability.RandomSums.Bochner
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.Probability.RandomSums.Norm.Map

/-!
# Integral means of operator fields against bounded weights

Let `A` be a field of bounded operators `X →L[𝕜] Y` on a measure space, and let `T` be a family
of integral means of `A` against weights of modulus at most one:

`F x = ∫ φ(t) • A(t) x dμ(t)` for every `x`, with `‖φ‖ ≤ 1` almost everywhere,

for instance the means against the closed unit ball of `L∞(μ)`. Such a family is R-bounded in two
situations, with explicit constants, for every field-symmetric probability law of the coefficients,
such as uniform signs or phases (R-bounds) or standard Gaussians (γ-bounds).

* `TauCeti.RBounded.familyBound_le_lintegral_eNorm_of_forall_eq_integral_smul`: at every equal
  moment `1 ≤ p ≤ ∞` the family bound of `T` is at most `∫⁻ ‖A(t)‖ₑ dμ`. The operator norm need not
  be measurable, so any integrable majorant of `‖A(t)‖` gives a bound.
* `TauCeti.RBounded.familyBound_one_le_of_forall_eq_integral_smul`: if the orbits are almost
  everywhere strongly measurable with `∫ ‖A(t) x‖ dμ ≤ C ‖x‖`, then the family bound from any
  input moment `1 ≤ q` to the output moment `1` is at most `C`. No bound on the operator norms is
  needed.
* `TauCeti.RBounded.familyBound_le_mul_of_forall_eq_integral_smul`: consequently a moment
  comparison `MomentBound ν Y p 1 a` on the output space gives the bound `a * C` at output moment
  `p`. For Banach spaces the orbit map `X → L¹(μ; Y)` is bounded by the closed graph theorem, and
  its norm is an admissible `C` (`TauCeti.RBounded.familyBound_le_mul_eNorm_orbitLpCLM`).
* `TauCeti.RBounded.familyBound_one_le_eNorm_of_forall_eq_integral_smul` and
  `TauCeti.RBounded.familyBound_le_mul_eNorm_of_forall_eq_integral_smul`: the same two bounds hold,
  with `C = ‖D‖`, for the means `F x = ∫ φ(t) • (D x)(t) dμ(t)` of any bounded operator
  `D : X → L¹(μ; Y)`. Such a `D` need not be given by a field of bounded operators: the identity of
  `L¹(μ; Y)` in general is not.

If the weights are indicators, so that `F x` is an integral over a measurable set, these bounds hold
for every probability law invariant under negation, such as signs with complex scalars.

* `TauCeti.RBounded.familyBound_le_lintegral_eNorm_of_forall_eq_setIntegral`: the bound
  `∫⁻ ‖A(t)‖ₑ dμ` for the integrals `F x = ∫ t in s, A(t) x dμ(t)`. Here the law need not be a
  probability law, only σ-finite.
* `TauCeti.RBounded.familyBound_one_le_eNorm_of_forall_eq_setIntegral`: the bound `‖D‖` at output
  moment `1` for the integrals `F x = ∫ t in s, (D x)(t) dμ(t)`.

The operators may also vary with the member of the tuple, as long as at almost every `t` they belong
to one family `S(t)` of finite family bound.

* `TauCeti.RBounded.lawNorm_integral_smul_apply_le`: for weights with a common majorant
  `‖φᵢ(t)‖ ≤ M(t)`, the tuple of integrals `∫ φᵢ(t) • Aᵢ(t) xᵢ dμ(t)` has random norm at most
  `∫⁻ M(t) (family bound of S(t)) dμ(t)` times that of `x`, for all output moments `1 ≤ p`, input
  moments `q` and tuples `x` of finite random norm `lawNorm ν q x`, over any finite index type.

The measure `μ` is arbitrary. Minkowski's integral inequality for random sums and the
contraction principle (`MeasureTheory.Measure.lawNorm_integral_smul_le_mul_lintegral_lawNorm`,
`MeasureTheory.Measure.lawNorm_setIntegral_le_lintegral_lawNorm`) bound the random sum of the means
by the integral of the random sums of the values `A(t) xᵢ`. Under a norm majorant, each of these is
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
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p q : ℝ≥0∞} {T : Set (X →L[𝕜] Y)}

omit [IsProbabilityMeasure ν] in
/-- If every finite test of `T` at moment `p` is at most the integral of the tests of the values of
`A`, then the family bound of `T` at equal moments `p` is at most `∫⁻ ‖A t‖ₑ dμ`. -/
private theorem familyBound_le_lintegral_eNorm_of_forall_lawNorm_le {A : Ω → X →L[𝕜] Y}
    (hT : ∀ (k : ℕ) (F : Fin k → X →L[𝕜] Y), (∀ i, F i ∈ T) → ∀ x : Fin k → X,
      lawNorm ν p (fun i ↦ F i (x i)) ≤ ∫⁻ t, lawNorm ν p (fun i ↦ A t (x i)) ∂μ) :
    familyBound ν p p T ≤ ∫⁻ t, ‖A t‖ₑ ∂μ := by
  refine familyBound_le_of_forall_of_ne_top fun k F hF x hx ↦ (hT k F hF x).trans ?_
  calc ∫⁻ t, lawNorm ν p (fun i ↦ A t (x i)) ∂μ ≤ ∫⁻ t, ‖A t‖ₑ * lawNorm ν p x ∂μ := by
        refine lintegral_mono fun t ↦ ?_
        have h := (A t).toLinearMap.lawNorm_comp_le (ν := ν) (s := p) (A t).le_opNorm x
        rw [ofReal_norm] at h
        exact h
    _ = (∫⁻ t, ‖A t‖ₑ ∂μ) * lawNorm ν p x := lintegral_mul_const' _ _ hx

/-- If, for a probability law of the coefficients, every finite test of `T` at moment `1` is at most
the integral of the tests of the values of `D : X → L¹(μ; Y)`, then the family bound of `T` from any
input moment `1 ≤ q` to the output moment `1` is at most `‖D‖`. -/
private theorem familyBound_one_le_eNorm_of_forall_lawNorm_le (hq : 1 ≤ q) (D : X →L[𝕜] Lp Y 1 μ)
    (hT : ∀ (k : ℕ) (F : Fin k → X →L[𝕜] Y), (∀ i, F i ∈ T) → ∀ x : Fin k → X,
      lawNorm ν 1 (fun i ↦ F i (x i)) ≤ ∫⁻ t, lawNorm ν 1 (fun i ↦ D (x i) t) ∂μ) :
    familyBound ν 1 q T ≤ ‖D‖ₑ := by
  refine (familyBound_mono_exponent le_rfl hq).trans
    (familyBound_le_of_forall fun k F hF x ↦ (hT k F hF x).trans ?_)
  calc ∫⁻ t, lawNorm ν 1 (fun i ↦ D (x i) t) ∂μ = lawNorm ν 1 (fun i ↦ D (x i)) := by
        rw [lawNorm_Lp_eq_eLpNorm_lawNorm ENNReal.one_ne_top,
          eLpNorm_one_eq_lintegral_eNorm (measurable_lawNorm_apply
            (fun i ↦ Lp.stronglyMeasurable (D (x i)))).aestronglyMeasurable]
        simp only [eNorm_eq_self]
    _ ≤ ‖D‖ₑ * lawNorm ν 1 x := by
        have h := D.toLinearMap.lawNorm_comp_le (ν := ν) (s := 1) D.le_opNorm x
        rw [ofReal_norm] at h
        exact h

variable [NormedSpace ℝ Y]

/-- **Weighted integrals of a varying operator family.** For almost every `t`, let the operators
`A i t` belong to a family `S t` of finite family bound, and let the weights have a common majorant
`‖φ i t‖ ≤ M t` almost everywhere. Then for every field-symmetric probability law of the
coefficients, output moment `1 ≤ p` and input moment `q`, and every tuple `x` of finite random norm,
indexed by any finite type, the random norm of the tuple of integrals `∫ φ i t • A i t (x i) dμ` is
at most the integral of `M t` times the family bound of `S t`, times the random norm of `x`. None of
the functions need be measurable. -/
theorem lawNorm_integral_smul_apply_le (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) {ι : Type*}
    [Fintype ι] {A : ι → Ω → X →L[𝕜] Y} {S : Ω → Set (X →L[𝕜] Y)}
    (hA : ∀ i, ∀ᵐ t ∂μ, A i t ∈ S t) (hS : ∀ᵐ t ∂μ, familyBound ν p q (S t) ≠ ∞)
    {φ : ι → Ω → 𝕜} {M : Ω → ℝ≥0} (hφ : ∀ i, ∀ᵐ t ∂μ, ‖φ i t‖ ≤ M t)
    {x : ι → X} (hx : lawNorm ν q x ≠ ∞) :
    lawNorm ν p (fun i ↦ ∫ t, φ i t • A i t (x i) ∂μ) ≤
      (∫⁻ t, M t * familyBound ν p q (S t) ∂μ) * lawNorm ν q x := by
  refine (lawNorm_integral_smul_le_lintegral_mul_lawNorm hν hp (fun i t ↦ A i t (x i)) hφ).trans ?_
  rw [← lintegral_mul_const' _ _ hx]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_all_iff.2 hA, hS] with t hAt hSt
  rw [mul_assoc]
  gcongr
  exact (ENNReal.div_le_iff_le_mul (.inr hSt) (.inl hx)).1 (div_le_familyBound_of_fintype hAt x)

/-- **Integral means against bounded weights under a norm majorant.** Let the operators of `T` be
integral means `F x = ∫ φ(t) • A(t) x dμ(t)` of an operator field `A` against weights with
`‖φ‖ ≤ 1` almost everywhere. Then at every equal moment `1 ≤ p ≤ ∞` and for every field-symmetric
probability law of the coefficients, the family bound of `T` is at most `∫⁻ ‖A(t)‖ₑ dμ`. The measure
`μ` is arbitrary, and neither the orbits of `A` nor its operator norm need be measurable. -/
theorem familyBound_le_lintegral_eNorm_of_forall_eq_integral_smul (hν : SymmetricLaw 𝕜 id ν)
    (hp : 1 ≤ p) {A : Ω → X →L[𝕜] Y}
    (hT : ∀ F ∈ T, ∃ φ : Ω → 𝕜, (∀ᵐ t ∂μ, ‖φ t‖ ≤ 1) ∧
      ∀ x, F x = ∫ t, φ t • A t x ∂μ) :
    familyBound ν p p T ≤ ∫⁻ t, ‖A t‖ₑ ∂μ := by
  refine familyBound_le_lintegral_eNorm_of_forall_lawNorm_le fun k F hF x ↦ ?_
  choose φ hφ hFφ using fun i ↦ hT (F i) (hF i)
  simpa only [hFφ, ENNReal.coe_one, one_mul] using
    lawNorm_integral_smul_le_mul_lintegral_lawNorm hν hp (M := 1) (fun i t ↦ A t (x i)) hφ

omit [IsProbabilityMeasure ν] in
/-- **Integrals over sets under a norm majorant.** Let the operators of `T` be integrals
`F x = ∫ t in s, A t x ∂μ` over null measurable sets `s` of an operator field `A`. Then at every
equal moment `1 ≤ p ≤ ∞` and for every σ-finite coefficient law invariant under negation, the family
bound of `T` is at most `∫⁻ ‖A t‖ₑ dμ`. The measure `μ` is arbitrary, and neither the orbits of `A`
nor its operator norm need be measurable. -/
theorem familyBound_le_lintegral_eNorm_of_forall_eq_setIntegral [SigmaFinite ν]
    [ν.IsNegInvariant] (hp : 1 ≤ p) {A : Ω → X →L[𝕜] Y}
    (hT : ∀ F ∈ T, ∃ s : Set Ω, NullMeasurableSet s μ ∧ ∀ x, F x = ∫ t in s, A t x ∂μ) :
    familyBound ν p p T ≤ ∫⁻ t, ‖A t‖ₑ ∂μ := by
  refine familyBound_le_lintegral_eNorm_of_forall_lawNorm_le fun k F hF x ↦ ?_
  choose s hs hFs using fun i ↦ hT (F i) (hF i)
  simpa only [hFs] using lawNorm_setIntegral_le_lintegral_lawNorm hp (fun i t ↦ A t (x i)) hs

/-- **Integral means against bounded weights of a map into `L¹`.** Let `D : X → L¹(μ; Y)` be a
bounded operator and let the operators of `T` be integral means `F x = ∫ φ(t) • (D x)(t) dμ(t)`
against weights with `‖φ‖ ≤ 1` almost everywhere. Then for every field-symmetric probability law of
the coefficients the family bound of `T` from any input moment `1 ≤ q` to the output moment `1` is
at most `‖D‖`. The measure `μ` is arbitrary, and `D` need not come from a field of operators
`X →L[𝕜] Y`. -/
theorem familyBound_one_le_eNorm_of_forall_eq_integral_smul (hν : SymmetricLaw 𝕜 id ν)
    (hq : 1 ≤ q) (D : X →L[𝕜] Lp Y 1 μ)
    (hT : ∀ F ∈ T, ∃ φ : Ω → 𝕜, (∀ᵐ t ∂μ, ‖φ t‖ ≤ 1) ∧
      ∀ x, F x = ∫ t, φ t • D x t ∂μ) :
    familyBound ν 1 q T ≤ ‖D‖ₑ := by
  refine familyBound_one_le_eNorm_of_forall_lawNorm_le hq D fun k F hF x ↦ ?_
  choose φ hφ hFφ using fun i ↦ hT (F i) (hF i)
  simpa only [hFφ, ENNReal.coe_one, one_mul] using
    lawNorm_integral_smul_le_mul_lintegral_lawNorm hν le_rfl (M := 1) (fun i ↦ ⇑(D (x i))) hφ

/-- **Integrals over sets of a map into `L¹`.** Let `D : X → L¹(μ; Y)` be a bounded operator and let
the operators of `T` be integrals `F x = ∫ t in s, D x t ∂μ` over null measurable sets `s`. Then for
every probability law of the coefficients invariant under negation the family bound of `T` from any
input moment `1 ≤ q` to the output moment `1` is at most `‖D‖`. The measure `μ` is arbitrary, and
`D` need not come from a field of operators `X →L[𝕜] Y`. -/
theorem familyBound_one_le_eNorm_of_forall_eq_setIntegral [ν.IsNegInvariant] (hq : 1 ≤ q)
    (D : X →L[𝕜] Lp Y 1 μ)
    (hT : ∀ F ∈ T, ∃ s : Set Ω, NullMeasurableSet s μ ∧ ∀ x, F x = ∫ t in s, D x t ∂μ) :
    familyBound ν 1 q T ≤ ‖D‖ₑ := by
  refine familyBound_one_le_eNorm_of_forall_lawNorm_le hq D fun k F hF x ↦ ?_
  choose s hs hFs using fun i ↦ hT (F i) (hF i)
  simpa only [hFs] using lawNorm_setIntegral_le_lintegral_lawNorm le_rfl (fun i ↦ ⇑(D (x i))) hs

/-- **Integral means against bounded weights of a map into `L¹`, at higher moments.** Under the
hypotheses of `TauCeti.RBounded.familyBound_one_le_eNorm_of_forall_eq_integral_smul`, a moment
comparison `MomentBound ν Y p 1 a` on the output space bounds the family bound of the integral
means from any input moment `1 ≤ q` to the output moment `p` by `a * ‖D‖`. -/
theorem familyBound_le_mul_eNorm_of_forall_eq_integral_smul (hν : SymmetricLaw 𝕜 id ν)
    (hq : 1 ≤ q) {a : ℝ≥0} (ha : MomentBound ν Y p 1 a) (D : X →L[𝕜] Lp Y 1 μ)
    (hT : ∀ F ∈ T, ∃ φ : Ω → 𝕜, (∀ᵐ t ∂μ, ‖φ t‖ ≤ 1) ∧
      ∀ x, F x = ∫ t, φ t • D x t ∂μ) :
    familyBound ν p q T ≤ a * ‖D‖ₑ :=
  (familyBound_le_mul_familyBound_of_momentBound ha).trans <|
    mul_le_mul_right (familyBound_one_le_eNorm_of_forall_eq_integral_smul hν hq D hT) _

/-- **Integral means against bounded weights of integrable orbits.** Let the operators of `T` be
integral means `F x = ∫ φ(t) • A(t) x dμ(t)` of an operator field `A` with almost everywhere
strongly measurable orbits, against weights with `‖φ‖ ≤ 1` almost everywhere. If
`∫⁻ ‖A(t) x‖ₑ dμ ≤ C ‖x‖ₑ` for every `x`, so that the orbits are integrable when `C < ∞`, then
for every field-symmetric probability law of the coefficients the family bound of `T` from any input
moment `1 ≤ q` to the output moment `1` is at most `C`. The measure `μ` is arbitrary, and no bound
on the operator norms is needed. -/
theorem familyBound_one_le_of_forall_eq_integral_smul (hν : SymmetricLaw 𝕜 id ν) (hq : 1 ≤ q)
    {A : Ω → X →L[𝕜] Y} (hA : ∀ x, AEStronglyMeasurable (fun t ↦ A t x) μ) {C : ℝ≥0∞}
    (hC : ∀ x, ∫⁻ t, ‖A t x‖ₑ ∂μ ≤ C * ‖x‖ₑ)
    (hT : ∀ F ∈ T, ∃ φ : Ω → 𝕜, (∀ᵐ t ∂μ, ‖φ t‖ ≤ 1) ∧
      ∀ x, F x = ∫ t, φ t • A t x ∂μ) :
    familyBound ν 1 q T ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hCtop
  · exact le_top
  -- The bound on the orbit integrals makes the orbit map into `L¹` bounded.
  have hint (x : X) : MemLp (fun t ↦ A t x) 1 μ :=
    memLp_one_iff_integrable.2
      ⟨hA x, (hC x).trans_lt (ENNReal.mul_lt_top hCtop.lt_top eNorm_lt_top)⟩
  have hJ (v : X) : ‖orbitLp A hint v‖ ≤ C.toReal * ‖v‖ := by
    rw [orbitLp_apply, Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm (hA v)]
    simpa only [ENNReal.toReal_mul, toReal_eNorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hCtop eNorm_ne_top) (hC v)
  let D : X →L[𝕜] Lp Y 1 μ := (orbitLp A hint).mkContinuous C.toReal hJ
  refine (familyBound_one_le_eNorm_of_forall_eq_integral_smul hν hq D fun F hF ↦ ?_).trans ?_
  · obtain ⟨φ, hφ, hFφ⟩ := hT F hF
    refine ⟨φ, hφ, fun x ↦ (hFφ x).trans (integral_congr_ae ?_)⟩
    filter_upwards [coeFn_orbitLp A hint x] with t ht
    exact congrArg (φ t • ·) ht.symm
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_of_le_toReal
      ((orbitLp A hint).mkContinuous_norm_le ENNReal.toReal_nonneg hJ)

/-- **Integral means against bounded weights at higher moments.** Under the hypotheses of
`TauCeti.RBounded.familyBound_one_le_of_forall_eq_integral_smul`, a moment comparison
`MomentBound ν Y p 1 a` on the output space bounds the family bound of the integral means from
any input moment `1 ≤ q` to the output moment `p` by `a * C`. -/
theorem familyBound_le_mul_of_forall_eq_integral_smul (hν : SymmetricLaw 𝕜 id ν) (hq : 1 ≤ q)
    {a : ℝ≥0} (ha : MomentBound ν Y p 1 a) {A : Ω → X →L[𝕜] Y}
    (hA : ∀ x, AEStronglyMeasurable (fun t ↦ A t x) μ) {C : ℝ≥0∞}
    (hC : ∀ x, ∫⁻ t, ‖A t x‖ₑ ∂μ ≤ C * ‖x‖ₑ)
    (hT : ∀ F ∈ T, ∃ φ : Ω → 𝕜, (∀ᵐ t ∂μ, ‖φ t‖ ≤ 1) ∧
      ∀ x, F x = ∫ t, φ t • A t x ∂μ) :
    familyBound ν p q T ≤ a * C :=
  (familyBound_le_mul_familyBound_of_momentBound ha).trans <|
    mul_le_mul_right (familyBound_one_le_of_forall_eq_integral_smul hν hq hA hC hT) _

/-- **Integral means against bounded weights and the orbit map.** For Banach spaces and an
operator field with integrable orbits, the orbit map `X → L¹(μ; Y)` is bounded
(`TauCeti.orbitLpCLM`). For a field-symmetric probability law `ν` of the coefficients with a moment
comparison `MomentBound ν Y p 1 a`, the integral means of the field against weights with `‖φ‖ ≤ 1`
almost everywhere have family bound at most `a` times the norm of the orbit map, from any input
moment `1 ≤ q` to the output moment `p`. -/
theorem familyBound_le_mul_eNorm_orbitLpCLM [CompleteSpace X] [CompleteSpace Y]
    (hν : SymmetricLaw 𝕜 id ν) (hq : 1 ≤ q) {a : ℝ≥0} (ha : MomentBound ν Y p 1 a)
    {A : Ω → X →L[𝕜] Y} (hA : ∀ x, MemLp (fun t ↦ A t x) 1 μ)
    (hT : ∀ F ∈ T, ∃ φ : Ω → 𝕜, (∀ᵐ t ∂μ, ‖φ t‖ ≤ 1) ∧
      ∀ x, F x = ∫ t, φ t • A t x ∂μ) :
    familyBound ν p q T ≤ a * ‖orbitLpCLM A hA‖ₑ := by
  refine familyBound_le_mul_of_forall_eq_integral_smul hν hq ha
    (fun x ↦ (hA x).aestronglyMeasurable) (fun x ↦ ?_) hT
  calc ∫⁻ t, ‖A t x‖ₑ ∂μ = ‖orbitLpCLM A hA x‖ₑ := by
        rw [orbitLpCLM_apply, Lp.eNorm_toLp,
          eLpNorm_one_eq_lintegral_eNorm (hA x).aestronglyMeasurable]
    _ ≤ ‖orbitLpCLM A hA‖ₑ * ‖x‖ₑ := (orbitLpCLM A hA).le_opENorm x

end TauCeti.RBounded
