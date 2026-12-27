/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.Probability.RandomSums.Bochner
import TauCeti.Probability.RandomSums.Norm.PositiveOperator
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.Probability.RandomSums.Norm.Sign

/-!
# Family bounds of operators dominated by a positive operator

Let `D : Lᵖ(μ; ℝ) → L^q(μ'; ℝ)` be a positive operator between real Lebesgue spaces over arbitrary
measure spaces, `1 ≤ p, q < ∞`, and let `𝕜 = ℝ` or `ℂ`. A family `F` of operators
`Lᵖ(μ; 𝕜) → L^q(μ'; 𝕜)` is dominated by `D` if `|T φ| ≤ D |φ|` almost everywhere, for every
`T ∈ F` and every `φ`.

Take a field-symmetric coefficient law, such as signs, phases or standard Gaussians, and suppose
that the `q`-th moment norm of every *scalar* random sum with this law is at most `A` times its
`p`-th moment norm, for a finite constant `A` (`TauCeti.MomentBound`). Then the bound of `F` in the
finite random tests, with output moment `q` and input moment `p`, is at most `A * ‖D‖`. For `q ≤ p`
the comparison holds with `A = 1` for every such law; for `q > p` it is an assumption on the law.
No geometry of the Lebesgue spaces enters.

* `TauCeti.RBounded.familyBound_le_mul_of_ae_norm_le`: the bound `A * ‖D‖` for a dominated family,
  where `A` is the constant of the scalar moment comparison.
* `TauCeti.RBounded.familyBound_le_eNorm_of_ae_norm_le`: the bound `‖D‖` for `q ≤ p`.
* `TauCeti.RBounded.familyBound_le_mul_of_ae_norm_kernel_le`: the case of integral operators whose
  kernels are all dominated by the kernel of `D`.
* `TauCeti.RBounded.familyBound_le_mul_of_ae_norm_le_norm_apply`: the bound `A * ‖U‖` for
  domination by a positive operator `U` over `𝕜`.
* `TauCeti.RBounded.familyBound_setOf_ae_norm_le_norm_apply`: at equal exponents and for a
  field-symmetric law with finite nonzero `p`-th moment, the family of all operators dominated by
  `U` has bound exactly `‖U‖`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, pp. 170–172.
-/

public section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti.RBounded

variable {𝕜 S R : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {μ' : Measure R} {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : ℝ≥0}
  {F : Set (Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q μ')}

/-! ### Real majorants -/

section Real

variable {D : Lp ℝ p μ →L[ℝ] Lp ℝ q μ'}

/-- **Domination by a positive operator.** Let `1 ≤ p, q < ∞` and let
`D : Lᵖ(μ; ℝ) → L^q(μ'; ℝ)` be a positive operator. If every operator `T` of a family satisfies
`|T φ| ≤ D |φ|` almost everywhere, for all `φ`, then the bound of the family with output moment `q`
and input moment `p` is at most `A * ‖D‖`, where `A` compares the `q`-th and `p`-th moments of
scalar random sums. The coefficient law is any field-symmetric probability law. -/
theorem familyBound_le_mul_of_ae_norm_le (hν : SymmetricLaw 𝕜 id ν) (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hA : MomentBound ν 𝕜 q p A) (hD : D.IsPositiveOnLp)
    (hF : ∀ T ∈ F, ∀ φ, ∀ᵐ t ∂μ', ‖T φ t‖ ≤ D (Lp.normLp φ) t) :
    familyBound ν q p F ≤ A * ‖D‖ₑ := by
  refine familyBound_le_of_forall_of_ne_top fun k T hT f hf ↦ ?_
  -- The scalar moments are finite, unless every input vanishes.
  by_cases hν' : MemLp id q ν
  swap
  · have := hν.isNegInvariant
    have h0 (i : Fin k) : f i = 0 := by
      by_contra hi
      refine hν' ((memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2
        (hA.eLpNorm_id_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)))
      have h := lawNorm_comp_embedding_le (ν := ν) (p := p) Fact.out
        (⟨fun _ ↦ i, Function.injective_of_subsingleton _⟩ : Unit ↪ Fin k) f
      rw [lawNorm_of_subsingleton ()] at h
      exact ENNReal.lt_top_of_mul_ne_top_left (ne_top_of_le_ne_top hf h) (eNorm_ne_zero.2 hi)
    simp [h0, ← Pi.zero_def]
  calc lawNorm ν q (fun i ↦ T i (f i))
      = eLpNorm (fun t ↦ lawNorm ν q fun i ↦ T i (f i) t) q μ' :=
        lawNorm_Lp_eq_eLpNorm_lawNorm hq _
    _ ≤ ‖D‖ₑ * eLpNorm (fun s ↦ lawNorm ν q fun i ↦ f i s) p μ :=
        hD.eLpNorm_lawNorm_apply_le_of_ae_norm_le hp hν Fact.out hν' (fun i ↦ hF _ (hT i)) f
    _ ≤ ‖D‖ₑ * (A * eLpNorm (fun s ↦ lawNorm ν p fun i ↦ f i s) p μ) := by
        gcongr
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (measurable_lawNorm_apply fun i ↦
          Lp.stronglyMeasurable _).aestronglyMeasurable (.of_forall fun s ↦ ?_)
        simpa only [eNorm_eq_self, lawNorm_def] using hA.eLpNorm_sum_smul_le fun i ↦ f i s
    _ = A * ‖D‖ₑ * lawNorm ν p f := by
        rw [lawNorm_Lp_eq_eLpNorm_lawNorm hp, ← mul_assoc, mul_comm ‖D‖ₑ]

/-- For `1 ≤ q ≤ p < ∞` no moment comparison is needed: a family dominated by a positive operator
`D : Lᵖ(μ; ℝ) → L^q(μ'; ℝ)` has bound at most `‖D‖`, with output moment `q` and input moment `p`.
In particular this holds at equal exponents. -/
theorem familyBound_le_eNorm_of_ae_norm_le (hν : SymmetricLaw 𝕜 id ν) (hqp : q ≤ p) (hp : p ≠ ∞)
    (hD : D.IsPositiveOnLp) (hF : ∀ T ∈ F, ∀ φ, ∀ᵐ t ∂μ', ‖T φ t‖ ≤ D (Lp.normLp φ) t) :
    familyBound ν q p F ≤ ‖D‖ₑ := by
  have hA : MomentBound ν 𝕜 q p 1 := momentBound_iff.2 fun _ _ ↦ by
    simpa using eLpNorm_le_eLpNorm_of_exponent_le hqp
  simpa using familyBound_le_mul_of_ae_norm_le hν hp (ne_top_of_le_ne_top hp hqp) hA hD hF

/-- **Kernels dominated by a common kernel.** Let `1 ≤ p, q < ∞` and let
`D : Lᵖ(μ; ℝ) → L^q(μ'; ℝ)` be the integral operator with kernel `K`. If every operator of a
family is an integral operator whose kernel `k` satisfies `|k| ≤ K`, then the bound of the family
with output moment `q` and input moment `p` is at most `A * ‖D‖`, where `A` compares the `q`-th and
`p`-th moments of scalar random sums. The coefficient law is any field-symmetric probability
law. -/
theorem familyBound_le_mul_of_ae_norm_kernel_le {K : R → S → ℝ} (hν : SymmetricLaw 𝕜 id ν)
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hA : MomentBound ν 𝕜 q p A)
    (hD : ∀ φ, ∀ᵐ t ∂μ', Integrable (fun s ↦ K t s * φ s) μ ∧ D φ t = ∫ s, K t s * φ s ∂μ)
    (hF : ∀ T ∈ F, ∃ k : R → S → 𝕜, (∀ᵐ t ∂μ', ∀ᵐ s ∂μ, ‖k t s‖ ≤ K t s) ∧
      ∀ φ, ∀ᵐ t ∂μ', T φ t = ∫ s, k t s * φ s ∂μ) :
    familyBound ν q p F ≤ A * ‖D‖ₑ := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨T₀, hT₀⟩
  · simp
  -- A dominating kernel is nonnegative, so `D` is a positive operator.
  obtain ⟨k₀, hk₀, -⟩ := hF T₀ hT₀
  have hpos : D.IsPositiveOnLp := isPositiveOnLp_iff.2 fun φ hφ ↦ by
    filter_upwards [hD φ, hk₀] with t ht hK
    rw [ht.2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hK, hφ] with s hs hφs
    exact mul_nonneg ((norm_nonneg _).trans hs) hφs
  refine familyBound_le_mul_of_ae_norm_le hν hp hq hA hpos fun T hT φ ↦ ?_
  obtain ⟨k, hk, hTk⟩ := hF T hT
  filter_upwards [hD (Lp.normLp φ), hk, hTk φ] with t ht hkt hTt
  rw [ht.2, hTt]
  refine norm_integral_le_of_norm_le ht.1 ?_
  filter_upwards [hkt, Lp.coeFn_normLp φ] with s hs hφ
  rw [norm_mul, hφ]
  gcongr

end Real

/-! ### Positive operators over the scalar field -/

section RCLike

open scoped ComplexOrder

variable {U : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q μ'}

/-- **Domination by a positive operator over `𝕜`.** Let `1 ≤ p, q < ∞` and let
`U : Lᵖ(μ) → L^q(μ')` be a positive operator over `𝕜 = ℝ` or `ℂ`. If every operator `T` of a family
satisfies `|T φ| ≤ |U |φ||` almost everywhere, for all `φ`, then the bound of the family with
output moment `q` and input moment `p` is at most `A * ‖U‖`, where `A` compares the `q`-th and
`p`-th moments of scalar random sums. -/
theorem familyBound_le_mul_of_ae_norm_le_norm_apply (hν : SymmetricLaw 𝕜 id ν) (hp : p ≠ ∞)
    (hq : q ≠ ∞) (hA : MomentBound ν 𝕜 q p A) (hU : U.IsPositiveOnLp)
    (hF : ∀ T ∈ F, ∀ φ, ∀ᵐ t ∂μ', ‖T φ t‖ ≤ ‖U (Lp.ofRealLI 𝕜 p μ (Lp.normLp φ)) t‖) :
    familyBound ν q p F ≤ A * ‖U‖ₑ := by
  obtain ⟨D, hD, hDU, hres⟩ := hU.exists_real_restriction
  have hnorm : ‖D‖ₑ = ‖U‖ₑ := by rw [← ofReal_norm, hDU, ofReal_norm]
  rw [← hnorm]
  refine familyBound_le_mul_of_ae_norm_le hν hp hq hA hD fun T hT φ ↦ ?_
  filter_upwards [hF T hT φ, Lp.coeFn_ofRealLI (𝕜 := 𝕜) (D (Lp.normLp φ)),
    hD.ae_nonneg ((Lp.coeFn_nonneg _).2 (Lp.normLp_nonneg φ))] with t ht hDt h0
  rwa [← hres, hDt, RCLike.norm_ofReal, abs_of_nonneg h0] at ht

/-- At equal exponents and for a field-symmetric law with finite nonzero `p`-th moment, the family
of all operators dominated by a positive operator `U : Lᵖ(μ) → Lᵖ(μ')` has bound exactly `‖U‖`,
`1 ≤ p < ∞`. -/
theorem familyBound_setOf_ae_norm_le_norm_apply {U : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ'}
    (hν : SymmetricLaw 𝕜 id ν) (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞)
    (hp : p ≠ ∞) (hU : U.IsPositiveOnLp) :
    familyBound ν p p {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ' | ∀ φ, ∀ᵐ t ∂μ',
      ‖T φ t‖ ≤ ‖U (Lp.ofRealLI 𝕜 p μ (Lp.normLp φ)) t‖} = ‖U‖ₑ := by
  refine le_antisymm ?_ (eNorm_le_familyBound h0 htop fun φ ↦ ?_)
  · exact (familyBound_le_mul_of_ae_norm_le_norm_apply (A := 1) hν hp hp
      (momentBound_iff.2 fun _ _ ↦ by simp) hU fun _ hT ↦ hT).trans_eq
        (by rw [ENNReal.coe_one, one_mul])
  · filter_upwards [hU.ae_norm_le_re_of_ae_norm_le (Lp.coeFn_ofRealLI_normLp φ).symm.le] with t ht
    exact ht.trans (RCLike.re_le_norm _)

end RCLike

end TauCeti.RBounded
