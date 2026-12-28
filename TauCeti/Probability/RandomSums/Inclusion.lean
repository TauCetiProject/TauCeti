/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Coordinates
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Probability.RandomSums.Expansion
import TauCeti.Probability.RandomSums.Realization
import TauCeti.Probability.RandomSums.Norm.Symmetric
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.MeasureTheory.Integral.OddSymmetric
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Coefficient-preserving inclusions of random sums

For two systems of independent centered scalar coordinates, a one-sided comparison of
finite sums yields an injection between their closed coefficient spans, provided the target
coordinates are nonzero. The systems may live on different probability spaces. The map
transports unconditional expansions in both directions on its image, even for an uncountable
index set.

For a common symmetric law with nonzero first absolute moment, the sums embed into sums
of independent signs over the reals or uniform phases over the complex numbers. The operator
norm is at most the reciprocal of that moment. This applies in particular to standard Gaussians.

The construction uses the expansion and uniqueness theorems for independent coordinates,
together with `Summable.of_norm_sum_le`. The finite comparison is
`MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1 and 6.3, pp. 10–12 and 26–28.
-/

public section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω Ω' ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω} {ν : Measure Ω'}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {a : ι → Lp 𝕜 p μ} {b : ι → Lp 𝕜 q ν}

variable [CompleteSpace E] {C : Submodule 𝕜 (Lp E p μ)} {D : Submodule 𝕜 (Lp E q ν)}

/-- A uniform comparison of finite sums induces a bounded coefficient-preserving injection
between the completed spans of independent centered coordinates. It also works on any
subspace of the source span and into any subspace containing the target span. Only the
target coordinates are required to be nonzero. -/
theorem exists_injective_of_norm_sum_toSpanSingleton_compLp_le
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    (ha : ∀ i, ∫ ω, a i ω ∂μ = 0) (hb : ∀ i, ∫ ω, b i ω ∂ν = 0)
    (hb₀ : ∀ i, b i ≠ 0)
    (hC : (C : Set (Lp E p μ)) ⊆ closure (Set.range (fun c : ι →₀ E ↦
      c.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i))))
    (hD : closure (Set.range (fun c : ι →₀ E ↦
      c.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (b i))) ⊆ (D : Set (Lp E q ν)))
    {K : ℝ≥0} (hK : ∀ (x : ι → E) (s : Finset ι),
      ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (b i)‖ ≤
        K * ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (a i)‖) :
    ∃ T : C →L[𝕜] D, Function.Injective T ∧ ‖T‖₊ ≤ K ∧ ∀ (F : C) (x : ι → E),
      HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) F.val ↔
      HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (b i)) (T F).val := by
  choose x hx using fun F : C ↦
    (hi.mem_closure_range_compLp_toSpanSingleton_iff ha).1 (hC F.property)
  have hs (F : C) := (hx F).summable.of_norm_sum_le (hK (x F))
  let T (F : C) : D := ⟨_, hD (Lp.mem_closure_range_compLp_toSpanSingleton_of_hasSum
    (hs F).hasSum)⟩
  have ht (F : C) : HasSum (fun i ↦ (toSpanSingleton 𝕜 (x F i)).compLp (b i)) (T F).val :=
    (hs F).hasSum
  have hT (F : C) (y : ι → E) :
      HasSum (fun i ↦ (toSpanSingleton 𝕜 (y i)).compLp (a i)) F.val ↔
      HasSum (fun i ↦ (toSpanSingleton 𝕜 (y i)).compLp (b i)) (T F).val := by
    constructor
    · intro hy
      suffices y = x F by rw [this]; exact ht F
      rcases subsingleton_or_nontrivial E with h | h
      · exact Subsingleton.elim _ _
      · -- The singleton bound forces each source coordinate to be nonzero.
        obtain ⟨v, hv⟩ := exists_ne (0 : E)
        refine hi.eq_of_hasSum_compLp_toSpanSingleton ha (fun i hi₀ ↦ ?_) hy (hx F)
        have hle : ‖b i‖ * ‖v‖ ≤ 0 := by
          simpa [hi₀] using hK (fun _ ↦ v) {i}
        exact (mul_pos (norm_pos_iff.mpr (hb₀ i)) (norm_pos_iff.mpr hv)).not_ge hle
    · intro hy
      rw [hj.eq_of_hasSum_compLp_toSpanSingleton hb hb₀ hy (ht F)]
      exact hx F
  let L : C →ₗ[𝕜] D :=
    { toFun := T
      map_add' := by
        intro F G
        apply Subtype.ext
        have h := (hT (F + G) (x F + x G)).mp (by
          simpa only [Pi.add_apply, toSpanSingleton_add, add_compLp, Submodule.coe_add]
            using (hx F).add (hx G))
        simp only [Pi.add_apply, toSpanSingleton_add, add_compLp] at h
        exact h.unique ((ht F).add (ht G))
      map_smul' := by
        intro c F
        apply Subtype.ext
        have h := (hT (c • F) (c • x F)).mp (by
          simpa only [Pi.smul_apply, toSpanSingleton_smul, smul_compLp, Submodule.coe_smul]
            using (hx F).const_smul c)
        simp only [Pi.smul_apply, toSpanSingleton_smul, smul_compLp] at h
        exact h.unique ((ht F).const_smul c) }
  have hL (F : C) : ‖L F‖ ≤ K * ‖F‖ :=
    le_of_tendsto_of_tendsto' (ht F).norm ((hx F).norm.const_mul _) (hK (x F))
  refine ⟨L.mkContinuous K hL, ?_,
    NNReal.coe_le_coe.mp (L.mkContinuous_norm_le K.coe_nonneg hL), hT⟩
  intro F G hFG
  have he : T F = T G := hFG
  exact Subtype.ext ((hx F).unique ((hT G (x F)).mpr (he ▸ ht F)))

/-- Replace independent coordinates of common symmetric law `g` by independent real signs
or complex phases, preserving all coefficients. If the first absolute moment of `g` is
nonzero, its reciprocal bounds the norm of the resulting injection of closed spans. -/
theorem exists_injective_symmetric_to_unit
    {b : ι → Lp 𝕜 p ν} {D : Submodule 𝕜 (Lp E p ν)}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    {g u : Measure 𝕜} (hg : TauCeti.SymmetricLaw 𝕜 id g) (hg₀ : eLpNorm id 1 g ≠ 0)
    (hu : IsUnitLaw u)
    (ha : ∀ i, HasLaw (a i) g μ) (hb : ∀ i, HasLaw (b i) u ν)
    (hC : (C : Set (Lp E p μ)) ⊆ closure (Set.range (fun c : ι →₀ E ↦
      c.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i))))
    (hD : closure (Set.range (fun c : ι →₀ E ↦
      c.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (b i))) ⊆ (D : Set (Lp E p ν))) :
    ∃ T : C →L[𝕜] D, Function.Injective T ∧ ‖T‖₊ ≤ (eLpNorm id 1 g).toNNReal⁻¹ ∧
      ∀ (F : C) (x : ι → E),
        HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) F.val ↔
        HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (b i)) (T F).val := by
  have hprob (i : ι) : IsProbabilityMeasure u :=
    (hb i).isProbabilityMeasure_iff.mp hj.isProbabilityMeasure
  have := hg.isNegInvariant
  have hmean : ∫ z, z ∂g = 0 := integral_eq_zero_of_odd (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hi.exists_injective_of_norm_sum_toSpanSingleton_compLp_le hj
    (fun i ↦ (ha i).integral_eq.trans hmean)
    (fun i ↦ (hb i).integral_eq.trans hu.integral_id) ?_ hC hD ?_
  · intro i
    have := hprob i
    apply norm_ne_zero_iff.mp
    rw [Lp.norm_def, ((hb i).identDistrib HasLaw.id).eLpNorm_eq,
      hu.eLpNorm_id (one_pos.trans_le Fact.out).ne', ENNReal.toReal_one]
    exact one_ne_zero
  · intro x s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, _⟩
    · simp
    have := hprob i
    have : IsProbabilityMeasure g := (ha i).isProbabilityMeasure_iff.mp hi.isProbabilityMeasure
    have hg₁ := ((ha i).identDistrib HasLaw.id).memLp_snd (Lp.memLp (a i))
    rw [NNReal.coe_inv, ENNReal.coe_toNNReal_eq_toReal,
      le_inv_mul_iff₀ (ENNReal.toReal_pos hg₀ (hg₁.mono_exponent Fact.out).eLpNorm_ne_top)]
    have h := eLpNorm_one_mul_lawNorm_le hu hg (p := p) Fact.out (fun i : s ↦ x i)
    rw [← hj.eNorm_sum_toSpanSingleton_compLp_eq_lawNorm hb x s,
      ← hi.eNorm_sum_toSpanSingleton_compLp_eq_lawNorm ha x s] at h
    simpa only [ENNReal.toReal_mul, toReal_eNorm] using ENNReal.toReal_mono eNorm_ne_top h

/-- **Gaussian-to-unit inclusion.** Replace independent standard Gaussian coordinates by
independent coordinates with the matching unit law (real signs or complex phases), keeping
the vector coefficients. This gives a continuous linear injection of the closed spans with
norm at most the reciprocal of the Gaussian first absolute moment. The two realizations
need not be on the same probability space. -/
theorem exists_injective_gaussian_to_unit
    {b : ι → Lp 𝕜 p ν} {D : Submodule 𝕜 (Lp E p ν)}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    {g u : Measure 𝕜} (hg : IsStandardGaussianLaw g) (hu : IsUnitLaw u)
    (ha : ∀ i, HasLaw (a i) g μ) (hb : ∀ i, HasLaw (b i) u ν)
    (hC : (C : Set (Lp E p μ)) ⊆ closure (Set.range (fun c : ι →₀ E ↦
      c.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i))))
    (hD : closure (Set.range (fun c : ι →₀ E ↦
      c.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (b i))) ⊆ (D : Set (Lp E p ν))) :
    ∃ T : C →L[𝕜] D, Function.Injective T ∧ ‖T‖₊ ≤ (eLpNorm id 1 g).toNNReal⁻¹ ∧
      ∀ (F : C) (x : ι → E),
        HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) F.val ↔
        HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (b i)) (T F).val := by
  refine hi.exists_injective_symmetric_to_unit hj hg.symmetricLaw ?_ hu ha hb hC hD
  intro h
  have h₂ : eLpNorm id 2 g = 0 := eLpNorm_eq_zero_of_ae_zero
    ((eLpNorm_eq_zero_iff one_ne_zero).mp h)
  exact one_ne_zero (hg.eLpNorm_id_two.symm.trans h₂)

end ProbabilityTheory.iIndepFun
