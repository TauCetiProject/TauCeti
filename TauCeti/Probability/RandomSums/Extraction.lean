/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Coordinates
public import TauCeti.Probability.RandomSums.Expansion
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.MeasureTheory.Function.Lp.Unconditional

/-!
# Bounded coefficient extraction for independent random sums

For independent centered nonzero scalar coordinates `a i` in `Lᵖ`, the vector coefficients
of every element of the closed span of finite sums are recovered by continuous linear maps.
The bound for the map at `i` is the reciprocal of `‖a i‖`, even when `p = ∞`. The result
applies also to any subspace of this closed span.

The expansion is unconditional. Thus `TauCeti.countable_support_of_summable_compLp_toSpanSingleton`
gives countable support, and `iIndepFun.monotone_norm_sum_compLp_toSpanSingleton` and
`iIndepFun.norm_eq_iSup_norm_sum_compLp_toSpanSingleton` identify the norm as the increasing
supremum of the finite truncation norms.

A uniform upper bound on the scalar norms gives a bounded injection from vector-valued
`ℓ¹` into the closed span. A positive uniform lower bound gives a bounded injection from the
span into vector-valued `ℓ∞`. The two maps preserve coefficients, so their composite is
the usual inclusion. The bounds need not agree, and the index set is arbitrary.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.3, pp. 26–28.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {μ : Measure Ω}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → Lp 𝕜 p μ} {V : Submodule 𝕜 (Lp E p μ)}

/-- On the closed span of independent centered nonzero coordinates and on every subspace
of it, the unique coefficients of the unconditional expansion depend continuously and
linearly on the sum. Each coordinate map has norm at most `‖a i‖⁻¹`. -/
theorem exists_coefficient_maps
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    (ha : ∀ i, a i ≠ 0)
    (hV : (V : Set (Lp E p μ)) ⊆ closure (Set.range (fun b : ι →₀ E ↦
      b.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i)))) :
    ∃ c : ι → (V →L[𝕜] E), (∀ i, ‖c i‖₊ ≤ ‖a i‖₊⁻¹) ∧
      ∀ (F : V) (x : ι → E),
        HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) (F : Lp E p μ) ↔
          x = fun i ↦ c i F := by
  choose x hx using fun F : V ↦
    (hi.mem_closure_range_compLp_toSpanSingleton_iff hmean).1 (hV F.property)
  have heq (F : V) (y : ι → E) :
      HasSum (fun i ↦ (toSpanSingleton 𝕜 (y i)).compLp (a i)) (F : Lp E p μ) ↔ y = x F :=
    ⟨fun hy ↦ hi.eq_of_hasSum_compLp_toSpanSingleton hmean ha hy (hx F),
      fun h ↦ h.symm ▸ hx F⟩
  let L : V →ₗ[𝕜] (ι → E) :=
    { toFun := x
      map_add' := fun F G ↦ by
        apply Eq.symm
        apply (heq (F + G) (x F + x G)).mp
        simpa only [Submodule.coe_add, Pi.add_apply, toSpanSingleton_add, add_compLp] using
          (hx F).add (hx G)
      map_smul' := fun z F ↦ by
        apply Eq.symm
        apply (heq (z • F) (z • x F)).mp
        simpa only [Submodule.coe_smul_of_tower, Pi.smul_apply, toSpanSingleton_smul,
          smul_compLp] using (hx F).const_smul z }
  let C (i : ι) := (LinearMap.proj i).comp L
  have hC (i : ι) (F : V) : ‖C i F‖ ≤ ‖a i‖⁻¹ * ‖F‖ := by
    rw [le_inv_mul_iff₀ (norm_pos_iff.mpr (ha i))]
    exact hi.norm_mul_norm_le_of_hasSum_compLp_toSpanSingleton (hx F) i (fun j _ ↦ hmean j)
  refine ⟨fun i ↦ (C i).mkContinuous _ (hC i), fun i ↦ ?_, heq⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_inv, coe_nnNorm]
  exact (C i).mkContinuous_norm_le (by positivity) (hC i)

/-- A positive lower bound `d` on the scalar coordinate norms gives an injection into
vector-valued `ℓ∞` of norm at most `1 / d`, sending each sum to its coefficients. -/
theorem exists_injective_lpInfty_of_le_nnNorm
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    {d : ℝ≥0} (hd : 0 < d) (ha : ∀ i, d ≤ ‖a i‖₊)
    (hV : (V : Set (Lp E p μ)) ⊆ closure (Set.range (fun b : ι →₀ E ↦
      b.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i)))) :
    ∃ T : V →L[𝕜] lp (fun _ : ι ↦ E) ∞, Function.Injective T ∧ ‖T‖₊ ≤ d⁻¹ ∧
      ∀ (F : V) (x : ι → E),
        HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) (F : Lp E p μ) ↔
          x = ⇑(T F) := by
  obtain ⟨c, hc, hsum⟩ := hi.exists_coefficient_maps hmean
    (fun i ↦ nnNorm_pos.mp (hd.trans_le (ha i))) hV
  have hb (i : ι) : ‖c i‖₊ ≤ d⁻¹ := (hc i).trans (inv_anti₀ hd (ha i))
  let T := piLpInfty c d⁻¹ hb
  have hT (F : V) : ⇑(T F) = fun i ↦ c i F := funext fun i ↦ piLpInfty_apply _ _ _ F i
  refine ⟨T, ?_, nnnorm_piLpInfty_le .., fun F x ↦ by rw [hT, hsum]⟩
  intro F G hFG
  apply Subtype.ext
  exact ((hsum F _).2 (hT F)).unique ((hsum G _).2 (by rw [hFG, hT]))

/-- For nonzero independent centered scalar coordinates with norms bounded by `D`,
synthesis injects vector-valued `ℓ¹` into the closed span with norm at most `D`.
The codomain can be any subspace containing that span. -/
theorem exists_injective_lpOne_of_nnNorm_le
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    (ha : ∀ i, a i ≠ 0) {D : ℝ≥0} (hD : ∀ i, ‖a i‖₊ ≤ D)
    (hV : closure (Set.range (fun b : ι →₀ E ↦
      b.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i))) ⊆ (V : Set (Lp E p μ))) :
    ∃ S : lp (fun _ : ι ↦ E) 1 →L[𝕜] V, Function.Injective S ∧ ‖S‖₊ ≤ D ∧
      ∀ x, HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) (S x : Lp E p μ) := by
  obtain ⟨S, hS, hsum⟩ := TauCeti.exists_lpOne_synthesis (E := E) hD
  have hmem (x) : S x ∈ V :=
    hV (Lp.mem_closure_range_compLp_toSpanSingleton_of_hasSum (hsum x))
  refine ⟨S.codRestrict V hmem, ?_, ?_, fun x ↦ by rw [coe_codRestrict_apply]; exact hsum x⟩
  · intro x y hxy
    have heq : S x = S y := by simpa only [coe_codRestrict_apply] using congrArg Subtype.val hxy
    exact lp.ext (hi.eq_of_hasSum_compLp_toSpanSingleton hmean ha (hsum x) (heq.symm ▸ hsum y))
  · rw [← NNReal.coe_le_coe, coe_nnNorm, (S.codRestrict V hmem).opNorm_ext S (fun _ ↦ rfl)]
    exact_mod_cast hS

end ProbabilityTheory.iIndepFun
