/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Analysis.Normed.Group.Submodule
import TauCeti.Analysis.Normed.Operator.RangeClosure.Synthesis
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.RandomSums.Bochner

/-!
# Interchanging closed spans of random sums with Bochner spaces

Let `1 ≤ p ≤ ∞` and `1 ≤ s < ∞`, and write `C(X)` for the closed span in `Lᵖ(P; X)` of the
elementary tensors `a i ⊗ x`. If the moments at `min p s` and `max p s` of finite sums are
comparable with constant `K`, then `C(Lˢ(μ; X))` is isomorphic to `Lˢ(μ; C(X))`. The forward
map is contractive when `p ≤ s`, the inverse when `s ≤ p`, and the other direction costs at
most `K`. In particular the interchange is isometric at equal exponents.

The coefficients are scalar classes on a common probability space. No independence
or uniqueness of expansions is required. The index set and the spatial measure are
arbitrary, but the spatial exponent `s` must be finite. Only the finite sums need
simultaneous representatives.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.3, pp. 27–29.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti

variable {ι Ω T 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {P : Measure Ω} {μ : Measure T} {p s : ℝ≥0∞}

variable [Fact (1 ≤ p)] [Fact (1 ≤ s)] {a : ι → Lp 𝕜 p P}
  {C : Submodule 𝕜 (Lp E p P)} {D : Submodule 𝕜 (Lp (Lp E s μ) p P)}
  {L : ι → E →L[𝕜] C} {R : ι → Lp E s μ →L[𝕜] D}

private theorem eNorm_sum_synthesis {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {V : Submodule 𝕜 (Lp X p P)} {M : ι → X →L[𝕜] V}
    (hM : ∀ i x, (M i x : Lp X p P) = (toSpanSingleton 𝕜 x).compLp (a i))
    (t : Finset ι) (f : ι → X) :
    ‖∑ i ∈ t, M i (f i)‖ₑ = eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) p P := by
  rw [← Submodule.eNorm_coe, Submodule.coe_sum]
  simp only [hM, Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp t a f)]

private theorem eNorm_sum_compLp_synthesis
    (hL : ∀ i x, (L i x : Lp E p P) = (toSpanSingleton 𝕜 x).compLp (a i))
    (t : Finset ι) (f : ι → Lp E s μ) :
    ‖∑ i ∈ t, (L i).compLp (f i)‖ₑ =
      eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) p P) s μ := by
  rw [Lp.eNorm_def, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_fun_finsetSum t (fun i ↦ (L i).compLp (f i)),
    (Filter.eventually_all_finset t).2 fun i _ ↦ (L i).coeFn_compLp (f i)] with x hx hx'
  rw [hx, Finset.sum_congr rfl (fun i hi ↦ hx' i hi)]
  exact eNorm_sum_synthesis hL t (fun i ↦ f i x)

variable [IsProbabilityMeasure P] {K : ℝ≥0}

private theorem norm_synthesis_bounds
    (hL : ∀ i x, (L i x : Lp E p P) = (toSpanSingleton 𝕜 x).compLp (a i))
    (hR : ∀ i f, (R i f : Lp (Lp E s μ) p P) = (toSpanSingleton 𝕜 f).compLp (a i))
    (hs : s ≠ ∞)
    (hcmp : ∀ (t : Finset ι) (x : ι → E),
      eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) (max p s) P ≤
        K * eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) (min p s) P)
    (b : ι →₀ Lp E s μ) :
    let X := Finsupp.lsum 𝕜 (fun i ↦ (R i).toLinearMap) b
    let Y := Finsupp.lsum 𝕜 (fun i ↦ ((L i).compLpL s μ).toLinearMap) b
    ‖Y‖ ≤ (if p ≤ s then 1 else (K : ℝ)) * ‖X‖ ∧
    ‖X‖ ≤ (if s ≤ p then 1 else (K : ℝ)) * ‖Y‖ := by
  intro X Y
  let F : T × Ω → E := fun z ↦ ∑ i ∈ b.support, a i z.2 • b i z.1
  let N (r : ℝ≥0∞) := eLpNorm (fun x ↦ eLpNorm (fun ω ↦ F (x, ω)) r P) s μ
  have hF : StronglyMeasurable F := by
    unfold F
    fun_prop
  have hN : N (max p s) ≤ K * N (min p s) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hF.aestronglyMeasurable.eLpNorm_prod_right
      (.of_forall fun x ↦ hcmp b.support (fun i ↦ b i x)) _
  have hx : ‖X‖ₑ ∈ Set.Icc (N (min p s)) (N (max p s)) := by
    simp only [X, Finsupp.lsum_apply, Finsupp.sum, ContinuousLinearMap.coe_coe,
      eNorm_sum_synthesis hR]
    exact eLpNorm_finsetSum_smul_Lp_mem_Icc (fun i ↦ Lp.aestronglyMeasurable (a i))
      hs b.support b
  have hy : ‖Y‖ₑ = N p := by
    simp only [Y, Finsupp.lsum_apply, Finsupp.sum, ContinuousLinearMap.coe_coe,
      compLpL_apply, eNorm_sum_compLp_synthesis hL]
    rfl
  have h₁ : ‖Y‖ₑ ≤ (if p ≤ s then 1 else (K : ℝ≥0∞)) * ‖X‖ₑ := by
    rw [hy]
    split_ifs with h
    · simpa only [min_eq_left h, one_mul] using hx.1
    · rw [max_eq_left (le_of_not_ge h)] at hN
      exact hN.trans (mul_le_mul_right hx.1 _)
  have h₂ : ‖X‖ₑ ≤ (if s ≤ p then 1 else (K : ℝ≥0∞)) * ‖Y‖ₑ := by
    rw [hy]
    split_ifs with h
    · simpa only [max_eq_left h, one_mul] using hx.2
    · rw [min_eq_left (le_of_not_ge h)] at hN
      exact hx.2.trans hN
  constructor
  · simpa [ENNReal.toReal_mul, apply_ite ENNReal.toReal] using
      ENNReal.toReal_mono (by split_ifs <;> finiteness) h₁
  · simpa [ENNReal.toReal_mul, apply_ite ENNReal.toReal] using
      ENNReal.toReal_mono (by split_ifs <;> finiteness) h₂

/-- **Bochner interchange for closed spans of random sums.** Let `1 ≤ p ≤ ∞` and
`1 ≤ s < ∞`, and let `C` and `D` be the closed spans in `Lᵖ` of the sums with coefficients
in `E` and `Lˢ(μ; E)`, respectively.
A uniform comparison of the two moments on finite sums in `E` gives an isomorphism
from `D` onto `Lˢ(μ; C)` taking `a i ⊗ f` to `x ↦ a i ⊗ f x`. The pointwise identity
is an equality in `Lᵖ(P; E)` for almost every `x`, separately for each generator.
The forward bound is one for `p ≤ s`, and the inverse bound is one for `s ≤ p`. -/
theorem exists_continuousLinearEquiv_Lp_of_moment_comparison [CompleteSpace E]
    (hs : s ≠ ∞)
    (hC : (C : Set (Lp E p P)) = closure (Set.range fun b : ι →₀ E ↦
      b.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i)))
    (hD : (D : Set (Lp (Lp E s μ) p P)) = closure (Set.range fun b : ι →₀ Lp E s μ ↦
      b.sum fun i f ↦ (toSpanSingleton 𝕜 f).compLp (a i)))
    (hcmp : ∀ (t : Finset ι) (x : ι → E),
      eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) (max p s) P ≤
        K * eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) (min p s) P) :
    ∃ U : D ≃L[𝕜] Lp C s μ,
      ‖U.toContinuousLinearMap‖ ≤ (if p ≤ s then 1 else (K : ℝ)) ∧
      ‖U.symm.toContinuousLinearMap‖ ≤ (if s ≤ p then 1 else (K : ℝ)) ∧
      ∀ (i : ι) (f : Lp E s μ) (F : D), F.val = (toSpanSingleton 𝕜 f).compLp (a i) →
        ∀ᵐ x ∂μ, (U F x).val = (toSpanSingleton 𝕜 (f x)).compLp (a i) := by
  have hclosedC : IsClosed (C : Set (Lp E p P)) := hC.symm ▸ isClosed_closure
  have hclosedD : IsClosed (D : Set (Lp (Lp E s μ) p P)) := hD.symm ▸ isClosed_closure
  have : CompleteSpace C := hclosedC.isComplete.completeSpace_coe
  have : CompleteSpace D := hclosedD.isComplete.completeSpace_coe
  let B (i : ι) : E →L[𝕜] Lp E p P := ((lsmul 𝕜 𝕜).flip.compLpL₂ p P).flip (a i)
  let A (i : ι) : Lp E s μ →L[𝕜] Lp (Lp E s μ) p P :=
    ((lsmul 𝕜 𝕜).flip.compLpL₂ p P).flip (a i)
  obtain ⟨L, hL, hdL⟩ := exists_denseRange_lsum_codRestrict B (C := C)
    (by simpa [B, lsmul_flip_apply] using hC)
  obtain ⟨R, hR, hdR⟩ := exists_denseRange_lsum_codRestrict A (C := D)
    (by simpa [A, lsmul_flip_apply] using hD)
  simp only [A, B, flip_apply, compLpL₂_apply_apply, lsmul_flip_apply] at hL hR
  have hd := denseRange_lsum_compLpL (μ := μ) L hdL hs
  let X := Finsupp.lsum 𝕜 fun i ↦ (R i).toLinearMap
  let Y := Finsupp.lsum 𝕜 fun i ↦ ((L i).compLpL s μ).toLinearMap
  let e := LinearEquiv.refl 𝕜 (ι →₀ Lp E s μ)
  have h := norm_synthesis_bounds hL hR hs hcmp
  have h₁ (b) : ‖Y (e b)‖ ≤ (if p ≤ s then 1 else (K : ℝ)) * ‖X b‖ := (h b).1
  have h₂ (b) : ‖X (e.symm b)‖ ≤ (if s ≤ p then 1 else (K : ℝ)) * ‖Y b‖ := (h b).2
  refine ⟨e.extend X Y hdR ⟨_, h₁⟩ hd ⟨_, h₂⟩, ?_, ?_, ?_⟩
  · exact opNorm_le_bound _ (by split_ifs <;> positivity)
      (e.norm_extend_le X Y _ hdR h₁ hd ⟨_, h₂⟩)
  · exact opNorm_le_bound _ (by split_ifs <;> positivity)
      (e.norm_extend_symm_le X Y _ hdR ⟨_, h₁⟩ hd h₂)
  · intro i f F hF
    have hsingle : F = X (Finsupp.single i f) := by
      apply Subtype.ext
      simpa only [X, Finsupp.lsum_single, ContinuousLinearMap.coe_coe, hR] using hF
    rw [hsingle, LinearEquiv.extend_eq, LinearEquiv.refl_apply]
    simp only [Y, Finsupp.lsum_single, ContinuousLinearMap.coe_coe, compLpL_apply]
    filter_upwards [(L i).coeFn_compLp f] with x hx
    rw [hx, hL]

end TauCeti
