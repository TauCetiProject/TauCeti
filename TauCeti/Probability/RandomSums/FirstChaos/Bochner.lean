/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.FirstChaos.Basic
import TauCeti.Analysis.Normed.Group.Submodule
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.RandomSums.Bochner

/-!
# Interchanging completed coefficient spaces with Bochner spaces

Let `X` be a Banach space, `1 ≤ p ≤ ∞` and `1 ≤ s < ∞`, and let `a` be a family of scalar `Lᵖ`
classes on a probability space. Write `C(X)` for the coefficient space `firstChaos a X`, the closed
span in `Lᵖ(P; X)` of the elementary tensors `a i ⊗ x`. If the moments at `min p s` and `max p s`
of finite sums with coefficients in `X` are comparable with constant `K`, then `C(Lˢ(μ; X))` is
isomorphic to `Lˢ(μ; C(X))` (`TauCeti.firstChaos_bochner_equiv`). The forward map is contractive
when `p ≤ s`, the inverse when `s ≤ p`, and the other direction costs at most `K`. In particular
the interchange is isometric at equal exponents.

No independence or uniqueness of expansions is required. The index set and the spatial measure
are arbitrary, but the spatial exponent `s` must be finite. Only the finite sums need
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
  {P : Measure Ω} {μ : Measure T} {p s : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem firstChaos.synthesis_eq_lsum (a : ι → Lp 𝕜 p P) :
    synthesis a (E := E) = Finsupp.lsum 𝕜 fun i ↦ (chaosTerm a i).toLinearMap :=
  Finsupp.lhom_ext fun i x ↦ by simp

private theorem eNorm_sum_chaosTerm (a : ι → Lp 𝕜 p P) (t : Finset ι) (f : ι → E) :
    ‖∑ i ∈ t, chaosTerm a i (f i)‖ₑ = eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) p P := by
  rw [← Submodule.eNorm_coe, Submodule.coe_sum]
  simp only [coe_chaosTerm, Lp.eNorm_def,
    eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp t a f)]

variable [Fact (1 ≤ s)]

private theorem eNorm_sum_compLp_chaosTerm (a : ι → Lp 𝕜 p P) (t : Finset ι)
    (f : ι → Lp E s μ) :
    ‖∑ i ∈ t, (chaosTerm a i).compLp (f i)‖ₑ =
      eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) p P) s μ := by
  rw [Lp.eNorm_def, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_fun_finsetSum t (fun i ↦ (chaosTerm a i).compLp (f i)),
    (Filter.eventually_all_finset t).2 fun i _ ↦ (chaosTerm a i).coeFn_compLp (f i)] with x hx hx'
  rw [hx, Finset.sum_congr rfl (fun i hi ↦ hx' i hi)]
  exact eNorm_sum_chaosTerm a t (fun i ↦ f i x)

variable [IsProbabilityMeasure P] {K : ℝ≥0}

private theorem norm_synthesis_bounds (a : ι → Lp 𝕜 p P) (hs : s ≠ ∞)
    (hcmp : ∀ (t : Finset ι) (x : ι → E),
      eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) (max p s) P ≤
        K * eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) (min p s) P)
    (b : ι →₀ Lp E s μ) :
    let X := firstChaos.synthesis a b
    let Y := Finsupp.lsum 𝕜 (fun i ↦ ((chaosTerm a i).compLpL s μ).toLinearMap) b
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
    simp only [X, firstChaos.synthesis_eq_lsum, Finsupp.lsum_apply, Finsupp.sum,
      ContinuousLinearMap.coe_coe, eNorm_sum_chaosTerm]
    exact eLpNorm_finsetSum_smul_Lp_mem_Icc (fun i ↦ Lp.aestronglyMeasurable (a i))
      hs b.support b
  have hy : ‖Y‖ₑ = N p := by
    simp only [Y, Finsupp.lsum_apply, Finsupp.sum, ContinuousLinearMap.coe_coe,
      compLpL_apply, eNorm_sum_compLp_chaosTerm]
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

/-- **Bochner interchange for completed coefficient spaces.** Let `E` be a Banach space,
`1 ≤ p ≤ ∞` and `1 ≤ s < ∞`, and let `a` be a family of scalar `Lᵖ` classes on a probability
space. A uniform comparison of the moments at `min p s` and `max p s` on finite sums in `E` gives
an isomorphism from `firstChaos a (Lˢ(μ; E))` onto `Lˢ(μ; firstChaos a E)` taking `a i ⊗ f` to the
class of `x ↦ a i ⊗ f x`. The forward bound is one for `p ≤ s`, and the inverse bound is one for
`s ≤ p`. -/
theorem firstChaos_bochner_equiv [CompleteSpace E] (a : ι → Lp 𝕜 p P) (hs : s ≠ ∞)
    (hcmp : ∀ (t : Finset ι) (x : ι → E),
      eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) (max p s) P ≤
        K * eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) (min p s) P) :
    ∃ U : firstChaos a (Lp E s μ) ≃L[𝕜] Lp (firstChaos a E) s μ,
      ‖U.toContinuousLinearMap‖ ≤ (if p ≤ s then 1 else (K : ℝ)) ∧
      ‖U.symm.toContinuousLinearMap‖ ≤ (if s ≤ p then 1 else (K : ℝ)) ∧
      ∀ i f, U (chaosTerm a i f) = (chaosTerm a i).compLp f := by
  let X := firstChaos.synthesis a (E := Lp E s μ)
  let Y := Finsupp.lsum 𝕜 fun i ↦ ((chaosTerm a i (E := E)).compLpL s μ).toLinearMap
  have hX : DenseRange X := firstChaos.denseRange_synthesis a
  have hY : DenseRange Y := denseRange_lsum_compLpL _
    (firstChaos.synthesis_eq_lsum a (E := E) ▸ firstChaos.denseRange_synthesis a) hs
  let e := LinearEquiv.refl 𝕜 (ι →₀ Lp E s μ)
  have h := norm_synthesis_bounds (μ := μ) a hs hcmp
  have h₁ (b) : ‖Y (e b)‖ ≤ (if p ≤ s then 1 else (K : ℝ)) * ‖X b‖ := (h b).1
  have h₂ (b) : ‖X (e.symm b)‖ ≤ (if s ≤ p then 1 else (K : ℝ)) * ‖Y b‖ := (h b).2
  refine ⟨e.extend X Y hX ⟨_, h₁⟩ hY ⟨_, h₂⟩, ?_, ?_, fun i f ↦ ?_⟩
  · exact opNorm_le_bound _ (by split_ifs <;> positivity)
      (e.norm_extend_le X Y _ hX h₁ hY ⟨_, h₂⟩)
  · exact opNorm_le_bound _ (by split_ifs <;> positivity)
      (e.norm_extend_symm_le X Y _ hX ⟨_, h₁⟩ hY h₂)
  · rw [← firstChaos.synthesis_single, LinearEquiv.extend_eq]
    simp [Y, e]

end TauCeti
