/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
public import TauCeti.Probability.RandomSums.Norm.Double
public import TauCeti.Probability.RandomSums.Norm.Sign
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Realization

/-!
# Finite coefficient spaces for product laws

`TauCeti.finiteCoefficientSpace` is the range of the existing finite synthesis map into
`Lᵖ` on a finite product probability space. Its inherited norm is the product-law random-sum
norm of the coefficients. For sign-symmetric laws with finite nonzero scalar moment and
`1 ≤ p ≤ ∞`, `TauCeti.finiteCoefficientEquiv`
identifies this space linearly with all vector tuples. These finite spaces provide domains
and codomains for diagonal operators on random sums without requiring complete vector spaces.

On an arbitrary probability space, the coefficient norm `TauCeti.jointSumNorm` of finitely many
members of an independent family with a common law `ν` is `ν.lawNorm`
(`ProbabilityTheory.iIndepFun.jointSumNorm_comp_eq_lawNorm`), and for the conjugated coordinates it
is the random-sum norm of the conjugate law `ν.map star`
(`ProbabilityTheory.iIndepFun.jointSumNorm_conj_comp_eq_lawNorm`).

For an array of vectors, `TauCeti.finiteCoefficientProdEquiv` identifies the finite span
of sums with independent entries with the iterated space obtained by synthesizing each
row and then the tuple of rows. Both directions are continuous. Even without symmetry
or a nonzero moment, the norm of iterated synthesis is the double random norm by Fubini.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.3, pp. 26–28, §7.5.a, Proposition 7.5.4, pp. 132–133, and §8.1.a, pp. 168–170.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal ComplexConjugate

namespace ProbabilityTheory.iIndepFun

variable {Ω ι κ 𝕜 X : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [Fintype κ]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {μ : Measure Ω} {ν : Measure 𝕜} {a : ι → Ω → 𝕜}

/-- The coefficient sums of finitely many members `a (e k)` of an independent family with common law
`ν` have the norm `ν.lawNorm`, at every exponent. -/
theorem jointSumNorm_comp_eq_lawNorm [OpensMeasurableSpace 𝕜] (hi : iIndepFun a μ) {e : κ → ι}
    (he : Function.Injective e) (ha : ∀ k, HasLaw (a (e k)) ν μ) (q : ℝ≥0∞) (x : κ → X) :
    TauCeti.jointSumNorm (fun k ↦ a (e k)) q μ x = ν.lawNorm q x := by
  rw [TauCeti.jointSumNorm_def]
  exact (hi.precomp he).eLpNorm_sum_smul_eq_lawNorm ha q x

/-- The coefficient sums of the conjugates of finitely many members `a (e k)` of an independent
family with common law `ν` have the random-sum norm of the conjugate law `ν.map star`, at every
exponent. -/
theorem jointSumNorm_conj_comp_eq_lawNorm [BorelSpace 𝕜] (hi : iIndepFun a μ) {e : κ → ι}
    (he : Function.Injective e) (ha : ∀ k, HasLaw (a (e k)) ν μ) (q : ℝ≥0∞) (x : κ → X) :
    TauCeti.jointSumNorm (fun k ω ↦ conj (a (e k) ω)) q μ x = (ν.map star).lawNorm q x := by
  have hs : Measurable (star : 𝕜 → 𝕜) := continuous_star.measurable
  exact jointSumNorm_comp_eq_lawNorm (a := fun i ω ↦ star (a i ω)) (hi.comp _ fun _ ↦ hs) he
    (fun k ↦ (show HasLaw star (ν.map star) ν from ⟨hs.aemeasurable, rfl⟩).comp (ha k)) q x

end ProbabilityTheory.iIndepFun

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The finite coordinate space for a scalar law with finite `p`-moment, equipped with the
norm inherited from `Lᵖ` on its finite product probability space. Its elements are the sums
`∑ i, z i • x i` with vector coefficients `x`. -/
abbrev finiteCoefficientSpace (hν : MemLp id p ν) (ι X : Type*) [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :=
  LinearMap.range (synthesisLp (X := X) fun i : ι ↦
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i))

/-- Synthesis along the independent coordinate functions realizes the product-law norm. -/
theorem eNorm_synthesisLp_coordinates (hν : MemLp id p ν) (x : ι → X) :
    ‖synthesisLp (X := X) (fun i : ι ↦
      hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i)) x‖ₑ =
        lawNorm ν p x := by
  simp only [enorm_synthesisLp, jointSumNorm_def, lawNorm_def, Function.comp_apply,
    id_eq, Function.eval]

/-- The random norm of the synthesized rows is the double random norm of the array,
for any probability law with finite scalar moment. -/
theorem lawNorm_synthesisLp_coordinates (hν : MemLp id p ν) (x : ι × κ → X) :
    lawNorm ν p (fun i ↦ synthesisLp (fun j : κ ↦
      hν.comp_measurePreserving (measurePreserving_eval (fun _ : κ ↦ ν) j))
        (fun j ↦ x (i, j))) = doubleNorm ν p x := by
  rw [lawNorm_def, doubleNorm_def,
    eLpNorm_prod_eq_eLpNorm_eLpNorm (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable,
    ← eLpNorm_eNorm _ (hν.sum_smul_pi _).aestronglyMeasurable]
  congr 1
  funext a
  simp only [← map_smul, ← _root_.map_sum]
  rw [eNorm_synthesisLp_coordinates hν, lawNorm_def]
  congr 1
  funext b
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

variable [ν.IsNegInvariant]

/-- Finite tuples identify linearly with the finite coefficient space of a sign-symmetric law
with finite nonzero scalar moment.
The target carries the random-sum norm, while the domain here has its usual product norm. -/
def finiteCoefficientEquiv (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0) :
    (ι → X) ≃ₗ[𝕜] finiteCoefficientSpace hν ι X := by
  let ha := fun i : ι ↦ hν.comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ ν) i)
  have hinj : Function.Injective (synthesisLp (X := X) ha) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz : lawNorm ν p x = 0 := by
      rw [← eNorm_synthesisLp_coordinates hν, hx, eNorm_zero]
    exact (lawNorm_eq_zero_iff h0).mp hz
  exact LinearEquiv.ofInjective (synthesisLp (X := X) ha) hinj

/-- The coefficient equivalence sends a tuple to its finite synthesis. -/
theorem finiteCoefficientEquiv_apply (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0) (x : ι → X) :
    finiteCoefficientEquiv (p := p) hν h0 x = (synthesisLp (X := X) fun i : ι ↦
      hν.comp_measurePreserving
        (measurePreserving_eval (fun _ : ι ↦ ν) i)).rangeRestrict x := (rfl)

/-- The underlying `Lp` class of a coefficient tuple is its finite synthesis. -/
@[simp]
theorem coe_finiteCoefficientEquiv (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (x : ι → X) :
    (finiteCoefficientEquiv hν h0 x : Lp X p (Measure.pi fun _ : ι ↦ ν)) =
      synthesisLp (fun i ↦ hν.comp_measurePreserving
        (measurePreserving_eval (fun _ : ι ↦ ν) i)) x := (rfl)

/-- The coefficient equivalence realizes the random-sum norm on its target. -/
theorem eNorm_finiteCoefficientEquiv (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0) (x : ι → X) :
    ‖finiteCoefficientEquiv (p := p) hν h0 x‖ₑ = lawNorm ν p x := by
  rw [← ofReal_norm, ← Submodule.norm_coe, ofReal_norm, coe_finiteCoefficientEquiv,
    eNorm_synthesisLp_coordinates hν]

/-- Synthesis into the finite coefficient space is continuous in the tuple. -/
@[fun_prop]
theorem continuous_finiteCoefficientEquiv (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0) :
    Continuous (finiteCoefficientEquiv (ι := ι) (X := X) hν h0) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  simp only [Function.comp_def, coe_finiteCoefficientEquiv]
  exact continuous_synthesisLp _

/-- Recovering the tuple from a finite random sum is continuous, even for incomplete fibres. -/
@[fun_prop]
theorem continuous_finiteCoefficientEquiv_symm (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0) :
    Continuous (finiteCoefficientEquiv (ι := ι) (X := X) hν h0).symm := by
  refine AddMonoidHomClass.continuous_of_bound _ (eLpNorm id p ν).toReal⁻¹ fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (finiteCoefficientEquiv hν h0).surjective y
  rw [LinearEquiv.symm_apply_apply]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  let e : Unit ↪ ι := ⟨fun _ ↦ i, Function.injective_of_subsingleton _⟩
  have h := lawNorm_comp_embedding_le (ν := ν) (p := p) Fact.out e x
  rw [aestronglyMeasurable_id.lawNorm_of_subsingleton (), ← eNorm_finiteCoefficientEquiv hν h0] at h
  rw [le_inv_mul_iff₀ (ENNReal.toReal_pos h0 hν.eLpNorm_ne_top)]
  have he : e () = i := rfl
  simpa only [ENNReal.toReal_mul, toReal_eNorm, Function.comp_apply, he] using
    ENNReal.toReal_mono eNorm_ne_top h

variable (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)

/-- The finite coefficient equivalence with the product topology on tuples and the
inherited `Lp` topology on their synthesis. -/
def finiteCoefficientContinuousLinearEquiv : (ι → X) ≃L[𝕜] finiteCoefficientSpace hν ι X where
  toLinearEquiv := finiteCoefficientEquiv hν h0
  continuous_toFun := continuous_finiteCoefficientEquiv hν h0
  continuous_invFun := continuous_finiteCoefficientEquiv_symm hν h0

/-- The continuous coefficient equivalence acts by the original synthesis map. -/
@[simp]
theorem coe_finiteCoefficientContinuousLinearEquiv :
    ⇑(finiteCoefficientContinuousLinearEquiv (ι := ι) (X := X) hν h0) =
      finiteCoefficientEquiv hν h0 := (rfl)

/-- Its inverse recovers the original coefficient tuple. -/
@[simp]
theorem coe_finiteCoefficientContinuousLinearEquiv_symm :
    ⇑(finiteCoefficientContinuousLinearEquiv (ι := ι) (X := X) hν h0).symm =
      (finiteCoefficientEquiv hν h0).symm := (rfl)

/-- For a sign-symmetric law with finite moment, the finite coefficient space
of a Banach space is complete in its random-sum norm. -/
theorem _root_.MeasureTheory.MemLp.completeSpace_finiteCoefficientSpace [CompleteSpace X]
    (hν : MemLp id p ν) :
    CompleteSpace (finiteCoefficientSpace hν ι X) := by
  by_cases h0 : eLpNorm id p ν = 0
  · have hbot : finiteCoefficientSpace hν ι X = ⊥ := by
      apply LinearMap.range_eq_bot.mpr
      ext1 x
      rw [LinearMap.zero_apply, ← eNorm_eq_zero, eNorm_synthesisLp_coordinates hν]
      exact lawNorm_eq_zero_of_eLpNorm_eq_zero (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' h0 x
    rw [hbot]
    exact completeSpace_coe_iff_isComplete.mpr (by
      rw [Submodule.bot_coe]
      exact isCompact_singleton.isComplete)
  let e := finiteCoefficientContinuousLinearEquiv (ι := ι) (X := X) hν h0
  exact (e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).mp inferInstance

/-- The norm of iterated synthesis, first within each row and then over the rows, is the
double random norm of the array. -/
theorem lawNorm_finiteCoefficientEquiv (x : ι × κ → X) :
    lawNorm ν p (fun i ↦ finiteCoefficientEquiv hν h0 (fun j ↦ x (i, j))) =
      doubleNorm ν p x := by
  rw [← LinearIsometry.lawNorm_comp (finiteCoefficientSpace hν κ X).subtypeₗᵢ]
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, coe_finiteCoefficientEquiv]
  exact lawNorm_synthesisLp_coordinates hν x

/-- The coordinate bijection from the finite span of independent entry sums to the
iterated finite coefficient space. It preserves the vector attached to each pair of indices. -/
def finiteCoefficientProdEquiv (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (ι κ E : Type*) [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    finiteCoefficientSpace hν (ι × κ) E ≃L[𝕜]
      finiteCoefficientSpace hν ι (finiteCoefficientSpace hν κ E) := by
  let c : (ι × κ → E) ≃L[𝕜] (ι → κ → E) :=
    { Homeomorph.piCurry with toLinearEquiv := LinearEquiv.curry 𝕜 E ι κ }
  exact (finiteCoefficientContinuousLinearEquiv hν h0).symm.trans <| c.trans <|
    (ContinuousLinearEquiv.piCongrRight fun _ ↦ finiteCoefficientContinuousLinearEquiv hν h0).trans
      (finiteCoefficientContinuousLinearEquiv hν h0)

/-- Independent entry synthesis is sent to iterated synthesis of the same array. -/
@[simp]
theorem finiteCoefficientProdEquiv_apply (x : ι × κ → X) :
    finiteCoefficientProdEquiv hν h0 ι κ X (finiteCoefficientEquiv hν h0 x) =
      finiteCoefficientEquiv hν h0 (fun i ↦ finiteCoefficientEquiv hν h0 (fun j ↦ x (i, j))) := by
  -- The defining composition first recovers the array, then synthesizes its rows.
  exact congrArg (fun y : ι × κ → X ↦ finiteCoefficientEquiv hν h0
    fun i ↦ finiteCoefficientEquiv hν h0 fun j ↦ y (i, j))
    ((finiteCoefficientEquiv hν h0).symm_apply_apply x)

/-- The inverse sends iterated synthesis to independent entry synthesis. -/
@[simp]
theorem finiteCoefficientProdEquiv_symm_apply (x : ι → κ → X) :
    (finiteCoefficientProdEquiv hν h0 ι κ X).symm
      (finiteCoefficientEquiv hν h0 fun i ↦ finiteCoefficientEquiv hν h0 (x i)) =
        finiteCoefficientEquiv hν h0 (Function.uncurry x) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, finiteCoefficientProdEquiv_apply]
  simp only [Function.uncurry_apply_pair]

end TauCeti
