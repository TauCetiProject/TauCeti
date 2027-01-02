/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Divergence.TestFunction
import Mathlib.Analysis.Normed.Group.ControlledClosure
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.MeasureTheory.Function.Lp.MeanZero
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Localizing the divergence equation with zero boundary values

The continuous inf-sup condition for the Stokes equations asks for a bounded lift of
each pressure of integral zero to a velocity with zero boundary values. We work with
one scalar Sobolev function per velocity component. The product norm controls
each component and hence the gradient matrix up to a dimension factor.

For a connected open set of finite measure and a finite exponent, it suffices to lift
smooth compactly supported data of integral zero on each patch of a finite open cover.
Each velocity lift must be smooth and compactly supported in its patch, with its Lᵖ
derivative norm bounded by a patch-dependent constant times the Lᵖ norm of the data.
The local choices need not be linear. The kernel of integration has finite
codimension, so its intersection with the test functions is dense in it by
`Submodule.closure_inf_eq_of_dense`. Mathlib's `controlled_closure_of_complete`
then gives zero-boundary Sobolev lifts for all mean-zero Lᵖ data on each patch.
We split the pressure into such data by correcting the integrals on overlaps, then
extend the Sobolev lifts by zero and sum them to recover the prescribed divergence.
The open mapping theorem then lets us choose global lifts with a uniform bound.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer (2011), Lemmas III.3.1 and III.3.2.
* A. Ern and J.-L. Guermond, *Finite Elements II*, Springer (2021), Lemma 53.9, p. 409.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace TauCeti.W1p0

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι

variable {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

attribute [local instance] W1p0.instNormedAddCommGroup in
/-- Bounded lifting of mean-zero tests extends to mean-zero Lᵖ data with an
arbitrarily small increase in the norm bound. The choices need not be linear. -/
theorem exists_divergenceL_eq_of_testFunction (hp : p ≠ ∞)
    (hμ : μ Ω ≠ ∞) {C : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ φ : 𝓓(Ω, ℝ), (∫ x, φ x ∂μ) = 0 → ∃ v : ι → W1p0 μ Ω p,
      divergenceL v = testFunctionLp p φ ∧ ‖v‖ ≤ C * ‖testFunctionLp (mu := μ) p φ‖)
    (q : Lp ℝ p (μ.restrict Ω)) (hq : ∫ x in Ω, q x ∂μ = 0) :
    ∃ v : ι → W1p0 μ Ω p, divergenceL v = q ∧ ‖v‖ ≤ (C + ε) * ‖q‖ := by
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hμ
  let I : Lp ℝ p (μ.restrict Ω) →L[ℝ] ℝ := univ.setIntegralLp (measure_lt_top _ _)
  let T : 𝓓(Ω, ℝ) →L[ℝ] Lp ℝ p (μ.restrict Ω) :=
    TestFunction.ambientToLp ℝ p (μ.restrict Ω)
  let K := I.ker ⊓ T.range
  have hK : q ∈ closure (K : Set _) := by
    have : FiniteDimensional ℝ (Lp ℝ p (μ.restrict Ω) ⧸ I.ker) :=
      I.toLinearMap.quotKerEquivRange.symm.finiteDimensional
    have hd : DenseRange T := TestFunction.denseRange_ambientToLp_restrict hp
    unfold K
    rw [Submodule.closure_inf_eq_of_dense (D := T.range) I.isClosed_ker hd]
    simp [I, hq]
  let D : (ι → W1p0 μ Ω p) →L[ℝ] Lp ℝ p (μ.restrict Ω) := divergenceL
  let f := D.toLinearMap.toAddMonoidHom.mkNormedAddGroupHom ‖D‖ D.le_opNorm
  have hlift : f.SurjectiveOnWith K.toAddSubgroup C := by
    rintro _ ⟨hzero, φ, rfl⟩
    have he : T φ = testFunctionLp p φ :=
      Lp.ext ((TestFunction.coeFn_ambientToLp φ).trans
        (Filter.EventuallyEq.symm (testFunctionLp_apply_ae p φ)))
    have hφ : (∫ x, φ x ∂μ) = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := (Ω : Set X)) (fun _ hx ↦ φ.zero_on_compl hx),
        ← integral_congr_ae (testFunctionLp_apply_ae p φ), ← he]
      simpa [I] using hzero
    rw [ContinuousLinearMap.coe_coe, he]
    exact ht φ hφ
  -- Allow a zero initial constant by spending half the slack before taking the closure.
  have h := controlled_closure_of_complete (G := ι → W1p0 μ Ω p) (f := f)
    (K := K.toAddSubgroup) (C := (C : ℝ) + ε / 2) (by positivity)
    (half_pos hε) (hlift.mono (le_add_of_nonneg_right (half_pos hε).le)) q hK
  rwa [add_assoc, add_halves] at h

/-- If every mean-zero Lᵖ datum on each patch of a finite open cover admits a
zero-boundary divergence lift, then all mean-zero Lᵖ data on the preconnected union
admit uniformly bounded lifts. No estimates on the patchwise lifts are needed. -/
theorem _root_.IsPreconnected.exists_divergenceL_eq_of_iUnion {κ : Type*} [Finite κ]
    (hc : IsPreconnected (Ω : Set X)) (hμ : μ Ω ≠ ∞)
    {V : κ → Opens X} (hV : (⋃ j, (V j : Set X)) = Ω)
    (hloc : ∀ j, ∀ q : Lp ℝ p (μ.restrict (V j)),
      (∫ x in V j, q x ∂μ) = 0 → ∃ v : ι → W1p0 μ (V j) p, divergenceL v = q) :
    ∃ C > (0 : ℝ), ∀ q : Lp ℝ p (μ.restrict Ω), (∫ x in Ω, q x ∂μ) = 0 →
      ∃ v : ι → W1p0 μ Ω p, divergenceL v = q ∧ ‖v‖ ≤ C * ‖q‖ := by
  rcases (Ω : Set X).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun q _ ↦ ⟨0, Lp.ext ?_, by simp⟩⟩
    simp [h, Filter.EventuallyEq]
  have hconn : IsConnected (Ω : Set X) := ⟨h, hc⟩
  let := Fintype.ofFinite κ
  obtain ⟨_, _, T, hT⟩ := hconn.exists_sum_extendByZeroLpₗᵢ_of_integral_eq_zero
    (E := ℝ) (p := p) hμ (fun j ↦ (V j).isOpen) hV
  have hsub (j) : V j ≤ Ω := SetLike.coe_subset_coe.mp
    ((subset_iUnion (fun j ↦ (V j : Set X)) j).trans hV.subset)
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hμ
  let I : Lp ℝ p (μ.restrict Ω) →L[ℝ] ℝ := univ.setIntegralLp (measure_lt_top _ _)
  have hI (f : Lp ℝ p (μ.restrict Ω)) : I f = ∫ x in Ω, f x ∂μ := by simp [I]
  let D : (ι → W1p0 μ Ω p) →L[ℝ] I.ker :=
    divergenceL.codRestrict I.ker fun v ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hI, setIntegral_divergenceL_eq_zero hμ]
  have hsurj : Function.Surjective D := by
    intro q
    obtain ⟨hzero, heq, _⟩ := hT q ((hI q).symm.trans q.property)
    choose v hv using fun j ↦ hloc j (T j q) (hzero j)
    let w (j : κ) (i : ι) := extendByZeroL (hsub j) (v j i)
    refine ⟨∑ j, w j, Subtype.ext ?_⟩
    rw [ContinuousLinearMap.coe_codRestrict_apply, map_sum, ← heq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [w, divergenceL_extendByZeroL, hv]
  obtain ⟨C, hC, hsolve⟩ := D.exists_preimage_norm_le (E := ι → W1p0 μ Ω p) hsurj
  refine ⟨C, hC, fun q hq ↦ ?_⟩
  obtain ⟨v, hv, hvb⟩ := hsolve ⟨q, (hI q).trans hq⟩
  exact ⟨v, congrArg Subtype.val hv, hvb⟩

/-- **From classical to Sobolev lifts.** Suppose every test of integral zero has a
compactly supported smooth divergence lift whose derivative in Lᵖ is bounded by a
fixed multiple of the norm of the test. Then all mean-zero Lᵖ data have uniformly
bounded lifts in the zero-boundary Sobolev space. -/
theorem exists_divergenceL_eq_of_divergenceCLM (hp : p ≠ ∞)
    (hμ : μ Ω ≠ ∞) {A : ℝ≥0}
    (ht : ∀ φ : 𝓓(Ω, ℝ), (∫ x, φ x ∂μ) = 0 → ∃ w : 𝓓(Ω, X),
      TestFunction.divergenceCLM w = φ ∧
      eLpNorm (fderiv ℝ (w : X → X)) p μ ≤ A * eLpNorm φ p μ) :
    ∃ C > (0 : ℝ), ∀ q : Lp ℝ p (μ.restrict Ω), (∫ x in Ω, q x ∂μ) = 0 →
      ∃ v : ι → W1p0 μ Ω p, divergenceL v = q ∧ ‖v‖ ≤ C * ‖q‖ := by
  have hS : ∃ S : ℝ≥0, ∀ (v : ι → W1p0 μ Ω p) i,
      ‖v i‖ₑ ≤ S * ‖W1p.gradient (v i : W1p μ Ω p)‖ₑ := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨0, fun _ i ↦ isEmptyElim i⟩
    | inr h =>
      obtain ⟨S, hS⟩ := W1p.exists_forall_enorm_le_mul_enorm_gradient_of_measure_ne_top
        (mu := μ) hp hμ
      exact ⟨S, fun v i ↦ hS _ (v i).property⟩
  obtain ⟨S, hS⟩ := hS
  refine ⟨↑(S * A) + 1, by positivity, exists_divergenceL_eq_of_testFunction hp hμ one_pos ?_⟩
  intro φ hφ
  obtain ⟨w, hw, hd⟩ := ht φ hφ
  obtain ⟨v, hv, hg⟩ := w.exists_divergenceL_eq_testFunctionLp (μ := μ) (p := p)
  refine ⟨v, hv.trans (congrArg _ hw), (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro i
  apply (enorm_le_coe_mul_enorm_iff _ _ (S * A)).mp
  rw [enorm_testFunctionLp_eq_eLpNorm, ENNReal.coe_mul, mul_assoc]
  exact (hS v i).trans (mul_le_mul_right ((hg i).2.trans hd) (S : ℝ≥0∞))

end TauCeti.W1p0
