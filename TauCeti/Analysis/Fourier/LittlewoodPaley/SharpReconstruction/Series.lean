/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction.Whitney
public import TauCeti.Analysis.Fourier.LittlewoodPaley.Whitney
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.SteinhausSeries
public import TauCeti.Probability.Distributions.Steinhaus.InfinitePi
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.MeasureTheory.Function.Lp.Curry

/-!
# The homogeneous Whitney cube and shell series on Bochner spaces

In positive dimension and for `1 < p < ∞`, the half-open Whitney cubes give unconditional
reconstruction on every complex UMD space. With independent phases per cube or per shell,
the series converges over all finite sets of indices in the product `Lᵖ` space. Its norm
and the input norm control each other with constant `9 N h^d β`, where `N = 2^d (2^d - 1)` is the
number of Whitney shapes, `h` is the line Hilbert multiplier norm and `β` is the
complex UMD constant.

The finite analysis estimate applies to unrestricted frequency data. Synthesis
controls the selected partial sum, so it passes to the whole input by density of
the finite sums of ranges. No particular order of summation is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.5.
-/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

variable {d X : Type*} [Fintype d] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {B C : ℝ≥0}

open fourierInvLpDomain in
private theorem whitney_core_bounds [DecidableEq d]
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    {n : ℕ} (k : Fin n → ℤ) (S : Fin n → Finset (d → Fin 4))
    (hS : ∀ i, S i ⊆ dyadicWhitneyShapes)
    (hk : ∀ s ∈ dyadicWhitneyShapes, InjOn k {i | s ∈ S i})
    (a : fourierInvLpDomain (EuclideanSpace ℝ d) X (.ofReal p))
    (f : Fin n → Lp X (.ofReal p) (volume : Measure (EuclideanSpace ℝ d)))
    (hf : ∀ i, ⇑(f i) =ᵐ[volume]
      𝓕⁻ ((WithLp.ofLp ⁻¹' ⋃ s ∈ S i,
        dyadicCube (k i) (dyadicWhitneyPosition s)).indicator a.val)) :
    let K : ℝ≥0 := (dyadicWhitneyShapes (ι := d)).card * (9 * C ^ Fintype.card d * B)
    steinhausMoment p f ≤ K * ‖toLp a‖ ∧ ‖∑ i, f i‖ ≤ K * steinhausMoment p f := by
  let g (i : Fin n) := (WithLp.ofLp ⁻¹' ⋃ s ∈ S i,
    dyadicCube (k i) (dyadicWhitneyPosition s)).indicator a.val
  have hg (i) : Integrable (g i) := (integrable a).indicator
    (((S i).measurableSet_biUnion fun _ _ ↦ measurableSet_dyadicCube _ _).preimage
      (PiLp.continuous_ofLp 2 _).measurable)
  have hu := h.eLpNorm_steinhausMoment_biUnion_dyadicWhitney_le hB hp.le k S hS hk
    (integrable a) (memLp a)
  have hl := h.eLpNorm_sum_fourierInv_le_steinhausMoment_of_biUnion_dyadicWhitney hB hp k
    S hS hk hg (fun i ↦ .of_forall fun _ hξ ↦ by
      apply indicator_of_notMem
      exact hξ)
    (fun i ↦ (Lp.memLp (f i)).ae_eq (hf i))
  have hr : ENNReal.ofReal (steinhausMoment p f) =
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (g i) x)) (.ofReal p) volume := by
    rw [ofReal_steinhausMoment_Lp]
    apply eLpNorm_congr_ae
    filter_upwards [ae_all_iff.mpr hf] with x hx
    exact congrArg (steinhausMoment p) (funext hx)
  have hs : ⇑(∑ i, f i) =ᵐ[volume] fun x ↦ ∑ i, 𝓕⁻ (g i) x :=
    (Lp.coeFn_fun_finsetSum _ f).trans <| (ae_all_iff.mpr hf).mono fun _ hx ↦
      Finset.sum_congr rfl fun i _ ↦ hx i
  rw [← hr, ← eLpNorm_congr_ae (toLp_ae a),
    ← Lp.eNorm_def] at hu
  rw [← hr, ← eLpNorm_congr_ae hs, ← Lp.eNorm_def] at hl
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm,
    ENNReal.toReal_ofReal (steinhausMoment_nonneg _)] using
    And.intro (ENNReal.toReal_mono (by finiteness) hu) (ENNReal.toReal_mono (by finiteness) hl)

/-- For `1 < p < ∞` on a complex UMD space, suppose each component of `D` cuts out a
group of Whitney cubes at one scale on the inverse Fourier core. A shape may occur in
different groups only at distinct scales. If finite sums of the component ranges are dense,
then `D` reconstructs unconditionally. For any realization of independent uniform phases,
one per group, the series converges in product `Lᵖ` with bounds independent of the grouping. -/
theorem ProjectionFamily.unconditional_and_exists_steinhausSeries_of_biUnion_dyadicWhitney
    [DecidableEq d] {ι : Type*}
    (D : ProjectionFamily ι ℂ (Lp X (.ofReal p) (volume : Measure (EuclideanSpace ℝ d))))
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {r : ι → Ω → Circle}
    (hr : IndependentPhases ν r)
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞)
    (k : ι → ℤ) (S : ι → Finset (d → Fin 4)) (hS : ∀ i, S i ⊆ dyadicWhitneyShapes)
    (hk : ∀ s ∈ dyadicWhitneyShapes, InjOn k {i | s ∈ S i})
    (hd : Dense D.finiteSumsOfRanges)
    (hD : ∀ i (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) (.ofReal p) volume),
      ⇑(D.component i (hap.toLp (𝓕⁻ a))) =ᵐ[volume]
        𝓕⁻ ((WithLp.ofLp ⁻¹' ⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s)).indicator a)) :
    let P := ENNReal.ofReal p
    let N : ℕ := 2 ^ Fintype.card d * (2 ^ Fintype.card d - 1)
    let K := N * (9 * fourierMultiplierNorm P
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X P)
    let μ := (volume : Measure (EuclideanSpace ℝ d))
    D.Unconditional ∧ ∀ f, ∃ F : Lp X P (ν.prod μ),
      Tendsto (fun s : Finset ι ↦ eLpNorm (fun z ↦
        (∑ k ∈ s, (r k z.1 : ℂ) • D.component k f z.2) - F z)
          P (ν.prod μ)) atTop (𝓝 0) ∧ ‖F‖ₑ ≤ K * ‖f‖ₑ ∧ ‖f‖ₑ ≤ K * ‖F‖ₑ := by
  intro P N K μ
  obtain ⟨hβ, hB, hH, h⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  have hm (i : ι) := hr.memLp_comp i (f := fun z ↦ (z : ℂ)) (by fun_prop) P
  have ha (i : ι) := (hm i).coeFn_toLp
  let L : ℝ≥0 := (dyadicWhitneyShapes (ι := d)).card * (9 * (fourierMultiplierNorm P
    (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)).toNNReal ^ Fintype.card d *
      (UMD.beta ℂ X P).toNNReal)
  have hL : (L : ℝ≥0∞) = K := by
    simp only [L, K, N, P, card_dyadicWhitneyShapes, ENNReal.coe_mul, ENNReal.coe_pow,
      ENNReal.coe_ofNat, ENNReal.coe_natCast, ENNReal.coe_toNNReal hH, ENNReal.coe_toNNReal hβ]
  obtain ⟨hu, hs⟩ := D.unconditional_and_exists_hasSum_of_steinhausMoment_bounds
    (A := L) (B := L) hr ha hd (fourierInvLpDomain.denseRange_toLp ENNReal.ofReal_ne_top)
    (fun e he a ↦ whitney_core_bounds h hB hp (k ∘ e) (S ∘ e) (fun i ↦ hS (e i))
      (fun s hs ↦ (hk s hs).comp he.injOn (fun _ hi ↦ hi)) a _ fun i ↦ by
        rw [fourierInvLpDomain.toLp_def]
        exact hD (e i) a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a))
  refine ⟨hu, fun f ↦ ?_⟩
  obtain ⟨G, hG, h₁, h₂⟩ := hs f
  refine ⟨(Lp.curryEquiv ℂ X ν μ ENNReal.ofReal_ne_top).symm G, ?_, ?_⟩
  · exact HasSum.tendsto_eLpNorm_sum_smul_prod (f := fun k ↦ D.component k f)
      (r := fun i ω ↦ (r i ω : ℂ)) hG ENNReal.ofReal_ne_top ha
  · rw [← hL, LinearIsometryEquiv.eNorm_map]
    simpa only [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ofReal_norm] using
      And.intro (ENNReal.ofReal_le_ofReal h₁) (ENNReal.ofReal_le_ofReal h₂)

/-- **Homogeneous sharp shell Littlewood–Paley theorem.** In positive dimension and for
`1 < p < ∞`, the sharp shell projections reconstruct every input unconditionally on a
complex UMD space. Randomizing them with independent uniform phases gives an
unconditionally convergent series on the product of the infinite torus and Euclidean
space, with two-sided norm bounds. -/
theorem exists_unconditional_dyadicFrequencyShell_steinhausSeries [Nonempty d]
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) :
    let P := ENNReal.ofReal p
    let N : ℕ := 2 ^ Fintype.card d * (2 ^ Fintype.card d - 1)
    let K := N * (9 * fourierMultiplierNorm P
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X P)
    let ν := Measure.infinitePi fun _ : ℤ ↦ (volume : Measure (AddCircle (1 : ℝ)))
    let μ := (volume : Measure (EuclideanSpace ℝ d))
    ∃ D : ProjectionFamily ℤ ℂ (Lp X P μ),
      (∀ k (a : EuclideanSpace ℝ d → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) P μ),
        ⇑(D.component k (hap.toLp (𝓕⁻ a))) =ᵐ[μ]
          𝓕⁻ (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X k ξ (a ξ))) ∧
      D.Unconditional ∧ ∀ f, ∃ F : Lp X P (ν.prod μ),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun z ↦
          (∑ k ∈ s, AddCircle.fourier (1 : ℤ) (z.1 k) • D.component k f z.2) - F z)
            P (ν.prod μ)) atTop (𝓝 0) ∧ ‖F‖ₑ ≤ K * ‖f‖ₑ ∧ ‖f‖ₑ ≤ K * ‖F‖ₑ := by
  classical
  intro P N K ν μ
  obtain ⟨-, -, -, h⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  obtain ⟨D, -, hD, hd⟩ := exists_dyadicFrequencyShellProjectionFamily (d := d) h
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
  have hseries := D.unconditional_and_exists_steinhausSeries_of_biUnion_dyadicWhitney
    (independentPhases_infinitePi_addCircle (ι := ℤ)) hp hX id (fun _ ↦ dyadicWhitneyShapes)
    (fun _ ↦ Finset.Subset.refl _) (fun _ _ ↦ injOn_id _) hd (by
      intro k a ha hap
      rw [id_eq, ← dyadicFrequencyShell_eq_biUnion]
      simpa only [dyadicFrequencyShellProjectionSymbol_apply_eq_indicator] using hD k a ha hap)
  refine ⟨D, hD, hseries.1, fun f ↦ ?_⟩
  obtain ⟨F, hF, hK⟩ := hseries.2 f
  refine ⟨F, ?_, hK⟩
  simpa only [AddCircle.fourier_one] using hF

/-- **Homogeneous Whitney cube Littlewood–Paley theorem.** In positive dimension and for
`1 < p < ∞`, the cube projections reconstruct every Bochner input unconditionally on a
complex UMD space. Assigning each scale-shape pair its own independent uniform phase
gives convergence in product `Lᵖ` and two-sided bounds with the same constant as for
whole shells. -/
theorem exists_unconditional_dyadicWhitney_steinhausSeries [DecidableEq d] [Nonempty d]
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) :
    let P := ENNReal.ofReal p
    let N : ℕ := 2 ^ Fintype.card d * (2 ^ Fintype.card d - 1)
    let K := N * (9 * fourierMultiplierNorm P
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X P)
    let I := ℤ × ↥(dyadicWhitneyShapes (ι := d))
    let ν := Measure.infinitePi fun _ : I ↦ (volume : Measure (AddCircle (1 : ℝ)))
    let μ := (volume : Measure (EuclideanSpace ℝ d))
    ∃ D : ProjectionFamily I ℂ (Lp X P μ),
      (∀ k (a : EuclideanSpace ℝ d → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) P μ),
        ⇑(D.component k (hap.toLp (𝓕⁻ a))) =ᵐ[μ]
          𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube k.1 (dyadicWhitneyPosition k.2.val)).indicator a)) ∧
      D.Unconditional ∧ ∀ f, ∃ F : Lp X P (ν.prod μ),
        Tendsto (fun s : Finset I ↦ eLpNorm (fun z ↦
          (∑ k ∈ s, AddCircle.fourier (1 : ℤ) (z.1 k) • D.component k f z.2) - F z)
            P (ν.prod μ)) atTop (𝓝 0) ∧ ‖F‖ₑ ≤ K * ‖f‖ₑ ∧ ‖f‖ₑ ≤ K * ‖F‖ₑ := by
  intro P N K I ν μ
  obtain ⟨-, -, -, h⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  obtain ⟨D, -, hD, hd⟩ := exists_dyadicWhitneyProjectionFamily (d := d) h
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
  have hseries := D.unconditional_and_exists_steinhausSeries_of_biUnion_dyadicWhitney
    (independentPhases_infinitePi_addCircle (ι := I)) hp hX Prod.fst (fun i ↦ {i.2.val})
    (fun i ↦ Finset.singleton_subset_iff.mpr i.2.property) (by
      intro s _ i hi j hj hij
      exact Prod.ext hij (Subtype.ext ((Finset.mem_singleton.mp hi).symm.trans
        (Finset.mem_singleton.mp hj)))) hd (by simpa using hD)
  refine ⟨D, hD, hseries.1, fun f ↦ ?_⟩
  obtain ⟨F, hF, hK⟩ := hseries.2 f
  refine ⟨F, ?_, hK⟩
  simpa only [AddCircle.fourier_one] using hF

end TauCeti
