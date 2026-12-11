/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
public import TauCeti.Probability.Martingale.BinaryModel
public import TauCeti.Probability.Martingale.RademacherMaximalFunction
import TauCeti.MeasureTheory.Constructions.UnitInterval.BinaryDigit
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.Probability.Martingale.RademacherMaximalFunction.OnCover

/-!
# The RMF property on binary models and on the dyadic interval

The predicate `TauCeti.BinaryRMFBound 𝕜 X p C` tests the Rademacher maximal function bound
`‖R_N g‖_p ≤ C ‖g_N‖_p` (see `TauCeti.rademacherMaximalFunction`) on the finite binary models
`TauCeti.BinaryModel` on probability spaces: the Paley–Walsh martingales `g 0, …, g N` in which
`g j` is a function of the first `j` of a family of fair bits, each word of length `j` having
mass `2⁻¹ ^ j`.

The main result, `TauCeti.binaryRMFBound_iff_interval`, shows that a single filtration suffices:
the bound holds on all binary models exactly when it holds, with the same constant, for the full
binary generations `g 1, g 2, g 4, …, g (2 ^ N)` of every martingale `g` for the dyadic filtration
`TauCeti.unitInterval.dyadicFiltration` of the unit interval.

* These generations are themselves a binary model on the unit interval, with the binary digits
  `TauCeti.unitInterval.binaryDigit` as bits
  (`MeasureTheory.Martingale.binaryModel_two_pow`).
* Conversely, a binary model of length `N` is, up to null sets, a process
  `g j = Ψ j ∘ (bit 0, …, bit (N - 1))` for functions `Ψ j` on the sign cube, where the first `N`
  bits are uniformly distributed. The Rademacher maximal function of the model and its terminal
  value are then functions of these bits, so their `Lᵖ` norms are those of functions on the
  uniform sign cube. Replacing the bits by the first `N` binary digits of a point of the unit
  interval, which are also uniformly distributed, and conditioning the terminal function of the
  digits on the dyadic filtration gives a martingale on the unit interval with the same norms.

The full binary generations of a dyadic martingale on the unit interval are a martingale whose
values are functions of finitely many digits, hence lie in every `Lᵖ`. So an RMF bound
(`TauCeti.RMFBound`) implies the bound on binary models with the same constant
(`TauCeti.RMFBound.binaryRMFBound`). The converse, that binary models already test every
martingale, needs the approximation of general martingales by binary models.

## Main definitions

* `TauCeti.BinaryRMFBound 𝕜 X p C`: the RMF bound with exponent `p` and constant `C`, tested on
  finite binary models on probability spaces.

## Main results

* `MeasureTheory.Martingale.binaryModel_two_pow`: the full binary generations of a martingale for
  the dyadic filtration of the unit interval form a binary model.
* `TauCeti.binaryRMFBound_iff_interval`: binary models and the dyadic filtration of the unit
  interval test the same constants.
* `TauCeti.RMFBound.binaryRMFBound`: an RMF bound with exponent `p ≥ 1`, tested on finite
  probability spaces, holds with the same constant on binary models.

## References

* M. Kemppainen, *On the Rademacher maximal function*, Studia Math. 203 (2011), 1–31,
  Theorem 5.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.6.b, 3.6.8–3.6.12, pp. 249–253.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal unitInterval

namespace TauCeti

section Transfer

/-! ### Transfer along the law of the first bits -/

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b : ℕ → Ω → Bool}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {j N : ℕ}

/-- The words of length `N` agreeing with `e` in their first `j` letters. -/
private def cylinder (j : ℕ) (e : Fin N → Bool) : Set (Fin N → Bool) :=
  {y | ∀ i : Fin N, (i : ℕ) < j → y i = e i}

omit [MeasurableSpace Ω] in
/-- For `j ≤ N`, sharing the first `j` bits of `ω` means that the first `N` bits lie in the
cylinder of `ω`'s first `N` bits. -/
private theorem preimage_bitPrefix_singleton_eq (hj : j ≤ N) (ω : Ω) :
    bitPrefix b j ⁻¹' {bitPrefix b j ω} =
      bitPrefix b N ⁻¹' cylinder j (bitPrefix b N ω) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, cylinder, mem_ofPred_eq, funext_iff,
    bitPrefix_apply]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h ⟨i, i.isLt.trans_le hj⟩ i.isLt⟩

/-- The average of a function of the first `N` bits over a prefix cell of length `j ≤ N` is its
average over the corresponding cylinder for the law of the first `N` bits. -/
private theorem setAverage_bitPrefix_comp (hb : ∀ i, Measurable (b i)) (hj : j ≤ N)
    (F : (Fin N → Bool) → X) (ω : Ω) :
    ⨍ x in bitPrefix b j ⁻¹' {bitPrefix b j ω}, F (bitPrefix b N x) ∂μ =
      ⨍ y in cylinder j (bitPrefix b N ω), F y ∂(μ.map (bitPrefix b N)) := by
  rw [preimage_bitPrefix_singleton_eq hj, setAverage_map (measurable_bitPrefix hb N).aemeasurable
    StronglyMeasurable.of_discrete.aestronglyMeasurable .of_discrete]

omit [NormedSpace ℝ X] in
/-- If a process is, up to the horizon `N` and up to null sets, a function `Ψ j` of the first `N`
bits, which are uniformly distributed, then the `Lᵖ` norms of its Rademacher maximal function and
of its terminal value are those of the corresponding functions of `Ψ` on the uniform sign cube. -/
private theorem eLpNorm_eq_of_ae_eq_comp_bitPrefix {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    (hb : ∀ i, Measurable (b i)) (hmap : μ.map (bitPrefix b N) = uniformOn univ)
    {g : ℕ → Ω → X} {Ψ : ℕ → (Fin N → Bool) → X}
    (hg : ∀ j ≤ N, g j =ᵐ[μ] fun ω ↦ Ψ j (bitPrefix b N ω)) (q : ℝ≥0∞) :
    eLpNorm (rademacherMaximalFunction 𝕜 g N) q μ =
        eLpNorm (rademacherMaximalFunction 𝕜 Ψ N) q (uniformOn univ) ∧
      eLpNorm (g N) q μ = eLpNorm (Ψ N) q (uniformOn univ) := by
  have hβ := (measurable_bitPrefix hb N).aemeasurable (μ := μ)
  have hR : rademacherMaximalFunction 𝕜 g N =ᵐ[μ]
      rademacherMaximalFunction 𝕜 Ψ N ∘ bitPrefix b N := by
    filter_upwards [ae_all_iff.2 fun j : Fin (N + 1) ↦ hg j (Nat.le_of_lt_succ j.isLt)] with ω hω
    exact rademacherMaximalFunction_congr fun j hj ↦ hω ⟨j, Nat.lt_succ_of_le hj⟩
  refine ⟨?_, ?_⟩
  · rw [eLpNorm_congr_ae hR, ← eLpNorm_map_measure
      StronglyMeasurable.of_discrete.aestronglyMeasurable hβ, hmap]
  · rw [eLpNorm_congr_ae (hg N le_rfl), ← hmap]
    exact (eLpNorm_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable hβ).symm

/-- **Realizing a binary model on the unit interval.** For a binary model `g` of length `N` on a
probability space there is a martingale `f` for the dyadic filtration of the unit interval whose
full binary generations `f 1, f 2, …, f (2 ^ N)` have the same `Lᵖ` norms of the Rademacher
maximal function and of the terminal value as `g`. -/
private theorem BinaryModel.exists_martingale_dyadicFiltration {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 X] [CompleteSpace X] [IsProbabilityMeasure μ] {g : ℕ → Ω → X}
    (hg : BinaryModel μ univ N g) (q : ℝ≥0∞) :
    ∃ f : ℕ → I → X, Martingale f unitInterval.dyadicFiltration volume ∧
      eLpNorm (rademacherMaximalFunction 𝕜 (fun j ↦ f (2 ^ j)) N) q volume =
        eLpNorm (rademacherMaximalFunction 𝕜 g N) q μ ∧
      eLpNorm (f (2 ^ N)) q volume = eLpNorm (g N) q μ := by
  open _root_.TauCeti.unitInterval in
  obtain ⟨b, hb, hmass, hav⟩ := hg.exists_bit_ae_eq_indicator_setAverage
  -- The first `N` bits are uniformly distributed.
  have hmap : μ.map (bitPrefix b N) = uniformOn univ :=
    map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton hb fun e ↦ by
      rw [bitPrefix_preimage_singleton, ← univ_inter {ω | _}, hmass N le_rfl e, measure_univ,
        one_div, ENNReal.inv_pow]
  have hav' (j : ℕ) (hj : j ≤ N) :
      g j =ᵐ[μ] fun ω ↦ ⨍ x in bitPrefix b j ⁻¹' {bitPrefix b j ω}, g N x ∂μ := by
    filter_upwards [hav j hj] with ω hω
    simp [hω, bitPrefix_preimage_singleton]
  -- The terminal value is a function `A` of the first `N` bits, and each `g j` is the function
  -- `Ψ j` of the first `N` bits averaging `A` over the cylinder of the first `j` of them.
  set A : (Fin N → Bool) → X := fun e ↦ ⨍ x in bitPrefix b N ⁻¹' {e}, g N x ∂μ
  set Ψ : ℕ → (Fin N → Bool) → X := fun j e ↦ ⨍ y in cylinder j e, A y ∂(uniformOn univ)
  have hA : g N =ᵐ[μ] fun ω ↦ A (bitPrefix b N ω) := hav' N le_rfl
  have hΨ (j : ℕ) (hj : j ≤ N) : g j =ᵐ[μ] fun ω ↦ Ψ j (bitPrefix b N ω) := by
    filter_upwards [hav' j hj] with ω hω
    rw [hω, average_congr (ae_restrict_of_ae hA), setAverage_bitPrefix_comp hb hj, hmap]
  -- On the unit interval, condition `A` of the first `N` binary digits on the dyadic filtration.
  have hβI := measurable_bitPrefix measurable_binaryDigit N
  have hG : Integrable (fun x ↦ A (bitPrefix binaryDigit N x)) volume := by
    refine (integrable_map_measure (g := A) StronglyMeasurable.of_discrete.aestronglyMeasurable
      hβI.aemeasurable).1 ?_
    rw [map_bitPrefix_binaryDigit]
    exact .of_finite
  have hΨI (j : ℕ) (hj : j ≤ N) :
      volume[fun x ↦ A (bitPrefix binaryDigit N x) | dyadicFiltration (2 ^ j)] =ᵐ[volume]
        fun x ↦ Ψ j (bitPrefix binaryDigit N x) := by
    filter_upwards [condExp_dyadicFiltration_two_pow_ae_eq j hG] with x hx
    rw [hx, setAverage_bitPrefix_comp measurable_binaryDigit hj, map_bitPrefix_binaryDigit]
  obtain ⟨hR, hN⟩ := eLpNorm_eq_of_ae_eq_comp_bitPrefix (𝕜 := 𝕜) hb hmap hΨ q
  obtain ⟨hRI, hNI⟩ := eLpNorm_eq_of_ae_eq_comp_bitPrefix (𝕜 := 𝕜) measurable_binaryDigit
    (map_bitPrefix_binaryDigit N) hΨI q
  exact ⟨fun n ↦ volume[fun x ↦ A (bitPrefix binaryDigit N x) | dyadicFiltration n],
    martingale_condExp _ _ _, hRI.trans hR.symm, hNI.trans hN.symm⟩

end Transfer

end TauCeti

/-- **The full binary generations of a dyadic martingale form a binary model.** For a martingale
`g` for the dyadic filtration of the unit interval and a horizon `N`, the values
`g 1, g 2, g 4, …, g (2 ^ N)` at the full binary generations form a binary model of length `N` on
the whole interval, with the binary digits as bits. -/
theorem MeasureTheory.Martingale.binaryModel_two_pow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {g : ℕ → I → X}
    (hg : Martingale g TauCeti.unitInterval.dyadicFiltration volume) (N : ℕ) :
    TauCeti.BinaryModel volume univ N fun j ↦ g (2 ^ j) := by
  open TauCeti TauCeti.unitInterval in
  refine (binaryModel_setAverage MeasurableSet.univ (by simp) (measure_lt_top _ _)
    measurable_binaryDigit (fun j _ e ↦ ?_) (hg.integrable (2 ^ N)).integrableOn).congr
    fun j hj ↦ ?_
  · rw [univ_inter, ← bitPrefix_preimage_singleton,
      volume_bitPrefix_binaryDigit_preimage_singleton, measure_univ, one_div, ENNReal.inv_pow]
  · filter_upwards [condExp_dyadicFiltration_two_pow_ae_eq j (hg.integrable (2 ^ N)),
      hg.condExp_ae_eq (Nat.pow_le_pow_right two_pos hj)] with x hx hx'
    simp [← hx', hx, bitPrefix_preimage_singleton]

namespace TauCeti

section BinaryRMF

variable (𝕜 X : Type*) [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X]

/-- `X` satisfies the RMF bound over `𝕜` with exponent `p` and constant `C` *on binary models*:
for every finite binary model `g` of length `N` on a probability space (`TauCeti.BinaryModel`),
`‖R_N g‖_{Lᵖ} ≤ C ‖g N‖_{Lᵖ}`, where `R_N g` is `TauCeti.rademacherMaximalFunction`.

A binary model includes completeness of `X`, so for an incomplete `X` the predicate holds
trivially. -/
def BinaryRMFBound (p : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] (N : ℕ)
    (g : ℕ → S → X), BinaryModel ν univ N g →
    eLpNorm (rademacherMaximalFunction 𝕜 g N) (.ofReal p) ν ≤ C * eLpNorm (g N) (.ofReal p) ν

variable {𝕜 X} {p : ℝ} {C : ℝ≥0}

/-- Characterization of `TauCeti.BinaryRMFBound` by its defining inequality. -/
theorem binaryRMFBound_iff : BinaryRMFBound 𝕜 X p C ↔
    ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] (N : ℕ)
      (g : ℕ → S → X), BinaryModel ν univ N g →
      eLpNorm (rademacherMaximalFunction 𝕜 g N) (.ofReal p) ν ≤
        C * eLpNorm (g N) (.ofReal p) ν :=
  Iff.rfl

/-- **The dyadic interval tests the RMF bound on binary models.** A complete space satisfies the
RMF bound on binary models with exponent `p` and constant `C` if and only if, for every martingale
`g` for the dyadic filtration of the unit interval and every horizon `N`, the Rademacher maximal
function of the full binary generations `g 1, g 2, …, g (2 ^ N)` satisfies
`‖R_N‖_{Lᵖ} ≤ C ‖g (2 ^ N)‖_{Lᵖ}`. -/
theorem binaryRMFBound_iff_interval [CompleteSpace X] :
    BinaryRMFBound 𝕜 X p C ↔
      ∀ g : ℕ → I → X, Martingale g unitInterval.dyadicFiltration volume → ∀ N : ℕ,
        eLpNorm (rademacherMaximalFunction 𝕜 (fun j ↦ g (2 ^ j)) N) (.ofReal p) volume ≤
          C * eLpNorm (g (2 ^ N)) (.ofReal p) volume := by
  refine ⟨fun h g hg N ↦ h I volume N _ (hg.binaryModel_two_pow N), fun h S _ ν _ N g hg ↦ ?_⟩
  obtain ⟨f, hf, hR, hN⟩ := hg.exists_martingale_dyadicFiltration (𝕜 := 𝕜) (.ofReal p)
  rw [← hR, ← hN]
  exact h f hf N

/-- **RMF bounds hold on binary models.** An RMF bound with exponent `p ≥ 1` and constant `C`,
tested on martingales on finite probability spaces, holds with the same constant on binary
models. -/
theorem RMFBound.binaryRMFBound [CompleteSpace X] (h : RMFBound 𝕜 X p C) (hp : 1 ≤ p) :
    BinaryRMFBound 𝕜 X p C := by
  open _root_.TauCeti.unitInterval in
  refine binaryRMFBound_iff_interval.2 fun g hg N ↦ ?_
  -- The full binary generations form a martingale for the filtration they are adapted to.
  let ℱ : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace I) :=
    { seq := fun j ↦ dyadicFiltration (2 ^ j)
      mono' := fun _ _ hij ↦ dyadicFiltration.mono (Nat.pow_le_pow_right two_pos hij)
      le' := fun _ ↦ dyadicFiltration.le _ }
  have hg' : Martingale (fun j ↦ g (2 ^ j)) ℱ volume :=
    ⟨fun j ↦ hg.stronglyAdapted (2 ^ j),
      fun _ _ hij ↦ hg.condExp_ae_eq (Nat.pow_le_pow_right two_pos hij)⟩
  refine h.eLpNorm_le_of_martingaleOnCover hp hg'.martingaleOnCover fun j _ ↦ ?_
  -- Each `g (2 ^ j)` is a function of the first `j` binary digits, so it is bounded.
  have hj : g (2 ^ j) =ᵐ[volume] fun x ↦
      ⨍ y in bitPrefix binaryDigit j ⁻¹' {bitPrefix binaryDigit j x}, g (2 ^ j) y :=
    (hg.condExp_ae_eq le_rfl).symm.trans
      (condExp_dyadicFiltration_two_pow_ae_eq j (hg.integrable (2 ^ j)))
  set F : (Fin j → Bool) → X := fun e ↦ ⨍ y in bitPrefix binaryDigit j ⁻¹' {e}, g (2 ^ j) y
  refine MemLp.ae_eq hj.symm ((memLp_map_measure_iff (g := F)
    StronglyMeasurable.of_discrete.aestronglyMeasurable
    (measurable_bitPrefix measurable_binaryDigit j).aemeasurable).1 ?_)
  rw [map_bitPrefix_binaryDigit]
  exact .of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable (∑ e, ‖F e‖)
    (ae_of_all _ fun e ↦ Finset.single_le_sum (f := fun e ↦ ‖F e‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ e))

end BinaryRMF

end TauCeti
