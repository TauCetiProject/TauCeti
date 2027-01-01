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
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.Probability.Martingale.DyadicApproximation
import TauCeti.Probability.Martingale.RademacherMaximalFunction.Atomless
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
(`TauCeti.RMFBound.binaryRMFBound`). Conversely, for a complete space over `ℝ` or `ℂ`, binary
models test every martingale whose levels up to the horizon are dyadic, again with the same constant
(`TauCeti.BinaryRMFBound.eLpNorm_le_of_dyadicLevel`): up to the horizon, such a martingale agrees
almost everywhere with a binary model sampled at possibly repeated generations, and repeating
members of a path does not increase its Rademacher maximal norm.

For `p ≥ 1` binary models therefore test the RMF property itself, with the same constant
(`TauCeti.BinaryRMFBound.rmfBound`, `TauCeti.rmfBound_iff_binaryRMFBound`). The RMF property is
tested on finitely-valued martingales on probability spaces whose levels have no atoms
(`TauCeti.rmfBound_iff_forall_noAtoms_trim`). By Sierpiński's theorem such levels contain sets of
every smaller measure, so up to the horizon such a martingale is approximated in `Lᵖ` by
martingales on dyadic levels (`MeasureTheory.Martingale.exists_dyadic_martingale_eLpNorm_sub_lt`),
which binary models test. The bound passes to the limit
(`TauCeti.eLpNorm_rademacherMaximalFunction_le_of_forall_approx`).

## Main definitions

* `TauCeti.BinaryRMFBound 𝕜 X p C`: the RMF bound with exponent `p` and constant `C`, tested on
  finite binary models on probability spaces.

## Main results

* `TauCeti.binaryRMFBound_iff_interval`: binary models and the dyadic filtration of the unit
  interval test the same constants.
* `TauCeti.RMFBound.binaryRMFBound`: an RMF bound with exponent `p ≥ 1`, tested on finite
  probability spaces, holds with the same constant on binary models.
* `TauCeti.BinaryRMFBound.eLpNorm_le_of_dyadicLevel`: for a complete space over `ℝ` or `ℂ`, a bound
  on binary models holds with the same constant for martingales whose levels up to the horizon are
  dyadic.
* `TauCeti.BinaryRMFBound.rmfBound`, `TauCeti.rmfBound_iff_binaryRMFBound`: for a complete space
  over `ℝ` or `ℂ` and `p ≥ 1`, binary models test the RMF property with the same constant.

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
  have hβ := (measurable_bitPrefix (n := N) fun i ↦ hb i).aemeasurable (μ := μ)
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
    map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton (fun i ↦ (hb i).aemeasurable)
      fun e ↦ by simpa [ENNReal.inv_pow, bitPrefix_preimage_singleton] using hmass N le_rfl e
  have hav' (j : ℕ) (hj : j ≤ N) :
      g j =ᵐ[μ] fun ω ↦ ⨍ x in bitPrefix b j ⁻¹' {bitPrefix b j ω}, g N x ∂μ := by
    filter_upwards [hav j hj] with ω hω
    simp [hω, bitPrefix_preimage_singleton]
  -- The terminal value is a function `A` of the first `N` bits, and each `g j` is the function
  -- `Ψ j` of the first `N` bits averaging `A` over the prefix cylinder of length `j`.
  set A : (Fin N → Bool) → X := fun e ↦ ⨍ x in bitPrefix b N ⁻¹' {e}, g N x ∂μ
  set Ψ : ℕ → (Fin N → Bool) → X :=
    fun j e ↦ ⨍ y in prefixCylinder j e, A y ∂(uniformOn univ)
  have hA : g N =ᵐ[μ] fun ω ↦ A (bitPrefix b N ω) := hav' N le_rfl
  have hΨ (j : ℕ) (hj : j ≤ N) : g j =ᵐ[μ] fun ω ↦ Ψ j (bitPrefix b N ω) := by
    filter_upwards [hav' j hj] with ω hω
    rw [hω, average_congr (ae_restrict_of_ae hA),
      setAverage_bitPrefix_preimage_singleton_comp hb hj, hmap]
  -- On the unit interval, condition `A` of the first `N` binary digits on the dyadic filtration.
  have hG : Integrable (fun x ↦ A (bitPrefix binaryDigit N x)) volume :=
    memLp_one_iff_integrable.1 (memLp_comp_bitPrefix_binaryDigit N A 1)
  have hΨI (j : ℕ) (hj : j ≤ N) :
      volume[fun x ↦ A (bitPrefix binaryDigit N x) | dyadicFiltration (2 ^ j)] =ᵐ[volume]
        fun x ↦ Ψ j (bitPrefix binaryDigit N x) := by
    filter_upwards [condExp_dyadicFiltration_two_pow_ae_eq j hG] with x hx
    rw [hx, setAverage_bitPrefix_preimage_singleton_comp measurable_binaryDigit hj,
      map_bitPrefix_binaryDigit]
  obtain ⟨hR, hN⟩ := eLpNorm_eq_of_ae_eq_comp_bitPrefix (𝕜 := 𝕜) hb hmap hΨ q
  obtain ⟨hRI, hNI⟩ := eLpNorm_eq_of_ae_eq_comp_bitPrefix (𝕜 := 𝕜) measurable_binaryDigit
    (map_bitPrefix_binaryDigit N) hΨI q
  exact ⟨fun n ↦ volume[fun x ↦ A (bitPrefix binaryDigit N x) | dyadicFiltration n],
    martingale_condExp _ _ _, hRI.trans hR.symm, hNI.trans hN.symm⟩

end Transfer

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

/-- A bound on binary models holds for every larger constant. -/
theorem BinaryRMFBound.mono (h : BinaryRMFBound 𝕜 X p C) {D : ℝ≥0} (hCD : C ≤ D) :
    BinaryRMFBound 𝕜 X p D :=
  fun S _ ν _ N g hg ↦ (h S ν N g hg).trans (mul_le_mul' (by exact_mod_cast hCD) le_rfl)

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

/-- A bound on binary models applied to a binary model on a probability space in any universe. -/
theorem BinaryRMFBound.eLpNorm_le (h : BinaryRMFBound 𝕜 X p C) {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {N : ℕ} {g : ℕ → S → X}
    (hg : BinaryModel ν univ N g) :
    eLpNorm (rademacherMaximalFunction 𝕜 g N) (.ofReal p) ν ≤ C * eLpNorm (g N) (.ofReal p) ν := by
  -- Every binary model carries completeness of `X`; transfer through the unit interval.
  have := (binaryModel_iff.1 hg).1
  obtain ⟨f, hf, hR, hN⟩ := hg.exists_martingale_dyadicFiltration (𝕜 := 𝕜) (.ofReal p)
  rw [← hR, ← hN]
  exact binaryRMFBound_iff_interval.1 h f hf N

/-- **RMF bounds hold on binary models.** An RMF bound with exponent `p ≥ 1` and constant `C`,
tested on martingales on finite probability spaces, holds with the same constant on binary
models. -/
theorem RMFBound.binaryRMFBound (h : RMFBound 𝕜 X p C) (hp : 1 ≤ p) :
    BinaryRMFBound 𝕜 X p C := fun S _ ν _ N g hg ↦ by
  open _root_.TauCeti.unitInterval in
  -- Every binary model carries completeness of `X`.
  have := (binaryModel_iff.1 hg).1
  refine (binaryRMFBound_iff_interval.2 fun f hf n ↦ ?_).eLpNorm_le hg
  -- The full binary generations form a martingale for the filtration they are adapted to.
  have hf' := hf.comp (τ := fun j ↦ 2 ^ j) fun _ _ h ↦ Nat.pow_le_pow_right two_pos h
  refine h.eLpNorm_le_of_martingaleOnCover hp hf'.martingaleOnCover fun j _ ↦ ?_
  -- Each `f (2 ^ j)` is a function of the first `j` binary digits, so it lies in every `Lᵖ`.
  have hj : f (2 ^ j) =ᵐ[volume] fun x ↦
      ⨍ y in bitPrefix binaryDigit j ⁻¹' {bitPrefix binaryDigit j x}, f (2 ^ j) y :=
    (hf.condExp_ae_eq le_rfl).symm.trans
      (condExp_dyadicFiltration_two_pow_ae_eq j (hf.integrable (2 ^ j)))
  exact (memLp_comp_bitPrefix_binaryDigit j
    (fun e ↦ ⨍ y in bitPrefix binaryDigit j ⁻¹' {e}, f (2 ^ j) y) _).ae_eq hj.symm

end BinaryRMF

section DyadicLevel

/-! ### Martingales on dyadic levels -/

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
  [CompleteSpace X] {p : ℝ} {C : ℝ≥0}

/-- **Binary models test martingales on dyadic levels.** If a complete space `X` over `𝕜 = ℝ` or
`ℂ` satisfies the RMF bound on binary models with exponent `p` and constant `C`, then so does every
martingale `f` whose levels `ℱ 0, …, ℱ n` are dyadic levels (`TauCeti.DyadicLevel`), with the same
constant: `‖R_n f‖_{Lᵖ} ≤ C ‖f n‖_{Lᵖ}`. -/
theorem BinaryRMFBound.eLpNorm_le_of_dyadicLevel (h : BinaryRMFBound 𝕜 X p C) {Ω : Type*}
    {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m} {f : ℕ → Ω → X}
    (hf : Martingale f F μ) {n : ℕ} (hdy : ∀ j ≤ n, DyadicLevel μ (F j)) :
    eLpNorm (rademacherMaximalFunction 𝕜 f n) (.ofReal p) μ ≤ C * eLpNorm (f n) (.ofReal p) μ := by
  obtain ⟨N, g, t, hg, ht, htN, hfg, -⟩ := hf.exists_binaryModel_ae_eq hdy
  have := (hdy 0 n.zero_le).isProbabilityMeasure (F.le 0)
  -- `f` is sampled by a binary model `g` at monotone generations `t` ending at `N`. They may
  -- repeat, so the path of `f` up to time `n` lists members of the path of `g` up to time `N`,
  -- possibly several times.
  let e : Fin (n + 1) → Fin (N + 1) := fun j ↦ ⟨t j, Nat.lt_succ_of_le (htN ▸ ht (Fin.le_last j))⟩
  have hR : ∀ᵐ ω ∂μ,
      ‖rademacherMaximalFunction 𝕜 f n ω‖ ≤ ‖rademacherMaximalFunction 𝕜 g N ω‖ := by
    filter_upwards [ae_all_iff.2 hfg] with ω hω
    rw [Real.norm_of_nonneg (rademacherMaximalFunction_nonneg _ _ _),
      Real.norm_of_nonneg (rademacherMaximalFunction_nonneg _ _ _), rademacherMaximalFunction_def,
      rademacherMaximalFunction_def, funext hω]
    exact rademacherMaximalNorm_comp_le e fun k ↦ g k ω
  have hterm : f n =ᵐ[μ] g N := by simpa [htN] using hfg (Fin.last n)
  calc eLpNorm (rademacherMaximalFunction 𝕜 f n) (.ofReal p) μ
      ≤ eLpNorm (rademacherMaximalFunction 𝕜 g N) (.ofReal p) μ :=
        eLpNorm_mono_ae (aestronglyMeasurable_rademacherMaximalFunction fun j _ ↦
          (hf.integrable j).aestronglyMeasurable) hR
    _ ≤ C * eLpNorm (g N) (.ofReal p) μ := h.eLpNorm_le hg
    _ = C * eLpNorm (f n) (.ofReal p) μ := by rw [eLpNorm_congr_ae hterm]

end DyadicLevel

section BinaryTests

/-! ### Binary models test the RMF property -/

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
  [CompleteSpace X] {p : ℝ} {C : ℝ≥0}

/-- **Binary models test the RMF property.** If a complete space `X` over `𝕜 = ℝ` or `ℂ` satisfies
the RMF bound on binary models with exponent `p ≥ 1` and constant `C`, then it has the RMF property
(`TauCeti.RMFBound`) with the same constant. -/
theorem BinaryRMFBound.rmfBound (h : BinaryRMFBound 𝕜 X p C) (hp : 1 ≤ p) : RMFBound 𝕜 X p C := by
  -- It suffices to test finitely-valued martingales on probability spaces with atomless levels.
  refine rmfBound_iff_forall_noAtoms_trim.2 fun Ω _ μ _ F f hf hat hfin N ↦ ?_
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  refine eLpNorm_rademacherMaximalFunction_le_of_forall_approx hp' ENNReal.coe_ne_top
    (fun j _ ↦ (hf.integrable j).aestronglyMeasurable) fun δ hδ ↦ ?_
  -- By Sierpiński's theorem atomless levels are divisible, so up to time `N` the martingale is
  -- approximated by a martingale on dyadic levels, which binary models test.
  obtain ⟨G, g, hg, hG, -⟩ := hf.exists_dyadic_martingale_eLpNorm_sub_lt (n := N)
    (fun j _ _ hA _ ht ↦ NoAtoms.exists_measurable_subset_measure_eq_trim (F.le j) hA ht)
    (fun j _ ↦ hfin j) ENNReal.ofReal_ne_top (ENNReal.coe_pos.2 hδ)
  exact ⟨g, fun j _ ↦ (hg.integrable j).aestronglyMeasurable, fun j hj ↦ (hG j hj).2.2.2.le,
    h.eLpNorm_le_of_dyadicLevel hg fun j hj ↦ (hG j hj).2.1⟩

/-- **The RMF property is tested on binary models.** For a complete space over `𝕜 = ℝ` or `ℂ` and
an exponent `p ≥ 1`, the RMF bound with constant `C`, tested on martingales on finite probability
spaces, holds exactly when it holds on finite binary models. -/
theorem rmfBound_iff_binaryRMFBound (hp : 1 ≤ p) : RMFBound 𝕜 X p C ↔ BinaryRMFBound 𝕜 X p C :=
  ⟨fun h ↦ h.binaryRMFBound hp, fun h ↦ h.rmfBound hp⟩

end BinaryTests

end TauCeti
