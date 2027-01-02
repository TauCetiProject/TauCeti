/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.MaximalInequality.Weighted
public import TauCeti.Probability.Martingale.OnCover.Submartingale
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Doob's maximal inequality for countable families of submartingales

Let `(u i)` be a countable family of real submartingales on a cover
(`TauCeti.SubmartingaleOnCover`) and let `S` be a countable set of times bounded by `T`. The
supremum over the family of the running maxima over `S` is controlled by the supremum over the
family of the terminal values, with Doob's constant:

`‖⨆ i, ⨆ t ∈ S, (u i t)⁺‖ₚ ≤ p / (p - 1) ‖⨆ i, (u i T)⁺‖ₚ` for `1 < p < ∞`,

and with constant one for `p = ∞`. This is the endpoint `q = ∞` of the sequence-valued Doob
inequality for the mixed norms `Lᵖ(ℓ^q)`: the constant does not depend on the size of the family.
The estimate for `1 < p < ∞` holds on a σ-finite filtration indexed by a linear order; the measure
may be infinite and the levels need not be integrable. The estimate for `p = ∞` holds for every
filtration indexed by a preorder.

No sign condition is imposed: positive parts appear through `ENNReal.ofReal`, which agrees with
`‖·‖ₑ` on nonnegative submartingales.

The inequality is proved, on a σ-finite filtration indexed by a countable linear order and with an
unbounded past before the time `n`, for countable families of nonnegative processes `X i`,
measurable for `ℱ j` at each time `j ≤ n` and dominated by their values at `n` in set integrals over
the `ℱ j`-measurable sets; the positive parts of submartingales on a cover and the norms of
Banach-valued martingales on a cover are the examples:

`‖⨆ i, ⨆ j ≤ n, X i j‖ₚ ≤ p / (p - 1) ‖⨆ i, X i n‖ₚ`,

again with constant one for `p = ∞`.

## Main results

* `TauCeti.ae_iSup_biSup_ofReal_le_biSup_ofReal`: if every terminal value `u i T` of a countable
  family of submartingales on a cover lies a.e. below a function `g` that is σ-integrable at the
  times of `S`, then the running maxima of the positive parts lie a.e. below that of the relative
  conditional expectations of `g`.
* `TauCeti.eLpNorm_iSup_biSup_ofReal_le`: Doob's inequality with constant `p / (p - 1)` for the
  supremum of a countable family of submartingales on a cover, `1 < p < ∞`.
* `TauCeti.eLpNorm_top_iSup_biSup_ofReal_le`: the same estimate with constant one at `p = ∞`.
* `TauCeti.eLpNorm_biSup_biSup_eNorm_sub_le`: Doob's inequality with constant `p / (p - 1)` for
  the increments `M n t - M m t`, `n` in a countable subset of `[m, N]`, of a family of
  Banach-valued martingales on a cover `n ↦ M n t` indexed by a countable set of parameters `t`, on
  a σ-finite filtration.
* `TauCeti.eLpNorm_iSup_biSup_le`: Doob's inequality with constant `p / (p - 1)` for the supremum
  of a countable family of nonnegative processes dominated by their values at `n` in set
  integrals, on a σ-finite filtration.
* `TauCeti.eLpNorm_top_iSup_biSup_le`: the same estimate with constant one at `p = ∞`.
* `TauCeti.eLpNorm_iSup_biSup_eNorm_le`, `TauCeti.eLpNorm_top_iSup_biSup_eNorm_le`: the same for
  the norms of a countable family of Banach-valued martingales on a cover.

## Implementation notes

The family is compared with its own supremum: on each level, `⨆ i, X i j` is dominated by
`⨆ i, X i n` in set integrals
(`TauCeti.MeasureTheory.setLIntegral_iSup_le_of_forall_setLIntegral_le`), so Doob's inequality for
one dominated process (`TauCeti.eLpNorm_biSup_withDensity_le` and
`TauCeti.eLpNorm_top_biSup_withDensity_le`, with unit weights) applies to the supremum process
`j ↦ ⨆ i, X i j`. For submartingales on a cover and a countable set `S` of times bounded by `T`, the
filtration is first sampled at the times of `insert T S`, which form a countable linear order. At
`p = ∞`, the essential bound of `⨆ i, (u i T)⁺` bounds each `(u i t)⁺`
(`TauCeti.SubmartingaleOnCover.ae_ofReal_le`).

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces I: Martingales and
  Littlewood–Paley Theory*, Springer, 2016, Section 3.2, pp. 176–181.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω ι κ : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {u : κ → ι → Ω → ℝ}
  {S : Set ι} {T : ι}

/-- The supremum over a countable family of submartingales on a cover of the positive parts at time
`T` is a.e. measurable. -/
private lemma aemeasurable_iSup_ofReal [Preorder ι] {ℱ : Filtration ι m0} [Countable κ]
    (hu : ∀ i, SubmartingaleOnCover (u i) ℱ μ) (T : ι) :
    AEMeasurable (fun ω ↦ ⨆ i, ENNReal.ofReal (u i T ω)) μ :=
  AEMeasurable.iSup fun i ↦
    (hu i).stronglyAdapted.stronglyMeasurable.measurable.aemeasurable.ennreal_ofReal

/-- The supremum over a countable family of submartingales on a cover of the running maxima of the
positive parts over a countable set of times is a.e. measurable. -/
private lemma aemeasurable_iSup_biSup_ofReal [Preorder ι] {ℱ : Filtration ι m0} [Countable κ]
    (hu : ∀ i, SubmartingaleOnCover (u i) ℱ μ) (hS : S.Countable) :
    AEMeasurable (fun ω ↦ ⨆ i, ⨆ t ∈ S, ENNReal.ofReal (u i t ω)) μ :=
  AEMeasurable.iSup fun i ↦ AEMeasurable.biSup S hS fun _ _ ↦
    (hu i).stronglyAdapted.stronglyMeasurable.measurable.aemeasurable.ennreal_ofReal

/-- **Domination by one martingale.** Let `S` be a countable set of times before `T`. Let `g` be a
real function that is σ-integrable at every time of `S`, and for `t ∈ S` let `v t` be a relative
conditional expectation of `g` with respect to `ℱ t`. If the terminal values at `T` of a countable
family of submartingales on a cover lie a.e. below `g`, then the running maxima over `S` of the
positive parts of the family lie a.e. below the running maximum over `S` of the positive part of
`v`. -/
theorem ae_iSup_biSup_ofReal_le_biSup_ofReal [Preorder ι] {ℱ : Filtration ι m0} [Countable κ]
    (hu : ∀ i, SubmartingaleOnCover (u i) ℱ μ) (hS : S.Countable) (hST : ∀ t ∈ S, t ≤ T)
    {g : Ω → ℝ} {v : ι → Ω → ℝ} (hg : ∀ t ∈ S, SigmaIntegrable (ℱ t) g μ)
    (hv : ∀ t ∈ S, IsRelativeCondExp (ℱ.le t) μ g (v t)) (hug : ∀ i, u i T ≤ᵐ[μ] g) :
    ∀ᵐ ω ∂μ, ⨆ i, ⨆ t ∈ S, ENNReal.ofReal (u i t ω) ≤ ⨆ t ∈ S, ENNReal.ofReal (v t ω) := by
  have := hS.to_subtype
  have h : ∀ᵐ ω ∂μ, ∀ i, ∀ t : S, u i t ω ≤ v t ω := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun ⟨t, ht⟩ ↦ ?_
    obtain ⟨k, hk, huk⟩ := (hu i).exists_isRelativeCondExp_ae_ge (hST t ht)
    exact huk.trans (hk.ae_le (hv t ht) ((hu i).sigmaIntegrable (hST t ht)) (hg t ht) (hug i))
  filter_upwards [h] with ω hω
  exact iSup_le fun i ↦ iSup₂_le fun t ht ↦ (ENNReal.ofReal_le_ofReal (hω i ⟨t, ht⟩)).trans
    (le_iSup₂ (f := fun t (_ : t ∈ S) ↦ ENNReal.ofReal (v t ω)) t ht)

/-- **Doob's `L∞` inequality for a countable family of submartingales.** For real submartingales on
a cover over a filtration indexed by a preorder, the supremum over the family of the running maxima
of the positive parts over a countable set `S` of times bounded by `T` has essential bound at most
that of the supremum of the positive parts at time `T`. -/
theorem eLpNorm_top_iSup_biSup_ofReal_le [Preorder ι] {ℱ : Filtration ι m0} [Countable κ]
    (hu : ∀ i, SubmartingaleOnCover (u i) ℱ μ) (hS : S.Countable) (hST : ∀ t ∈ S, t ≤ T) :
    eLpNorm (fun ω ↦ ⨆ i, ⨆ t ∈ S, ENNReal.ofReal (u i t ω)) ∞ μ ≤
      eLpNorm (fun ω ↦ ⨆ i, ENNReal.ofReal (u i T ω)) ∞ μ := by
  set G : Ω → ℝ≥0∞ := fun ω ↦ ⨆ i, ENNReal.ofReal (u i T ω)
  have hGC : ∀ᵐ ω ∂μ, G ω ≤ eLpNorm G ∞ μ := by
    rw [eLpNorm_exponent_top (aemeasurable_iSup_ofReal hu T).aestronglyMeasurable]
    simpa only [eNorm_eq_self] using ae_le_eLpNormEssSup (f := G) (μ := μ)
  have := hS.to_subtype
  have h : ∀ᵐ ω ∂μ, ∀ i, ∀ t : S, ENNReal.ofReal (u i t ω) ≤ eLpNorm G ∞ μ :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun t ↦ (hu i).ae_ofReal_le (hST t t.property)
      (hGC.mono fun ω hω ↦ (le_iSup (fun i ↦ ENNReal.ofReal (u i T ω)) i).trans hω)
  rw [eLpNorm_exponent_top (aemeasurable_iSup_biSup_ofReal hu hS).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (h.mono fun ω hω ↦ ?_)
  rw [eNorm_eq_self]
  exact iSup_le fun i ↦ iSup₂_le fun t ht ↦ hω i ⟨t, ht⟩

/-! ### σ-finite filtrations -/

section SigmaFinite

variable [LinearOrder ι] [Countable κ] {ℱ : Filtration ι m0}
  [SigmaFiniteFiltration μ ℱ] {n : ι}

/-- With unit weights, the weighted measures of `TauCeti.eLpNorm_biSup_withDensity_le` are `μ`. -/
private theorem withDensity_biSup_one : μ.withDensity (fun _ ↦ ⨆ j ≤ n, (1 : ℝ≥0∞)) = μ := by
  have hone : (fun _ : Ω ↦ ⨆ j, ⨆ (_ : j ≤ n), (1 : ℝ≥0∞)) = 1 :=
    funext fun _ ↦ le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) (le_iSup₂_of_le n le_rfl le_rfl)
  rw [hone, withDensity_one]

/-- **Doob's `Lᵖ` inequality for a countable family of dominated processes.** On a σ-finite
filtration indexed by a countable linear order, let `X i` be a countable family of nonnegative
processes, each measurable for `ℱ j` at every time `j ≤ n` and dominated by its value at `n` in
set integrals over the `ℱ j`-measurable sets, as nonnegative submartingales are. For
`1 < p < ∞`, the supremum over the family of the running maxima up to `n` has `Lᵖ` norm at most
`p / (p - 1)` times that of the supremum of the values at `n`. The constant does not depend on
the family; the measure may be infinite and the past before `n` unbounded. -/
theorem eLpNorm_iSup_biSup_le [Countable ι] {X : κ → ι → Ω → ℝ≥0∞}
    (hX : ∀ i, ∀ j ≤ n, Measurable[ℱ j] (X i j))
    (hsub : ∀ i, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, X i j ω ∂μ ≤ ∫⁻ ω in s, X i n ω ∂μ)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ i, ⨆ j ≤ n, X i j ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (fun ω ↦ ⨆ i, X i n ω) (ENNReal.ofReal p) μ := by
  have h := eLpNorm_biSup_withDensity_le (u := fun j ω ↦ ⨆ i, X i j ω) (v := fun _ _ ↦ 1)
    (w := 1) (fun j hj ↦ .iSup fun i ↦ hX i j hj)
    (fun j hj _ hs ↦ MeasureTheory.setLIntegral_iSup_le_of_forall_setLIntegral_le (ℱ.le j)
      (fun i ↦ hX i j hj) (fun i ↦ hsub i j hj) hs)
    (fun _ _ ↦ measurable_const) (fun _ _ _ _ ↦ le_rfl) hp
  rw [withDensity_one, withDensity_biSup_one] at h
  simpa only [iSup_comm (ι := κ)] using h

/-- **Doob's `L∞` inequality for a countable family of dominated processes.** In the setting of
`TauCeti.eLpNorm_iSup_biSup_le`, the supremum over the family of the running maxima up to `n` has
essential bound at most that of the supremum of the values at `n`. -/
theorem eLpNorm_top_iSup_biSup_le [Countable ι] {X : κ → ι → Ω → ℝ≥0∞}
    (hX : ∀ i, ∀ j ≤ n, Measurable[ℱ j] (X i j))
    (hsub : ∀ i, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, X i j ω ∂μ ≤ ∫⁻ ω in s, X i n ω ∂μ) :
    eLpNorm (fun ω ↦ ⨆ i, ⨆ j ≤ n, X i j ω) ∞ μ ≤ eLpNorm (fun ω ↦ ⨆ i, X i n ω) ∞ μ := by
  have h := eLpNorm_top_biSup_withDensity_le (u := fun j ω ↦ ⨆ i, X i j ω) (v := fun _ _ ↦ 1)
    (w := 1) (fun j hj ↦ .iSup fun i ↦ hX i j hj)
    (fun j hj _ hs ↦ MeasureTheory.setLIntegral_iSup_le_of_forall_setLIntegral_le (ℱ.le j)
      (fun i ↦ hX i j hj) (fun i ↦ hsub i j hj) hs)
    (fun _ _ ↦ measurable_const) (fun _ _ _ _ ↦ le_rfl)
  rw [withDensity_one, withDensity_biSup_one] at h
  simpa only [iSup_comm (ι := κ)] using h

/-- **Doob's `Lᵖ` inequality for a countable family of submartingales.** On a σ-finite filtration
indexed by a linear order, for `1 < p < ∞`, the supremum over a countable family of real
submartingales on a cover of the running maxima of the positive parts over a countable set `S` of
times bounded by `T` has `Lᵖ` norm at most `p / (p - 1)` times that of the supremum of the positive
parts at time `T`. The constant does not depend on the family. The measure may be infinite, the
levels need not be integrable, and there may be uncountably many times before `T`. -/
theorem eLpNorm_iSup_biSup_ofReal_le (hu : ∀ i, SubmartingaleOnCover (u i) ℱ μ)
    (hS : S.Countable) (hST : ∀ t ∈ S, t ≤ T) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (fun ω ↦ ⨆ i, ⨆ t ∈ S, ENNReal.ofReal (u i t ω)) p μ ≤
      p / (p - 1) * eLpNorm (fun ω ↦ ⨆ i, ENNReal.ofReal (u i T ω)) p μ := by
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  -- Sample the filtration at the countably many times of `insert T S`.
  have := (hS.insert T).to_subtype
  have hτ : Monotone ((↑) : ↥(insert T S) → ι) := Subtype.val_monotone _
  have hv (i : κ) := (hu i).comp hτ
  have h := eLpNorm_iSup_biSup_le (ℱ := ℱ.comp hτ) (n := ⟨T, mem_insert T S⟩)
    (X := fun i (t : ↥(insert T S)) ω ↦ ENNReal.ofReal (u i t ω))
    (fun i t _ ↦ ((hv i).stronglyAdapted t).measurable.ennreal_ofReal)
    (fun i _ ht _ hs ↦ (hv i).setLIntegral_ofReal_le ht hs) hpr
  rw [ENNReal.ofReal_div_sub_one hpr, ENNReal.ofReal_toReal hp_top] at h
  refine (eLpNorm_mono_eNorm (aemeasurable_iSup_biSup_ofReal hu hS).aestronglyMeasurable
    fun ω ↦ ?_).trans h
  simp only [eNorm_eq_self]
  exact iSup_mono fun i ↦ iSup₂_le fun t ht ↦
    le_iSup₂ (f := fun (t : ↥(insert T S)) (_ : t ≤ ⟨T, mem_insert T S⟩) ↦ ENNReal.ofReal (u i t ω))
      ⟨t, mem_insert_of_mem T ht⟩ (hST t ht)

/-- **Doob's `Lᵖ` inequality for a countable family of Banach-valued martingales on a cover.** On
a σ-finite filtration indexed by a countable linear order, for `1 < p < ∞`, the supremum over a
countable family of martingales on a cover of the running maxima of their norms up to `n` has
`Lᵖ` norm at most `p / (p - 1)` times that of the supremum of the norms at `n`. -/
theorem eLpNorm_iSup_biSup_eNorm_le [Countable ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : κ → ι → Ω → E}
    (hf : ∀ i, MartingaleOnCover (f i) ℱ μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ i, ⨆ j ≤ n, ‖f i j ω‖ₑ) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (fun ω ↦ ⨆ i, ‖f i n ω‖ₑ) (ENNReal.ofReal p) μ :=
  eLpNorm_iSup_biSup_le (X := fun i j ω ↦ ‖f i j ω‖ₑ)
    (fun i j _ ↦ ((hf i).stronglyAdapted j).eNorm)
    (fun i _ hj _ hs ↦ (hf i).setLIntegral_eNorm_le hj hs) hp

/-- **Doob's `L∞` inequality for a countable family of Banach-valued martingales on a cover.** On
a σ-finite filtration indexed by a countable linear order, the supremum over a countable family
of martingales on a cover of the running maxima of their norms up to `n` has essential bound at
most that of the supremum of the norms at `n`. -/
theorem eLpNorm_top_iSup_biSup_eNorm_le [Countable ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : κ → ι → Ω → E}
    (hf : ∀ i, MartingaleOnCover (f i) ℱ μ) :
    eLpNorm (fun ω ↦ ⨆ i, ⨆ j ≤ n, ‖f i j ω‖ₑ) ∞ μ ≤ eLpNorm (fun ω ↦ ⨆ i, ‖f i n ω‖ₑ) ∞ μ :=
  eLpNorm_top_iSup_biSup_le (X := fun i j ω ↦ ‖f i j ω‖ₑ)
    (fun i j _ ↦ ((hf i).stronglyAdapted j).eNorm)
    (fun i _ hj _ hs ↦ (hf i).setLIntegral_eNorm_le hj hs)

end SigmaFinite

/-- **Doob's `Lᵖ` inequality for the increments of a countable family of martingales.** Let the
σ-finite filtration `𝒢` be indexed by a linear order. If `n ↦ M n t` is a Banach-valued martingale
on a cover for `𝒢` for every `t` in a countable set `S`, then for a countable set `R ⊆ [m, N]` of
times and `1 < p < ∞`, the `Lᵖ` norm of `⨆ n ∈ R, ⨆ t ∈ S, ‖M n t - M m t‖` is at most
`p / (p - 1)` times that of `⨆ t ∈ S, ‖M N t - M m t‖`. The measure may be infinite, and the levels
need not be integrable. -/
theorem eLpNorm_biSup_biSup_eNorm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {J : Type*} [LinearOrder J] {𝒢 : Filtration J m0} [SigmaFiniteFiltration μ 𝒢]
    {M : J → ι → Ω → E} (hSc : S.Countable) {R : Set J} (hRc : R.Countable) {m N : J}
    (hR : R ⊆ Icc m N) (hMn : ∀ t ∈ S, MartingaleOnCover (fun n ↦ M n t) 𝒢 μ) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (fun ω ↦ ⨆ n ∈ R, ⨆ t ∈ S, ‖M n t ω - M m t ω‖ₑ) p μ ≤
      p / (p - 1) * eLpNorm (fun ω ↦ ⨆ t ∈ S, ‖M N t ω - M m t ω‖ₑ) p μ := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨n₀, hn₀⟩
  · simp
  have hmN : m ≤ N := (hR hn₀).1.trans (hR hn₀).2
  have := hSc.to_subtype
  -- For each `t ∈ S`, `n ↦ ‖M n t - M (min n m) t‖` is a submartingale vanishing up to `m`.
  set v : S → J → Ω → ℝ := fun t n ω ↦ ‖M n t ω - M (min n m) t ω‖
  have hv (t : S) : SubmartingaleOnCover (v t) 𝒢 μ :=
    ((hMn t t.property).sub ((hMn t t.property).min_const m)).norm
  have hL : (fun ω ↦ ⨆ t : S, ⨆ n ∈ R, ENNReal.ofReal (v t n ω)) =
      fun ω ↦ ⨆ n ∈ R, ⨆ t ∈ S, ‖M n t ω - M m t ω‖ₑ := by
    ext ω
    simp only [v, ofReal_norm]
    refine le_antisymm (iSup_le fun t ↦ iSup₂_le fun n hn ↦ ?_)
      (iSup₂_le fun n hn ↦ iSup₂_le fun t ht ↦ ?_)
    · rw [min_eq_right (hR hn).1]
      exact le_iSup₂_of_le (f := fun n (_ : n ∈ R) ↦ ⨆ t ∈ S, ‖M n t ω - M m t ω‖ₑ) n hn
        (le_iSup₂ (f := fun t (_ : t ∈ S) ↦ ‖M n t ω - M m t ω‖ₑ) t.val t.property)
    · refine le_iSup_of_le ⟨t, ht⟩ <|
        le_iSup₂_of_le (f := fun n (_ : n ∈ R) ↦ ‖M n t ω - M (min n m) t ω‖ₑ) n hn ?_
      rw [min_eq_right (hR hn).1]
  have hN : (fun ω ↦ ⨆ t : S, ENNReal.ofReal (v t N ω)) =
      fun ω ↦ ⨆ t ∈ S, ‖M N t ω - M m t ω‖ₑ := by
    ext ω
    simp only [v, min_eq_right hmN, ofReal_norm, iSup_subtype']
  rw [← hL, ← hN]
  exact eLpNorm_iSup_biSup_ofReal_le hv hRc (fun _ hn ↦ (hR hn).2) hp hp_top

end TauCeti
