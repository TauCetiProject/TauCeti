/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover.SimpleApproximation
public import TauCeti.Probability.Martingale.ScalarTransform
import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# Approximation of a martingale transform along one-split partitions

Let `f` be a Banach-valued martingale on a cover for a filtration `ℱ` indexed by `ℕ` whose initial
level is σ-finite, with levels in `Lᵖ` up to a time `n`, `1 ≤ p < ∞`, and let `v` be a scalar
multiplier that is predictable up to time `n` (`v 0` strongly measurable for `ℱ 0` and `v (j + 1)`
for `ℱ j`) and essentially bounded by `B`. For every `ε > 0`,
`TauCeti.MartingaleOnCover.exists_oneSplitPartitions_eLpNorm_scalarTransform_sub_lt` gives an
`ℱ 0`-measurable set `s` of finite measure, finite partitions `P 0, …, P N` of `s` each of which
splits one part of the previous one (`TauCeti.OneSplitPartitions`), a process `g` constant on the
parts of `P j` with `∫_A g j = ∫_A g N` for `A ∈ P j`, multipliers `w` bounded by `B`, and
increasing times `t 0 ≤ ⋯ ≤ t n = N`, such that, for `j ≤ n`,

* `‖f j - g (t j)‖_p < ε`, and
* the scalar transform of `f` by `v` at time `j` is within `ε` in `Lᵖ` of the scalar transform
  of `g` by `w` at time `t j` (`TauCeti.scalarTransform`).

The processes `g` and `w` vanish off `s`. The multiplier `w 0` is constant on the parts of `P 0`
and every later `w (j + 1)` is constant on `s`. If `f 0 = 0` almost everywhere then so is `g 0`,
and if `v 0` is almost everywhere constant then `P 0` has at most one part. The original space
need not be atomless, and the splits may have unequal masses.

Testing an inequality for scalar martingale transforms on `Lᵖ` therefore reduces to finite
martingales in which a single atom splits at each step and the multiplier after the initial step
is a constant scalar.

## Implementation notes

The proof combines two earlier results. The joint simple approximation
(`MartingaleOnCover.exists_simple_martingale_eLpNorm_sub_lt_and_eLpNorm_smul_increment_sub_lt`)
gives a martingale for `μ` restricted to `s` along finite σ-algebras, with simple predictable
multipliers. On the subtype `s`, the exact one-split refinement
`MeasureTheory.Martingale.exists_oneSplitPartitions_scalarTransform` then refines it, and the
result is extended by zero off `s`. When `v 0` is almost everywhere equal to a constant `a`, the
initial approximating multiplier is replaced by `a` on `s`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §3.6,
  3.6.16–3.6.18, pp. 256–259.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E 𝕜 : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section Subtype

variable {s : Set Ω}

/-- A martingale for `μ` restricted to a measurable set `s` of finite measure is a martingale on
the subtype `s`, for the pulled back filtration and measure. -/
private theorem martingale_subtypeVal (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    {G : Filtration ℕ m} {G' : Filtration ℕ (inferInstance : MeasurableSpace s)}
    (hG' : ∀ j, G' j = (G j).comap Subtype.val) {g : ℕ → Ω → E}
    (hg : Martingale g G (μ.restrict s)) :
    Martingale (fun j (x : s) ↦ g j x) G' (μ.comap Subtype.val) := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs.lt_top⟩
  have : IsFiniteMeasure (μ.comap Subtype.val) :=
    ⟨by rw [comap_subtypeVal_apply hs, image_univ, Subtype.range_coe]; exact hμs.lt_top⟩
  have hval (j : ℕ) : Measurable[G' j, G j] (Subtype.val : s → Ω) := by
    rw [hG']
    exact comap_measurable _
  refine martingale_of_setIntegral_eq_succ
    (fun j ↦ (hg.stronglyAdapted j).comp_measurable (hval j))
    (fun j ↦ (integrableOn_iff_comap_subtypeVal hs).1 (hg.integrable j)) fun j A hA ↦ ?_
  rw [hG'] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have he := MeasurableEmbedding.subtypeVal hs
  rw [← he.setIntegral_map (μ := μ.comap Subtype.val),
    ← he.setIntegral_map (μ := μ.comap Subtype.val), map_comap_subtypeVal hs]
  exact hg.setIntegral_eq (Nat.le_succ j) hB

end Subtype

section Refinement

variable [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- The one-split refinement, on the subtype `s`, of a martingale for `μ` restricted to a
nonempty measurable set `s` of finite measure along finite σ-algebras, with a predictable
multiplier bounded by `B`. The refined multipliers are bounded by `B` too. -/
private theorem exists_oneSplitPartitions_subtype {s : Set Ω} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (hs0 : s.Nonempty) {G : Filtration ℕ m} {g : ℕ → Ω → E} {w : ℕ → Ω → 𝕜}
    {n : ℕ} (hgM : Martingale g G (μ.restrict s))
    (hGfin : ∀ j, {A | MeasurableSet[G j] A}.Finite)
    (hw0 : StronglyMeasurable[G 0] (w 0)) (hwG : ∀ j < n, StronglyMeasurable[G j] (w (j + 1)))
    {B : ℝ≥0∞} (hwB : ∀ j ≤ n, ∀ ω, ‖w j ω‖ₑ ≤ B) :
    ∃ (N : ℕ) (P : ℕ → Finset (Set s)) (g' : ℕ → s → E) (w' : ℕ → s → 𝕜)
      (t : Fin (n + 1) → ℕ), OneSplitPartitions univ N P ∧ Monotone t ∧ t (Fin.last n) = N ∧
      (∀ j ≤ N, ∀ x, ‖w' j x‖ₑ ≤ B) ∧
      (∀ j ≤ N, ∀ A ∈ P j, (∃ y, ∀ x ∈ A, g' j x = y) ∧
        ∫ x in A, g' j x ∂(μ.comap Subtype.val) = ∫ x in A, g' N x ∂(μ.comap Subtype.val)) ∧
      (∀ A ∈ P 0, ∃ c : 𝕜, ∀ x ∈ A, w' 0 x = c) ∧ (∀ j < N, ∃ c : 𝕜, w' (j + 1) = fun _ ↦ c) ∧
      (∀ j : Fin (n + 1), (fun x : s ↦ g j x) =ᵐ[μ.comap Subtype.val] g' (t j) ∧
        (fun x : s ↦ scalarTransform w g j x) =ᵐ[μ.comap Subtype.val]
          scalarTransform w' g' (t j)) ∧
      ((fun x : s ↦ g 0 x) =ᵐ[μ.comap Subtype.val] 0 → g' 0 =ᵐ[μ.comap Subtype.val] 0) ∧
      ((∃ c : 𝕜, ∀ ω ∈ s, w 0 ω = c) → (P 0).card = 1) := by
  have : Nonempty s := hs0.to_subtype
  have : IsFiniteMeasure (μ.comap Subtype.val) :=
    ⟨by rw [comap_subtypeVal_apply hs, image_univ, Subtype.range_coe]; exact hμs.lt_top⟩
  -- The filtration `G` pulled back to the subtype `s`.
  let G' : Filtration ℕ (inferInstance : MeasurableSpace s) :=
    { seq := fun j ↦ (G j).comap Subtype.val
      mono' := fun _ _ hij ↦ MeasurableSpace.comap_mono (G.mono hij)
      le' := fun j ↦ MeasurableSpace.comap_mono (G.le j) }
  have hval (j : ℕ) : Measurable[G' j, G j] (Subtype.val : s → Ω) := comap_measurable _
  obtain ⟨N, P, g', w', t, hP, ht, htN, hgP, hw0P, hwP, hT, hg0, hcard⟩ :=
    (martingale_subtypeVal hs hμs (G' := G') (fun _ ↦ rfl)
      hgM).exists_oneSplitPartitions_scalarTransform (n := n) (v := fun j (x : s) ↦ w j x)
      (fun j _ ↦ ((hGfin j).image (Subtype.val ⁻¹' ·)).subset fun _ hA ↦ hA)
      (hw0.comp_measurable (hval 0)) fun j hj ↦ (hwG j hj).comp_measurable (hval j)
  refine ⟨N, P, g', w', t, hP, ht, htN, fun j hj x ↦ ?_, hgP, fun A hA ↦ ?_, fun j hj ↦ ?_,
    fun j ↦ ⟨(hT j).1, ?_⟩, hg0, fun ⟨c, hc⟩ ↦ hcard ⟨c, funext fun x ↦ hc x x.property⟩⟩
  · -- Every refined multiplier takes values of the original multipliers.
    cases j with
    | zero =>
      obtain ⟨A, ⟨hA, hxA⟩, -⟩ := hP.existsUnique_mem 0 (Nat.zero_le _) x (mem_univ x)
      obtain ⟨c, ⟨k, hk, y, rfl⟩, hc⟩ := hw0P A hA
      rw [hc x hxA]
      exact hwB k hk y
    | succ j =>
      obtain ⟨c, ⟨k, hk, y, rfl⟩, hc⟩ := hwP j (by omega)
      rw [hc]
      exact hwB k hk y
  · obtain ⟨c, -, hc⟩ := hw0P A hA
    exact ⟨c, hc⟩
  · obtain ⟨c, -, hc⟩ := hwP j hj
    exact ⟨c, hc⟩
  · have hcomp (k : ℕ) (x : s) : scalarTransform w g k x =
        scalarTransform (fun j (x : s) ↦ w j x) (fun j x ↦ g j x) k x :=
      (scalarTransform_comp_apply w g Subtype.val k x).symm
    simpa only [hcomp] using (hT j).2

/-- The one-split refinement of a martingale for `μ` restricted to a measurable set `s` of finite
measure, along finite σ-algebras, with a predictable multiplier bounded by `B`, when the
martingale vanishes off `s`: the refinement on the subtype `s`, extended by zero. -/
private theorem exists_oneSplitPartitions_of_restrict {s : Set Ω} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) {G : Filtration ℕ m} {g : ℕ → Ω → E} {w : ℕ → Ω → 𝕜}
    {n : ℕ} (hgM : Martingale g G (μ.restrict s))
    (hGfin : ∀ j, {A | MeasurableSet[G j] A}.Finite) (hg : ∀ j, ∀ ω ∉ s, g j ω = 0)
    (hw0 : StronglyMeasurable[G 0] (w 0)) (hwG : ∀ j < n, StronglyMeasurable[G j] (w (j + 1)))
    {B : ℝ≥0∞} (hwB : ∀ j ≤ n, ∀ ω, ‖w j ω‖ₑ ≤ B) :
    ∃ (N : ℕ) (P : ℕ → Finset (Set Ω)) (g' : ℕ → Ω → E) (w' : ℕ → Ω → 𝕜)
      (t : Fin (n + 1) → ℕ), OneSplitPartitions s N P ∧ Monotone t ∧ t (Fin.last n) = N ∧
      (∀ j, ∀ ω ∉ s, g' j ω = 0 ∧ w' j ω = 0) ∧ (∀ j ≤ N, ∀ ω, ‖w' j ω‖ₑ ≤ B) ∧
      (∀ j ≤ N, ∀ A ∈ P j, (∃ x, ∀ ω ∈ A, g' j ω = x) ∧
        ∫ ω in A, g' j ω ∂μ = ∫ ω in A, g' N ω ∂μ) ∧
      (∀ A ∈ P 0, ∃ c : 𝕜, ∀ ω ∈ A, w' 0 ω = c) ∧
      (∀ j < N, ∃ c : 𝕜, ∀ ω ∈ s, w' (j + 1) ω = c) ∧
      (∀ j : Fin (n + 1), g j =ᵐ[μ] g' (t j) ∧
        scalarTransform w g j =ᵐ[μ] scalarTransform w' g' (t j)) ∧
      (g 0 =ᵐ[μ] 0 → g' 0 =ᵐ[μ] 0) ∧ ((∃ c : 𝕜, ∀ ω ∈ s, w 0 ω = c) → (P 0).card ≤ 1) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs0
  · -- On the empty set the martingale vanishes, and so does the refinement.
    have hg0 (j : ℕ) (ω : Ω) : g j ω = 0 := hg j ω (notMem_empty ω)
    refine ⟨0, fun _ ↦ ∅, 0, 0, fun _ ↦ 0, ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩,
      monotone_const, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ by simp, by simp, by simp, by simp,
      fun j ↦ ⟨ae_of_all _ fun ω ↦ hg0 j ω, ae_of_all _ fun ω ↦ ?_⟩,
      fun _ ↦ ae_of_all _ fun _ ↦ rfl, by simp⟩
    rw [scalarTransform_apply_eq_zero _ (hg0 · ω),
      scalarTransform_apply_eq_zero (f := (0 : ℕ → Ω → E)) _ fun _ ↦ rfl]
  obtain ⟨N, P, g', w', t, hP, ht, htN, hw'B, hgP, hw0P, hwP, hT, hg0, hcard⟩ :=
    exists_oneSplitPartitions_subtype hs hμs hs0 hgM hGfin hw0 hwG hwB
  have hext (k : ℕ) (x : s) : scalarTransform (fun j ↦ Function.extend Subtype.val (w' j) 0)
      (fun j ↦ Function.extend Subtype.val (g' j) 0) k x = scalarTransform w' g' k x :=
    (scalarTransform_comp_apply _ _ Subtype.val k x).symm.trans
      (by simp only [Function.extend_comp Subtype.val_injective])
  refine ⟨N, fun j ↦ (P j).image (Subtype.val '' ·),
    fun j ↦ Function.extend Subtype.val (g' j) 0, fun j ↦ Function.extend Subtype.val (w' j) 0, t,
    ?_, ht, htN, fun j ω hω ↦
      ⟨Function.extend_val_apply' (j := (0 : Ω → E)) hω,
        Function.extend_val_apply' (j := (0 : Ω → 𝕜)) hω⟩,
    fun j hj ω ↦ ?_, fun j hj A hA ↦ ?_, fun A hA ↦ ?_, fun j hj ↦ ?_, fun j ↦ ⟨?_, ?_⟩,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · have h := hP.image (MeasurableEmbedding.subtypeVal hs)
    rwa [image_univ, Subtype.range_coe] at h
  · by_cases hω : ω ∈ s
    · lift ω to s using hω
      simpa only [Subtype.val_injective.extend_apply] using hw'B j hj ω
    · simp [hω]
  · obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨⟨x, hx⟩, hint⟩ := hgP j hj A' hA'
    refine ⟨⟨x, ?_⟩, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      simpa only [Subtype.val_injective.extend_apply] using hx y hy
    · simpa only [← setIntegral_subtype hs, Subtype.val_injective.extend_apply] using hint
  · obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨c, hc⟩ := hw0P A' hA'
    exact ⟨c, by rintro _ ⟨y, hy, rfl⟩; simpa using hc y hy⟩
  · obtain ⟨c, hc⟩ := hwP j hj
    refine ⟨c, fun ω hω ↦ ?_⟩
    lift ω to s using hω
    simp only [Subtype.val_injective.extend_apply, hc]
  · refine (ae_eq_iff_comap_subtypeVal_of_eqOn_compl hs fun ω hω ↦
      (hg _ ω hω).trans (Function.extend_val_apply' (j := (0 : Ω → E)) hω).symm).2 ?_
    simpa only [Subtype.val_injective.extend_apply] using (hT j).1
  · refine (ae_eq_iff_comap_subtypeVal_of_eqOn_compl hs fun ω hω ↦ ?_).2 ?_
    · rw [scalarTransform_apply_eq_zero _ (fun k ↦ hg k ω hω),
        scalarTransform_apply_eq_zero _ fun k ↦ Function.extend_val_apply' (j := (0 : Ω → E)) hω]
    · simpa only [hext] using (hT j).2
  · refine (ae_eq_iff_comap_subtypeVal_of_eqOn_compl hs fun ω hω ↦
      Function.extend_val_apply' (j := (0 : Ω → E)) hω).2 ?_
    filter_upwards [hg0 ((ae_restrict_iff_subtype hs (p := fun ω ↦ g 0 ω = 0)).1
      (ae_restrict_of_ae h))] with x hx
    simp [hx]
  · rw [Finset.card_image_of_injective _ (image_injective.2 Subtype.val_injective), hcard h]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The initial multiplier of the approximation. When `v₀` is almost everywhere equal to a
constant `a`, the approximating multiplier `w₀` is replaced by `a` on `s`, at the cost of the
error `‖a‖ ‖f₀ - g₀‖_p ≤ B δ`. -/
private theorem exists_initial_multiplier {s : Set Ω} {G₀ : MeasurableSpace Ω}
    (hsG : MeasurableSet[G₀] s) {f₀ g₀ : Ω → E} {v₀ w₀ : Ω → 𝕜}
    (hw₀ : StronglyMeasurable[G₀] w₀) (hgs : ∀ ω ∉ s, g₀ ω = 0)
    {B : ℝ≥0∞} (hwB : ∀ ω, ‖w₀ ω‖ₑ ≤ B) (hvB : eLpNorm v₀ ∞ μ ≤ B) {p δ : ℝ≥0∞}
    (hvw : eLpNorm (v₀ • f₀ - w₀ • g₀) p μ < δ) (hfg : eLpNorm (f₀ - g₀) p μ < δ) :
    ∃ w₀' : Ω → 𝕜, StronglyMeasurable[G₀] w₀' ∧ (∀ ω, ‖w₀' ω‖ₑ ≤ B) ∧
      eLpNorm (v₀ • f₀ - w₀' • g₀) p μ ≤ (B + 1) * δ ∧
      ∀ a : 𝕜, v₀ =ᵐ[μ] (fun _ ↦ a) → ∃ c : 𝕜, ∀ ω ∈ s, w₀' ω = c := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact ⟨0, stronglyMeasurable_zero, fun _ ↦ by simp, by simp,
      fun _ _ ↦ ⟨0, fun _ _ ↦ rfl⟩⟩
  by_cases hv : ∃ a : 𝕜, v₀ =ᵐ[μ] fun _ ↦ a
  · obtain ⟨a, ha⟩ := hv
    have haB : ‖a‖ₑ ≤ B := by
      rwa [eLpNorm_congr_ae ha, eLpNorm_exponent_top aestronglyMeasurable_const,
        eLpNormEssSup_const a hμ] at hvB
    refine ⟨s.indicator fun _ ↦ a, stronglyMeasurable_const.indicator hsG,
      fun ω ↦ (eNorm_indicator_le_eNorm_self _ ω).trans haB, ?_,
      fun _ _ ↦ ⟨a, fun ω hω ↦ indicator_of_mem hω _⟩⟩
    -- On `s` the new initial term is `a • g₀`, and off `s` both `g₀` and the multiplier vanish.
    have h : v₀ • f₀ - (s.indicator fun _ ↦ a) • g₀ =ᵐ[μ] a • (f₀ - g₀) := by
      filter_upwards [ha] with ω hω
      by_cases hωs : ω ∈ s
      · simp [hω, indicator_of_mem hωs, smul_sub]
      · simp [hω, indicator_of_notMem hωs, hgs ω hωs]
    rw [eLpNorm_congr_ae h, eLpNorm_const_smul, add_mul, one_mul]
    exact le_add_right (mul_le_mul' haB hfg.le)
  · exact ⟨w₀, hw₀, hwB, hvw.le.trans (le_mul_of_one_le_left' le_add_self),
      fun a ha ↦ (hv ⟨a, ha⟩).elim⟩

/-- **Approximation of a martingale transform along one-split partitions.** Let `f` be a
martingale on a cover for a filtration whose initial level is σ-finite, with levels in `Lᵖ` up to
time `n`, `1 ≤ p < ∞`, and let `v` be a scalar multiplier, predictable up to time `n` (`v 0`
strongly measurable for `ℱ 0`, `v (j + 1)` for `ℱ j` when `j < n`), with `‖v j‖_∞ ≤ B` for
`j ≤ n`. Then for every `ε > 0` there are an `ℱ 0`-measurable set `s` of finite measure,
partitions `P 0, …, P N` of `s` into nonempty measurable sets, each splitting one part of the
previous one, a process `g`, multipliers `w` and increasing times `t 0 ≤ ⋯ ≤ t n = N` such that:

* `g` and `w` vanish off `s`, and `‖w j ω‖ ≤ B` for `j ≤ N` and every `ω`;
* for `j ≤ N`, `g j` is constant on each part `A` of `P j` and `∫_A g j = ∫_A g N`, so that `g`
  is a martingale along the partitions;
* `w 0` is constant on the parts of `P 0`, and each `w (j + 1)`, `j < N`, is constant on `s`;
* for `j ≤ n`, `‖f j - g (t j)‖_p < ε`, and the scalar transform of `f` by `v` at time `j` is
  within `ε` in `Lᵖ` of the scalar transform of `g` by `w` at time `t j`;
* if `f 0 = 0` almost everywhere then `g 0 = 0` almost everywhere, and if `v 0` is almost
  everywhere constant then `P 0` has at most one part. -/
theorem MartingaleOnCover.exists_oneSplitPartitions_eLpNorm_scalarTransform_sub_lt
    {ℱ : Filtration ℕ m} {f : ℕ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    [SigmaFinite (μ.trim (ℱ.le 0))] {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hL : ∀ j ≤ n, MemLp (f j) p μ) {v : ℕ → Ω → 𝕜} (hv0 : StronglyMeasurable[ℱ 0] (v 0))
    (hv : ∀ j < n, StronglyMeasurable[ℱ j] (v (j + 1))) {B : ℝ≥0}
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (s : Set Ω) (N : ℕ) (P : ℕ → Finset (Set Ω)) (g : ℕ → Ω → E) (w : ℕ → Ω → 𝕜)
      (t : Fin (n + 1) → ℕ),
      MeasurableSet[ℱ 0] s ∧ μ s < ∞ ∧ OneSplitPartitions s N P ∧ Monotone t ∧
      t (Fin.last n) = N ∧ (∀ j, ∀ ω ∉ s, g j ω = 0 ∧ w j ω = 0) ∧
      (∀ j ≤ N, ∀ ω, ‖w j ω‖ₑ ≤ B) ∧
      (∀ j ≤ N, ∀ A ∈ P j, (∃ x, ∀ ω ∈ A, g j ω = x) ∧
        ∫ ω in A, g j ω ∂μ = ∫ ω in A, g N ω ∂μ) ∧
      (∀ A ∈ P 0, ∃ c : 𝕜, ∀ ω ∈ A, w 0 ω = c) ∧
      (∀ j < N, ∃ c : 𝕜, ∀ ω ∈ s, w (j + 1) ω = c) ∧
      (∀ j : Fin (n + 1), eLpNorm (f j - g (t j)) p μ < ε ∧
        eLpNorm (scalarTransform v f j - scalarTransform w g (t j)) p μ < ε) ∧
      (f 0 =ᵐ[μ] 0 → g 0 =ᵐ[μ] 0) ∧ (∀ a : 𝕜, v 0 =ᵐ[μ] (fun _ ↦ a) → (P 0).card ≤ 1) := by
  -- The error budget `δ`, with `(B + 1 + n) δ < ε`.
  obtain ⟨δ, hδ0, hδε⟩ := ENNReal.exists_pos_mul_lt (a := B + 1 + n) (by simp) hε
  have hδ : δ < ε := lt_of_le_of_lt (le_mul_of_one_le_right' (le_add_right le_add_self)) hδε
  obtain ⟨s, G, g, w, hs, hμs, hgM, -, hsG, hGfin, hg, hwG0, hwG, -, hwR, hfg, hvw0, hvw,
      hg0⟩ := hf.exists_simple_martingale_eLpNorm_sub_lt_and_eLpNorm_smul_increment_sub_lt hp hp'
    hL hv0 hv (fun j hj ↦ ((hB j hj).trans_lt ENNReal.coe_lt_top).ne) hδ0.ne'
  obtain ⟨w₀, hw₀G, hw₀B, hw₀, hw₀c⟩ := exists_initial_multiplier hsG hwG0 (hg 0).2
    (fun ω ↦ (hwR 0 (Nat.zero_le n) ω).trans (hB 0 (Nat.zero_le n))) (hB 0 (Nat.zero_le n)) hvw0
    (hfg 0 (Nat.zero_le n))
  -- The multipliers of the simple model, with the new initial multiplier.
  let w' : ℕ → Ω → 𝕜 := Function.update w 0 w₀
  have hw'0 : w' 0 = w₀ := Function.update_self _ _ _
  have hw'succ (j : ℕ) : w' (j + 1) = w (j + 1) := Function.update_of_ne j.succ_ne_zero _ _
  have hw'B (j : ℕ) (hj : j ≤ n) (ω : Ω) : ‖w' j ω‖ₑ ≤ B := by
    cases j with
    | zero => rw [hw'0]; exact hw₀B ω
    | succ j => rw [hw'succ]; exact (hwR _ hj ω).trans (hB _ hj)
  -- The transform of `g` by `w'` approximates the transform of `f` by `v` up to time `n`.
  have hT (j : ℕ) (hj : j ≤ n) :
      eLpNorm (scalarTransform v f j - scalarTransform w' g j) p μ < ε := by
    refine (eLpNorm_scalarTransform_sub_le hp v w' f g j).trans_lt (lt_of_le_of_lt ?_ hδε)
    calc _ ≤ (B + 1) * δ + ∑ _i ∈ Finset.range j, δ := by
          rw [hw'0]
          refine add_le_add hw₀ (Finset.sum_le_sum fun i hi ↦ ?_)
          rw [hw'succ]
          exact (hvw i (by simp at hi; omega)).le
      _ = (B + 1 + j) * δ := by simp [Finset.sum_const, add_mul]
      _ ≤ δ * (B + 1 + n) := by
          rw [mul_comm δ]
          gcongr
  -- Refine the simple model one split at a time on `s`.
  obtain ⟨N, P, g', w'', t, hP, ht, htN, hoff, hw''B, hgP, hw0P, hwP, hgT, hg'0, hcard⟩ :=
    exists_oneSplitPartitions_of_restrict (ℱ.le 0 _ hs) hμs.ne hgM hGfin (fun j ↦ (hg j).2)
      (hw'0 ▸ hw₀G) (fun j hj ↦ hw'succ j ▸ hwG j hj) hw'B
  refine ⟨s, N, P, g', w'', t, hs, hμs, hP, ht, htN, hoff, hw''B, hgP, hw0P, hwP,
    fun j ↦ ⟨?_, ?_⟩, fun h ↦ hg'0 ((hg0 h).symm ▸ EventuallyEq.rfl), fun a ha ↦
      hcard (hw'0 ▸ hw₀c a ha)⟩
  · rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub (hgT j).1.symm)]
    exact (hfg j (Fin.is_le j)).trans hδ
  · rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub (hgT j).2.symm)]
    exact hT j (Fin.is_le j)

end Refinement

end TauCeti
