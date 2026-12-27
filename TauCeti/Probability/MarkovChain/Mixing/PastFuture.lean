/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.MarkovChain.MarkovProperty
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.Probability.MarkovChain.Mixing.PathLaw

/-!
# Conditioning a Markov chain on the past and on the distant future

By the Markov property, the path of a chain from time `n + r` on depends on the history up to time
`n` only through the state at time `n`, and if the chain mixes it hardly depends on that state when
`r` is large. This file turns this into a bound on conditional expectations. For a function `Z` of
the history up to time `n`, and a σ-algebra `𝓕` of events of that history, adding the path from time
`n + r` on to `𝓕` raises `E|E[Z | 𝓕]|` by at most `κ.tvBetweenStarts r * E|Z|`, where
`κ.tvBetweenStarts r` is the largest distance, normalised to `[0, 1]`, between the laws after `r`
steps from two states.

## Main statements

* `MeasureTheory.Measure.integral_abs_condExp_markovChainLaw_le`: the bound, for a chain on a
  countable state space.

## Implementation notes

`E|E[Z | 𝓖]|` is the mean of `Z g` for `g` the sign of `E[Z | 𝓖]`, a function of what `𝓕` observes
and of the path from time `n + r` on. Averaging out this path from the state at time `n` leaves a
function of the observation and of that state, within `κ.tvBetweenStarts r` of a function `c` of the
observation alone. The mean of `Z c` is at most `E|E[Z | 𝓕]|`.

The state space is countable so that the midpoint `c` of the averages over all states is
measurable.

## References

* David A. Levin and Yuval Peres, with contributions by Elizabeth L. Wilmer, *Markov Chains and
  Mixing Times*, second edition, American Mathematical Society, 2017, §4.4 for the distance between
  starts.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) (κ : Kernel α α) [IsMarkovKernel κ]

/-- The Markov property at time `n` as a joint law, for any observation `W` of the history up to
time `n` that determines the state at time `n`. -/
private theorem map_prodMk_shift_iterate_eq_compProd [IsFiniteMeasure ν] (n : ℕ) {T : Type*}
    [MeasurableSpace T] {W : (ℕ → α) → T} (hW : Measurable[Filtration.piLE n] W) {e : T → α}
    (he : Measurable e) (heW : ∀ ω, e (W ω) = ω n) :
    (markovChainLaw ν κ).map (fun ω ↦ (W ω, (shift α)^[n] ω)) =
      ((markovChainLaw ν κ).map W) ⊗ₘ κ.markovChainKernel.comap e he := by
  have hW' : Measurable W := hW.mono (Filtration.piLE.le n) le_rfl
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  obtain ⟨A', hA', hAA'⟩ := (Filtration.piLE_eq_comap_prefix (α := α) n ▸ hW hA :
    MeasurableSet[MeasurableSpace.comap (fun x (i : Fin (n + 1)) ↦ x i.val) inferInstance]
      (W ⁻¹' A))
  have hfib : (fun ω ↦ (W ω, (shift α)^[n] ω)) ⁻¹' (A ×ˢ B) =
      (shift α)^[n] ⁻¹' B ∩ W ⁻¹' A := by
    ext x; simp [and_comm]
  rw [Measure.map_apply (hW'.prodMk (measurable_shift_iterate n)) (hA.prod hB),
    Measure.compProd_apply_prod hA hB, setLIntegral_map hA (Kernel.measurable_coe _ hB) hW', hfib,
    ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate n)),
    ← Measure.map_apply (measurable_shift_iterate n) hB, ← hAA',
    Measure.markovChainLaw_restrict_map_shift_iterate ν κ n hA', Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply n)]
  simp [Kernel.comap_apply, heW]

/-- The laws of the path from time `r` on, for the chain started at two states, are at distance at
most twice the distance between starts after `r` steps. -/
private theorem tvDist_map_shift_iterate_le (r : ℕ) (x y : α) :
    tvDist ((κ.markovChainKernel x).map (shift α)^[r])
      ((κ.markovChainKernel y).map (shift α)^[r]) ≤ 2 * κ.tvBetweenStarts r := by
  rw [Kernel.markovChainKernel_apply, Kernel.markovChainKernel_apply,
    Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_map_shift_iterate,
    Kernel.tvDist_markovChainLaw, Measure.dirac_bind (Kernel.measurable _),
    Measure.dirac_bind (Kernel.measurable _)]
  linarith [κ.tvDist_pow_apply_div_two_le_tvBetweenStarts_of_isFiniteKernel (t := r) x y]

/-- If `|G| ≤ 1`, the means of `G (u, ·)` of the path from time `r` on, for the chain started at
the various states, lie within `κ.tvBetweenStarts r` of a number `c u` in `[-1, 1]`, which can be
chosen measurably in `u`. -/
private theorem exists_measurable_center [Countable α] [Nonempty α] (r : ℕ) {T : Type*}
    [MeasurableSpace T] {G : T × (ℕ → α) → ℝ} (hG : Measurable G) (hG1 : ∀ p, |G p| ≤ 1) :
    ∃ c : T → ℝ, Measurable c ∧ (∀ u, |c u| ≤ 1) ∧ ∀ u x,
      |(∫ y, G (u, (shift α)^[r] y) ∂κ.markovChainKernel x) - c u| ≤ κ.tvBetweenStarts r := by
  set H : α → T → ℝ := fun x u ↦ ∫ y, G (u, (shift α)^[r] y) ∂κ.markovChainKernel x
  have hGm (u : T) : Measurable fun y ↦ G (u, y) := hG.comp measurable_prodMk_left
  have hH (x : α) : Measurable (H x) :=
    (StronglyMeasurable.integral_prod_right' (ν := κ.markovChainKernel x)
      (f := fun p : T × (ℕ → α) ↦ G (p.1, (shift α)^[r] p.2))
      (hG.comp (measurable_fst.prodMk ((measurable_shift_iterate r).comp
        measurable_snd))).stronglyMeasurable).measurable
  have hH1 (x : α) (u : T) : |H x u| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := κ.markovChainKernel x) (C := 1)
      (f := fun y ↦ G (u, (shift α)^[r] y)) (.of_forall fun y ↦ hG1 (u, (shift α)^[r] y))
    rwa [probReal_univ, mul_one] at h
  have hosc (u : T) (x y : α) : H x u ≤ H y u + 2 * κ.tvBetweenStarts r := by
    have h := norm_integral_sub_integral_le_mul_tvDist (C := 1) (f := fun y ↦ G (u, y))
      (μ := (κ.markovChainKernel x).map (shift α)^[r])
      (ν := (κ.markovChainKernel y).map (shift α)^[r])
      (hGm u).aestronglyMeasurable (hGm u).aestronglyMeasurable
      (.of_forall fun y ↦ hG1 (u, y)) (.of_forall fun y ↦ hG1 (u, y))
    rw [integral_map (measurable_shift_iterate r).aemeasurable (hGm u).aestronglyMeasurable,
      integral_map (measurable_shift_iterate r).aemeasurable (hGm u).aestronglyMeasurable,
      one_mul] at h
    linarith [(abs_le.1 h).2, tvDist_map_shift_iterate_le κ r x y]
  have hba (u : T) : BddAbove (Set.range fun x ↦ H x u) :=
    ⟨1, Set.forall_mem_range.2 fun x ↦ (abs_le.1 (hH1 x u)).2⟩
  have hbb (u : T) : BddBelow (Set.range fun x ↦ H x u) :=
    ⟨-1, Set.forall_mem_range.2 fun x ↦ (abs_le.1 (hH1 x u)).1⟩
  have x₀ : α := Classical.arbitrary α
  -- the midpoint of the range of the means
  refine ⟨fun u ↦ ((⨆ x, H x u) + ⨅ x, H x u) / 2,
    ((Measurable.iSup hH).add (Measurable.iInf hH)).div_const 2, fun u ↦ ?_, fun u x ↦ ?_⟩
  · have h1 : ⨆ x, H x u ≤ 1 := ciSup_le fun x ↦ (abs_le.1 (hH1 x u)).2
    have h2 : -1 ≤ ⨅ x, H x u := le_ciInf fun x ↦ (abs_le.1 (hH1 x u)).1
    have h3 := (ciInf_le (hbb u) x₀).trans (le_ciSup (hba u) x₀)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 := le_ciSup (hba u) x
    have h2 := ciInf_le (hbb u) x
    have h3 : ⨆ x, H x u ≤ (⨅ x, H x u) + 2 * κ.tvBetweenStarts r :=
      ciSup_le fun x ↦ sub_le_iff_le_add.1 (le_ciInf fun y ↦ sub_le_iff_le_add.2 (hosc u x y))
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The Markov property at time `n` for the mean of `Z g`, where `Z` is a function of the history up
to time `n` and `g = G (U, X (n + r), …)` depends on an observation `U` of that history and on the
path from time `n + r` on: the path is averaged out from the state at time `n`. -/
private theorem integrable_and_integral_mul_eq [IsFiniteMeasure ν] (n r : ℕ) {T : Type*}
    [MeasurableSpace T] {U : (ℕ → α) → T} (hU : Measurable[Filtration.piLE n] U)
    {G : T × (ℕ → α) → ℝ} (hG : Measurable G) (hG1 : ∀ p, |G p| ≤ 1) {Z : (ℕ → α) → ℝ}
    (hZ : Measurable[Filtration.piLE n] Z) (hZi : Integrable Z (markovChainLaw ν κ)) :
    Integrable (fun ω ↦ Z ω * ∫ y, G (U ω, (shift α)^[r] y) ∂κ.markovChainKernel (ω n))
        (markovChainLaw ν κ) ∧
      ∫ ω, Z ω * G (U ω, (shift α)^[n + r] ω) ∂markovChainLaw ν κ =
        ∫ ω, Z ω * ∫ y, G (U ω, (shift α)^[r] y) ∂κ.markovChainKernel (ω n)
          ∂markovChainLaw ν κ := by
  set P := markovChainLaw ν κ
  have hU' : Measurable U := hU.mono (Filtration.piLE.le n) le_rfl
  -- the history enters through `W = (U, X n, Z)`
  set W : (ℕ → α) → T × α × ℝ := fun ω ↦ (U ω, ω n, Z ω)
  have hW : Measurable[Filtration.piLE n] W := hU.prodMk ((Filtration.adapted_piLE n).prodMk hZ)
  have hW' : Measurable W := hW.mono (Filtration.piLE.le n) le_rfl
  set F : (T × α × ℝ) × (ℕ → α) → ℝ := fun p ↦ p.1.2.2 * G (p.1.1, (shift α)^[r] p.2)
  have hF : Measurable F := by
    have := measurable_shift_iterate (α := α) r
    fun_prop
  have hpair : Measurable fun ω ↦ (W ω, (shift α)^[n] ω) :=
    hW'.prodMk (measurable_shift_iterate n)
  have hjoint : P.map (fun ω ↦ (W ω, (shift α)^[n] ω)) = (P.map W) ⊗ₘ
      κ.markovChainKernel.comap (fun p : T × α × ℝ ↦ p.2.1) (by fun_prop) :=
    map_prodMk_shift_iterate_eq_compProd ν κ n hW (by fun_prop) fun ω ↦ rfl
  have hFi : Integrable F (P.map fun ω ↦ (W ω, (shift α)^[n] ω)) :=
    (integrable_map_measure hF.aestronglyMeasurable hpair.aemeasurable).2 <|
      hZi.mul_bdd (c := 1) (hG.comp (hU'.prodMk ((measurable_shift_iterate r).comp
        (measurable_shift_iterate n)))).aestronglyMeasurable (.of_forall fun ω ↦ hG1 _)
  rw [hjoint] at hFi
  have hI : Integrable (fun w ↦ ∫ y, F (w, y) ∂κ.markovChainKernel w.2.1) (P.map W) :=
    hFi.integral_compProd
  constructor
  · have h := (integrable_map_measure hI.aestronglyMeasurable hW'.aemeasurable).1 hI
    simpa only [F, W, Function.comp_def, integral_const_mul] using h
  · calc _ = ∫ ω, F (W ω, (shift α)^[n] ω) ∂P := by
          simp only [F, W, ← Function.iterate_add_apply, Nat.add_comm r n]
      _ = _ := by
        rw [← integral_map hpair.aemeasurable hF.aestronglyMeasurable, hjoint,
          Measure.integral_compProd hFi]
        simp only [Kernel.comap_apply]
        rw [integral_map hW'.aemeasurable hI.aestronglyMeasurable]
        simp only [F, W, integral_const_mul]

/-- The dual form of the bound: the mean of `Z g`, for `Z` a function of the history up to time `n`
and `g`, with values in `[-1, 1]`, a function of an observation `U` of that history and of the path
from time `n + r` on. -/
private theorem integral_mul_le [Countable α] [IsProbabilityMeasure ν] (n r : ℕ) {T : Type*}
    [MeasurableSpace T] {U : (ℕ → α) → T} (hU : Measurable[Filtration.piLE n] U)
    {G : T × (ℕ → α) → ℝ} (hG : Measurable G) (hG1 : ∀ p, |G p| ≤ 1) {Z : (ℕ → α) → ℝ}
    (hZ : Measurable[Filtration.piLE n] Z) (hZi : Integrable Z (markovChainLaw ν κ)) :
    ∫ ω, Z ω * G (U ω, (shift α)^[n + r] ω) ∂markovChainLaw ν κ ≤
      ∫ ω, |(markovChainLaw ν κ)[Z | MeasurableSpace.comap U inferInstance] ω|
          ∂markovChainLaw ν κ +
        κ.tvBetweenStarts r * ∫ ω, |Z ω| ∂markovChainLaw ν κ := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure ν
  obtain ⟨hHi, hswap⟩ := integrable_and_integral_mul_eq ν κ n r hU hG hG1 hZ hZi
  set P := markovChainLaw ν κ
  have hU' : Measurable U := hU.mono (Filtration.piLE.le n) le_rfl
  obtain ⟨c, hc, hc1, hcH⟩ := exists_measurable_center κ r hG hG1
  have hcZ : Integrable (Z • fun ω ↦ c (U ω)) P :=
    hZi.mul_bdd (c := 1) (hc.comp hU').aestronglyMeasurable (.of_forall fun ω ↦ hc1 _)
  have hR : Integrable (fun ω ↦ κ.tvBetweenStarts r * |Z ω|) P := hZi.abs.const_mul _
  -- pairing with the function `c (U)` does not distinguish `Z` from `E[Z | U]`
  have hpull := MeasureTheory.integral_condExp_smul hU'.comap_le hZi
    (hc.comp (comap_measurable U)).stronglyMeasurable.aestronglyMeasurable hcZ
  rw [hswap, ← integral_const_mul]
  calc _ ≤ ∫ ω, ((Z • fun ω ↦ c (U ω)) ω + κ.tvBetweenStarts r * |Z ω|) ∂P := by
        refine integral_mono hHi (hcZ.add hR) fun ω ↦ ?_
        have h := (le_abs_self _).trans ((abs_mul (Z ω) _).le.trans
          (mul_le_mul_of_nonneg_left (hcH (U ω) (ω n)) (abs_nonneg _)))
        simp only [Pi.smul_apply', smul_eq_mul]
        linarith
    _ = ∫ ω, P[Z | MeasurableSpace.comap U inferInstance] ω • c (U ω) ∂P +
          ∫ ω, κ.tvBetweenStarts r * |Z ω| ∂P := by
        rw [integral_add hcZ hR]
        exact congrArg (· + _) hpull.symm
    _ ≤ _ := by
        refine add_le_add_left (integral_mono (integrable_condExp.mul_bdd (c := 1)
          (hc.comp hU').aestronglyMeasurable (.of_forall fun ω ↦ hc1 _))
          integrable_condExp.abs fun ω ↦ ?_) _
        refine (le_abs_self _).trans ?_
        exact (abs_mul _ _).le.trans (mul_le_of_le_one_right (abs_nonneg _) (hc1 (U ω)))

/-- Conditioning on an observation `U` of the history up to time `n` and on the path from time
`n + r` on, for a measurable function `Z` of that history. -/
private theorem integral_abs_condExp_le_of_measurable [Countable α] [IsProbabilityMeasure ν]
    (n r : ℕ) {T : Type*} [mT : MeasurableSpace T] {U : (ℕ → α) → T}
    (hU : Measurable[Filtration.piLE n] U) {Z : (ℕ → α) → ℝ}
    (hZ : Measurable[Filtration.piLE n] Z) (hZi : Integrable Z (markovChainLaw ν κ)) :
    ∫ ω, |(markovChainLaw ν κ)[Z | mT.comap U ⊔
        MeasurableSpace.comap (shift α)^[n + r] MeasurableSpace.pi] ω| ∂markovChainLaw ν κ ≤
      ∫ ω, |(markovChainLaw ν κ)[Z | mT.comap U] ω| ∂markovChainLaw ν κ +
        κ.tvBetweenStarts r * ∫ ω, |Z ω| ∂markovChainLaw ν κ := by
  have hpair : Measurable fun ω ↦ (U ω, (shift α)^[n + r] ω) :=
    (hU.mono (Filtration.piLE.le n) le_rfl).prodMk (measurable_shift_iterate _)
  have hcomap := MeasurableSpace.comap_prodMk (mβ := mT) (mγ := MeasurableSpace.pi) U
    (shift α)^[n + r]
  rw [← hcomap]
  set P := markovChainLaw ν κ
  -- the conditional expectation is a function `D'` of `U` and of the path from time `n + r` on,
  -- and `G` is its sign
  obtain ⟨D', hD', hDD'⟩ := (stronglyMeasurable_condExp (μ := P) (f := Z)
    (m := MeasurableSpace.comap (fun ω ↦ (U ω, (shift α)^[n + r] ω))
      (mT.prod MeasurableSpace.pi))).measurable.exists_eq_measurable_comp
  set G : T × (ℕ → α) → ℝ := fun p ↦ if 0 ≤ D' p then 1 else -1
  have hG : Measurable G :=
    Measurable.ite (measurableSet_le measurable_const hD') measurable_const measurable_const
  have hG1 (p) : |G p| ≤ 1 := by
    by_cases h : 0 ≤ D' p <;> simp [G, h]
  have hDG (p) : |D' p| = D' p • G p := by
    by_cases h0 : 0 ≤ D' p
    · simp [G, h0, abs_of_nonneg h0]
    · simp [G, h0, abs_of_neg (not_le.1 h0)]
  refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans_le <|
    (MeasureTheory.integral_condExp_smul hpair.comap_le hZi
      (hG.comp (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable
      (hZi.mul_bdd (c := 1) (hG.comp hpair).aestronglyMeasurable (.of_forall fun ω ↦
        hG1 _))).trans_le (integral_mul_le ν κ n r hU hG hG1 hZ hZi)
  have h := congrFun hDD' ω
  exact (congrArg abs h).trans ((hDG _).trans (congrArg (· • G (U ω, (shift α)^[n + r] ω)) h.symm))

/-- **Conditioning on the past and on the distant future.** Let `X` be a homogeneous Markov chain
on a countable state space, let `Z` be an integrable function of the history `X 0, …, X n`, and let
`𝓕` be a σ-algebra of events of that history. Conditioning `Z` on `𝓕` together with the path from
time `n + r` on, or on any smaller σ-algebra `𝓖`, gives

`E |E[Z | 𝓖]| ≤ E |E[Z | 𝓕]| + κ.tvBetweenStarts r * E |Z|`.

So if `E[Z] = 0` and the chain mixes, the distant future adds little to what `𝓕` says about
`Z`. For `𝓕 = ⊥` the first term is `|E[Z]|`. -/
theorem _root_.MeasureTheory.Measure.integral_abs_condExp_markovChainLaw_le [Countable α]
    [IsProbabilityMeasure ν] {n r : ℕ} {𝓕 𝓖 : MeasurableSpace (ℕ → α)}
    (h𝓕 : 𝓕 ≤ Filtration.piLE n)
    (h𝓖 : 𝓖 ≤ 𝓕 ⊔ MeasurableSpace.comap (shift α)^[n + r] MeasurableSpace.pi) {Z : (ℕ → α) → ℝ}
    (hZ : AEStronglyMeasurable[Filtration.piLE n] Z (markovChainLaw ν κ))
    (hZi : Integrable Z (markovChainLaw ν κ)) :
    ∫ ω, |(markovChainLaw ν κ)[Z | 𝓖] ω| ∂markovChainLaw ν κ ≤
      ∫ ω, |(markovChainLaw ν κ)[Z | 𝓕] ω| ∂markovChainLaw ν κ +
        κ.tvBetweenStarts r * ∫ ω, |Z ω| ∂markovChainLaw ν κ := by
  set P := markovChainLaw ν κ
  set 𝓗 := 𝓕 ⊔ MeasurableSpace.comap (shift α)^[n + r] MeasurableSpace.pi
  have h𝓗 : 𝓗 ≤ MeasurableSpace.pi :=
    sup_le (h𝓕.trans (Filtration.piLE.le n)) (measurable_shift_iterate (n + r)).comap_le
  refine (MeasureTheory.integral_norm_condExp_mono h𝓖 h𝓗 Z).trans ?_
  -- replace `Z` by a measurable version
  obtain ⟨Z', hZ', hZZ'⟩ := hZ
  have hZ'i : Integrable Z' P := hZi.congr hZZ'
  rw [integral_congr_ae ((condExp_congr_ae hZZ').mono fun ω h ↦ congrArg norm h),
    integral_congr_ae ((condExp_congr_ae (m := 𝓕) hZZ').mono fun ω h ↦ congrArg abs h),
    integral_congr_ae (hZZ'.mono fun ω h ↦ congrArg abs h)]
  simpa only [MeasurableSpace.comap_id, Real.norm_eq_abs] using!
    integral_abs_condExp_le_of_measurable ν κ n r (mT := 𝓕) (U := id)
      (measurable_id'' h𝓕) hZ'.measurable hZ'i

end TauCeti.Probability
