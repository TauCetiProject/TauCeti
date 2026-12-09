/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.L1Operator
import TauCeti.Probability.Martingale.Convergence

/-!
# Dyadic martingales of vector measures and the Radon–Nikodým property

Let `m` be a vector measure on the unit interval `I` with values in a Banach space `X`. Its
*dyadic martingale* `m.dyadicMartingale` takes at step `N` the value `m D / |D|` on each atom `D` of
the dyadic filtration `TauCeti.unitInterval.dyadicFiltration N`. It is a martingale for that
filtration (`MeasureTheory.VectorMeasure.martingale_dyadicMartingale`), its integral over every set
of step `N` is the mass `m` gives that set, and it is bounded by `C` when the variation of `m` is at
most `C` times Lebesgue measure. When `m` has an integrable density `g`, the dyadic martingale is
the sequence of dyadic conditional expectations of `g`.

The dyadic martingale detects densities: `m` has an integrable density exactly when its dyadic
martingale converges in `L¹`, and then the limit is the density
(`MeasureTheory.VectorMeasure.exists_eq_withDensityᵥ_iff_exists_tendsto_eLpNorm_dyadicMartingale`).
Indeed an `L¹` limit `g` has the same integral as the martingale over each set measurable at some
step, and these sets form a π-system generating the σ-algebra of `I`.

Applied to the vector measures `s ↦ T 𝟙_s` of bounded operators `T : L¹(I) → X`, which are
dominated by `‖T‖` times Lebesgue measure, this gives the martingale criterion for the
Radon–Nikodým property: if every uniformly bounded `X`-valued martingale on the dyadic filtration
converges in measure, then `X` has the Radon–Nikodým property
(`TauCeti.hasRNP_of_forall_tendstoInMeasure`). A bounded sequence converging in measure converges
in `L¹`, so every such `T` is represented by the limit of its dyadic martingale, and
representability of all bounded operators on `L¹(I)` characterizes the Radon–Nikodým property
(`TauCeti.hasRNPWith_iff_forall_exists_apply_eq_integral_smul`). Since almost everywhere convergence
and convergence in `Lᵖ` for any `p ≠ 0` both imply convergence in measure, either of them also
suffices (`TauCeti.hasRNP_of_forall_ae_tendsto`, `TauCeti.hasRNP_of_forall_tendsto_eLpNorm`).

## Main declarations

* `MeasureTheory.VectorMeasure.dyadicMartingale`: the dyadic martingale of a vector measure on `I`.
* `MeasureTheory.VectorMeasure.martingale_dyadicMartingale`: it is a martingale.
* `MeasureTheory.VectorMeasure.setIntegral_dyadicMartingale`: its integral over a set of step `N`
  is the value of `m` there.
* `MeasureTheory.VectorMeasure.norm_dyadicMartingale_le`: it is bounded by `C` when
  `m.variation ≤ C • volume`.
* `MeasureTheory.VectorMeasure.dyadicMartingale_withDensityᵥ_ae_eq_condExp`: for a measure with
  integrable density `g`, it is the sequence of dyadic conditional expectations of `g`.
* `MeasureTheory.VectorMeasure.exists_eq_withDensityᵥ_iff_exists_tendsto_eLpNorm_dyadicMartingale`:
  `m` has an integrable density exactly when its dyadic martingale converges in `L¹`.
* `TauCeti.hasRNP_of_forall_tendstoInMeasure`, `TauCeti.hasRNP_of_forall_ae_tendsto` and
  `TauCeti.hasRNP_of_forall_tendsto_eLpNorm`: convergence of all uniformly bounded dyadic
  martingales in measure, almost everywhere, or in `Lᵖ` gives the Radon–Nikodým property.

## References

* S. D. Chatterji, *Martingale convergence and the Radon–Nikodym theorem in Banach spaces*,
  Math. Scand. 22 (1968), 21–41, Theorem 6.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter V, §2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 3.3.16.
-/

public section

noncomputable section

open Filter Function TauCeti.unitInterval
open scoped ENNReal NNReal Topology unitInterval

namespace MeasureTheory.VectorMeasure

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The **dyadic martingale** of a vector measure `m` on the unit interval: at step `N` and at a
point `x` it is the average `m D / |D|` of `m` over the atom `D` of
`TauCeti.unitInterval.dyadicFiltration N` containing `x`. -/
def dyadicMartingale (m : VectorMeasure I X) (N : ℕ) (x : I) : X :=
  (volume.real (dyadicCell (dyadicAtom N x)))⁻¹ • m (dyadicCell (dyadicAtom N x))

variable (m : VectorMeasure I X)

theorem dyadicMartingale_apply (N : ℕ) (x : I) :
    m.dyadicMartingale N x =
      (volume.real (dyadicCell (dyadicAtom N x)))⁻¹ • m (dyadicCell (dyadicAtom N x)) :=
  (rfl)

/-- Each step of the dyadic martingale is a function of the atom of that step. -/
private theorem dyadicMartingale_eq_comp (N : ℕ) :
    m.dyadicMartingale N =
      fun x => (fun n => (volume.real (dyadicCell n))⁻¹ • m (dyadicCell n)) (dyadicAtom N x) :=
  funext (m.dyadicMartingale_apply N)

/-- The dyadic martingale is adapted to the dyadic filtration. -/
theorem stronglyAdapted_dyadicMartingale :
    StronglyAdapted dyadicFiltration m.dyadicMartingale := fun N => by
  rw [m.dyadicMartingale_eq_comp N]
  exact stronglyMeasurable_comp_dyadicAtom N fun n =>
    (volume.real (dyadicCell n))⁻¹ • m (dyadicCell n)

/-- Each step of the dyadic martingale is integrable: it takes only finitely many values. -/
theorem integrable_dyadicMartingale (N : ℕ) : Integrable (m.dyadicMartingale N) := by
  rw [m.dyadicMartingale_eq_comp N]
  exact integrable_comp_dyadicAtom N fun n => (volume.real (dyadicCell n))⁻¹ • m (dyadicCell n)

/-- On a fibre of the atom map, the dyadic martingale integrates to the mass of the fibre. -/
private theorem setIntegral_preimage_dyadicAtom_singleton [CompleteSpace X] (N n : ℕ) :
    ∫ x in dyadicAtom N ⁻¹' {n}, m.dyadicMartingale N x = m (dyadicAtom N ⁻¹' {n}) := by
  rcases preimage_dyadicAtom_singleton_eq_empty_or N n with h | h
  · simp [h]
  rw [MeasureTheory.setIntegral_congr_fun (measurable_dyadicAtom N (measurableSet_singleton n))
      fun x hx => by
        rw [dyadicMartingale_apply, Set.mem_singleton_iff.1 (Set.mem_preimage.1 hx)],
    MeasureTheory.setIntegral_const, h, smul_smul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dyadicCell_zero]
  · rw [mul_inv_cancel₀ (by rw [volume_real_dyadicCell hn]; positivity), one_smul]

/-- The integral of the dyadic martingale at step `N` over a set measurable at step `N` is the
mass `m` gives that set. -/
theorem setIntegral_dyadicMartingale [CompleteSpace X] {N : ℕ} {s : Set I}
    (hs : MeasurableSet[dyadicFiltration N] s) : ∫ x in s, m.dyadicMartingale N x = m s := by
  rw [dyadicFiltration_eq_comap_dyadicAtom] at hs
  obtain ⟨B, -, rfl⟩ := hs
  -- Cut `dyadicAtom N ⁻¹' B` into the fibres of `dyadicAtom N` over the points of `B`.
  set t : ℕ → Set I := fun n => dyadicAtom N ⁻¹' (B ∩ {n})
  have ht (n : ℕ) : MeasurableSet (t n) := measurable_dyadicAtom N (MeasurableSet.of_discrete)
  have hd : Pairwise (Disjoint on t) := fun i j hij =>
    ((Set.disjoint_singleton.2 hij).mono Set.inter_subset_right Set.inter_subset_right).preimage _
  have hU : ⋃ n, t n = dyadicAtom N ⁻¹' B := by
    ext x
    simp [t]
  have hfib (n : ℕ) : ∫ x in t n, m.dyadicMartingale N x = m (t n) := by
    by_cases hn : n ∈ B
    · have htn : t n = dyadicAtom N ⁻¹' {n} := by
        simp only [t, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hn)]
      rw [htn]
      exact m.setIntegral_preimage_dyadicAtom_singleton N n
    · have htn : t n = ∅ := by
        simp only [t, Set.inter_singleton_eq_empty.2 hn, Set.preimage_empty]
      simp [htn]
  rw [← hU]
  refine (MeasureTheory.hasSum_integral_iUnion ht hd
    (m.integrable_dyadicMartingale N).integrableOn).unique ?_
  simpa only [hfib] using m.hasSum_of_disjoint_iUnion ht hd

/-- The dyadic martingale of a vector measure is a martingale for the dyadic filtration. -/
theorem martingale_dyadicMartingale [CompleteSpace X] :
    Martingale m.dyadicMartingale dyadicFiltration volume :=
  martingale_of_setIntegral_eq_succ m.stronglyAdapted_dyadicMartingale
    m.integrable_dyadicMartingale fun N s hs => by
      rw [m.setIntegral_dyadicMartingale hs,
        m.setIntegral_dyadicMartingale (dyadicFiltration.mono N.le_succ s hs)]

/-- If the variation of `m` is at most `C` times Lebesgue measure, then the dyadic martingale of
`m` is bounded by `C`. -/
theorem norm_dyadicMartingale_le {C : ℝ≥0} (hm : m.variation ≤ C • volume) (N : ℕ) (x : I) :
    ‖m.dyadicMartingale N x‖ ≤ C := by
  have hN : 0 < dyadicAtom N x := Nat.pos_of_ne_zero fun h => by
    have hx := mem_dyadicCell_dyadicAtom N x
    rw [h, dyadicCell_zero] at hx
    exact hx
  have hpos : 0 < volume.real (dyadicCell (dyadicAtom N x)) := by
    rw [volume_real_dyadicCell hN]
    positivity
  rw [dyadicMartingale_apply]
  generalize dyadicCell (dyadicAtom N x) = D at hpos ⊢
  -- Bound the mass of the atom by its variation, which is at most `C |D|`.
  have hmD : ‖m D‖ₑ ≤ C * volume D := by
    have h := (m.eNorm_measure_le_variation D).trans (hm D)
    rwa [smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  have hmD' : ‖m D‖ ≤ C * volume.real D := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) hmD
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def] at h
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_comm]
  exact hmD'

/-- For a vector measure with integrable density `g`, the dyadic martingale at step `N` is the
average of `g` over the atom of step `N` containing the point. -/
theorem dyadicMartingale_withDensityᵥ {g : I → X} (hg : Integrable g) (N : ℕ) (x : I) :
    (volume.withDensityᵥ g).dyadicMartingale N x = ⨍ y in dyadicCell (dyadicAtom N x), g y := by
  rw [dyadicMartingale_apply, withDensityᵥ_apply hg (measurableSet_dyadicCell _), setAverage_eq]

/-- For a vector measure with integrable density `g`, the dyadic martingale is the sequence of
conditional expectations of `g` with respect to the dyadic filtration. -/
theorem dyadicMartingale_withDensityᵥ_ae_eq_condExp [CompleteSpace X] {g : I → X}
    (hg : Integrable g) (N : ℕ) :
    (volume.withDensityᵥ g).dyadicMartingale N =ᵐ[volume] volume[g | dyadicFiltration N] :=
  (condExp_dyadicFiltration_ae_eq N hg).trans
    (ae_of_all _ fun x => (dyadicMartingale_withDensityᵥ hg N x).symm) |>.symm

/-- If the dyadic martingale of `m` converges in `L¹` to `g`, then `g` is integrable and is a
density of `m`. -/
theorem integrable_and_eq_withDensityᵥ_of_tendsto_eLpNorm_dyadicMartingale [CompleteSpace X]
    {g : I → X} (h : Tendsto (fun N => eLpNorm (m.dyadicMartingale N - g) 1 volume) atTop (𝓝 0)) :
    Integrable g ∧ m = volume.withDensityᵥ g := by
  -- `g` is integrable, as a step of the martingale minus an integrable difference.
  obtain ⟨N, hN⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
  have hg : Integrable g := by
    have hdiff : Integrable (m.dyadicMartingale N - g) :=
      memLp_one_iff_integrable.1 (hN.trans ENNReal.one_lt_top)
    simpa using (m.integrable_dyadicMartingale N).sub hdiff
  refine ⟨hg, ?_⟩
  -- The two vector measures agree on every set measurable at some step.
  have hset (K : ℕ) (s : Set I) (hs : MeasurableSet[dyadicFiltration K] s) :
      m s = volume.withDensityᵥ g s := by
    rw [withDensityᵥ_apply hg (dyadicFiltration.le K s hs)]
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (MeasureTheory.tendsto_setIntegral_of_L1' g
        (Eventually.of_forall m.integrable_dyadicMartingale) h s)
    filter_upwards [eventually_ge_atTop K] with N hKN
    exact (m.setIntegral_dyadicMartingale (dyadicFiltration.mono hKN s hs)).symm
  -- These sets form a π-system generating the σ-algebra of the unit interval.
  refine ext_of_generateFrom (⋃ K, {s | MeasurableSet[dyadicFiltration K] s}) ?_ ?_ ?_
    (hset 0 _ MeasurableSet.univ)
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rintro s ⟨K, hs⟩
    exact hset K s hs
  · exact iSup_dyadicFiltration.symm.trans
      (MeasurableSpace.generateFrom_iUnion_measurableSet _).symm
  · exact isPiSystem_iUnion_of_monotone _
      (fun K => @MeasurableSpace.isPiSystem_measurableSet _ (dyadicFiltration K))
      fun i j hij s hs => dyadicFiltration.mono hij s hs

/-- If the variation of `m` is at most `C` times Lebesgue measure and the dyadic martingale of `m`
converges in measure to `g`, then `g` is integrable and is a density of `m`. -/
theorem integrable_and_eq_withDensityᵥ_of_tendstoInMeasure_dyadicMartingale [CompleteSpace X]
    {C : ℝ≥0} (hm : m.variation ≤ C • volume) {g : I → X}
    (h : TendstoInMeasure volume m.dyadicMartingale atTop g) :
    Integrable g ∧ m = volume.withDensityᵥ g := by
  -- The dyadic martingale is bounded by `C`, hence uniformly integrable, so it also converges to
  -- `g` in `L¹`.
  have hmeas (n : ℕ) : AEStronglyMeasurable (m.dyadicMartingale n) volume :=
    (m.integrable_dyadicMartingale n).aestronglyMeasurable
  have hunif : UnifIntegrable m.dyadicMartingale 1 volume := by
    refine unifIntegrable_of le_rfl ENNReal.one_ne_top hmeas fun ε _ => ⟨C + 1, fun n => ?_⟩
    have hempty : {x | C + 1 ≤ ‖m.dyadicMartingale n x‖₊} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => by
        have hx' : (C : ℝ) + 1 ≤ ‖m.dyadicMartingale n x‖ := by exact_mod_cast hx
        linarith [m.norm_dyadicMartingale_le hm n x]
    simp [hempty]
  have hbdd : ⨆ n, eLpNorm (m.dyadicMartingale n) 1 volume < ∞ :=
    (iSup_le fun n => eLpNorm_le_of_ae_bound (hmeas n)
      (ae_of_all _ (m.norm_dyadicMartingale_le hm n))).trans_lt (by simp)
  have hg : Integrable g := UniformIntegrable.integrable_of_tendstoInMeasure ⟨hunif, hbdd⟩ h
  exact m.integrable_and_eq_withDensityᵥ_of_tendsto_eLpNorm_dyadicMartingale
    (tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hmeas
      (memLp_one_iff_integrable.2 hg) hunif h)

/-- **Densities of vector measures on the unit interval.** A vector measure `m` on `I` has an
integrable density if and only if its dyadic martingale converges in `L¹`; the limit is then a
density of `m` (`integrable_and_eq_withDensityᵥ_of_tendsto_eLpNorm_dyadicMartingale`). -/
theorem exists_eq_withDensityᵥ_iff_exists_tendsto_eLpNorm_dyadicMartingale [CompleteSpace X] :
    (∃ g : I → X, Integrable g ∧ m = volume.withDensityᵥ g) ↔
      ∃ g : I → X, Tendsto (fun N => eLpNorm (m.dyadicMartingale N - g) 1 volume) atTop (𝓝 0) := by
  refine ⟨fun ⟨g, hg, hm⟩ => ⟨g, ?_⟩, fun ⟨g, h⟩ =>
    ⟨g, m.integrable_and_eq_withDensityᵥ_of_tendsto_eLpNorm_dyadicMartingale h⟩⟩
  subst hm
  -- The dyadic conditional expectations of `g` converge to `g` by Lévy's upward theorem.
  have hlim : volume[g | ⨆ N, dyadicFiltration N] =ᵐ[volume] g := by
    rw [iSup_dyadicFiltration]
    exact condExp_of_aestronglyMeasurable' le_rfl hg.aestronglyMeasurable hg
  refine ((memLp_one_iff_integrable.2 hg).tendsto_eLpNorm_condExp (ℱ := dyadicFiltration)
    ENNReal.one_ne_top).congr fun N => eLpNorm_congr_ae ?_
  filter_upwards [dyadicMartingale_withDensityᵥ_ae_eq_condExp hg N, hlim] with x h1 h2
  simp [h1, h2]

end MeasureTheory.VectorMeasure

namespace TauCeti

open MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **The martingale criterion for the Radon–Nikodým property.** If every uniformly bounded
`X`-valued martingale on the dyadic filtration of the unit interval converges in measure, then `X`
has the Radon–Nikodým property. -/
theorem hasRNP_of_forall_tendstoInMeasure
    (h : ∀ f : ℕ → I → X, Martingale f dyadicFiltration volume → (∃ C : ℝ, ∀ n x, ‖f n x‖ ≤ C) →
      ∃ g : I → X, TendstoInMeasure volume f atTop g) :
    HasRNP X := by
  rw [hasRNP_iff_volume_unitInterval, hasRNPWith_iff_forall_exists_apply_eq_integral_smul ℝ]
  intro T
  obtain ⟨g, hfg⟩ := h T.toVectorMeasure.dyadicMartingale
    T.toVectorMeasure.martingale_dyadicMartingale
    ⟨‖T‖₊, T.toVectorMeasure.norm_dyadicMartingale_le T.variation_toVectorMeasure_le⟩
  obtain ⟨hg, hTg⟩ :=
    T.toVectorMeasure.integrable_and_eq_withDensityᵥ_of_tendstoInMeasure_dyadicMartingale
      T.variation_toVectorMeasure_le hfg
  exact ⟨g, memLp_top_of_bound_eNorm hg.aestronglyMeasurable ‖T‖₊
      (T.ae_eNorm_le_of_toVectorMeasure_eq_withDensityᵥ hg hTg),
    (T.toVectorMeasure_eq_withDensityᵥ_iff hg).1 hTg⟩

/-- **The martingale criterion for the Radon–Nikodým property, almost everywhere form.** If every
uniformly bounded `X`-valued martingale on the dyadic filtration of the unit interval converges
almost everywhere, then `X` has the Radon–Nikodým property. -/
theorem hasRNP_of_forall_ae_tendsto
    (h : ∀ f : ℕ → I → X, Martingale f dyadicFiltration volume → (∃ C : ℝ, ∀ n x, ‖f n x‖ ≤ C) →
      ∃ g : I → X, ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    HasRNP X :=
  hasRNP_of_forall_tendstoInMeasure fun f hf hC =>
    let ⟨g, hg⟩ := h f hf hC
    ⟨g, tendstoInMeasure_of_tendsto_ae (fun n =>
      ((hf.stronglyAdapted n).mono (dyadicFiltration.le n)).aestronglyMeasurable) hg⟩

/-- **The martingale criterion for the Radon–Nikodým property, `Lᵖ` form.** Let `p ≠ 0`. If every
uniformly bounded `X`-valued martingale on the dyadic filtration of the unit interval converges in
`Lᵖ`, then `X` has the Radon–Nikodým property. -/
theorem hasRNP_of_forall_tendsto_eLpNorm {p : ℝ≥0∞} (hp : p ≠ 0)
    (h : ∀ f : ℕ → I → X, Martingale f dyadicFiltration volume → (∃ C : ℝ, ∀ n x, ‖f n x‖ ≤ C) →
      ∃ g : I → X, Tendsto (fun n => eLpNorm (f n - g) p volume) atTop (𝓝 0)) :
    HasRNP X :=
  hasRNP_of_forall_tendstoInMeasure fun f hf hC =>
    let ⟨g, hg⟩ := h f hf hC
    ⟨g, tendstoInMeasure_of_tendsto_eLpNorm hp hg⟩

end TauCeti
