/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Existence
import TauCeti.Algebra.Order.BigOperators.Sum.TotalVariation
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Dobrushin coefficients and site oscillations

For a family of kernels `κ` on a subshift, Dobrushin's interdependence coefficient
`dobrushinCoeff κ i j` is the largest total variation distance between the laws of the spin at `i`
under the single-site kernels `κ {i} ω` and `κ {i} ω'`, over boundary conditions `ω, ω'` that differ
only at `j`. These estimates are used in `TauCeti.Probability.Gibbs.Dobrushin.GeneralSpin`.

## Main definitions

* `TauCeti.siteOscillation h j`: the oscillation `δ_j(h)` of a function `h` at the site `j`.
* `TauCeti.dobrushinCoeff κ i j`: Dobrushin's interdependence coefficient `c_{ij}`.

## Main results

* `Specification.dobrushinCoeff_self`: the diagonal coefficient `c_{ii}` is zero for every
  specification.
* `Specification.siteOscillation_integral_kernel_singleton_le`: integrating against the
  single-site kernel at `i` moves oscillation from `i` to the other sites with weights `c_{ij}`.
* `ofReal_abs_sub_piecewise_le_sum_siteOscillation`: changing the coordinates in a finite set
  `F` changes `h` by at most `∑_{j ∈ F} δ_j(h)`.
* `ofReal_abs_sub_le_tsum_siteOscillation`: for continuous `h`, the total oscillation bounds
  `|h ω - h ω'|`.
* `IsQuasilocalFun.ofReal_abs_sub_le_tsum_siteOscillation` and
  `IsQuasilocalFun.ofReal_abs_integral_sub_integral_le_tsum_siteOscillation`: for quasilocal
  functions, total oscillation bounds differences of values and of expectations.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 6.31.
* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter, 2nd ed., 2011, Theorem 8.7.

The quasilocal oscillation estimate is adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), `MSSS/Lattice/Gibbs/Dobrushin.lean`
(`abs_sub_le_tsum_siteOscillation`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S]

section Oscillation

variable {X : Subshift Γ I S}

/-- The oscillation `δ_j(h)` of a real function `h` on a subshift at the site `j`: the largest
change `|h ω - h ω'|` over pairs of configurations that differ only at `j`. -/
def siteOscillation (h : X → ℝ) (j : I) : ℝ≥0∞ :=
  ⨆ (ω : X) (ω' : X) (_ : ∀ k, k ≠ j → ω.val k = ω'.val k), ENNReal.ofReal |h ω - h ω'|

/-- Unfolding `siteOscillation`. -/
theorem siteOscillation_def (h : X → ℝ) (j : I) :
    siteOscillation h j =
      ⨆ (ω : X) (ω' : X) (_ : ∀ k, k ≠ j → ω.val k = ω'.val k), ENNReal.ofReal |h ω - h ω'| :=
  (rfl)

/-- Changing a configuration only at `j` changes `h` by at most `δ_j(h)`. -/
theorem ofReal_abs_sub_le_siteOscillation (h : X → ℝ) {j : I} {ω ω' : X}
    (hω : ∀ k, k ≠ j → ω.val k = ω'.val k) : ENNReal.ofReal |h ω - h ω'| ≤ siteOscillation h j :=
  le_iSup₂_of_le ω ω' <| le_iSup_of_le hω le_rfl

/-- `δ_j(h) ≤ a` as soon as changing a configuration only at `j` changes `h` by at most `a`. -/
theorem siteOscillation_le {h : X → ℝ} {j : I} {a : ℝ≥0∞}
    (ha : ∀ ω ω' : X, (∀ k, k ≠ j → ω.val k = ω'.val k) → ENNReal.ofReal |h ω - h ω'| ≤ a) :
    siteOscillation h j ≤ a :=
  iSup₂_le fun ω ω' ↦ iSup_le (ha ω ω')

/-- A function bounded by `C` has oscillation at most `2 C` at every site. -/
theorem siteOscillation_le_ofReal_two_mul {X : Subshift Γ I S} {h : X → ℝ} {C : ℝ}
    (hC : ∀ ω, |h ω| ≤ C) (j : I) : siteOscillation h j ≤ ENNReal.ofReal (2 * C) :=
  siteOscillation_le fun ω ω' _ ↦ ENNReal.ofReal_le_ofReal <|
    (abs_sub _ _).trans (by linarith [hC ω, hC ω'])

/-- **Changing finitely many coordinates.** Replacing the coordinates of `ω` in a finite set `F`
by those of `ω'`, one coordinate at a time, changes `h` by at most `∑_{j ∈ F} δ_j(h)`. -/
theorem ofReal_abs_sub_piecewise_le_sum_siteOscillation [DecidableEq I]
    (h : (⊤ : Subshift Γ I S) → ℝ) (ω ω' : (⊤ : Subshift Γ I S)) (F : Finset I) :
    ENNReal.ofReal |h ω - h ⟨F.piecewise ω'.val ω.val, Subshift.mem_top _⟩| ≤
      ∑ j ∈ F, siteOscillation h j := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, add_comm]
    refine (ENNReal.ofReal_le_ofReal
      (abs_sub_le _ (h ⟨F.piecewise ω'.val ω.val, Subshift.mem_top _⟩) _)).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine add_le_add ih (ofReal_abs_sub_le_siteOscillation h fun k hk ↦ ?_)
    simp [Finset.piecewise_insert, Function.update_of_ne hk]

/-- **Oscillation bound on the full shift.** For a continuous function `h` on the full shift,
`|h ω - h ω'| ≤ ∑_j δ_j(h)` for all configurations `ω, ω'`: change the coordinates of `ω` to those
of `ω'` on larger and larger finite sets, one coordinate at a time. -/
theorem ofReal_abs_sub_le_tsum_siteOscillation {h : (⊤ : Subshift Γ I S) → ℝ} (hh : Continuous h)
    (ω ω' : (⊤ : Subshift Γ I S)) :
    ENNReal.ofReal |h ω - h ω'| ≤ ∑' j, siteOscillation h j := by
  classical
  let ωF : Finset I → (⊤ : Subshift Γ I S) := fun F ↦ ⟨F.piecewise ω'.val ω.val, Subshift.mem_top _⟩
  have hF (F : Finset I) : ENNReal.ofReal |h ω - h (ωF F)| ≤ ∑ j ∈ F, siteOscillation h j :=
    ofReal_abs_sub_piecewise_le_sum_siteOscillation h ω ω' F
  have hlim : Tendsto ωF atTop (𝓝 ω') := by
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun j ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {j}] with F hF
    simp [ωF, Finset.piecewise_eq_of_mem _ _ _ (Finset.singleton_subset_iff.1 hF)]
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.comp
    (continuous_const.sub continuous_id).abs).continuousAt.tendsto.comp
      ((hh.tendsto ω').comp hlim)) fun F ↦ (hF F).trans (sum_le_tsum F)

/-- The indicator of a cylinder event over a finite set `s` of sites has oscillation at most `1`
at the sites of `s` and `0` elsewhere. -/
theorem siteOscillation_indicator_preimage_cylinder_le (s : Finset I) (t : Set (s → S)) (j : I) :
    siteOscillation ((Subtype.val ⁻¹' cylinder s t : Set X).indicator 1) j ≤
      (s : Set I).indicator 1 j := by
  refine siteOscillation_le fun ω ω' hω ↦ ?_
  set C : Set X := Subtype.val ⁻¹' cylinder s t
  by_cases hj : j ∈ s
  · rw [Set.indicator_of_mem (s := (s : Set I)) hj, Pi.one_apply]
    by_cases hω₁ : ω ∈ C <;> by_cases hω₂ : ω' ∈ C <;> simp [hω₁, hω₂]
  · have : ω ∈ C ↔ ω' ∈ C := by
      simp only [C, mem_preimage, mem_cylinder,
        show s.restrict ω.val = s.restrict ω'.val from
          funext fun k ↦ hω k fun hk ↦ hj (hk ▸ k.property)]
    rw [Set.indicator_of_notMem (s := (s : Set I)) hj]
    by_cases hω₁ : ω ∈ C <;> simp [hω₁, ← this]

/-- The oscillations of the indicator of a cylinder event over `s` add up to at most `|s|`. -/
theorem tsum_siteOscillation_indicator_preimage_cylinder_le (s : Finset I) (t : Set (s → S)) :
    ∑' j, siteOscillation ((Subtype.val ⁻¹' cylinder s t : Set X).indicator 1) j ≤ s.card := by
  have hosc := siteOscillation_indicator_preimage_cylinder_le (X := X) s t
  rw [tsum_eq_sum (s := s) fun j hj ↦ le_antisymm ((hosc j).trans_eq
    (Set.indicator_of_notMem (s := (s : Set I)) hj _)) zero_le]
  refine (Finset.sum_le_sum fun j hj ↦ (hosc j).trans_eq
    (Set.indicator_of_mem (s := (s : Set I)) hj _)).trans_eq ?_
  simp

/-- **Oscillation bound for quasilocal functions.** For a function `h` on the full shift that is
quasilocal, `|h ω - h ω'| ≤ ∑_j δ_j(h)`: up to `ε`, `h ω'` is the value of `h` at the
configuration equal to `ω'` on a large finite set and to `ω` elsewhere. -/
theorem IsQuasilocalFun.ofReal_abs_sub_le_tsum_siteOscillation
    {h : (⊤ : Subshift Γ I S) → ℝ} (hh : IsQuasilocalFun fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩)
    (ω ω' : (⊤ : Subshift Γ I S)) :
    ENNReal.ofReal |h ω - h ω'| ≤ ∑' j, siteOscillation h j := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨Δ, hΔ⟩ := isQuasilocalFun_iff.1 hh ε hε
  set z : (⊤ : Subshift Γ I S) := ⟨Δ.piecewise ω'.val ω.val, Subshift.mem_top _⟩
  have hz : |h z - h ω'| ≤ ε := hΔ z.val ω'.val fun i hi ↦ Δ.piecewise_eq_of_mem _ _ hi
  calc ENNReal.ofReal |h ω - h ω'|
      ≤ ENNReal.ofReal |h ω - h z| + ENNReal.ofReal |h z - h ω'| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ ≤ (∑' j, siteOscillation h j) + ε := by
        refine add_le_add ((ofReal_abs_sub_piecewise_le_sum_siteOscillation h ω ω' Δ).trans
          (sum_le_tsum Δ)) ?_
        simpa using ENNReal.ofReal_le_ofReal hz

/-- **Comparison of two laws.** For probability measures `μ, ν` on the full shift and a
quasilocal function `h` almost everywhere strongly measurable for both laws,
`|∫ h dμ - ∫ h dν| ≤ ∑_j δ_j(h)`. -/
theorem IsQuasilocalFun.ofReal_abs_integral_sub_integral_le_tsum_siteOscillation
    [MeasurableSpace S] {h : (⊤ : Subshift Γ I S) → ℝ}
    (hh : IsQuasilocalFun fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩)
    (μ ν : Measure (⊤ : Subshift Γ I S)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmμ : AEStronglyMeasurable h μ) (hmν : AEStronglyMeasurable h ν) :
    ENNReal.ofReal |∫ ω, h ω ∂μ - ∫ ω, h ω ∂ν| ≤ ∑' j, siteOscillation h j := by
  set T := ∑' j, siteOscillation h j
  rcases eq_or_ne T ⊤ with hT | hT
  · simp [hT]
  have hle (ω ω' : (⊤ : Subshift Γ I S)) : h ω - h ω' ≤ T.toReal :=
    (le_abs_self _).trans <| (ENNReal.ofReal_le_iff_le_toReal hT).1 <|
      hh.ofReal_abs_sub_le_tsum_siteOscillation ω ω'
  have hb := abs_integral_sub_integral_le_mul_tvDist_div_two_of_sub_le
    (μ := μ) (ν := ν) (by simp) hmμ hmν hle
  refine (ENNReal.ofReal_le_iff_le_toReal hT).2 (hb.trans ?_)
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg tvDist_div_two_le_one

end Oscillation

variable [MeasurableSpace S]

section Coefficient

variable {X : Subshift Γ I S}

/-- **Dobrushin's interdependence coefficient** `c_{ij}` of a family of kernels `κ`: the largest
distance `sup_A |p(A) - q(A)|`, over measurable `A ⊆ S`, between the laws `p` and `q` of the spin
at `i` under the single-site kernels `κ {i} ω` and `κ {i} ω'` at `i`, over all pairs of boundary
conditions `ω, ω'` that differ only at `j`. -/
def dobrushinCoeff (κ : Finset I → X → Measure X) (i j : I) : ℝ≥0∞ :=
  ⨆ (ω : X) (ω' : X) (_ : ∀ k, k ≠ j → ω.val k = ω'.val k) (A : Set S) (_ : MeasurableSet A),
      ENNReal.ofReal |(κ {i} ω {x | x.val i ∈ A}).toReal - (κ {i} ω' {x | x.val i ∈ A}).toReal|

/-- Unfolding `dobrushinCoeff`. -/
theorem dobrushinCoeff_def (κ : Finset I → X → Measure X) (i j : I) :
    dobrushinCoeff κ i j =
      ⨆ (ω : X) (ω' : X) (_ : ∀ k, k ≠ j → ω.val k = ω'.val k) (A : Set S) (_ : MeasurableSet A),
        ENNReal.ofReal |(κ {i} ω {x | x.val i ∈ A}).toReal - (κ {i} ω' {x | x.val i ∈ A}).toReal| :=
  (rfl)

/-- The laws of the spin at `i` under the single-site kernels at two boundary conditions that
differ only at `j` are at distance at most `c_{ij}`. -/
theorem ofReal_abs_sub_le_dobrushinCoeff (κ : Finset I → X → Measure X) {i j : I} {ω ω' : X}
    (h : ∀ k, k ≠ j → ω.val k = ω'.val k) {A : Set S} (hA : MeasurableSet A) :
    ENNReal.ofReal |(κ {i} ω {x | x.val i ∈ A}).toReal - (κ {i} ω' {x | x.val i ∈ A}).toReal| ≤
      dobrushinCoeff κ i j :=
  le_iSup₂_of_le ω ω' <| le_iSup₂_of_le h A <| le_iSup_of_le hA le_rfl

/-- `c_{ij} ≤ a` if every pair of boundary conditions differing only at `j` gives spin laws
at `i` whose masses on every measurable event differ by at most `a`. -/
theorem dobrushinCoeff_le {κ : Finset I → X → Measure X} {i j : I} {a : ℝ≥0∞}
    (ha : ∀ ω ω' : X, (∀ k, k ≠ j → ω.val k = ω'.val k) → ∀ A : Set S,
      MeasurableSet A → ENNReal.ofReal |(κ {i} ω {x | x.val i ∈ A}).toReal -
        (κ {i} ω' {x | x.val i ∈ A}).toReal| ≤ a) :
    dobrushinCoeff κ i j ≤ a :=
  iSup₂_le fun ω ω' ↦ iSup₂_le fun h A ↦ iSup_le (ha ω ω' h A)

/-- For a family of probability measures, Dobrushin's coefficients are at most `1`. -/
theorem dobrushinCoeff_le_one {κ : Finset I → X → Measure X}
    (hκ : ∀ Λ ω, IsProbabilityMeasure (κ Λ ω)) (i j : I) : dobrushinCoeff κ i j ≤ 1 := by
  refine dobrushinCoeff_le fun ω ω' _ A _ ↦ ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le_of_nonneg_of_le ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)))

end Coefficient

namespace Specification

/-- The diagonal Dobrushin coefficient of any specification on a subshift is zero:
the kernel at `i` depends only on the boundary off `i`. -/
@[simp]
theorem dobrushinCoeff_self {X : Subshift Γ I S} (γ : Specification X) (i : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i i = 0 := by
  refine le_antisymm (dobrushinCoeff_le fun ω ω' h A _ ↦ ?_) bot_le
  rw [γ.kernel_eq_of_forall_notMem_eq {i} (fun k hk ↦ h k (by simpa using hk))]
  simp

/-- **Single-site laws and Dobrushin's coefficient.** If the boundary conditions `ω, ω'` differ
only at `j` and the values of a measurable function `g` of the spins differ by at most `D`, then
the means of `g` of the spin at `i` under `γ_{{i}}(· | ω)` and `γ_{{i}}(· | ω')` differ by at most
`c_{ij} D`. -/
theorem ofReal_abs_integral_sub_integral_le_dobrushinCoeff_mul {X : Subshift Γ I S}
    (γ : Specification X) {i j : I} {ω ω' : X} (hω : ∀ k, k ≠ j → ω.val k = ω'.val k)
    {g : S → ℝ} (hg : Measurable g) {D : ℝ} (hD : ∀ s t, g s - g t ≤ D) :
    ENNReal.ofReal |∫ η, g (η.val i) ∂γ.kernel {i} ω - ∫ η, g (η.val i) ∂γ.kernel {i} ω'| ≤
      dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j * ENNReal.ofReal D := by
  set c := dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (dobrushinCoeff_le_one (fun Λ ω ↦ inferInstance) i j)
  have hev : Measurable fun η : X ↦ η.val i := Subshift.measurable_val_apply i
  -- The laws `p, q` of the spin at `i` are at distance at most `c`.
  set p := (γ.kernel {i} ω).map fun η ↦ η.val i
  set q := (γ.kernel {i} ω').map fun η ↦ η.val i
  have hpq : tvDist p q / 2 ≤ c.toReal := by
    suffices tvDist p q ≤ 2 * c.toReal by linarith
    refine (tvDist_le_two_mul_iff (by simp [p, q, Measure.map_apply hev .univ])).2 fun A hA ↦ ?_
    have h := (ENNReal.ofReal_le_iff_le_toReal hc).1
      (ofReal_abs_sub_le_dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) (i := i) hω hA)
    simp only [p, q, measureReal_def, Measure.map_apply hev hA]
    -- the preimage of `A` under the spin at `i` is the event `{x | x.val i ∈ A}`
    change (γ.kernel {i} ω {x | x.val i ∈ A}).toReal ≤
      (γ.kernel {i} ω' {x | x.val i ∈ A}).toReal + c.toReal
    linarith [le_abs_self ((γ.kernel {i} ω {x | x.val i ∈ A}).toReal -
      (γ.kernel {i} ω' {x | x.val i ∈ A}).toReal)]
  have hD0 : 0 ≤ D := by simpa using hD (ω.val i) (ω.val i)
  have hb := abs_integral_sub_integral_le_mul_tvDist_div_two_of_sub_le (μ := p) (ν := q)
    (by simp [p, q, Measure.map_apply hev .univ])
    hg.aestronglyMeasurable hg.aestronglyMeasurable hD
  rw [integral_map hev.aemeasurable hg.aestronglyMeasurable,
    integral_map hev.aemeasurable hg.aestronglyMeasurable] at hb
  calc ENNReal.ofReal |∫ η, g (η.val i) ∂γ.kernel {i} ω - ∫ η, g (η.val i) ∂γ.kernel {i} ω'|
      ≤ ENNReal.ofReal (D * c.toReal) :=
        ENNReal.ofReal_le_ofReal (hb.trans (mul_le_mul_of_nonneg_left hpq hD0))
    _ = c * ENNReal.ofReal D := by
        rw [ENNReal.ofReal_mul hD0, ENNReal.ofReal_toReal hc, mul_comm]

section SingleSite

variable [Countable I] [DiscreteMeasurableSpace S]
  (γ : Specification (⊤ : Subshift Γ I S))

/-- The masses of the events `σ_i = s` under the single-site kernel at `i` add up to `1`. -/
theorem sum_kernel_singleton_apply_eq_one [Fintype S] (i : I) (ω : (⊤ : Subshift Γ I S)) :
    ∑ s : S, γ.kernel {i} ω {η | η.val i = s} = 1 := by
  classical
  have h := congrArg (· univ) (γ.kernel_singleton_eq_sum i ω)
  simpa [sum_apply, smul_apply] using h.symm

/-- The mass of the event `σ_i ∈ A`, for a finite set `A` of spins, is the sum of the masses of
the events `σ_i = s`, `s ∈ A`. -/
theorem kernel_singleton_apply_setOf_mem [Finite S] (i : I) (ω : (⊤ : Subshift Γ I S))
    (A : Finset S) :
    γ.kernel {i} ω {η | η.val i ∈ A} = ∑ s ∈ A, γ.kernel {i} ω {η | η.val i = s} := by
  classical
  have := Fintype.ofFinite S
  have h := congrArg (· {η : (⊤ : Subshift Γ I S) | η.val i ∈ A}) (γ.kernel_singleton_eq_sum i ω)
  have hm : MeasurableSet {η : (⊤ : Subshift Γ I S) | η.val i ∈ A} :=
    (A.finite_toSet.measurableSet).preimage (Subshift.measurable_val_apply i)
  simp only [sum_apply, smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul] at h
  rw [h, ← Finset.univ_inter A, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Set.indicator_apply]

/-- **Integrals against the single-site kernel**: `∫ h dγ_{{i}} (· | ω)` is the average of the
values of `h` at the configurations obtained from `ω` by setting the spin at `i` to `s`, with
weights `γ_{{i}} (σ_i = s | ω)`. -/
theorem integral_kernel_singleton [Fintype S] [DecidableEq I] (i : I) (ω : (⊤ : Subshift Γ I S))
    (h : (⊤ : Subshift Γ I S) → ℝ) :
    ∫ η, h η ∂(γ.kernel {i} ω) = ∑ s : S, (γ.kernel {i} ω {η | η.val i = s}).toReal *
      h ⟨Function.update ω.val i s, Subshift.mem_top _⟩ := by
  conv_lhs => rw [γ.kernel_singleton_eq_sum i ω, integral_finsetSum_measure fun s _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top _ _)]
  simp [integral_smul_measure, integral_dirac]

/-- An average of values `g s` with the weights `γ_{{i}} (σ_i = s | ω)` is bounded by any common
bound of the `|g s|`. -/
private theorem ofReal_abs_sum_mul_le [Fintype S] (i : I) (ω : (⊤ : Subshift Γ I S))
    {g : S → ℝ} {b : ℝ≥0∞}
    (hg : ∀ s, ENNReal.ofReal |g s| ≤ b) :
    ENNReal.ofReal |∑ s, (γ.kernel {i} ω {η | η.val i = s}).toReal * g s| ≤ b := by
  set p := fun s : S ↦ (γ.kernel {i} ω {η | η.val i = s}).toReal
  have hp : ∑ s, ENNReal.ofReal (p s) = 1 := by
    simpa [p, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      γ.sum_kernel_singleton_apply_eq_one i ω
  calc ENNReal.ofReal |∑ s, p s * g s|
      ≤ ENNReal.ofReal (∑ s, p s * |g s|) := by
        refine ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
        simp [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, p]
    _ = ∑ s, ENNReal.ofReal (p s) * ENNReal.ofReal |g s| := by
        rw [ENNReal.ofReal_sum_of_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (abs_nonneg _)]
        simp [ENNReal.ofReal_mul ENNReal.toReal_nonneg, p]
    _ ≤ ∑ s, ENNReal.ofReal (p s) * b := Finset.sum_le_sum fun s _ ↦ by gcongr; exact hg s
    _ = b := by rw [← Finset.sum_mul, hp, one_mul]

/-- **Total variation bound for single-site kernels.** For boundary conditions `ω, ω'` that differ
only at `j` and values `f s` that differ by at most `D`, the averages of `f` with the weights
`γ_{{i}} (σ_i = s | ω)` and `γ_{{i}} (σ_i = s | ω')` differ by at most `c_{ij} D`. -/
private theorem ofReal_abs_sum_sub_mul_le [Fintype S] {i j : I} {ω ω' : (⊤ : Subshift Γ I S)}
    (hω : ∀ k, k ≠ j → ω.val k = ω'.val k) {f : S → ℝ} {D : ℝ≥0∞}
    (hf : ∀ s t, ENNReal.ofReal (f s - f t) ≤ D) :
    ENNReal.ofReal |∑ s, ((γ.kernel {i} ω {η | η.val i = s}).toReal -
        (γ.kernel {i} ω' {η | η.val i = s}).toReal) * f s| ≤
      dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j * D := by
  cases isEmpty_or_nonempty S
  · simp
  set c := dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (dobrushinCoeff_le_one (fun Λ ω ↦ inferInstance) i j)
  have hpq : ∑ s, (γ.kernel {i} ω {η | η.val i = s}).toReal =
      ∑ s, (γ.kernel {i} ω' {η | η.val i = s}).toReal := by
    simp only [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
      sum_kernel_singleton_apply_eq_one]
  have hA (A : Finset S) : |∑ s ∈ A, (γ.kernel {i} ω {η | η.val i = s}).toReal -
      ∑ s ∈ A, (γ.kernel {i} ω' {η | η.val i = s}).toReal| ≤ c.toReal := by
    have := ofReal_abs_sub_le_dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) (i := i) hω
      (A := (A : Set S)) (A.finite_toSet.measurableSet)
    simp only [Finset.mem_coe] at this
    rw [kernel_singleton_apply_setOf_mem, kernel_singleton_apply_setOf_mem,
      ENNReal.toReal_sum fun s _ ↦ measure_ne_top _ _,
      ENNReal.toReal_sum fun s _ ↦ measure_ne_top _ _] at this
    exact (ENNReal.ofReal_le_iff_le_toReal hc).1 this
  rcases eq_or_ne D ⊤ with rfl | hD
  · rcases eq_or_ne c 0 with h0 | h0
    · -- If `c = 0`, the two families of weights agree, and the sum vanishes.
      have hf' (s t : S) : f s - f t ≤ ∑ u, |f u| + ∑ u, |f u| :=
        (sub_le_sub (le_abs_self _) (neg_abs_le _)).trans_eq (sub_neg_eq_add _ _) |>.trans
          (add_le_add (Finset.single_le_sum (fun u _ ↦ abs_nonneg (f u)) (Finset.mem_univ s))
            (Finset.single_le_sum (fun u _ ↦ abs_nonneg (f u)) (Finset.mem_univ t)))
      have := abs_sum_sub_mul_le_mul hpq hA hf'
      rw [h0, ENNReal.toReal_zero, zero_mul, abs_nonpos_iff] at this
      simp [this]
    · simp [ENNReal.mul_top h0]
  refine (ENNReal.ofReal_le_ofReal (abs_sum_sub_mul_le_mul hpq hA fun s t ↦
    (ENNReal.ofReal_le_iff_le_toReal hD).1 (hf s t))).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc, ENNReal.ofReal_toReal hD]

/-- **Oscillation under a single-site kernel.** Integrating `h` against the single-site kernel at
`i` gives a function whose oscillation at `j` is at most `δ_j(h)` (or `0` when `j = i`) plus
`c_{ij} δ_i(h)`. -/
theorem siteOscillation_integral_kernel_singleton_le [Finite S] [DecidableEq I]
    (i j : I) (h : (⊤ : Subshift Γ I S) → ℝ) :
    siteOscillation (fun ω ↦ ∫ η, h η ∂(γ.kernel {i} ω)) j ≤
      (if j = i then 0 else siteOscillation h j) +
        dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j * siteOscillation h i := by
  have := Fintype.ofFinite S
  refine siteOscillation_le fun ω ω' hω ↦ ?_
  have hupd (s : S) (k : I) (hk : k ≠ j) :
      Function.update ω.val i s k = Function.update ω'.val i s k := by
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, hω k hk]
  set p := fun s : S ↦ (γ.kernel {i} ω {η | η.val i = s}).toReal
  set q := fun s : S ↦ (γ.kernel {i} ω' {η | η.val i = s}).toReal
  set u := fun s : S ↦ h ⟨Function.update ω.val i s, Subshift.mem_top _⟩
  set u' := fun s : S ↦ h ⟨Function.update ω'.val i s, Subshift.mem_top _⟩
  have hsplit : ∑ s, p s * u s - ∑ s, q s * u' s =
      ∑ s, p s * (u s - u' s) + ∑ s, (p s - q s) * u' s := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [γ.integral_kernel_singleton, γ.integral_kernel_singleton, hsplit]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  gcongr
  · -- The two configurations at each `s` differ only at `j`, or not at all if `j = i`.
    refine γ.ofReal_abs_sum_mul_le i ω fun s ↦ ?_
    split_ifs with hji
    · subst hji
      have : Function.update ω.val j s = Function.update ω'.val j s := by
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · exact hupd s k hk
      simp [u, u', this]
    · exact ofReal_abs_sub_le_siteOscillation h (hupd s)
  · exact γ.ofReal_abs_sum_sub_mul_le hω fun s t ↦
      (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans <|
        ofReal_abs_sub_le_siteOscillation h fun k hk ↦ by simp [hk]

end SingleSite

end Specification

end TauCeti
