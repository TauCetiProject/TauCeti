/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Existence
import TauCeti.Algebra.Order.BigOperators.Sum.TotalVariation
import TauCeti.Data.Finset.Update

/-!
# Dobrushin's uniqueness theorem

For a family of kernels `κ` on a subshift, Dobrushin's interdependence coefficient
`dobrushinCoeff κ i j` is the largest total variation distance between the laws of the spin at `i`
under the single-site kernels `κ {i} ω` and `κ {i} ω'`, over boundary conditions `ω, ω'` that differ
only at `j`. Dobrushin's uniqueness theorem (`Specification.existsUnique_isGibbs_of_dobrushin`)
says that a quasilocal specification on the full shift over a countable set of sites and a finite
alphabet with `sup_i ∑_j c_{ij} < 1` has exactly one Gibbs probability measure.

The finite-region kernels on the full shift are finite sums of point masses
(`Specification.kernel_eq_sum_updateFinset`). Positive single-site kernels determine the
specification (`Specification.eq_of_kernel_singleton_eq`, Georgii, Comment (3.2)); this also
provides the uniqueness step for positive homogeneous Markov specifications.

## Main definitions

* `TauCeti.siteOscillation h j`: the oscillation `δ_j(h)` of a function `h` at the site `j`.
* `TauCeti.dobrushinCoeff κ i j`: Dobrushin's interdependence coefficient `c_{ij}`.

## Main results

* `Specification.dobrushinCoeff_self`: the diagonal coefficient `c_{ii}` is zero for every
  specification.
* `Specification.siteOscillation_integral_kernel_singleton_le`: integrating against the
  single-site kernel at `i` moves oscillation from `i` to the other sites with weights `c_{ij}`.
* `ofReal_abs_sub_le_tsum_siteOscillation` and
  `ofReal_abs_integral_sub_integral_le_tsum_siteOscillation`: `|h ω - h ω'|` and
  `|∫ h dμ - ∫ h dν|` are at most `∑_j δ_j(h)`.
* `Specification.IsQuasilocal.measure_preimage_cylinder_eq`: under Dobrushin's condition, two
  Gibbs probability measures agree on cylinder events, since `|∫ h dμ - ∫ h dν| ≤ αⁿ ∑_j δ_j(h)`.
* `Specification.existsUnique_isGibbs_of_dobrushin`: Dobrushin's uniqueness theorem.

## Implementation notes

The proof follows Friedli and Velenik: integrating a continuous function successively against
the single-site kernels at the sites of a finite set preserves its integral against every Gibbs
measure and multiplies the weights of the oscillations at those sites by at most `α`; comparing
integrals of indicators of cylinder events then shows that two Gibbs measures agree.

The interdependence coefficient is defined for any subshift; the theorem is stated on the full
shift `⊤`, where the single-site kernels are combinations of point masses.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 6.31.
* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter, 2nd ed., 2011, Theorem 8.7.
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

/-- **Oscillation bound on the full shift.** For a continuous function `h` on the full shift,
`|h ω - h ω'| ≤ ∑_j δ_j(h)` for all configurations `ω, ω'`: change the coordinates of `ω` to those
of `ω'` on larger and larger finite sets, one coordinate at a time. -/
theorem ofReal_abs_sub_le_tsum_siteOscillation {h : (⊤ : Subshift Γ I S) → ℝ} (hh : Continuous h)
    (ω ω' : (⊤ : Subshift Γ I S)) :
    ENNReal.ofReal |h ω - h ω'| ≤ ∑' j, siteOscillation h j := by
  classical
  let ωF : Finset I → (⊤ : Subshift Γ I S) := fun F ↦ ⟨F.piecewise ω'.val ω.val, Subshift.mem_top _⟩
  -- Changing the coordinates in `F` one at a time costs at most `∑_{j ∈ F} δ_j(h)`.
  have hF (F : Finset I) : ENNReal.ofReal |h ω - h (ωF F)| ≤ ∑ j ∈ F, siteOscillation h j := by
    induction F using Finset.induction_on with
    | empty => simp [ωF]
    | insert a F ha ih =>
      rw [Finset.sum_insert ha, add_comm]
      refine (ENNReal.ofReal_le_ofReal (abs_sub_le _ (h (ωF F)) _)).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine add_le_add ih (ofReal_abs_sub_le_siteOscillation h fun k hk ↦ ?_)
      simp [ωF, Finset.piecewise_insert, Function.update_of_ne hk]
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

/-- **Comparison of two laws.** For probability measures `μ, ν` on the full shift and a
continuous function `h`, `|∫ h dμ - ∫ h dν| ≤ ∑_j δ_j(h)`. -/
theorem ofReal_abs_integral_sub_integral_le_tsum_siteOscillation
    [MeasurableSpace S] [Countable I] [Finite S] [DiscreteMeasurableSpace S] [DiscreteTopology S]
    (μ ν : Measure (⊤ : Subshift Γ I S))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : (⊤ : Subshift Γ I S) → ℝ}
    (hh : Continuous h) :
    ENNReal.ofReal |∫ ω, h ω ∂μ - ∫ ω, h ω ∂ν| ≤ ∑' j, siteOscillation h j := by
  set T := ∑' j, siteOscillation h j
  rcases eq_or_ne T ⊤ with hT | hT
  · simp [hT]
  have hle (ω ω' : (⊤ : Subshift Γ I S)) : h ω - h ω' ≤ T.toReal :=
    (le_abs_self _).trans <| (ENNReal.ofReal_le_iff_le_toReal hT).1 <|
      ofReal_abs_sub_le_tsum_siteOscillation hh ω ω'
  have hint (ρ : Measure (⊤ : Subshift Γ I S)) [IsFiniteMeasure ρ] : Integrable h ρ :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  -- For probability measures `ρ, ρ'`, `∫ h dρ - ∫ h dρ' ≤ T`.
  have key (ρ ρ' : Measure (⊤ : Subshift Γ I S)) [IsProbabilityMeasure ρ]
      [IsProbabilityMeasure ρ'] : ∫ ω, h ω ∂ρ - ∫ ω, h ω ∂ρ' ≤ T.toReal := by
    have h₁ (ω' : (⊤ : Subshift Γ I S)) : ∫ ω, h ω ∂ρ - T.toReal ≤ h ω' := by
      have := integral_mono (hint ρ) (integrable_const (h ω' + T.toReal))
        fun ω ↦ show h ω ≤ h ω' + T.toReal by linarith [hle ω ω']
      simp only [integral_const, probReal_univ, one_smul] at this
      linarith
    have := integral_mono (integrable_const _) (hint ρ') h₁
    simp only [integral_const, probReal_univ, one_smul] at this
    linarith
  exact (ENNReal.ofReal_le_iff_le_toReal hT).2 (abs_sub_le_iff.2 ⟨key μ ν, key ν μ⟩)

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

/-- **Uniqueness of the solution of the single-site equations.** Let `w` and `w'` be weights on
the configurations `ι → S`, each of total mass `1`, such that for every site `i`,
`w ζ = q i ζ * T i ζ` and `w' ζ = q i ζ * T' i ζ` with the same factor `q i ζ ≠ 0` and with
`T i ζ`, `T' i ζ` independent of the coordinate `ζ i`. Then `w = w'`. -/
theorem eq_of_forall_eq_mul_of_update_eq {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S]
    {w w' : (ι → S) → ℝ≥0∞} {q T T' : ι → (ι → S) → ℝ≥0∞} (hq₀ : ∀ i ζ, q i ζ ≠ 0)
    (hT : ∀ i ζ s, T i (Function.update ζ i s) = T i ζ)
    (hT' : ∀ i ζ s, T' i (Function.update ζ i s) = T' i ζ) (hw : ∀ i ζ, w ζ = q i ζ * T i ζ)
    (hw' : ∀ i ζ, w' ζ = q i ζ * T' i ζ) (hs : ∑ ζ, w ζ = 1) (hs' : ∑ ζ, w' ζ = 1) :
    w = w' := by
  -- The zero set of a solution is invariant under changes of one coordinate, so it is empty.
  have hne {v : (ι → S) → ℝ≥0∞} {U : ι → (ι → S) → ℝ≥0∞}
      (hU : ∀ i ζ s, U i (Function.update ζ i s) = U i ζ) (hv : ∀ i ζ, v ζ = q i ζ * U i ζ)
      (hsv : ∑ ζ, v ζ = 1) (ζ : ι → S) : v ζ ≠ 0 := by
    obtain ⟨ζ₀, -, h₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsv ▸ one_ne_zero)
    have hc := Function.apply_eq_apply_of_forall_update_eq (F := fun ζ ↦ v ζ = 0)
      (fun ζ i s ↦ by simp only [hv i, mul_eq_zero, hq₀, false_or, hU]) ζ ζ₀
    exact fun h ↦ h₀ (cast hc h)
  have hwt {v : (ι → S) → ℝ≥0∞} (hsv : ∑ ζ, v ζ = 1) (ζ : ι → S) : v ζ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (hsv ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ ζ))
  have hq (i : ι) (ζ : ι → S) : q i ζ ≠ ∞ := fun h ↦ hwt hs ζ <| by
    rw [hw i ζ, h, ENNReal.top_mul (right_ne_zero_of_mul (hw i ζ ▸ hne hT hw hs ζ))]
  have hc := Function.apply_eq_apply_of_forall_update_eq (F := fun ζ ↦ w ζ / w' ζ) (fun ζ i s ↦ by
    simp only [hw i, hw' i, ENNReal.mul_div_mul_left _ _ (hq₀ i _) (hq i _), hT, hT'])
  obtain ⟨ζ₀⟩ : Nonempty (ι → S) := by
    by_contra h
    simp [not_nonempty_iff.1 h] at hs
  have hmul (ζ : ι → S) : w ζ = w ζ₀ / w' ζ₀ * w' ζ := by
    rw [← hc ζ ζ₀, ENNReal.div_mul_cancel (hne hT' hw' hs' ζ) (hwt hs' ζ)]
  have h1 : w ζ₀ / w' ζ₀ = 1 := calc
    w ζ₀ / w' ζ₀ = w ζ₀ / w' ζ₀ * ∑ ζ, w' ζ := by rw [hs', mul_one]
    _ = ∑ ζ, w ζ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ζ _ ↦ (hmul ζ).symm
    _ = 1 := hs
  funext ζ
  rw [hmul ζ, h1, one_mul]

namespace Specification

/-- The diagonal Dobrushin coefficient of any specification on a subshift is zero:
the kernel at `i` depends only on the boundary off `i`. -/
@[simp]
theorem dobrushinCoeff_self {X : Subshift Γ I S} (γ : Specification X) (i : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i i = 0 := by
  refine le_antisymm (dobrushinCoeff_le fun ω ω' h A _ ↦ ?_) bot_le
  rw [γ.kernel_eq_of_forall_notMem_eq {i} (fun k hk ↦ h k (by simpa using hk))]
  simp

section SingleSite

variable [Countable I] [DiscreteMeasurableSpace S]
  (γ : Specification (⊤ : Subshift Γ I S))

/-- **A kernel of a specification over a finite spin space.** The kernel `γ_Λ (· | ω)` is
carried by the finitely many configurations that agree with `ω` off `Λ`. -/
theorem kernel_eq_sum_updateFinset [DecidableEq I] [Fintype S]
    (γ : Specification (⊤ : Subshift Γ I S)) (Λ : Finset I) (ω : (⊤ : Subshift Γ I S)) :
    γ.kernel Λ ω = ∑ ζ : Λ → S,
      γ.kernel Λ ω {⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩} •
        Measure.dirac (⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ :
          (⊤ : Subshift Γ I S)) := by
  set x : (Λ → S) → (⊤ : Subshift Γ I S) :=
    fun ζ ↦ ⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ with hx
  set B : Set (⊤ : Subshift Γ I S) := {η | ∀ k ∉ Λ, η.val k = ω.val k}
  have hB := measurableSet_exterior_setOf_forall_notMem_eq (X := (⊤ : Subshift Γ I S)) Λ ω.val
  have hBx : B = ⋃ ζ, {x ζ} := by
    ext η
    simp only [B, mem_ofPred_eq, mem_iUnion, mem_singleton_iff]
    refine ⟨fun h ↦ ⟨fun k ↦ η.val k, Subtype.ext (funext fun k ↦ ?_)⟩, ?_⟩
    · by_cases hk : k ∈ Λ <;> simp [hx, hk, h k]
    · rintro ⟨ζ, rfl⟩ k hk
      simp [hx, hk]
  have hinj : Function.Injective x := fun ζ ζ' h ↦ funext fun k ↦ by
    simpa [hx] using congrFun (congrArg Subtype.val h) k
  ext C hC
  rw [sum_apply]
  have hκB : γ.kernel Λ ω C = γ.kernel Λ ω (C ∩ B) := by
    rw [γ.kernel_apply_inter _ hC hB]
    simp
  have hdisj : Pairwise (Function.onFun Disjoint fun ζ ↦ C ∩ {x ζ}) := fun ζ ζ' h ↦
    Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_singleton.2 fun h' ↦ h (hinj h'))
  rw [hκB, hBx, inter_iUnion, measure_iUnion hdisj fun ζ ↦ hC.inter (measurableSet_singleton _),
    tsum_fintype]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hC, smul_eq_mul]
  -- The Dirac term still contains the explicit updateFinset configuration; name it `x ζ`.
  change γ.kernel Λ ω (C ∩ {x ζ}) = γ.kernel Λ ω {x ζ} * C.indicator 1 (x ζ)
  by_cases hζ : x ζ ∈ C
  · simp [hζ]
  · simp [hζ, inter_singleton_eq_empty.2 hζ]

/-- **A positive specification is determined by its single-site kernels.** Over a finite spin
space, two specifications on the full shift with the same single-site kernels, which give
positive mass to every event `σ_i = s`, are equal (Georgii, Comment (3.2)). -/
theorem eq_of_kernel_singleton_eq [Finite S] {γ γ' : Specification (⊤ : Subshift Γ I S)}
    (h : ∀ i, γ.kernel {i} = γ'.kernel {i})
    (hpos : ∀ i ω s, γ.kernel {i} ω {σ | σ.val i = s} ≠ 0) : γ = γ' := by
  classical
  have := Fintype.ofFinite S
  ext1 Λ
  ext1 ω
  set x : (Λ → S) → (⊤ : Subshift Γ I S) :=
    fun ζ ↦ ⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ with hx
  set B : Λ → (Λ → S) → Set (⊤ : Subshift Γ I S) :=
    fun i ζ ↦ {σ | ∀ k ∉ ({i.val} : Finset I), σ.val k = (x ζ).val k}
  have hB (i : Λ) (ζ : Λ → S) (s : S) : B i (Function.update ζ i s) = B i ζ := by
    ext σ
    refine forall₂_congr fun k hk ↦ ?_
    have hki : k ≠ i.val := by simpa using hk
    by_cases hkΛ : k ∈ Λ
    · have : (⟨k, hkΛ⟩ : Λ) ≠ i := fun h ↦ hki (congrArg Subtype.val h)
      simp [hx, hkΛ, Function.update_of_ne this]
    · simp [hx, hkΛ]
  have hsum (ν : Specification (⊤ : Subshift Γ I S)) : ∑ ζ, ν.kernel Λ ω {x ζ} = 1 := by
    have := congrArg (· univ) (ν.kernel_eq_sum_updateFinset Λ ω)
    simpa [sum_apply, smul_apply] using this.symm
  have hw : (fun ζ ↦ γ.kernel Λ ω {x ζ}) = fun ζ ↦ γ'.kernel Λ ω {x ζ} := by
    refine eq_of_forall_eq_mul_of_update_eq
      (q := fun i ζ ↦ γ.kernel {i.val} (x ζ) {σ | σ.val i = (x ζ).val i})
      (T := fun i ζ ↦ γ.kernel Λ ω (B i ζ)) (T' := fun i ζ ↦ γ'.kernel Λ ω (B i ζ))
      (fun i ζ ↦ hpos _ _ _) (fun i ζ s ↦ by simp only [hB])
      (fun i ζ s ↦ by simp only [hB]) (fun i ζ ↦ γ.kernel_apply_singleton_eq_mul i.property ω (x ζ))
      (fun i ζ ↦ h i.val ▸ γ'.kernel_apply_singleton_eq_mul i.property ω (x ζ)) (hsum γ) (hsum γ')
  rw [γ.kernel_eq_sum_updateFinset, γ'.kernel_eq_sum_updateFinset]
  exact Finset.sum_congr rfl fun ζ _ ↦ by rw [congrFun hw ζ]

/-- **The single-site kernel of a specification on the full shift.** The kernel `γ_{{i}} (· | ω)`
is the law of the configuration obtained from `ω` by replacing its spin at `i` with a random spin
`s`, of law `γ_{{i}} (σ_i = s | ω)`. -/
theorem kernel_singleton_eq_sum [Fintype S] [DecidableEq I] (i : I) (ω : (⊤ : Subshift Γ I S)) :
    γ.kernel {i} ω = ∑ s : S, γ.kernel {i} ω {η | η.val i = s} •
      Measure.dirac (⟨Function.update ω.val i s, Subshift.mem_top _⟩ : (⊤ : Subshift Γ I S)) := by
  conv_lhs => rw [γ.kernel_eq_sum_updateFinset]
  refine Fintype.sum_equiv (Equiv.funUnique ({i} : Finset I) S) _ _ fun ζ ↦ ?_
  rw [Function.updateFinset_singleton]
  have hζ : ζ ⟨i, Finset.mem_singleton_self i⟩ = ζ default :=
    congrArg ζ (Subsingleton.elim _ _)
  rw [hζ, Equiv.funUnique_apply]
  congr 1
  have hB := measurableSet_exterior_setOf_forall_notMem_eq (X := (⊤ : Subshift Γ I S)) {i} ω.val
  have hC : MeasurableSet {η : (⊤ : Subshift Γ I S) | η.val i = ζ default} :=
    (measurableSet_singleton _).preimage ((measurable_pi_apply i).comp measurable_subtypeVal)
  have heq : {⟨Function.update ω.val i (ζ default), Subshift.mem_top _⟩} =
      {η : (⊤ : Subshift Γ I S) | η.val i = ζ default} ∩
        {η | ∀ k ∉ ({i} : Finset I), η.val k = ω.val k} := by
    ext η
    simp only [mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Function.update_self .., fun k hk ↦ Function.update_of_ne hk _ _⟩
    · rintro ⟨hi, hη⟩
      apply Subtype.ext
      funext k
      by_cases hk : k = i
      · subst hk; simpa using hi
      · simp [hk, hη k hk]
  rw [heq, γ.kernel_apply_inter _ hC hB]
  simp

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
    (A.finite_toSet.measurableSet).preimage ((measurable_pi_apply i).comp measurable_subtypeVal)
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


section Uniqueness

variable [Countable I] [Finite S] [DiscreteMeasurableSpace S]
  {γ : Specification (⊤ : Subshift Γ I S)}

/-- For a quasilocal specification on the full shift, integrating a continuous function against
the single-site kernels gives a continuous function of the boundary condition. -/
theorem IsQuasilocal.continuous_integral_kernel_singleton (hγ : γ.IsQuasilocal)
    (i : I) {h : (⊤ : Subshift Γ I S) → ℝ} (hh : Continuous h) :
    Continuous fun ω ↦ ∫ η, h η ∂(γ.kernel {i} ω) := by
  classical
  have := Fintype.ofFinite S
  simp_rw [γ.integral_kernel_singleton]
  refine continuous_finsetSum _ fun s _ ↦ Continuous.mul ?_ ?_
  · have hcyl : {η : (⊤ : Subshift Γ I S) | η.val i = s} = (↑) ⁻¹' cylinder (α := fun _ : I => S)
        {i} {f | f ⟨i, Finset.mem_singleton_self i⟩ = s} := by
      ext η; simp [cylinder]
    have hc := isQuasilocal_iff.1 hγ {i} {i} {f | f ⟨i, Finset.mem_singleton_self i⟩ = s}
      (Set.to_countable _).measurableSet
    rw [← hcyl] at hc
    exact ENNReal.continuousOn_toReal.comp_continuous hc fun _ ↦ measure_ne_top _ _
  · exact hh.comp ((continuous_subtypeVal.update i continuous_const).subtype_mk _)

variable [DiscreteTopology S]

/-- **One sweep of single-site kernels.** Let `α` bound every row sum `∑_j c_{ij}`. For a
quasilocal specification on the full shift, a continuous `h`, weights `a ≤ 1` and a list `l` of
sites, there is a continuous `h'` with the same integral against every Gibbs probability measure and
`∑_j δ_j(h') a_j ≤ ∑_j δ_j(h) b_j`, where `b_j = α` for `j ∈ l` and `b_j = a_j` otherwise. -/
private theorem IsQuasilocal.exists_sweep [DecidableEq I] (hγ : γ.IsQuasilocal) {α : ℝ≥0∞}
    (hα : ∀ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j ≤ α) (l : List I)
    {h : (⊤ : Subshift Γ I S) → ℝ} (hh : Continuous h) {a : I → ℝ≥0∞} (ha : a ≤ 1) :
    ∃ h' : (⊤ : Subshift Γ I S) → ℝ, Continuous h' ∧
      (∀ μ : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ → γ.IsGibbs μ →
        ∫ ω, h' ω ∂μ = ∫ ω, h ω ∂μ) ∧
      ∑' j, siteOscillation h' j * a j ≤
        ∑' j, siteOscillation h j * (if j ∈ l then α else a j) := by
  rcases le_or_gt α 1 with hα1 | hα1
  swap
  · -- For `α > 1`, the weights only increase, and `h' = h` will do.
    refine ⟨h, hh, fun _ _ _ ↦ rfl, tsum_le_tsum fun j ↦ ?_⟩
    gcongr
    split_ifs
    exacts [(ha j).trans hα1.le, le_rfl]
  -- For `α ≤ 1`, integrate successively against the single-site kernels along `l`.
  induction l generalizing h with
  | nil => exact ⟨h, hh, fun _ _ _ ↦ rfl, by simp⟩
  | cons i l ih =>
    set h₁ : (⊤ : Subshift Γ I S) → ℝ := fun ω ↦ ∫ η, h η ∂(γ.kernel {i} ω)
    obtain ⟨h', hh', hint, hosc⟩ := ih (hγ.continuous_integral_kernel_singleton i hh)
    refine ⟨h', hh', fun μ _ hμ ↦ (hint μ ‹_› hμ).trans (hμ.integral_integral_kernel {i}
      (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h))),
      hosc.trans ?_⟩
    set b : I → ℝ≥0∞ := fun j ↦ if j ∈ l then α else a j
    have hb : ∀ j, b j ≤ 1 := fun j ↦ by
      simp only [b]; split_ifs
      exacts [hα1, ha j]
    set c := dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i
    have hcb : ∑' j, c j * b j ≤ α :=
      (tsum_le_tsum fun j ↦ mul_le_of_le_one_right zero_le (hb j)).trans (hα i)
    calc ∑' j, siteOscillation h₁ j * b j
        ≤ ∑' j, ((if j = i then 0 else siteOscillation h j) * b j +
            siteOscillation h i * (c j * b j)) := by
          refine tsum_le_tsum fun j ↦ ?_
          grw [γ.siteOscillation_integral_kernel_singleton_le i j h]
          rw [add_mul, mul_comm (c j), mul_assoc]
      _ ≤ ∑' j, (if j = i then 0 else siteOscillation h j * b j) + siteOscillation h i * α := by
          rw [tsum_add, ENNReal.tsum_mul_left]
          gcongr with j
          split_ifs <;> simp
      _ = ∑' j, siteOscillation h j * (if j ∈ i :: l then α else a j) := by
          rw [tsum_eq_add_tsum_ite (α := ℝ≥0∞)
            (f := fun j ↦ siteOscillation h j * (if j ∈ i :: l then α else a j)) i, add_comm]
          congr 1
          · simp
          · congr 1
            funext j
            split_ifs <;> simp_all [b]

/-- **A sweep over a finite set of sites.** Let `α` bound every row sum `∑_j c_{ij}`. For a
quasilocal specification on the full shift, a continuous `h` and a finite set `F` of sites,
there is a continuous `h'` with the same integral against every Gibbs probability measure and
`∑_j δ_j(h') ≤ α ∑_j δ_j(h) + ∑_{j ∉ F} δ_j(h)`. -/
theorem IsQuasilocal.exists_sweep_finset (hγ : γ.IsQuasilocal) {α : ℝ≥0∞}
    (hα : ∀ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j ≤ α) (F : Finset I)
    {h : (⊤ : Subshift Γ I S) → ℝ} (hh : Continuous h) :
    ∃ h' : (⊤ : Subshift Γ I S) → ℝ, Continuous h' ∧
      (∀ μ : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ → γ.IsGibbs μ →
        ∫ ω, h' ω ∂μ = ∫ ω, h ω ∂μ) ∧
      ∑' j, siteOscillation h' j ≤
        α * ∑' j, siteOscillation h j + ∑' j : {j // j ∉ F}, siteOscillation h j := by
  classical
  obtain ⟨h', hh', hint, hosc⟩ := hγ.exists_sweep hα F.toList hh (a := 1) le_rfl
  simp only [Pi.one_apply, mul_one, Finset.mem_toList] at hosc
  refine ⟨h', hh', hint, hosc.trans ?_⟩
  have hsub : ∑' j : {j // j ∉ F}, siteOscillation h j =
      ∑' j, Set.indicator {j | j ∉ F} (siteOscillation h) j :=
    tsum_subtype {j | j ∉ F} (siteOscillation h)
  rw [hsub, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun j ↦ ?_
  by_cases hj : j ∈ F <;> simp [hj, mul_comm]

/-- Under Dobrushin's condition `sup_i ∑_j c_{ij} < 1`, two Gibbs probability measures of a
quasilocal specification on the full shift agree on every cylinder event. -/
theorem IsQuasilocal.measure_preimage_cylinder_eq (hγ : γ.IsQuasilocal)
    (hc : (⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j) < 1)
    {μ ν : Measure (⊤ : Subshift Γ I S)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : γ.IsGibbs μ) (hν : γ.IsGibbs ν) (s : Finset I) (t : Set (s → S)) :
    μ (Subtype.val ⁻¹' cylinder s t) = ν (Subtype.val ⁻¹' cylinder s t) := by
  classical
  set α := ⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j
  have hα : ∀ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j ≤ α := le_iSup (f := _)
  have hα' : α ≠ ⊤ := ne_top_of_lt hc
  -- `|∫ h dμ - ∫ h dν| ≤ αⁿ ∑_j δ_j(h)` for continuous `h` with `∑_j δ_j(h) < ∞`.
  have key (n : ℕ) : ∀ h : (⊤ : Subshift Γ I S) → ℝ, Continuous h →
      ∑' j, siteOscillation h j ≠ ⊤ →
      ENNReal.ofReal |∫ ω, h ω ∂μ - ∫ ω, h ω ∂ν| ≤ α ^ n * ∑' j, siteOscillation h j := by
    induction n with
    | zero => exact fun h hh _ ↦ by simpa using
        ofReal_abs_integral_sub_integral_le_tsum_siteOscillation μ ν hh
    | succ n ih =>
      intro h hh hT
      set T := ∑' j, siteOscillation h j
      -- After a sweep over `F`, the weights on `F` have dropped to `α`.
      have hF (F : Finset I) : ENNReal.ofReal |∫ ω, h ω ∂μ - ∫ ω, h ω ∂ν| ≤
          α ^ n * (α * T + ∑' j : {j // j ∉ F}, siteOscillation h j) := by
        obtain ⟨h', hh', hint, hle⟩ := hγ.exists_sweep_finset hα F hh
        have hT' : ∑' j, siteOscillation h' j ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hα' hT,
            ne_top_of_le_ne_top hT (tsum_comp_le_tsum_of_injective Subtype.val_injective _)⟩) hle
        rw [← hint μ ‹_› hμ, ← hint ν ‹_› hν]
        exact (ih h' hh' hT').trans (by gcongr)
      have hlim : Tendsto (fun F : Finset I ↦ α ^ n * (α * T + ∑' j : {j // j ∉ F},
          siteOscillation h j)) atTop (𝓝 (α ^ n * (α * T + 0))) :=
        ENNReal.Tendsto.const_mul
          (tendsto_const_nhds.add (ENNReal.tendsto_tsum_compl_atTop_zero hT))
          (Or.inr (ENNReal.pow_ne_top hα'))
      rw [add_zero, ← mul_assoc, ← pow_succ] at hlim
      exact ge_of_tendsto' hlim hF
  -- Apply this to the indicator of the cylinder event and let `n → ∞`.
  set C : Set (⊤ : Subshift Γ I S) := Subtype.val ⁻¹' cylinder s t
  have hCm : MeasurableSet C := measurableSet_preimage_cylinder s t
  have hh : Continuous (C.indicator 1 : (⊤ : Subshift Γ I S) → ℝ) :=
    (isClopen_preimage_cylinder s t).continuous_indicator continuous_const
  have hT : ∑' j, siteOscillation (C.indicator 1 : (⊤ : Subshift Γ I S) → ℝ) j ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
      (tsum_siteOscillation_indicator_preimage_cylinder_le s t)
  have hlim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
    (Or.inr hT)
  rw [zero_mul] at hlim
  have hzero := le_antisymm (ge_of_tendsto' hlim fun n ↦ key n _ hh hT) zero_le
  rw [ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero, integral_indicator_one hCm,
    integral_indicator_one hCm] at hzero
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hzero

end Uniqueness

/-- **Dobrushin's uniqueness theorem.** A quasilocal specification on the full shift over a
countable set of sites and a finite alphabet whose interdependence coefficients satisfy
`sup_i ∑_j c_{ij} < 1` has exactly one Gibbs probability measure. -/
theorem existsUnique_isGibbs_of_dobrushin [Countable I] [Finite S] [Nonempty S]
    [DiscreteMeasurableSpace S] [DiscreteTopology S] (γ : Specification (⊤ : Subshift Γ I S))
    (hq : γ.IsQuasilocal) (hc : (⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(γ.kernel Λ)) i j) < 1) :
    ∃! μ : Measure (⊤ : Subshift Γ I S), IsProbabilityMeasure μ ∧ γ.IsGibbs μ := by
  classical
  have := Fintype.ofFinite S
  have : Nonempty (⊤ : Subshift Γ I S) :=
    ⟨⟨fun _ ↦ Classical.arbitrary S, Subshift.mem_top _⟩⟩
  obtain ⟨μ, hμ, hμG⟩ := exists_isGibbs_of_isQuasilocal hq
  refine ⟨μ, ⟨hμ, hμG⟩, fun ν ⟨hν, hνG⟩ ↦ ?_⟩
  have hcyl : ∀ A ∈ measurableCylinders fun _ : I => S,
      ν ((↑) ⁻¹' A : Set (⊤ : Subshift Γ I S)) = μ ((↑) ⁻¹' A) := by
    intro A hA
    obtain ⟨s, t, -, rfl⟩ := (mem_measurableCylinders A).1 hA
    exact hq.measure_preimage_cylinder_eq hc hνG hμG s t
  have huniv := hcyl univ (univ_mem_measurableCylinders _)
  rw [preimage_univ] at huniv
  refine ext_of_generate_finite _ Subshift.measurableSpace_eq_generateFrom_measurableCylinders
    ((isPiSystem_measurableCylinders).comap _) (fun B hB ↦ ?_) huniv
  obtain ⟨A, hA, rfl⟩ := hB
  exact hcyl A hA

end Specification

end TauCeti
