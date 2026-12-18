/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin
public import TauCeti.Probability.Gibbs.Potential.Quasilocal
public import TauCeti.Probability.Gibbs.Potential.SingleSite
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Dobrushin's coefficients of a potential with an a priori measure

Let `Φ` be a potential admissible for an a priori measure `ρ` on an arbitrary measurable spin
space `E`, on countably many sites. Dobrushin's interdependence coefficient `c_{ij}` of its Gibbs
kernels (`TauCeti.dobrushinCoeff` of `TauCeti.Potential.gibbsKernelWith`) is at most half the
summed oscillations `δ(Φ_B)` (`TauCeti.Potential.oscENNReal`, `∞` for an unbounded energy) of the
energies of the sets containing both `i` and `j`:

`c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)`.

The law of the spin at `i` under `γ_{{i}}(· | ω)` is the single-site law, with density
proportional to `exp (-H_{{i}}(y ω_{-i}))` with respect to `ρ`. If `ω` and `ω'` differ only at
`j`, the two energies `H_{{i}}(y ω_{-i})` and `H_{{i}}(y ω'_{-i})` differ by at most
`δ = ∑_{B ∋ i, j} δ(Φ_B)` for every `y`, and an exponential tilt by a function of oscillation at
most `2δ` moves the mass of every event by at most `tanh (δ / 2) ≤ δ / 2`
(`TauCeti.abs_toReal_setLIntegral_exp_div_sub_le_tanh`). Only the sets containing both `i` and
`j` enter, so the self-potential `Φ_{{i}}` does not, and it may be unbounded.

Since `c_{ii} = 0`, summing over `j` counts each set `B ∋ i` once for each of its other `|B| - 1`
sites: `∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`. In `ℝ≥0∞` no summability is needed, and an
unbounded self-potential contributes `0 · ∞ = 0`. This is the coefficient half of Georgii's
criterion: when `sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2`, so that the right side is uniformly below
`1`, Dobrushin's condition `sup_i ∑_j c_{ij} < 1` holds.

## Main results

* `TauCeti.Potential.abs_toReal_singleSiteLaw_sub_le_tanh`: the single-site laws at `i` for two
  boundary conditions differing only at `j` are within `tanh (½ ∑_{B ∋ i, j} δ(Φ_B))` when the
  sum is finite.
* `TauCeti.Potential.dobrushinCoeff_gibbsKernelWith_le_tanh`: the sharp form
  `c_{ij} ≤ tanh (½ ∑_{B ∋ i, j} δ(Φ_B))` when the sum is finite.
* `TauCeti.Potential.dobrushinCoeff_gibbsKernelWith_le`: `c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)`.
* `TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernelWith_le`:
  `∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`.

* `TauCeti.Potential.iSup_tsum_dobrushinCoeff_gibbsKernelWith_lt_one` gives Dobrushin's
  condition when the weighted sums are uniformly below two.
* `TauCeti.Potential.isUniformlyQuasilocal_gibbsSpecificationWith_of_oscENNReal` gives uniform
  quasilocality when each weighted sum is finite.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Proposition (8.8), pp. 143–144, and its proof.

The argument adapts the finite-spin bound of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), `MSSS/Lattice/Gibbs/Dobrushin.lean`
(`dobrushinCoeff_gibbsKernel_le`, `gibbsSet_subsingleton_of_oscillation`), with the finite
Boltzmann sums replaced by integrals against the a priori measure. Its finite-spin case,
`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le` of
`TauCeti.Probability.Gibbs.Potential.Dobrushin`, is derived from the results here. M. Cipollina's
GibbsMeasure (<https://github.com/or4nge19/GibbsMeasure>) proves a variant,
`interdep_gibbsSpecificationOfSigmaFiniteAdmissible_le`; no code from that project is used.
-/

public section

noncomputable section

open MeasureTheory Set Function Real Filter Topology
open scoped ENNReal

namespace TauCeti.Potential

variable {I E : Type*} {Φ : Potential I E}

/-- If `∑_{B ∋ i} (|B| - 1) δ(Φ_B)` is finite for every `i ∈ Λ`, then so is the sum of the
oscillations of the sets that meet `Λ` and are not contained in it, since these have at least two
sites. -/
private theorem tsum_indicator_oscENNReal_ne_top {Λ : Finset I}
    (hosc : ∀ i ∈ Λ, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B ≠ ∞) :
    ∑' B, {B : Finset I | ¬Disjoint B Λ ∧ ¬B ⊆ Λ}.indicator Φ.oscENNReal B ≠ ∞ := by
  classical
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 hosc) ?_
  let w : Finset I → ℝ≥0∞ := fun B ↦ ((B.card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B
  have hT (i : I) : ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B =
        ∑' B, {B : Finset I | i ∈ B}.indicator w B :=
    tsum_subtype {B : Finset I | i ∈ B} w
  simp only [hT]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine tsum_le_tsum fun B ↦ ?_
  by_cases hB : B ∈ {B : Finset I | ¬Disjoint B Λ ∧ ¬B ⊆ Λ}
  swap
  · rw [indicator_of_notMem hB]
    exact bot_le
  obtain ⟨i, hiB, hiΛ⟩ := Finset.not_disjoint_iff.1 hB.1
  obtain ⟨j, hjB, hjΛ⟩ := Finset.not_subset.1 hB.2
  have hcard : (1 : ℝ≥0∞) ≤ ((B.card - 1 : ℕ) : ℝ≥0∞) := by
    have : 2 ≤ B.card := Finset.one_lt_card.2 ⟨i, hiB, j, hjB, fun h ↦ hjΛ (h ▸ hiΛ)⟩
    exact_mod_cast (show 1 ≤ B.card - 1 by omega)
  calc _ = Φ.oscENNReal B := indicator_of_mem hB _
    _ ≤ w B := le_mul_of_one_le_left' hcard
    _ = {B : Finset I | i ∈ B}.indicator w B :=
      (indicator_of_mem (s := {B : Finset I | i ∈ B}) hiB w).symm
    _ ≤ _ := Finset.single_le_sum (f := fun i ↦ {B : Finset I | i ∈ B}.indicator w B)
      (fun _ _ ↦ bot_le) hiΛ

/-- **Quasilocality of a Hamiltonian from its oscillations.** If `∑_{B ∋ i} (|B| - 1) δ(Φ_B)`
is finite for every `i ∈ Λ`, then `H_Λ` is quasilocal. The one-site energies may be unbounded. -/
theorem isQuasilocalFun_hamiltonian_of_oscENNReal {Λ : Finset I}
    (hosc : ∀ i ∈ Λ, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B ≠ ∞) :
    IsQuasilocalFun (Φ.hamiltonian Λ) := by
  classical
  refine isQuasilocalFun_iff.2 fun ε hε ↦ ?_
  set s : Set (Finset I) := {B | ¬Disjoint B Λ ∧ ¬B ⊆ Λ}
  have hfin : ∑' B, s.indicator Φ.oscENNReal B ≠ ∞ := tsum_indicator_oscENNReal_ne_top hosc
  -- all but `ε` of the sum of these oscillations is carried by a finite family `F`
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hfin).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨Λ ∪ F.sup id, fun ω η hωη ↦ ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hε.le]
  refine (ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal_of_eq (Φ := Φ) Λ
    (s := {B | ¬B ⊆ Λ ∧ B ∉ F}) fun B _ hB ↦ Φ.dependsOn B fun i hi ↦ hωη i ?_).trans
      (le_trans ?_ hF.le)
  · simp only [mem_ofPred_eq, not_and_or, not_not] at hB
    rcases hB with hB | hB
    · exact Finset.mem_union_left _ (hB hi)
    · exact Finset.mem_union_right _ (Finset.mem_sup.2 ⟨B, hB, hi⟩)
  · rw [tsum_subtype {B : Finset I | ¬Disjoint B Λ ∧ B ∈ {B | ¬B ⊆ Λ ∧ B ∉ F}} Φ.oscENNReal]
    refine le_of_le_of_eq (tsum_le_tsum fun B ↦ ?_)
      (tsum_subtype {B | B ∉ F} (s.indicator Φ.oscENNReal)).symm
    refine indicator_le (fun B hB ↦ ?_) B
    rw [indicator_of_mem (by exact hB.2.2), indicator_of_mem (by exact ⟨hB.1, hB.2.1⟩)]

variable [MeasurableSpace E] [DecidableEq I] {ρ : Measure E}

/-- **Single-site laws under a change of the boundary at one site.** For two boundary conditions
`ω, ω'` that agree off `j`, the single-site laws at `i` give every measurable set masses within
`tanh (½ ∑_{B ∋ i, j} δ(Φ_B))`, when this sum of extended oscillations is finite. -/
theorem abs_toReal_singleSiteLaw_sub_le_tanh (Φ : Potential I E) (ρ : Measure E) (i : I) {j : I}
    {ω ω' : I → E} (h : ∀ k, k ≠ j → ω k = ω' k)
    (hfin : ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B ≠ ∞) {A : Set E}
    (hA : MeasurableSet A) :
    |(Φ.singleSiteLaw ρ i ω A).toReal - (Φ.singleSiteLaw ρ i ω' A).toReal| ≤
      tanh ((∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B).toReal / 2) := by
  set δ := (∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B).toReal
  have hδ : 0 ≤ δ := ENNReal.toReal_nonneg
  -- The single-site law is the normalized Boltzmann weight.
  have hlaw (η : I → E) : Φ.singleSiteLaw ρ i η A =
      (∫⁻ y in A, ENNReal.ofReal (exp (-Φ.hamiltonian {i} (update η i y))) ∂ρ) /
        ∫⁻ y, ENNReal.ofReal (exp (-Φ.hamiltonian {i} (update η i y))) ∂ρ := by
    rw [singleSiteLaw_eq_smul, _root_.smul_apply, withDensity_apply _ hA,
      partitionFunctionWith_singleton, smul_eq_mul, ENNReal.div_eq_inv_mul]
  -- The two energies differ by at most `δ` at every spin `y`.
  have hH (y : E) : |Φ.hamiltonian {i} (update ω' i y) - Φ.hamiltonian {i} (update ω i y)| ≤ δ := by
    refine (ENNReal.ofReal_le_iff_le_toReal hfin).1 ?_
    rw [← tsum_not_disjoint_singleton_and_mem Φ.oscENNReal i j]
    refine Φ.ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal {i} fun k hk ↦ ?_
    by_cases hki : k = i
    · simp [hki]
    · simp [update_of_ne hki, h k hk]
  rw [hlaw, hlaw]
  refine (abs_toReal_setLIntegral_exp_div_sub_le_tanh (μ := ρ)
    (f := fun y ↦ -Φ.hamiltonian {i} (update ω i y))
    (g := fun y ↦ -Φ.hamiltonian {i} (update ω' i y)) (by linarith : -δ ≤ δ)
    (ae_of_all _ fun y ↦ abs_le.1 (by simpa only [neg_sub_neg] using hH y))
    hA.nullMeasurableSet).trans_eq ?_
  congr 1
  ring

variable [Countable I] [SigmaFinite ρ] (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- **Dobrushin's coefficient of an admissible potential, sharp form**: `c_{ij}` is at most the
hyperbolic tangent of half the summed extended oscillations of the energies of the sets
containing both `i` and `j`, when that sum is finite. -/
theorem dobrushinCoeff_gibbsKernelWith_le_tanh (hΦ : Φ.IsAdmissible ρ) (i j : I)
    (hfin : ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B ≠ ∞) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j ≤
      ENNReal.ofReal
        (tanh ((∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B).toReal / 2)) := by
  refine dobrushinCoeff_le fun ω ω' hωω' A hA ↦ ENNReal.ofReal_le_ofReal ?_
  rw [gibbsKernelWith_singleton_apply_setOf_mem Γ hΦ i ω hA,
    gibbsKernelWith_singleton_apply_setOf_mem Γ hΦ i ω' hA]
  exact Φ.abs_toReal_singleSiteLaw_sub_le_tanh ρ i hωω' hfin hA

/-- **Dobrushin's coefficient of an admissible potential** (Georgii, proof of
Proposition (8.8)): `c_{ij}` is at most half the summed extended oscillations of the energies of
the sets containing both `i` and `j`. -/
theorem dobrushinCoeff_gibbsKernelWith_le (hΦ : Φ.IsAdmissible ρ) (i j : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j ≤
      (∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B) / 2 := by
  set S := ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B
  rcases eq_or_ne S ∞ with hS | hS
  · rw [hS, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
    exact le_top
  calc dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j
      ≤ ENNReal.ofReal (tanh (S.toReal / 2)) :=
        dobrushinCoeff_gibbsKernelWith_le_tanh Γ hΦ i j hS
    _ ≤ ENNReal.ofReal (S.toReal / 2) :=
        ENNReal.ofReal_le_ofReal (tanh_le_self (by positivity))
    _ = S / 2 := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hS, ENNReal.ofReal_ofNat]

/-- **Dobrushin's row sums for an admissible potential**:
`∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`, since `c_{ii} = 0` and each set `B ∋ i` contains
`|B| - 1` sites `j ≠ i`. -/
theorem tsum_dobrushinCoeff_gibbsKernelWith_le (hΦ : Φ.IsAdmissible ρ) (i : I) :
    ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j ≤
      (∑' B : {B : Finset I // i ∈ B},
        (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B) / 2 := by
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  simp only [mul_assoc]
  refine ENNReal.tsum_le_tsum_card_sub_one_mul (e := fun B ↦ Φ.oscENNReal B * 2⁻¹) ?_ fun j _ ↦ ?_
  · -- `c_{ii} = 0`: the single-site law at `i` does not see the spin at `i`.
    refine le_antisymm (dobrushinCoeff_le fun ω ω' h A hA ↦ ?_) bot_le
    rw [gibbsKernelWith_singleton_apply_setOf_mem Γ hΦ i ω hA,
      gibbsKernelWith_singleton_apply_setOf_mem Γ hΦ i ω' hA, Φ.singleSiteLaw_congr ρ i h]
    simp
  · rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
    exact dobrushinCoeff_gibbsKernelWith_le Γ hΦ i j

/-- **Georgii's criterion for Dobrushin's condition**: if
`sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2`, the Gibbsian specification of `Φ` satisfies
`sup_i ∑_j c_{ij} < 1`. The one-site energies do not enter. -/
theorem iSup_tsum_dobrushinCoeff_gibbsKernelWith_lt_one (hΦ : Φ.IsAdmissible ρ)
    (hosc : ⨆ i, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B < 2) :
    ⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j < 1 := by
  refine (iSup_mono fun i ↦ tsum_dobrushinCoeff_gibbsKernelWith_le Γ hΦ i).trans_lt ?_
  simp only [div_eq_mul_inv, ← ENNReal.iSup_mul]
  rw [← div_eq_mul_inv]
  exact (ENNReal.div_lt_iff (by simp) (by simp)).2 (by simpa using hosc)

/-- **Quasilocality from the oscillations**: if `∑_{B ∋ i} (|B| - 1) δ(Φ_B)` is finite for every
site `i`, the Gibbsian specification of `Φ` is uniformly quasilocal. The one-site energies may be
unbounded. -/
theorem isUniformlyQuasilocal_gibbsSpecificationWith_of_oscENNReal [NeZero ρ]
    (hΦ : Φ.IsAdmissible ρ)
    (hosc : ∀ i, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B ≠ ∞) :
    (gibbsSpecificationWith Γ hΦ).IsUniformlyQuasilocal :=
  isUniformlyQuasilocal_gibbsSpecificationWith Γ hΦ fun _ ↦
    isQuasilocalFun_hamiltonian_of_oscENNReal fun i _ ↦ hosc i

end TauCeti.Potential
