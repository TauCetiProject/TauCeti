/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Probability.Gibbs.Dobrushin
public import TauCeti.Probability.Gibbs.Potential.APriori
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.MeasureTheory.Measure.TiltedTotalVariation
import TauCeti.Probability.Gibbs.Potential.Quasilocal
import TauCeti.Probability.Gibbs.Potential.SingleSite

/-!
# The oscillation criterion for Dobrushin's condition over a general spin space

Let `Φ` be a potential on the configurations `I → E` over countably many sites, admissible for a
σ-finite nonzero a priori measure `ρ` on a measurable spin space `E`. Its energies may be
unbounded, so their oscillations `δ(Φ_B) = sup (Φ_B(ω) - Φ_B(η))` are taken in `ℝ≥0∞`
(`TauCeti.Potential.oscENNReal`).

Dobrushin's interdependence coefficient of the Gibbsian specification of `Φ` satisfies
`c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)` (`TauCeti.Potential.dobrushinCoeff_gibbsKernelWith_le`). The law
of the spin at `i` is the exponential tilt of `ρ` by minus the energy `y ↦ H_{i}(y ω_{-i})`.
Changing `ω` at `j` moves this energy by at most `δ = ∑_{B ∋ i, j} δ(Φ_B)`, uniformly in `y`, and
then the tilt moves by at most `tanh (δ / 2) ≤ δ / 2` in total variation
(`TauCeti.abs_tilted_real_sub_le_tanh`). Since `c_{ii} = 0`, summing over `j` counts each set
`B ∋ i` once for each of its other `|B| - 1` sites:
`∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`
(`TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernelWith_le`).

Hence Georgii's criterion: if `sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2`, the specification satisfies
Dobrushin's condition `sup_i ∑_j c_{ij} < 1`
(`TauCeti.Potential.iSup_tsum_dobrushinCoeff_gibbsKernelWith_lt_one`) and it is uniformly
quasilocal (`TauCeti.Potential.isUniformlyQuasilocal_gibbsSpecificationWith_of_oscENNReal`). For the
latter, two configurations that agree on a finite set `Δ ⊇ Λ` have the same energies for the sets
`B ⊆ Δ`, and the other sets meeting `Λ` have at least two sites and small total oscillation. The
energies of the one-site sets are not restricted: they enter the criterion with the factor `0`, and
`0 · ∞ = 0` in `ℝ≥0∞`.

For finite spin spaces `TauCeti.Probability.Gibbs.Potential.Dobrushin` has the same bounds with the
real oscillations `TauCeti.Potential.osc`.

## Main definitions

* `TauCeti.Potential.oscENNReal Φ B`: the oscillation of the energy of `B`, in `ℝ≥0∞`.

## Main results

* `TauCeti.Potential.oscENNReal_ne_top_iff`, `TauCeti.Potential.oscENNReal_eq_ofReal_osc`: the
  oscillation is finite exactly for a bounded energy, and is then `TauCeti.Potential.osc`.
* `TauCeti.Potential.ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal`: the Hamiltonian moves by at
  most the sum of the oscillations of the energies that change.
* `TauCeti.Potential.dobrushinCoeff_gibbsKernelWith_le_tanh`,
  `TauCeti.Potential.dobrushinCoeff_gibbsKernelWith_le`,
  `TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernelWith_le`: the bounds of the coefficients and of
  their row sums.
* `TauCeti.Potential.iSup_tsum_dobrushinCoeff_gibbsKernelWith_lt_one`,
  `TauCeti.Potential.isUniformlyQuasilocal_gibbsSpecificationWith_of_oscENNReal`: Georgii's
  criterion.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Proposition (8.8), pp. 142–144.

The bounds of the coefficients and of the row sums are adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), `MSSS/Lattice/Gibbs/Dobrushin.lean`
(`abs_singleton_hamiltonian_sub_le`, `dobrushinCoeff_gibbsKernel_le`, `tsum_neighborOscillation`,
`gibbsSet_subsingleton_of_oscillation`), where the a priori measure is finite and the potential
absolutely summable.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter Topology
open scoped ENNReal

namespace TauCeti.Potential

variable {I E : Type*} (Φ : Potential I E)

/-! ### The oscillation of an energy -/

/-- The oscillation `δ(Φ_B) = sup (Φ_B(ω) - Φ_B(η))` of the energy of `B`, in `ℝ≥0∞`. It is `∞`
for an unbounded energy, for which the real oscillation `TauCeti.Potential.osc` has the junk value
`0`. -/
def oscENNReal (B : Finset I) : ℝ≥0∞ :=
  ⨆ (ω : I → E) (η : I → E), ENNReal.ofReal (Φ B ω - Φ B η)

/-- Unfolding `oscENNReal`. -/
theorem oscENNReal_def (B : Finset I) :
    Φ.oscENNReal B = ⨆ (ω : I → E) (η : I → E), ENNReal.ofReal (Φ B ω - Φ B η) :=
  (rfl)

/-- The energies of two configurations differ by at most the oscillation. -/
theorem ofReal_abs_sub_le_oscENNReal (B : Finset I) (ω η : I → E) :
    ENNReal.ofReal |Φ B ω - Φ B η| ≤ Φ.oscENNReal B := by
  rcases abs_cases (Φ B ω - Φ B η) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
    exact le_iSup₂_of_le ω η le_rfl
  · rw [h, neg_sub]
    exact le_iSup₂_of_le η ω le_rfl

/-- A common bound of all differences of the energy bounds the oscillation. -/
theorem oscENNReal_le {B : Finset I} {c : ℝ≥0∞}
    (h : ∀ ω η, ENNReal.ofReal (Φ B ω - Φ B η) ≤ c) : Φ.oscENNReal B ≤ c :=
  iSup₂_le h

/-- The energy of the empty set is constant. -/
@[simp]
theorem oscENNReal_empty : Φ.oscENNReal ∅ = 0 := by
  simp [oscENNReal_def]

/-- The oscillation of a bounded energy is its real oscillation. -/
theorem oscENNReal_eq_ofReal_osc {B : Finset I} (hB : BddAbove (range fun ω ↦ |Φ B ω|)) :
    Φ.oscENNReal B = ENNReal.ofReal (Φ.osc B) := by
  refine le_antisymm (Φ.oscENNReal_le fun ω η ↦ ENNReal.ofReal_le_ofReal <|
    (le_abs_self _).trans (Φ.abs_sub_le_osc hB ω η)) ?_
  have htop : Φ.oscENNReal B ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
    Φ.oscENNReal_le fun ω η ↦ ENNReal.ofReal_le_ofReal <|
      (le_abs_self _).trans (Φ.abs_sub_le_osc hB ω η)
  exact ENNReal.ofReal_le_of_le_toReal <| Φ.osc_le ENNReal.toReal_nonneg fun ω η ↦
    (ENNReal.ofReal_le_iff_le_toReal htop).1 (Φ.ofReal_abs_sub_le_oscENNReal B ω η)

/-- The oscillation of an energy is finite exactly when the energy is bounded. -/
theorem oscENNReal_ne_top_iff {B : Finset I} :
    Φ.oscENNReal B ≠ ∞ ↔ BddAbove (range fun ω ↦ |Φ B ω|) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [Φ.oscENNReal_eq_ofReal_osc h]⟩
  rcases isEmpty_or_nonempty (I → E) with _ | ⟨⟨η⟩⟩
  · simp [range_eq_empty]
  refine ⟨(Φ.oscENNReal B).toReal + |Φ B η|, ?_⟩
  rintro _ ⟨ω, rfl⟩
  have := (ENNReal.ofReal_le_iff_le_toReal h).1 (Φ.ofReal_abs_sub_le_oscENNReal B ω η)
  linarith [abs_sub_abs_le_abs_sub (Φ B ω) (Φ B η)]

/-- The oscillation is absolutely homogeneous. -/
@[simp]
theorem oscENNReal_smul (β : ℝ) (B : Finset I) :
    (Φ.smul β).oscENNReal B = ENNReal.ofReal |β| * Φ.oscENNReal B := by
  have key (ω η : I → E) : ENNReal.ofReal |Φ.smul β B ω - Φ.smul β B η| =
      ENNReal.ofReal |β| * ENNReal.ofReal |Φ B ω - Φ B η| := by
    rw [smul_apply, smul_apply, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg β)]
  have habs (Ψ : Potential I E) :
      Ψ.oscENNReal B = ⨆ (ω : I → E) (η : I → E), ENNReal.ofReal |Ψ B ω - Ψ B η| :=
    le_antisymm (iSup₂_mono fun _ _ ↦ ENNReal.ofReal_le_ofReal (le_abs_self _))
      (iSup₂_le (Ψ.ofReal_abs_sub_le_oscENNReal B))
  simp only [habs, key, ENNReal.mul_iSup]

/-! ### The change of a Hamiltonian -/

variable {Φ}

/-- **The change of a Hamiltonian** between two configurations is at most the sum of the
oscillations of the energies in any family `s` that contains every set meeting `Λ` whose energy
changes. Convergence of the series of the two Hamiltonians need not be assumed: if the bound is
finite, then both converge or neither does, and in the latter case both have the value `0`. -/
theorem ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal {Λ : Finset I} {ω η : I → E}
    {s : Set (Finset I)} (hs : ∀ B, ¬Disjoint B Λ → B ∉ s → Φ B ω = Φ B η) :
    ENNReal.ofReal |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤
      ∑' B : {B : Finset I | ¬Disjoint B Λ ∧ B ∈ s}, Φ.oscENNReal B := by
  have hle : ∑' B : {B : Finset I | ¬Disjoint B Λ}, ‖Φ B ω - Φ B η‖ₑ ≤
      ∑' B : {B : Finset I | ¬Disjoint B Λ ∧ B ∈ s}, Φ.oscENNReal B := by
    rw [tsum_subtype {B : Finset I | ¬Disjoint B Λ} fun B ↦ ‖Φ B ω - Φ B η‖ₑ,
      tsum_subtype {B : Finset I | ¬Disjoint B Λ ∧ B ∈ s} Φ.oscENNReal]
    refine tsum_le_tsum fun B ↦ indicator_le (fun B hB ↦ ?_) B
    by_cases hBs : B ∈ s
    · rw [indicator_of_mem (by exact ⟨hB, hBs⟩), ← ofReal_norm, Real.norm_eq_abs]
      exact Φ.ofReal_abs_sub_le_oscENNReal B ω η
    · rw [hs B hB hBs, sub_self, eNorm_zero]
      exact bot_le
  rcases eq_or_ne (∑' B : {B : Finset I | ¬Disjoint B Λ ∧ B ∈ s}, Φ.oscENNReal B) ∞ with h | h
  · rw [h]
    exact le_top
  have hsub : Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B ω - Φ B η :=
    .of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.1 (ne_top_of_le_ne_top h hle))
  rw [hamiltonian_def, hamiltonian_def]
  by_cases hη : Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B η
  · have hω : Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B ω := by
      simpa using hsub.add hη
    rw [← hω.tsum_sub hη, ← Real.norm_eq_abs, ofReal_norm]
    exact eNorm_tsum_le_tsum_eNorm.trans hle
  · have hω : ¬Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B ω := fun hω ↦
      hη (by simpa using hω.sub hsub)
    simp [tsum_eq_zero_of_not_summable hω, tsum_eq_zero_of_not_summable hη]

/-- If `∑_{B ∋ i} (|B| - 1) δ(Φ_B)` is finite for every `i ∈ Λ`, then so is the sum of the
oscillations of the sets that meet `Λ` and are not contained in it, since these have at least two
sites. -/
private theorem tsum_indicator_oscENNReal_ne_top {Λ : Finset I}
    (hosc : ∀ i ∈ Λ, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card : ℝ≥0∞) - 1) * Φ.oscENNReal B ≠ ∞) :
    ∑' B, {B : Finset I | ¬Disjoint B Λ ∧ ¬B ⊆ Λ}.indicator Φ.oscENNReal B ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 hosc) ?_
  let w : Finset I → ℝ≥0∞ := fun B ↦ ((B.card : ℝ≥0∞) - 1) * Φ.oscENNReal B
  have hT (i : I) : ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card : ℝ≥0∞) - 1) * Φ.oscENNReal B =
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
  have hcard : (1 : ℝ≥0∞) ≤ (B.card : ℝ≥0∞) - 1 := by
    have : 2 ≤ B.card := Finset.one_lt_card.2 ⟨i, hiB, j, hjB, fun h ↦ hjΛ (h ▸ hiΛ)⟩
    refine ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top ?_
    rw [one_add_one_eq_two]
    exact_mod_cast this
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
      (((B : Finset I).card : ℝ≥0∞) - 1) * Φ.oscENNReal B ≠ ∞) :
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
  refine (ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal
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

/-! ### Dobrushin's coefficients -/

section Dobrushin

variable [MeasurableSpace E] [DecidableEq I] [Countable I] {ρ : Measure E} [SigmaFinite ρ]
  [NeZero ρ] (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

omit [SigmaFinite ρ] [NeZero ρ] [TopologicalSpace E] in
/-- The Boltzmann weight of the spin at one site is integrable, and the single-site law is the
exponential tilt of `ρ` by minus the energy. -/
private theorem singleSiteLaw_eq_tilted (hΦ : Φ.IsAdmissible ρ) (i : I) (ω : I → E) :
    Integrable (fun y ↦ Real.exp (-Φ.hamiltonian {i} (update ω i y))) ρ ∧
      Φ.singleSiteLaw ρ i ω = ρ.tilted fun y ↦ -Φ.hamiltonian {i} (update ω i y) := by
  have hm : AEStronglyMeasurable (fun y ↦ Real.exp (-Φ.hamiltonian {i} (update ω i y))) ρ :=
    (Real.measurable_exp.comp ((hΦ.measurable_hamiltonian {i}).comp
      (measurable_update ω)).neg).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[ρ] fun y ↦ Real.exp (-Φ.hamiltonian {i} (update ω i y)) :=
    ae_of_all _ fun _ ↦ (Real.exp_pos _).le
  have hZ : (Φ.partitionFunctionWith ρ {i} ω).toReal =
      ∫ y, Real.exp (-Φ.hamiltonian {i} (update ω i y)) ∂ρ := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm, partitionFunctionWith_singleton]
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩, ?_⟩
  · rw [← partitionFunctionWith_singleton]
    exact (hΦ.partitionFunctionWith_ne_top {i} ω).lt_top
  · simp only [singleSiteLaw_def, singleSiteDensity_def, hZ, Measure.tilted]

/-- **Dobrushin's coefficient of the specification of a potential, sharp form**: if the summed
oscillation `δ` of the energies of the sets containing both `i` and `j` is finite, then
`c_{ij} ≤ tanh (δ / 2)`. -/
theorem dobrushinCoeff_gibbsKernelWith_le_tanh (hΦ : Φ.IsAdmissible ρ) {i j : I}
    (h : ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B ≠ ∞) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j ≤ ENNReal.ofReal
      (Real.tanh ((∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B).toReal / 2)) := by
  set δ := ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B
  refine dobrushinCoeff_le fun ω ω' hω A hA ↦ ENNReal.ofReal_le_ofReal ?_
  have hmeas : Measurable fun x : (⊤ : Subshift Γ I E) ↦ x.val i :=
    (measurable_pi_apply i).comp measurable_subtypeVal
  have hlaw (ω : (⊤ : Subshift Γ I E)) : (gibbsKernelWith Γ hΦ {i} ω {x | x.val i ∈ A}).toReal =
      (ρ.tilted fun y ↦ -Φ.hamiltonian {i} (update ω.val i y)).real A := by
    rw [← (singleSiteLaw_eq_tilted hΦ i ω.val).2, measureReal_def,
      ← (map_gibbsKernelWith_singleton Γ hΦ i ω).1,
      Measure.map_apply hmeas hA]
    rfl
  -- changing the boundary condition at `j` moves the energy of the spin at `i` by at most `δ`
  have hH (y : E) : |Φ.hamiltonian {i} (update ω.val i y) -
      Φ.hamiltonian {i} (update ω'.val i y)| ≤ δ.toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal h).1
      ((ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal
        (s := {B | j ∈ B}) fun B _ hB ↦ Φ.dependsOn B fun k hk ↦ ?_).trans_eq ?_)
    · by_cases hki : k = i
      · simp [hki]
      · simp [update_of_ne hki, hω k fun hkj ↦ hB (hkj ▸ hk)]
    · exact (Equiv.subtypeEquivRight fun B : Finset I ↦ by simp).tsum_eq
        fun B : {B : Finset I // i ∈ B ∧ j ∈ B} ↦ Φ.oscENNReal B
  rw [hlaw, hlaw]
  refine (abs_tilted_real_sub_le_tanh (l := -δ.toReal) (u := δ.toReal)
    (singleSiteLaw_eq_tilted hΦ i _).1 (singleSiteLaw_eq_tilted hΦ i _).1
    (ae_of_all _ fun y ↦ ?_) A).trans_eq (by ring_nf)
  have := abs_le.1 (hH y)
  constructor <;> linarith [this.1, this.2]

/-- **Dobrushin's coefficient of the specification of a potential**: `c_{ij}` is at most half the
summed oscillations of the energies of the sets containing both `i` and `j`. -/
theorem dobrushinCoeff_gibbsKernelWith_le (hΦ : Φ.IsAdmissible ρ) (i j : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j ≤
      2⁻¹ * ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B := by
  rcases eq_or_ne (∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B) ∞ with h | h
  · rw [h, ENNReal.mul_top (by simp)]
    exact le_top
  · refine (dobrushinCoeff_gibbsKernelWith_le_tanh Γ hΦ h).trans ?_
    refine (ENNReal.ofReal_le_ofReal (Real.tanh_le_self (by positivity))).trans_eq ?_
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal h,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- **Dobrushin's row sums for a potential**: `∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`, since
`c_{ii} = 0` and each set `B ∋ i` contains `|B| - 1` sites `j ≠ i`. -/
theorem tsum_dobrushinCoeff_gibbsKernelWith_le (hΦ : Φ.IsAdmissible ρ) (i : I) :
    ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j ≤
      2⁻¹ * ∑' B : {B : Finset I // i ∈ B},
        (((B : Finset I).card : ℝ≥0∞) - 1) * Φ.oscENNReal B := by
  -- `c_{ij}` is at most half the sum of the oscillations over the sets `B ∋ i` with `j ∈ B \ {i}`
  have hj (j : I) : dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j ≤
      2⁻¹ * ∑' B : {B : Finset I // i ∈ B},
        if j ∈ (B : Finset I).erase i then Φ.oscENNReal B else 0 := by
    obtain rfl | hij := eq_or_ne j i
    · have hdiag := Specification.dobrushinCoeff_self (gibbsSpecificationWith Γ hΦ) j
      simp only [gibbsSpecificationWith_kernel] at hdiag
      rw [hdiag]
      exact bot_le
    refine (dobrushinCoeff_gibbsKernelWith_le Γ hΦ i j).trans_eq (congrArg _ ?_)
    refine (tsum_subtype {B : Finset I | i ∈ B ∧ j ∈ B} Φ.oscENNReal).trans (Eq.trans ?_
      (tsum_subtype {B : Finset I | i ∈ B}
        fun B ↦ if j ∈ B.erase i then Φ.oscENNReal B else 0).symm)
    refine tsum_congr fun B ↦ ?_
    by_cases hi : i ∈ B <;> by_cases hjB : j ∈ B <;>
      simp [hi, hjB, hij]
  refine (tsum_le_tsum hj).trans_eq ?_
  rw [ENNReal.tsum_mul_left, tsum_comm]
  refine congrArg _ (tsum_congr fun B ↦ ?_)
  have hc : (((B : Finset I).erase i).card : ℝ≥0∞) + 1 = (B : Finset I).card := by
    exact_mod_cast Finset.card_erase_add_one B.property
  rw [← hc, ENNReal.add_sub_cancel_right ENNReal.one_ne_top,
    tsum_eq_sum (s := (B : Finset I).erase i) fun j hj ↦ ite_eq_right hj,
    Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj, Finset.sum_const, nsmul_eq_mul]

/-- **Georgii's criterion for Dobrushin's condition**: if
`sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2`, the Gibbsian specification of `Φ` satisfies
`sup_i ∑_j c_{ij} < 1`. The one-site energies do not enter. -/
theorem iSup_tsum_dobrushinCoeff_gibbsKernelWith_lt_one (hΦ : Φ.IsAdmissible ρ)
    (hosc : ⨆ i, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card : ℝ≥0∞) - 1) * Φ.oscENNReal B < 2) :
    ⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j < 1 := by
  refine (iSup_mono fun i ↦ tsum_dobrushinCoeff_gibbsKernelWith_le Γ hΦ i).trans_lt ?_
  rw [← ENNReal.mul_iSup, mul_comm, ← div_eq_mul_inv]
  exact (ENNReal.div_lt_iff (by simp) (by simp)).2 (by simpa using hosc)

/-- **Quasilocality from the oscillations**: if `∑_{B ∋ i} (|B| - 1) δ(Φ_B)` is finite for every
site `i`, the Gibbsian specification of `Φ` is uniformly quasilocal. The one-site energies may be
unbounded. -/
theorem isUniformlyQuasilocal_gibbsSpecificationWith_of_oscENNReal (hΦ : Φ.IsAdmissible ρ)
    (hosc : ∀ i, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card : ℝ≥0∞) - 1) * Φ.oscENNReal B ≠ ∞) :
    (gibbsSpecificationWith Γ hΦ).IsUniformlyQuasilocal :=
  isUniformlyQuasilocal_gibbsSpecificationWith Γ hΦ fun _ ↦
    isQuasilocalFun_hamiltonian_of_oscENNReal fun i _ ↦ hosc i

end Dobrushin

end TauCeti.Potential
