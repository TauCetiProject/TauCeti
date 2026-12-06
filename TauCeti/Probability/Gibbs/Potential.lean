/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Potentials and their Hamiltonians

A *potential* on the configurations `I → S` (`TauCeti.Potential I S`) assigns to every finite set
`B` of sites an interaction energy `Φ_B : (I → S) → ℝ` which depends only on the spins in `B`
(Mathlib's `DependsOn`); the empty set has energy `0`. The Hamiltonian in a finite volume `Λ`
(`TauCeti.Potential.hamiltonian`) is the energy of all finite sets meeting `Λ`,
`H_Λ(ω) = ∑_{B ∩ Λ ≠ ∅} Φ_B(ω)`, the interaction across the boundary of `Λ` included. It is the
energy in the Boltzmann weight `exp (-H_Λ)` of the Gibbs distribution in `Λ`, evaluated at the
configurations `Function.updateFinset ω Λ ζ` equal to the boundary condition `ω` off `Λ`.
No structure on the spin space `S` is needed to state any of this.

A potential is absolutely summable (`TauCeti.Potential.IsAbsSummable`) when, at every site `i`,
`∑_{B ∋ i} ‖Φ_B‖∞ < ∞`, with the sup norm `‖Φ_B‖∞` given by `TauCeti.Potential.supNorm`.

## Main statements

* `TauCeti.Potential.IsAbsSummable.hasSum_hamiltonian`: for an absolutely summable potential
  with bounded energies the series defining `H_Λ(ω)` converges absolutely, and
  `TauCeti.Potential.IsAbsSummable.abs_hamiltonian_le` bounds it by `∑_{i ∈ Λ} ∑_{B ∋ i} ‖Φ_B‖∞`.
* `TauCeti.Potential.hamiltonian_eq_hamiltonian_add_tsum`: for `Λ ⊆ Δ`, `H_Δ` is `H_Λ` plus the
  energy of the sets meeting `Δ` but not `Λ`; so, when the series of `H_Δ` converges at every
  configuration, `H_Δ - H_Λ` does not depend on the spins in `Λ`
  (`TauCeti.Potential.dependsOn_hamiltonian_sub_hamiltonian`). This is the identity behind the
  consistency of the Gibbs distributions of a potential.
* `TauCeti.Potential.IsAbsSummable.exists_abs_hamiltonian_sub_le`: the Hamiltonian of an
  absolutely summable potential with bounded energies is quasilocal: for every `ε > 0` there is a
  finite `Δ` such that `H_Λ` moves by at most `ε` between configurations that agree on `Δ`.
  Over a discrete spin space the Hamiltonian is therefore continuous
  (`TauCeti.Potential.IsAbsSummable.continuous_hamiltonian`).
* `TauCeti.Potential.measurable_hamiltonian`: on countably many sites, the Hamiltonian of a
  potential with measurable energies is measurable when its series converges at every
  configuration.
* `TauCeti.Potential.measurable_apply`: over a countable spin space with measurable points, every
  energy is measurable.

## Implementation notes

The Hamiltonian is an unconditional sum (`tsum`) over the finite sets meeting `Λ`; it takes the
junk value `0` at a configuration where the series does not converge. The sup norm is a real
supremum, with the junk value `0` for an unbounded energy, so the results that need bounded
energies assume it; for a finite spin space every energy is bounded
(`TauCeti.Potential.bddAbove_range_abs_apply`).

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Definition (2.2), (2.6) and (2.11)–(2.13), pp. 27–29.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press (2017), Definition 6.14 and (6.24)–(6.25), p. 277.
-/

public section

open Filter Set Topology MeasureTheory

namespace TauCeti

/-- A potential on the configurations `I → S`: for each finite set `B` of sites an interaction
energy `Φ_B`, a real function of the configuration that depends only on the spins in `B`.
The empty set, which meets no volume and so contributes to no Hamiltonian, has energy `0`; as in
Georgii, a potential is thus determined by the energies of the nonempty sets (`Potential.ext`). -/
structure Potential (I S : Type*) where
  /-- The interaction energy `Φ_B` of the finite set `B`. -/
  toFun : Finset I → (I → S) → ℝ
  /-- The energy of `B` depends only on the spins in `B`. -/
  dependsOn' : ∀ B, DependsOn (toFun B) (B : Set I)
  /-- The empty set has energy `0`. -/
  toFun_empty' : toFun ∅ = 0

namespace Potential

variable {I S : Type*}

instance : FunLike (Potential I S) (Finset I) ((I → S) → ℝ) where
  coe := toFun
  coe_injective Φ Ψ h := by cases Φ; cases Ψ; congr

variable (Φ : Potential I S)

@[simp]
theorem toFun_eq_coe : Φ.toFun = ⇑Φ :=
  (rfl)

@[simp]
theorem coe_mk (f : Finset I → (I → S) → ℝ) (hf : ∀ B, DependsOn (f B) (B : Set I))
    (hf₀ : f ∅ = 0) : ⇑(⟨f, hf, hf₀⟩ : Potential I S) = f :=
  (rfl)

/-- The energy of `B` depends only on the spins in `B`. -/
theorem dependsOn (B : Finset I) : DependsOn (Φ B) (B : Set I) :=
  Φ.dependsOn' B

/-- The empty set has energy `0`. -/
@[simp]
theorem apply_empty : Φ ∅ = 0 :=
  Φ.toFun_empty'

/-- Two potentials are equal when the energies of all nonempty sets agree. -/
@[ext]
theorem ext {Φ Ψ : Potential I S} (h : ∀ B : Finset I, B.Nonempty → ∀ ω, Φ B ω = Ψ B ω) :
    Φ = Ψ := by
  refine DFunLike.ext _ _ fun B ↦ ?_
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp
  · exact funext (h B hB)

/-! ### The sup norm and absolute summability -/

/-- The sup norm `‖Φ_B‖∞ = sup_ω |Φ_B(ω)|` of the energy of `B`. It is the junk value `0` when
the energy is unbounded. -/
noncomputable def supNorm (B : Finset I) : ℝ :=
  ⨆ ω, |Φ B ω|

theorem supNorm_def (B : Finset I) : Φ.supNorm B = ⨆ ω, |Φ B ω| :=
  (rfl)

theorem supNorm_nonneg (B : Finset I) : 0 ≤ Φ.supNorm B :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem abs_apply_le_supNorm {B : Finset I} (hB : BddAbove (range fun ω ↦ |Φ B ω|))
    (ω : I → S) : |Φ B ω| ≤ Φ.supNorm B :=
  le_ciSup hB ω

theorem supNorm_le {B : Finset I} {c : ℝ} (hc : 0 ≤ c) (h : ∀ ω, |Φ B ω| ≤ c) :
    Φ.supNorm B ≤ c :=
  Real.iSup_le h hc

/-- Over a finite spin space every energy is bounded, since it is a function of the finitely many
spins in its set. -/
theorem bddAbove_range_abs_apply [Finite S] (B : Finset I) :
    BddAbove (range fun ω ↦ |Φ B ω|) := by
  obtain ⟨g, hg⟩ := dependsOn_iff_exists_comp.mp (Φ.dependsOn B)
  refine ((finite_range fun ζ ↦ |g ζ|).subset ?_).bddAbove
  rintro _ ⟨ω, rfl⟩
  exact ⟨(B : Set I).domRestrict ω, by simp [hg]⟩

/-- A potential is absolutely summable when, at every site `i`, the sup norms of the energies of
the finite sets containing `i` are summable: `∑_{B ∋ i} ‖Φ_B‖∞ < ∞`. -/
def IsAbsSummable : Prop :=
  ∀ i : I, Summable fun B : {B : Finset I | i ∈ B} ↦ Φ.supNorm B

theorem isAbsSummable_iff :
    Φ.IsAbsSummable ↔ ∀ i : I, Summable fun B : {B : Finset I | i ∈ B} ↦ Φ.supNorm B :=
  Iff.rfl

/-! ### The oscillation and multiples of a potential -/

/-- The oscillation `δ(Φ_B) = sup_{ω, η} |Φ_B(ω) - Φ_B(η)|` of the energy of `B`. It is the junk
value `0` when the energy is unbounded. -/
noncomputable def osc (B : Finset I) : ℝ :=
  ⨆ (ω : I → S) (η : I → S), |Φ B ω - Φ B η|

theorem osc_def (B : Finset I) : Φ.osc B = ⨆ (ω : I → S) (η : I → S), |Φ B ω - Φ B η| :=
  (rfl)

theorem osc_nonneg (B : Finset I) : 0 ≤ Φ.osc B :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem abs_sub_le_osc {B : Finset I} (hB : BddAbove (range fun ω ↦ |Φ B ω|)) (ω η : I → S) :
    |Φ B ω - Φ B η| ≤ Φ.osc B := by
  obtain ⟨M, hM⟩ := hB
  have hle (ω η : I → S) : |Φ B ω - Φ B η| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [hM (mem_range_self ω), hM (mem_range_self η)])
  refine le_ciSup_of_le ⟨2 * M, ?_⟩ ω
    (le_ciSup (f := fun η ↦ |Φ B ω - Φ B η|) ⟨2 * M, ?_⟩ η)
  · rintro _ ⟨ω, rfl⟩
    exact Real.iSup_le (hle ω) ((abs_nonneg _).trans (hle ω ω))
  · rintro _ ⟨η, rfl⟩
    exact hle ω η

theorem osc_le {B : Finset I} {c : ℝ} (hc : 0 ≤ c) (h : ∀ ω η, |Φ B ω - Φ B η| ≤ c) :
    Φ.osc B ≤ c :=
  Real.iSup_le (fun ω ↦ Real.iSup_le (h ω) hc) hc

/-- The oscillation of an energy is at most twice its sup norm. -/
theorem osc_le_two_mul_supNorm (B : Finset I) : Φ.osc B ≤ 2 * Φ.supNorm B := by
  by_cases hB : BddAbove (range fun ω ↦ |Φ B ω|)
  · refine Φ.osc_le (by linarith [Φ.supNorm_nonneg B]) fun ω η ↦ (abs_sub _ _).trans ?_
    linarith [Φ.abs_apply_le_supNorm hB ω, Φ.abs_apply_le_supNorm hB η]
  · -- An unbounded energy has unbounded differences, so its oscillation is the junk value `0`.
    have h₀ (ω : I → S) : ⨆ η, |Φ B ω - Φ B η| = 0 := by
      refine Real.iSup_of_not_bddAbove fun ⟨M, hM⟩ ↦ hB ⟨M + |Φ B ω|, ?_⟩
      rintro _ ⟨η, rfl⟩
      linarith [hM (mem_range_self η), abs_sub_abs_le_abs_sub (Φ B η) (Φ B ω),
        abs_sub_comm (Φ B ω) (Φ B η)]
    simp only [osc_def, h₀, Real.iSup_const_zero]
    linarith [Φ.supNorm_nonneg B]

/-- The potential `β Φ`, with energies `β Φ_B`: the potential `Φ` at inverse temperature `β`. -/
def smul (β : ℝ) : Potential I S where
  toFun B ω := β * Φ B ω
  dependsOn' B _ _ h := congrArg (β * ·) (Φ.dependsOn B h)
  toFun_empty' := funext fun _ ↦ by simp

@[simp]
theorem smul_apply (β : ℝ) (B : Finset I) (ω : I → S) : Φ.smul β B ω = β * Φ B ω :=
  (rfl)

theorem supNorm_smul (β : ℝ) (B : Finset I) : (Φ.smul β).supNorm B = |β| * Φ.supNorm B := by
  simp only [supNorm_def, smul_apply, abs_mul, Real.mul_iSup_of_nonneg (abs_nonneg β)]

theorem osc_smul (β : ℝ) (B : Finset I) : (Φ.smul β).osc B = |β| * Φ.osc B := by
  simp only [osc_def, smul_apply, ← mul_sub, abs_mul, Real.mul_iSup_of_nonneg (abs_nonneg β)]

variable {Φ} in
theorem IsAbsSummable.smul (hΦ : Φ.IsAbsSummable) (β : ℝ) : (Φ.smul β).IsAbsSummable :=
  fun i ↦ by simpa only [supNorm_smul] using (hΦ i).mul_left |β|

/-! ### The Hamiltonian -/

/-- The Hamiltonian `H_Λ(ω) = ∑_{B ∩ Λ ≠ ∅} Φ_B(ω)` in the finite volume `Λ`: the energy of all
finite sets of sites meeting `Λ`. It is an unconditional sum, `0` where the series does not
converge. -/
noncomputable def hamiltonian (Λ : Finset I) (ω : I → S) : ℝ :=
  ∑' B : {B : Finset I | ¬Disjoint B Λ}, Φ B ω

theorem hamiltonian_def (Λ : Finset I) (ω : I → S) :
    Φ.hamiltonian Λ ω = ∑' B : {B : Finset I | ¬Disjoint B Λ}, Φ B ω :=
  (rfl)

@[simp]
theorem hamiltonian_empty (ω : I → S) : Φ.hamiltonian ∅ ω = 0 := by
  simp [hamiltonian_def]

variable {Φ}

/-- The sum over `i ∈ Λ` of the sup norms of the energies of the sets containing `i`, as a function
of the set, dominates the sup norms of the sets meeting `Λ`. -/
private theorem summable_sum_indicator_supNorm (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    Summable fun B : Finset I ↦ ∑ i ∈ Λ, {B : Finset I | i ∈ B}.indicator Φ.supNorm B :=
  summable_sum fun i _ ↦ summable_subtype_iff_indicator.mp (hΦ i)

private theorem supNorm_le_sum_indicator {Λ B : Finset I} (hB : ¬Disjoint B Λ) :
    Φ.supNorm B ≤ ∑ i ∈ Λ, {B : Finset I | i ∈ B}.indicator Φ.supNorm B := by
  obtain ⟨i, hiB, hiΛ⟩ := Finset.not_disjoint_iff.mp hB
  calc Φ.supNorm B = {B : Finset I | i ∈ B}.indicator Φ.supNorm B :=
        (indicator_of_mem (s := {B : Finset I | i ∈ B}) hiB _).symm
    _ ≤ _ := Finset.single_le_sum (f := fun j ↦ {B : Finset I | j ∈ B}.indicator Φ.supNorm B)
        (fun j _ ↦ indicator_nonneg (fun _ _ ↦ Φ.supNorm_nonneg _) _) hiΛ

/-- For an absolutely summable potential, the sup norms of the energies of the sets meeting a
finite volume are summable. -/
theorem IsAbsSummable.summable_supNorm (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ.supNorm B :=
  Summable.of_nonneg_of_le (fun _ ↦ Φ.supNorm_nonneg _)
    (fun B ↦ supNorm_le_sum_indicator B.property) ((summable_sum_indicator_supNorm hΦ Λ).subtype _)

/-- For an absolutely summable potential with bounded energies, the series defining the
Hamiltonian converges (absolutely) to it. -/
theorem IsAbsSummable.hasSum_hamiltonian (hΦ : Φ.IsAbsSummable)
    (hb : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|)) (Λ : Finset I) (ω : I → S) :
    HasSum (fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B ω) (Φ.hamiltonian Λ ω) :=
  (Summable.of_norm_bounded (hΦ.summable_supNorm Λ) fun B ↦
    (Real.norm_eq_abs _).le.trans (Φ.abs_apply_le_supNorm (hb B) ω)).hasSum

/-- The Hamiltonian in `Λ` of an absolutely summable potential with bounded energies is bounded by
`∑_{i ∈ Λ} ∑_{B ∋ i} ‖Φ_B‖∞`. -/
theorem IsAbsSummable.abs_hamiltonian_le (hΦ : Φ.IsAbsSummable)
    (hb : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|)) (Λ : Finset I) (ω : I → S) :
    |Φ.hamiltonian Λ ω| ≤ ∑ i ∈ Λ, ∑' B : {B : Finset I | i ∈ B}, Φ.supNorm B := by
  have hg := summable_sum_indicator_supNorm hΦ Λ
  calc |Φ.hamiltonian Λ ω|
      ≤ ∑' B : {B : Finset I | ¬Disjoint B Λ}, Φ.supNorm B :=
        (hΦ.hasSum_hamiltonian hb Λ ω).norm_le_of_bounded (hΦ.summable_supNorm Λ).hasSum
          fun B ↦ Φ.abs_apply_le_supNorm (hb B) ω
    _ ≤ ∑' B : {B : Finset I | ¬Disjoint B Λ},
          ∑ i ∈ Λ, {B : Finset I | i ∈ B}.indicator Φ.supNorm B :=
        (hΦ.summable_supNorm Λ).tsum_le_tsum (fun B ↦ supNorm_le_sum_indicator B.property)
          (hg.subtype _)
    _ ≤ ∑' B, ∑ i ∈ Λ, {B : Finset I | i ∈ B}.indicator Φ.supNorm B :=
        hg.tsum_subtype_le _ _ fun B ↦
          Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ Φ.supNorm_nonneg _) _
    _ = ∑ i ∈ Λ, ∑' B : {B : Finset I | i ∈ B}, Φ.supNorm B := by
        rw [Summable.tsum_finsetSum fun i _ ↦ summable_subtype_iff_indicator.mp (hΦ i)]
        simp_rw [tsum_subtype]

/-- Changing a configuration only at the site `j` changes the Hamiltonian in `Λ` of an absolutely
summable potential by at most the summed oscillations of the energies of the sets that meet `Λ`
and contain `j`, assuming bounded energies only for sets meeting `Λ`. -/
theorem IsAbsSummable.abs_hamiltonian_sub_le_tsum_osc (hΦ : Φ.IsAbsSummable)
    (Λ : Finset I) (hb : ∀ B, ¬Disjoint B Λ → BddAbove (range fun ω ↦ |Φ B ω|))
    {j : I} {ω η : I → S}
    (h : ∀ k, k ≠ j → ω k = η k) :
    |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤
      ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ j ∈ B}, Φ.osc B := by
  set T := {B : Finset I | ¬Disjoint B Λ}
  have hs (x : I → S) : HasSum (fun B : T ↦ Φ B x) (Φ.hamiltonian Λ x) :=
    (Summable.of_norm_bounded (hΦ.summable_supNorm Λ) fun B ↦
      (Real.norm_eq_abs _).le.trans (Φ.abs_apply_le_supNorm (hb B B.property) x)).hasSum
  have hg : Summable fun B : T ↦ {B : Finset I | j ∈ B}.indicator Φ.osc B :=
    Summable.of_nonneg_of_le (fun _ ↦ indicator_nonneg (fun _ _ ↦ Φ.osc_nonneg _) _)
      (fun B ↦ (indicator_le_self' (fun _ _ ↦ Φ.osc_nonneg _) (B : Finset I)).trans
        (Φ.osc_le_two_mul_supNorm _)) ((hΦ.summable_supNorm Λ).mul_left 2)
  calc |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η|
      ≤ ∑' B : T, {B : Finset I | j ∈ B}.indicator Φ.osc B := by
        refine ((hs ω).sub (hs η)).norm_le_of_bounded hg.hasSum fun B ↦ ?_
        by_cases hjB : j ∈ (B : Finset I)
        · rw [indicator_of_mem (s := {B : Finset I | j ∈ B}) hjB]
          exact Φ.abs_sub_le_osc (hb B B.property) ω η
        · rw [Φ.dependsOn B fun k hk ↦ h k (ne_of_mem_of_not_mem hk hjB), sub_self]
          exact (norm_zero (E := ℝ)).le.trans (indicator_nonneg (fun _ _ ↦ Φ.osc_nonneg _) _)
    _ = ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ j ∈ B}, Φ.osc B := by
        rw [tsum_subtype T, indicator_indicator]
        exact (tsum_subtype (T ∩ {B : Finset I | j ∈ B}) Φ.osc).symm

variable (Φ)

/-- For `Λ ⊆ Δ`, the Hamiltonian in `Δ` is the Hamiltonian in `Λ` plus the energy of the sets
meeting `Δ` but not `Λ`, wherever the series of `H_Δ` converges. -/
theorem hamiltonian_eq_hamiltonian_add_tsum {Λ Δ : Finset I} (hΛΔ : Λ ⊆ Δ) {ω : I → S}
    (h : Summable fun B : {B : Finset I | ¬Disjoint B Δ} ↦ Φ B ω) :
    Φ.hamiltonian Δ ω = Φ.hamiltonian Λ ω +
      ∑' B : {B : Finset I | ¬Disjoint B Δ ∧ Disjoint B Λ}, Φ B ω := by
  set s := {B : Finset I | ¬Disjoint B Λ}
  set t := {B : Finset I | ¬Disjoint B Δ ∧ Disjoint B Λ}
  have hst : {B : Finset I | ¬Disjoint B Δ} = s ∪ t := by
    ext B
    have := fun h : Disjoint B Δ ↦ h.mono_right hΛΔ
    simp only [s, t, mem_ofPred_eq, mem_union]
    tauto
  rw [hst] at h
  have hs : Summable fun B : s ↦ Φ B ω := h.comp_injective (inclusion_injective subset_union_left)
  have ht : Summable fun B : t ↦ Φ B ω := h.comp_injective (inclusion_injective subset_union_right)
  rw [hamiltonian_def, hamiltonian_def, hst]
  have hd : Disjoint s t := disjoint_left.mpr fun B (hB : B ∈ s) (hB' : B ∈ t) ↦ hB hB'.2
  exact Summable.tsum_union_of_disjoint (f := fun B ↦ Φ B ω) hd hs ht

/-- For `Λ ⊆ Δ`, the difference `H_Δ - H_Λ` does not depend on the spins in `Λ`, provided the
series of `H_Δ` converges at every configuration. -/
theorem dependsOn_hamiltonian_sub_hamiltonian {Λ Δ : Finset I} (hΛΔ : Λ ⊆ Δ)
    (h : ∀ ω, Summable fun B : {B : Finset I | ¬Disjoint B Δ} ↦ Φ B ω) :
    DependsOn (fun ω ↦ Φ.hamiltonian Δ ω - Φ.hamiltonian Λ ω) (Λ : Set I)ᶜ := by
  intro ω η hωη
  simp only [Φ.hamiltonian_eq_hamiltonian_add_tsum hΛΔ (h _), add_sub_cancel_left]
  exact tsum_congr fun B ↦ Φ.dependsOn B fun i hi ↦
    hωη i fun hiΛ ↦ Finset.disjoint_left.mp B.property.right hi hiΛ

variable {Φ}

/-- The Hamiltonian of an absolutely summable potential with bounded energies is quasilocal: for
every `ε > 0` there is a finite set `Δ` of sites such that `H_Λ` moves by at most `ε` between
configurations that agree on `Δ`. -/
theorem IsAbsSummable.exists_abs_hamiltonian_sub_le (hΦ : Φ.IsAbsSummable)
    (hb : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|)) (Λ : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ : Finset I, ∀ ω η : I → S, (∀ i ∈ Δ, ω i = η i) →
      |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤ ε := by
  classical
  set s := {B : Finset I | ¬Disjoint B Λ}
  set g := s.indicator Φ.supNorm
  have hg : Summable g := summable_subtype_iff_indicator.mp (hΦ.summable_supNorm Λ)
  -- A finite family `F` of sets carries all but `ε / 2` of the sup norms: an unconditional
  -- `HasSum` is convergence of the finite partial sums along `atTop`.
  obtain ⟨F, hF⟩ :=
    ((tendsto_order.1 hg.hasSum).1 (∑' B, g B - ε / 2) (by linarith)).exists
  have hF' : ∑' B : ↥((F : Set (Finset I))ᶜ), g B < ε / 2 := by
    linarith [hg.sum_add_tsum_compl (s := F)]
  refine ⟨F.sup id, fun ω η hωη ↦ ?_⟩
  -- The energies of the sets in `F` agree at `ω` and `η`, and the others differ by at most twice
  -- their sup norms.
  have hbound : ∀ B, ‖s.indicator (Φ · ω) B - s.indicator (Φ · η) B‖ ≤
      (F : Set (Finset I))ᶜ.indicator (fun B ↦ 2 * g B) B := by
    intro B
    by_cases hBF : B ∈ F
    · have : Φ B ω = Φ B η := Φ.dependsOn B fun i hi ↦ hωη i (Finset.mem_sup.mpr ⟨B, hBF, hi⟩)
      rw [indicator_of_notMem (s := (F : Set (Finset I))ᶜ) (by simpa using hBF), norm_le_zero_iff,
        sub_eq_zero]
      simp only [indicator_apply, this]
    · by_cases hB : B ∈ s
      · have h₁ := Φ.abs_apply_le_supNorm (hb B) ω
        have h₂ := Φ.abs_apply_le_supNorm (hb B) η
        simp only [Real.norm_eq_abs, indicator_of_mem hB, g,
          indicator_of_mem (s := (F : Set (Finset I))ᶜ) (by simpa using hBF)]
        exact (abs_sub _ _).trans (by linarith)
      · simp only [indicator_of_notMem hB, sub_self, norm_zero]
        exact indicator_nonneg (fun B _ ↦ mul_nonneg zero_le_two
          (indicator_nonneg (fun _ _ ↦ Φ.supNorm_nonneg _) _)) _
  have hsum : HasSum (fun B ↦ s.indicator (Φ · ω) B - s.indicator (Φ · η) B)
      (Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η) := by
    have := (hasSum_subtype_iff_indicator (s := s) (f := fun B ↦ Φ B ω - Φ B η)).mp
      ((hΦ.hasSum_hamiltonian hb Λ ω).sub (hΦ.hasSum_hamiltonian hb Λ η))
    rwa [indicator_sub] at this
  have hc : HasSum ((F : Set (Finset I))ᶜ.indicator fun B ↦ 2 * g B)
      (2 * ∑' B : ↥((F : Set (Finset I))ᶜ), g B) :=
    hasSum_subtype_iff_indicator.mp ((hg.subtype _).hasSum.mul_left 2)
  have := hsum.norm_le_of_bounded hc hbound
  rw [Real.norm_eq_abs] at this
  linarith

/-- Over a discrete spin space, the Hamiltonian of an absolutely summable potential with bounded
energies is a continuous function of the configuration: by quasilocality it moves by at most `ε`
on the open set of configurations agreeing with a given one on a large enough finite set. -/
theorem IsAbsSummable.continuous_hamiltonian [TopologicalSpace S] [DiscreteTopology S]
    (hΦ : Φ.IsAbsSummable) (hb : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|)) (Λ : Finset I) :
    Continuous (Φ.hamiltonian Λ) := by
  refine Metric.continuous_iff'.2 fun ω ε hε ↦ ?_
  obtain ⟨Δ, hΔ⟩ := hΦ.exists_abs_hamiltonian_sub_le hb Λ (half_pos hε)
  have hev : ∀ i ∈ Δ, ∀ᶠ η : I → S in 𝓝 ω, η i = ω i := fun i _ ↦
    (continuous_apply i).continuousAt.eventually_mem ((isOpen_discrete {ω i}).mem_nhds rfl)
  filter_upwards [(Δ.eventually_all).2 hev] with η hη
  rw [Real.dist_eq]
  exact (hΔ η ω hη).trans_lt (half_lt_self hε)

variable (Φ) in
/-- Over a countable spin space in which points are measurable, every energy is measurable, since
it is a function of the finitely many spins in its set. -/
theorem measurable_apply [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (B : Finset I) : Measurable (Φ B) := by
  obtain ⟨g, hg⟩ := dependsOn_iff_exists_comp.mp (Φ.dependsOn B)
  rw [hg]
  exact (measurable_of_countable g).comp (Set.measurable_restrict _)

/-- On countably many sites, the Hamiltonian of a potential with measurable energies is measurable
when its series converges at every configuration. -/
theorem measurable_hamiltonian [MeasurableSpace S] [Countable I] (hm : ∀ B, Measurable (Φ B))
    {Λ : Finset I} (h : ∀ ω, Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B ω) :
    Measurable (Φ.hamiltonian Λ) :=
  measurable_of_tendsto_metrizable' (f := fun (t : Finset {B : Finset I | ¬Disjoint B Λ}) ω ↦
      ∑ B ∈ t, Φ B ω) atTop (fun t ↦ Finset.measurable_sum t fun B _ ↦ hm B)
    (tendsto_pi_nhds.mpr fun ω ↦ by
      -- an unconditional `HasSum` is convergence of the finite partial sums along `atTop`
      rw [hamiltonian_def]
      exact (h ω).hasSum)

end Potential

end TauCeti
