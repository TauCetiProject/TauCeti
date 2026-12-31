/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.Probability.Gibbs.Quasilocal
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.Topology.Algebra.InfiniteSum.Basic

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
The oscillation `TauCeti.Potential.osc` is the diameter of the energy range, and
`TauCeti.Potential.smul` forms the potential `βΦ` with energies `β * Φ_B`. The extended
oscillation `TauCeti.Potential.oscENNReal` is the extended diameter `Metric.ediam` of the energy
range, in `ℝ≥0∞`, where an unbounded energy has oscillation `∞`; it is what Dobrushin-type
criteria for potentials with an unbounded self-energy are stated with.

## Main statements

* `TauCeti.Potential.IsAbsSummable.hasSum_hamiltonian`: for an absolutely summable potential
  with bounded energies the series defining `H_Λ(ω)` converges absolutely, and
  `TauCeti.Potential.IsAbsSummable.abs_hamiltonian_le` bounds it by `∑_{i ∈ Λ} ∑_{B ∋ i} ‖Φ_B‖∞`.
* `TauCeti.Potential.abs_hamiltonian_sub_le_tsum_osc`: changing only the spin at `j` changes
  `H_Λ` by at most the summed oscillations of the sets meeting `Λ` and containing `j`, assuming
  bounded energies and summable oscillations for those sets;
  it is derived from `TauCeti.Potential.ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal`, the same
  bound in `ℝ≥0∞` with extended oscillations and no hypothesis.
* `TauCeti.Potential.oscENNReal_eq_ofReal_osc`, `TauCeti.Potential.oscENNReal_eq_top_iff`: the
  extended oscillation is the real one for a bounded energy, and `∞` exactly for an unbounded one.
* `TauCeti.Potential.hamiltonian_eq_hamiltonian_add_tsum`: for `Λ ⊆ Δ`, `H_Δ` is `H_Λ` plus the
  energy of the sets meeting `Δ` but not `Λ`; so, when the series of `H_Δ` converges at every
  configuration, `H_Δ - H_Λ` does not depend on the spins in `Λ`
  (`TauCeti.Potential.dependsOn_hamiltonian_sub_hamiltonian`). This is the identity behind the
  consistency of the Gibbs distributions of a potential.
* `TauCeti.Potential.hamiltonian_smul_finset`: the Hamiltonians of a potential invariant under a
  group acting on the sites are covariant.
* `TauCeti.Potential.IsAbsSummable.isQuasilocalFun_hamiltonian`: the Hamiltonian of an
  absolutely summable potential is quasilocal (`TauCeti.IsQuasilocalFun`) if the energies of
  interactions crossing the boundary of `Λ` are bounded. In particular,
  for every `ε > 0` there is a finite `Δ` such that `H_Λ` moves by at most `ε` between
  configurations that agree on `Δ`.
  Over a discrete spin space the Hamiltonian is therefore continuous
  (`TauCeti.Potential.IsAbsSummable.continuous_hamiltonian`).
  `TauCeti.Potential.isQuasilocalFun_hamiltonian_of_oscENNReal` gives quasilocality of `H_Λ`
  when the oscillations of the sets crossing the boundary of `Λ` have finite sum. Energies
  inside `Λ` may be unbounded.
* `TauCeti.Potential.measurable_hamiltonian`: on countably many sites, the Hamiltonian of a
  potential with measurable energies is measurable when its series converges at every
  configuration.
* `TauCeti.Potential.measurable_apply`: over a countable spin space with measurable points, every
  energy is measurable.

## Implementation notes

The Hamiltonian is an unconditional sum (`tsum`) over the finite sets meeting `Λ`; it takes the
junk value `0` at a configuration where the series does not converge. The sup norm is a real
supremum, with the junk value `0` for an unbounded energy, so the results that need bounded
energies assume it. The oscillation is defined using `Metric.diam` and also takes the junk value
`0` for an unbounded energy. For a finite spin space every energy is bounded
(`TauCeti.Potential.bddAbove_range_abs_apply`).

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Definition (2.2), (2.6) and (2.11)–(2.13), pp. 27–29.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press (2017), Definition 6.14 and (6.24)–(6.25), p. 277.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal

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

variable {Φ} in
/-- Summability with weight `|B| - 1` implies absolute summability, since only the singleton
at each site has weight less than one. -/
theorem isAbsSummable_of_weighted_summable
    (hsum : ∀ i : I, Summable fun B : {B : Finset I // i ∈ B} ↦
      (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B) :
    Φ.IsAbsSummable := by
  rw [isAbsSummable_iff]
  intro i
  refine (hsum i).of_norm_bounded_eventually ?_
  refine (Filter.eventually_cofinite_ne (⟨{i}, by simp⟩ : {B : Finset I // i ∈ B})).mono
    fun B hB ↦ ?_
  have hc : 2 ≤ B.val.card :=
    ((Finset.eq_singleton_or_nontrivial B.property).resolve_left
      fun h ↦ hB (Subtype.ext h)).two_le_card
  rw [Real.norm_of_nonneg (Φ.supNorm_nonneg B)]
  exact le_mul_of_one_le_left (Φ.supNorm_nonneg B)
    (le_sub_iff_add_le.mpr (by norm_num; exact_mod_cast hc))

/-! ### The oscillation and multiples of a potential -/

/-- The oscillation `δ(Φ_B) = sup_{ω, η} |Φ_B(ω) - Φ_B(η)|` of the energy of `B`. It is the junk
value `0` when the energy is unbounded. -/
noncomputable def osc (B : Finset I) : ℝ :=
  Metric.diam (range (Φ B))

theorem osc_def (B : Finset I) : Φ.osc B = Metric.diam (range (Φ B)) :=
  (rfl)

theorem osc_nonneg (B : Finset I) : 0 ≤ Φ.osc B :=
  Metric.diam_nonneg

@[simp]
theorem osc_empty : Φ.osc ∅ = 0 := by
  apply Metric.diam_subsingleton
  rintro _ ⟨ω, rfl⟩ _ ⟨η, rfl⟩
  simp

/-- An unbounded absolute energy has oscillation zero, the diameter's junk value. -/
theorem osc_of_not_bddAbove {B : Finset I} (hB : ¬BddAbove (range fun ω ↦ |Φ B ω|)) :
    Φ.osc B = 0 :=
  Metric.diam_eq_zero_of_unbounded (mt (isBounded_range_iff_bddAbove_norm (f := Φ B)).1 hB)

theorem abs_sub_le_osc {B : Finset I} (hB : BddAbove (range fun ω ↦ |Φ B ω|)) (ω η : I → S) :
    |Φ B ω - Φ B η| ≤ Φ.osc B :=
  Metric.dist_le_diam_of_mem ((isBounded_range_iff_bddAbove_norm (f := Φ B)).2 hB)
    (mem_range_self ω) (mem_range_self η)

theorem osc_le {B : Finset I} {c : ℝ} (hc : 0 ≤ c) (h : ∀ ω η, |Φ B ω - Φ B η| ≤ c) :
    Φ.osc B ≤ c := by
  apply Metric.diam_le_of_forall_dist_le hc
  rintro _ ⟨ω, rfl⟩ _ ⟨η, rfl⟩
  exact h ω η

/-- The oscillation of an energy is at most twice its sup norm. -/
theorem osc_le_two_mul_supNorm (B : Finset I) : Φ.osc B ≤ 2 * Φ.supNorm B := by
  by_cases hB : BddAbove (range fun ω ↦ |Φ B ω|)
  · apply Metric.diam_le_of_subset_closedBall (Φ.supNorm_nonneg B) (x := (0 : ℝ))
    rintro _ ⟨ω, rfl⟩
    simpa [Metric.mem_closedBall, Real.dist_eq] using Φ.abs_apply_le_supNorm hB ω
  · rw [Φ.osc_of_not_bddAbove hB]
    exact mul_nonneg (by norm_num) (Φ.supNorm_nonneg B)

/-- The potential `β Φ`, with energies `β Φ_B`: the potential `Φ` at inverse temperature `β`. -/
def smul (β : ℝ) : Potential I S where
  toFun B ω := β * Φ B ω
  dependsOn' B _ _ h := congrArg (β * ·) (Φ.dependsOn B h)
  toFun_empty' := funext fun _ ↦ by simp

@[simp]
theorem smul_apply (β : ℝ) (B : Finset I) (ω : I → S) : Φ.smul β B ω = β * Φ B ω :=
  (rfl)

@[simp]
theorem supNorm_smul (β : ℝ) (B : Finset I) : (Φ.smul β).supNorm B = |β| * Φ.supNorm B := by
  simp only [supNorm_def, smul_apply, abs_mul, Real.mul_iSup_of_nonneg (abs_nonneg β)]

@[simp]
theorem osc_smul (β : ℝ) (B : Finset I) : (Φ.smul β).osc B = |β| * Φ.osc B := by
  have hfun : (Φ.smul β) B = fun ω ↦ β • Φ B ω := funext fun ω ↦ Φ.smul_apply β B ω
  rw [osc_def, osc_def, hfun, Set.range_smul, diam_smul₀, Real.norm_eq_abs]

variable {Φ} in
theorem IsAbsSummable.smul (hΦ : Φ.IsAbsSummable) (β : ℝ) : (Φ.smul β).IsAbsSummable :=
  fun i ↦ by simpa only [supNorm_smul] using (hΦ i).mul_left |β|

/-! ### The extended oscillation -/

/-- The oscillation `δ(Φ_B) = sup_{ω, η} (Φ_B(ω) - Φ_B(η))` of the energy of `B` in `ℝ≥0∞`: the
extended diameter `Metric.ediam` of the energy range, whose diameter is the real oscillation. It
is `∞` exactly when the energy is unbounded (`TauCeti.Potential.oscENNReal_eq_top_iff`), and the
real oscillation `TauCeti.Potential.osc` otherwise
(`TauCeti.Potential.oscENNReal_eq_ofReal_osc`). -/
noncomputable def oscENNReal (B : Finset I) : ℝ≥0∞ :=
  Metric.ediam (range (Φ B))

theorem oscENNReal_def (B : Finset I) : Φ.oscENNReal B = Metric.ediam (range (Φ B)) :=
  (rfl)

theorem ofReal_abs_sub_le_oscENNReal (B : Finset I) (ω η : I → S) :
    ENNReal.ofReal |Φ B ω - Φ B η| ≤ Φ.oscENNReal B := by
  rw [← Real.dist_eq, ← edist_dist]
  exact Metric.edist_le_ediam_of_mem (mem_range_self ω) (mem_range_self η)

theorem ofReal_sub_le_oscENNReal (B : Finset I) (ω η : I → S) :
    ENNReal.ofReal (Φ B ω - Φ B η) ≤ Φ.oscENNReal B :=
  (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (Φ.ofReal_abs_sub_le_oscENNReal B ω η)

theorem oscENNReal_le {B : Finset I} {a : ℝ≥0∞}
    (h : ∀ ω η, ENNReal.ofReal (Φ B ω - Φ B η) ≤ a) : Φ.oscENNReal B ≤ a := by
  refine Metric.ediam_le ?_
  rintro _ ⟨ω, rfl⟩ _ ⟨η, rfl⟩
  rw [edist_dist, Real.dist_eq, abs_eq_max_neg, ENNReal.ofReal_max, neg_sub]
  exact max_le (h ω η) (h η ω)

@[simp]
theorem oscENNReal_empty : Φ.oscENNReal ∅ = 0 := by
  apply Metric.ediam_subsingleton
  rintro _ ⟨ω, rfl⟩ _ ⟨η, rfl⟩
  simp

/-- The real oscillation is the extended oscillation in `ℝ`, with `∞` sent to the junk value `0`. -/
@[simp]
theorem toReal_oscENNReal (B : Finset I) : (Φ.oscENNReal B).toReal = Φ.osc B :=
  (rfl)

/-- The extended oscillation is infinite exactly when the energy is unbounded. -/
theorem oscENNReal_eq_top_iff {B : Finset I} :
    Φ.oscENNReal B = ∞ ↔ ¬BddAbove (range fun ω ↦ |Φ B ω|) := by
  rw [oscENNReal_def, Metric.ediam_eq_top_iff_unbounded]
  exact not_congr isBounded_range_iff_bddAbove_norm

/-- For a bounded energy the extended oscillation is the real oscillation. -/
theorem oscENNReal_eq_ofReal_osc {B : Finset I} (hB : BddAbove (range fun ω ↦ |Φ B ω|)) :
    Φ.oscENNReal B = ENNReal.ofReal (Φ.osc B) := by
  rw [← toReal_oscENNReal, ENNReal.ofReal_toReal (mt Φ.oscENNReal_eq_top_iff.1 (not_not.2 hB))]

/-- Scaling a potential by `β` scales its extended oscillations by `|β|`, with `0 * ∞ = 0`. -/
@[simp]
theorem oscENNReal_smul (β : ℝ) (B : Finset I) :
    (Φ.smul β).oscENNReal B = ENNReal.ofReal |β| * Φ.oscENNReal B := by
  have hfun : (Φ.smul β) B = fun ω ↦ β • Φ B ω := funext fun ω ↦ Φ.smul_apply β B ω
  rw [oscENNReal_def, oscENNReal_def, hfun, Set.range_smul, ediam_smul₀, ENNReal.smul_def,
    smul_eq_mul, ← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]

/-- At site `i`, the weighted oscillation sum of `βΦ` is bounded by `2 |β|` times the
weighted sup-norm sum of `Φ`. Only nontrivial interactions containing `i` need to be bounded. -/
theorem tsum_card_sub_one_mul_oscENNReal_smul_le (β : ℝ) (i : I)
    (hbdd : ∀ B : Finset I, i ∈ B → B.Nontrivial → BddAbove (range fun ω ↦ |Φ B ω|))
    (hsum : Summable fun B : {B : Finset I // i ∈ B} ↦
      (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B) :
    ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * (Φ.smul β).oscENNReal B ≤
        ENNReal.ofReal (2 * |β| * ∑' B : {B : Finset I // i ∈ B},
          (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B) := by
  have hc (B : {B : Finset I // i ∈ B}) : (0 : ℝ) ≤ ((B : Finset I).card : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (Finset.one_le_card.mpr ⟨i, B.property⟩))
  have hnn (B : {B : Finset I // i ∈ B}) :
      0 ≤ 2 * |β| * ((((B : Finset I).card : ℝ) - 1) * Φ.supNorm B) :=
    mul_nonneg (by positivity) (mul_nonneg (hc B) (Φ.supNorm_nonneg B))
  calc ∑' B : {B : Finset I // i ∈ B},
        (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * (Φ.smul β).oscENNReal B
      ≤ ∑' B : {B : Finset I // i ∈ B},
          ENNReal.ofReal (2 * |β| * ((((B : Finset I).card : ℝ) - 1) * Φ.supNorm B)) := by
        refine tsum_le_tsum fun B ↦ ?_
        rcases Finset.eq_singleton_or_nontrivial B.property with h | h
        · simp [h]
        rw [oscENNReal_smul, Φ.oscENNReal_eq_ofReal_osc (hbdd B B.property h),
          ← ENNReal.ofReal_mul (abs_nonneg β),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          Nat.cast_sub (Finset.one_le_card.2 ⟨i, B.property⟩), Nat.cast_one]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (((B : Finset I).card : ℝ) - 1) * (|β| * Φ.osc B)
            ≤ (((B : Finset I).card : ℝ) - 1) * (|β| * (2 * Φ.supNorm B)) := by
              gcongr
              · exact hc B
              · exact Φ.osc_le_two_mul_supNorm B
          _ = _ := by ring
    _ = ENNReal.ofReal (∑' B : {B : Finset I // i ∈ B},
          2 * |β| * ((((B : Finset I).card : ℝ) - 1) * Φ.supNorm B)) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn (hsum.mul_left _)).symm
    _ = _ := by rw [tsum_mul_left]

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

/-- Scaling a potential scales its Hamiltonian, including at the unconditional sum's junk value. -/
@[simp]
theorem hamiltonian_smul (β : ℝ) (Λ : Finset I) (ω : I → S) :
    (Φ.smul β).hamiltonian Λ ω = β * Φ.hamiltonian Λ ω := by
  simp only [hamiltonian_def, smul_apply, tsum_mul_left]

variable {Φ}

open scoped Pointwise in
/-- For a potential invariant under a site transformation `g`, `Φ_{g • B}(g • x) = Φ_B(x)`
with `(g • x) i = x (g⁻¹ • i)`, the Hamiltonians are covariant:
`H_{g • Λ}(g • x) = H_Λ(x)`. -/
theorem hamiltonian_smul_finset {Γ : Type*} [Group Γ] [MulAction Γ I] [DecidableEq I]
    (g : Γ) (hinv : ∀ (B : Finset I) (x : I → S), Φ (g • B) (fun i ↦ x (g⁻¹ • i)) = Φ B x)
    (Λ : Finset I) (x : I → S) :
    Φ.hamiltonian (g • Λ) (fun i ↦ x (g⁻¹ • i)) = Φ.hamiltonian Λ x := by
  have hdisj (B : Finset I) : ¬Disjoint B Λ ↔ ¬Disjoint (g • B) (g • Λ) := by
    simp only [Finset.disjoint_iff_inter_eq_empty, ← Finset.smul_finset_inter,
      Finset.smul_finset_eq_empty]
  -- Translating the sets that meet `Λ` by `g` gives the sets that meet `g • Λ`.
  let e : {B : Finset I | ¬Disjoint B Λ} ≃ {B : Finset I | ¬Disjoint B (g • Λ)} :=
    (MulAction.toPerm g).subtypeEquiv hdisj
  rw [hamiltonian_def, hamiltonian_def, ← e.tsum_eq]
  refine tsum_congr fun B ↦ ?_
  have he : (e B).val = g • B.val :=
    (congrArg Subtype.val (Equiv.subtypeEquiv_apply _ hdisj B)).trans
      (MulAction.toPerm_apply g B.val)
  rw [he, hinv B.val x]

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

/-- The Hamiltonian series converges when the sup norms are summable and the energies are
bounded for the sets meeting the volume. -/
theorem hasSum_hamiltonian (Λ : Finset I)
    (hs : Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ.supNorm B)
    (hb : ∀ B, ¬Disjoint B Λ → BddAbove (range fun ω ↦ |Φ B ω|)) (ω : I → S) :
    HasSum (fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B ω) (Φ.hamiltonian Λ ω) :=
  (Summable.of_norm_bounded hs fun B ↦
    (Real.norm_eq_abs _).le.trans (Φ.abs_apply_le_supNorm (hb B B.property) ω)).hasSum

/-- For an absolutely summable potential with bounded energies in the volume, the series
defining the Hamiltonian converges absolutely to it. -/
theorem IsAbsSummable.hasSum_hamiltonian (hΦ : Φ.IsAbsSummable)
    (Λ : Finset I) (hb : ∀ B, ¬Disjoint B Λ → BddAbove (range fun ω ↦ |Φ B ω|)) (ω : I → S) :
    HasSum (fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B ω) (Φ.hamiltonian Λ ω) :=
  Potential.hasSum_hamiltonian Λ (hΦ.summable_supNorm Λ) hb ω

/-- The Hamiltonian in `Λ` of an absolutely summable potential with bounded energies is bounded by
`∑_{i ∈ Λ} ∑_{B ∋ i} ‖Φ_B‖∞`. -/
theorem IsAbsSummable.abs_hamiltonian_le (hΦ : Φ.IsAbsSummable)
    (hb : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|)) (Λ : Finset I) (ω : I → S) :
    |Φ.hamiltonian Λ ω| ≤ ∑ i ∈ Λ, ∑' B : {B : Finset I | i ∈ B}, Φ.supNorm B := by
  have hg := summable_sum_indicator_supNorm hΦ Λ
  calc |Φ.hamiltonian Λ ω|
      ≤ ∑' B : {B : Finset I | ¬Disjoint B Λ}, Φ.supNorm B :=
        (hΦ.hasSum_hamiltonian Λ (fun B _ ↦ hb B) ω).norm_le_of_bounded
          (hΦ.summable_supNorm Λ).hasSum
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

/-- **Hamiltonians of nearby potentials.** For absolutely summable potentials `Φ` and `Ψ` with
bounded energies, the Hamiltonians in a finite volume `Λ` differ by at most
`∑_{i ∈ Λ} ∑_{B ∋ i} sup_ω |Φ_B(ω) - Ψ_B(ω)|`. -/
theorem IsAbsSummable.abs_hamiltonian_sub_le {Ψ : Potential I S} (hΦ : Φ.IsAbsSummable)
    (hΨ : Ψ.IsAbsSummable) (hbΦ : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|))
    (hbΨ : ∀ B, BddAbove (range fun ω ↦ |Ψ B ω|)) (Λ : Finset I) (ω : I → S) :
    |Φ.hamiltonian Λ ω - Ψ.hamiltonian Λ ω| ≤
      ∑ i ∈ Λ, ∑' B : {B : Finset I | i ∈ B}, ⨆ x, |Φ B x - Ψ B x| := by
  -- the energies `Φ_B - Ψ_B` form a potential `D`, absolutely summable with bounded energies
  let D : Potential I S :=
    ⟨fun B x ↦ Φ B x - Ψ B x, fun B x y h ↦ by beta_reduce; rw [Φ.dependsOn B h, Ψ.dependsOn B h],
      by funext x; simp [apply_empty]⟩
  have hD (B : Finset I) (x : I → S) : D B x = Φ B x - Ψ B x :=
    congrFun (congrFun (coe_mk _ _ _) B) x
  have hDle (B : Finset I) (x : I → S) : |D B x| ≤ Φ.supNorm B + Ψ.supNorm B := by
    rw [hD]
    exact (abs_sub _ _).trans (add_le_add (Φ.abs_apply_le_supNorm (hbΦ B) x)
      (Ψ.abs_apply_le_supNorm (hbΨ B) x))
  have hDb (B : Finset I) : BddAbove (range fun x ↦ |D B x|) :=
    ⟨_, forall_mem_range.2 (hDle B)⟩
  have hDs : D.IsAbsSummable := D.isAbsSummable_iff.2 fun i ↦ Summable.of_nonneg_of_le
    (fun B ↦ D.supNorm_nonneg _)
    (fun B ↦ D.supNorm_le (add_nonneg (Φ.supNorm_nonneg _) (Ψ.supNorm_nonneg _)) (hDle B))
    ((Φ.isAbsSummable_iff.1 hΦ i).add (Ψ.isAbsSummable_iff.1 hΨ i))
  have hH : D.hamiltonian Λ ω = Φ.hamiltonian Λ ω - Ψ.hamiltonian Λ ω := by
    rw [D.hamiltonian_def]
    simp only [hD]
    exact ((hΦ.hasSum_hamiltonian Λ (fun B _ ↦ hbΦ B) ω).sub
      (hΨ.hasSum_hamiltonian Λ (fun B _ ↦ hbΨ B) ω)).tsum_eq
  rw [← hH]
  simpa only [supNorm_def, hD] using hDs.abs_hamiltonian_le hDb Λ ω

/-- The change of a Hamiltonian is bounded by the sum of the extended oscillations over
members of `s` meeting `Λ`, provided these include every set meeting `Λ` whose energy changes.
If the bound is finite, both Hamiltonian series converge or both diverge and have value zero.
This generalizes B. Braams's `abs_singleton_hamiltonian_sub_le` in
`MSSS/Lattice/Gibbs/Dobrushin.lean` (<https://github.com/bjbraams/lean-MSSS>). -/
theorem ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal_of_eq (Λ : Finset I) {ω η : I → S}
    {s : Set (Finset I)} (hs : ∀ B, ¬Disjoint B Λ → B ∉ s → Φ B ω = Φ B η) :
    ENNReal.ofReal |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤
      ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ B ∈ s}, Φ.oscENNReal B := by
  set T := {B : Finset I | ¬Disjoint B Λ}
  set g : T → ℝ≥0∞ := fun B ↦ s.indicator Φ.oscENNReal B
  have hg : ∑' B : T, g B = ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ B ∈ s}, Φ.oscENNReal B := by
    classical
    simp only [g, indicator_apply]
    -- `{B ∈ T | B ∈ s}` is the subtype `{B // ¬Disjoint B Λ ∧ B ∈ s}` by unfolding `T`.
    exact tsum_subtype_ite T (· ∈ s) Φ.oscENNReal
  -- Only the sets in `s` change their energy, each by at most its oscillation.
  have hf (B : T) : ‖Φ B ω - Φ B η‖ₑ ≤ g B := by
    by_cases hB : (B : Finset I) ∈ s
    · rw [Real.eNorm_eq_ofReal_abs]
      simpa [g, indicator_of_mem (s := s) hB] using
        Φ.ofReal_abs_sub_le_oscENNReal B ω η
    · rw [hs B B.property hB, sub_self]
      simp
  rw [← hg]
  rcases eq_or_ne (∑' B : T, g B) ∞ with hS | hS
  · rw [hS]
    exact le_top
  have hfs : Summable fun B : T ↦ Φ B ω - Φ B η :=
    Summable.of_eNorm (ne_top_of_le_ne_top hS (tsum_le_tsum hf))
  by_cases hω : Summable fun B : T ↦ Φ B ω
  · have hη : Summable fun B : T ↦ Φ B η := by simpa using hω.sub hfs
    rw [← Real.eNorm_eq_ofReal_abs, hamiltonian_def, hamiltonian_def, ← hω.tsum_sub hη]
    exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum hf)
  · -- Both series diverge, and both Hamiltonians take the junk value `0`.
    have hη : ¬Summable fun B : T ↦ Φ B η := fun hη ↦ hω (by simpa using hη.add hfs)
    rw [hamiltonian_def, hamiltonian_def, tsum_eq_zero_of_not_summable hω,
      tsum_eq_zero_of_not_summable hη, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- Changing a configuration only at the site `j` changes the Hamiltonian in `Λ` by at most the
summed extended oscillations of the energies of the sets that meet `Λ` and contain `j`. No energy
needs to be bounded, since an unbounded one has oscillation `∞`, and no series needs to converge:
when the right side is finite, the two Hamiltonian series converge or diverge together.
Generalizes B. Braams's `abs_singleton_hamiltonian_sub_le` in `lean-MSSS`,
`MSSS/Lattice/Gibbs/Dobrushin.lean` (<https://github.com/bjbraams/lean-MSSS>). -/
theorem ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal (Λ : Finset I) {j : I} {ω η : I → S}
    (h : ∀ k, k ≠ j → ω k = η k) :
    ENNReal.ofReal |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤
      ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ j ∈ B}, Φ.oscENNReal B := by
  -- the case `s = {B | j ∈ B}`; `B ∈ {B | j ∈ B}` is `j ∈ B` by `rfl` (`mem_ofPred_eq`)
  exact Φ.ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal_of_eq Λ (s := {B | j ∈ B})
    fun B _ hjB ↦ Φ.dependsOn B fun k hk ↦ h k (ne_of_mem_of_not_mem hk hjB)

/-- Changing a configuration only at the site `j` changes the Hamiltonian in `Λ` by at most the
summed oscillations of the energies of the sets that meet `Λ` and contain `j`, assuming only that
these sets have bounded energies and summable oscillations.
Generalizes B. Braams's `abs_singleton_hamiltonian_sub_le` in `lean-MSSS`,
`MSSS/Lattice/Gibbs/Dobrushin.lean` (<https://github.com/bjbraams/lean-MSSS>). -/
theorem abs_hamiltonian_sub_le_tsum_osc (Λ : Finset I) {j : I}
    (hs : Summable fun B : {B : Finset I // ¬Disjoint B Λ ∧ j ∈ B} ↦ Φ.osc B)
    (hb : ∀ B : {B : Finset I // ¬Disjoint B Λ ∧ j ∈ B}, BddAbove (range fun ω ↦ |Φ B ω|))
    {ω η : I → S} (h : ∀ k, k ≠ j → ω k = η k) :
    |Φ.hamiltonian Λ ω - Φ.hamiltonian Λ η| ≤
      ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ j ∈ B}, Φ.osc B := by
  -- Under these hypotheses every extended oscillation is the real one, and their sum is finite.
  refine (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ Φ.osc_nonneg _)).1 ?_
  refine (Φ.ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal Λ h).trans_eq ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Φ.osc_nonneg _) hs]
  exact tsum_congr fun B ↦ Φ.oscENNReal_eq_ofReal_osc (hb B)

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

/-- A Hamiltonian is quasilocal if the extended oscillations of the interactions crossing
the boundary of `Λ` have finite sum. Interactions contained in `Λ` may be unbounded.
This tail argument follows the opening step of Georgii's proof of Proposition (8.8).
See also M. Cipollina's `Dobrushin.isQuasilocalFun_hamiltonian` in
[GibbsMeasure](https://github.com/or4nge19/GibbsMeasure). -/
theorem isQuasilocalFun_hamiltonian_of_oscENNReal {Λ : Finset I}
    (hosc : ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ ¬B ⊆ Λ}, Φ.oscENNReal B ≠ ∞) :
    IsQuasilocalFun (Φ.hamiltonian Λ) := by
  classical
  refine isQuasilocalFun_iff.2 fun ε hε ↦ ?_
  set s : Set (Finset I) := {B | ¬Disjoint B Λ ∧ ¬B ⊆ Λ}
  have hfin : ∑' B, s.indicator Φ.oscENNReal B ≠ ∞ := by
    rw [← tsum_subtype]
    exact hosc
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hfin).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  have htail : ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ B ∈ {B | ¬B ⊆ Λ ∧ B ∉ F}},
      Φ.oscENNReal B = ∑' B : {B : Finset I // B ∉ F}, s.indicator Φ.oscENNReal B := by
    simp only [indicator_apply]
    -- Reorder the conditions, then restrict the sum over `B ∉ F` to `s`.
    exact (tsum_congr_subtype _ fun B ↦ by simp [s, and_assoc, and_comm]).trans
      (tsum_subtype_ite {B : Finset I | B ∉ F} (· ∈ s) Φ.oscENNReal).symm
  refine ⟨Λ ∪ F.sup id, fun ω η hωη ↦ ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hε.le]
  refine (ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal_of_eq (Φ := Φ) Λ
    (s := {B | ¬B ⊆ Λ ∧ B ∉ F}) fun B _ hB ↦ Φ.dependsOn B fun i hi ↦ hωη i ?_).trans
      (htail.trans_le hF.le)
  simp only [mem_ofPred_eq, not_and_or, not_not] at hB
  rcases hB with hB | hB
  · exact Finset.mem_union_left _ (hB hi)
  · exact Finset.mem_union_right _ (Finset.mem_sup.2 ⟨B, hB, hi⟩)

variable (Φ) in
/-- If the sup norms are summable over interactions meeting `Λ` and the energies of interactions
crossing its boundary are bounded, then the crossing oscillations have finite sum. -/
theorem tsum_crossing_oscENNReal_ne_top (Λ : Finset I)
    (hs : Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ.supNorm B)
    (hb : ∀ B, ¬Disjoint B Λ → ¬B ⊆ Λ → BddAbove (range fun ω ↦ |Φ B ω|)) :
    ∑' B : {B : Finset I // ¬Disjoint B Λ ∧ ¬B ⊆ Λ}, Φ.oscENNReal B ≠ ∞ := by
  refine ne_top_of_le_ne_top (hs.mul_left 2).tsum_ofReal_ne_top ?_
  refine le_trans ?_ (tsum_mono_subtype (fun B ↦ ENNReal.ofReal (2 * Φ.supNorm B))
    (s := {B : Finset I | ¬Disjoint B Λ ∧ ¬B ⊆ Λ})
    (t := {B : Finset I | ¬Disjoint B Λ}) (fun _ h ↦ h.1))
  refine tsum_le_tsum fun B ↦ ?_
  rw [Φ.oscENNReal_eq_ofReal_osc (hb B B.property.1 B.property.2)]
  exact ENNReal.ofReal_le_ofReal (Φ.osc_le_two_mul_supNorm B)

/-- For an absolutely summable potential, bounded energies on interactions crossing the
boundary of `Λ` suffice for quasilocality of `H_Λ`. One-site energies may be unbounded. -/
theorem IsAbsSummable.isQuasilocalFun_hamiltonian (hΦ : Φ.IsAbsSummable) (Λ : Finset I)
    (hb : ∀ B, ¬Disjoint B Λ → ¬B ⊆ Λ → BddAbove (range fun ω ↦ |Φ B ω|)) :
    IsQuasilocalFun (Φ.hamiltonian Λ) :=
  isQuasilocalFun_hamiltonian_of_oscENNReal
    (Φ.tsum_crossing_oscENNReal_ne_top Λ (hΦ.summable_supNorm Λ) hb)

/-- Over a discrete spin space, the Hamiltonian of an absolutely summable potential is
continuous if each interaction crossing the boundary of `Λ` has bounded energy. -/
theorem IsAbsSummable.continuous_hamiltonian [TopologicalSpace S] [DiscreteTopology S]
    (hΦ : Φ.IsAbsSummable) (Λ : Finset I)
    (hb : ∀ B, ¬Disjoint B Λ → ¬B ⊆ Λ → BddAbove (range fun ω ↦ |Φ B ω|)) :
    Continuous (Φ.hamiltonian Λ) :=
  (hΦ.isQuasilocalFun_hamiltonian Λ hb).continuous

variable (Φ) in
/-- Over a countable spin space in which points are measurable, every energy is measurable, since
it is a function of the finitely many spins in its set. -/
theorem measurable_apply [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (B : Finset I) : Measurable (Φ B) :=
  (Φ.dependsOn B).measurable B.finite_toSet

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
