/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Potential.APriori
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Probability.Gibbs.LocalLimit
import TauCeti.Probability.Gibbs.Potential.Compactness
import TauCeti.Probability.Gibbs.Potential.Quasilocal
import TauCeti.Dynamics.SymbolicDynamics.Subshift.LocalConvergence

/-!
# Existence and compactness of Gibbs measures

Let `Φ` be an absolutely summable potential with bounded measurable energies on a countable set
of sites, with spins in a standard Borel space `E` carrying a finite nonzero a priori measure
`ρ`. Its Gibbs measures on the full shift form a nonempty set, compact for the topology of local
convergence (Georgii, Theorem (4.23)(a)).

Compactness: the Gibbs set is closed, since the specification is uniformly quasilocal, and it
lies in the compact closure of the Gibbs measures of the one-element family `{Φ}`
(`TauCeti.Potential.isCompact_closure_iUnion_gibbsMeasures`).

Existence holds more generally for an admissible potential over a nonzero σ-finite measure
when the oscillations of interactions crossing each finite window have finite sum. For a window
`D ⊆ Λ`, the finite-volume distribution `γ_Λ(· | ω₀)` is invariant under `γ_D`. Its marginal on
`D` is therefore bounded by the marginal of `γ_D(· | ω₀)` times the exponential of twice that
sum, by comparison of boundary conditions. Along an ultrafilter finer than the
filter of large finite sets these bounds hold eventually for every `D`, so the measures
`γ_Λ(· | ω₀)` converge locally
(`TauCeti.Subshift.exists_tendsto_localConvergence_of_eventually_map_restrict_le`), and their
limit is Gibbs as a local cluster point of `δ_{ω₀} γ_Λ`
(`TauCeti.Specification.isGibbs_of_mapClusterPt_bind`).

## Main results

* `TauCeti.Potential.gibbsSet_nonempty_of_oscENNReal` gives existence under the crossing
  oscillation bound, allowing unbounded one-site energies.
* `TauCeti.Potential.gibbsSet_nonempty`: there is a Gibbs measure.
* `TauCeti.Potential.isCompact_gibbsSet`: the Gibbs set is compact for local convergence.
* `TauCeti.Potential.gibbsSet_nonempty_isCompact`: the two together.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Theorem (4.23)(a), p. 72.
* B. Braams, `lean-MSSS`, file `MSSS/Lattice/Gibbs/Existence.lean`,
  <https://github.com/bjbraams/lean-MSSS>: `gibbsSet_nonempty_convex_compact` there proves
  existence by ultrafilter limits of dominated finite-volume laws; the argument here follows
  that route on Tau Ceti's full shift and its local-convergence API.
-/

open Filter MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti.Potential

variable {I E Γ : Type*} [DecidableEq I] [Countable I] [Group Γ] [MulAction Γ I]
  [TopologicalSpace E] [MeasurableSpace E] [StandardBorelSpace E]

section Oscillation

variable {Φ : Potential I E} {ρ : Measure E} [SigmaFinite ρ] [NeZero ρ]

omit [StandardBorelSpace E] in
private theorem map_restrict_le_of_crossing_oscillation (hΦ : Φ.IsAdmissible ρ) (ω : I → E)
    {D : Finset I}
    (hD : ∑' B : {B : Finset I // ¬Disjoint B D ∧ ¬B ⊆ D}, Φ.oscENNReal B ≠ ∞)
    {μ : Measure (⊤ : Subshift Γ I E)} [IsProbabilityMeasure μ]
    (hμ : μ.bind ((gibbsSpecificationWith Γ hΦ).kernel D) = μ) :
    μ.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤
      ENNReal.ofReal (Real.exp (2 *
        (∑' B : {B : Finset I // ¬Disjoint B D ∧ ¬B ⊆ D}, Φ.oscENNReal B).toReal)) •
        (Φ.gibbsDistributionWith ρ D ω).map (D.restrict (π := fun _ ↦ E)) := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have hm := D.measurable_restrict (X := fun _ ↦ E)
  rw [Measure.map_apply (hm.comp measurable_subtypeVal) hA, preimage_comp,
    _root_.smul_apply, smul_eq_mul, Measure.map_apply hm hA]
  have hA' := measurable_subtypeVal (hm hA) (p := fun x ↦ x ∈ (⊤ : Subshift Γ I E))
  rw [← hμ, Measure.bind_apply hA'
    ((gibbsSpecificationWith Γ hΦ).measurable_kernel D).aemeasurable]
  simp only [gibbsSpecificationWith_kernel, gibbsKernelWith_apply_preimage]
  refine lintegral_le_const (Eventually.of_forall fun η ↦ ?_)
  refine gibbsDistributionWith_apply_le_mul ρ (Λ := D) ?_ (hm hA) ?_
  · intro ζ
    refine (ENNReal.ofReal_le_iff_le_toReal hD).mp
      (Φ.ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal_of_eq D
        (s := {B | ¬B ⊆ D}) fun B _ hB ↦ Φ.dependsOn B fun i hi ↦ ?_)
    have hiD := (not_not.mp (show ¬¬B ⊆ D from hB)) hi
    rw [updateFinset_apply_of_mem hiD, updateFinset_apply_of_mem hiD]
  · intro ζ
    simp only [mem_preimage, restrict_updateFinset]

/-- An admissible potential over a nonzero σ-finite measure on a standard Borel spin space
has a Gibbs measure if the oscillations of interactions crossing each finite window have
finite sum. In particular, one-site energies may be unbounded. -/
public theorem gibbsSet_nonempty_of_oscENNReal (hΦ : Φ.IsAdmissible ρ)
    (hosc : ∀ D : Finset I,
      ∑' B : {B : Finset I // ¬Disjoint B D ∧ ¬B ⊆ D}, Φ.oscENNReal B ≠ ∞) :
    (gibbsSpecificationWith Γ hΦ).gibbsSet.Nonempty := by
  let := localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))
  set γ := gibbsSpecificationWith Γ hΦ
  obtain ⟨e⟩ := Measure.nonempty_of_neZero ρ
  let ω₀ : (⊤ : Subshift Γ I E) := ⟨fun _ ↦ e, Subshift.mem_top _⟩
  let C (D : Finset I) :=
    (∑' B : {B : Finset I // ¬Disjoint B D ∧ ¬B ⊆ D}, Φ.oscENNReal B).toReal
  let ν (D : Finset I) := ENNReal.ofReal (Real.exp (2 * C D)) •
    (Φ.gibbsDistributionWith ρ D ω₀.val).map (D.restrict (π := fun _ ↦ E))
  have (D : Finset I) : IsFiniteMeasure (ν D) := by
    have := isProbabilityMeasure_gibbsDistributionWith ρ hΦ D ω₀.val
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  let μs (Λ : Finset I) : ProbabilityMeasure (⊤ : Subshift Γ I E) :=
    ⟨γ.kernel Λ ω₀, inferInstance⟩
  have hdirac (Λ : Finset I) : (Measure.dirac ω₀).bind (γ.kernel Λ) = γ.kernel Λ ω₀ :=
    Measure.dirac_bind (γ.measurable_kernel Λ) ω₀
  -- For `D ⊆ Λ`, the measure `γ_Λ (· | ω₀)` is invariant under `γ_D`.
  have hbound (D Λ : Finset I) (h : D ⊆ Λ) :
      (μs Λ).toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤
        ν D := by
    apply map_restrict_le_of_crossing_oscillation hΦ ω₀.val (hosc D)
    have := γ.bind_bind_kernel_of_subset h (Measure.dirac ω₀)
    rwa [hdirac] at this
  -- Along an ultrafilter finer than `atTop`, the measures `γ_Λ (· | ω₀)` converge locally.
  let u := Ultrafilter.of (atTop : Filter (Finset I))
  obtain ⟨η, -, hη⟩ :=
    Subshift.exists_tendsto_localConvergence_of_eventually_map_restrict_le u μs ν fun D ↦
      ((eventually_finset_atTop_subset D).filter_mono (Ultrafilter.of_le _)).mono (hbound D)
  -- A local limit point of the finite-volume Gibbs measures is Gibbs.
  refine ⟨η, Specification.mem_gibbsSet_iff.2 (Specification.isGibbs_of_mapClusterPt_bind
    (isUniformlyQuasilocal_gibbsSpecificationWith Γ hΦ fun D ↦
      isQuasilocalFun_hamiltonian_of_oscENNReal (hosc D)) tendsto_id
    (fun _ ↦ Measure.dirac ω₀) ?_)⟩
  refine mapClusterPt_iff_ultrafilter.2 ⟨u, Ultrafilter.of_le _, ?_⟩
  convert hη using 1
  funext Λ
  exact Subtype.ext (hdirac Λ)

end Oscillation

/-- **Existence of Gibbs measures** (Georgii, Theorem (4.23)(a)): for a standard Borel spin space,
a finite nonzero a priori measure and an absolutely summable potential with bounded measurable
energies, there is a Gibbs measure on the full shift. -/
public theorem gibbsSet_nonempty (Φ : Potential I E) (ρ : Measure E) [IsFiniteMeasure ρ]
    [NeZero ρ] (hmeas : ∀ B, Measurable (Φ B))
    (hbdd : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|))
    (hΦ : Φ.IsAbsSummable) :
    (gibbsSpecificationWith Γ (hΦ.isAdmissible (ρ := ρ) hmeas hbdd)).gibbsSet.Nonempty :=
  gibbsSet_nonempty_of_oscENNReal (hΦ.isAdmissible hmeas hbdd)
    (fun Λ ↦ tsum_crossing_oscENNReal_ne_top Λ (hΦ.summable_supNorm Λ) fun B _ _ ↦ hbdd B)

/-- **Compactness of the Gibbs set** (Georgii, Theorem (4.23)(a)): for a standard Borel spin
space, a finite nonzero a priori measure and an absolutely summable potential with bounded
measurable energies, the Gibbs measures on the full shift form a compact set for local
convergence. -/
public theorem isCompact_gibbsSet (Φ : Potential I E) (ρ : Measure E) [IsFiniteMeasure ρ]
    [NeZero ρ] (hmeas : ∀ B, Measurable (Φ B))
    (hbdd : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|))
    (hΦ : Φ.IsAbsSummable) :
    @IsCompact _ (localConvergence ((⊤ : Subshift Γ I E) : Set (I → E)))
      (gibbsSpecificationWith Γ (hΦ.isAdmissible (ρ := ρ) hmeas hbdd)).gibbsSet := by
  let := localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))
  -- The Gibbs set is closed and lies in the compact closure of the Gibbs measures of `{Φ}`.
  have hK := isCompact_closure_iUnion_gibbsMeasures (Γ := Γ) (κ := Unit) (fun _ ↦ Φ) ρ
    (fun _ ↦ hmeas) (fun _ ↦ hbdd) (fun _ ↦ hΦ) fun _ ↦ (finite_range _).bddAbove
  refine hK.of_isClosed_subset (Specification.isClosed_gibbsSet
    (hΦ.isUniformlyQuasilocal_gibbsSpecificationWith (ρ := ρ) Γ hmeas hbdd)) fun μ hμ ↦
      subset_closure ?_
  rw [mem_iUnion]
  exact ⟨(), by rwa [Specification.preimage_gibbsMeasures]⟩

/-- **Existence and compactness of Gibbs measures** (Georgii, Theorem (4.23)(a)): for a standard
Borel spin space, a finite nonzero a priori measure and an absolutely summable potential with
bounded measurable energies, the Gibbs measures on the full shift form a nonempty set, compact
for local convergence. -/
public theorem gibbsSet_nonempty_isCompact (Φ : Potential I E) (ρ : Measure E) [IsFiniteMeasure ρ]
    [NeZero ρ] (hmeas : ∀ B, Measurable (Φ B))
    (hbdd : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|))
    (hΦ : Φ.IsAbsSummable) :
    (gibbsSpecificationWith Γ (hΦ.isAdmissible (ρ := ρ) hmeas hbdd)).gibbsSet.Nonempty ∧
      @IsCompact _ (localConvergence ((⊤ : Subshift Γ I E) : Set (I → E)))
        (gibbsSpecificationWith Γ (hΦ.isAdmissible (ρ := ρ) hmeas hbdd)).gibbsSet :=
  ⟨gibbsSet_nonempty Φ ρ hmeas hbdd hΦ, isCompact_gibbsSet Φ ρ hmeas hbdd hΦ⟩

end TauCeti.Potential
