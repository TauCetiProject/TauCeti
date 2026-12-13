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
import TauCeti.Probability.Gibbs.Potential.MarginalBounds
import TauCeti.Probability.Gibbs.Potential.Quasilocal
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Compactness

/-!
# Existence and compactness of Gibbs measures

Let `Φ` be an absolutely summable potential with bounded measurable energies on a countable set
of sites, with spins in a standard Borel space `E` carrying a finite nonzero a priori measure
`ρ`. Its Gibbs measures on the full shift form a nonempty set, compact for the topology of local
convergence (Georgii, Theorem (4.23)(a)).

Compactness: the Gibbs set is closed, since the specification is uniformly quasilocal, and it
lies in the compact closure of the Gibbs measures of the one-element family `{Φ}`
(`TauCeti.Potential.isCompact_closure_iUnion_gibbsMeasures`).

Existence: fix a configuration `ω₀`. For `D ⊆ Λ` the finite-volume Gibbs distribution
`γ_Λ(· | ω₀)` is invariant under `γ_D`, so its marginal on `D` has the same bound
`exp (2 ∑_{i ∈ D} ‖Φ‖_i)` times the normalized product of `ρ` as the conditional laws
(`TauCeti.Potential.map_restrict_le_of_bind_kernel_eq`). Along an ultrafilter finer than the
filter of large finite sets these bounds hold eventually for every `D`, so the measures
`γ_Λ(· | ω₀)` converge locally
(`TauCeti.exists_tendsto_localConvergence_of_eventually_map_restrict_le`), and their limit is
Gibbs as a local cluster point of `δ_{ω₀} γ_Λ`
(`TauCeti.Specification.isGibbs_of_mapClusterPt_bind`).

## Main results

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

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Potential

variable {I E Γ : Type*} [DecidableEq I] [Countable I] [Group Γ] [MulAction Γ I]
  [TopologicalSpace E] [MeasurableSpace E] [StandardBorelSpace E]

/-- **Existence of Gibbs measures** (Georgii, Theorem (4.23)(a)): for a standard Borel spin space,
a finite nonzero a priori measure and an absolutely summable potential with bounded measurable
energies, there is a Gibbs measure on the full shift. -/
public theorem gibbsSet_nonempty (Φ : Potential I E) (ρ : Measure E) [IsFiniteMeasure ρ]
    [NeZero ρ] (hmeas : ∀ B, Measurable (Φ B))
    (hbdd : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|))
    (hΦ : Φ.IsAbsSummable) :
    (gibbsSpecificationWith Γ (hΦ.isAdmissible (ρ := ρ) hmeas hbdd)).gibbsSet.Nonempty := by
  let := localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))
  set γ := gibbsSpecificationWith Γ (hΦ.isAdmissible (ρ := ρ) hmeas hbdd)
  obtain ⟨e⟩ := Measure.nonempty_of_neZero ρ
  let ω₀ : (⊤ : Subshift Γ I E) := ⟨fun _ ↦ e, Subshift.mem_top _⟩
  -- The marginal bounds of the finite-volume Gibbs measures, as in the compactness theorem.
  let M (i : I) := ∑' B : {B : Finset I | i ∈ B}, Φ.supNorm B
  let P (D : Finset I) := Measure.pi fun _ : D ↦ ρ
  let ν (D : Finset I) :=
    ENNReal.ofReal (Real.exp (2 * ∑ i ∈ D, M i)) • (((P D) univ)⁻¹ • P D)
  have (D : Finset I) : IsFiniteMeasure (ν D) := by
    constructor
    dsimp only [ν]
    rw [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let μs (Λ : Finset I) : ProbabilityMeasure (⊤ : Subshift Γ I E) :=
    ⟨γ.kernel Λ ω₀, inferInstance⟩
  have hdirac (Λ : Finset I) : (Measure.dirac ω₀).bind (γ.kernel Λ) = γ.kernel Λ ω₀ :=
    Measure.dirac_bind (γ.measurable_kernel Λ) ω₀
  -- For `D ⊆ Λ`, the measure `γ_Λ (· | ω₀)` is invariant under `γ_D`.
  have hbound (D Λ : Finset I) (h : D ⊆ Λ) :
      (μs Λ).toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D := by
    refine map_restrict_le_of_bind_kernel_eq (hΦ.isAdmissible hmeas hbdd) ?_
      fun x ↦ hΦ.abs_hamiltonian_le hbdd D x
    have := γ.bind_bind_kernel_of_subset h (Measure.dirac ω₀)
    rwa [hdirac] at this
  -- Along an ultrafilter finer than `atTop`, the measures `γ_Λ (· | ω₀)` converge locally.
  let u := Ultrafilter.of (atTop : Filter (Finset I))
  have hlim (S : Set (I → E)) (hS : S = univ) (μs : Finset I → ProbabilityMeasure S)
      (h : ∀ D, ∀ᶠ Λ in (u : Filter (Finset I)),
        (μs Λ).toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D) :
      ∃ η, Tendsto μs u (@nhds _ (localConvergence S) η) := by
    subst hS
    obtain ⟨η, -, hη⟩ := exists_tendsto_localConvergence_of_eventually_map_restrict_le u μs ν h
    exact ⟨η, hη⟩
  obtain ⟨η, hη⟩ := hlim _ Subshift.coe_top μs fun D ↦
    (show ∀ᶠ Λ in (u : Filter (Finset I)), D ⊆ Λ from
      Ultrafilter.of_le _ (eventually_ge_atTop D)).mono (hbound D)
  -- A local limit point of the finite-volume Gibbs measures is Gibbs.
  refine ⟨η, Specification.mem_gibbsSet_iff.2 (Specification.isGibbs_of_mapClusterPt_bind
    (hΦ.isUniformlyQuasilocal_gibbsSpecificationWith (ρ := ρ) Γ hmeas hbdd) tendsto_id
    (fun _ ↦ Measure.dirac ω₀) ?_)⟩
  refine mapClusterPt_iff_ultrafilter.2 ⟨u, Ultrafilter.of_le _, ?_⟩
  convert hη using 1
  funext Λ
  exact Subtype.ext (hdirac Λ)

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
