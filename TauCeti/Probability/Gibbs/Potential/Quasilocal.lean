/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Potential.APriori
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Quasilocality of the Gibbsian specification of a potential

Let `Φ` be a potential on the configurations `I → E`, over a measurable spin space `E` with an a
priori measure `ρ`, and let `γ_Λ(· | ω)` be its Gibbs distributions
(`TauCeti.Potential.gibbsDistributionWith`). If every Hamiltonian `H_Λ` is quasilocal
(`TauCeti.IsQuasilocalFun`), the Gibbsian specification of `Φ` is uniformly quasilocal: every
cylinder probability `ω ↦ γ_Λ(C | ω)` is a quasilocal function of the boundary condition.

The estimate behind it is a comparison of two Gibbs distributions in the same volume `Λ`
(`TauCeti.Potential.gibbsDistributionWith_apply_le_mul`, stated more generally for two
potentials): if the energies `H_Λ(ζ ω_{Λᶜ})` and
`H_Λ(ζ η_{Λᶜ})` differ by at most `δ` for every `ζ`, the Boltzmann weights differ by a factor
`e^{±δ}`, so the partition functions do, and `γ_Λ(A | η) ≤ e^{2δ} γ_Λ(A | ω)` for every event `A`
that does not distinguish `ζ ω_{Λᶜ}` from `ζ η_{Λᶜ}`. Since the Gibbs distributions have mass at
most `1`, this gives
`|γ_Λ(A | ω) - γ_Λ(A | η)| ≤ e^{2δ} - 1`
(`TauCeti.Potential.abs_toReal_gibbsDistributionWith_sub_le`).

## Main statements

The specifications live on the full shift, which needs a topology on `E` to be formed; the
statements below hold for an arbitrary one, which plays no other role.

* `TauCeti.Potential.isUniformlyQuasilocal_gibbsSpecificationWith`: the Gibbsian specification of
  an admissible potential with quasilocal Hamiltonians, on countably many sites and for a
  σ-finite nonzero a priori measure, is uniformly quasilocal.
* `TauCeti.Potential.isUniformlyQuasilocal_gibbsSpecificationWith_of_oscENNReal` gives the same
  conclusion for an admissible potential and a nonzero σ-finite measure when the weighted
  oscillation sum at each site is finite.
* `TauCeti.Potential.IsAbsSummable.isUniformlyQuasilocal_gibbsSpecificationWith`: so is the
  Gibbsian specification of an absolutely summable potential with bounded measurable energies,
  for a finite nonzero a priori measure, since its Hamiltonians are quasilocal
  (`TauCeti.Potential.IsAbsSummable.isQuasilocalFun_hamiltonian`).

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  (2.11)–(2.13), pp. 28–29, and Proposition (2.24)(b), p. 32.

## Related work

M. Cipollina's GibbsMeasure (`github.com/or4nge19/GibbsMeasure`) proves Georgii's
Proposition (2.24)(b) for its Gibbsian specification of an admissible potential over a σ-finite a
priori measure, on `S → E` and for its quasilocality of specifications on all quasilocal functions
(`isQuasilocal_gibbsSpecificationOfSigmaFiniteAdmissible`). Here the specification lives on the
full shift and quasilocality is read on cylinder events. No code from that project is used.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti.Potential

variable {I E : Type*} [MeasurableSpace E] [DecidableEq I] {Φ Ψ : Potential I E} (ρ : Measure E)

/-- **Comparison of Gibbs distributions.** Let `Φ` and `Ψ` be potentials with Hamiltonians `H_Λ`
and `H'_Λ` and Gibbs distributions `γ_Λ` and `γ'_Λ`. If, for every configuration `ζ` of the spins
in `Λ`, the energies `H_Λ(ζ ω_{Λᶜ})` and `H'_Λ(ζ η_{Λᶜ})` differ by at most `δ`, then
`γ'_Λ(A | η) ≤ e^{2δ} γ_Λ(A | ω)` for every measurable `A` that contains `ζ ω_{Λᶜ}` exactly when it
contains `ζ η_{Λᶜ}`. For `Ψ = Φ` this compares two boundary conditions, for `η = ω` two
potentials. -/
theorem gibbsDistributionWith_apply_le_mul {Λ : Finset I} {ω η : I → E} {δ : ℝ}
    (hH : ∀ ζ : Λ → E,
      |Φ.hamiltonian Λ (updateFinset ω Λ ζ) - Ψ.hamiltonian Λ (updateFinset η Λ ζ)| ≤ δ)
    {A : Set (I → E)} (hA : MeasurableSet A)
    (hAωη : ∀ ζ : Λ → E, updateFinset ω Λ ζ ∈ A ↔ updateFinset η Λ ζ ∈ A) :
    Ψ.gibbsDistributionWith ρ Λ η A ≤
      ENNReal.ofReal (Real.exp (2 * δ)) * Φ.gibbsDistributionWith ρ Λ ω A := by
  set c := ENNReal.ofReal (Real.exp δ)
  have hc₀ : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos δ)).ne'
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  set w : (I → E) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x))
  set w' : (I → E) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-Ψ.hamiltonian Λ x))
  -- Boltzmann weights of energies within `δ` are within a factor `c = e^δ`
  have hw {a b : ℝ} (h : a - b ≤ δ) :
      ENNReal.ofReal (Real.exp (-b)) ≤ c * ENNReal.ofReal (Real.exp (-a)) := by
    simp only [c, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have hZ : Φ.partitionFunctionWith ρ Λ ω ≤ c * Ψ.partitionFunctionWith ρ Λ η := by
    rw [partitionFunctionWith_def, partitionFunctionWith_def, ← lintegral_const_mul' _ _ hc]
    exact lintegral_mono fun ζ ↦ hw (by linarith [(abs_le.1 (hH ζ)).1])
  have hN : ∫⁻ ζ : Λ → E, A.indicator w' (updateFinset η Λ ζ) ∂Measure.pi (fun _ ↦ ρ) ≤
      c * ∫⁻ ζ : Λ → E, A.indicator w (updateFinset ω Λ ζ) ∂Measure.pi (fun _ ↦ ρ) := by
    rw [← lintegral_const_mul' _ _ hc]
    refine lintegral_mono fun ζ ↦ ?_
    by_cases hζ : updateFinset η Λ ζ ∈ A
    · rw [indicator_of_mem hζ, indicator_of_mem ((hAωη ζ).2 hζ)]
      exact hw (abs_le.1 (hH ζ)).2
    · simp [indicator_of_notMem hζ]
  -- inverting the comparison of the partition functions
  have hZinv : (Ψ.partitionFunctionWith ρ Λ η)⁻¹ ≤ c * (Φ.partitionFunctionWith ρ Λ ω)⁻¹ := by
    have h := ENNReal.inv_le_inv.2 hZ
    rw [ENNReal.mul_inv (Or.inl hc₀) (Or.inl hc)] at h
    calc (Ψ.partitionFunctionWith ρ Λ η)⁻¹
        = c * (c⁻¹ * (Ψ.partitionFunctionWith ρ Λ η)⁻¹) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc₀ hc, one_mul]
      _ ≤ c * (Φ.partitionFunctionWith ρ Λ ω)⁻¹ := by gcongr
  rw [Ψ.gibbsDistributionWith_apply ρ Λ η hA, Φ.gibbsDistributionWith_apply ρ Λ ω hA]
  calc _ ≤ c * (Φ.partitionFunctionWith ρ Λ ω)⁻¹ *
        (c * ∫⁻ ζ : Λ → E, A.indicator w (updateFinset ω Λ ζ) ∂Measure.pi (fun _ ↦ ρ)) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (2 * δ)) * ((Φ.partitionFunctionWith ρ Λ ω)⁻¹ *
        ∫⁻ ζ : Λ → E, A.indicator w (updateFinset ω Λ ζ) ∂Measure.pi (fun _ ↦ ρ)) := by
      rw [two_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring

/-- **Quasilocality estimate for Gibbs distributions.** Let `Φ` and `Ψ` be potentials with
Hamiltonians `H_Λ` and `H'_Λ` and Gibbs distributions `γ_Λ` and `γ'_Λ`. If the energies
`H_Λ(ζ ω_{Λᶜ})` and `H'_Λ(ζ η_{Λᶜ})` differ by at most `δ` for every `ζ`, then
`|γ_Λ(A | ω) - γ'_Λ(A | η)| ≤ e^{2δ} - 1` for every measurable `A` that contains `ζ ω_{Λᶜ}` exactly
when it contains `ζ η_{Λᶜ}`. -/
theorem abs_toReal_gibbsDistributionWith_sub_le {Λ : Finset I} {ω η : I → E} {δ : ℝ}
    (hH : ∀ ζ : Λ → E,
      |Φ.hamiltonian Λ (updateFinset ω Λ ζ) - Ψ.hamiltonian Λ (updateFinset η Λ ζ)| ≤ δ)
    {A : Set (I → E)} (hA : MeasurableSet A)
    (hAωη : ∀ ζ : Λ → E, updateFinset ω Λ ζ ∈ A ↔ updateFinset η Λ ζ ∈ A) :
    |(Φ.gibbsDistributionWith ρ Λ ω A).toReal - (Ψ.gibbsDistributionWith ρ Λ η A).toReal| ≤
      Real.exp (2 * δ) - 1 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hH fun i ↦ ω i)
  have he : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
  -- in real numbers, each mass is at most `e^{2δ}` times the other, and at most `1`
  have key {Φ' Ψ' : Potential I E} {x y : I → E} (h : Ψ'.gibbsDistributionWith ρ Λ y A ≤
        ENNReal.ofReal (Real.exp (2 * δ)) * Φ'.gibbsDistributionWith ρ Λ x A) :
      (Ψ'.gibbsDistributionWith ρ Λ y A).toReal - (Φ'.gibbsDistributionWith ρ Λ x A).toReal ≤
        Real.exp (2 * δ) - 1 := by
    have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h₁
    have h₂ : (Φ'.gibbsDistributionWith ρ Λ x A).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    nlinarith
  refine abs_sub_le_iff.2 ⟨key (gibbsDistributionWith_apply_le_mul ρ (fun ζ ↦ ?_) hA
    fun ζ ↦ (hAωη ζ).symm), key (gibbsDistributionWith_apply_le_mul ρ hH hA hAωη)⟩
  rw [abs_sub_comm]
  exact hH ζ

section Specification

variable [Countable I] [SigmaFinite ρ] [NeZero ρ] (Γ : Type*) [Group Γ] [MulAction Γ I]
  [TopologicalSpace E] {ρ}

/-- **Quasilocality of Gibbsian specifications.** For an admissible potential whose Hamiltonians
are quasilocal, on countably many sites and for a σ-finite nonzero a priori measure, the Gibbsian
specification is uniformly quasilocal: the mass `γ_Λ(C | ω)` of every measurable cylinder event
`C` is a quasilocal function of the boundary condition `ω`. -/
theorem isUniformlyQuasilocal_gibbsSpecificationWith (hΦ : Φ.IsAdmissible ρ)
    (hH : ∀ Λ : Finset I, IsQuasilocalFun (Φ.hamiltonian Λ)) :
    (gibbsSpecificationWith Γ hΦ).IsUniformlyQuasilocal := by
  refine Specification.isUniformlyQuasilocal_iff.2 fun Λ s t ht ↦
    isQuasilocalFun_iff.2 fun ε hε ↦ ?_
  -- choose `δ` with `e^{2δ} - 1 = ε`, and `Δ` such that `H_Λ` moves by at most `δ` off `Δ`
  set δ := Real.log (1 + ε) / 2
  have hδ : Real.exp (2 * δ) - 1 = ε := by
    rw [show 2 * δ = Real.log (1 + ε) by ring, Real.exp_log (by linarith)]
    ring
  obtain ⟨Δ, hΔ⟩ := isQuasilocalFun_iff.1 (hH Λ) δ (half_pos (Real.log_pos (by linarith)))
  refine ⟨Δ ∪ s, fun ω η hωη ↦ ?_⟩
  -- the configurations `ζ ω_{Λᶜ}` and `ζ η_{Λᶜ}` agree on `Δ ∪ s`
  have hagree (ζ : Λ → E) : ∀ i ∈ Δ ∪ s, updateFinset ω Λ ζ i = updateFinset η Λ ζ i := by
    intro i hi
    by_cases hiΛ : i ∈ Λ
    · rw [updateFinset_apply_of_mem hiΛ, updateFinset_apply_of_mem hiΛ]
    · rw [updateFinset_apply_of_notMem hiΛ, updateFinset_apply_of_notMem hiΛ]
      exact hωη i hi
  simp only [gibbsSpecificationWith_kernel, gibbsKernelWith_apply_preimage]
  rw [← hδ]
  refine abs_toReal_gibbsDistributionWith_sub_le ρ
    (fun ζ ↦ hΔ _ _ fun i hi ↦ hagree ζ i (Finset.mem_union_left _ hi)) (ht.cylinder s)
    fun ζ ↦ ?_
  rw [mem_cylinder, mem_cylinder]
  congr! 1
  exact funext fun i ↦ hagree ζ i (Finset.mem_union_right _ i.property)

/-- For an admissible potential and a nonzero σ-finite a priori measure, finiteness of
`∑_{B ∋ i} (|B| - 1) δ(Φ_B)` at every site implies uniform quasilocality of the Gibbsian
specification. The one-site energies may be unbounded. -/
theorem isUniformlyQuasilocal_gibbsSpecificationWith_of_oscENNReal
    (hΦ : Φ.IsAdmissible ρ)
    (hosc : ∀ i, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B ≠ ∞) :
    (gibbsSpecificationWith Γ hΦ).IsUniformlyQuasilocal :=
  isUniformlyQuasilocal_gibbsSpecificationWith Γ hΦ fun Λ ↦
    isQuasilocalFun_hamiltonian_of_oscENNReal <| ne_top_of_le_ne_top
      (ENNReal.sum_ne_top.2 fun i _ ↦ hosc i)
      (ENNReal.tsum_crossing_le_sum_tsum_card_sub_one_mul Φ.oscENNReal Λ)

end Specification

variable {ρ} in
/-- **Quasilocality of the specification of an absolutely summable potential.** For a finite
nonzero a priori measure on countably many sites, the Gibbsian specification of an absolutely
summable potential with bounded measurable energies is uniformly quasilocal. -/
theorem IsAbsSummable.isUniformlyQuasilocal_gibbsSpecificationWith [Countable I]
    (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E] [IsFiniteMeasure ρ] [NeZero ρ]
    (hΦ : Φ.IsAbsSummable)
    (hm : ∀ B, Measurable (Φ B)) (hb : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|)) :
    (gibbsSpecificationWith Γ (hΦ.isAdmissible (ρ := ρ) hm hb)).IsUniformlyQuasilocal :=
  Potential.isUniformlyQuasilocal_gibbsSpecificationWith Γ _ fun Λ ↦
    hΦ.isQuasilocalFun_hamiltonian Λ fun B _ _ ↦ hb B

end TauCeti.Potential
