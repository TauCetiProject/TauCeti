/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Capacity.Relative
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Spectrum

/-!
# Upper bounds on Hofer–Zehnder capacities from spectral selections

Let `σ` be a nondegenerate weakly exact two-form on a boundaryless Lindelöf manifold `M` modelled
on a finite-dimensional space, and `F : M → ℝ` a function, regular enough for Sard's theorem and
bounded above, whose Hamiltonian vector field has no nonconstant contractible periodic orbit of
period at most `τ > 0`. Floer theory attaches to a class `α` and to each Hamiltonian `s F` a
spectral invariant `ρ(s) = ρ(α; s F)`, a value of the contractible action spectrum of `s F`
depending continuously on `s`. The contractible `1`-periodic orbits of `s F`, for `0 < s ≤ τ`, are
the constant loops at the critical points of `F`, so `ρ(s) = -s F(x)` for a single critical point
`x` (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_criticalPoints_forall_eq_neg_mul`). If the
selection is at most `-s₀ max F` at a single time `s₀ ∈ (0, τ]`, which is how the class enters
through its value for small `s₀`, then `x` is a maximum of `F`, and

`ρ(s) = -s max F` for every `s ∈ (0, τ]`

(`TauCeti.SmoothTwoForm.IsNondegenerate.eq_neg_mul_iSup_of_mem_contractibleActionSpectrum`).

Read the other way, this is a criterion for fast periodic orbits: if such a selection satisfies
`ρ(τ) > -τ max F`, then some level of `F` carries a closed characteristic contractible in `M` of
period at most `τ`
(`IsNondegenerate.exists_hasContractibleClosedCharacteristicOfPeriodLE_of_neg_mul_iSup_lt`).
This is the fast-orbit lemma in the proofs of the criteria of Barraud, Damian, Humilière and Oancea
for contractible almost existence and for finiteness of the `π₁`-sensitive Hofer–Zehnder capacity,
following Irie: there `ρ(1) ≥ -c` because the class dies in symplectic homology below the action
`c`.

The Hamiltonians admissible for the `π₁`-sensitive Hofer–Zehnder capacities, with contractibility
tested in `M`, have no such fast orbits of period at most `1`. So if every admissible `F` carries a
spectral selection on `(0, 1]` that is at most `-s₀ max F` at some time `s₀` and at least `-c` at
time `1`, then the capacity is at most `c`: for the capacity `c°_HZ(U; M)` of a set `U`
(`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleHZCapacity_univ_le_ofReal`), and for the
relative capacity `c°_HZ(V, Z)` in `M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.relContractibleHZCapacity_univ_le_ofReal`).

These bounds test contractibility in `M`. Testing it in a retract `W` of `M` containing the support
region gives the same capacities (`TauCeti.Geometry.Symplectic.Capacity.Retract`). A Liouville
domain is a retract of its completion (`TauCeti.liouvilleRetraction`), so the capacity `c°_HZ(W)` of
a Liouville domain is that of `W` in its completion, to which the bounds apply.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.eq_neg_mul_iSup_of_mem_contractibleActionSpectrum`: a
  continuous selection of the spectra of `s F`, at most `-s₀ max F` at one time, is `-s max F`.
* `IsNondegenerate.exists_hasContractibleClosedCharacteristicOfPeriodLE_of_neg_mul_iSup_lt`: the
  fast-orbit criterion.
* `TauCeti.SmoothTwoForm.IsNondegenerate.contractibleHZCapacity_univ_le_ofReal`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.relContractibleHZCapacity_univ_le_ofReal`: spectral
  selections bound the capacities.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §5.1 (Proposition 5.5 and Lemma 5.7) and
  §6.1 (Proposition 6.6).
* K. Irie, *Hofer–Zehnder capacity of unit disk cotangent bundles and the loop product*, J. Eur.
  Math. Soc. 16 (2014), 2477–2497.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {F : M → ℝ}

section Spectral

variable [LindelofSpace M] {τ : ℝ} {ρ : ℝ → ℝ}

/-- **A spectral selection along `s F` normalised at one time is `-s max F`.** Let `σ` be a
nondegenerate weakly exact two-form on a boundaryless Lindelöf manifold modelled on a space of
finite dimension `m`, and `F` a `C^n` function, `n ≥ max m 1`, bounded above, such that no level
of `F` carries a closed characteristic contractible in `M` of period at most `τ`. Let `ρ` be
continuous on `(0, τ]`, with `ρ(s)` in the contractible action spectrum of `s F` for every
`s ∈ (0, τ]`, and `ρ(s₀) ≤ -s₀ sup F` for some `s₀ ∈ (0, τ]`. Then `ρ(s) = -s sup F` for every
`s ∈ (0, τ]`. -/
theorem eq_neg_mul_iSup_of_mem_contractibleActionSpectrum (h : σ.IsNondegenerate)
    (hω : IsWeaklyExact σ.val) {n : ℕ} (hF : ContMDiff I 𝓘(ℝ) n F)
    (hn : max (Module.finrank ℝ E) 1 ≤ n) (hbdd : BddAbove (range F))
    (hno : ∀ c, ¬σ.HasContractibleClosedCharacteristicOfPeriodLE univ F c τ)
    (hρ : ContinuousOn ρ (Ioc 0 τ))
    (hρS : ∀ s ∈ Ioc 0 τ, ρ s ∈ σ.contractibleActionSpectrum fun _ ↦ s • F)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioc 0 τ) (hρs₀ : ρ s₀ ≤ -(s₀ * ⨆ x, F x)) :
    ∀ s ∈ Ioc 0 τ, ρ s = -(s * ⨆ x, F x) := by
  -- A fast orbit of period at most `|s| = s ≤ τ` would be one of period at most `τ`.
  have hno' (s : ℝ) (hs : s ∈ Ioc 0 τ) (c : ℝ) :
      ¬σ.HasContractibleClosedCharacteristicOfPeriodLE univ F c |s| := fun hc ↦
    hno c (hc.mono subset_rfl ((abs_of_pos hs.1).trans_le hs.2))
  obtain ⟨x, -, hρx⟩ := h.exists_mem_criticalPoints_forall_eq_neg_mul hω hF hn isPreconnected_Ioc
    ⟨s₀, hs₀⟩ (fun s hs ↦ hs.1.ne') hno' hρ hρS
  -- The normalisation at `s₀` forces `F x ≥ sup F`, so `x` is a maximum.
  have hFx : F x = ⨆ x, F x := by
    refine le_antisymm (le_ciSup hbdd x) ?_
    have := hρx s₀ hs₀ ▸ hρs₀
    exact le_of_mul_le_mul_left (neg_le_neg_iff.1 this) hs₀.1
  exact fun s hs ↦ hFx ▸ hρx s hs

/-- **Fast-orbit criterion.** Let `σ` be a nondegenerate weakly exact two-form on a boundaryless
Lindelöf manifold modelled on a space of finite dimension `m`, and `F` a `C^n` function,
`n ≥ max m 1`, bounded above. Let `ρ` be continuous on `(0, τ]`, with `ρ(s)` in the contractible
action spectrum of `s F` for every `s ∈ (0, τ]`, and `ρ(s₀) ≤ -s₀ sup F` for some `s₀ ∈ (0, τ]`. If
`ρ(τ) > -τ sup F`, then some level of `F` carries a closed characteristic contractible in `M` of
period at most `τ`. -/
theorem exists_hasContractibleClosedCharacteristicOfPeriodLE_of_neg_mul_iSup_lt
    (h : σ.IsNondegenerate) (hω : IsWeaklyExact σ.val) {n : ℕ} (hF : ContMDiff I 𝓘(ℝ) n F)
    (hn : max (Module.finrank ℝ E) 1 ≤ n) (hbdd : BddAbove (range F))
    (hρ : ContinuousOn ρ (Ioc 0 τ))
    (hρS : ∀ s ∈ Ioc 0 τ, ρ s ∈ σ.contractibleActionSpectrum fun _ ↦ s • F)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioc 0 τ) (hρs₀ : ρ s₀ ≤ -(s₀ * ⨆ x, F x))
    (hlt : -(τ * ⨆ x, F x) < ρ τ) :
    ∃ c, σ.HasContractibleClosedCharacteristicOfPeriodLE univ F c τ := by
  by_contra! hno
  have hτ : τ ∈ Ioc 0 τ := ⟨hs₀.1.trans_le hs₀.2, le_rfl⟩
  exact hlt.ne' ((h.eq_neg_mul_iSup_of_mem_contractibleActionSpectrum hω hF hn hbdd hno hρ hρS
    hs₀ hρs₀) τ hτ)

/-- A Hofer–Zehnder normalised function whose Hamiltonian vector field has no nonconstant periodic
orbit of period at most `1` contractible in `M`, and which carries a spectral selection on `(0, 1]`
at most `-s₀ sup F` at some time `s₀` and at least `-c` at time `1`, has `sup F ≤ c`. -/
private theorem iSup_le_of_isHZNormalized (h : σ.IsNondegenerate) (hω : IsWeaklyExact σ.val)
    {U : Set M} (hF : IsHZNormalized I U F)
    (hfast : ∀ (T : ℝ) (γ : ℝ → M), 0 < T → T ≤ 1 →
      IsMIntegralCurve γ (σ.hamiltonianVectorField F) → Function.Periodic γ T →
      (∃ g : C(AddCircle T, (univ : Set M)), g.Nullhomotopic ∧ ∀ t : ℝ, (g t : M) = γ t) →
      ∀ t, γ t = γ 0)
    {c : ℝ} (hρ : ContinuousOn ρ (Ioc 0 1))
    (hρS : ∀ s ∈ Ioc 0 1, ρ s ∈ σ.contractibleActionSpectrum fun _ ↦ s • F)
    (hs₀ : ∃ s₀ ∈ Ioc 0 1, ρ s₀ ≤ -(s₀ * ⨆ x, F x)) (hc : -c ≤ ρ 1) :
    ⨆ x, F x ≤ c := by
  obtain ⟨s₀, hs₀, hρs₀⟩ := hs₀
  have hno (c' : ℝ) : ¬σ.HasContractibleClosedCharacteristicOfPeriodLE univ F c' 1 :=
    fun hc' ↦ by
      obtain ⟨T, γ, hT, hT1, hγ, hper, ⟨t, ht⟩, -, hg⟩ :=
        hasContractibleClosedCharacteristicOfPeriodLE_iff.1 hc'
      exact ht (hfast T γ hT hT1 hγ hper hg t)
  have hbdd : BddAbove (range F) :=
    hF.contMDiff.continuous.bddAbove_range_of_hasCompactSupport hF.isCompact_tsupport
  have h1 := (h.eq_neg_mul_iSup_of_mem_contractibleActionSpectrum hω
    (hF.contMDiff.of_le (by simp) : ContMDiff I 𝓘(ℝ) (max (Module.finrank ℝ E) 1) F)
    le_rfl hbdd hno hρ hρS hs₀ hρs₀) 1 ⟨one_pos, le_rfl⟩
  rw [one_mul] at h1
  linarith

/-- **Spectral selections bound the capacity of a set.** Let `σ` be a nondegenerate weakly exact
two-form on a boundaryless Lindelöf manifold `M` modelled on a finite-dimensional space, `U ⊆ M`
and `c : ℝ`. Suppose that every Hamiltonian `F` admissible for `U` in `M` carries a continuous
selection `ρ` of the contractible action spectra of the `s F`, `s ∈ (0, 1]`, with
`ρ(s₀) ≤ -s₀ max F` for some `s₀ ∈ (0, 1]` and `ρ(1) ≥ -c`. Then `c°_HZ(U; M) ≤ c`. -/
theorem contractibleHZCapacity_univ_le_ofReal (h : σ.IsNondegenerate) (hω : IsWeaklyExact σ.val)
    {U : Set M} {c : ℝ}
    (hρ : ∀ F, σ.IsContractibleHZAdmissible univ U F → ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Ioc 0 1) ∧
      (∀ s ∈ Ioc 0 1, ρ s ∈ σ.contractibleActionSpectrum fun _ ↦ s • F) ∧
      (∃ s₀ ∈ Ioc 0 1, ρ s₀ ≤ -(s₀ * ⨆ x, F x)) ∧ -c ≤ ρ 1) :
    σ.contractibleHZCapacity univ U ≤ ENNReal.ofReal c := by
  refine contractibleHZCapacity_le_iff.2 fun F hF ↦ ENNReal.ofReal_le_ofReal ?_
  obtain ⟨ρ, hcont, hS, hs₀, hc⟩ := hρ F hF
  exact iSup_le_of_isHZNormalized h hω hF.toIsHZNormalized hF.eq_of_isMIntegralCurve hcont hS hs₀
    hc

/-- **Spectral selections bound the relative capacity.** Let `σ` be a nondegenerate weakly exact
two-form on a boundaryless Lindelöf manifold `M` modelled on a finite-dimensional space,
`V, Z ⊆ M` and `c : ℝ`. Suppose that every `(V, Z)`-admissible Hamiltonian `F` in `M` carries a
continuous selection `ρ` of the contractible action spectra of the `s F`, `s ∈ (0, 1]`, with
`ρ(s₀) ≤ -s₀ max F` for some `s₀ ∈ (0, 1]` and `ρ(1) ≥ -c`. Then `c°_HZ(V, Z) ≤ c` in `M`. -/
theorem relContractibleHZCapacity_univ_le_ofReal (h : σ.IsNondegenerate)
    (hω : IsWeaklyExact σ.val) {V Z : Set M} {c : ℝ}
    (hρ : ∀ F, σ.IsRelContractibleHZAdmissible univ V Z F → ∃ ρ : ℝ → ℝ,
      ContinuousOn ρ (Ioc 0 1) ∧
      (∀ s ∈ Ioc 0 1, ρ s ∈ σ.contractibleActionSpectrum fun _ ↦ s • F) ∧
      (∃ s₀ ∈ Ioc 0 1, ρ s₀ ≤ -(s₀ * ⨆ x, F x)) ∧ -c ≤ ρ 1) :
    σ.relContractibleHZCapacity univ V Z ≤ ENNReal.ofReal c := by
  refine relContractibleHZCapacity_le_iff.2 fun F hF ↦ ENNReal.ofReal_le_ofReal ?_
  obtain ⟨ρ, hcont, hS, hs₀, hc⟩ := hρ F hF
  exact iSup_le_of_isHZNormalized h hω hF.toIsHZNormalized hF.eq_of_isMIntegralCurve hcont hS hs₀
    hc

end Spectral

end IsNondegenerate

end SmoothTwoForm

end TauCeti
