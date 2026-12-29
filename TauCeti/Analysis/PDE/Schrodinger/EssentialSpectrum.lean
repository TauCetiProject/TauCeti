/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.LocalCompactness
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.CompactPerturbation

/-!
# The essential spectrum of `-Δ + V` for a potential vanishing at infinity

Let `E` be a nonzero finite-dimensional real inner product space, `F` a nonzero finite-dimensional
complex inner product space and `V : E → ℝ` an essentially bounded potential that vanishes at
infinity (`MeasureTheory.VanishesAtInfinity`). The resolvents of the Schrödinger operator
`H_V = -Δ + V` on `L²(E; F)` and of the free Hamiltonian `H₀ = -Δ` differ by a compact operator
(`TauCeti.isCompactOperator_resolvent_schrodingerOperator_sub`), so by Weyl's theorem
(`IsSelfAdjoint.essentialSpectrum_eq_of_isCompactOperator_resolvent_sub`) the two operators have
the same essential spectrum, which for `H₀` is `[0, ∞)`
(`TauCeti.essentialSpectrum_freeHamiltonian`).

So the only spectrum of `H_V` outside `[0, ∞)` consists of isolated eigenvalues of finite
multiplicity, and these lie in `[ess inf V, 0)`. If moreover `V ≥ 0`, there are none, and the
spectrum of `H_V` is `[0, ∞)`.

The decay of `V` cannot be dropped: the constant potential `1` gives the spectrum `[1, ∞)`
(`TauCeti.spectrum_schrodingerOperator_const`), and its essential spectrum is not `[0, ∞)`.

## Main results

* `TauCeti.essentialSpectrum_schrodingerOperator`: `σ_ess(-Δ + V) = [0, ∞)`.
* `TauCeti.discreteSpectrum_schrodingerOperator_subset_Ico`: the discrete spectrum lies in
  `[ess inf V, 0)`.
* `TauCeti.spectrum_schrodingerOperator_of_ae_nonneg`: for `V ≥ 0` the spectrum is `[0, ∞)`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Theorem 10.2.
* H. L. Cycon, R. G. Froese, W. Kirsch, B. Simon, *Schrödinger Operators*, Springer 1987,
  Chapter 1.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [FiniteDimensional ℂ F] [Nontrivial F] {V : E → ℝ}

/-- **The essential spectrum of `-Δ + V` is `[0, ∞)`** for an essentially bounded real potential
`V` vanishing at infinity: the potential leaves the essential spectrum of `-Δ` unchanged. -/
theorem essentialSpectrum_schrodingerOperator (hV : MemLp V ∞ volume)
    (hV₀ : VanishesAtInfinity V volume) :
    (schrodingerOperator F V).essentialSpectrum = Complex.ofReal '' Ici 0 := by
  have hI : RCLike.im Complex.I ≠ 0 := by simp
  have hH₀ := isSelfAdjoint_freeHamiltonian (E := E) (F := F) (1 / 2)
  have hHV := isSelfAdjoint_schrodingerOperator (F := F) hV
  have hz₀ := hH₀.mem_continuousResolventSet_of_im_ne_zero hI
  have hzV := hHV.mem_continuousResolventSet_of_im_ne_zero hI
  rw [hHV.essentialSpectrum_eq_of_isCompactOperator_resolvent_sub hH₀ hzV hz₀
    (isCompactOperator_resolvent_schrodingerOperator_sub hV hV₀ hz₀ hzV),
    essentialSpectrum_freeHamiltonian one_half_pos]

/-- **The discrete spectrum of `-Δ + V` lies in `[ess inf V, 0)`** for an essentially bounded real
potential `V` vanishing at infinity: the part of the spectrum of `-Δ + V` below `0` consists of
isolated eigenvalues of finite multiplicity, all at least `ess inf V`. -/
theorem discreteSpectrum_schrodingerOperator_subset_Ico (hV : MemLp V ∞ volume)
    (hV₀ : VanishesAtInfinity V volume) :
    (schrodingerOperator F V).discreteSpectrum ⊆ Complex.ofReal '' Ico (essInf V volume) 0 := by
  intro z hz
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = z :=
    (isSelfAdjoint_schrodingerOperator hV).spectrum_subset_range_ofReal
      (LinearPMap.discreteSpectrum_subset_spectrum hz)
  refine ⟨t, ⟨realSpectrum_schrodingerOperator_subset_Ici hV
    (LinearPMap.mem_realSpectrum_iff.2 (LinearPMap.discreteSpectrum_subset_spectrum hz)),
    not_le.1 fun ht ↦ ?_⟩, rfl⟩
  refine LinearPMap.disjoint_discreteSpectrum_essentialSpectrum.notMem_of_mem_left hz ?_
  rw [essentialSpectrum_schrodingerOperator hV hV₀]
  exact mem_image_of_mem _ ht

/-- **The spectrum of `-Δ + V` is `[0, ∞)`** for a nonnegative essentially bounded potential `V`
vanishing at infinity. -/
theorem spectrum_schrodingerOperator_of_ae_nonneg (hV : MemLp V ∞ volume)
    (hV₀ : VanishesAtInfinity V volume) (hV0 : ∀ᵐ x ∂volume, 0 ≤ V x) :
    (schrodingerOperator F V).spectrum = Complex.ofReal '' Ici 0 := by
  have hHV := isSelfAdjoint_schrodingerOperator (F := F) hV
  refine Subset.antisymm (fun z hz ↦ ?_) ?_
  · obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = z := hHV.spectrum_subset_range_ofReal hz
    exact mem_image_of_mem _ (hHV.realSpectrum_subset_Ici
      (fun u ↦ by simpa using mul_norm_sq_le_re_inner_schrodingerOperator hV0 u)
      (LinearPMap.mem_realSpectrum_iff.2 hz))
  · rw [← essentialSpectrum_schrodingerOperator (E := E) (F := F) hV hV₀]
    exact LinearPMap.essentialSpectrum_subset_spectrum

end TauCeti
