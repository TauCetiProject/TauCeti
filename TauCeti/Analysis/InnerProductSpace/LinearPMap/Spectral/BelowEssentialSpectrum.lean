/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.EssentialSpectrum
public import TauCeti.LinearAlgebra.LinearPMap.PointSpectralSubspace
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.PointMass

/-!
# The spectral subspaces below the essential spectrum

Let `A` be a self-adjoint operator on a complex Hilbert space which is bounded below, with spectral
measure `P_A`, and let `c` be less than the infimum of the essential spectrum of `A`. The spectrum
of `A` in `(-∞, c]` lies in a compact interval disjoint from the essential spectrum, so it consists
of finitely many eigenvalues of finite multiplicity. Hence:

* `P_A(B)` has finite rank for every `B ⊆ (-∞, c]`
  (`IsSelfAdjoint.finiteDimensional_range_spectralPVM_proj_of_subset_Iic`);
* the range of `P_A((-∞, c))` is the sum of the eigenspaces of `A` at the eigenvalues less than `c`
  (`IsSelfAdjoint.range_spectralPVM_proj_Iio_eq_pointSpectralSubspace`).

The infimum of the essential spectrum is taken in `EReal`, so it is `⊤` if the essential spectrum is
empty.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS (2009), §4.3 and §6.4.
-/

public section

open Complex LinearPMap Set TauCeti
open scoped InnerProductSpace

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {γ c : ℝ}

omit [CompleteSpace H] in
/-- A real number less than the infimum of the essential spectrum is not in it, and neither is any
smaller one. -/
theorem _root_.LinearPMap.ofReal_notMem_essentialSpectrum_of_lt_iInf
    (hc : (c : EReal) < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal)) {s : ℝ}
    (hs : s ≤ c) : (s : ℂ) ∉ A.essentialSpectrum := fun h ↦
  (hc.trans_le (iInf₂_le s h)).not_ge (EReal.coe_le_coe_iff.2 hs)

/-- For an operator bounded below by `γ`, the spectral subspace of a set of reals at most `c` is
contained in that of `[γ, c]`. -/
theorem range_spectralPVM_proj_le_range_Icc (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ) {B : Set ℝ}
    (hB : MeasurableSet B) (hBc : B ⊆ Iic c) :
    ((A.spectralPVM hA).proj B hB).range ≤
      ((A.spectralPVM hA).proj (Icc γ c) measurableSet_Icc).range := by
  have hsub : B ⊆ Iio γ ∪ Icc γ c := fun s hs ↦
    (lt_or_ge s γ).imp mem_Iio.2 fun h ↦ ⟨h, hBc hs⟩
  refine ((A.spectralPVM hA).range_proj_mono hsub hB
    (measurableSet_Iio.union measurableSet_Icc)).trans ?_
  rw [ProjValMeasure.range_proj_union _ measurableSet_Iio measurableSet_Icc,
    (ProjValMeasure.proj_eq_zero_iff_range_eq_bot _ _).1
      ((hA.spectralPVM_proj_Iio_eq_zero_iff γ).2 hγ), bot_sup_eq]

/-- **Finite rank below the essential spectrum.** If a self-adjoint operator is bounded below and
`c` is less than the infimum of its essential spectrum, then the spectral projection of every set of
reals at most `c` has finite rank. -/
theorem finiteDimensional_range_spectralPVM_proj_of_subset_Iic (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ)
    (hc : (c : EReal) < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal)) {B : Set ℝ}
    (hB : MeasurableSet B) (hBc : B ⊆ Iic c) :
    FiniteDimensional ℂ ((A.spectralPVM hA).proj B hB).range := by
  have hK : FiniteDimensional ℂ ((A.spectralPVM hA).proj (Icc γ c) measurableSet_Icc).range :=
    hA.finiteDimensional_range_spectralPVM_proj_of_isCompact isCompact_Icc fun _ hs ↦
      ofReal_notMem_essentialSpectrum_of_lt_iInf hc hs.2
  exact Submodule.finiteDimensional_of_le (hA.range_spectralPVM_proj_le_range_Icc hγ hB hBc)

/-- **The spectral subspace below the essential spectrum.** If a self-adjoint operator `A` is
bounded below and `c` is less than the infimum of its essential spectrum, then the range
of `P_A((-∞, c))` is the sum of the eigenspaces of `A` at the eigenvalues less than `c`. -/
theorem range_spectralPVM_proj_Iio_eq_pointSpectralSubspace (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ)
    (hc : (c : EReal) < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal)) :
    ((A.spectralPVM hA).proj (Iio c) measurableSet_Iio).range =
      A.pointSpectralSubspace (Iio c) := by
  have hK := A.finite_inter_spectrum_of_isCompact (isCompact_Icc.image Complex.continuous_ofReal)
    (disjoint_left.2 (by
      rintro _ ⟨s, hs, rfl⟩
      exact ofReal_notMem_essentialSpectrum_of_lt_iInf hc hs.2) :
        Disjoint (((↑) : ℝ → ℂ) '' Icc γ c) A.essentialSpectrum)
  refine hA.range_spectralPVM_proj_eq_pointSpectralSubspace measurableSet_Iio
    ((hK.preimage Complex.ofReal_injective.injOn).subset fun s hs ↦ ?_)
  have hγs : γ ≤ s := hA.realSpectrum_subset_Ici hγ (mem_realSpectrum_iff.2 hs.2)
  exact ⟨⟨s, ⟨hγs, le_of_lt hs.1⟩, rfl⟩, hs.2⟩

end IsSelfAdjoint
