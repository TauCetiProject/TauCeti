/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum

/-!
# Consequences of nonnegative quasispectra

These results hold in algebras whose nonnegative elements have nonnegative quasispectrum
(`NonnegSpectrumClass`), for instance the positive elements of a C⋆-algebra.

* `TauCeti.spectrum_subset_Icc_of_nonneg_of_le_algebraMap`: if `0 ≤ a ≤ r`, then the spectrum of
  `a` lies in `[0, r]`, since `r - a` is nonnegative and its spectrum is `r` minus that of `a`.
* `Unitization.isUnit_algebraMap_add_of_nonneg`: if `0 ≤ a` in a nonunital algebra `A`, then `-r`
  lies outside the spectrum of `a` in the unitization for every `r > 0`. Hence `r + a` is
  invertible in `Unitization S A`, which is what lets expressions such as `a (r + a)⁻¹` be formed
  there.
-/

public section

namespace TauCeti

/-- If `0 ≤ a ≤ r` in an ordered algebra whose nonnegative elements have nonnegative spectrum,
then the spectrum of `a` lies in the interval `[0, r]`. -/
theorem spectrum_subset_Icc_of_nonneg_of_le_algebraMap {R A : Type*} [CommRing R]
    [PartialOrder R] [AddRightMono R] [Ring A] [PartialOrder A] [AddRightMono A] [Algebra R A]
    [NonnegSpectrumClass R A] {a : A} {r : R} (ha₀ : 0 ≤ a) (har : a ≤ algebraMap R A r) :
    spectrum R a ⊆ Set.Icc 0 r := fun _ hx ↦
  ⟨spectrum_nonneg_of_nonneg ha₀ hx, sub_nonneg.1 <| spectrum_nonneg_of_nonneg
    (sub_nonneg.2 har) (spectrum.singleton_sub_eq a r ▸ Set.sub_mem_sub rfl hx)⟩

end TauCeti

namespace Unitization

/-- If `a ≥ 0` in an algebra with nonnegative quasispectra, then `r + a` is invertible in the
unitization `Unitization S A` for every `r > 0`. -/
theorem isUnit_algebraMap_add_of_nonneg {R S A : Type*} [Field R] [PartialOrder R]
    [IsOrderedRing R] [Field S] [NonUnitalRing A] [PartialOrder A] [Algebra R S] [Module S A]
    [IsScalarTower S A A] [SMulCommClass S A A] [Module R A] [IsScalarTower R S A]
    [NonnegSpectrumClass R A] {r : R} (hr : 0 < r) {a : A} (ha : 0 ≤ a) :
    IsUnit (algebraMap R (Unitization S A) r + a) := by
  have hσ : -r ∉ spectrum R (a : Unitization S A) := by
    rw [← quasispectrum_eq_spectrum_inr' R S]
    exact fun h ↦ (neg_neg_of_pos hr).not_ge (quasispectrum_nonneg_of_nonneg a ha _ h)
  simpa [sub_eq_add_neg, add_comm] using (spectrum.notMem_iff.mp hσ).neg

end Unitization
