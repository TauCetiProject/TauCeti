/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.SupportedOn
public import TauCeti.Topology.LocalSpace

import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow

/-!
# Local tensor triangulated categories

A tensor triangulated category is local if its Balmer spectrum is a local space, that is, if every
open cover of the spectrum has the whole spectrum as a member. As the spectrum is quasi-compact and
T0, this holds exactly when it has a unique closed point
(`TauCeti.isLocalSpace_iff_existsUnique_isClosed_singleton`). This file translates the condition to
objects. The spectrum is local exactly when the tensor-nilpotent objects form a prime, which is then
the closed point. In other words, the category is not zero, and a tensor product is zero only if one
of the factors is tensor-nilpotent.

The category has to be nonzero in the last criterion: every object of the zero category is
tensor-nilpotent, but the spectrum is empty, and the empty space is not local.

## Main declarations

* `TauCeti.Spc.isClosed_singleton_iff_asIdeal_eq_supportedOn_empty`: the closed point of a local
  spectrum consists of the objects with empty support;
* `TauCeti.Spc.isLocalSpace_iff_isPrimeThickTensorIdeal`: the criterion by the radical of the zero
  ideal;
* `TauCeti.Spc.isLocalSpace_iff_forall_isZero_tensorObj`: the criterion by tensor products.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Definition 4.1 and Proposition 4.2.
-/

public section

namespace TauCeti.Spc

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated Set

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- A prime is a specialization of every point exactly when it consists of the objects
with empty support. -/
theorem forall_specializes_iff_asIdeal_eq_supportedOn_empty {M : Spc C} :
    (∀ P : Spc C, P ⤳ M) ↔ M.asIdeal = supportedOn ∅ := by
  have hle (P : Spc C) : supportedOn ∅ ≤ P.asIdeal :=
    supportedOn_compl_singleton P ▸ supportedOn_mono (empty_subset _)
  refine ⟨fun h ↦ (hle M).antisymm' ?_, fun h P ↦ specializes_iff.2 (h ▸ hle P)⟩
  rw [supportedOn_eq_iInf]
  exact le_iInf fun P ↦ specializes_iff.1 (h P)

/-- In a local spectrum, the closed point is the prime of objects with empty support.
In particular it belongs to every nonempty object support. -/
theorem isClosed_singleton_iff_asIdeal_eq_supportedOn_empty [IsLocalSpace (Spc C)] {M : Spc C} :
    IsClosed ({M} : Set (Spc C)) ↔ M.asIdeal = supportedOn ∅ :=
  IsLocalSpace.isClosed_singleton_iff.trans forall_specializes_iff_asIdeal_eq_supportedOn_empty

/-- The Balmer spectrum is local exactly when the objects with empty support form a prime. -/
theorem isLocalSpace_iff_isPrimeThickTensorIdeal_supportedOn_empty :
    IsLocalSpace (Spc C) ↔ (supportedOn (∅ : Set (Spc C))).IsPrimeThickTensorIdeal := by
  simp only [isLocalSpace_iff, forall_specializes_iff_asIdeal_eq_supportedOn_empty]
  exact ⟨fun ⟨M, h⟩ ↦ h ▸ M.isPrime, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

variable [BraidedCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
  [∀ X : C, (tensorLeft X).IsTriangulated]

/-- **Local categories and the zero ideal.** The Balmer spectrum is local exactly when the radical
of the ideal of the zero objects, which consists of the tensor-nilpotent objects, is prime. -/
theorem isLocalSpace_iff_isPrimeThickTensorIdeal :
    IsLocalSpace (Spc C) ↔
      (radicalThickTensorIdealClosure (IsZero (C := C))).IsPrimeThickTensorIdeal := by
  rw [isLocalSpace_iff_isPrimeThickTensorIdeal_supportedOn_empty, supportedOn_empty]

/-- **Local categories and tensor products** (Balmer 2010, Proposition 4.2). The Balmer spectrum is
local exactly when the category is not zero and a tensor product is zero only if one of the factors
is tensor-nilpotent. -/
theorem isLocalSpace_iff_forall_isZero_tensorObj :
    IsLocalSpace (Spc C) ↔ ¬ IsZero (𝟙_ C) ∧ ∀ X Y : C, IsZero (X ⊗ Y) →
      (∃ n : ℕ, IsZero (tensorPow X n)) ∨ ∃ n : ℕ, IsZero (tensorPow Y n) := by
  rw [isLocalSpace_iff_isPrimeThickTensorIdeal_supportedOn_empty]
  simp only [← supportedOn_empty_iff]
  refine ⟨fun h ↦ ⟨fun h1 ↦ ?_, fun X Y hXY ↦ ?_⟩, fun ⟨h1, h⟩ ↦ ⟨?_, fun {X Y} hXY ↦ ?_⟩⟩
  · exact (supportedOn ∅).not_prop_unit (prop_of_isZero _ h1)
  · exact h.prop_or_prop (prop_of_isZero _ hXY)
  · rwa [Ne, eq_top_iff_prop_unit, supportedOn_iff, subset_empty_iff, supp_unit,
      univ_eq_empty_iff, isEmpty_iff]
  · -- Some power of `X ⊗ Y` is zero, and it is the tensor product of powers of `X` and `Y`.
    obtain ⟨n, hn⟩ := supportedOn_empty_iff.1 hXY
    exact (h _ _ (hn.of_iso (tensorPowTensorIso X Y n).symm)).imp
      (prop_of_prop_tensorPow _) (prop_of_prop_tensorPow _)

end TauCeti.Spc
