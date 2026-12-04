/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Resolvent.Characterization

/-!
# Point, continuous and residual spectrum of a partial linear map

For a partial linear map `A : X →ₗ.[𝕜] X` and a scalar `z`, consider the shift
`z • I - A : D(A) → X`. This file splits the spectrum of `A` by the behaviour of the shift:

* the **point spectrum** `LinearPMap.pointSpectrum A`: the shift is not injective, that is `z` is
  an eigenvalue;
* the **continuous spectrum** `LinearPMap.continuousSpectrum A`: the shift is injective with dense
  range, but not surjective;
* the **residual spectrum** `LinearPMap.residualSpectrum A`: the shift is injective and its range
  is not dense.

The shift `z • I - A` differs from `A - z • I` by a sign, which changes neither its kernel nor its
range, so these are the usual parts of the spectrum.

The three parts are pairwise disjoint (`LinearPMap.disjoint_pointSpectrum_continuousSpectrum`,
`LinearPMap.disjoint_pointSpectrum_residualSpectrum`,
`LinearPMap.disjoint_continuousSpectrum_residualSpectrum`) and none meets the resolvent set. For a
closed operator on a Banach space they cover the spectrum
(`LinearPMap.IsClosed.spectrum_eq_union`): by the closed graph theorem a bijective shift has a
bounded inverse (`LinearPMap.IsClosed.mem_resolventSet_iff_bijective`), so a point of the spectrum
whose shift is injective has a shift that is not surjective. The continuous spectrum consists of
the `z` whose shift is injective with dense range that is not closed
(`LinearPMap.mem_continuousSpectrum_iff_not_isClosed_range`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2009, Chapter 2.
* T. Kato, *Perturbation Theory for Linear Operators*, Section III.6.
-/

public section

open Set

namespace LinearPMap

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {A : X →ₗ.[𝕜] X} {z : 𝕜}

/-- The **point spectrum** of a partial linear map `A`: the scalars `z` whose shift
`z • I - A : D(A) → X` is not injective, that is the eigenvalues of `A`. -/
def pointSpectrum (A : X →ₗ.[𝕜] X) : Set 𝕜 :=
  {z | ¬Function.Injective fun x : A.domain ↦ z • (x : X) - A x}

/-- The **continuous spectrum** of a partial linear map `A`: the scalars `z` whose shift
`z • I - A : D(A) → X` is injective with dense range, but not surjective. -/
def continuousSpectrum (A : X →ₗ.[𝕜] X) : Set 𝕜 :=
  {z | Function.Injective (fun x : A.domain ↦ z • (x : X) - A x) ∧
    DenseRange (fun x : A.domain ↦ z • (x : X) - A x) ∧
    ¬Function.Surjective fun x : A.domain ↦ z • (x : X) - A x}

/-- The **residual spectrum** of a partial linear map `A`: the scalars `z` whose shift
`z • I - A : D(A) → X` is injective with a range that is not dense. -/
def residualSpectrum (A : X →ₗ.[𝕜] X) : Set 𝕜 :=
  {z | Function.Injective (fun x : A.domain ↦ z • (x : X) - A x) ∧
    ¬DenseRange fun x : A.domain ↦ z • (x : X) - A x}

/-- Membership in the point spectrum: the shift `z • I - A` is not injective. -/
theorem mem_pointSpectrum_iff :
    z ∈ A.pointSpectrum ↔ ¬Function.Injective fun x : A.domain ↦ z • (x : X) - A x :=
  Iff.rfl

/-- Membership in the continuous spectrum: the shift `z • I - A` is injective with dense range,
but not surjective. -/
theorem mem_continuousSpectrum_iff :
    z ∈ A.continuousSpectrum ↔ Function.Injective (fun x : A.domain ↦ z • (x : X) - A x) ∧
      DenseRange (fun x : A.domain ↦ z • (x : X) - A x) ∧
      ¬Function.Surjective fun x : A.domain ↦ z • (x : X) - A x :=
  Iff.rfl

/-- Membership in the residual spectrum: the shift `z • I - A` is injective and its range is not
dense. -/
theorem mem_residualSpectrum_iff :
    z ∈ A.residualSpectrum ↔ Function.Injective (fun x : A.domain ↦ z • (x : X) - A x) ∧
      ¬DenseRange fun x : A.domain ↦ z • (x : X) - A x :=
  Iff.rfl

/-- A scalar is in the point spectrum exactly when it has an eigenvector in the domain. -/
theorem mem_pointSpectrum_iff_exists :
    z ∈ A.pointSpectrum ↔ ∃ x : A.domain, (x : X) ≠ 0 ∧ A x = z • (x : X) := by
  let L : A.domain →ₗ[𝕜] X := z • A.domain.subtype - A.toFun
  have hL : ⇑L = fun x : A.domain ↦ z • (x : X) - A x := rfl
  rw [mem_pointSpectrum_iff, ← hL, injective_iff_map_eq_zero]
  simp only [not_forall, exists_prop, hL, sub_eq_zero, ne_eq, Submodule.coe_eq_zero]
  exact exists_congr fun x ↦ ⟨fun h ↦ ⟨h.2, h.1.symm⟩, fun h ↦ ⟨h.2.symm, h.1⟩⟩

/-- The point and continuous spectra are disjoint. -/
theorem disjoint_pointSpectrum_continuousSpectrum :
    Disjoint A.pointSpectrum A.continuousSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h h'.1

/-- The point and residual spectra are disjoint. -/
theorem disjoint_pointSpectrum_residualSpectrum :
    Disjoint A.pointSpectrum A.residualSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h h'.1

/-- The continuous and residual spectra are disjoint. -/
theorem disjoint_continuousSpectrum_residualSpectrum :
    Disjoint A.continuousSpectrum A.residualSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h'.2 h.2.1

/-- A point of the resolvent set is not in the point spectrum. -/
theorem disjoint_resolventSet_pointSpectrum : Disjoint A.resolventSet A.pointSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h' (smul_sub_bijective h).1

/-- A point of the resolvent set is not in the continuous spectrum. -/
theorem disjoint_resolventSet_continuousSpectrum :
    Disjoint A.resolventSet A.continuousSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h'.2.2 (smul_sub_bijective h).2

/-- A point of the resolvent set is not in the residual spectrum. -/
theorem disjoint_resolventSet_residualSpectrum :
    Disjoint A.resolventSet A.residualSpectrum :=
  disjoint_left.2 fun _ h h' ↦ h'.2 (smul_sub_bijective h).2.denseRange

/-- The point spectrum lies in the spectrum. -/
theorem pointSpectrum_subset_spectrum : A.pointSpectrum ⊆ A.spectrum :=
  fun z h ↦ (A.mem_spectrum_iff z).2 fun h' ↦
    disjoint_left.1 disjoint_resolventSet_pointSpectrum h' h

/-- The continuous spectrum lies in the spectrum. -/
theorem continuousSpectrum_subset_spectrum : A.continuousSpectrum ⊆ A.spectrum :=
  fun z h ↦ (A.mem_spectrum_iff z).2 fun h' ↦
    disjoint_left.1 disjoint_resolventSet_continuousSpectrum h' h

/-- The residual spectrum lies in the spectrum. -/
theorem residualSpectrum_subset_spectrum : A.residualSpectrum ⊆ A.spectrum :=
  fun z h ↦ (A.mem_spectrum_iff z).2 fun h' ↦
    disjoint_left.1 disjoint_resolventSet_residualSpectrum h' h

/-- **The continuous spectrum through the range.** A scalar `z` is in the continuous spectrum
exactly when the shift `z • I - A` is injective with dense range that is not closed. -/
theorem mem_continuousSpectrum_iff_not_isClosed_range :
    z ∈ A.continuousSpectrum ↔ Function.Injective (fun x : A.domain ↦ z • (x : X) - A x) ∧
      DenseRange (fun x : A.domain ↦ z • (x : X) - A x) ∧
      ¬_root_.IsClosed (range fun x : A.domain ↦ z • (x : X) - A x) := by
  rw [mem_continuousSpectrum_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hd ↦ not_congr ⟨fun hs ↦ ?_, fun hc ↦ ?_⟩
  · rw [hs.range_eq]
    exact isClosed_univ
  · exact range_eq_univ.1 (hc.closure_eq ▸ hd.closure_range)

variable [CompleteSpace X]

/-- **The parts of the spectrum of a closed operator.** For a closed partial linear map on a
Banach space, the spectrum is the union of the point, continuous and residual spectra. -/
theorem IsClosed.spectrum_eq_union (hA : A.IsClosed) :
    A.spectrum = A.pointSpectrum ∪ A.continuousSpectrum ∪ A.residualSpectrum := by
  refine Subset.antisymm (fun z hz ↦ ?_) (union_subset (union_subset
    pointSpectrum_subset_spectrum continuousSpectrum_subset_spectrum)
    residualSpectrum_subset_spectrum)
  rw [mem_spectrum_iff, hA.mem_resolventSet_iff_bijective] at hz
  by_cases hi : Function.Injective fun x : A.domain ↦ z • (x : X) - A x
  · by_cases hd : DenseRange fun x : A.domain ↦ z • (x : X) - A x
    · exact Or.inl (Or.inr ⟨hi, hd, fun hs ↦ hz ⟨hi, hs⟩⟩)
    · exact Or.inr ⟨hi, hd⟩
  · exact Or.inl (Or.inl hi)

/-- For a closed partial linear map on a Banach space, the resolvent set and the point,
continuous and residual spectra cover the scalars. -/
theorem IsClosed.resolventSet_union_eq_univ (hA : A.IsClosed) :
    A.resolventSet ∪ (A.pointSpectrum ∪ A.continuousSpectrum ∪ A.residualSpectrum) = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases hz : z ∈ A.resolventSet
  · exact Or.inl hz
  · exact Or.inr (hA.spectrum_eq_union ▸ (A.mem_spectrum_iff z).2 hz)

end LinearPMap
