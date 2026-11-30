/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.FramedHermitianSpace
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FrameLattice

/-!
# Euclidean lattices of framed hermitian spaces

The rational lattice cut out by the finite adelic frame becomes a full real lattice in
archimedean coordinates, for any signature. The Euclidean norm in these coordinates is the
one used for the first minimum, so these lattices can be used in Euclidean transference.

This is the lattice in the short-basis argument of `New.Space.exists_short_basis` in
[lsernau/grh-lean, `FirstMinimumShortBases.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean
-/

public noncomputable section

open Module NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace E s)

/-- The image of the rational lattice of an adelic frame in Euclidean archimedean coordinates. -/
def archLattice : Submodule ℤ (EuclideanSpace ℂ (ι × InfinitePlace E)) :=
  (V.lattice.restrictScalars ℤ).map (AddMonoidHom.mk' V.archCoords V.archCoords_add).toIntLinearMap

/-- Membership in the Euclidean lattice is exactly having a rational representative integral
in the finite frame. -/
theorem mem_archLattice_iff {z : EuclideanSpace ℂ (ι × InfinitePlace E)} :
    z ∈ V.archLattice ↔ ∃ y ∈ V.lattice, V.archCoords y = z :=
  Submodule.mem_map

/-- The coordinates of a rational vector belong to the Euclidean lattice exactly when the
vector is integral in the finite frame. -/
@[simp]
theorem archCoords_mem_archLattice_iff {y : ι → E} :
    V.archCoords y ∈ V.archLattice ↔ y ∈ V.lattice := by
  simp [V.mem_archLattice_iff, V.archCoords_injective.eq_iff]

/-- The first minimum bounds the norm of each nonzero vector in the Euclidean lattice. -/
theorem firstMinimum_le_norm_of_mem_archLattice {z : EuclideanSpace ℂ (ι × InfinitePlace E)}
    (hz : z ∈ V.archLattice) (hz₀ : z ≠ 0) : V.firstMinimum ≤ ‖z‖ := by
  obtain ⟨y, hy, rfl⟩ := V.mem_archLattice_iff.mp hz
  rw [← V.vectorLength_def]
  exact V.firstMinimum_le_vectorLength hy fun h ↦ hz₀ (h ▸ V.archCoords_zero)

/-- The image of the rational lattice in archimedean coordinates is discrete. -/
instance discreteTopology_archLattice : DiscreteTopology V.archLattice := by
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    ((Metric.isOpen_singleton_iff).2 ⟨V.firstMinimum, V.firstMinimum_pos, fun z hz ↦ ?_⟩)
  by_contra h
  have hz₀ : (z : EuclideanSpace ℂ (ι × InfinitePlace E)) ≠ 0 := fun he ↦ h (Subtype.ext he)
  exact (V.firstMinimum_le_norm_of_mem_archLattice z.property hz₀).not_gt
    (by simpa [dist_zero_right] using hz)

/-- Archimedean coordinates identify the rational and Euclidean lattices as integer modules. -/
def archLatticeEquiv : V.lattice ≃ₗ[ℤ] V.archLattice :=
  Submodule.equivMapOfInjective (AddMonoidHom.mk' V.archCoords V.archCoords_add).toIntLinearMap
    V.archCoords_injective (V.lattice.restrictScalars ℤ)

/-- The equivalence reads a lattice vector in the inverse archimedean frame. -/
@[simp]
theorem coe_archLatticeEquiv_apply (x : V.lattice) :
    (V.archLatticeEquiv x : EuclideanSpace ℂ (ι × InfinitePlace E)) = V.archCoords x :=
  (rfl)

/-- The inverse equivalence recovers the rational vector from its archimedean coordinates. -/
@[simp]
theorem archCoords_archLatticeEquiv_symm_apply (z : V.archLattice) :
    V.archCoords (V.archLatticeEquiv.symm z : ι → E) = z := by
  rw [← V.coe_archLatticeEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Archimedean coordinates of the rational lattice span the whole real Euclidean space. -/
instance isZLattice_archLattice : IsZLattice ℝ V.archLattice where
  span_top := by
    classical
    -- Both coordinate images have the same integer rank because their pullbacks are the same
    -- finite-frame lattice. Only the mixed embedding is used to calculate that rank.
    have hrank : finrank ℤ V.lattice.mixedImage = finrank ℝ (ι → mixedEmbedding.mixedSpace E) := by
      rw [V.lattice_eq_frameLattice]
      have := V.frame.2.isZLattice_mixedImage_frameLattice
      exact ZLattice.rank ℝ _
    have hdim : finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) =
        finrank ℝ (ι → mixedEmbedding.mixedSpace E) := by
      simp only [(WithLp.linearEquiv 2 ℝ (ι × InfinitePlace E → ℂ)).finrank_eq,
        Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, Fintype.card_prod, mixedEmbedding.finrank, IsTotallyComplex.finrank E,
        InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
      ac_rfl
    have hspanZ : Submodule.span ℤ (V.archLattice : Set _) = V.archLattice := Submodule.span_eq _
    have hreal := Real.finrank_eq_int_finrank_of_discrete
      (s := (V.archLattice : Set (EuclideanSpace ℂ (ι × InfinitePlace E)))) (by
      rw [hspanZ]
      infer_instance)
    rw [Set.finrank, Set.finrank, hspanZ] at hreal
    apply Submodule.eq_top_of_finrank_eq
    rw [hreal, ← V.archLatticeEquiv.finrank_eq, hdim]
    exact V.lattice.mixedImageEquiv.finrank_eq.trans hrank

end TauCeti.FramedHermitianSpace
