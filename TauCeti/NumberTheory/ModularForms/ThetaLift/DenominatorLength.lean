/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.NormalizedLength
public import TauCeti.Analysis.Normed.Ring.IntegralScalars
public import TauCeti.NumberTheory.ModularForms.ThetaLift.ProjectionDenominator
import TauCeti.Analysis.InnerProductSpace.Projection.FullLattice
import TauCeti.LinearAlgebra.Projection.LeftInverse
import TauCeti.RingTheory.Valuation.ValuationRing.Free

/-!
# Projection denominators and normalized lengths

Let `E` be a complex inner product space with a finite basis `b`, `place : ℂ →+* K` a place with
values in an ultrametric normed field, `𝔬 = place.integralScalarSubring` its valuation ring,
`L = coordinateIntegralSubmodule place b` the lattice of the vectors whose coordinates are
integral at `place`, `Z` a finite-dimensional subspace with orthogonal projection `pr_Z`, and `A`
a subspace (the admissible vectors of `TauCeti.ThetaLift.DenominatorLe`). In `Z` lie the two
`𝔬`-lattices `L ∩ Z` (`TauCeti.ThetaLift.subspaceIntegralSubmodule`) and `pr_Z (L ∩ A)`
(`TauCeti.ThetaLift.projectedIntegralSubmodule`); both are free, `L ∩ Z` is always full, and
when `Z ≤ A` the lattice `pr_Z (L ∩ A)` is full and contains `L ∩ Z`.

An endomorphism `Λ` of `Z` makes `Λ (pr_Z y)` integral for every integral `y ∈ A` exactly when
it maps `pr_Z (L ∩ A)` into `L ∩ Z`. So the determinant condition of
`TauCeti.ThetaLift.DenominatorLe`, without its condition on pairings, is a bound for the
normalized length `len(pr_Z (L ∩ A) / (L ∩ Z))` of `Submodule.normalizedLength`. Conversely,
if `n * ⟪y', φ⟫` is integral at `place` for every `φ ∈ L ∩ Z` and every `y'` integral at every
place above `p`, then a length bound with a correction `-log_ℓ ‖place n‖` per dimension of `Z`
gives the whole denominator bound, through `Λ = n • ê` for an `ê` attaining the length.

## Main definitions

* `TauCeti.ThetaLift.subspaceIntegralSubmodule`: the lattice `L ∩ Z` of `Z`.
* `TauCeti.ThetaLift.projectedIntegralSubmodule`: the lattice `pr_Z (L ∩ A)` of `Z`.

## Main results

* `TauCeti.ThetaLift.subspaceIntegralSubmodule_le_projectedIntegralSubmodule`: for `Z ≤ A`,
  `L ∩ Z ≤ pr_Z (L ∩ A)`.
* `TauCeti.ThetaLift.fg_projectedIntegralSubmodule`: the projected integral module is finitely
  generated for a finite basis.
* `TauCeti.ThetaLift.normalizedLength_projectedIntegralSubmodule_le`: enlarging the admissible
  subspace increases the normalized length of its full projected lattice modulo `L ∩ Z`.
* `TauCeti.ThetaLift.normalizedLength_projectedIntegralSubmodule_eq_iff`: for base `ℓ > 1`,
  equality of these lengths detects equality of the projected lattices.
* `TauCeti.ThetaLift.exists_exp_neg_le_norm_det_iff_normalizedLength_mul_log_le`: when
  `pr_Z (L ∩ A)` is a full lattice of `Z` (for instance `Z ≤ A`), for `1 < ℓ`, some `Λ` with
  `exp(-(dim Z * r) * β) ≤ ‖place (det Λ)‖` makes every `Λ (pr_Z y)`, `y ∈ L ∩ A`, integral if
  and only if `len(pr_Z (L ∩ A) / (L ∩ Z)) * log ℓ ≤ dim Z * r * β`.
* `TauCeti.ThetaLift.DenominatorLe.normalizedLength_mul_log_le`: when `pr_Z (L ∩ A)` is a full
  lattice of `Z` (for instance `Z ≤ A`), for `1 < ℓ`, a denominator bound `β` gives
  `len(pr_Z (L ∩ A) / (L ∩ Z)) * log ℓ ≤ dim Z * r * β`.
* `TauCeti.ThetaLift.denominatorLe_of_normalizedLength_mul_log_le`: when `pr_Z (L ∩ A)` is a full
  lattice of `Z` (for instance `Z ≤ A`), for `1 < ℓ` and `n ≠ 0` such that `n * ⟪y', φ⟫` is
  integral at `place` for `φ ∈ L ∩ Z` and `y'` integral at every place above `p`,
  `(len(pr_Z (L ∩ A) / (L ∩ Z)) - dim Z * log_ℓ ‖place n‖) * log ℓ ≤ dim Z * r * β` gives the
  denominator bound `β`; `denominatorLe_of_normalizedLength_top_mul_log_le` is the same with the
  larger length `len(pr_Z L / (L ∩ Z))` and no full-lattice hypothesis.

## References

The denominator bound is `TauCeti.ThetaLift.DenominatorLe`, whose statement follows
`New.Selmer.DenominatorLe` in the folder `grh` of https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open Module

open scoped InnerProductSpace

namespace TauCeti.ThetaLift

variable {ι E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section Lattices

section Definitions

variable [SeminormedRing K] [NormOneClass K] [IsUltrametricDist K]
  (place : ℂ →+* K) (b : Basis ι ℂ E) (Z A : Submodule ℂ E)

/-- The lattice `L ∩ Z` of the subspace `Z`: the vectors of `Z` whose coordinates in `b` are
integral at `place`, as a module over the integral scalars of `place`. -/
noncomputable def subspaceIntegralSubmodule : Submodule place.integralScalarSubring Z :=
  (coordinateIntegralSubmodule place b).comap (Z.subtype.restrictScalars _)

/-- The lattice `pr_Z (L ∩ A)` of the subspace `Z`: the orthogonal projections to `Z` of the
vectors of `A` whose coordinates in `b` are integral at `place`. -/
noncomputable def projectedIntegralSubmodule [Z.HasOrthogonalProjection] :
    Submodule place.integralScalarSubring Z :=
  (coordinateIntegralSubmodule place b ⊓ A.restrictScalars _).map
    ((Z.orthogonalProjectionOnto : E →ₗ[ℂ] Z).restrictScalars _)

variable {place b Z A}

/-- A vector of `Z` lies in `L ∩ Z` when its coordinates are integral at `place`. -/
@[simp]
theorem mem_subspaceIntegralSubmodule {z : Z} :
    z ∈ subspaceIntegralSubmodule place b Z ↔ IsCoordinateIntegralAt place b (z : E) :=
  mem_coordinateIntegralSubmodule

variable [Z.HasOrthogonalProjection]

/-- A vector of `Z` lies in `pr_Z (L ∩ A)` when it is the projection of a vector of `A` whose
coordinates are integral at `place`. -/
@[simp]
theorem mem_projectedIntegralSubmodule {z : Z} :
    z ∈ projectedIntegralSubmodule place b Z A ↔
      ∃ y, IsCoordinateIntegralAt place b y ∧ y ∈ A ∧ Z.orthogonalProjectionOnto y = z := by
  simp [projectedIntegralSubmodule, and_assoc]

/-- The lattice `pr_Z (L ∩ A)` grows with `A`. -/
theorem projectedIntegralSubmodule_mono {A' : Submodule ℂ E} (h : A ≤ A') :
    projectedIntegralSubmodule place b Z A ≤ projectedIntegralSubmodule place b Z A' :=
  Submodule.map_mono (inf_le_inf_left _ (Submodule.restrictScalars_mono _ h))

/-- For `Z ≤ A`, `L ∩ Z ≤ pr_Z (L ∩ A)`, since every vector of `Z` is its own projection. -/
theorem subspaceIntegralSubmodule_le_projectedIntegralSubmodule (hZA : Z ≤ A) :
    subspaceIntegralSubmodule place b Z ≤ projectedIntegralSubmodule place b Z A :=
  Submodule.comap_subtype_le_map_inf_of_le hZA _
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

/-- An endomorphism `Λ` of `Z` maps `pr_Z (L ∩ A)` into `L ∩ Z` exactly when `Λ (pr_Z y)` is
integral at `place` for every `y ∈ A` integral at `place`. -/
theorem forall_mem_projectedIntegralSubmodule_iff {Λ : Module.End ℂ Z} :
    (∀ x ∈ projectedIntegralSubmodule place b Z A, Λ x ∈ subspaceIntegralSubmodule place b Z) ↔
      ∀ y ∈ coordinateIntegralLattice place b, y ∈ A →
        ((Λ (Z.orthogonalProjectionOnto y) : Z) : E) ∈ coordinateIntegralLattice place b := by
  simp only [mem_projectedIntegralSubmodule, mem_subspaceIntegralSubmodule,
    mem_coordinateIntegralLattice]
  exact ⟨fun h y hy hyA ↦ h _ ⟨y, hy, hyA, rfl⟩, fun h _ ⟨y, hy, hyA, hz⟩ ↦ hz ▸ h y hy hyA⟩

end Definitions

variable [NormedField K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
  {Z A : Submodule ℂ E} [Finite ι]

/-- For a finite basis, `L ∩ Z` is a full lattice of `Z`. -/
instance isFullLattice_subspaceIntegralSubmodule :
    (subspaceIntegralSubmodule place b Z).IsFullLattice ℂ := by
  unfold subspaceIntegralSubmodule
  infer_instance

/-- For a finite basis, `L ∩ Z` is a free module over the integral scalars. -/
instance free_subspaceIntegralSubmodule :
    Module.Free place.integralScalarSubring (subspaceIntegralSubmodule place b Z) :=
  Submodule.IsLattice.free_of_valuationRing ℂ _

variable [Z.HasOrthogonalProjection]

/-- For a finite basis, `pr_Z (L ∩ A)` is finitely generated over the integral scalars. -/
theorem fg_projectedIntegralSubmodule : (projectedIntegralSubmodule place b Z A).FG :=
  (Submodule.fg_inf_restrictScalars_of_valuationRing
    (Submodule.IsLattice.fg ℂ (coordinateIntegralSubmodule place b)) A).map _

/-- For a finite basis, `pr_Z (L ∩ A)` is a free module over the integral scalars. -/
instance free_projectedIntegralSubmodule :
    Module.Free place.integralScalarSubring (projectedIntegralSubmodule place b Z A) :=
  have := Module.IsTorsionFree.trans_faithfulSMul place.integralScalarSubring ℂ Z
  Submodule.free_of_fg_of_valuationRing fg_projectedIntegralSubmodule

/-- For a finite basis and `Z ≤ A`, `pr_Z (L ∩ A)` is a full lattice of `Z`. -/
theorem isFullLattice_projectedIntegralSubmodule (hZA : Z ≤ A) :
    (projectedIntegralSubmodule place b Z A).IsFullLattice ℂ :=
  Submodule.isFullLattice_map_orthogonalProjectionOnto_inf _ hZA

/-- For a finite basis, `pr_Z L` is a full lattice of `Z`. -/
instance isFullLattice_projectedIntegralSubmodule_top :
    (projectedIntegralSubmodule place b Z ⊤).IsFullLattice ℂ :=
  isFullLattice_projectedIntegralSubmodule le_top

variable {A' : Submodule ℂ E} [(projectedIntegralSubmodule place b Z A).IsFullLattice ℂ]

/-- Enlarging the admissible subspace increases the normalized length of its full projected
lattice modulo `L ∩ Z`. -/
theorem normalizedLength_projectedIntegralSubmodule_le (hAA' : A ≤ A') (ℓ : ℕ) :
    letI := Submodule.IsFullLattice.of_le_of_fg ℂ
      (projectedIntegralSubmodule_mono (place := place) (b := b) (Z := Z) hAA')
      fg_projectedIntegralSubmodule
    Submodule.normalizedLength place (projectedIntegralSubmodule place b Z A)
      (subspaceIntegralSubmodule place b Z) ℓ ≤
    Submodule.normalizedLength place (projectedIntegralSubmodule place b Z A')
      (subspaceIntegralSubmodule place b Z) ℓ := by
  have h := projectedIntegralSubmodule_mono (place := place) (b := b) (Z := Z) hAA'
  have := Submodule.IsFullLattice.of_le_of_fg ℂ h fg_projectedIntegralSubmodule
  exact Submodule.normalizedLength_mono_left ℓ h

/-- For `ℓ > 1`, enlarging the admissible subspace preserves normalized length exactly when it
preserves the lattice of projected integral vectors. -/
theorem normalizedLength_projectedIntegralSubmodule_eq_iff (hAA' : A ≤ A') {ℓ : ℕ}
    (hℓ : 1 < ℓ) :
    letI := Submodule.IsFullLattice.of_le_of_fg ℂ
      (projectedIntegralSubmodule_mono (place := place) (b := b) (Z := Z) hAA')
      fg_projectedIntegralSubmodule
    Submodule.normalizedLength place (projectedIntegralSubmodule place b Z A)
      (subspaceIntegralSubmodule place b Z) ℓ =
    Submodule.normalizedLength place (projectedIntegralSubmodule place b Z A')
      (subspaceIntegralSubmodule place b Z) ℓ ↔
    projectedIntegralSubmodule place b Z A = projectedIntegralSubmodule place b Z A' := by
  have h := projectedIntegralSubmodule_mono (place := place) (b := b) (Z := Z) hAA'
  have := Submodule.IsFullLattice.of_le_of_fg ℂ h fg_projectedIntegralSubmodule
  exact Submodule.normalizedLength_eq_normalizedLength_iff_of_le hℓ h

end Lattices

variable [NormedField K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
  {Z A : Submodule ℂ E} [Finite ι]

/-- Let `1 < ℓ` and suppose `pr_Z (L ∩ A)` is a full lattice of `Z` (for instance `Z ≤ A`). Some
endomorphism `Λ` of `Z` with `exp(-(dim Z * r) * β) ≤ ‖place (det Λ)‖` makes `Λ (pr_Z y)`
integral at `place` for every `y ∈ A` integral at `place` if and only if
`len(pr_Z (L ∩ A) / (L ∩ Z)) * log ℓ ≤ dim Z * r * β`. -/
theorem exists_exp_neg_le_norm_det_iff_normalizedLength_mul_log_le [Z.HasOrthogonalProjection]
    [(projectedIntegralSubmodule place b Z A).IsFullLattice ℂ] {ℓ : ℕ} (hℓ : 1 < ℓ)
    (r : ℕ) (β : ℝ) :
    (∃ Λ : Module.End ℂ Z,
      Real.exp (-((finrank ℂ Z * r : ℕ) : ℝ) * β) ≤ ‖place (LinearMap.det Λ)‖ ∧
      ∀ y ∈ coordinateIntegralLattice place b, y ∈ A →
        ((Λ (Z.orthogonalProjectionOnto y) : Z) : E) ∈ coordinateIntegralLattice place b) ↔
      Submodule.normalizedLength place (projectedIntegralSubmodule place b Z A)
        (subspaceIntegralSubmodule place b Z) ℓ * Real.log ℓ ≤ (finrank ℂ Z * r : ℕ) * β := by
  rw [← Submodule.exists_exp_neg_le_norm_det_iff hℓ]
  simp only [neg_mul, ← forall_mem_projectedIntegralSubmodule_iff, and_comm]

variable {p : ℕ} [Fact p.Prime] [FiniteDimensional ℂ Z]

/-- If the projection to `Z` has denominator at most `β` at `place` and `pr_Z (L ∩ A)` is a full
lattice of `Z` (for instance `Z ≤ A`), then `len(pr_Z (L ∩ A) / (L ∩ Z)) * log ℓ ≤ dim Z * r * β`
for every `1 < ℓ`. -/
theorem DenominatorLe.normalizedLength_mul_log_le
    [(projectedIntegralSubmodule place b Z A).IsFullLattice ℂ] {r : ℕ} {β : ℝ}
    (h : DenominatorLe p place b Z A r β) {ℓ : ℕ} (hℓ : 1 < ℓ) :
    Submodule.normalizedLength place (projectedIntegralSubmodule place b Z A)
      (subspaceIntegralSubmodule place b Z) ℓ * Real.log ℓ ≤ (finrank ℂ Z * r : ℕ) * β := by
  obtain ⟨Λ, hdet, hΛ⟩ := denominatorLe_def.mp h
  exact (exists_exp_neg_le_norm_det_iff_normalizedLength_mul_log_le hℓ r β).1
    ⟨Λ, hdet, fun y hy hyA ↦ (hΛ y hy hyA).1⟩

/-- Let `1 < ℓ`, `pr_Z (L ∩ A)` a full lattice of `Z` (for instance `Z ≤ A`), and `n ≠ 0` a
natural number such that `‖place (n * ⟪y', φ⟫)‖ ≤ 1` for every `φ ∈ Z` integral at `place` and
every `y'` integral at every place above `p`. If
`(len(pr_Z (L ∩ A) / (L ∩ Z)) - dim Z * log_ℓ ‖place n‖) * log ℓ ≤ dim Z * r * β`, then the
projection to `Z` has denominator at most `β` at `place`. -/
theorem denominatorLe_of_normalizedLength_mul_log_le
    [(projectedIntegralSubmodule place b Z A).IsFullLattice ℂ] {ℓ : ℕ} (hℓ : 1 < ℓ) {n : ℕ}
    (hn : n ≠ 0) (hpair : ∀ y', IsCoordinateIntegralEverywhere p b y' →
      ∀ φ ∈ coordinateIntegralLattice place b, φ ∈ Z → ‖place (n * ⟪y', φ⟫_ℂ)‖ ≤ 1)
    {r : ℕ} {β : ℝ}
    (hlen : (Submodule.normalizedLength place (projectedIntegralSubmodule place b Z A)
      (subspaceIntegralSubmodule place b Z) ℓ - finrank ℂ Z * Real.logb ℓ ‖place n‖) *
        Real.log ℓ ≤ (finrank ℂ Z * r : ℕ) * β) :
    DenominatorLe p place b Z A r β := by
  set N := projectedIntegralSubmodule place b Z A
  set M := subspaceIntegralSubmodule place b Z
  -- `Λ` maps `N` into `M` and attains the determinant norm of the two lattices.
  obtain ⟨Λ, hΛ, hdet⟩ := (Submodule.exists_le_norm_det_iff_le_latticeDetNorm (N := N)
    (M := M)).2 le_rfl
  have hn0 : 0 < ‖place n‖ := norm_pos_iff.2 ((map_ne_zero place).2 (Nat.cast_ne_zero.2 hn))
  have hn1 : ‖place n‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K n
  refine denominatorLe_def.mpr ⟨(n : ℂ) • Λ, ?_, fun y hy hyA ↦ ?_⟩
  · rw [LinearMap.det_smul, map_mul, norm_mul, map_pow, norm_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdet (by positivity))
    rw [← Real.le_log_iff_exp_le (by positivity [Submodule.latticeDetNorm_pos (N := N) (M := M)]),
      Real.log_mul (by positivity) Submodule.latticeDetNorm_pos.ne', Real.log_pow]
    have hlog : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ)
    rw [sub_mul, Submodule.normalizedLength_mul_log hℓ, mul_assoc, Real.logb,
      div_mul_cancel₀ _ hlog.ne'] at hlen
    linarith
  · have hmem := forall_mem_projectedIntegralSubmodule_iff.mp hΛ y hy hyA
    rw [LinearMap.smul_apply, Submodule.coe_smul]
    refine ⟨smul_mem_coordinateIntegralLattice (by simpa using hn1) hmem, fun y' hy' ↦ ?_⟩
    rw [inner_smul_right]
    exact hpair y' hy' _ hmem (Submodule.coe_mem _)

/-- Let `1 < ℓ` and `n ≠ 0` a natural number such that `‖place (n * ⟪y', φ⟫)‖ ≤ 1` for every
`φ ∈ Z` integral at `place` and every `y'` integral at every place above `p`. If
`(len(pr_Z L / (L ∩ Z)) - dim Z * log_ℓ ‖place n‖) * log ℓ ≤ dim Z * r * β`, then the projection
to `Z` has denominator at most `β` at `place`, for every admissible subspace `A`. -/
theorem denominatorLe_of_normalizedLength_top_mul_log_le {ℓ : ℕ} (hℓ : 1 < ℓ) {n : ℕ}
    (hn : n ≠ 0) (hpair : ∀ y', IsCoordinateIntegralEverywhere p b y' →
      ∀ φ ∈ coordinateIntegralLattice place b, φ ∈ Z → ‖place (n * ⟪y', φ⟫_ℂ)‖ ≤ 1)
    {r : ℕ} {β : ℝ}
    (hlen : (Submodule.normalizedLength place (projectedIntegralSubmodule place b Z ⊤)
      (subspaceIntegralSubmodule place b Z) ℓ - finrank ℂ Z * Real.logb ℓ ‖place n‖) *
        Real.log ℓ ≤ (finrank ℂ Z * r : ℕ) * β) :
    DenominatorLe p place b Z A r β :=
  (denominatorLe_of_normalizedLength_mul_log_le hℓ hn hpair hlen).restrict_admissible le_top

end TauCeti.ThetaLift
