/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.NumberTheory.Padics.Complex.CoordinateIntegral
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Projection denominators

Orthogonal projection can take integral vectors outside the coordinate lattice. For the norm
estimates of theta lifts, the denominator bound controls the determinant cost of clearing those
projections and obtaining integral pairings.

For a finite-dimensional subspace `Z` of a complex inner product space `E`, an ultrametric place
`place : ℂ →+* K`, a rank factor `r`, an admissible subspace `admissible`, and a real budget `β`,
the predicate `TauCeti.ThetaLift.DenominatorLe` asserts the existence of an endomorphism `Λ` of `Z`
whose determinant at `place` satisfies `exp(-(finrank ℂ Z * r) * β) ≤ ‖place (det Λ)‖` and which
maps the orthogonal projection `Z.orthogonalProjectionOnto y` of every locally integral vector
`y ∈ admissible` into the local coordinate lattice with integral pairings against every globally
coordinate-integral vector. Here `β` is a logarithmic denominator budget and `r` is the rank
factor from the application. The exponential lower bound allocates `r * β` per dimension of `Z`.

## Main declarations

* `TauCeti.ThetaLift.DenominatorLe`: determinant-controlled denominator bound for orthogonal
  projection onto a finite-dimensional subspace.
* `TauCeti.ThetaLift.denominatorLe_bot` and `TauCeti.ThetaLift.denominatorLe_top_zero` give the
  bounds for the zero and whole subspaces.
* `TauCeti.ThetaLift.DenominatorLe.mono_mul` preserves the bound when the product of the rank
  factor and budget increases. Its corollaries `DenominatorLe.mono_beta` and
  `DenominatorLe.mono_rank` handle increases in the individual factors.
* `TauCeti.ThetaLift.DenominatorLe.restrict_admissible` restricts the bound to a smaller admissible
  subspace.
* `TauCeti.ThetaLift.DenominatorLe.norm_inner_starProjection_le` bounds the pairing with the
  unscaled orthogonal projection in rank one.
* `TauCeti.ThetaLift.DenominatorLe.sup_of_orthogonal_of_le` combines bounds on orthogonal summands
  using their dimension-weighted budgets. `DenominatorLe.sup_of_orthogonal` gives the common-budget
  case.

## References

* L. Sernau, `lsernau/grh-lean` at commit `72fead1`, `New/OneLift/TestedForms.lean`
  (`New.Selmer.DenominatorLe`).
-/

public section

open scoped InnerProductSpace

open Module

namespace TauCeti.ThetaLift

universe u v w

section Denominator

variable {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The projection to `Z` has denominator at most `β` at `place` if some endomorphism `Λ` of `Z`
has determinant norm at least `exp(-(finrank ℂ Z * r) * β)` and clears the projection denominators
on `admissible`, with integral pairings against every globally integral vector. -/
def DenominatorLe (p : ℕ) [Fact p.Prime] {K : Type w} [SeminormedRing K] [IsUltrametricDist K]
    (place : ℂ →+* K) (b : Basis ι ℂ E) (Z : Submodule ℂ E) [FiniteDimensional ℂ Z]
    (admissible : Submodule ℂ E) (r : ℕ) (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ Z,
    Real.exp (-((Module.finrank ℂ Z * r : ℕ) : ℝ) * β) ≤ ‖place (LinearMap.det Λ)‖ ∧
    ∀ y ∈ coordinateIntegralLattice place b, y ∈ admissible →
      ((Λ (Z.orthogonalProjectionOnto y) : Z) : E) ∈ coordinateIntegralLattice place b ∧
      ∀ y', IsCoordinateIntegralEverywhere p b y' →
        ‖place ⟪y', ((Λ (Z.orthogonalProjectionOnto y) : Z) : E)⟫_ℂ‖ ≤ 1

/-- A denominator bound is equivalent to the existence of a denominator-clearing endomorphism
with the required determinant bound and integral pairings on `admissible`. -/
theorem denominatorLe_def {p : ℕ} [Fact p.Prime] {K : Type w}
    [SeminormedRing K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
    {Z : Submodule ℂ E} [FiniteDimensional ℂ Z] {admissible : Submodule ℂ E} {r : ℕ} {β : ℝ} :
    DenominatorLe p place b Z admissible r β ↔
      ∃ Λ : Module.End ℂ Z,
        Real.exp (-((Module.finrank ℂ Z * r : ℕ) : ℝ) * β) ≤ ‖place (LinearMap.det Λ)‖ ∧
        ∀ y ∈ coordinateIntegralLattice place b, y ∈ admissible →
          ((Λ (Z.orthogonalProjectionOnto y) : Z) : E) ∈ coordinateIntegralLattice place b ∧
          ∀ y', IsCoordinateIntegralEverywhere p b y' →
            ‖place ⟪y', ((Λ (Z.orthogonalProjectionOnto y) : Z) : E)⟫_ℂ‖ ≤ 1 := Iff.rfl

/-- A denominator bound for the zero subspace holds exactly when the norm of one is at least one.
Every endomorphism of the zero space has determinant one. -/
@[simp]
theorem denominatorLe_bot (p : ℕ) [Fact p.Prime] {K : Type w} [SeminormedRing K]
    [IsUltrametricDist K] (place : ℂ →+* K) (b : Basis ι ℂ E) (admissible : Submodule ℂ E)
    (r : ℕ) (β : ℝ) :
    DenominatorLe p place b ⊥ admissible r β ↔ 1 ≤ ‖(1 : K)‖ := by
  constructor
  · rintro ⟨Λ, hΛ, _⟩
    simpa [LinearMap.det_eq_one_of_subsingleton] using hΛ
  · intro h₁
    refine ⟨0, by simpa using h₁, ?_⟩
    intro y _ _
    simp

/-- If `1 ≤ ‖(1 : K)‖` and every globally integral vector pairs integrally with the locally
integral vectors in `admissible`, then the projection to the whole space has denominator zero. -/
theorem denominatorLe_top_zero (p : ℕ) [Fact p.Prime] {K : Type w}
    [SeminormedRing K] [IsUltrametricDist K]
    (place : ℂ →+* K) (b : Basis ι ℂ E) [FiniteDimensional ℂ E]
    (admissible : Submodule ℂ E) (r : ℕ) (h₁ : 1 ≤ ‖(1 : K)‖)
    (hpair : ∀ y', IsCoordinateIntegralEverywhere p b y' →
      ∀ y ∈ coordinateIntegralLattice place b, y ∈ admissible → ‖place ⟪y', y⟫_ℂ‖ ≤ 1) :
    DenominatorLe p place b ⊤ admissible r 0 := by
  refine ⟨LinearMap.id, by simpa using h₁, ?_⟩
  intro y hy hadm
  simpa [Submodule.starProjection_top] using And.intro hy (fun y' hy' ↦ hpair y' hy' y hy hadm)

/-- Increasing the product of the rank factor and budget preserves the denominator bound. -/
theorem DenominatorLe.mono_mul {p : ℕ} [Fact p.Prime] {K : Type w} [SeminormedRing K]
    [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E} {Z : Submodule ℂ E}
    [FiniteDimensional ℂ Z] {admissible : Submodule ℂ E} {r₁ r₂ : ℕ} {β₁ β₂ : ℝ}
    (h : DenominatorLe p place b Z admissible r₁ β₁)
    (hβ : (r₁ : ℝ) * β₁ ≤ (r₂ : ℝ) * β₂) : DenominatorLe p place b Z admissible r₂ β₂ := by
  obtain ⟨Λ, hdet, hΛ⟩ := h
  refine ⟨Λ, (Real.exp_le_exp.mpr ?_).trans hdet, hΛ⟩
  simp only [Nat.cast_mul, neg_mul, mul_assoc, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg _)

/-- Increasing the real denominator budget preserves `DenominatorLe`. -/
theorem DenominatorLe.mono_beta {p : ℕ} [Fact p.Prime] {K : Type w} [SeminormedRing K]
    [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E} {Z : Submodule ℂ E}
    [FiniteDimensional ℂ Z] {admissible : Submodule ℂ E} {r : ℕ} {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) (h : DenominatorLe p place b Z admissible r β₁) :
    DenominatorLe p place b Z admissible r β₂ :=
  h.mono_mul (mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg _))

/-- For a nonnegative denominator budget, increasing the rank factor preserves `DenominatorLe`. -/
theorem DenominatorLe.mono_rank {p : ℕ} [Fact p.Prime] {K : Type w} [SeminormedRing K]
    [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E} {Z : Submodule ℂ E}
    [FiniteDimensional ℂ Z] {admissible : Submodule ℂ E} {r₁ r₂ : ℕ} {β : ℝ}
    (hr : r₁ ≤ r₂) (hβ : 0 ≤ β) (h : DenominatorLe p place b Z admissible r₁ β) :
    DenominatorLe p place b Z admissible r₂ β :=
  h.mono_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hβ)

/-- In rank one, the determinant bound controls the pairing with the unscaled projection. -/
theorem DenominatorLe.norm_inner_starProjection_le {p : ℕ} [Fact p.Prime] {K : Type w}
    [SeminormedRing K] [NormMulClass K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
    {Z : Submodule ℂ E} [FiniteDimensional ℂ Z] {admissible : Submodule ℂ E}
    {r : ℕ} {β : ℝ} (h : DenominatorLe p place b Z admissible r β)
    (hZ : Module.finrank ℂ Z = 1) {y y' : E}
    (hy : y ∈ coordinateIntegralLattice place b) (hadm : y ∈ admissible)
    (hy' : IsCoordinateIntegralEverywhere p b y') :
    Real.exp (-(r : ℝ) * β) * ‖place ⟪y', Z.starProjection y⟫_ℂ‖ ≤ 1 := by
  obtain ⟨Λ, hdet, hΛ⟩ := h
  have hpair := (hΛ y hy hadm).2 y' hy'
  rw [LinearMap.apply_eq_det_smul_of_finrank_eq_one hZ, Submodule.coe_smul_of_tower,
    Submodule.coe_orthogonalProjectionOnto_apply, inner_smul_right, map_mul, norm_mul] at hpair
  have hdet' : Real.exp (-(r : ℝ) * β) ≤ ‖place (LinearMap.det Λ)‖ := by
    simpa only [hZ, one_mul] using hdet
  exact (mul_le_mul_of_nonneg_right hdet' (norm_nonneg _)).trans hpair

/-- Restricting to a smaller admissible subspace preserves `DenominatorLe`. -/
theorem DenominatorLe.restrict_admissible {p : ℕ} [Fact p.Prime] {K : Type w} [SeminormedRing K]
    [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E} {Z : Submodule ℂ E}
    [FiniteDimensional ℂ Z] {U W : Submodule ℂ E} {r : ℕ} {β : ℝ} (hUW : U ≤ W)
    (h : DenominatorLe p place b Z W r β) : DenominatorLe p place b Z U r β := by
  obtain ⟨Λ, hdet, hΛ⟩ := h
  exact ⟨Λ, hdet, fun y hy hyU ↦ hΛ y hy (hUW hyU)⟩

/-- Orthogonal summands combine with a dimension-weighted denominator budget. -/
theorem DenominatorLe.sup_of_orthogonal_of_le {p : ℕ} [Fact p.Prime] {K : Type w}
    [SeminormedRing K] [NormMulClass K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
    {Z₁ Z₂ : Submodule ℂ E} [FiniteDimensional ℂ Z₁] [FiniteDimensional ℂ Z₂]
    {admissible : Submodule ℂ E} {r : ℕ} {β₁ β₂ β : ℝ} (hZ : Z₁ ≤ Z₂ᗮ)
    (h₁ : DenominatorLe p place b Z₁ admissible r β₁)
    (h₂ : DenominatorLe p place b Z₂ admissible r β₂)
    (hβ : (Module.finrank ℂ Z₁ : ℝ) * β₁ + (Module.finrank ℂ Z₂ : ℝ) * β₂ ≤
      ((Module.finrank ℂ Z₁ : ℝ) + (Module.finrank ℂ Z₂ : ℝ)) * β) :
    DenominatorLe p place b (Z₁ ⊔ Z₂) admissible r β := by
  obtain ⟨Λ₁, hdet₁, hΛ₁⟩ := h₁
  obtain ⟨Λ₂, hdet₂, hΛ₂⟩ := h₂
  have hortho : Z₁.IsOrtho Z₂ := Submodule.isOrtho_iff_le.mpr hZ
  let e := Z₁.prodEquivSupOfDisjoint Z₂ hortho.disjoint
  refine ⟨e.conj (LinearMap.prodMap Λ₁ Λ₂), ?_, ?_⟩
  · have hdim : Module.finrank ℂ ↥(Z₁ ⊔ Z₂) = Module.finrank ℂ Z₁ + Module.finrank ℂ Z₂ := by
      rw [← e.finrank_eq, Module.finrank_prod]
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
      LinearMap.det_prodMap, map_mul, norm_mul]
    refine le_trans (Real.exp_le_exp.mpr ?_)
      ((Real.exp_add _ _).trans_le (mul_le_mul hdet₁ hdet₂ (Real.exp_nonneg _) (norm_nonneg _)))
    simp only [hdim, Nat.cast_mul, Nat.cast_add]
    nlinarith [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) r)]
  · intro y hy hadm
    have hproj : e.symm ((Z₁ ⊔ Z₂).orthogonalProjectionOnto y) =
        (Z₁.orthogonalProjectionOnto y, Z₂.orthogonalProjectionOnto y) :=
      hortho.prodEquivSupOfDisjoint_symm_orthogonalProjectionOnto y
    have hval : ((e.conj (LinearMap.prodMap Λ₁ Λ₂)
        ((Z₁ ⊔ Z₂).orthogonalProjectionOnto y) : ↥(Z₁ ⊔ Z₂)) : E) =
        ((Λ₁ (Z₁.orthogonalProjectionOnto y) : Z₁) : E) +
          ((Λ₂ (Z₂.orthogonalProjectionOnto y) : Z₂) : E) := by
      simp only [LinearEquiv.conj_apply_apply, hproj, LinearMap.prodMap_apply, e,
        Submodule.coe_prodEquivSupOfDisjoint_apply]
    rw [hval]
    refine ⟨add_mem (hΛ₁ y hy hadm).1 (hΛ₂ y hy hadm).1, fun y' hy' ↦ ?_⟩
    rw [inner_add_right, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((hΛ₁ y hy hadm).2 y' hy') ((hΛ₂ y hy hadm).2 y' hy'))

/-- Orthogonal summands with a common denominator budget give the same budget on their sum. -/
theorem DenominatorLe.sup_of_orthogonal {p : ℕ} [Fact p.Prime] {K : Type w}
    [SeminormedRing K] [NormMulClass K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
    {Z₁ Z₂ : Submodule ℂ E} [FiniteDimensional ℂ Z₁] [FiniteDimensional ℂ Z₂]
    {admissible : Submodule ℂ E} {r : ℕ} {β : ℝ} (hZ : Z₁ ≤ Z₂ᗮ)
    (h₁ : DenominatorLe p place b Z₁ admissible r β)
    (h₂ : DenominatorLe p place b Z₂ admissible r β) :
    DenominatorLe p place b (Z₁ ⊔ Z₂) admissible r β :=
  DenominatorLe.sup_of_orthogonal_of_le hZ h₁ h₂ (by rw [add_mul])

end Denominator

end TauCeti.ThetaLift
