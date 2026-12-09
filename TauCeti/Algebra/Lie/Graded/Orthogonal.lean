/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Truncation

/-!
# Lie algebras orthogonal to a support

A set of characters of the grading monoid selects the homogeneous pieces whose
degrees are annihilated by every character of the set. Their sum is a Lie subalgebra.
For the evaluation image of a scattering wall, this is its label Lie algebra.
In a positive grading, the degree-zero piece vanishes, and at finite order only the
retained positive degrees contribute. Passing to lower order maps this subalgebra
onto the one computed in the lower truncation.

Adapted from `Mei/Geometry/ScatteringDiagram/KS/Orthogonal.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.
-/

public section

namespace TauCeti

variable {N A R L : Type*} [AddMonoid A] [CommRing R] [LieRing L] [LieAlgebra R L]

section

variable [AddMonoid N] (ℒ : N → Submodule R L) [SetLike.GradedBracket ℒ ℒ]

/-- The sum of the homogeneous pieces whose degrees are annihilated by all characters in
the given set. -/
def orthogonalLieSubalgebra (σ : Set (N →+ A)) : LieSubalgebra R L :=
  supportedLieSubalgebra ℒ (⨅ θ ∈ σ, (AddMonoidHom.mker θ).toAddSubsemigroup)

/-- The degrees supporting the orthogonal Lie subalgebra form the intersection of the
character kernels. -/
theorem orthogonalLieSubalgebra_def (σ : Set (N →+ A)) :
    orthogonalLieSubalgebra ℒ σ =
      supportedLieSubalgebra ℒ (⨅ θ ∈ σ, (AddMonoidHom.mker θ).toAddSubsemigroup) := (rfl)

/-- The orthogonal subalgebra contains every homogeneous piece whose degree annihilates
the support. -/
theorem le_orthogonalLieSubalgebra {σ : Set (N →+ A)} {n : N}
    (hn : ∀ θ ∈ σ, θ n = 0) : ℒ n ≤ (orthogonalLieSubalgebra ℒ σ).toSubmodule := by
  rw [orthogonalLieSubalgebra_def]
  apply le_supportedLieSubalgebra
  simpa only [AddSubsemigroup.mem_iInf, AddSubmonoid.mem_toSubsemigroup,
    AddMonoidHom.mem_mker] using hn

/-- Enlarging the character set can only shrink the orthogonal subalgebra. -/
theorem orthogonalLieSubalgebra_antitone : Antitone (orthogonalLieSubalgebra (A := A) ℒ) := by
  intro σ τ hστ
  simp only [orthogonalLieSubalgebra_def]
  apply supportedLieSubalgebra_mono
  intro n hn
  simp only [AddSubsemigroup.mem_iInf, AddSubmonoid.mem_toSubsemigroup,
    AddMonoidHom.mem_mker] at hn ⊢
  exact fun θ hθ => hn θ (hστ hθ)

variable [DecidableEq N] [DirectSum.Decomposition ℒ]

/-- A component must vanish if any character of the support detects its degree. -/
@[simp]
theorem mem_orthogonalLieSubalgebra_iff (σ : Set (N →+ A)) (x : L) :
    x ∈ orthogonalLieSubalgebra ℒ σ ↔
      ∀ θ ∈ σ, ∀ n, θ n ≠ 0 → (DirectSum.decompose ℒ x n : L) = 0 := by
  simp only [orthogonalLieSubalgebra_def, mem_supportedLieSubalgebra_iff,
    AddSubsemigroup.mem_iInf, AddSubmonoid.mem_toSubsemigroup, AddMonoidHom.mem_mker]
  grind

/-- The orthogonal Lie subalgebra is stable under homogeneous projections. -/
theorem isHomogeneous_orthogonalLieSubalgebra (σ : Set (N →+ A)) :
    DirectSum.SetLike.IsHomogeneous ℒ (orthogonalLieSubalgebra ℒ σ) := by
  rw [orthogonalLieSubalgebra_def]
  exact isHomogeneous_supportedLieSubalgebra ℒ _

/-- The orthogonal Lie subalgebra of a union is the intersection of the two subalgebras. -/
@[simp]
theorem orthogonalLieSubalgebra_union (σ τ : Set (N →+ A)) :
    orthogonalLieSubalgebra ℒ (σ ∪ τ) =
      orthogonalLieSubalgebra ℒ σ ⊓ orthogonalLieSubalgebra ℒ τ := by
  ext x
  simp only [LieSubalgebra.mem_inf, mem_orthogonalLieSubalgebra_iff, Set.mem_union]
  grind

end

variable [AddCommMonoid N] [DecidableEq N] (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ]
  (d : PositiveDegrees N) [IsPositiveGrading d ℒ]

/-- The degree quotient maps the orthogonal Lie subalgebra onto the corresponding
subalgebra of the quotient grading. -/
theorem map_mkQ_orthogonalLieSubalgebra (σ : Set (N →+ A)) (k : ℕ) :
    (orthogonalLieSubalgebra ℒ σ).map (d.degreeIdeal ℒ k).mkQ =
      orthogonalLieSubalgebra (d.truncatedGrading ℒ k) σ := by
  simp only [orthogonalLieSubalgebra_def, d.map_mkQ_supportedLieSubalgebra]

/-- The cutoff map sends the finer orthogonal Lie subalgebra onto the coarser one. -/
theorem map_truncationMap_orthogonalLieSubalgebra (σ : Set (N →+ A)) {k l : ℕ} (h : k ≤ l) :
    (orthogonalLieSubalgebra (d.truncatedGrading ℒ l) σ).map (d.truncationMap ℒ h) =
      orthogonalLieSubalgebra (d.truncatedGrading ℒ k) σ := by
  simp only [orthogonalLieSubalgebra_def, d.map_truncationMap_supportedLieSubalgebra]

end TauCeti
