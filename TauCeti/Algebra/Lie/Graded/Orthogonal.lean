/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Sign
public import TauCeti.Algebra.Lie.Graded.Truncation

/-!
# Lie subalgebras orthogonal to sets of characters

The homogeneous pieces whose degrees annihilate a set of additive characters form a graded
Lie subalgebra. Membership is tested on homogeneous components. For one character this is
the zero sign subalgebra, and taking a positive-degree truncation carries the orthogonal
subalgebra onto the corresponding subalgebra of the quotient. Applied to characters in a
scattering wall, the construction specifies the possible logarithms of its labels.

Adapted from `Mei/Geometry/ScatteringDiagram/KS/Orthogonal.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

namespace TauCeti

variable {N R L A : Type*} [AddCommMonoid N] [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddMonoid A] (ℒ : N → Submodule R L)

section General

variable [SetLike.GradedBracket ℒ ℒ]

/-- The Lie subalgebra spanned by homogeneous pieces annihilated in degree by every character
in `S`. -/
def orthogonalLieSubalgebra (S : Set (N →+ A)) : LieSubalgebra R L :=
  supportedLieSubalgebra ℒ (⨅ θ ∈ S, (AddMonoidHom.mker θ).toAddSubsemigroup)

/-- The orthogonal subalgebra is supported on the intersection of the character kernels. -/
theorem orthogonalLieSubalgebra_def (S : Set (N →+ A)) :
    orthogonalLieSubalgebra ℒ S =
      supportedLieSubalgebra ℒ (⨅ θ ∈ S, (AddMonoidHom.mker θ).toAddSubsemigroup) :=
  (rfl)

/-- To bound the orthogonal Lie algebra, it suffices to bound the homogeneous pieces
whose degrees are killed by all characters in the set. -/
theorem orthogonalLieSubalgebra_le_iff (S : Set (N →+ A)) (K : LieSubalgebra R L) :
    orthogonalLieSubalgebra ℒ S ≤ K ↔ ∀ n, (∀ θ ∈ S, θ n = 0) → ℒ n ≤ K.toSubmodule := by
  simp only [orthogonalLieSubalgebra_def, supportedLieSubalgebra_le_iff,
    AddSubsemigroup.mem_iInf, AddSubmonoid.mem_toSubsemigroup, AddMonoidHom.mem_mker]

/-- Any homogeneous piece whose degree annihilates all characters in the set is contained in
the orthogonal subalgebra. -/
theorem le_orthogonalLieSubalgebra {S : Set (N →+ A)} {n : N}
    (hn : ∀ θ ∈ S, θ n = 0) : ℒ n ≤ (orthogonalLieSubalgebra ℒ S).toSubmodule := by
  rw [orthogonalLieSubalgebra_def]
  apply le_supportedLieSubalgebra
  simpa only [AddSubsemigroup.mem_iInf, AddSubmonoid.mem_toSubsemigroup,
    AddMonoidHom.mem_mker] using hn

/-- Enlarging the character set shrinks its orthogonal Lie subalgebra. -/
theorem orthogonalLieSubalgebra_antitone : Antitone (orthogonalLieSubalgebra ℒ (A := A)) := by
  intro S T hST
  simp only [orthogonalLieSubalgebra_def]
  apply supportedLieSubalgebra_mono
  simp only [IsMemLE.le_iff_mem_imp_mem, AddSubsemigroup.mem_iInf, AddSubmonoid.mem_toSubsemigroup,
    AddMonoidHom.mem_mker]
  exact fun n hn θ hθ => hn θ (hST hθ)

section Decomposition

variable [DecidableEq N] [DirectSum.Decomposition ℒ]

/-- An element is orthogonal to the set when every component detected by any of its
characters vanishes. -/
@[simp]
theorem mem_orthogonalLieSubalgebra_iff {S : Set (N →+ A)} {x : L} :
    x ∈ orthogonalLieSubalgebra ℒ S ↔
      ∀ θ ∈ S, ∀ n, θ n ≠ 0 → (DirectSum.decompose ℒ x n : L) = 0 := by
  simp only [orthogonalLieSubalgebra_def, mem_supportedLieSubalgebra_iff,
    AddSubsemigroup.mem_iInf, AddSubmonoid.mem_toSubsemigroup, AddMonoidHom.mem_mker]
  grind

/-- Every homogeneous projection preserves the orthogonal Lie subalgebra. -/
theorem isHomogeneous_orthogonalLieSubalgebra (S : Set (N →+ A)) :
    DirectSum.SetLike.IsHomogeneous ℒ (orthogonalLieSubalgebra ℒ S) :=
  isHomogeneous_supportedLieSubalgebra ℒ _

/-- An empty character set gives the entire Lie algebra. -/
@[simp]
theorem orthogonalLieSubalgebra_empty : orthogonalLieSubalgebra ℒ (∅ : Set (N →+ A)) = ⊤ := by
  ext x
  simp

/-- The subalgebra orthogonal to a union is the intersection of the two subalgebras. -/
@[simp]
theorem orthogonalLieSubalgebra_union (S T : Set (N →+ A)) :
    orthogonalLieSubalgebra ℒ (S ∪ T) =
      orthogonalLieSubalgebra ℒ S ⊓ orthogonalLieSubalgebra ℒ T := by
  ext x
  simp only [LieSubalgebra.mem_inf, mem_orthogonalLieSubalgebra_iff, Set.mem_union]
  grind

end Decomposition

/-- Orthogonality to a single ordered character selects its zero sign subalgebra. -/
@[simp]
theorem orthogonalLieSubalgebra_singleton {B : Type*} [AddCommMonoid B] [LinearOrder B]
    [IsOrderedAddMonoid B] (θ : N →+ B) :
    orthogonalLieSubalgebra ℒ {θ} = signSubalgebra ℒ θ 0 := by
  apply LieSubalgebra.toSubmodule_injective
  simp only [orthogonalLieSubalgebra_def, signSubalgebra_toSubmodule,
    supportedLieSubalgebra_toSubmodule, iSup_subtype]
  congr 1
  funext n
  simp [AddSubmonoid.mem_toSubsemigroup]

/-- For a positive grading, it suffices to test nonzero degrees of the grading monoid. -/
theorem orthogonalLieSubalgebra_le_iff_of_isPositiveGrading (d : PositiveDegrees N)
    [IsPositiveGrading d ℒ] (S : Set (N →+ A)) (K : LieSubalgebra R L) :
    orthogonalLieSubalgebra ℒ S ≤ K ↔
      ∀ m ∈ d.monoid, m ≠ 0 → (∀ θ ∈ S, θ m = 0) → ℒ m ≤ K.toSubmodule := by
  rw [orthogonalLieSubalgebra_le_iff]
  refine ⟨fun h m _ _ ↦ h m, fun h m hm ↦ ?_⟩
  by_cases hm0 : m ∉ d.monoid ∨ m = 0
  · rw [IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) m hm0]; exact bot_le
  simp only [not_or, not_not] at hm0
  exact h m hm0.1 hm0.2 hm

end General

namespace PositiveDegrees

variable [DecidableEq N] [GradedLieAlgebra ℒ] (d : PositiveDegrees N) [IsPositiveGrading d ℒ]

/-- The quotient image of an orthogonal Lie subalgebra is the orthogonal Lie subalgebra of
the truncated grading. -/
@[simp]
theorem map_mkQ_orthogonalLieSubalgebra (S : Set (N →+ A)) (k : ℕ) :
    (orthogonalLieSubalgebra ℒ S).map (d.degreeIdeal ℒ k).mkQ =
      orthogonalLieSubalgebra (d.truncatedGrading ℒ k) S := by
  simp [orthogonalLieSubalgebra_def]

/-- Lowering the degree cutoff carries orthogonal Lie subalgebras onto their lower-order
counterparts. -/
@[simp]
theorem map_truncationMap_orthogonalLieSubalgebra (S : Set (N →+ A)) {k l : ℕ} (h : k ≤ l) :
    (orthogonalLieSubalgebra (d.truncatedGrading ℒ l) S).map (d.truncationMap ℒ h) =
      orthogonalLieSubalgebra (d.truncatedGrading ℒ k) S := by
  simp [orthogonalLieSubalgebra_def]

end PositiveDegrees

end TauCeti
