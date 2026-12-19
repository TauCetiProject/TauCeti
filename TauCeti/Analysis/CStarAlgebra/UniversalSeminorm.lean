/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Seminorm
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import TauCeti.Analysis.CStarAlgebra.Representation.Compression
import TauCeti.Analysis.CStarAlgebra.Representation.GNS
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Universal C*-seminorms of star algebras

For a complex star algebra whose Hilbert-space representation seminorms are bounded above,
their supremum is the least bound for representations into C*-algebras in any universe.
Compression to small invariant subspaces removes the universe restriction, and the faithful
Gelfand–Naimark representation handles arbitrary C*-algebra targets.

This applies to star algebras with uniformly bounded representations, such as free group
algebras and the compact quantum coordinate algebra.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.8.3.1–II.8.3.2, for universal C*-algebras on generators and relations.
-/

public noncomputable section

namespace TauCeti.CStarAlgebra

universe u

variable (A : Type u) [Ring A] [StarRing A] [Algebra ℂ A]

/-- Pullbacks of operator norms along star representations on small Hilbert spaces. -/
def representationSeminorms : Set (Seminorm ℂ A) :=
  {p | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
      p = (normSeminorm ℂ (H →L[ℂ] H)).comp (ρ : A →ₗ[ℂ] (H →L[ℂ] H))}

/-- Membership means being the pullback of an operator norm along a small representation. -/
theorem mem_representationSeminorms_iff {p : Seminorm ℂ A} :
    p ∈ representationSeminorms A ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
        p = (normSeminorm ℂ (H →L[ℂ] H)).comp (ρ : A →ₗ[ℂ] (H →L[ℂ] H)) :=
  Iff.rfl

/-- The supremum of representation seminorms. Its universal bounds and C*-laws require
that the representation seminorms be bounded above. -/
def universalSeminorm : Seminorm ℂ A :=
  sSup (representationSeminorms A)

/-- The universal seminorm is the supremum of the small representation seminorms. -/
theorem universalSeminorm_def :
    universalSeminorm A = sSup (representationSeminorms A) := (rfl)

variable {A}

/-- Pointwise bounds on small representations bound the set of representation seminorms. -/
theorem bddAbove_representationSeminorms
    (h : ∀ x : A, ∃ c : ℝ, ∀ (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)), ‖ρ x‖ ≤ c) :
    BddAbove (representationSeminorms A) := by
  choose c hc using h
  exact Seminorm.bddAbove_iff.2 ⟨c, by
    rintro _ ⟨_, ⟨H, _, _, _, ρ, rfl⟩, rfl⟩ x
    exact hc x H ρ⟩

variable (hA : BddAbove (representationSeminorms A))

include hA

/-- The universal seminorm bounds Hilbert-space star representations in every universe. -/
theorem norm_le_universalSeminorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (x : A) :
    ‖ρ x‖ ≤ universalSeminorm A x := by
  refine (ρ x).opNorm_le_bound (apply_nonneg _ x) fun ξ => ?_
  obtain ⟨K, _, _, _, V, hV, η, rfl⟩ := ρ.toAlgHom.exists_isometry_mapsTo_mem_range ξ
  have hK : ‖ρ.compression V hV x‖ ≤ universalSeminorm A x :=
    le_csSup hA ⟨K, _, _, _, ρ.compression V hV, rfl⟩ x
  rw [← ρ.apply_compression_apply V hV, V.norm_map, V.norm_map]
  exact (ρ.compression V hV x).le_of_opNorm_le hK η

/-- The universal seminorm bounds star homomorphisms into C*-algebras in every universe. -/
theorem norm_apply_le_universalSeminorm {B : Type*} [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (x : A) : ‖φ x‖ ≤ universalSeminorm A x := by
  obtain ⟨H, _, _, _, π, hπ⟩ := exists_faithful_representation B
  rw [← NonUnitalStarAlgHom.norm_map π hπ]
  exact norm_le_universalSeminorm hA (π.comp φ) x

/-- The universal seminorm is the least common bound for small Hilbert-space representations,
including the representation on the zero Hilbert space. -/
theorem universalSeminorm_le_iff {x : A} {c : ℝ} :
    universalSeminorm A x ≤ c ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)), ‖ρ x‖ ≤ c := by
  refine ⟨fun h _ _ _ _ ρ => (norm_le_universalSeminorm hA ρ x).trans h, fun h => ?_⟩
  let H := EuclideanSpace ℂ PEmpty.{u + 1}
  let ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { (default : A →ₐ[ℂ] (H →L[ℂ] H)) with
      map_star' := fun _ => Subsingleton.elim _ _ }
  have hc : 0 ≤ c := (norm_nonneg _).trans (h H ρ)
  exact Seminorm.sSup_apply_le hA hc
    fun _ ⟨H, _, _, _, ρ, hp⟩ => hp ▸ h H ρ

/-- The universal seminorm of the unit is at most one, even for a trivial source algebra. -/
theorem universalSeminorm_one_le : universalSeminorm A 1 ≤ 1 :=
  (universalSeminorm_le_iff hA).2 fun H _ _ _ ρ => by
    rw [map_one]
    exact CStarRing.norm_le_one_of_mem_unitary (one_mem (unitary (H →L[ℂ] H)))

/-- A representation into a nontrivial C*-algebra ensures that the unit has seminorm one. -/
theorem universalSeminorm_one {B : Type*} [CStarAlgebra B] [Nontrivial B]
    (φ : A →⋆ₐ[ℂ] B) : universalSeminorm A 1 = 1 :=
  le_antisymm (universalSeminorm_one_le hA) (by
    simpa only [map_one, norm_one] using norm_apply_le_universalSeminorm hA φ 1)

/-- In the presence of a nontrivial representation, the universal seminorm of a scalar
is its usual absolute value. -/
theorem universalSeminorm_algebraMap {B : Type*} [CStarAlgebra B] [Nontrivial B]
    (φ : A →⋆ₐ[ℂ] B) (z : ℂ) :
    universalSeminorm A (algebraMap ℂ A z) = ‖z‖ := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul_eq_mul, universalSeminorm_one hA φ, mul_one]

/-- The universal seminorm is submultiplicative. -/
theorem universalSeminorm_mul_le (x y : A) :
    universalSeminorm A (x * y) ≤ universalSeminorm A x * universalSeminorm A y :=
  Seminorm.sSup_mul_le hA (fun _ ⟨_, _, _, _, ρ, hp⟩ x y => by
    simpa [hp] using norm_mul_le (ρ x) (ρ y)) x y

/-- The universal seminorm is invariant under the involution. -/
@[simp]
theorem universalSeminorm_star (x : A) :
    universalSeminorm A (star x) = universalSeminorm A x :=
  Seminorm.sSup_star hA (fun _ ⟨_, _, _, _, ρ, hp⟩ x => by simp [hp, map_star]) x

/-- The universal seminorm satisfies the C*-identity. -/
theorem universalSeminorm_star_mul_self (x : A) :
    universalSeminorm A (star x * x) = universalSeminorm A x * universalSeminorm A x :=
  Seminorm.sSup_star_mul_self hA (fun _ ⟨_, _, _, _, ρ, hp⟩ x => by
    simp [hp, map_star, CStarRing.norm_star_mul_self]) x

end TauCeti.CStarAlgebra
