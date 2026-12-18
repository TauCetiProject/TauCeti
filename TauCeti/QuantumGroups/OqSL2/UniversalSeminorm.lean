/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.NormBounds
public import TauCeti.Analysis.CStarAlgebra.Seminorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.CStarAlgebra.Representation.Compression
import TauCeti.Analysis.CStarAlgebra.Representation.GNS
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The universal C*-seminorm of the compact quantum coordinate algebra

For a real nonzero parameter, the norms of all star representations of `OqSL2 q` have a
finite common bound on each algebra element, given by its monomial coefficients. Their
supremum is therefore a seminorm satisfying the C*-identity. It is the least bound for all
star homomorphisms into C*-algebras, including targets in arbitrary universes.

As in `TauCeti.UniversalUnitaryCStarAlgebra.universalSeminorm`, the defining supremum uses
Hilbert spaces in the universe of the source algebra. The compression theorem
`AlgHom.exists_isometry_mapsTo_mem_range` removes the universe restriction, and the faithful
Gelfand–Naimark representation then handles arbitrary C*-algebra targets. The construction
uses the general supremum results in `TauCeti.Analysis.CStarAlgebra.Seminorm`.

This constructs a seminorm; it does not assert faithfulness on the coordinate algebra.
Its separated completion is the universal C*-algebra of the compact real form.

## References

* T. Timmermann, *An Invitation to Quantum Groups and Duality*, §6.2, for the
  universal C*-presentation of `SU_q(2)`.
-/

public noncomputable section

namespace TauCeti.OqSL2

variable (q : ℂ) [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)]

/-- The pullbacks of operator norms of star representations on small Hilbert spaces. -/
private def representationSeminorms : Set (Seminorm ℂ (OqSL2 q)) :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (ρ : OqSL2 q →⋆ₐ[ℂ] (H →L[ℂ] H)),
      p = (normSeminorm ℂ (H →L[ℂ] H)).comp (ρ : OqSL2 q →ₗ[ℂ] (H →L[ℂ] H))}

private theorem bddAbove_representationSeminorms : BddAbove (representationSeminorms q) :=
  Seminorm.bddAbove_iff.2 ⟨fun x => ((monomialBasis q).repr x).sum (fun _ r => ‖r‖), by
    rintro _ ⟨_, ⟨H, _, _, _, ρ, rfl⟩, rfl⟩ x
    exact StarAlgHom.norm_oqSL2_apply_le_sum_norm_coeff ρ x⟩

/-- The universal C*-seminorm of the compact real form of `OqSL2 q`, defined using
star representations on small Hilbert spaces. It bounds representations in all universes. -/
def universalSeminorm : Seminorm ℂ (OqSL2 q) :=
  sSup (representationSeminorms q)

variable {q}

/-- The universal seminorm bounds star representations on Hilbert spaces in every universe. -/
private theorem norm_le_universalSeminorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : OqSL2 q →⋆ₐ[ℂ] (H →L[ℂ] H)) (x : OqSL2 q) :
    ‖ρ x‖ ≤ universalSeminorm q x := by
  refine (ρ x).opNorm_le_bound (apply_nonneg _ x) fun ξ => ?_
  obtain ⟨K, _, _, _, V, hV, η, rfl⟩ := ρ.toAlgHom.exists_isometry_mapsTo_mem_range ξ
  have hmem : (normSeminorm ℂ (K →L[ℂ] K)).comp
      (ρ.compression V hV : OqSL2 q →ₗ[ℂ] (K →L[ℂ] K)) ∈ representationSeminorms q :=
    ⟨K, _, _, _, ρ.compression V hV, rfl⟩
  have hK : ‖ρ.compression V hV x‖ ≤ universalSeminorm q x :=
    (le_csSup (bddAbove_representationSeminorms q) hmem) x
  rw [← ρ.apply_compression_apply V hV, V.norm_map, V.norm_map]
  exact (ρ.compression V hV x).le_of_opNorm_le hK η

end TauCeti.OqSL2

namespace StarAlgHom

open TauCeti TauCeti.OqSL2

variable {q : ℂ} [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)]

/-- The universal seminorm bounds star homomorphisms into C*-algebras in every universe. -/
theorem norm_oqSL2_apply_le_universalSeminorm {B : Type*} [CStarAlgebra B]
    (φ : OqSL2 q →⋆ₐ[ℂ] B) (x : OqSL2 q) : ‖φ x‖ ≤ universalSeminorm q x := by
  obtain ⟨H, _, _, _, π, hπ⟩ := CStarAlgebra.exists_faithful_representation B
  rw [← NonUnitalStarAlgHom.norm_map π hπ]
  exact norm_le_universalSeminorm (π.comp φ) x

end StarAlgHom

namespace TauCeti.OqSL2

variable {q : ℂ} [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)]

/-- To bound the universal seminorm it suffices to bound every star representation
on a small Hilbert space. -/
theorem universalSeminorm_le_iff {x : OqSL2 q} {c : ℝ} :
    universalSeminorm q x ≤ c ↔
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : OqSL2 q →⋆ₐ[ℂ] (H →L[ℂ] H)), ‖ρ x‖ ≤ c := by
  refine ⟨fun h _ _ _ _ ρ => (norm_le_universalSeminorm ρ x).trans h, fun h => ?_⟩
  have hc : 0 ≤ c := (norm_nonneg _).trans (h ℂ
    (starLift (α := 1) (γ := 0) ⟨by simp, by simp, by simp, by simp, by simp⟩))
  exact Seminorm.sSup_apply_le (bddAbove_representationSeminorms q) hc
    (fun _ ⟨H, _, _, _, ρ, hp⟩ => by simpa [hp] using h H ρ)

/-- The unit has universal seminorm one, so the universal seminorm is nonzero. -/
@[simp]
theorem universalSeminorm_one : universalSeminorm q 1 = 1 := by
  apply le_antisymm
  · exact universalSeminorm_le_iff.2 fun H _ _ _ ρ => by
      rw [map_one]
      exact CStarRing.norm_le_one_of_mem_unitary (one_mem (unitary (H →L[ℂ] H)))
  · let φ : OqSL2 q →⋆ₐ[ℂ] ℂ :=
      starLift (α := 1) (γ := 0) ⟨by simp, by simp, by simp, by simp, by simp⟩
    simpa only [map_one, norm_one] using StarAlgHom.norm_oqSL2_apply_le_universalSeminorm φ 1

/-- The universal seminorm restricts to the usual absolute value on complex scalars. -/
@[simp]
theorem universalSeminorm_algebraMap (z : ℂ) :
    universalSeminorm q (algebraMap ℂ (OqSL2 q) z) = ‖z‖ := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul_eq_mul, universalSeminorm_one, mul_one]

/-- The monomial coefficient sum bounds the universal seminorm. -/
theorem universalSeminorm_le_sum_norm_coeff (x : OqSL2 q) :
    universalSeminorm q x ≤ ((monomialBasis q).repr x).sum (fun _ r => ‖r‖) :=
  universalSeminorm_le_iff.2 fun _ _ _ _ ρ => StarAlgHom.norm_oqSL2_apply_le_sum_norm_coeff ρ x

/-- The universal seminorm is submultiplicative. -/
theorem universalSeminorm_mul_le (x y : OqSL2 q) :
    universalSeminorm q (x * y) ≤ universalSeminorm q x * universalSeminorm q y :=
  Seminorm.sSup_mul_le (bddAbove_representationSeminorms q)
    (fun _ ⟨_, _, _, _, ρ, hp⟩ x y => by simpa [hp] using norm_mul_le (ρ x) (ρ y)) x y

/-- The universal seminorm is invariant under the involution. -/
@[simp]
theorem universalSeminorm_star (x : OqSL2 q) :
    universalSeminorm q (star x) = universalSeminorm q x :=
  Seminorm.sSup_star (bddAbove_representationSeminorms q)
    (fun _ ⟨_, _, _, _, ρ, hp⟩ x => by simp [hp, map_star]) x

/-- The universal seminorm satisfies the C*-identity. -/
theorem universalSeminorm_star_mul_self (x : OqSL2 q) :
    universalSeminorm q (star x * x) = universalSeminorm q x * universalSeminorm q x :=
  Seminorm.sSup_star_mul_self (bddAbove_representationSeminorms q)
    (fun _ ⟨_, _, _, _, ρ, hp⟩ x => by
      simp [hp, map_star, CStarRing.norm_star_mul_self]) x

end TauCeti.OqSL2
