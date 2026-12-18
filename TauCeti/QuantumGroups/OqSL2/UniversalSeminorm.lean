/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.NormBounds
public import TauCeti.Analysis.CStarAlgebra.UniversalSeminorm

/-!
# The universal C*-seminorm of the compact quantum coordinate algebra

For a real nonzero parameter, the norms of all star representations of `OqSL2 q` have a
finite common bound on each algebra element, given by its monomial coefficients. Their
supremum is therefore a seminorm satisfying the C*-identity. It is the least bound for all
star homomorphisms into C*-algebras, including targets in arbitrary universes.

The shared construction `TauCeti.CStarAlgebra.universalSeminorm` defines the supremum using
Hilbert spaces in the universe of the source algebra. The compression theorem
`AlgHom.exists_isometry_mapsTo_mem_range` removes the universe restriction, and the faithful
Gelfand–Naimark representation then handles arbitrary C*-algebra targets. These results
are supplied by `TauCeti.Analysis.CStarAlgebra.UniversalSeminorm`.

This constructs a seminorm; it does not assert faithfulness on the coordinate algebra.
The separated completion and its universal extension property remain to be constructed.

## References

* T. Timmermann, *An Invitation to Quantum Groups and Duality*, §6.2, for the
  universal C*-presentation of `SU_q(2)`.
-/

public noncomputable section

namespace TauCeti.OqSL2

variable (q : ℂ) [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)]

/-- The representation seminorms have a common upper bound. -/
theorem bddAbove_representationSeminorms :
    BddAbove (CStarAlgebra.representationSeminorms (OqSL2 q)) :=
  CStarAlgebra.bddAbove_representationSeminorms fun x =>
    ⟨((monomialBasis q).repr x).sum (fun _ r => ‖r‖),
      fun _ _ _ _ ρ => StarAlgHom.norm_oqSL2_apply_le_sum_norm_repr ρ x⟩

/-- The universal C*-seminorm of the compact real form of `OqSL2 q`, defined using
star representations on small Hilbert spaces. It bounds representations in all universes. -/
def universalSeminorm : Seminorm ℂ (OqSL2 q) :=
  CStarAlgebra.universalSeminorm (OqSL2 q)

/-- The coordinate-algebra seminorm is the shared universal representation seminorm. -/
theorem universalSeminorm_eq :
    universalSeminorm q = CStarAlgebra.universalSeminorm (OqSL2 q) := (rfl)

end TauCeti.OqSL2

namespace StarAlgHom

open TauCeti TauCeti.OqSL2

variable {q : ℂ} [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)]

/-- The universal seminorm bounds star homomorphisms into C*-algebras in every universe. -/
theorem norm_oqSL2_apply_le_universalSeminorm {B : Type*} [CStarAlgebra B]
    (φ : OqSL2 q →⋆ₐ[ℂ] B) (x : OqSL2 q) : ‖φ x‖ ≤ universalSeminorm q x :=
  CStarAlgebra.norm_apply_le_universalSeminorm (bddAbove_representationSeminorms q) φ x

end StarAlgHom

namespace TauCeti.OqSL2

variable {q : ℂ} [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)]

/-- To bound the universal seminorm it suffices to bound every star representation
on a small Hilbert space. -/
theorem universalSeminorm_le_iff {x : OqSL2 q} {c : ℝ} :
    universalSeminorm q x ≤ c ↔
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : OqSL2 q →⋆ₐ[ℂ] (H →L[ℂ] H)), ‖ρ x‖ ≤ c :=
  CStarAlgebra.universalSeminorm_le_iff (bddAbove_representationSeminorms q)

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
theorem universalSeminorm_le_sum_norm_repr (x : OqSL2 q) :
    universalSeminorm q x ≤ ((monomialBasis q).repr x).sum (fun _ r => ‖r‖) :=
  universalSeminorm_le_iff.2 fun _ _ _ _ ρ => StarAlgHom.norm_oqSL2_apply_le_sum_norm_repr ρ x

/-- The universal seminorm is submultiplicative. -/
theorem universalSeminorm_mul_le (x y : OqSL2 q) :
    universalSeminorm q (x * y) ≤ universalSeminorm q x * universalSeminorm q y :=
  CStarAlgebra.universalSeminorm_mul_le (bddAbove_representationSeminorms q) x y

/-- The universal seminorm is invariant under the involution. -/
@[simp]
theorem universalSeminorm_star (x : OqSL2 q) :
    universalSeminorm q (star x) = universalSeminorm q x :=
  CStarAlgebra.universalSeminorm_star (bddAbove_representationSeminorms q) x

/-- The universal seminorm satisfies the C*-identity. -/
theorem universalSeminorm_star_mul_self (x : OqSL2 q) :
    universalSeminorm q (star x * x) = universalSeminorm q x * universalSeminorm q x :=
  CStarAlgebra.universalSeminorm_star_mul_self (bddAbove_representationSeminorms q) x

end TauCeti.OqSL2
