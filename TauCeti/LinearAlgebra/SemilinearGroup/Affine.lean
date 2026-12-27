/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SemilinearGroup.OneDimensional
public import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.Scalar
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# The affine semilinear group of a line

We realize `AΓL₁(K)` as the preimage of `ΓL₁(K)` under the linear-part
homomorphism of the affine group over ℤ. This gives the usual description
by maps `x ↦ a * σ x + b` and exhibits the sharply doubly transitive subgroup
with trivial field automorphism, identified with `TauCeti.AffineGroup K` by
`TauCeti.AffineGroup.mulEquivComapLinearHom`.
-/

public section

open AffineEquiv DistribMulAction MulAction

namespace TauCeti

/-- The affine semilinear group of the field consists of the maps
`x ↦ a * σ x + b` with `a` a unit and `σ` a field automorphism. -/
theorem mem_comap_linearHom_semilinearGroup_self_iff (K : Type*) [Field K]
    {f : K ≃ᵃ[ℤ] K} :
    f ∈ (semilinearGroup K K).comap linearHom ↔
      ∃ (a : Kˣ) (σ : RingAut K) (b : K), ∀ x : K, f x = a * σ x + b := by
  rw [Subgroup.mem_comap, linearHom_apply, mem_semilinearGroup_self_iff]
  constructor
  · rintro ⟨a, σ, ha⟩
    refine ⟨a, σ, f 0, fun x ↦ ?_⟩
    simpa [ha] using f.apply_eq_linear_vsub_vadd 0 x
  · rintro ⟨a, σ, b, ha⟩
    refine ⟨a, σ, fun x ↦ ?_⟩
    simpa [ha] using f.toAffineMap.linear_apply_vsub x 0

/-- The affine maps whose linear part is multiplication by a unit form a subgroup
of the affine semilinear group. -/
theorem comap_linearHom_range_toModuleAut_le_comap_semilinearGroup (K : Type*) [Ring K] :
    (toModuleAut ℤ K : Kˣ →* (K ≃ₗ[ℤ] K)).range.comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K) ≤ (semilinearGroup K K).comap linearHom :=
  Subgroup.comap_mono (range_toModuleAut_le_semilinearGroup K K)

/-- The affine semilinear group acts doubly transitively on the division ring. -/
instance isMultiplyPretransitive_two_comap_linearHom_semilinearGroup (K : Type*) [DivisionRing K] :
    IsMultiplyPretransitive ((semilinearGroup K K).comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)) K 2 := by
  -- Supply the action on pairs explicitly, as it also arises by restriction.
  exact @IsPretransitive.of_le _ _ _ _ _ _ _ _ _
    (comap_linearHom_range_toModuleAut_le_comap_semilinearGroup K)
    (AffineGroup.isMultiplyPretransitive_two_comap_range_toModuleAut K)

/-- The order of the affine semilinear group of a field of order `p ^ e`. -/
theorem natCard_comap_linearHom_semilinearGroup_self (K : Type*) [Field K] {p e : ℕ} (hp : p.Prime)
    (hK : Nat.card K = p ^ e) :
    Nat.card ((semilinearGroup K K).comap (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)) =
      p ^ e * (p ^ e - 1) * e := by
  let G := (semilinearGroup K K).comap (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K)
  rw [← (stabilizer G (0 : K)).index_mul_card, index_stabilizer_of_transitive,
    Nat.card_congr ((semilinearGroup K K).stabilizerComapLinearHomMulEquiv (0 : K)).toEquiv,
    natCard_semilinearGroup_of_finrank_eq_one K K (Module.finrank_self K) hp hK, hK, mul_assoc]

end TauCeti
