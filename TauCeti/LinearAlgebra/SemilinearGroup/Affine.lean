/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SemilinearGroup.OneDimensional
public import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.Scalar
import TauCeti.LinearAlgebra.LinearIndependent.Automorphisms

/-!
# The affine semilinear group

Over a division ring, the affine semilinear group acts doubly transitively
on any affine space. In dimension one we compute its order over a finite field.

We realize `AΓL₁(K)` as the preimage of `ΓL₁(K)` under the linear-part
homomorphism of the affine group over ℤ. This gives the usual description
by maps `x ↦ a * σ x + b` and exhibits the sharply doubly transitive subgroup
of maps `x ↦ a * x + b`, identified with `TauCeti.AffineGroup K` by
`TauCeti.AffineGroup.mulEquivComapLinearHom`.
-/

public section

open AffineEquiv DistribMulAction MulAction

namespace TauCeti

/-- The affine semilinear group of a division ring consists of the maps
`x ↦ a * σ x + b` with `a` a unit and `σ` a ring automorphism. -/
theorem mem_comap_linearHom_semilinearGroup_self_iff (K : Type*) [DivisionRing K]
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
theorem comap_linearHom_range_toModuleAut_le_comap_linearHom_semilinearGroup (K : Type*) [Ring K] :
    (toModuleAut ℤ K : Kˣ →* (K ≃ₗ[ℤ] K)).range.comap
      (linearHom : (K ≃ᵃ[ℤ] K) →* K ≃ₗ[ℤ] K) ≤ (semilinearGroup K K).comap linearHom :=
  Subgroup.comap_mono (range_toModuleAut_le_semilinearGroup K K)

/-- The affine semilinear group acts doubly transitively on any affine space
over a division ring. -/
instance isMultiplyPretransitive_two_comap_linearHom_semilinearGroup
    (K V P : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P] :
    IsMultiplyPretransitive ((semilinearGroup K V).comap
      (linearHom : (P ≃ᵃ[ℤ] P) →* V ≃ₗ[ℤ] V)) P 2 := by
  rw [Subgroup.isMultiplyPretransitive_two_comap_linearHom_iff]
  intro v w hv hw
  obtain ⟨g, hg⟩ := exists_linearEquiv_apply_eq_of_ne_zero (K := K) hv hw
  refine ⟨linearToInt K V g, range_linearToInt_le_semilinearGroup K V ⟨g, rfl⟩, ?_⟩
  rw [linearToInt_apply, hg]

/-- The order of the affine semilinear group of a line over a field of order `p ^ e`. -/
theorem natCard_comap_linearHom_semilinearGroup_of_finrank_eq_one (K V P : Type*)
    [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P] (hV : Module.finrank K V = 1)
    {p e : ℕ} (hp : p.Prime) (hK : Nat.card K = p ^ e) :
    Nat.card ((semilinearGroup K V).comap (linearHom : (P ≃ᵃ[ℤ] P) →* V ≃ₗ[ℤ] V)) =
      p ^ e * (p ^ e - 1) * e := by
  obtain ⟨a⟩ := AddTorsor.nonempty (G := V) (P := P)
  have := Module.finite_of_finrank_eq_succ hV
  let G := (semilinearGroup K V).comap (linearHom : (P ≃ᵃ[ℤ] P) →* V ≃ₗ[ℤ] V)
  rw [← (stabilizer G a).index_mul_card, index_stabilizer_of_transitive,
    Nat.card_congr ((semilinearGroup K V).stabilizerComapLinearHomMulEquiv a).toEquiv,
    natCard_semilinearGroup_of_finrank_eq_one K V hV hp hK,
    Nat.card_congr (Equiv.vaddConst a).symm, Module.natCard_eq_pow_finrank (K := K),
    hV, pow_one, hK, mul_assoc]

end TauCeti
