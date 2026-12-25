/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Connected
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Factorization

/-!
# Cocharacters tangent to a diagonalizable subgroup

Let `G = Spec H` be an affine group over a field of characteristic zero, `D(X)` a closed
diagonalizable subgroup and `l : 𝔾ₘ → G` a cocharacter. If the tangent vector `dl(1)` lies in the
Lie algebra of `D(X)`, then `l` is a cocharacter of `D(X)`, for a unique homomorphism `X → ℤ`. The
inverse image of `D(X)` in `𝔾ₘ` has the same Lie algebra as `𝔾ₘ`, and `𝔾ₘ` is connected, so this
inverse image is `𝔾ₘ`.

In characteristic `p` this fails: the `p`-th power of any cocharacter has differential zero.

## Main results

* `BialgHom.existsUnique_cocharacter_eq`: the factorization.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §7.1.
-/

public section

open TauCeti

namespace BialgHom

universe u v w

variable {k : Type u} [Field k] [CharZero k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [CommGroup X]

/-- **A cocharacter tangent to a closed diagonalizable subgroup factors through it.** If the
differential of `l : 𝔾ₘ → G` sends the unit tangent vector into the Lie algebra of the closed
subgroup `D(X)`, then `l` is the cocharacter of a unique homomorphism `ψ : X → ℤ`. -/
theorem existsUnique_cocharacter_eq (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (l : H →ₐc[k] LaurentPolynomial k)
    (hl : derivationComp (B := k) l
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) ∈
      (HopfIdeal.kerOfSurjective π hπ).lieSubalgebra (B := k)) :
    ∃! ψ : X →* Multiplicative ℤ, π.cocharacter ψ = l := by
  -- The Lie algebra of the inverse image of `D(X)` in `𝔾ₘ` is everything, so `𝔾ₘ` maps into `D(X)`.
  have hI : (HopfIdeal.kerOfSurjective π hπ).map l = ⊥ := by
    apply HopfIdeal.eq_bot_of_lieSubalgebra_eq_top_of_charZero
      (MultiplicativeGroup.geometricallyConnectedCommHopfAlgProperty_laurentPolynomial k)
    rw [eq_top_iff]
    rintro d -
    have hd : d = MultiplicativeGroup.tangentLinearEquiv d •
        (MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    rw [HopfIdeal.lieSubalgebra_map, LieSubalgebra.mem_comap, derivationCompLieHom_apply, hd,
      map_smul]
    exact ((HopfIdeal.kerOfSurjective π hπ).lieSubalgebra (B := k)).smul_mem _ hl
  obtain ⟨F, hF⟩ := π.exists_comp_eq_of_map_kerOfSurjective_eq_bot hπ l hI
  let E := (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom
  have h := π.toMultiplicativeBialgEquiv_comp_cocharacter
    (MonoidAlgebra.mapDomainBialgHomPreimage k (E.comp F))
  rw [MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage, BialgHom.comp_assoc, hF] at h
  have hψ₀ : π.cocharacter (MonoidAlgebra.mapDomainBialgHomPreimage k (E.comp F)) = l :=
    BialgHom.ext fun x ↦ (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).injective
      (DFunLike.congr_fun h x)
  exact ⟨_, hψ₀, fun ψ hψ ↦ cocharacter_injective hπ (hψ.trans hψ₀.symm)⟩

end BialgHom
