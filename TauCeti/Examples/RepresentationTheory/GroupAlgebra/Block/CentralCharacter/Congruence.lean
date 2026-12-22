/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.CentralCharacter.Congruence
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Symmetric.Three.Character

/-!
# Regression examples: the central-character criterion for blocks

* The criterion `TauCeti.exists_blockIdempotent_iff_centralCharacter_congr` holds over a complete
  discrete valuation ring `O` with `CharZero O` and its fraction ring, when the fraction ring
  contains a primitive root of unity of order the exponent of `G`.
* Let `O` be an integrally closed Henselian local ring with maximal ideal `m` and `2 ∈ m`, whose
  fraction field `K` has characteristic zero and contains a primitive root of unity of order `6`,
  the exponent of `S₃`. Then the trivial and the sign representation of `S₃` over `K` lie in one
  block of `O[S₃]`, and the trivial and the standard representation do not. On the class of the
  three transpositions the values of the central characters are `3`, `-3` and `0`, and `3 ≡ -3`,
  `3 ≢ 0` modulo `2`.
-/

public section

open MonoidAlgebra IsLocalRing

namespace TauCeti.BlockCentralCharacterExamples

universe u

section Statement

variable {G O : Type u} [Group G] [Finite G] [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]

-- The criterion over a complete discrete valuation ring and its fraction ring.
example {ζ : FractionRing O} (hζ : IsPrimitiveRoot ζ (Monoid.exponent G))
    {V W : Type u} [AddCommGroup V] [Module (FractionRing O) V]
    [FiniteDimensional (FractionRing O) V] [AddCommGroup W] [Module (FractionRing O) W]
    [FiniteDimensional (FractionRing O) W]
    (ρ : Representation (FractionRing O) G V) (σ : Representation (FractionRing O) G W)
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) :
    (∃ b : Subalgebra.center O (MonoidAlgebra O G), IsBlockIdempotent b ∧
        ρ.asAlgebraHom (mapRingHom G (algebraMap O (FractionRing O)) b) = 1 ∧
        σ.asAlgebraHom (mapRingHom G (algebraMap O (FractionRing O)) b) = 1) ↔
      ∀ g : G, ∃ m ∈ maximalIdeal O, algebraMap O (FractionRing O) m =
        (Nat.card (ConjClasses.mk g).carrier : FractionRing O) *
          (ρ.character g / ρ.character 1 - σ.character g / σ.character 1) :=
  have : CharZero (FractionRing O) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective O (FractionRing O))
  exists_blockIdempotent_iff_centralCharacter_congr hζ ρ σ hρ hσ

end Statement

/-! ### `S₃` with residue characteristic `2` -/

section S₃

/-- The symmetric group `S₃`. -/
abbrev S₃ : Type := Equiv.Perm (Fin 3)

/-- The transposition `(0 1)` has three conjugates in `S₃`. -/
theorem card_carrier_swap :
    Nat.card (ConjClasses.mk (Equiv.swap 0 1 : S₃)).carrier = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

variable {O K : Type*} [CommRing O] [IsIntegrallyClosed O] [IsLocalRing O]
  [HenselianRing O (maximalIdeal O)] [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]
  {ζ : K}

-- The trivial and the sign representation lie in one block.
example (hζ : IsPrimitiveRoot ζ (Monoid.exponent S₃)) (h2 : (2 : O) ∈ maximalIdeal O) :
    ∃ b : Subalgebra.center O (MonoidAlgebra O S₃), IsBlockIdempotent b ∧
      (Representation.trivial K S₃ K).asAlgebraHom (mapRingHom S₃ (algebraMap O K) b) = 1 ∧
      (Representation.ofLinearCharacter (signLinearCharacter K (Fin 3))).asAlgebraHom
        (mapRingHom S₃ (algebraMap O K) b) = 1 := by
  refine (exists_blockIdempotent_iff_centralCharacter_congr hζ _ _ inferInstance
    inferInstance).mpr fun g ↦ ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
  · exact ⟨0, zero_mem _, by simp [h]⟩
  · refine ⟨Nat.card (ConjClasses.mk g).carrier * 2, Ideal.mul_mem_left _ _ h2, ?_⟩
    rw [map_mul, map_natCast, map_ofNat]
    norm_num [h]

-- The trivial and the standard representation do not lie in one block.
example (hζ : IsPrimitiveRoot ζ (Monoid.exponent S₃)) (h2 : (2 : O) ∈ maximalIdeal O) :
    ¬ ∃ b : Subalgebra.center O (MonoidAlgebra O S₃), IsBlockIdempotent b ∧
      (Representation.trivial K S₃ K).asAlgebraHom (mapRingHom S₃ (algebraMap O K) b) = 1 ∧
      (standardRepresentation K (Fin 3)).asAlgebraHom
        (mapRingHom S₃ (algebraMap O K) b) = 1 := by
  rw [exists_blockIdempotent_iff_centralCharacter_congr hζ _ _ inferInstance
    (isIrreducible_standardRepresentation_fin_three three_ne_zero)]
  intro h
  obtain ⟨m, hm, hm3⟩ := h (Equiv.swap 0 1)
  have h3 : m = 3 := by
    refine IsFractionRing.injective O K (hm3.trans ?_)
    rw [card_carrier_swap, char_standardRepresentation_fin_three_swap, map_ofNat]
    simp [Representation.char_trivial]
  refine (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal O).ne_top ?_
  have := sub_mem (h3 ▸ hm) h2
  rwa [show (3 : O) - 2 = 1 by norm_num] at this

end S₃

end TauCeti.BlockCentralCharacterExamples
