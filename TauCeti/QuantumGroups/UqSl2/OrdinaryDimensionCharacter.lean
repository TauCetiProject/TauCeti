/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.VirtualDimension
public import TauCeti.QuantumGroups.UqSl2.RepresentationRing

/-!
# Ordinary dimension character of `U_q(sl₂)`

The ordinary dimension of a finite-dimensional module defines an integer-valued character of the
representation ring. Unlike quantum dimension, it is independent of the sign of a signed ladder
module and of the parameter `q`. At a generic parameter it is coefficient-sum augmentation of the
formal character, and the Clebsch--Gordan rule gives the corresponding finite-sum identity.

## References

* C. Kassel, *Quantum Groups*, Theorem VII.7.1 and equation (7.1), p. 157.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.UqSl2

variable (q : ℂ) [Fact (q ≠ 0)]

/-- Ordinary vector-space dimension as an integer-valued character of the representation ring. -/
def ordinaryDimChar : repRing q →+* ℤ :=
  FiniteHopfModuleCat.virtualDimension ℂ (UqSl2 q)

/-- Ordinary dimension evaluates on a module class as its underlying complex dimension. -/
@[simp]
theorem ordinaryDimChar_of (M : FiniteHopfModuleCat ℂ (UqSl2 q)) :
    ordinaryDimChar q (SplitK0.of M) = Module.finrank ℂ M :=
  FiniteHopfModuleCat.virtualDimension_of ℂ (UqSl2 q) M

/-- Ordinary dimension evaluates on an unbundled finite-dimensional module as its finrank. -/
@[simp]
theorem ordinaryDimChar_of_of (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V] [FiniteDimensional ℂ V] :
    ordinaryDimChar q (SplitK0.of (.of V)) = Module.finrank ℂ V := by
  let e : FiniteHopfModuleCat.of (k := ℂ) (H := UqSl2 q) V ≅
      FiniteHopfModuleCat.ofShrink ℂ (UqSl2 q) V :=
    (FiniteHopfModuleCat.ofShrinkEquiv ℂ (UqSl2 q) V).symm.toFiniteHopfModuleCatIso
  rw [SplitK0.of_congr e, ordinaryDimChar_of]
  exact_mod_cast FiniteHopfModuleCat.finrank_ofShrink ℂ (UqSl2 q) V

/-- Every signed ladder module has ordinary dimension `m + 1`, independently of its sign. -/
@[simp]
theorem ordinaryDimChar_of_ladderModule (m : ℕ) (ε : ℤˣ) :
    ordinaryDimChar q (SplitK0.of (.of (LadderModule q m ε))) = (m + 1 : ℤ) := by
  rw [ordinaryDimChar_of_of, LadderModule.finrank_eq]
  norm_num

/-- The tensor unit has ordinary dimension one. -/
@[simp]
theorem ordinaryDimChar_one : ordinaryDimChar q 1 = 1 := map_one _

/-! ### Coefficient-sum augmentation -/

/-- Coefficient-sum augmentation of the integral monoid algebra of complex weights. -/
def characterAugmentation : MonoidAlgebra ℤ ℂ →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ ℂ (1 : ℂ →* ℤ)).toRingHom

/-- Coefficient-sum augmentation sends a monomial to its coefficient. -/
@[simp]
theorem characterAugmentation_single (μ : ℂ) (a : ℤ) :
    characterAugmentation (MonoidAlgebra.single μ a) = a := by
  simp [characterAugmentation]

/-- The coefficient sum of a signed ladder character is its ordinary dimension. -/
@[simp]
theorem characterAugmentation_formalCharacter_ladderModule (m : ℕ) (ε : ℤˣ) :
    characterAugmentation (formalCharacter q (LadderModule q m ε)) = (m + 1 : ℤ) := by
  rw [formalCharacter_ladderModule]
  simp

/-- At a generic parameter, ordinary dimension is coefficient-sum augmentation of formal
character. -/
theorem ordinaryDimChar_eq_characterAugmentation_comp_repRingCharacter
    (hq : IsGenericQuantumParameter q) :
    ordinaryDimChar q = characterAugmentation.comp (repRingCharacter hq) := by
  apply RingHom.toAddMonoidHom_injective
  apply AddMonoidHom.toIntLinearMap_injective
  apply (repRingBasis hq).ext
  intro p
  rw [repRingBasis_apply]
  change ordinaryDimChar q (SplitK0.of (.of (LadderModule q p.1 p.2))) =
    characterAugmentation (repRingCharacter hq (SplitK0.of (.of (LadderModule q p.1 p.2))))
  rw [ordinaryDimChar_of_ladderModule, repRingCharacter_of_of,
    characterAugmentation_formalCharacter_ladderModule]

/-- At a generic parameter, the sum of formal-character coefficients is ordinary dimension. -/
theorem characterAugmentation_repRingCharacter (hq : IsGenericQuantumParameter q)
    (x : repRing q) :
    characterAugmentation (repRingCharacter hq x) = ordinaryDimChar q x := by
  rw [ordinaryDimChar_eq_characterAugmentation_comp_repRingCharacter q hq]
  rfl

/-- Ordinary dimension is the unique ring character taking every signed ladder class to `m+1`. -/
theorem ordinaryDimChar_unique (hq : IsGenericQuantumParameter q) (f : repRing q →+* ℤ)
    (hf : ∀ (m : ℕ) (ε : ℤˣ),
      f (SplitK0.of (.of (LadderModule q m ε))) = (m + 1 : ℤ)) :
    f = ordinaryDimChar q := by
  apply RingHom.toAddMonoidHom_injective
  apply AddMonoidHom.toIntLinearMap_injective
  apply (repRingBasis hq).ext
  intro p
  rw [repRingBasis_apply]
  exact hf p.1 p.2 |>.trans (ordinaryDimChar_of_ladderModule q p.1 p.2).symm

/-! ### Clebsch--Gordan dimension identities -/

/-- Integer-valued dimension identity obtained from the signed Clebsch--Gordan rule. -/
theorem clebschGordan_ordinaryDimension_int (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    (m + 1 : ℤ) * (n + 1 : ℤ) =
      ∑ j ∈ Finset.range (min m n + 1), ((m + n - 2 * j + 1 : ℕ) : ℤ) := by
  have h := congrArg (ordinaryDimChar q)
    (of_ladderModule_mul_of_ladderModule hq m n (1 : ℤˣ) (1 : ℤˣ))
  simpa only [map_mul, ordinaryDimChar_of_ladderModule, map_sum, Finset.sum_apply,
    Int.natCast_add, Int.natCast_one] using h

/-- Natural-number form of the Clebsch--Gordan dimension identity. -/
theorem clebschGordan_ordinaryDimension_nat (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    (m + 1) * (n + 1) =
      ∑ j ∈ Finset.range (min m n + 1), (m + n - 2 * j + 1) := by
  exact_mod_cast clebschGordan_ordinaryDimension_int q hq m n

/-! ### Noninjectivity -/

/-- The negative sign line is a different representation-ring class from the tensor unit. -/
theorem of_ladderModule_zero_neg_one_ne_one (hq : IsGenericQuantumParameter q) :
    (SplitK0.of (.of (LadderModule q 0 (-1 : ℤˣ))) : repRing q) ≠ 1 := by
  intro h
  have hc := congrArg (repRingCharacter hq) h
  rw [repRingCharacter_of_of, map_one, formalCharacter_ladderModule] at hc
  have hcoeff := congrArg (fun x : MonoidAlgebra ℤ ℂ => x.coeff (-1)) hc
  have hneg : (-1 : ℂ) ≠ 1 := by norm_num
  simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, hneg] at hcoeff

/-- Ordinary dimension is not injective at a generic parameter: the negative sign line and the
tensor unit are distinct but both have dimension one. -/
theorem ordinaryDimChar_not_injective (hq : IsGenericQuantumParameter q) :
    ¬ Function.Injective (ordinaryDimChar q) := fun hinj =>
  of_ladderModule_zero_neg_one_ne_one q hq (hinj (by
    rw [ordinaryDimChar_of_ladderModule, ordinaryDimChar_one]
    norm_num))

end TauCeti.UqSl2
