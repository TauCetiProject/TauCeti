/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic

/-!
# The pointwise product of class functions

The pointwise product of two functions on a group `G` that are constant on conjugacy classes is
again constant on conjugacy classes, and so are the constant functions. So the class functions
`TauCeti.ClassFunction k G` form a semiring under the pointwise operations, a ring when `k` is a
ring, and a commutative `k`-algebra when `k` is commutative. On conjugacy classes the product is the
pointwise product of the values. The character of the tensor product of two finite-dimensional
representations is the product of their characters (Mathlib's `Representation.char_tensor` and
`FDRep.char_tensor`), which is how the internal product of symmetric functions is read off from the
representations of the symmetric groups.

## Main definitions

* `TauCeti.ClassFunction.instSemiring`: the class functions form a semiring under the pointwise
  operations.
* `TauCeti.ClassFunction.instCommSemiring`, `TauCeti.ClassFunction.instAlgebra`: with values in a
  commutative semiring `k`, they form a commutative `k`-algebra.
* `TauCeti.ClassFunction.instRing`, `TauCeti.ClassFunction.instCommRing`: with values in a
  (commutative) ring, they form a (commutative) ring.

## Main results

* `TauCeti.ClassFunction.mul_apply`, `TauCeti.ClassFunction.toConjClasses_mul`,
  `TauCeti.ClassFunction.ofConjClasses_mul`: the product is computed pointwise, on group elements
  and on conjugacy classes, and so are the unit, the powers, the constants and the
  scalars (`TauCeti.ClassFunction.algebraMap_apply`).
* `Representation.ofCharacter_tprod`, `FDRep.ofFDRep_tensor`: the class function of a tensor
  product of representations is the product of their class functions, and that of the trivial
  representation on `k` is `1` (`TauCeti.ClassFunction.ofCharacter_trivial`,
  `TauCeti.ClassFunction.ofFDRep_tensorUnit`).
-/

public section

namespace TauCeti.ClassFunction

open CategoryTheory MonoidalCategory

variable {k G : Type*} [Semiring k] [Group G]

/-- The pointwise product of two class functions is a class function. -/
protected theorem mul_mem {f g : G → k} (hf : f ∈ ClassFunction k G)
    (hg : g ∈ ClassFunction k G) : f * g ∈ ClassFunction k G :=
  mem_iff.2 fun x h => by rw [Pi.mul_apply, Pi.mul_apply, mem_iff.1 hf, mem_iff.1 hg]

/-- The constant functions are class functions. -/
theorem const_mem (c : k) : Function.const G c ∈ ClassFunction k G :=
  mem_iff.2 fun _ _ => rfl

/-- **The pointwise product of class functions.** -/
instance instMul : Mul (ClassFunction k G) :=
  ⟨fun f g => ⟨f.val * g.val, ClassFunction.mul_mem f.property g.property⟩⟩

/-- The constant function `1` is the unit of the pointwise product. -/
instance instOne : One (ClassFunction k G) :=
  ⟨⟨1, const_mem (G := G) (1 : k)⟩⟩

/-- The class function with constant value `n`. -/
instance instNatCast : NatCast (ClassFunction k G) :=
  ⟨fun n => ⟨n, const_mem (G := G) (n : k)⟩⟩

/-- The pointwise powers of a class function. -/
instance instPow : Pow (ClassFunction k G) ℕ :=
  ⟨fun f n => ⟨f.val ^ n, by
    induction n with
    | zero =>
      rw [pow_zero]
      exact const_mem (1 : k)
    | succ n ih =>
      rw [pow_succ]
      exact ClassFunction.mul_mem ih f.property⟩⟩

/-- The product of two class functions is computed pointwise. -/
@[simp]
theorem mul_apply (f g : ClassFunction k G) (x : G) : (f * g).val x = f.val x * g.val x :=
  (rfl)

/-- The unit class function is the constant function `1`. -/
@[simp]
theorem one_apply (x : G) : (1 : ClassFunction k G).val x = 1 :=
  (rfl)

/-- The pointwise powers of a class function. -/
@[simp]
theorem pow_apply (f : ClassFunction k G) (n : ℕ) (x : G) : (f ^ n).val x = f.val x ^ n :=
  (rfl)

/-- The class function `n` is the constant function `n`. -/
@[simp]
theorem natCast_apply (n : ℕ) (x : G) : (n : ClassFunction k G).val x = n :=
  (rfl)

/-- **The class functions form a semiring** under the pointwise operations. -/
instance instSemiring : Semiring (ClassFunction k G) :=
  Subtype.val_injective.semiring _ rfl (rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

/-- **The class functions with values in a commutative semiring form a commutative semiring.** -/
instance instCommSemiring {k : Type*} [CommSemiring k] : CommSemiring (ClassFunction k G) :=
  Subtype.val_injective.commSemiring _ rfl (rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

/-- **The class functions with values in a commutative semiring `k` form a `k`-algebra.** -/
instance instAlgebra {k : Type*} [CommSemiring k] : Algebra k (ClassFunction k G) :=
  .ofModule (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

/-- The class function with constant value `n`, for an integer `n`. -/
instance instIntCast {k : Type*} [Ring k] : IntCast (ClassFunction k G) :=
  ⟨fun n => ⟨n, const_mem (G := G) (n : k)⟩⟩

/-- The class function `n` is the constant function `n`, for an integer `n`. -/
@[simp]
theorem intCast_apply {k : Type*} [Ring k] (n : ℤ) (x : G) :
    (n : ClassFunction k G).val x = n :=
  (rfl)

/-- **The class functions with values in a ring form a ring.** -/
instance instRing {k : Type*} [Ring k] : Ring (ClassFunction k G) :=
  Subtype.val_injective.ring _ rfl (rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

/-- **The class functions with values in a commutative ring form a commutative ring.** -/
instance instCommRing {k : Type*} [CommRing k] : CommRing (ClassFunction k G) :=
  Subtype.val_injective.commRing _ rfl (rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

/-- The product of two class functions is computed pointwise on conjugacy classes. -/
@[simp]
theorem toConjClasses_mul (f g : ClassFunction k G) :
    toConjClasses (f * g) = toConjClasses f * toConjClasses g :=
  funext <| ConjClasses.forall_isConj.2 fun _ => by simp

/-- The unit class function is the constant function `1` on conjugacy classes. -/
@[simp]
theorem toConjClasses_one : toConjClasses (1 : ClassFunction k G) = 1 :=
  funext <| ConjClasses.forall_isConj.2 fun _ => by simp

/-- The pointwise powers of a class function are computed pointwise on conjugacy classes. -/
@[simp]
theorem toConjClasses_pow (f : ClassFunction k G) (n : ℕ) :
    toConjClasses (f ^ n) = toConjClasses f ^ n :=
  funext <| ConjClasses.forall_isConj.2 fun _ => by simp

/-- The class function `n` is the constant function `n` on conjugacy classes. -/
@[simp]
theorem toConjClasses_natCast (n : ℕ) : toConjClasses (n : ClassFunction k G) = n :=
  funext <| ConjClasses.forall_isConj.2 fun _ => by simp

/-- The class function `n` is the constant function `n` on conjugacy classes, for an integer
`n`. -/
@[simp]
theorem toConjClasses_intCast {k : Type*} [Ring k] (n : ℤ) :
    toConjClasses (n : ClassFunction k G) = n :=
  funext <| ConjClasses.forall_isConj.2 fun _ => by simp

/-- The class function of a pointwise product of functions on conjugacy classes is the product of
the class functions. -/
@[simp]
theorem ofConjClasses_mul (f g : ConjClasses G → k) :
    ofConjClasses (f * g) = ofConjClasses f * ofConjClasses g :=
  Subtype.ext <| funext fun _ => by simp

/-- The class function of the constant function `1` on conjugacy classes is the unit. -/
@[simp]
theorem ofConjClasses_one : ofConjClasses (1 : ConjClasses G → k) = 1 :=
  Subtype.ext <| funext fun _ => by simp

/-- The class function of a pointwise power of a function on conjugacy classes is the power of
the class function. -/
@[simp]
theorem ofConjClasses_pow (f : ConjClasses G → k) (n : ℕ) :
    ofConjClasses (f ^ n) = ofConjClasses f ^ n :=
  Subtype.ext <| funext fun _ => by simp

/-- The class function of the constant function `n` on conjugacy classes is the class function
`n`. -/
@[simp]
theorem ofConjClasses_natCast (n : ℕ) : ofConjClasses (n : ConjClasses G → k) = n :=
  Subtype.ext <| funext fun _ => by simp

/-- The class function of the constant function `n` on conjugacy classes is the class function
`n`, for an integer `n`. -/
@[simp]
theorem ofConjClasses_intCast {k : Type*} [Ring k] (n : ℤ) :
    ofConjClasses (n : ConjClasses G → k) = n :=
  Subtype.ext <| funext fun _ => by simp

/-- The scalar `c` is the constant class function `c`. -/
@[simp]
theorem algebraMap_apply {k : Type*} [CommSemiring k] (c : k) (x : G) :
    (algebraMap k (ClassFunction k G) c).val x = c := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- The class function of the trivial representation on `k` is the unit class function `1`. -/
@[simp]
theorem ofCharacter_trivial {k : Type*} [Field k] :
    ofCharacter (Representation.trivial k G k) = 1 :=
  Subtype.ext <| funext fun x => by simp

/-- The class function of the tensor unit of `FDRep k G` is the unit class function `1`. -/
@[simp]
theorem ofFDRep_tensorUnit {k : Type*} [Field k] : ofFDRep (𝟙_ (FDRep k G)) = 1 :=
  Subtype.ext <| funext fun x => by simp

end TauCeti.ClassFunction

open CategoryTheory MonoidalCategory TauCeti

/-- **The class function of a tensor product is the product of the class functions**: the
character of `ρ ⊗ σ` is the product of the characters of the finite-dimensional representations `ρ`
and `σ`. -/
@[simp]
theorem Representation.ofCharacter_tprod {k G V W : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    ClassFunction.ofCharacter (ρ.tprod σ) =
      ClassFunction.ofCharacter ρ * ClassFunction.ofCharacter σ :=
  Subtype.ext <| funext fun x => by simp

/-- **The class function of a tensor product in `FDRep` is the product of the class functions**:
the character of `V ⊗ W` is the product of the characters of `V` and `W`. -/
@[simp]
theorem FDRep.ofFDRep_tensor {k G : Type*} [Field k] [Group G] (V W : FDRep k G) :
    ClassFunction.ofFDRep (V ⊗ W) = ClassFunction.ofFDRep V * ClassFunction.ofFDRep W :=
  Subtype.ext <| funext fun x => by simp
