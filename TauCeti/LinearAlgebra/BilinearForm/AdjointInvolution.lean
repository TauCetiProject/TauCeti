/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The adjoint involution of a nondegenerate bilinear form

Let `B` be a nondegenerate bilinear form on a finite-dimensional vector space `V` over a field
`K`. Every endomorphism `f` of `V` has a left adjoint `f†`
(`LinearMap.BilinForm.leftAdjointOfNondegenerate`), characterized by `B (f† x) y = B x (f y)`.
This file shows that `f ↦ f†` is an anti-homomorphism of `K`-algebras (it preserves `0`, `1`,
sums, differences, negatives and scalar multiples, and reverses products), and that when `B` is
symmetric or alternating it is involutive and is also the right adjoint:
`B (f x) y = B x (f† y)`. It is then the *adjoint involution* of `B` on `Module.End K V`, the
involution of the first kind attached to `B` (Knus–Merkurjev–Rost–Tignol, §2.A).

The adjoint involution preserves the centralizer of any set of endomorphisms that is closed
under adjoints (`LinearMap.BilinForm.leftAdjointOfNondegenerate_mem_centralizer`). For a ring
acting on `V` with an involution adjoint to `B`, as in a PEL datum, this makes the algebra of
equivariant endomorphisms an algebra with involution.

## Main results

* `LinearMap.BilinForm.leftAdjointOfNondegenerate_mul`: `(f * g)† = g† * f†`.
* `LinearMap.BilinForm.isAdjointPair_self_leftAdjointOfNondegenerate`: for a symmetric or
  alternating form, `B (f x) y = B x (f† y)`.
* `LinearMap.BilinForm.leftAdjointOfNondegenerate_leftAdjointOfNondegenerate`: for a symmetric or
  alternating form, `f†† = f`.
* `LinearMap.BilinForm.commute_leftAdjointOfNondegenerate`: if `a'` is a right adjoint of `a` and
  `f` commutes with `a'`, then `f†` commutes with `a`.

## References

* M.-A. Knus, A. Merkurjev, M. Rost, J.-P. Tignol, *The Book of Involutions*, AMS Colloquium
  Publications 44 (1998), §2.A.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : BilinForm K V} (hB : B.Nondegenerate)

/-! ### The left adjoint is an algebra anti-homomorphism -/

/-- The left adjoint of the identity is the identity. -/
@[simp]
theorem leftAdjointOfNondegenerate_one : B.leftAdjointOfNondegenerate hB 1 = 1 :=
  ((isAdjointPair_iff_eq_of_nondegenerate B hB 1 1).mp isAdjointPair_one).symm

/-- The left adjoint reverses products: `(f * g)† = g† * f†`. -/
@[simp]
theorem leftAdjointOfNondegenerate_mul (f g : Module.End K V) :
    B.leftAdjointOfNondegenerate hB (f * g) =
      B.leftAdjointOfNondegenerate hB g * B.leftAdjointOfNondegenerate hB f :=
  ((isAdjointPair_iff_eq_of_nondegenerate B hB _ _).mp
    ((isAdjointPairLeftAdjointOfNondegenerate B hB g).mul
      (isAdjointPairLeftAdjointOfNondegenerate B hB f))).symm

/-- The left adjoint of zero is zero. -/
@[simp]
theorem leftAdjointOfNondegenerate_zero : B.leftAdjointOfNondegenerate hB 0 = 0 :=
  ((isAdjointPair_iff_eq_of_nondegenerate B hB 0 0).mp isAdjointPair_zero).symm

/-- The left adjoint is additive. -/
@[simp]
theorem leftAdjointOfNondegenerate_add (f g : Module.End K V) :
    B.leftAdjointOfNondegenerate hB (f + g) =
      B.leftAdjointOfNondegenerate hB f + B.leftAdjointOfNondegenerate hB g :=
  ((isAdjointPair_iff_eq_of_nondegenerate B hB _ _).mp
    ((isAdjointPairLeftAdjointOfNondegenerate B hB f).add
      (isAdjointPairLeftAdjointOfNondegenerate B hB g))).symm

/-- The left adjoint commutes with subtraction. -/
@[simp]
theorem leftAdjointOfNondegenerate_sub (f g : Module.End K V) :
    B.leftAdjointOfNondegenerate hB (f - g) =
      B.leftAdjointOfNondegenerate hB f - B.leftAdjointOfNondegenerate hB g :=
  ((isAdjointPair_iff_eq_of_nondegenerate B hB _ _).mp
    ((isAdjointPairLeftAdjointOfNondegenerate B hB f).sub
      (isAdjointPairLeftAdjointOfNondegenerate B hB g))).symm

/-- The left adjoint commutes with negation. -/
@[simp]
theorem leftAdjointOfNondegenerate_neg (f : Module.End K V) :
    B.leftAdjointOfNondegenerate hB (-f) = -B.leftAdjointOfNondegenerate hB f := by
  simpa using leftAdjointOfNondegenerate_sub hB 0 f

/-- The left adjoint is `K`-linear. -/
@[simp]
theorem leftAdjointOfNondegenerate_smul (c : K) (f : Module.End K V) :
    B.leftAdjointOfNondegenerate hB (c • f) = c • B.leftAdjointOfNondegenerate hB f :=
  ((isAdjointPair_iff_eq_of_nondegenerate B hB _ _).mp
    ((isAdjointPairLeftAdjointOfNondegenerate B hB f).smul c)).symm

/-- **Adjoints and commutation.** If `a'` is a right adjoint of `a` and `f` commutes with `a'`,
then the left adjoint of `f` commutes with `a`. -/
theorem commute_leftAdjointOfNondegenerate {f a a' : Module.End K V}
    (ha : IsAdjointPair B B a a') (hf : Commute f a') :
    Commute (B.leftAdjointOfNondegenerate hB f) a := by
  have h₁ : IsAdjointPair B B (B.leftAdjointOfNondegenerate hB f * a) (a' * f) :=
    (isAdjointPairLeftAdjointOfNondegenerate B hB f).mul ha
  have h₂ : IsAdjointPair B B (a * B.leftAdjointOfNondegenerate hB f) (a' * f) := by
    simpa only [hf.eq] using ha.mul (isAdjointPairLeftAdjointOfNondegenerate B hB f)
  exact B.isAdjointPair_unique_of_nondegenerate hB _ _ _ h₁ h₂

/-- **The adjoint preserves centralizers of adjoint-closed sets.** If every element of `S` has a
right adjoint in `S`, then the left adjoint of an element of the centralizer of `S` lies in the
centralizer of `S`. -/
theorem leftAdjointOfNondegenerate_mem_centralizer {S : Set (Module.End K V)}
    (hS : ∀ a ∈ S, ∃ a' ∈ S, IsAdjointPair B B a a') {f : Module.End K V}
    (hf : f ∈ Subalgebra.centralizer K S) :
    B.leftAdjointOfNondegenerate hB f ∈ Subalgebra.centralizer K S := by
  rw [Subalgebra.mem_centralizer_iff] at hf ⊢
  intro a ha
  obtain ⟨a', ha', haa'⟩ := hS a ha
  exact (commute_leftAdjointOfNondegenerate hB haa' (hf a' ha').symm).eq.symm

/-! ### Symmetric and alternating forms -/

variable (hB' : B.IsSymm ∨ B.IsAlt)
include hB'

/-- For a symmetric or alternating form the left adjoint is also a right adjoint:
`B (f x) y = B x (f† y)`. -/
theorem isAdjointPair_self_leftAdjointOfNondegenerate (f : Module.End K V) :
    IsAdjointPair B B f (B.leftAdjointOfNondegenerate hB f) := fun x y ↦ by
  have h := isAdjointPairLeftAdjointOfNondegenerate B hB f y x
  rcases hB' with hs | ha
  · rw [hs.eq, ← h, hs.eq]
  · rw [← ha.neg_eq, ← h, ha.neg_eq]

/-- For a symmetric or alternating form, taking the adjoint is an involution: `f†† = f`. -/
@[simp]
theorem leftAdjointOfNondegenerate_leftAdjointOfNondegenerate (f : Module.End K V) :
    B.leftAdjointOfNondegenerate hB (B.leftAdjointOfNondegenerate hB f) = f :=
  ((isAdjointPair_iff_eq_of_nondegenerate B hB _ _).mp
    (isAdjointPair_self_leftAdjointOfNondegenerate hB hB' f)).symm

end LinearMap.BilinForm
