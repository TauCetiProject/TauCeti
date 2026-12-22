/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.CharP.Frobenius.Range

/-!
# Frobenius on tensor products

The tensor product of Frobenius endomorphisms agrees with Frobenius on the tensor product over a
finite field (`TauCeti.tensorProductMap_frobeniusAlgHom_pow`); this identity makes Frobenius
commute with bialgebra comultiplication, allowing the algebra endomorphism to be promoted to a
bialgebra endomorphism. Over an arbitrary commutative semiring `k`, surjectivity of Frobenius
transfers from two `k`-algebras to their tensor product
(`TauCeti.frobenius_surjective_tensorProduct`), which feeds Witt-vector base change. Over a
perfect commutative semiring, the `p ^ n`-th power of a tensor lies in the image of the tensor
product of the subalgebras of `p ^ n`-th powers
(`TauCeti.pow_mem_range_map_iterateFrobeniusRange`), which makes the subalgebra of `p ^ n`-th
powers of a bialgebra stable under comultiplication.

## References

* Mathlib's `FiniteField.frobeniusAlgHom`, the finite-field Frobenius algebra endomorphism.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

variable (K : Type u) (S : Type v) (T : Type w)
  [Field K] [Fintype K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]

/-- The tensor product of the `n`th Frobenius iterates is the `n`th Frobenius iterate of the
tensor product over the finite field `K`. -/
@[simp]
theorem tensorProductMap_frobeniusAlgHom_pow (n : ℕ) :
    Algebra.TensorProduct.map (FiniteField.frobeniusAlgHom K S ^ n)
        (FiniteField.frobeniusAlgHom K T ^ n) =
      FiniteField.frobeniusAlgHom K (S ⊗[K] T) ^ n :=
  Algebra.TensorProduct.ext' fun _ _ => by
    simp [FiniteField.coe_frobeniusAlgHom, pow_iterate, Algebra.TensorProduct.tmul_pow]

/-- If Frobenius is surjective on two `k`-algebras `R` and `B`, then it is surjective on their
tensor product `R ⊗[k] B`. -/
theorem frobenius_surjective_tensorProduct {k R B : Type*} [CommSemiring k] [CommSemiring R]
    [CommSemiring B] [Algebra k R] [Algebra k B] {p : ℕ} [ExpChar R p] [ExpChar B p]
    [ExpChar (R ⊗[k] B) p] (hfrobR : Function.Surjective (frobenius R p))
    (hfrobB : Function.Surjective (frobenius B p)) :
    Function.Surjective (frobenius (R ⊗[k] B) p) := fun x ↦
  x.inductionOn
    (fun r b ↦ by
      obtain ⟨r', hr'⟩ := hfrobR r
      obtain ⟨b', hb'⟩ := hfrobB b
      exact ⟨r' ⊗ₜ[k] b', by simp [← hr', ← hb', frobenius_def, Algebra.TensorProduct.tmul_pow]⟩)
    (fun _ _ ⟨x', hx'⟩ ⟨y', hy'⟩ ↦ ⟨x' + y', by rw [map_add, hx', hy']⟩)

/-- The `p ^ n`-th power of a tensor lies in the image of the tensor product of the subalgebras
of `p ^ n`-th powers. For a bialgebra this makes the subalgebra of `p ^ n`-th powers stable under
comultiplication. -/
theorem pow_mem_range_map_iterateFrobeniusRange {k A B : Type*} [CommSemiring k] [CommSemiring A]
    [CommSemiring B] [Algebra k A] [Algebra k B] {p n : ℕ} [ExpChar k p] [PerfectRing k p]
    [ExpChar A p] [ExpChar B p] [ExpChar (A ⊗[k] B) p] (t : A ⊗[k] B) :
    t ^ p ^ n ∈ LinearMap.range (TensorProduct.map
      (Subalgebra.toSubmodule (iterateFrobeniusRange k A p n)).subtype
      (Subalgebra.toSubmodule (iterateFrobeniusRange k B p n)).subtype) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_pow]
    exact ⟨⟨a ^ p ^ n, pow_mem_iterateFrobeniusRange k n a⟩ ⊗ₜ[k]
      ⟨b ^ p ^ n, pow_mem_iterateFrobeniusRange k n b⟩, rfl⟩
  | add s t hs ht =>
    rw [add_pow_expChar_pow]
    exact add_mem hs ht

end TauCeti
