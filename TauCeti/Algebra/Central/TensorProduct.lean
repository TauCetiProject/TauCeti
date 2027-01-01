/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.TensorProduct
-- Non-public: none of these appears in the type of an exported declaration. The centralizer
-- subalgebra is used only inside the proof of `forall_commute_tmul_one_iff`, and freeness of a
-- vector space only inside the proof of the instance over a field.
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The tensor product of two central algebras is central

Mathlib's `Mathlib/Algebra/Central/TensorProduct.lean` has the two *converse* statements
(`Algebra.IsCentral.left_of_tensor` and `Algebra.IsCentral.right_of_tensor`, with their field
versions), but not the forward one. This file supplies it, together with the elementwise
centralizer computation it rests on.

## Main results

* `Algebra.TensorProduct.tmul_mem_center`: a pure tensor of central elements is central in
  `A ⊗[R] B`, over `R`.
* `Algebra.TensorProduct.tmul_mem_center_baseChange`: `l ⊗ₜ a` is central in `L ⊗[K] A`, over `L`,
  when `a` is central in `A`.
* `Algebra.TensorProduct.forall_commute_tmul_one_iff`: for `A` central over `K` and `B` free, the
  centralizer of `A ⊗ 1` in `A ⊗[K] B` is exactly `1 ⊗ B`. This is Mathlib's
  `Subalgebra.centralizer_coe_range_includeLeft_eq_center_tensorProduct` specialized to
  `Z(A) = K` and phrased elementwise.
* `Algebra.IsCentral.tensorProduct`: over a commutative semiring `K`, `A ⊗[K] B` is central when
  both factors are, `B` is free and `algebraMap K A` is injective.
* `Algebra.IsCentral.tensorProduct_of_field`: the instance over a field, with no further
  hypotheses.

The companion simplicity statement, `IsSimpleRing.tensorProduct`, is in
`TauCeti/Algebra/CentralSimple/TensorProduct.lean`; together the two say that central simple
`K`-algebras are closed under `⊗[K]`. That closure is what lets the tensor product descend to a
multiplication on Brauer classes. Note that the centrality proved here is centrality over the base
`K`: for a scalar extension `L ⊗[K] A` along a field extension `L / K` the statement wanted is
centrality over `L`, which is a different statement, proved as
`Algebra.IsCentral.baseChange` in `TauCeti/Algebra/Central/BaseChange.lean`.

## References

See R. S. Pierce, *Associative Algebras*, GTM 88, Chapter 12, and P. Gille, T. Szamuely, *Central
Simple Algebras and Galois Cohomology*, Chapter 2.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {K A B : Type*} [CommSemiring K] [Semiring A] [Semiring B] [Algebra K A] [Algebra K B]

/-- A pure tensor of central elements is central in the tensor product algebra. -/
theorem tmul_mem_center {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] {a : A} {b : B}
    (ha : a ∈ Subalgebra.center R A) (hb : b ∈ Subalgebra.center R B) :
    a ⊗ₜ[R] b ∈ Subalgebra.center R (A ⊗[R] B) := by
  have hl := includeLeft_map_center_le R A B ⟨a, ha, rfl⟩
  have hr := includeRight_map_center_le R A B ⟨b, hb, rfl⟩
  simpa only [AlgHom.coe_toRingHom, includeLeft_apply, includeRight_apply, tmul_mul_tmul,
    mul_one, one_mul] using (Subalgebra.center R (A ⊗[R] B)).mul_mem hl hr

/-- A pure tensor `l ⊗ₜ a` with `a` central in `A` is central in the scalar extension `L ⊗[K] A`,
as an algebra over `L`. Compare `Algebra.TensorProduct.tmul_mem_center`, for the centre over `K`. -/
theorem tmul_mem_center_baseChange {K L A : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
    [Semiring A] [Algebra K A] (l : L) {a : A} (ha : a ∈ Subalgebra.center K A) :
    l ⊗ₜ[K] a ∈ Subalgebra.center L (L ⊗[K] A) :=
  Subalgebra.mem_center_iff.2 <| Subalgebra.mem_center_iff.1 <|
    tmul_mem_center (Subalgebra.mem_center_iff.2 (mul_comm · l)) ha

/-- **The centralizer of `A ⊗ 1` in `A ⊗[K] B` is `1 ⊗ B`**, for `A` a central `K`-algebra and `B`
free: an element of `A ⊗[K] B` commutes with every `a ⊗ₜ 1` exactly when it is of the form
`1 ⊗ₜ b`.

This is Mathlib's `Subalgebra.centralizer_coe_range_includeLeft_eq_center_tensorProduct`, which
computes that centralizer as `Z(A) ⊗ B`, specialized to `Z(A) = K` and repackaged as a statement
about elements. Centrality of `A` is what shrinks the centralizer to `1 ⊗ B`; without it `Z(A) ⊗ B`
can be strictly larger. -/
theorem forall_commute_tmul_one_iff [Module.Free K B] [Algebra.IsCentral K A] {x : A ⊗[K] B} :
    (∀ a : A, Commute (a ⊗ₜ[K] (1 : B)) x) ↔ ∃ b : B, x = 1 ⊗ₜ[K] b := by
  refine ⟨fun h => ?_, ?_⟩
  · have hx : x ∈ Subalgebra.centralizer K
        ((includeLeft : A →ₐ[K] A ⊗[K] B).range : Set (A ⊗[K] B)) := by
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ ⟨a, rfl⟩
      simpa using (h a).eq
    rw [Subalgebra.centralizer_coe_range_includeLeft_eq_center_tensorProduct,
      Algebra.IsCentral.center_eq_bot] at hx
    obtain ⟨y, rfl⟩ := hx
    clear h
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨k, hk⟩ := Algebra.mem_bot.mp a.property
      exact ⟨k • b, by
        simp [← hk, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
    | add y z hy hz =>
      obtain ⟨b, hb⟩ := hy
      obtain ⟨c, hc⟩ := hz
      exact ⟨b + c, by rw [map_add, hb, hc, TensorProduct.tmul_add]⟩
  · rintro ⟨b, rfl⟩ a
    simp [Commute, SemiconjBy, tmul_mul_tmul]

end Algebra.TensorProduct

namespace Algebra.IsCentral

variable (K A B : Type*)

/-- **The tensor product of two central `K`-algebras is central**, over a commutative semiring `K`,
for `B` free over `K` and `algebraMap K A` injective. Mathlib has the two converses
(`Algebra.IsCentral.left_of_tensor` and `Algebra.IsCentral.right_of_tensor`); this is the forward
implication. -/
theorem tensorProduct [CommSemiring K] [Semiring A] [Semiring B] [Algebra K A] [Algebra K B]
    [Module.Free K B] (inj : Function.Injective (algebraMap K A)) [IsCentral K A]
    [IsCentral K B] : IsCentral K (A ⊗[K] B) where
  out x hx := by
    rw [Subalgebra.mem_center_iff] at hx
    obtain ⟨b, rfl⟩ := Algebra.TensorProduct.forall_commute_tmul_one_iff.mp fun a => hx _
    obtain ⟨k, rfl⟩ := (mem_center_iff K).mp <| Subalgebra.mem_center_iff.mpr fun c =>
      Algebra.TensorProduct.includeRight_injective (A := A) inj <| by simpa using hx (1 ⊗ₜ c)
    exact Algebra.mem_bot.mpr
      ⟨k, by simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]⟩

/-- **The tensor product of two central algebras over a field `K` is central.** Mathlib has the two
converses (`Algebra.IsCentral.left_of_tensor_of_field` and
`Algebra.IsCentral.right_of_tensor_of_field`); this is the forward implication. -/
instance tensorProduct_of_field [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    [IsCentral K A] [IsCentral K B] : IsCentral K (A ⊗[K] B) := by
  rcases subsingleton_or_nontrivial A with _ | _
  -- If `A` is trivial then so is `A ⊗[K] B`, and every element of a trivial algebra is in `⊥`.
  · have : Subsingleton (A ⊗[K] B) :=
      subsingleton_of_zero_eq_one <| by
        rw [Algebra.TensorProduct.one_def, Subsingleton.elim (1 : A) 0, TensorProduct.zero_tmul]
    exact ⟨fun _ _ => Algebra.mem_bot.mpr ⟨0, Subsingleton.elim _ _⟩⟩
  · exact tensorProduct K A B (FaithfulSMul.algebraMap_injective K A)

end Algebra.IsCentral
