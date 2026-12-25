/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# Bi-invariant elements of a bialgebra

Let `C` be a bialgebra over a commutative semiring `R` and let `f : C → D` be a homomorphism of
algebras. The elements `c` of `C` with `(id ⊗ f)(Δ c) = c ⊗ 1` and `(f ⊗ id)(Δ c) = 1 ⊗ c` form a
subalgebra `f.biInvariants`. If `C` is the coordinate ring of an affine group and `f` is the
restriction of functions to a closed subgroup `K`, then these are the functions that are invariant
under the left and the right translations by `K`.

## Main declarations

* `AlgHom.biInvariants`: the subalgebra of the bi-invariant elements.
* `AlgHom.map_mem_biInvariants`: a homomorphism of bialgebras `u` takes the bi-invariant elements
  along `f ∘ u` to those along `f`.
* `AlgHom.convMul_convMul_apply_of_mem_biInvariants`: at points, `c (a * g * b) = c g` for `a` and
  `b` in the subgroup.
-/

public section

open Coalgebra TensorProduct WithConv

namespace AlgHom

variable {R B C D : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C]

section Semiring

variable [Semiring B] [Bialgebra R B] [Semiring D] [Algebra R D]

/-- The elements `c` of a bialgebra with `(id ⊗ f)(Δ c) = c ⊗ 1` and `(f ⊗ id)(Δ c) = 1 ⊗ c`, for a
homomorphism of algebras `f`. For the restriction of functions on a group to a closed subgroup,
these are the functions invariant under left and right translation by the subgroup. -/
def biInvariants (f : C →ₐ[R] D) : Subalgebra R C :=
  equalizer ((Algebra.TensorProduct.map (AlgHom.id R C) f).comp (Bialgebra.comulAlgHom R C))
      Algebra.TensorProduct.includeLeft ⊓
    equalizer ((Algebra.TensorProduct.map f (AlgHom.id R C)).comp (Bialgebra.comulAlgHom R C))
      Algebra.TensorProduct.includeRight

/-- An element `c` is bi-invariant exactly when `(id ⊗ f)(Δ c) = c ⊗ 1` and
`(f ⊗ id)(Δ c) = 1 ⊗ c`. -/
@[simp]
theorem mem_biInvariants {f : C →ₐ[R] D} {c : C} :
    c ∈ f.biInvariants ↔ f.toLinearMap.lTensor C (comul (R := R) c) = c ⊗ₜ[R] 1 ∧
      f.toLinearMap.rTensor C (comul (R := R) c) = 1 ⊗ₜ[R] c :=
  Iff.rfl

/-- A homomorphism of bialgebras `u` takes the elements that are bi-invariant along `f ∘ u` to
elements that are bi-invariant along `f`. -/
theorem map_mem_biInvariants (u : B →ₐc[R] C) {f : C →ₐ[R] D} {b : B}
    (hb : b ∈ (f.comp (u : B →ₐ[R] C)).biInvariants) : u b ∈ f.biInvariants := by
  rw [mem_biInvariants] at hb ⊢
  have hu : comul (R := R) (u b) = TensorProduct.map (u : B →ₗ[R] C) (u : B →ₗ[R] C) (comul b) :=
    (CoalgHomClass.map_comp_comul_apply u b).symm
  constructor
  · have h := congrArg ((u : B →ₗ[R] C).rTensor D) hb.1
    rw [LinearMap.rTensor_tmul, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor] at h
    rw [hu, ← LinearMap.comp_apply, LinearMap.lTensor_comp_map]
    exact h
  · have h := congrArg ((u : B →ₗ[R] C).lTensor D) hb.2
    rw [LinearMap.lTensor_tmul, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor] at h
    rw [hu, ← LinearMap.comp_apply, LinearMap.rTensor_comp_map]
    exact h

end Semiring

section Points

variable [Semiring D] [Algebra R D] {A : Type*} [CommSemiring A] [Algebra R A] {f : C →ₐ[R] D}
  {c : C}

/-- A bi-invariant element has the same value at `g * b` and at `g`, for a point `b` of the
subgroup and a point `g` of the group with values in a commutative algebra. -/
theorem convMul_apply_of_mem_biInvariants_right (hc : c ∈ f.biInvariants) (g : C →ₐ[R] A)
    (b : D →ₐ[R] A) : (toConv g * toConv (b.comp f)).ofConv c = g c := by
  have h : Algebra.TensorProduct.lift g (b.comp f) (fun _ _ ↦ .all _ _) =
      (Algebra.TensorProduct.lift g b fun _ _ ↦ .all _ _).comp
        (Algebra.TensorProduct.map (AlgHom.id R C) f) := by
    ext <;> simp
  refine (convMul_apply (toConv g) (toConv (b.comp f)) c).trans ?_
  refine (DFunLike.congr_fun h _).trans ?_
  refine (congrArg (Algebra.TensorProduct.lift g b fun _ _ ↦ .all _ _)
    (mem_biInvariants.mp hc).1).trans ?_
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]

/-- A bi-invariant element has the same value at `a * g` and at `g`, for a point `a` of the
subgroup and a point `g` of the group with values in a commutative algebra. -/
theorem convMul_apply_of_mem_biInvariants_left (hc : c ∈ f.biInvariants) (a : D →ₐ[R] A)
    (g : C →ₐ[R] A) : (toConv (a.comp f) * toConv g).ofConv c = g c := by
  have h : Algebra.TensorProduct.lift (a.comp f) g (fun _ _ ↦ .all _ _) =
      (Algebra.TensorProduct.lift a g fun _ _ ↦ .all _ _).comp
        (Algebra.TensorProduct.map f (AlgHom.id R C)) := by
    ext <;> simp
  refine (convMul_apply (toConv (a.comp f)) (toConv g) c).trans ?_
  refine (DFunLike.congr_fun h _).trans ?_
  refine (congrArg (Algebra.TensorProduct.lift a g fun _ _ ↦ .all _ _)
    (mem_biInvariants.mp hc).2).trans ?_
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- **Bi-invariance at points.** For a bi-invariant element `c`, points `a` and `b` of the subgroup
and a point `g` of the group, all with values in a commutative algebra `A`, the values of `c` at
`a * g * b` and at `g` are equal. -/
theorem convMul_convMul_apply_of_mem_biInvariants (hc : c ∈ f.biInvariants) (a b : D →ₐ[R] A)
    (g : C →ₐ[R] A) :
    (toConv (a.comp f) * toConv g * toConv (b.comp f)).ofConv c = g c :=
  (convMul_apply_of_mem_biInvariants_right hc (toConv (a.comp f) * toConv g).ofConv b).trans
    (convMul_apply_of_mem_biInvariants_left hc a g)

end Points

end AlgHom
