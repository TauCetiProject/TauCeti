/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Bi-invariant elements of a bialgebra

Let `C` be a bialgebra over a commutative semiring `R` and let `f : C → D` be a homomorphism of
algebras. The elements `c` of `C` with `(id ⊗ f)(Δ c) = c ⊗ 1` form a subalgebra
`f.rightInvariants`, and those with `(f ⊗ id)(Δ c) = 1 ⊗ c` form a subalgebra `f.leftInvariants`.
Their intersection is `f.biInvariants`. If `C` is the coordinate ring of an affine group `G` and `f`
is the pullback of functions along a homomorphism `K → G`, then these are the functions that are
invariant under the right translations, the left translations, and both translations by `K`.

## Main declarations

* `AlgHom.rightInvariants`, `AlgHom.leftInvariants` and `AlgHom.biInvariants`: the subalgebras of
  the right invariant, the left invariant and the bi-invariant elements.
* `BialgHom.map_mem_rightInvariants`, `BialgHom.map_mem_leftInvariants` and
  `BialgHom.map_mem_biInvariants`: a homomorphism of bialgebras `u` takes the invariant elements
  along `f ∘ u` to those along `f`.
* `AlgHom.convMul_apply_of_mem_rightInvariants`, `AlgHom.convMul_apply_of_mem_leftInvariants` and
  `AlgHom.convMul_convMul_apply_of_mem_biInvariants`: at points, `c (g * b) = c g`,
  `c (a * g) = c g` and `c (a * g * b) = c g` for `a` and `b` in the image of `K`.
* `AlgHom.mem_rightInvariants_iff_convMul_includeLeft_includeRight` and
  `AlgHom.mem_leftInvariants_iff_convMul_includeLeft_includeRight`: right and left invariance can be
  checked at one pair of points, with values in `C ⊗[R] D` and in `D ⊗[R] C`.
-/

public section

open Coalgebra TensorProduct WithConv

namespace AlgHom

variable {R C D : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C] [Semiring D] [Algebra R D]

/-- The elements `c` of a bialgebra with `(id ⊗ f)(Δ c) = c ⊗ 1`, for a homomorphism of algebras
`f`. For the pullback of functions along a homomorphism of groups `K → G`, these are the functions
on `G` that are invariant under right translation by `K`. -/
def rightInvariants (f : C →ₐ[R] D) : Subalgebra R C :=
  equalizer ((Algebra.TensorProduct.map (AlgHom.id R C) f).comp (Bialgebra.comulAlgHom R C))
    Algebra.TensorProduct.includeLeft

/-- The elements `c` of a bialgebra with `(f ⊗ id)(Δ c) = 1 ⊗ c`, for a homomorphism of algebras
`f`. For the pullback of functions along a homomorphism of groups `K → G`, these are the functions
on `G` that are invariant under left translation by `K`. -/
noncomputable def leftInvariants (f : C →ₐ[R] D) : Subalgebra R C :=
  equalizer f.translatedAlgHom Algebra.TensorProduct.includeRight

/-- The elements `c` of a bialgebra with `(id ⊗ f)(Δ c) = c ⊗ 1` and `(f ⊗ id)(Δ c) = 1 ⊗ c`, for a
homomorphism of algebras `f`. For the pullback of functions along a homomorphism of groups `K → G`,
these are the functions on `G` that are invariant under left and right translation by `K`. -/
noncomputable def biInvariants (f : C →ₐ[R] D) : Subalgebra R C :=
  f.rightInvariants ⊓ f.leftInvariants

/-- The bi-invariant elements are the elements that are right invariant and left invariant. -/
theorem biInvariants_eq_inf (f : C →ₐ[R] D) :
    f.biInvariants = f.rightInvariants ⊓ f.leftInvariants :=
  (rfl)

variable {f : C →ₐ[R] D} {c : C}

/-- An element `c` is right invariant exactly when `(id ⊗ f)(Δ c) = c ⊗ 1`. -/
@[simp]
theorem mem_rightInvariants :
    c ∈ f.rightInvariants ↔ f.toLinearMap.lTensor C (comul (R := R) c) = c ⊗ₜ[R] 1 := by
  rw [rightInvariants, mem_equalizer, comp_apply, Bialgebra.comulAlgHom_apply,
    lTensor_toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply]

/-- An element `c` is left invariant exactly when `(f ⊗ id)(Δ c) = 1 ⊗ c`. -/
@[simp]
theorem mem_leftInvariants :
    c ∈ f.leftInvariants ↔ f.toLinearMap.rTensor C (comul (R := R) c) = 1 ⊗ₜ[R] c := by
  rw [leftInvariants, mem_equalizer, translatedAlgHom_apply, rTensor_toLinearMap_apply,
    Algebra.TensorProduct.includeRight_apply]

/-- An element `c` is bi-invariant exactly when `(id ⊗ f)(Δ c) = c ⊗ 1` and
`(f ⊗ id)(Δ c) = 1 ⊗ c`. -/
@[simp]
theorem mem_biInvariants :
    c ∈ f.biInvariants ↔ f.toLinearMap.lTensor C (comul (R := R) c) = c ⊗ₜ[R] 1 ∧
      f.toLinearMap.rTensor C (comul (R := R) c) = 1 ⊗ₜ[R] c := by
  rw [biInvariants_eq_inf, Algebra.mem_inf, mem_rightInvariants, mem_leftInvariants]

/-- An element that is right invariant along `f` is right invariant along `g ∘ f`. -/
theorem rightInvariants_le_comp {E : Type*} [Semiring E] [Algebra R E] (g : D →ₐ[R] E)
    (f : C →ₐ[R] D) : f.rightInvariants ≤ (g.comp f).rightInvariants := fun c hc ↦ by
  rw [mem_rightInvariants] at hc ⊢
  rw [comp_toLinearMap, LinearMap.lTensor_comp_apply, hc, LinearMap.lTensor_tmul,
    toLinearMap_apply, map_one]

/-- An element that is left invariant along `f` is left invariant along `g ∘ f`. -/
theorem leftInvariants_le_comp {E : Type*} [Semiring E] [Algebra R E] (g : D →ₐ[R] E)
    (f : C →ₐ[R] D) : f.leftInvariants ≤ (g.comp f).leftInvariants := fun c hc ↦ by
  rw [mem_leftInvariants] at hc ⊢
  rw [comp_toLinearMap, LinearMap.rTensor_comp_apply, hc, LinearMap.rTensor_tmul,
    toLinearMap_apply, map_one]

/-- An element that is bi-invariant along `f` is bi-invariant along `g ∘ f`. -/
theorem biInvariants_le_comp {E : Type*} [Semiring E] [Algebra R E] (g : D →ₐ[R] E)
    (f : C →ₐ[R] D) : f.biInvariants ≤ (g.comp f).biInvariants := by
  rw [biInvariants_eq_inf, biInvariants_eq_inf]
  exact inf_le_inf (rightInvariants_le_comp g f) (leftInvariants_le_comp g f)

section Points

variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- A right invariant element has the same value at `g * b` and at `g`, for a point `g` of the group
and the image `b ∘ f` of a point `b` of `D`, with values in a commutative algebra. -/
theorem convMul_apply_of_mem_rightInvariants (hc : c ∈ f.rightInvariants) (g : C →ₐ[R] A)
    (b : D →ₐ[R] A) : (toConv g * toConv (b.comp f)).ofConv c = g c := by
  rw [convMul_toConv_comp_apply, mem_rightInvariants.mp hc, Algebra.TensorProduct.lift_tmul,
    map_one, mul_one]

/-- A left invariant element has the same value at `a * g` and at `g`, for a point `g` of the group
and the image `a ∘ f` of a point `a` of `D`, with values in a commutative algebra. -/
theorem convMul_apply_of_mem_leftInvariants (hc : c ∈ f.leftInvariants) (a : D →ₐ[R] A)
    (g : C →ₐ[R] A) : (toConv (a.comp f) * toConv g).ofConv c = g c := by
  rw [toConv_comp_convMul_apply, mem_leftInvariants.mp hc, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul]

/-- **Bi-invariance at points.** For a bi-invariant element `c`, a point `g` of the group and the
images `a ∘ f` and `b ∘ f` of points `a` and `b` of `D`, all with values in a commutative algebra
`A`, the values of `c` at `a * g * b` and at `g` are equal. -/
theorem convMul_convMul_apply_of_mem_biInvariants (hc : c ∈ f.biInvariants) (a b : D →ₐ[R] A)
    (g : C →ₐ[R] A) :
    (toConv (a.comp f) * toConv g * toConv (b.comp f)).ofConv c = g c := by
  rw [biInvariants_eq_inf, Algebra.mem_inf] at hc
  exact (convMul_apply_of_mem_rightInvariants hc.1 (toConv (a.comp f) * toConv g).ofConv b).trans
    (convMul_apply_of_mem_leftInvariants hc.2 a g)

/-- **Right invariance at the universal points.** An element `c` is right invariant along `f`
exactly when it has the same value at `g * b` and at `g`, for the points `g = includeLeft` and
`b = includeRight ∘ f` with values in `C ⊗[R] D`. -/
theorem mem_rightInvariants_iff_convMul_includeLeft_includeRight {R C D : Type*} [CommSemiring R]
    [CommSemiring C] [Bialgebra R C] [CommSemiring D] [Algebra R D] {f : C →ₐ[R] D} {c : C} :
    c ∈ f.rightInvariants ↔ (toConv (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] D) *
      toConv (Algebra.TensorProduct.includeRight.comp f)).ofConv c = c ⊗ₜ[R] 1 := by
  rw [convMul_toConv_comp_apply, Algebra.TensorProduct.lift_includeLeft_includeRight, id_apply,
    ← mem_rightInvariants]

/-- **Left invariance at the universal points.** An element `c` is left invariant along `f` exactly
when it has the same value at `a * g` and at `g`, for the points `a = includeLeft ∘ f` and
`g = includeRight` with values in `D ⊗[R] C`. -/
theorem mem_leftInvariants_iff_convMul_includeLeft_includeRight {R C D : Type*} [CommSemiring R]
    [CommSemiring C] [Bialgebra R C] [CommSemiring D] [Algebra R D] {f : C →ₐ[R] D} {c : C} :
    c ∈ f.leftInvariants ↔ (toConv (Algebra.TensorProduct.includeLeft.comp f) *
      toConv (Algebra.TensorProduct.includeRight : C →ₐ[R] D ⊗[R] C)).ofConv c = 1 ⊗ₜ[R] c := by
  rw [toConv_comp_convMul_apply, Algebra.TensorProduct.lift_includeLeft_includeRight, id_apply,
    ← mem_leftInvariants]

end Points

end AlgHom

namespace BialgHom

variable {R B C D : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B] [Semiring C]
  [Bialgebra R C] [Semiring D] [Algebra R D]

/-- A homomorphism of bialgebras `u` takes the elements that are right invariant along `f ∘ u` to
elements that are right invariant along `f`. -/
theorem map_mem_rightInvariants (u : B →ₐc[R] C) {f : C →ₐ[R] D} {b : B}
    (hb : b ∈ (f.comp (u : B →ₐ[R] C)).rightInvariants) : u b ∈ f.rightInvariants := by
  rw [AlgHom.mem_rightInvariants] at hb ⊢
  rw [AlgHom.comp_toLinearMap, AlgHom.toLinearMap_eq_coe (u : B →ₐ[R] C),
    BialgHom.toAlgHom_toLinearMap] at hb
  have h := congrArg ((u : B →ₗ[R] C).rTensor D) hb
  rw [LinearMap.rTensor_tmul, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    BialgHom.coe_toLinearMap] at h
  rw [← CoalgHomClass.map_comp_comul_apply u b, ← LinearMap.comp_apply, LinearMap.lTensor_comp_map]
  exact h

/-- A homomorphism of bialgebras `u` takes the elements that are left invariant along `f ∘ u` to
elements that are left invariant along `f`. -/
theorem map_mem_leftInvariants (u : B →ₐc[R] C) {f : C →ₐ[R] D} {b : B}
    (hb : b ∈ (f.comp (u : B →ₐ[R] C)).leftInvariants) : u b ∈ f.leftInvariants := by
  rw [AlgHom.mem_leftInvariants] at hb ⊢
  rw [AlgHom.comp_toLinearMap, AlgHom.toLinearMap_eq_coe (u : B →ₐ[R] C),
    BialgHom.toAlgHom_toLinearMap] at hb
  have h := congrArg ((u : B →ₗ[R] C).lTensor D) hb
  rw [LinearMap.lTensor_tmul, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    BialgHom.coe_toLinearMap] at h
  rw [← CoalgHomClass.map_comp_comul_apply u b, ← LinearMap.comp_apply, LinearMap.rTensor_comp_map]
  exact h

/-- A homomorphism of bialgebras `u` takes the elements that are bi-invariant along `f ∘ u` to
elements that are bi-invariant along `f`. -/
theorem map_mem_biInvariants (u : B →ₐc[R] C) {f : C →ₐ[R] D} {b : B}
    (hb : b ∈ (f.comp (u : B →ₐ[R] C)).biInvariants) : u b ∈ f.biInvariants := by
  rw [AlgHom.biInvariants_eq_inf, Algebra.mem_inf] at hb ⊢
  exact ⟨u.map_mem_rightInvariants hb.1, u.map_mem_leftInvariants hb.2⟩

end BialgHom
