/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.TensorProduct
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Bicharacters of bialgebras

Let `A` and `B` be bialgebras over a commutative semiring `k`. A bicharacter is a tensor
`θ : B ⊗[k] A` that is multiplicative and unital in each variable. When `A` and `B` are
commutative, `θ` is a function on `Spec B × Spec A`, and it is a bicharacter exactly when this
function is a pairing of monoid schemes with values in the multiplicative monoid of the affine
line. The definition and the results of this file do not need commutativity.

For `θ = Σ bᵢ ⊗ aᵢ` the legs in the triple tensor products are images of `θ` under Mathlib's
`Algebra.TensorProduct.map`, `includeLeft` and `includeRight`, as for `TauCeti.RMatrix`:

* `θ₁₃ = Σ (bᵢ ⊗ 1) ⊗ aᵢ` and `θ₂₃ = Σ (1 ⊗ bᵢ) ⊗ aᵢ` in `(B ⊗[k] B) ⊗[k] A`;
* `θ₁₂ = Σ bᵢ ⊗ (aᵢ ⊗ 1)` and `θ₁₃ = Σ bᵢ ⊗ (1 ⊗ aᵢ)` in `B ⊗[k] (A ⊗[k] A)`.

## Main definitions

* `TauCeti.IsBicharacter`: tensors that are multiplicative and unital in both variables.

## Main results

* `TauCeti.isBicharacter_one`: the trivial pairing.
* `TauCeti.isBicharacter_comm_iff`: exchange of the variables.
* `TauCeti.IsBicharacter.map`: images under bialgebra morphisms.

## References

* J. Lurie, *Elliptic Cohomology I: Spectral Abelian Varieties*, Section 3.8, for Cartier duality
  of bialgebras.
* J. S. Milne, *Algebraic Groups* (2017), Section 11.c, with Aside 11.17 for a base ring.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

namespace TauCeti

variable {k A B A' B' : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Semiring A']
  [Semiring B']

/-- Exchanging the factors turns the condition on the comultiplication of `A` into the condition on
the left factor. -/
private theorem comul_left_comm_iff [Bialgebra k A] [Algebra k B] {θ : B ⊗[k] A} :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k B)
          (Algebra.TensorProduct.comm k B A θ) =
        Algebra.TensorProduct.map (includeLeft : A →ₐ[k] A ⊗[k] A) (AlgHom.id k B)
            (Algebra.TensorProduct.comm k B A θ) *
          Algebra.TensorProduct.map (includeRight : A →ₐ[k] A ⊗[k] A) (AlgHom.id k B)
            (Algebra.TensorProduct.comm k B A θ) ↔
      Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k A) θ =
        Algebra.TensorProduct.map (AlgHom.id k B) (includeLeft : A →ₐ[k] A ⊗[k] A) θ *
          Algebra.TensorProduct.map (AlgHom.id k B) (includeRight : A →ₐ[k] A ⊗[k] A) θ := by
  rw [← Algebra.TensorProduct.comm_comp_map_apply, ← Algebra.TensorProduct.comm_comp_map_apply,
    ← Algebra.TensorProduct.comm_comp_map_apply, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

/-- Multiplicativity in the left variable passes to the image under a bialgebra morphism of the left
factor and an algebra morphism of the right factor. -/
private theorem comul_left_map [Algebra k A] [Algebra k A'] [Bialgebra k B] [Bialgebra k B']
    {θ : B ⊗[k] A}
    (h : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k A) θ =
      Algebra.TensorProduct.map (includeLeft : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) θ *
        Algebra.TensorProduct.map (includeRight : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) θ)
    (f : B →ₐc[k] B') (g : A →ₐ[k] A') :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B') (AlgHom.id k A')
        (Algebra.TensorProduct.map (f : B →ₐ[k] B') g θ) =
      Algebra.TensorProduct.map (includeLeft : B' →ₐ[k] B' ⊗[k] B') (AlgHom.id k A')
          (Algebra.TensorProduct.map (f : B →ₐ[k] B') g θ) *
        Algebra.TensorProduct.map (includeRight : B' →ₐ[k] B' ⊗[k] B') (AlgHom.id k A')
          (Algebra.TensorProduct.map (f : B →ₐ[k] B') g θ) := by
  -- `f ⊗ f` commutes with the comultiplication and with both inclusions of the factors.
  have hΔ := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_left
    g (BialgHom.map_comp_comulAlgHom f)) θ
  have hl := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_left
    g (Algebra.TensorProduct.map_comp_includeLeft (f : B →ₐ[k] B') (f : B →ₐ[k] B'))) θ
  have hr := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_left
    g (Algebra.TensorProduct.map_comp_includeRight (f : B →ₐ[k] B') (f : B →ₐ[k] B'))) θ
  simp only [AlgHom.comp_apply] at hΔ hl hr
  rw [hΔ, h, map_mul, hl, hr]

/-- Multiplicativity in the right variable passes to the image under an algebra morphism of the left
factor and a bialgebra morphism of the right factor: exchange the factors in `comul_left_map`. -/
private theorem comul_right_map [Bialgebra k A] [Bialgebra k A'] [Algebra k B] [Algebra k B']
    {θ : B ⊗[k] A}
    (h : Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k A) θ =
      Algebra.TensorProduct.map (AlgHom.id k B) (includeLeft : A →ₐ[k] A ⊗[k] A) θ *
        Algebra.TensorProduct.map (AlgHom.id k B) (includeRight : A →ₐ[k] A ⊗[k] A) θ)
    (f : B →ₐ[k] B') (g : A →ₐc[k] A') :
    Algebra.TensorProduct.map (AlgHom.id k B') (Bialgebra.comulAlgHom k A')
        (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) =
      Algebra.TensorProduct.map (AlgHom.id k B') (includeLeft : A' →ₐ[k] A' ⊗[k] A')
          (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) *
        Algebra.TensorProduct.map (AlgHom.id k B') (includeRight : A' →ₐ[k] A' ⊗[k] A')
          (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) := by
  have hθ := comul_left_map (comul_left_comm_iff.mpr h) g f
  rw [← Algebra.TensorProduct.comm_comp_map_apply f (g : A →ₐ[k] A') θ] at hθ
  exact comul_left_comm_iff.mp hθ

variable [Bialgebra k A] [Bialgebra k B]

/-- A tensor `θ : B ⊗[k] A` is a **bicharacter** if it is multiplicative and unital in each
variable: `(Δ ⊗ id) θ = θ₁₃ θ₂₃`, `(id ⊗ Δ) θ = θ₁₂ θ₁₃`, `(ε ⊗ id) θ = 1` and
`(id ⊗ ε) θ = 1`. When `A` and `B` are commutative, `θ` is a function on `Spec B × Spec A`, and
these equations say that it is a pairing of monoid schemes with values in the multiplicative
monoid of the affine line. -/
structure IsBicharacter (θ : B ⊗[k] A) : Prop where
  /-- `(Δ ⊗ id) θ = θ₁₃ θ₂₃` in `(B ⊗[k] B) ⊗[k] A`. -/
  comul_left :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k A) θ =
      Algebra.TensorProduct.map (includeLeft : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) θ *
        Algebra.TensorProduct.map (includeRight : B →ₐ[k] B ⊗[k] B) (AlgHom.id k A) θ
  /-- `(id ⊗ Δ) θ = θ₁₂ θ₁₃` in `B ⊗[k] (A ⊗[k] A)`. -/
  comul_right :
    Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k A) θ =
      Algebra.TensorProduct.map (AlgHom.id k B) (includeLeft : A →ₐ[k] A ⊗[k] A) θ *
        Algebra.TensorProduct.map (AlgHom.id k B) (includeRight : A →ₐ[k] A ⊗[k] A) θ
  /-- `(ε ⊗ id) θ = 1`. -/
  counit_left : Bialgebra.TensorProduct.projectRight (R := k) θ = 1
  /-- `(id ⊗ ε) θ = 1`. -/
  counit_right : Bialgebra.TensorProduct.projectLeft (R := k) θ = 1

/-- The unit of `B ⊗[k] A` is a bicharacter: the trivial pairing. -/
theorem isBicharacter_one : IsBicharacter (1 : B ⊗[k] A) where
  comul_left := by simp only [map_one, mul_one]
  comul_right := by simp only [map_one, mul_one]
  counit_left := map_one _
  counit_right := map_one _

/-- **The bicharacter condition is symmetric in the two variables.** Exchanging the factors of a
bicharacter gives a bicharacter. -/
theorem IsBicharacter.comm {θ : B ⊗[k] A} (h : IsBicharacter θ) :
    IsBicharacter (Algebra.TensorProduct.comm k B A θ) where
  comul_left := comul_left_comm_iff.mpr h.comul_right
  comul_right := by
    rw [← Algebra.TensorProduct.comm_comp_map_apply, h.comul_left, map_mul,
      Algebra.TensorProduct.comm_comp_map_apply, Algebra.TensorProduct.comm_comp_map_apply]
  counit_left := by rw [Bialgebra.TensorProduct.projectRight_comm_apply, h.counit_right]
  counit_right := by rw [Bialgebra.TensorProduct.projectLeft_comm_apply, h.counit_left]

/-- A tensor is a bicharacter if and only if the tensor with exchanged factors is one. -/
@[simp]
theorem isBicharacter_comm_iff {θ : B ⊗[k] A} :
    IsBicharacter (Algebra.TensorProduct.comm k B A θ) ↔ IsBicharacter θ := by
  refine ⟨fun h ↦ ?_, IsBicharacter.comm⟩
  have hθ := h.comm
  rwa [← Algebra.TensorProduct.comm_symm, AlgEquiv.symm_apply_apply] at hθ

variable [Bialgebra k A'] [Bialgebra k B']

/-- Bialgebra morphisms of the two factors send bicharacters to bicharacters. -/
theorem IsBicharacter.map {θ : B ⊗[k] A} (h : IsBicharacter θ) (f : B →ₐc[k] B')
    (g : A →ₐc[k] A') :
    IsBicharacter (Algebra.TensorProduct.map (f : B →ₐ[k] B') (g : A →ₐ[k] A') θ) where
  comul_left := comul_left_map h.comul_left f (g : A →ₐ[k] A')
  comul_right := comul_right_map h.comul_right (f : B →ₐ[k] B') g
  counit_left := by
    rw [Bialgebra.TensorProduct.projectRight_map_apply, h.counit_left, map_one]
  counit_right := by
    rw [Bialgebra.TensorProduct.projectLeft_map_apply, h.counit_right, map_one]

end TauCeti
