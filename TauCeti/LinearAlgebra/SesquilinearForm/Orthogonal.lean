/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Orthogonal families and orthogonal complements

An indexed family `v` is orthogonal for a sesquilinear map `B` when `B (v i) (v j) = 0` for
`i ≠ j`. Rescaling each member of the family by a scalar keeps it orthogonal; in particular
rescaling the members of a basis by units, as in `Module.Basis.unitsSMul`, gives an orthogonal
basis. The Gram matrix of `B` in an orthogonal basis `b` is the diagonal matrix of the values
`B (b i) (b i)`.

The orthogonal complement `Submodule.orthogonalBilin B S` has a chirality: it consists of the
`y` with `B x y = 0` for all `x ∈ S`. For a reflexive form, such as a hermitian or an
alternating one, exchanging the two arguments of `B` does not change it.

## Main results

* `LinearMap.IsOrthoᵢ.smul`: rescaling the members of an orthogonal family keeps it orthogonal.
* `LinearMap.IsOrthoᵢ.unitsSMul`: rescaling an orthogonal basis by units keeps it orthogonal.
* `LinearMap.IsOrthoᵢ.toMatrix₂_eq_diagonal`: the Gram matrix in an orthogonal basis is diagonal.
* `LinearMap.IsRefl.orthogonalBilin_flip`: for a reflexive form `B`, the orthogonal complements
  for `B` and for `B.flip` agree.
-/

public section

open Module

namespace LinearMap.IsOrthoᵢ

variable {R R₁ M M₁ ι : Type*} [CommSemiring R] [CommSemiring R₁] [AddCommMonoid M₁]
  [Module R₁ M₁] [AddCommMonoid M] [Module R M] {I₁ I₁' : R₁ →+* R}
  {B : M₁ →ₛₗ[I₁] M₁ →ₛₗ[I₁'] M}

/-- Rescaling the members of an orthogonal family keeps it orthogonal. -/
theorem smul {v : ι → M₁} (hv : B.IsOrthoᵢ v) (c : ι → R₁) : B.IsOrthoᵢ fun i => c i • v i := by
  intro i j hij
  simp only [Function.onFun, map_smulₛₗ, LinearMap.smul_apply, LinearMap.isOrthoᵢ_def.1 hv i j hij,
    smul_zero]

/-- Rescaling the members of an orthogonal basis by units keeps it orthogonal. -/
theorem unitsSMul {b : Basis ι R₁ M₁} (hb : B.IsOrthoᵢ b) (c : ι → R₁ˣ) :
    B.IsOrthoᵢ (b.unitsSMul c) := by
  have h : ⇑(b.unitsSMul c) = fun i => (c i : R₁) • b i :=
    funext fun i => by rw [Basis.unitsSMul_apply, Units.smul_def]
  rw [h]
  exact hb.smul _

section toMatrix₂

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {σ₁ σ₂ : R →+* R} [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of a sesquilinear map in an orthogonal basis `b` is the diagonal matrix of the
values `B (b i) (b i)`. -/
theorem toMatrix₂_eq_diagonal {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] N} {b : Basis ι R M}
    (hb : B.IsOrthoᵢ b) : toMatrix₂ b b B = Matrix.diagonal fun i ↦ B (b i) (b i) := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hb hij]

end toMatrix₂

end LinearMap.IsOrthoᵢ

namespace LinearMap.IsRefl

variable {R R₁ M M₁ : Type*} [CommSemiring R] [CommSemiring R₁] [AddCommMonoid M₁]
  [Module R₁ M₁] [AddCommMonoid M] [Module R M] {I₁ I₂ : R₁ →+* R}
  {B : M₁ →ₛₗ[I₁] M₁ →ₛₗ[I₂] M}

/-- For a reflexive form `B`, the orthogonal complement of `S` does not depend on the argument of
`B` in which `S` is placed. -/
theorem orthogonalBilin_flip (hB : B.IsRefl) (S : Submodule R₁ M₁) :
    S.orthogonalBilin B.flip = S.orthogonalBilin B := by
  ext y
  simp only [Submodule.mem_orthogonalBilin, flip_apply]
  exact forall₂_congr fun x _ ↦ hB.eq_iff

end LinearMap.IsRefl
