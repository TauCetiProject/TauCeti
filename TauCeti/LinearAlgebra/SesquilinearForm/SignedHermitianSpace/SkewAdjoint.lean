/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Determinant
import TauCeti.Algebra.Star.Basic

/-!
# The skew-adjoint endomorphisms of a signed hermitian space

Let `(V, h)` be a signed hermitian space over a commutative ring `E` with involution, and let `F`
be a ring whose image in `E` is fixed by the involution. The skew-adjoint endomorphisms `X` of
`V`, `h (X x) y = -h x (X y)`, form an `F`-subspace of `End_E V`
(`TauCeti.SignedHermitianSpace.skewAdjointSubmodule`): the Lie algebra of the unitary group of
`(V, h)`.

When the Gram matrix `G` of `h` in a basis is invertible, for instance over an artinian ring, and
`u` is a unit making `U = u • G` hermitian, the coordinates `X ↦ U [X]` identify the skew-adjoint
endomorphisms with the skew-hermitian matrices
(`TauCeti.SignedHermitianSpace.exists_skewAdjointSubmodule_equiv`). For a quadratic étale algebra
`E / F` and `V` of rank `n`, the skew-adjoint endomorphisms therefore have dimension `n ^ 2` over
`F` (`TauCeti.SignedHermitianSpace.finrank_skewAdjointSubmodule`).

## Main definitions

* `TauCeti.SignedHermitianSpace.skewAdjointSubmodule`: the skew-adjoint endomorphisms of a
  signed hermitian space, as an `F`-subspace.

## Main results

* `TauCeti.SignedHermitianSpace.exists_skewAdjointSubmodule_equiv`: hermitian coordinates
  identify the skew-adjoint endomorphisms with the skew-hermitian matrices.
* `TauCeti.SignedHermitianSpace.finrank_skewAdjointSubmodule`: the skew-adjoint endomorphisms
  have dimension `n ^ 2` over `F`.
-/

public section

open Module Matrix

namespace TauCeti.SignedHermitianSpace

section CommRing

variable {F E V : Type*} [CommRing F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] {ε : ℤˣ} (H : SignedHermitianSpace E V (starRingEnd E) ε)

variable (F) in
/-- The skew-adjoint endomorphisms `X` of a signed hermitian space `(V, h)` over `E`,
`h (X x) y = -h x (X y)`, as a subspace over a ring `F` whose image in `E` is fixed by the
involution. -/
def skewAdjointSubmodule : Submodule F (Module.End E V) where
  toAddSubmonoid := H.form.skewAdjointAddSubgroup.toAddSubmonoid
  smul_mem' r X hX := by
    rw [AddSubgroup.mem_carrier, LinearMap.mem_skewAdjointAddSubgroup_iff] at hX ⊢
    intro x y
    simp only [LinearMap.smul_apply, ← algebraMap_smul E r, LinearMap.map_smulₛₗ,
      starRingEnd_apply, star_algebraMap, hX, smul_neg, RingHom.id_apply]

@[simp]
theorem mem_skewAdjointSubmodule_iff {X : Module.End E V} :
    X ∈ H.skewAdjointSubmodule F ↔ X ∈ H.form.skewAdjointAddSubgroup :=
  Iff.rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In a basis, with `U = u • G` a hermitian rescaling of the Gram matrix by a unit `u`, an
endomorphism `X` is skew-adjoint exactly when `U [X]` is skew-hermitian. -/
private theorem mem_skewAdjointSubmodule_iff_mul_toMatrix_mem (b : Basis ι E V) {u : Eˣ}
    (hu : ((u : E) • LinearMap.toMatrix₂ b b H.form)ᴴ = (u : E) • LinearMap.toMatrix₂ b b H.form)
    (X : Module.End E V) :
    X ∈ H.skewAdjointSubmodule F ↔
      (u : E) • LinearMap.toMatrix₂ b b H.form * LinearMap.toMatrix b b X ∈
        skewAdjoint (Matrix ι ι E) := by
  -- the matrices `[X]ᴴ G` and `G [X]` of `h (X ·) ·` and `h · (X ·)`
  have h₁ := LinearMap.conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix H.form b b b b X 1
  have h₂ := LinearMap.conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix H.form b b b b 1 X
  simp only [LinearMap.toMatrix_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    one_apply_eq_self] at h₁ h₂
  -- `(u G [X])ᴴ = -(u G [X])` is `u • [X]ᴴ G = u • -(G [X])`, and `u` cancels
  have hcancel : (u : E) • LinearMap.toMatrix₂ b b H.form * LinearMap.toMatrix b b X ∈
      skewAdjoint (Matrix ι ι E) ↔ (LinearMap.toMatrix b b X)ᴴ * LinearMap.toMatrix₂ b b H.form =
        -(LinearMap.toMatrix₂ b b H.form * LinearMap.toMatrix b b X) := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_mul, hu]
    simp [← smul_neg, u.isUnit.smul_left_cancel]
  rw [hcancel, h₁, h₂, ← Matrix.ext_iff, mem_skewAdjointSubmodule_iff,
    LinearMap.mem_skewAdjointAddSubgroup_iff_basis b]
  simp

/-- **Hermitian coordinates on the skew-adjoint endomorphisms.** In a basis, with `U = u G` the
Gram matrix rescaled by a unit `u` to be hermitian, `X ↦ U [X]` is an `F`-linear equivalence from
the skew-adjoint endomorphisms onto the skew-hermitian matrices. The rescaling exists given a unit
`t` with `star t = -t`, and `U` is invertible over an artinian ring. -/
theorem exists_skewAdjointSubmodule_equiv [IsArtinianRing E] {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (b : Basis ι E V) :
    ∃ (u : Eˣ) (U : (Matrix ι ι E)ˣ)
      (e : H.skewAdjointSubmodule F ≃ₗ[F] skewAdjoint.submodule F (Matrix ι ι E)),
      (U : Matrix ι ι E) = (u : E) • LinearMap.toMatrix₂ b b H.form ∧
      (U : Matrix ι ι E)ᴴ = U ∧ ∀ X, (e X : Matrix ι ι E) = U * LinearMap.toMatrix b b X := by
  obtain ⟨u, hu⟩ := H.exists_unit_conjTranspose_smul_toMatrix₂ ht b
  have hUunit : IsUnit ((u : E) • LinearMap.toMatrix₂ b b H.form) := by
    simpa [Units.smul_def] using
      (isUnit_smul_iff u (LinearMap.toMatrix₂ b b H.form)).2 (H.isUnit_toMatrix₂ b)
  set U := hUunit.unit
  have hU : (U : Matrix ι ι E) = (u : E) • LinearMap.toMatrix₂ b b H.form := hUunit.unit_spec
  let Φ : Module.End E V ≃ₗ[F] Matrix ι ι E :=
    ((LinearMap.toMatrix b b).trans (U.mulLeftLinearEquiv E (Matrix ι ι E))).restrictScalars F
  have hΦ (X : Module.End E V) : Φ X = (U : Matrix ι ι E) * LinearMap.toMatrix b b X := by
    simp [Φ]
  have hmap : (H.skewAdjointSubmodule F).map (Φ : Module.End E V →ₗ[F] Matrix ι ι E) =
      skewAdjoint.submodule F (Matrix ι ι E) := by
    ext P
    rw [Submodule.mem_map_equiv, mem_skewAdjointSubmodule_iff_mul_toMatrix_mem H b hu, ← hU,
      ← hΦ, LinearEquiv.apply_symm_apply]
    -- membership in `skewAdjoint.submodule` is by definition membership in `skewAdjoint`
    exact Iff.rfl
  exact ⟨u, U, Φ.ofSubmodules _ _ hmap, hU, by rw [hU, hu], fun X ↦ Φ.ofSubmodules_apply hmap X⟩

end CommRing

section Field

variable {F E V : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Nontrivial E] [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Module.Free E V] [Module.Finite E V] [Invertible (2 : F)] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)

/-- The skew-adjoint endomorphisms of a signed hermitian space of rank `n` over a quadratic étale
algebra `E / F` form an `F`-vector space of dimension `n ^ 2`. -/
theorem finrank_skewAdjointSubmodule
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) : finrank F (H.skewAdjointSubmodule F) = finrank E V ^ 2 := by
  classical
  have := isArtinianRing_of_mem_skewAdjoint hfix ht
  obtain ⟨-, -, e, -⟩ :=
    H.exists_skewAdjointSubmodule_equiv (F := F) ht (Module.Free.chooseBasis E V)
  rw [e.finrank_eq, Matrix.finrank_skewAdjoint_submodule F E _ hfix ht,
    Module.finrank_eq_card_chooseBasisIndex]

end Field

end TauCeti.SignedHermitianSpace
