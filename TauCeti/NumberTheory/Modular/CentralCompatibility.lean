/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.NumberTheory.Modular.Representation
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.LinearAlgebra.End.Invariant
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Invariant subspaces with a prescribed central sign, in coordinates

Let `ρ` be a representation of `SL(2, ℤ)`, with `A = ρ S` and `B = ρ T`. If `F` is a vector-valued
modular form of weight `k` for `ρ`, then `-I` acts trivially on the upper half-plane and has
automorphy factor `(-1) ^ k`, so the values of `F` span an invariant subspace on which the central
matrix `A² = ρ (-I)` acts by `(-1) ^ k`. This file describes the subspaces with these two
properties by finitely many matrix equations. Let the columns of `J` be a basis of a subspace `U`,
that is, let `J` be injective with range `U`. Then `U` is invariant and `A²` acts on it by the
scalar `ε` exactly when

`A J = J A_U`, `B J = J B_U` and `A² J = ε J`

for some square matrices `A_U` and `B_U`. The matrices `A_U` and `B_U` are then the values at `S`
and `T` of a unique representation on `U`. They need not be assumed invertible, nor to satisfy the
relations of `SL(2, ℤ)`: both follow from the injectivity of `J`. Nothing is required of `ε`; for
weight `k` it is `(-1) ^ k`. The subspace `U` need not be the whole space, and `U = 0`, for which
`J` has no columns, is allowed with every `ε`.

## Main results

* `Representation.range_le_eigenspace_neg_one_iff`: `ρ (-1)` acts by `ε` on the range of `j`
  exactly when `(ρ S)² ∘ j = ε j`.
* `Representation.exists_comp_eq_comp_and_sq_comp_eq_smul_iff`,
  `MonoidHom.exists_mul_eq_mul_and_sq_mul_eq_smul_iff`: the three equations have a solution
  `(A_U, B_U)` exactly when the range of `J` is invariant with central scalar `ε`, for linear maps
  and for matrices.
* `Representation.existsUnique_isIntertwiningMap_of_comp_eq_comp`,
  `MonoidHom.existsUnique_mul_eq_mul_of_S_T`: the representation on `U` with values `A_U` at `S` and
  `B_U` at `T`.
* `Representation.IsIntertwiningMap.map_neg_one_eq_smul_one_iff`: `A² J = ε J` exactly when that
  representation sends `-1` to the scalar `ε`.
* `MonoidHom.mul_eq_mul_and_sq_mul_eq_smul_iff_of_mul_eq_mul`: an injective change of coordinates
  `P` replaces `J` by `P J` and keeps `A_U`, `B_U` and `ε`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  [arXiv:1310.4458](https://arxiv.org/abs/1310.4458), Definition 2.1, for the compatibility of the
  weight with the action of `-I`.
-/

public section

open Matrix ModularGroup
open scoped MatrixGroups

namespace Representation

section CommRing

variable {R U V : Type*} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

/-- The central element `-1` acts by the scalar `ε` on the range of `j` exactly when
`(ρ S)² ∘ j = ε j`. -/
theorem range_le_eigenspace_neg_one_iff (ρ : Representation R SL(2, ℤ) V) (j : U →ₗ[R] V)
    (ε : R) :
    LinearMap.range j ≤ Module.End.eigenspace (ρ (-1)) ε ↔ (ρ S ^ 2) ∘ₗ j = ε • j := by
  rw [← map_pow, TauCeti.ModularGroup.S_sq, LinearMap.range_le_iff_comap, Submodule.eq_top_iff',
    LinearMap.ext_iff]
  simp only [Submodule.mem_comap, Module.End.mem_eigenspace_iff, LinearMap.comp_apply,
    LinearMap.smul_apply]

/-- **Finite equations for a compatible subspace.** For an injective `j`, there are endomorphisms
`a` and `b` with `ρ S ∘ j = j ∘ a`, `ρ T ∘ j = j ∘ b` and `(ρ S)² ∘ j = ε j` exactly when the range
of `j` is invariant under `ρ` and `-1` acts on it by `ε`. -/
theorem exists_comp_eq_comp_and_sq_comp_eq_smul_iff (ρ : Representation R SL(2, ℤ) V)
    {j : U →ₗ[R] V} (hj : Function.Injective j) (ε : R) :
    (∃ a b : Module.End R U, ρ S ∘ₗ j = j ∘ₗ a ∧ ρ T ∘ₗ j = j ∘ₗ b ∧ (ρ S ^ 2) ∘ₗ j = ε • j) ↔
      LinearMap.range j ∈ ρ.invtSubmodule ∧
        LinearMap.range j ≤ Module.End.eigenspace (ρ (-1)) ε := by
  rw [mem_invtSubmodule_iff_S_T, range_le_eigenspace_neg_one_iff,
    LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp hj,
    LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp hj]
  simp only [exists_and_left, exists_and_right, ← and_assoc]

end CommRing

section CommSemiring

variable {R U V : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U] [AddCommMonoid V]
  [Module R V]

/-- If `j` is injective, `ρ S ∘ j = j ∘ a` and `ρ T ∘ j = j ∘ b`, then there is a unique
representation `σ` of `SL(2, ℤ)` on the source of `j` that `j` intertwines with `ρ` and that
satisfies `σ S = a` and `σ T = b`. -/
theorem existsUnique_isIntertwiningMap_of_comp_eq_comp (ρ : Representation R SL(2, ℤ) V)
    {j : U →ₗ[R] V} (hj : Function.Injective j) {a b : Module.End R U}
    (ha : ρ S ∘ₗ j = j ∘ₗ a) (hb : ρ T ∘ₗ j = j ∘ₗ b) :
    ∃! σ : Representation R SL(2, ℤ) U, IsIntertwiningMap σ ρ j ∧ σ S = a ∧ σ T = b := by
  obtain ⟨σ, hσ, huniq⟩ := ρ.existsUnique_isIntertwiningMap_of_injective hj
    (ρ.mem_invtSubmodule_iff_S_T.2
      ⟨(LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp hj).2 ⟨a, ha⟩,
        (LinearMap.range_mem_invtSubmodule_iff_exists_comp_eq_comp hj).2 ⟨b, hb⟩⟩)
  have h := (isIntertwiningMap_iff_S_T σ ρ j).1 hσ
  exact ⟨σ, ⟨hσ, (LinearMap.cancel_left hj).1 (h.1.trans ha),
    (LinearMap.cancel_left hj).1 (h.2.trans hb)⟩, fun τ hτ ↦ huniq τ hτ.1⟩

/-- If an injective `j` intertwines `σ` with `ρ`, then `σ` sends `-1` to the scalar `ε` exactly when
`(ρ S)² ∘ j = ε j`. -/
theorem IsIntertwiningMap.map_neg_one_eq_smul_one_iff {σ : Representation R SL(2, ℤ) U}
    {ρ : Representation R SL(2, ℤ) V} {j : U →ₗ[R] V} (h : IsIntertwiningMap σ ρ j)
    (hj : Function.Injective j) (ε : R) :
    σ (-1) = ε • 1 ↔ (ρ S ^ 2) ∘ₗ j = ε • j := by
  have hcomp : (ρ S ^ 2) ∘ₗ j = j ∘ₗ σ (-1) := by
    rw [← map_pow, TauCeti.ModularGroup.S_sq]
    exact LinearMap.ext fun u ↦ (h.isIntertwining (-1) u).symm
  have hsmul : ε • j = j ∘ₗ (ε • 1 : Module.End R U) := LinearMap.ext fun u ↦ by simp
  rw [hcomp, hsmul, LinearMap.cancel_left hj]

end CommSemiring

end Representation

namespace MonoidHom

variable {R l m n : Type*} [CommSemiring R] [Fintype l] [DecidableEq l] [Fintype m] [Fintype n]
  [DecidableEq n]

/-- A matrix equation `M J = J A` is the equation between the corresponding linear maps. -/
private theorem toLin'_comp_mulVecLin_eq_iff [DecidableEq m] (M : Matrix n n R)
    (J : Matrix n m R) (A : Matrix m m R) :
    Matrix.toLin' M ∘ₗ J.mulVecLin = J.mulVecLin ∘ₗ Matrix.toLin' A ↔ M * J = J * A := by
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul,
    Matrix.mulVecLin_injective.eq_iff]

/-- The matrix equation `M² J = ε J` is the equation between the corresponding linear maps. -/
private theorem toLin'_sq_comp_mulVecLin_eq_smul_iff (M : Matrix n n R) (J : Matrix n m R) (ε : R) :
    (Matrix.toLin' M ^ 2) ∘ₗ J.mulVecLin = ε • J.mulVecLin ↔ M ^ 2 * J = ε • J := by
  have hsmul : ε • J.mulVecLin = (ε • J).mulVecLin :=
    LinearMap.ext fun v ↦ (Matrix.smul_mulVec ε J v).symm
  rw [Matrix.toLin'_apply', ← Matrix.mulVecLin_pow, ← Matrix.mulVecLin_mul, hsmul,
    Matrix.mulVecLin_injective.eq_iff]

/-- **Finite matrix equations for a compatible subspace.** Let `J` be a matrix with injective action
on column vectors. There are matrices `A` and `B` with `ρ(S) J = J A`, `ρ(T) J = J B` and
`ρ(S)² J = ε J` exactly when the column space of `J` is invariant under `ρ` and `-1` acts on it by
`ε`. For the span of the values of a form of weight `k`, take `ε = (-1) ^ k`. -/
theorem exists_mul_eq_mul_and_sq_mul_eq_smul_iff {R : Type*} [CommRing R]
    (ρ : SL(2, ℤ) →* GL n R) {J : Matrix n m R} (hJ : Function.Injective J.mulVec) (ε : R) :
    (∃ A B : Matrix m m R, (ρ S : Matrix n n R) * J = J * A ∧ (ρ T : Matrix n n R) * J = J * B ∧
        (ρ S : Matrix n n R) ^ 2 * J = ε • J) ↔
      LinearMap.range J.mulVecLin ∈ (Representation.ofGL ρ).invtSubmodule ∧
        LinearMap.range J.mulVecLin ≤
          Module.End.eigenspace (Representation.ofGL ρ (-1)) ε := by
  classical
  rw [← Representation.exists_comp_eq_comp_and_sq_comp_eq_smul_iff _ (j := J.mulVecLin) hJ,
    (Matrix.toLin' (R := R) (m := m) (n := m)).surjective.exists₂]
  simp only [Representation.ofGL_apply, toLin'_comp_mulVecLin_eq_iff,
    toLin'_sq_comp_mulVecLin_eq_smul_iff]

/-- **The representation on a compatible subspace.** Let `J` act injectively on column vectors, with
`ρ(S) J = J A` and `ρ(T) J = J B`. Then there is a unique homomorphism `σ` from `SL(2, ℤ)` to
invertible matrices with `σ(S) = A`, `σ(T) = B` and `ρ(γ) J = J σ(γ)` for every `γ`.
Neither the invertibility of `A` and `B` nor the relations between them are assumed. -/
theorem existsUnique_mul_eq_mul_of_S_T [DecidableEq m] (ρ : SL(2, ℤ) →* GL n R)
    {J : Matrix n m R} (hJ : Function.Injective J.mulVec) {A B : Matrix m m R}
    (hA : (ρ S : Matrix n n R) * J = J * A) (hB : (ρ T : Matrix n n R) * J = J * B) :
    ∃! σ : SL(2, ℤ) →* GL m R,
      (∀ γ, (ρ γ : Matrix n n R) * J = J * (σ γ : Matrix m m R)) ∧
        (σ S : Matrix m m R) = A ∧ (σ T : Matrix m m R) = B := by
  obtain ⟨τ, ⟨hτ, hτS, hτT⟩, huniq⟩ :=
    (Representation.ofGL ρ).existsUnique_isIntertwiningMap_of_comp_eq_comp (j := J.mulVecLin) hJ
      (a := Matrix.toLin' A) (b := Matrix.toLin' B)
      (by rwa [Representation.ofGL_apply, toLin'_comp_mulVecLin_eq_iff])
      (by rwa [Representation.ofGL_apply, toLin'_comp_mulVecLin_eq_iff])
  -- Read the representation on `m → R` through the standard basis.
  obtain ⟨σ, rfl⟩ : ∃ σ : SL(2, ℤ) →* GL m R, Representation.ofGL σ = τ :=
    ⟨_, Representation.ofGL_mapEquiv_toMatrix_asGroupHom τ⟩
  have hiff (σ' : SL(2, ℤ) →* GL m R) :
      Representation.IsIntertwiningMap (Representation.ofGL σ') (Representation.ofGL ρ)
        J.mulVecLin ↔ ∀ γ, (ρ γ : Matrix n n R) * J = J * (σ' γ : Matrix m m R) := by
    simpa [eq_comm] using Representation.isIntertwiningMap_ofGL_comp_mulVecLin_iff σ' ρ
      (MonoidHom.id _) (MonoidHom.id _) J
  simp only [Representation.ofGL_apply, EmbeddingLike.apply_eq_iff_eq] at hτS hτT
  refine ⟨σ, ⟨(hiff σ).1 hτ, hτS, hτT⟩, fun σ' ⟨hσ', hS, hT⟩ ↦ MonoidHom.ext fun γ ↦ ?_⟩
  have h := huniq (Representation.ofGL σ') ⟨(hiff σ').2 hσ', by simp [hS], by simp [hT]⟩
  simpa [Units.ext_iff] using DFunLike.congr_fun h γ

/-- If `J` acts injectively on column vectors and `ρ(γ) J = J σ(γ)` for every `γ`, then `σ` sends
`-1` to the scalar matrix `ε` exactly when `ρ(S)² J = ε J`. -/
theorem coe_map_neg_one_eq_smul_one_iff [DecidableEq m] {ρ : SL(2, ℤ) →* GL n R}
    {σ : SL(2, ℤ) →* GL m R} {J : Matrix n m R} (hJ : Function.Injective J.mulVec)
    (h : ∀ γ, (ρ γ : Matrix n n R) * J = J * (σ γ : Matrix m m R)) (ε : R) :
    (σ (-1) : Matrix m m R) = ε • 1 ↔ (ρ S : Matrix n n R) ^ 2 * J = ε • J := by
  have hint : Representation.IsIntertwiningMap (Representation.ofGL σ) (Representation.ofGL ρ)
      J.mulVecLin := by
    simpa [eq_comm] using (Representation.isIntertwiningMap_ofGL_comp_mulVecLin_iff σ ρ
      (MonoidHom.id _) (MonoidHom.id _) J).2 fun γ ↦ (h γ).symm
  rw [← toLin'_sq_comp_mulVecLin_eq_smul_iff, ← Representation.ofGL_apply,
    ← hint.map_neg_one_eq_smul_one_iff hJ, Representation.ofGL_apply,
    ← (Matrix.toLin' (R := R) (m := m) (n := m)).injective.eq_iff, map_smul,
    Matrix.toLin'_apply' 1, Matrix.mulVecLin_one, Module.End.one_eq_id]

/-- **Change of coordinates.** Let `P` act injectively on column vectors and satisfy
`P ρ(S) = ρ'(S) P` and `P ρ(T) = ρ'(T) P`. Then `P J` satisfies the three equations for `ρ'` with
matrices `A`, `B` and scalar `ε` exactly when `J` satisfies them for `ρ`. An invertible `P` is the
case of a change of basis. -/
theorem mul_eq_mul_and_sq_mul_eq_smul_iff_of_mul_eq_mul {ρ : SL(2, ℤ) →* GL n R}
    {ρ' : SL(2, ℤ) →* GL l R} {P : Matrix l n R} (hP : Function.Injective P.mulVec)
    (hS : P * (ρ S : Matrix n n R) = (ρ' S : Matrix l l R) * P)
    (hT : P * (ρ T : Matrix n n R) = (ρ' T : Matrix l l R) * P)
    (J : Matrix n m R) (A B : Matrix m m R) (ε : R) :
    ((ρ' S : Matrix l l R) * (P * J) = P * J * A ∧ (ρ' T : Matrix l l R) * (P * J) = P * J * B ∧
        (ρ' S : Matrix l l R) ^ 2 * (P * J) = ε • (P * J)) ↔
      (ρ S : Matrix n n R) * J = J * A ∧ (ρ T : Matrix n n R) * J = J * B ∧
        (ρ S : Matrix n n R) ^ 2 * J = ε • J := by
  have hcancel {X Y : Matrix n m R} : P * X = P * Y ↔ X = Y := by
    rw [← Matrix.mulVecLin_injective.eq_iff, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul,
      LinearMap.cancel_left (f := P.mulVecLin) hP, Matrix.mulVecLin_injective.eq_iff]
  have hS2 : P * (ρ S : Matrix n n R) ^ 2 = (ρ' S : Matrix l l R) ^ 2 * P := by
    rw [sq, sq, ← Matrix.mul_assoc, hS, Matrix.mul_assoc, hS, Matrix.mul_assoc]
  -- Each equation for `P J` is `P` times the corresponding equation for `J`.
  have hmul {M : Matrix n n R} {M' : Matrix l l R} (h : P * M = M' * P) :
      M' * (P * J) = P * (M * J) := by
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc]
  rw [hmul hS, hmul hT, hmul hS2, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul, hcancel,
    hcancel, hcancel]

end MonoidHom
