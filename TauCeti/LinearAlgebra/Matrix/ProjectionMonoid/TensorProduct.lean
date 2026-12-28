/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.TensorProductLift
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.KZero

/-!
# Tensor products of classes of projections

Let `A` and `B` be star algebras over a commutative star ring `R`. The Kronecker product `p ⊗ q` of
a matrix projection over `A` and a matrix projection over `B` is a matrix projection over
`A ⊗[R] B`, and its Murray–von Neumann class depends only on the classes of `p` and `q`. This gives
biadditive maps

`V(A) × V(B) → V(A ⊗[R] B)` and `K₀(A) × K₀(B) → K₀(A ⊗[R] B)`

on projection monoids and on their Grothendieck groups. Both are natural in the two algebras, and
commutative up to the flip `A ⊗[R] B → B ⊗[R] A`. The algebras need not have units.

Composed with a star homomorphism from `A ⊗[R] B` to a C⋆-tensor product, this is the external
product of `K₀`-classes of projections.

## Main definitions

* `TauCeti.ProjectionMonoid.tensor R A B`: the map `V(A) →+ V(B) →+ V(A ⊗[R] B)`.
* `TauCeti.ProjectionKZero.tensor R A B`: the map `K₀(A) →+ K₀(B) →+ K₀(A ⊗[R] B)`.

## Main statements

* `TauCeti.ProjectionMonoid.tensor_mk_mk`, `TauCeti.ProjectionKZero.tensor_of_mk`: the product of
  `[p]` and `[q]` is `[p ⊗ q]`.
* `TauCeti.ProjectionMonoid.map_tensor`, `TauCeti.ProjectionKZero.map_tensor`: naturality.
* `TauCeti.ProjectionMonoid.map_comm_tensor`, `TauCeti.ProjectionKZero.map_comm_tensor`:
  commutativity.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  Section 23.1.
-/

public section

open Matrix Algebra
open scoped Kronecker StarRing TensorProduct

namespace TauCeti

variable {m n : Type*} [Fintype m] [Fintype n]
variable (R A B : Type*) [CommSemiring R] [StarRing R]
  [NonUnitalSemiring A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [StarModule R A] [NonUnitalSemiring B] [StarRing B] [Module R B] [IsScalarTower R B B]
  [SMulCommClass R B B] [StarModule R B]

namespace ProjectionMonoid

variable {A B} in
/-- The function `V(A) → V(B) → V(A ⊗[R] B)` underlying `TauCeti.ProjectionMonoid.tensor`. -/
private noncomputable def tensorFun (x : ProjectionMonoid A) (y : ProjectionMonoid B) :
    ProjectionMonoid (A ⊗[R] B) :=
  lift (fun p hp ↦ lift (fun q hq ↦ mk (p ⊗ₖₜ[R] q) (hp.kroneckerTMul R hq))
      (fun _ _ h ↦ mk_eq_mk ((IsMurrayVonNeumannEquivalent.refl hp).kroneckerTMul R h)) y)
    (fun hp hp' h ↦ by
      induction y using ind with
      | mk _ q hq =>
        rw [lift_mk, lift_mk]
        exact mk_eq_mk (h.kroneckerTMul R (.refl hq))) x

variable {A B} in
private theorem tensorFun_mk {p : Matrix m m A} {q : Matrix n n B} (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    tensorFun R (mk p hp) (mk q hq) = mk (p ⊗ₖₜ[R] q) (hp.kroneckerTMul R hq) := by
  rw [← mk_reindex hp (Fintype.equivFin m), ← mk_reindex hq (Fintype.equivFin n), tensorFun,
    lift_mk, lift_mk]
  exact (mk_eq_mk ((hp.isMurrayVonNeumannEquivalent_reindex _).kroneckerTMul R
    (hq.isMurrayVonNeumannEquivalent_reindex _))).symm

variable {A B} in
private theorem tensorFun_add_left (x x' : ProjectionMonoid A) (y : ProjectionMonoid B) :
    tensorFun R (x + x') y = tensorFun R x y + tensorFun R x' y := by
  induction x using ind with | mk _ p hp => ?_
  induction x' using ind with | mk _ p' hp' => ?_
  induction y using ind with | mk _ q hq => ?_
  -- write `p ⊕ p'` as the sum of the orthogonal projections `p ⊕ 0` and `0 ⊕ p'`
  rw [← mk_fromBlocks_zero (n := Fin _) hp, ← mk_zero_fromBlocks (n := Fin _) hp',
    ← mk_add_of_mul_eq_zero _ _ (by simp [fromBlocks_multiply]), tensorFun_mk, tensorFun_mk,
    tensorFun_mk, ← mk_add_of_mul_eq_zero _ _ (by
      rw [← mul_kroneckerTMul_mul, fromBlocks_multiply]; simp)]
  congr 1
  exact kroneckerMap_add_left _ (TensorProduct.add_tmul (R := R)) _ _ _

variable {A B} in
private theorem tensorFun_add_right (x : ProjectionMonoid A) (y y' : ProjectionMonoid B) :
    tensorFun R x (y + y') = tensorFun R x y + tensorFun R x y' := by
  induction x using ind with | mk _ p hp => ?_
  induction y using ind with | mk _ q hq => ?_
  induction y' using ind with | mk _ q' hq' => ?_
  rw [← mk_fromBlocks_zero (n := Fin _) hq, ← mk_zero_fromBlocks (n := Fin _) hq',
    ← mk_add_of_mul_eq_zero _ _ (by simp [fromBlocks_multiply]), tensorFun_mk, tensorFun_mk,
    tensorFun_mk, ← mk_add_of_mul_eq_zero _ _ (by
      rw [← mul_kroneckerTMul_mul, fromBlocks_multiply]; simp)]
  congr 1
  exact kroneckerMap_add_right _ (TensorProduct.tmul_add (R := R)) _ _ _

/-- **The tensor product of projection monoids.** The biadditive map
`V(A) × V(B) → V(A ⊗[R] B)`, `([p], [q]) ↦ [p ⊗ q]`. -/
noncomputable def tensor :
    ProjectionMonoid A →+ ProjectionMonoid B →+ ProjectionMonoid (A ⊗[R] B) where
  toFun x :=
    { toFun := tensorFun R x
      map_zero' := by
        induction x using ind with
        | mk _ p hp =>
          rw [← mk_zero (m := Fin 0), tensorFun_mk, mk_eq_zero_iff, kroneckerTMul_zero]
      map_add' := tensorFun_add_right R x }
  map_zero' := by
    ext y
    induction y using ind with
    | mk _ q hq =>
      rw [zero_apply, ← mk_zero (m := Fin 0)]
      exact (tensorFun_mk R _ hq).trans ((mk_eq_zero_iff _).2 (zero_kroneckerTMul R q))
  map_add' x x' := AddMonoidHom.ext (tensorFun_add_left R x x')

variable {R A B}

@[simp]
theorem tensor_mk_mk {p : Matrix m m A} {q : Matrix n n B} (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    tensor R A B (mk p hp) (mk q hq) = mk (p ⊗ₖₜ[R] q) (hp.kroneckerTMul R hq) :=
  tensorFun_mk R hp hq

variable {A' B' : Type*} [NonUnitalSemiring A'] [StarRing A'] [Module R A'] [IsScalarTower R A' A']
  [SMulCommClass R A' A'] [StarModule R A'] [NonUnitalSemiring B'] [StarRing B'] [Module R B']
  [IsScalarTower R B' B'] [SMulCommClass R B' B'] [StarModule R B']

/-- **Naturality.** The homomorphism of projection monoids induced by `φ ⊗ ψ` sends the tensor
product of `x` and `y` to the tensor product of `φ_* x` and `ψ_* y`. -/
theorem map_tensor (φ : A →⋆ₙₐ[R] A') (ψ : B →⋆ₙₐ[R] B') (x : ProjectionMonoid A)
    (y : ProjectionMonoid B) :
    map (.ofClass (TensorProduct.mapNonUnitalStarAlgHom φ ψ)) (tensor R A B x y) =
      tensor R A' B' (map (.ofClass φ) x) (map (.ofClass ψ) y) := by
  induction x using ind with | mk _ p hp => ?_
  induction y using ind with | mk _ q hq => ?_
  simp only [map_mk, tensor_mk_mk]
  congr 1
  ext
  simp

/-- **Commutativity.** The flip `A ⊗[R] B → B ⊗[R] A` exchanges the two tensor products of classes
of projections. -/
theorem map_comm_tensor (x : ProjectionMonoid A) (y : ProjectionMonoid B) :
    map (.ofClass (TensorProduct.commNonUnitalStarAlgHom R A B)) (tensor R A B x y) =
      tensor R B A y x := by
  induction x using ind with | mk _ p hp => ?_
  induction y using ind with | mk _ q hq => ?_
  rw [tensor_mk_mk, tensor_mk_mk, map_mk, ← mk_reindex (hq.kroneckerTMul R hp) (.prodComm _ _)]
  congr 1
  ext
  simp

end ProjectionMonoid

namespace ProjectionKZero

/-- **The tensor product of projection `K₀`-groups.** The biadditive map
`K₀(A) × K₀(B) → K₀(A ⊗[R] B)`, `([p], [q]) ↦ [p ⊗ q]`, extending
`TauCeti.ProjectionMonoid.tensor`. -/
noncomputable def tensor :
    ProjectionKZero A →+ ProjectionKZero B →+ ProjectionKZero (A ⊗[R] B) :=
  GrothendieckAddGroup.lift₂ ((ProjectionMonoid.tensor R A B).compr₂ GrothendieckAddGroup.of)

variable {R A B}

theorem tensor_of_of (x : ProjectionMonoid A) (y : ProjectionMonoid B) :
    tensor R A B (GrothendieckAddGroup.of x) (GrothendieckAddGroup.of y) =
      GrothendieckAddGroup.of (ProjectionMonoid.tensor R A B x y) :=
  GrothendieckAddGroup.lift₂_of_of _ x y

theorem tensor_of_mk {p : Matrix m m A} {q : Matrix n n B} (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    tensor R A B (GrothendieckAddGroup.of (.mk p hp)) (GrothendieckAddGroup.of (.mk q hq)) =
      GrothendieckAddGroup.of (.mk (p ⊗ₖₜ[R] q) (hp.kroneckerTMul R hq)) := by
  rw [tensor_of_of, ProjectionMonoid.tensor_mk_mk]

variable {A' B' : Type*} [NonUnitalSemiring A'] [StarRing A'] [Module R A'] [IsScalarTower R A' A']
  [SMulCommClass R A' A'] [StarModule R A'] [NonUnitalSemiring B'] [StarRing B'] [Module R B']
  [IsScalarTower R B' B'] [SMulCommClass R B' B'] [StarModule R B']

/-- **Naturality.** The homomorphism of `K₀`-groups induced by `φ ⊗ ψ` sends the tensor product of
`x` and `y` to the tensor product of `φ_* x` and `ψ_* y`. -/
theorem map_tensor (φ : A →⋆ₙₐ[R] A') (ψ : B →⋆ₙₐ[R] B') (x : ProjectionKZero A)
    (y : ProjectionKZero B) :
    map (.ofClass (TensorProduct.mapNonUnitalStarAlgHom φ ψ)) (tensor R A B x y) =
      tensor R A' B' (map (.ofClass φ) x) (map (.ofClass ψ) y) := by
  obtain ⟨a, a', rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of x
  obtain ⟨b, b', rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of y
  simp only [map_sub, sub_apply, map_of, tensor_of_of, ProjectionMonoid.map_tensor]

/-- **Commutativity.** The flip `A ⊗[R] B → B ⊗[R] A` exchanges the two tensor products of
`K₀`-classes. -/
theorem map_comm_tensor (x : ProjectionKZero A) (y : ProjectionKZero B) :
    map (.ofClass (TensorProduct.commNonUnitalStarAlgHom R A B)) (tensor R A B x y) =
      tensor R B A y x := by
  obtain ⟨a, a', rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of x
  obtain ⟨b, b', rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of y
  simp only [map_sub, sub_apply, map_of, tensor_of_of,
    ProjectionMonoid.map_comm_tensor]
  abel

end ProjectionKZero

end TauCeti
