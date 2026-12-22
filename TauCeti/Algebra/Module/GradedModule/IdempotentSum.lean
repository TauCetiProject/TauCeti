/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal

import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.Algebra.Module.LinearMap.End.Generators

/-!
# The graded module of a family of orthogonal idempotents

Let `B` be an algebra over a commutative semiring `R`, not necessarily with a unit, and let `e μ` be
orthogonal idempotents of `B`, indexed by a type `X`. The sum of the right ideals `e μ B` is direct.
It is an `R`-module graded by `X`, on which `B` acts from the right. This file constructs
homomorphisms from an algebra `A` to the endomorphisms of this module, from elements of `B` that
stand for `u (e μ)` with `u` in `A`.

The right ideal `e μ B` is defined as the set of all `x` with `e μ * x = x`, which is the same if
`e μ` is idempotent. The proofs use only that `e μ * e ν = 0` for `μ ≠ ν`.

The file `TauCeti.RingTheory.Idempotents.Module` treats the submodules `e i • M` of a module `M`,
for orthogonal idempotents in a semiring with unit that acts on `M`.

## Main definitions

* `TauCeti.idempotentPiece R e μ`: the right ideal `e μ B`.
* `TauCeti.idempotentSum R e`: the sum of the `e μ B`.
* `TauCeti.idempotentGrading`: the grading of the sum.
* `TauCeti.idempotentMulRight`: right multiplication on the sum by an element of `B`.

## Main results

* `TauCeti.exists_algHom_end_idempotentSum`: the construction of actions on the sum.
-/

public section

open DirectSum

namespace TauCeti

variable (R : Type*) {X B : Type*} [CommSemiring R] [NonUnitalSemiring B] [Module R B]
  [IsScalarTower R B B] [SMulCommClass R B B] (e : X → B)

/-- The right ideal of all `x` with `e μ * x = x`. It is `e μ B` if `e μ` is idempotent. -/
def idempotentPiece (μ : X) : Submodule R B :=
  LinearMap.eqLocus (LinearMap.mulLeft R (e μ)) LinearMap.id

variable {R e}

omit [IsScalarTower R B B] in
@[simp]
theorem mem_idempotentPiece {μ : X} {x : B} : x ∈ idempotentPiece R e μ ↔ e μ * x = x := by
  rw [idempotentPiece, LinearMap.mem_eqLocus, LinearMap.mulLeft_apply, LinearMap.id_apply]

omit [IsScalarTower R B B] in
theorem mul_mem_idempotentPiece {μ : X} {x : B} (hx : x ∈ idempotentPiece R e μ) (b : B) :
    x * b ∈ idempotentPiece R e μ := by
  rw [mem_idempotentPiece] at hx ⊢
  rw [← mul_assoc, hx]

variable [DecidableEq X]

omit [IsScalarTower R B B] in
/-- The sum of the `e μ B` is direct. -/
theorem coeLinearMap_idempotentPiece_injective (hne : ∀ μ ν, μ ≠ ν → e μ * e ν = 0) :
    Function.Injective (DirectSum.coeLinearMap (idempotentPiece R e)) := by
  have h (ν : X) (x : ⨁ μ, idempotentPiece R e μ) :
      e ν * DirectSum.coeLinearMap (idempotentPiece R e) x = x ν := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of μ x =>
      rw [← DirectSum.lof_eq_of R, DirectSum.coeLinearMap_lof, DirectSum.lof_eq_of]
      rcases eq_or_ne μ ν with rfl | hμ
      · rw [DirectSum.of_eq_same]
        exact mem_idempotentPiece.1 x.property
      · rw [DirectSum.of_eq_of_ne _ _ _ hμ.symm, ← mem_idempotentPiece.1 x.property, ← mul_assoc,
          hne _ _ hμ.symm, zero_mul, Submodule.coe_zero]
    | add x y hx hy => rw [map_add, mul_add, hx, hy, DirectSum.add_apply, Submodule.coe_add]
  refine fun x y hxy => DFinsupp.ext fun ν => Subtype.ext ?_
  rw [← h ν x, hxy, h ν y]

variable (R e) in
/-- The sum of the right ideals `e μ B`. -/
abbrev idempotentSum : Submodule R B :=
  LinearMap.range (DirectSum.coeLinearMap (idempotentPiece R e))

omit [IsScalarTower R B B] in
theorem idempotentPiece_le_idempotentSum (μ : X) : idempotentPiece R e μ ≤ idempotentSum R e :=
  fun x hx => ⟨DirectSum.lof R X (fun μ => idempotentPiece R e μ) μ ⟨x, hx⟩,
    DirectSum.coeLinearMap_lof ..⟩

omit [IsScalarTower R B B] in
/-- The sum of the `e μ B` is stable under right multiplication. -/
theorem mul_mem_idempotentSum {x : B} (hx : x ∈ idempotentSum R e) (b : B) :
    x * b ∈ idempotentSum R e := by
  obtain ⟨z, rfl⟩ := hx
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | of μ x =>
    rw [← DirectSum.lof_eq_of R, DirectSum.coeLinearMap_lof]
    exact idempotentPiece_le_idempotentSum μ (mul_mem_idempotentPiece x.property b)
  | add x y hx hy => rw [map_add, add_mul]; exact add_mem hx hy

/-- Right multiplication by `b` on the sum of the `e μ B`. -/
def idempotentMulRight (b : B) : idempotentSum R e →ₗ[R] idempotentSum R e :=
  ((LinearMap.mulRight R b).comp (idempotentSum R e).subtype).codRestrict _ fun x => by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.mulRight_apply]
    exact mul_mem_idempotentSum x.property b

@[simp]
theorem coe_idempotentMulRight (b : B) (x : idempotentSum R e) :
    (idempotentMulRight b x : B) = x * b := by
  rw [idempotentMulRight, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.mulRight_apply]

variable (hne : ∀ μ ν, μ ≠ ν → e μ * e ν = 0)

variable (R) in
/-- The grading of the sum of the `e μ B` by the index `μ`. -/
noncomputable def idempotentGrading : InternalGrading R (idempotentSum R e) X :=
  .ofRangeCoe _ (coeLinearMap_idempotentPiece_injective hne)

omit [IsScalarTower R B B] in
@[simp]
theorem mem_idempotentGrading_piece {μ : X} {x : idempotentSum R e} :
    x ∈ (idempotentGrading R hne).piece μ ↔ (x : B) ∈ idempotentPiece R e μ :=
  InternalGrading.mem_ofRangeCoe_piece_iff ..

theorem idempotentMulRight_mem (b : B) {μ : X} {x : idempotentSum R e}
    (hx : x ∈ (idempotentGrading R hne).piece μ) :
    idempotentMulRight b x ∈ (idempotentGrading R hne).piece μ := by
  rw [mem_idempotentGrading_piece] at hx ⊢
  rw [coe_idempotentMulRight]
  exact mul_mem_idempotentPiece hx b

omit [IsScalarTower R B B] in
/-- The component of `x` of degree `μ` is `e μ * x`. -/
@[simp]
theorem coe_decompose_idempotentGrading (x : idempotentSum R e) (μ : X) :
    ((decompose (idempotentGrading R hne).piece x μ : idempotentSum R e) : B) = e μ * x := by
  have h := (idempotentGrading R hne).map_eq_map_decompose (i := μ)
    ((LinearMap.mulLeft R (e μ)).comp (idempotentSum R e).subtype).toAddMonoidHom
    (fun ν y hy hν => by
      rw [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.mulLeft_apply,
        ← mem_idempotentPiece.1 ((mem_idempotentGrading_piece hne).1 hy), ← mul_assoc,
        hne _ _ hν.symm, zero_mul]) x
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.mulLeft_apply] at h
  rw [h, mem_idempotentPiece.1 ((mem_idempotentGrading_piece hne).1
    (decompose (idempotentGrading R hne).piece x μ).property)]

/-! ### Actions on the sum -/

/-- **Actions on the sum of the `e μ B`.** Let `A` be an `R`-algebra with generators `a k`, and let
the elements `P μ u` of `B`, linear in `u ∈ A`, satisfy `P μ 1 = e μ` and
`P μ (u a_k) = P (μ + d_k) u * P μ a_k`. Then `A` acts on the sum of the `e μ B` such that `u` acts
on `e μ B` as left multiplication by `P μ u`, and `a k` maps `e μ B` to `e (μ + d_k) B`. -/
theorem exists_algHom_end_idempotentSum [Add X] {A I : Type*} [Semiring A] [Algebra R A] {a : I → A}
    (ha : Algebra.adjoin R (Set.range a) = ⊤) (d : I → X) (P : X → A →ₗ[R] B)
    (hone : ∀ μ, P μ 1 = e μ) (hmul : ∀ μ u k, P μ (u * a k) = P (μ + d k) u * P μ (a k)) :
    ∃ ρ : A →ₐ[R] Module.End R (idempotentSum R e),
      (∀ k μ, ∀ x ∈ (idempotentGrading R hne).piece μ,
        ρ (a k) x ∈ (idempotentGrading R hne).piece (μ + d k)) ∧
      ∀ u μ, ∀ x ∈ (idempotentGrading R hne).piece μ, (ρ u x : B) = P μ u * x := by
  have hleft (μ : X) (k : I) : e (μ + d k) * P μ (a k) = P μ (a k) := by
    rw [← hone, ← hmul, one_mul]
  let G := idempotentGrading R hne
  let j (μ : X) : G.piece μ →ₗ[R] B := (idempotentSum R e).subtype.comp (G.piece μ).subtype
  let F (μ : X) : G.piece μ →ₗ[R] A →ₗ[R] B :=
    (((LinearMap.mul R B).comp (P μ)).compl₂ (j μ)).flip
  let L : A →ₗ[R] idempotentSum R e →ₗ[R] B := (homogeneousExtend G.piece F).flip
  have hL (u : A) {μ : X} {x : idempotentSum R e} (hx : x ∈ G.piece μ) : L u x = P μ u * x := by
    simp only [L, F, j, LinearMap.flip_apply, homogeneousExtend_of_mem _ _ hx,
      LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.mul_apply', Submodule.subtype_apply]
  have hgen (k : I) {μ : X} {x : idempotentSum R e} (hx : x ∈ G.piece μ) :
      L (a k) x ∈ idempotentPiece R e (μ + d k) := by
    rw [hL _ hx, mem_idempotentPiece, ← mul_assoc, hleft]
  have hmem (k : I) (x : idempotentSum R e) : L (a k) x ∈ idempotentSum R e := by
    induction x using DirectSum.Decomposition.inductionOn G.piece with
    | zero => rw [map_zero]; exact zero_mem _
    | homogeneous x => exact idempotentPiece_le_idempotentSum _ (hgen k x.property)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  let σ (k : I) : idempotentSum R e →ₗ[R] idempotentSum R e := (L (a k)).codRestrict _ (hmem k)
  have hσ (k : I) (x : idempotentSum R e) : (σ k x : B) = L (a k) x :=
    LinearMap.codRestrict_apply ..
  have hσ_mem (k : I) {μ : X} {x : idempotentSum R e} (hx : x ∈ G.piece μ) :
      σ k x ∈ G.piece (μ + d k) := by
    rw [mem_idempotentGrading_piece, hσ]
    exact hgen k hx
  obtain ⟨ρ, hρ⟩ := exists_algHom_end_of_mul_right ha L σ
    (G.linearMap_ext fun μ x hx => by
      rw [hL 1 hx, hone, Submodule.subtype_apply]
      exact mem_idempotentPiece.1 ((mem_idempotentGrading_piece hne).1 hx))
    (fun u k => G.linearMap_ext fun μ x hx => by
      rw [LinearMap.comp_apply, hL _ hx, hL u (hσ_mem k hx), hσ, hL _ hx, hmul, mul_assoc])
  refine ⟨ρ, fun k μ x hx => ?_, fun u μ x hx => (hρ u x).trans (hL u hx)⟩
  have h : ρ (a k) x = σ k x := Subtype.ext ((hρ (a k) x).trans (hσ k x).symm)
  rw [h]
  exact hσ_mem k hx

end TauCeti
