/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite products of affine group schemes

For a family of finite-type commutative Hopf algebras indexed by `Fin n`, the iterated
tensor product represents the product of the associated affine group schemes. The empty
product has coordinate algebra equal to the base ring. Evaluating a product point at its
`i`-th coordinate is restriction along `includeFactor`. Products of smooth factors are
smooth over the base ring.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace TauCeti.FiniteTypeCommHopfAlgCat

/-- The tensor product of the coordinate algebras of a finite family of affine group schemes. -/
noncomputable def finiteProduct (R : Type u) [CommRing R] :
    {n : ℕ} → (Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) → FiniteTypeCommHopfAlgCat.{u, u} R
  | 0, _ => of R R
  | n + 1, H => tensorProduct (H 0)
      (finiteProduct R (fun i : Fin n => H i.succ))

private def consMulEquiv {n : ℕ} (G : Fin (n + 1) → Type v) [∀ i, Mul (G i)] :
    G 0 × (∀ i : Fin n, G i.succ) ≃* (∀ i, G i) where
  toEquiv := Fin.consEquiv G
  map_mul' _ _ := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- The points of the iterated tensor product form the product of its factors' point groups. -/
noncomputable def finiteProductPointsMulEquiv (R : Type u) [CommRing R] (A : CommAlgCat.{v} R) :
    {n : ℕ} → (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) →
      HopfAlgebra.points (R := R) (H := finiteProduct R H) A ≃*
        (∀ i, HopfAlgebra.points (R := R) (H := H i) A)
  | 0, _ => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 1
      left_inv := fun _ => WithConv.ofConv_injective (Subsingleton.elim (α := R →ₐ[R] A) _ _)
      right_inv := fun _ => funext (fun i => Fin.elim0 i)
      map_mul' := fun _ _ => funext (fun i => Fin.elim0 i) }
  | n + 1, H =>
      let T := fun i : Fin n => H i.succ
      (FiniteTypeCommHopfAlgCat.pointsMulEquiv A (H 0) (finiteProduct R T)).trans
        (((MulEquiv.refl _).prodCongr (finiteProductPointsMulEquiv R A T)).trans
          (consMulEquiv (fun i => HopfAlgebra.points (R := R) (H := H i) A)))

/-- The coordinate map contravariantly representing projection to factor i. -/
noncomputable def includeFactor (R : Type u) [CommRing R] :
    {n : ℕ} → (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) → (i : Fin n) →
      H i ⟶ finiteProduct R H
  | 0, _, i => Fin.elim0 i
  | n + 1, H, i =>
    let T := fun j : Fin n => H j.succ
    Fin.cases (includeLeft (H 0) (finiteProduct R T))
      (fun j => includeFactor R T j ≫ includeRight (H 0) (finiteProduct R T)) i

/-- A product point restricts to its factor along the corresponding coordinate morphism. -/
theorem finiteProductPointsMulEquiv_apply (R : Type u) [CommRing R] (A : CommAlgCat.{v} R)
    {n : ℕ} (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R)
    (p : HopfAlgebra.points (R := R) (H := finiteProduct R H) A) (i : Fin n) :
    finiteProductPointsMulEquiv R A H p i =
      ((pointsFunctor (R := R)).map (includeFactor R H i).op).app A p := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let T := fun j : Fin n => H j.succ
    let B := finiteProduct R T
    let q := FiniteTypeCommHopfAlgCat.pointsMulEquiv A (H 0) B p
    refine Fin.cases ?_ (fun j => ?_) i
    · exact FiniteTypeCommHopfAlgCat.pointsMulEquiv_fst A (H 0) B p
    · change finiteProductPointsMulEquiv R A T q.2 j =
        ((pointsFunctor (R := R)).map (includeFactor R T j ≫ includeRight (H 0) B).op).app A p
      rw [ih T q.2 j]
      change _ = ((pointsFunctor (R := R)).map
        ((includeRight (H 0) B).op ≫ (includeFactor R T j).op)).app A p
      rw [Functor.map_comp]
      change _ = ((pointsFunctor (R := R)).map (includeFactor R T j).op).app A
        (((pointsFunctor (R := R)).map (includeRight (H 0) B).op).app A p)
      exact congrArg
        (fun z : HopfAlgebra.points (R := R) (H := B) A =>
          ((pointsFunctor (R := R)).map (includeFactor R T j).op).app A z)
        (FiniteTypeCommHopfAlgCat.pointsMulEquiv_snd A (H 0) B p)

/-- A finite product of smooth affine group schemes is smooth. -/
theorem smooth_finiteProduct (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) (h : ∀ i, Algebra.Smooth R (H i)) :
    Algebra.Smooth R (finiteProduct R H) := by
  induction n with
  | zero => exact (show Algebra.Smooth R R from ⟨inferInstance, inferInstance⟩)
  | succ n ih =>
    let T := finiteProduct R (fun i : Fin n => H i.succ)
    have : Algebra.Smooth R T := ih _ fun i => h i.succ
    have := h 0
    exact Algebra.Smooth.comp R (H 0) ((H 0) ⊗[R] T)

end TauCeti.FiniteTypeCommHopfAlgCat
