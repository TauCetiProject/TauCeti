/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.LocallyConstant
public import TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients
public import TauCeti.RepresentationTheory.Langlands.LGroup.Diagonalizable

/-!
# Checks for the finite form of the L-group

The dual group of the norm-one torus of a quadratic extension is `𝔾ₘ`, on which the Galois group, a
group of order two, acts by inversion. Its L-group has two finite forms: the functor
`A ↦ 𝔾ₘ(A) ⋊ C₂` and the affine group scheme `𝔾ₘ ⋊ C₂`. We compare their points in small rings.

* Over `𝔽₂` both have two points, and the comparison is an isomorphism.
* Over `𝔽₂ × 𝔽₂` the group scheme has four points, since the component in `C₂` can be chosen on each
  factor. The functor has only two points, and its projections to the two factors have the same
  component in `C₂`. So the comparison is not surjective.
* Over the zero ring the group scheme has one point and the functor has two. So the comparison is
  not injective, and in the theorem for connected spectra the ring has to be nonzero.
-/

public section

namespace TauCeti.Langlands.LGroup.FiniteFormChecks

open SemidirectProduct WithConv TauCeti.ConstantGroup

variable (k : Type) [CommRing k]

/-- The action of a group of order two on `𝔾ₘ` by inversion. -/
noncomputable abbrev inversion :
    ℤˣ →* CategoryTheory.Aut (CommHopfAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))) :=
  (zpowMulAut (Multiplicative ℤ)).diagonalizableAction k

/-- The points in `A` of the affine group scheme `𝔾ₘ ⋊ C₂`. -/
abbrev Points (A : Type) [CommRing A] [Algebra k A] : Type :=
  WithConv ((action (inversion k)).coordinateHopfAlgebra →ₐ[k] A)

/-- If `1` is the only unit of `A`, then `𝔾ₘ(A) ⋊ C₂` has two elements. -/
theorem card_lGroup (A : Type) [CommRing A] [Algebra k A] [Subsingleton Aˣ] :
    Nat.card (LGroup (inversion k) A) = 2 := by
  let e := signMulEquiv (R := k) (β := zpowMulAut (Multiplicative ℤ))
    (Module.Basis.singleton Unit ℤ) A (.id ℤˣ) fun γ y ↦ by simp [← ofAdd_zsmul]
  rw [Nat.card_congr e.toEquiv, SemidirectProduct.card]
  simp

variable [Algebra k (ZMod 2)]

/-- Over `𝔽₂` the comparison is an isomorphism. -/
example : Function.Bijective (semidirectPoint (inversion k) (ZMod 2)) :=
  (semidirectPoint_bijective_iff _).mpr (.inl inferInstance)

/-- Over `𝔽₂` the group scheme has two points. -/
theorem card_points_zmodTwo : Nat.card (Points k (ZMod 2)) = 2 := by
  rw [← Nat.card_congr (semidirectPointsMulEquiv (inversion k) (ZMod 2)).toEquiv, card_lGroup]

/-- Over `𝔽₂ × 𝔽₂` the group scheme has four points: a point is a pair of points over `𝔽₂`. -/
theorem card_points_prod : Nat.card (Points k (Fin 2 → ZMod 2)) = 4 := by
  rw [Nat.card_congr AlgHom.piValueMulEquiv.toEquiv, Nat.card_pi]
  simp only [card_points_zmodTwo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Over `𝔽₂ × 𝔽₂` the functor has two points. -/
example : Nat.card (LGroup (inversion k) (Fin 2 → ZMod 2)) = 2 := card_lGroup k _

/-- The projections of a point of the functor over `𝔽₂ × 𝔽₂` have the same component in `C₂`. -/
example (x : LGroup (inversion k) (Fin 2 → ZMod 2)) (i j : Fin 2) :
    (mapValue _ (Pi.evalAlgHom k _ i) x).right = (mapValue _ (Pi.evalAlgHom k _ j) x).right := by
  rw [mapValue_right, mapValue_right]

/-- Over `𝔽₂ × 𝔽₂` the comparison is not surjective. -/
example : ¬ Function.Surjective (semidirectPoint (inversion k) (Fin 2 → ZMod 2)) := fun h ↦ by
  have : Finite (LGroup (inversion k) (Fin 2 → ZMod 2)) :=
    Nat.finite_of_card_ne_zero (by rw [card_lGroup]; decide)
  have hle := Nat.card_le_card_of_surjective _ h
  rw [card_points_prod, card_lGroup] at hle
  omega

/-- Over the zero ring the group scheme has one point. -/
example : Nat.card (Points k PUnit.{1}) = 1 := by
  have : Subsingleton (Points k PUnit.{1}) := ofConv_injective.subsingleton
  exact Nat.card_unique

/-- Over the zero ring the functor has two points. -/
example : Nat.card (LGroup (inversion k) PUnit.{1}) = 2 := card_lGroup k _

/-- Over the zero ring the comparison is not injective. -/
example : ¬ Function.Injective (semidirectPoint (inversion k) PUnit.{1}) := by
  rw [semidirectPoint_injective_iff, not_or]
  exact ⟨not_nontrivial _, not_subsingleton_iff_nontrivial.mpr ⟨1, -1, by decide⟩⟩

end TauCeti.Langlands.LGroup.FiniteFormChecks
