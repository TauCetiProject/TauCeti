/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Functor

/-!
# Extension of the coefficients of a crossed cocycle

Let a monoid `Γ` act on a group functor `N` on commutative algebras over a commutative ring `k`. A
crossed cocycle of `Γ` with values in `N(k)` gives a crossed cocycle with values in `N(T)` for each
`k`-algebra `T`, by the structure map `k → T`. This file defines this extension of the coefficients.
It is natural in `T`, and it is compatible with gauge transformations and with restriction along
homomorphisms of monoids.

## Main definitions

* `TauCeti.crossedCocycleFunctor.mapCocycle`: the extension of the coefficients of a crossed
  cocycle to a `k`-algebra.

## Main results

* `TauCeti.crossedCocycleFunctor.mapCocycle_smul`: the extension of a gauge transform.
* `TauCeti.crossedCocycleFunctor.map_mapCocycle`: the extension is natural in the `k`-algebra.
* `TauCeti.crossedCocycleFunctor.mapCocycle_comapOfEq`: the extension of a restriction.
-/

public section

open CategoryTheory

universe u w w' b

namespace TauCeti.crossedCocycleFunctor

variable {k : Type u} [CommRing k] (N : CommAlgCat.{u} k ⥤ GrpCat.{b}) {Γ : Type w} [Monoid Γ]
  (φ : ∀ R, Γ →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (γ : Γ) (n : N.obj R),
    N.map f (φ R γ n) = φ T γ (N.map f n))

/-- The extension of the coefficients of a crossed cocycle with values in `N(k)` to a `k`-algebra
`T`. It is a crossed cocycle with values in `N(T)`. For the points of an affine group with a given
action on its coordinate ring, this is `TauCeti.CommHopfAlgCat.mapCocycle`, by
`TauCeti.crossedCocycleFunctor.mapCocycle_pointsFunctor`. -/
def mapCocycle (c : CrossedCocycle (φ (.of k k))) (T : CommAlgCat.{u} k) : CrossedCocycle (φ T) :=
  c.map (N.map (CommAlgCat.ofHom (Algebra.ofId k T))).hom (hφ _)

/-- The functor of crossed cocycles sends the structure map `k ⟶ T` to the extension of the
coefficients. -/
theorem map_ofId_eq_mapCocycle (c : CrossedCocycle (φ (.of k k))) (T : CommAlgCat.{u} k) :
    (crossedCocycleFunctor N φ hφ).map (CommAlgCat.ofHom (Algebra.ofId k T)) c =
      mapCocycle N φ hφ c T :=
  crossedCocycleFunctor_map_eq_map N φ hφ _ c

/-- The values of the extension are the images of the values. -/
@[simp]
theorem mapCocycle_apply (c : CrossedCocycle (φ (.of k k))) (T : CommAlgCat.{u} k) (γ : Γ) :
    mapCocycle N φ hφ c T γ = N.map (CommAlgCat.ofHom (Algebra.ofId k T)) (c γ) :=
  c.map_apply _ _ γ

/-- The extension of the unit crossed cocycle is the unit. -/
@[simp]
theorem mapCocycle_one (T : CommAlgCat.{u} k) :
    mapCocycle N φ hφ (1 : CrossedCocycle (φ (.of k k))) T = 1 :=
  CrossedCocycle.map_one _ _

/-- The extension of the coefficients to `k` itself does nothing. -/
@[simp]
theorem mapCocycle_self (c : CrossedCocycle (φ (.of k k))) :
    mapCocycle N φ hφ c (.of k k) = c :=
  CrossedCocycle.ext fun γ ↦ by simp

/-- The extension of the coefficients sends the gauge transform by `n` to the gauge transform by
the image of `n`. -/
@[simp]
theorem mapCocycle_smul (n : N.obj (.of k k)) (c : CrossedCocycle (φ (.of k k)))
    (T : CommAlgCat.{u} k) :
    mapCocycle N φ hφ (n • c) T =
      N.map (CommAlgCat.ofHom (Algebra.ofId k T)) n • mapCocycle N φ hφ c T :=
  CrossedCocycle.map_smul _ _ n c

/-- A homomorphism `R ⟶ T` sends the extension to `R` to the extension to `T`. -/
@[simp]
theorem map_mapCocycle (c : CrossedCocycle (φ (.of k k))) {R T : CommAlgCat.{u} k} (f : R ⟶ T) :
    (mapCocycle N φ hφ c R).map (N.map f).hom (hφ f) = mapCocycle N φ hφ c T := by
  have h : CommAlgCat.ofHom (Algebra.ofId k R) ≫ f = CommAlgCat.ofHom (Algebra.ofId k T) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  exact CrossedCocycle.ext fun γ ↦ by simp [← h]

section Restrict

variable {N φ hφ} {Δ : Type w'} [Monoid Δ] {ψ : ∀ R, Δ →* MulAut (N.obj R)}
  {hψ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (δ : Δ) (n : N.obj R),
    N.map f (ψ R δ n) = ψ T δ (N.map f n)}
  (f : Δ →* Γ) (hf : ∀ R, (φ R).comp f = ψ R)

/-- Restriction to `Δ` commutes with the extension of the coefficients. -/
theorem mapCocycle_comapOfEq (c : CrossedCocycle (φ (.of k k))) (T : CommAlgCat.{u} k) :
    mapCocycle N ψ hψ (c.comapOfEq f (hf _)) T = (mapCocycle N φ hφ c T).comapOfEq f (hf T) :=
  (c.comapOfEq_map f (hf _) (hf T) _ (hφ _)).symm

/-- The extension of a restriction to `Δ` has the values of the extension. -/
theorem mapCocycle_comapOfEq_apply (c : CrossedCocycle (φ (.of k k))) (T : CommAlgCat.{u} k)
    (δ : Δ) :
    mapCocycle N ψ hψ (c.comapOfEq f (hf _)) T δ = mapCocycle N φ hφ c T (f δ) := by
  rw [mapCocycle_comapOfEq (hφ := hφ), CrossedCocycle.comapOfEq_apply]

/-- The gauge transform of a restriction to `Δ` has the values of the gauge transform. -/
theorem smul_mapCocycle_comapOfEq_apply (c : CrossedCocycle (φ (.of k k))) {T : CommAlgCat.{u} k}
    (n : N.obj T) (δ : Δ) :
    (n • mapCocycle N ψ hψ (c.comapOfEq f (hf _)) T) δ = (n • mapCocycle N φ hφ c T) (f δ) := by
  rw [mapCocycle_comapOfEq (hφ := hφ), ← CrossedCocycle.comapOfEq_smul,
    CrossedCocycle.comapOfEq_apply]

end Restrict

end TauCeti.crossedCocycleFunctor
