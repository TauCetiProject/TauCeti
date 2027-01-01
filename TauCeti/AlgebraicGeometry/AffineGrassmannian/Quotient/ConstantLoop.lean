/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Points

/-!
# Subfunctors of the loop Grassmannian stable under constant loops

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`, and let
`T → G` be a homomorphism of affine groups over `k`, presented by a bialgebra morphism `π : H → K`,
for instance the inclusion of a split maximal torus. A point of `T` over a commutative `k`-algebra
`R` gives a point of `G(R)`, hence a constant loop in `G(R⸨t⸩)`, which acts on the points over `R`
of the loop Grassmannian `Gr_G`. This file defines the subfunctors of `Gr_G` which these
translations preserve. They include the subfunctors stable under the positive loop group. The
definition does not use inverses in `T`, so `K` need only be a bialgebra.

## Main definitions

* `TauCeti.HopfAlgebra.IsConstantLoopStable π Z`: `Z` is stable under the constant loops with values
  in the group presented by the target of `π`.

## Main results

* `TauCeti.HopfAlgebra.positiveLoopPerm_mapValue_toAlgHom`: a constant loop acts on `Gr_G` as the
  positive loop with constant power series as values.
* `TauCeti.HopfAlgebra.isConstantLoopStable_of_forall_positiveLoopPerm_mem`: subfunctors stable
  under the positive loop group are stable under constant loops.
-/

public section

open CategoryTheory Opposite WithConv TauCeti.FunctorOfPoints
open scoped LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u v

variable {k : Type u} [CommRing k] {H : Type v} [Semiring H] [_root_.HopfAlgebra k H]
  {K : Type*} [Semiring K] [_root_.Bialgebra k K] {π : H →ₐc[k] K}
  {Z Z' : Subfunctor (loopGrassmannian k H).obj}

/-- A subfunctor `Z` of `Gr_G` is stable under the group `T` with coordinate ring `K`, for a
homomorphism `T → G` presented by `π`, if translation by every point `p` of `T`, regarded as a
constant loop, preserves `Z`. -/
def IsConstantLoopStable (π : H →ₐc[k] K) (Z : Subfunctor (loopGrassmannian k H).obj) : Prop :=
  ∀ ⦃R : Type u⦄ [CommRing R] [Algebra k R] (p : WithConv (K →ₐ[k] R))
    (y : LoopGrassmannianPoints k H R), y ∈ Z.obj (op (op (.of k R))) →
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π p) • y ∈
        Z.obj (op (op (.of k R)))

/-- Unfolds `TauCeti.HopfAlgebra.IsConstantLoopStable`. -/
theorem isConstantLoopStable_iff : IsConstantLoopStable π Z ↔
    ∀ ⦃R : Type u⦄ [CommRing R] [Algebra k R] (p : WithConv (K →ₐ[k] R))
      (y : LoopGrassmannianPoints k H R), y ∈ Z.obj (op (op (.of k R))) →
        AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π p) • y ∈
          Z.obj (op (op (.of k R))) :=
  Iff.rfl

variable (π) in
/-- The loop Grassmannian is stable under constant loops. -/
theorem isConstantLoopStable_top :
    IsConstantLoopStable π (⊤ : Subfunctor (loopGrassmannian k H).obj) :=
  fun _ _ _ _ _ _ ↦ trivial

/-- Intersections of stable subfunctors are stable. -/
theorem IsConstantLoopStable.inf (hZ : IsConstantLoopStable π Z) (hZ' : IsConstantLoopStable π Z') :
    IsConstantLoopStable π (Z ⊓ Z') :=
  fun _ _ _ p y hy ↦ ⟨hZ p y hy.1, hZ' p y hy.2⟩

/-- A constant loop acts on the loop Grassmannian as the positive loop with constant power series as
values. -/
theorem positiveLoopPerm_mapValue_toAlgHom {R : Type u} [CommRing R] [Algebra k R]
    (g : WithConv (H →ₐ[k] R)) (z : LoopGrassmannianPoints k H R) :
    positiveLoopPerm k H (op (op (.of k R)))
        (AlgHom.mapValue (IsScalarTower.toAlgHom k R R⟦X⟧) g) z =
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) g • z := by
  have hι : (HahnSeries.ofPowerSeriesAlg ℤ k).comp (IsScalarTower.toAlgHom k R R⟦X⟧) =
      IsScalarTower.toAlgHom k R R⸨X⸩ := by
    ext r : 1
    simp [HahnSeries.algebraMap_apply]
  rw [positiveLoopPerm_eq_mapValue_ofPowerSeriesAlg_smul, AlgHom.mapValue_mapValue, hι]

variable (π) in
/-- A subfunctor which is stable under the positive loop group is stable under constant loops. -/
theorem isConstantLoopStable_of_forall_positiveLoopPerm_mem
    (hZ : ∀ {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)),
      ∀ y ∈ Z.obj A, positiveLoopPerm k H A g y ∈ Z.obj A) : IsConstantLoopStable π Z := by
  intro R _ _ p y hy
  rw [← positiveLoopPerm_mapValue_toAlgHom]
  exact hZ _ y hy

end TauCeti.HopfAlgebra
