/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition.Basic

/-!
# Loci of bounded relative position

Let `k` be a commutative ring, `p` a prime, and `F` a functor on perfect `k`-algebras of
characteristic `p`. For families of morphisms `α i` and `β i` from `F` to the Witt vector affine
Grassmannian and bounds `μ i : Fin n → ℤ`, the points `x` of `F` such that `α i x` and `β i x` are
in relative position at most `μ i` at every perfect field point, for all `i`, form a closed
subfunctor of `F`. Bounded chains of lattices and the bounded spherical affine Deligne–Lusztig loci
are of this form.

## Main definitions

* `TauCeti.AffineGrassmannian.wittRelativePositionLELocus`: the locus where the relative positions
  of `α i` and `β i` are at most `μ i`.

## Main results

* `TauCeti.AffineGrassmannian.wittRelativePositionLELocus_mono`: larger bounds give a larger locus.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittRelativePositionLELocus_iff`: the locus is
  closed in `F`.
-/

public section

open CategoryTheory

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n : ℕ} {I : Type*}
  {F : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory ⥤ Type w}
  {S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

/-- The points `x` of `F` such that the lattices `α i x` and `β i x` are in relative position at
most `μ i` at every perfect field point, for all `i`. -/
noncomputable def wittRelativePositionLELocus (μ : I → Fin n → ℤ)
    (α β : I → (F ⟶ perfectAlgebraWittLatticeFunctor.{u, w} p n k)) : Subfunctor F where
  obj S := {x | ∀ i, HasWittRelativePositionLE (μ i) ((α i).app S x) ((β i).app S x)}
  map {S T} f x hx i := by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply,
      perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
    exact HasWittRelativePositionLE.awayNatCastBaseChange (hx i) _

variable {μ μ' : I → Fin n → ℤ} {α β : I → (F ⟶ perfectAlgebraWittLatticeFunctor.{u, w} p n k)}

/-- Unfolds `TauCeti.AffineGrassmannian.wittRelativePositionLELocus`. -/
@[simp]
theorem mem_wittRelativePositionLELocus {x : F.obj S} :
    x ∈ (wittRelativePositionLELocus μ α β).obj S ↔
      ∀ i, HasWittRelativePositionLE (μ i) ((α i).app S x) ((β i).app S x) :=
  Iff.rfl

/-- Larger bounds give a larger locus. -/
theorem wittRelativePositionLELocus_mono (h : ∀ i, Majorizes (μ i) (μ' i)) :
    wittRelativePositionLELocus μ α β ≤ wittRelativePositionLELocus μ' α β :=
  fun _ _ hx i ↦ (mem_wittRelativePositionLELocus.mp hx i).mono (h i)

/-- The locus where the relative positions of `α i` and `β i` are at most `μ i` is closed: for each
point `x` over `S` there is an ideal `J` of `S` such that the image of `x` along `f : S → T` lies in
the locus if and only if `f` kills `J`. -/
theorem exists_ideal_map_mem_wittRelativePositionLELocus_iff (μ : I → Fin n → ℤ)
    (α β : I → (F ⟶ perfectAlgebraWittLatticeFunctor.{u, w} p n k)) (x : F.obj S) :
    ∃ J : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), F.map f x ∈ (wittRelativePositionLELocus μ α β).obj T ↔
        J ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  choose J hJ using fun i ↦
    exists_ideal_hasWittRelativePositionLE_iff (μ i) ((α i).app S x) ((β i).app S x)
  refine ⟨⨆ i, J i, fun {T} f ↦ ?_⟩
  rw [iSup_le_iff, mem_wittRelativePositionLELocus]
  refine forall_congr' fun i ↦ ?_
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply,
    perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
  exact hJ i T.property.natCast_eq_zero (f.hom.hom : S.obj →+* T.obj)

end TauCeti.AffineGrassmannian
