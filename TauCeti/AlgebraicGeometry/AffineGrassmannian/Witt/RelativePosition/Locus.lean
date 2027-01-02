/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Points

/-!
# Loci of bounded and of exact relative position

Let `k` be a commutative ring, `p` a prime, and `F` a functor on perfect `k`-algebras of
characteristic `p`. For families of morphisms `α i` and `β i` from `F` to the Witt vector affine
Grassmannian and bounds `μ i : Fin n → ℤ`, the points `x` of `F` such that `α i x` and `β i x` are
in relative position at most `μ i` at every perfect field point, for all `i`, form a closed
subfunctor of `F`. If there are finitely many `i`, the points for which the relative position of
`α i x` and `β i x` is exactly `μ i`, up to reordering, form an open subfunctor of it. Bounded
chains of lattices and the affine Deligne–Lusztig loci in the affine Grassmannian are of this form.

## Main definitions

* `TauCeti.AffineGrassmannian.wittRelativePositionLELocus`: the locus where the relative positions
  of `α i` and `β i` are at most `μ i`.
* `TauCeti.AffineGrassmannian.wittRelativePositionLocus`: the locus where they are `μ i`.

## Main results

* `TauCeti.AffineGrassmannian.wittRelativePositionLELocus_mono`: larger bounds give a larger locus.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittRelativePositionLELocus_iff`: the locus is
  closed in `F`.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittRelativePositionLocus_iff`: for finitely many
  `i`, the exact locus is open in the bounded one.
* `TauCeti.AffineGrassmannian.isFieldwiseEmbedding_wittRelativePositionLELocus_ι` and
  `TauCeti.AffineGrassmannian.isFieldwiseEmbedding_wittRelativePositionLocus_ι`: whether a point
  over a perfect field lies in the bounded or in the exact locus can be tested over an extension
  field.
-/

public section

open CategoryTheory TauCeti.FunctorOfPoints.Perfect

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

/-- Let `x` be a point over a perfect field of a functor `F` with two families of maps to the affine
Grassmannian. The relative positions of the pairs of lattices attached to `x` satisfy given bounds
if this holds over some perfect extension field. -/
theorem isFieldwiseEmbedding_wittRelativePositionLELocus_ι
    (μ : I → Fin n → ℤ) (α β : I → (F ⟶ perfectAlgebraWittLatticeFunctor.{u, w} p n k)) :
    IsFieldwiseEmbedding (wittRelativePositionLELocus μ α β).ι :=
  isFieldwiseEmbedding_ι_of_exists_ideal fun x ↦ by
    obtain ⟨J, hJ⟩ := exists_ideal_map_mem_wittRelativePositionLELocus_iff μ α β x
    exact ⟨J, ⊤, fun φ ↦ by rw [hJ, Ideal.map_top, and_iff_left rfl]⟩

/-- The points `x` of `F` such that the lattices `α i x` and `β i x` are in relative position `μ i`,
up to reordering, at every perfect field point, for all `i`. -/
noncomputable def wittRelativePositionLocus (μ : I → Fin n → ℤ)
    (α β : I → (F ⟶ perfectAlgebraWittLatticeFunctor.{u, w} p n k)) : Subfunctor F where
  obj S := {x | ∀ i, HasWittRelativePosition (μ i) ((α i).app S x) ((β i).app S x)}
  map {S T} f x hx i := by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply,
      perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
    exact HasWittRelativePosition.awayNatCastBaseChange (hx i) _

/-- Unfolds `TauCeti.AffineGrassmannian.wittRelativePositionLocus`. -/
@[simp]
theorem mem_wittRelativePositionLocus {x : F.obj S} :
    x ∈ (wittRelativePositionLocus μ α β).obj S ↔
      ∀ i, HasWittRelativePosition (μ i) ((α i).app S x) ((β i).app S x) :=
  Iff.rfl

/-- The exact locus is contained in the bounded one. -/
theorem wittRelativePositionLocus_le_wittRelativePositionLELocus :
    wittRelativePositionLocus μ α β ≤ wittRelativePositionLELocus μ α β :=
  fun _ _ hx ↦ mem_wittRelativePositionLELocus.mpr fun i ↦
    (mem_wittRelativePositionLocus.mp hx i).hasWittRelativePositionLE

/-- For finitely many `i`, the locus where the relative positions of `α i` and `β i` are `μ i` is
open in the locus where they are at most `μ i`: for each point `x` over `S` there is an ideal `J` of
`S` such that the image of `x` along `f : S → T` lies in the exact locus if and only if it lies in
the bounded one and `J` generates the unit ideal of `T`. -/
theorem exists_ideal_map_mem_wittRelativePositionLocus_iff [Finite I] (μ : I → Fin n → ℤ)
    (α β : I → (F ⟶ perfectAlgebraWittLatticeFunctor.{u, w} p n k)) (x : F.obj S) :
    ∃ J : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), F.map f x ∈ (wittRelativePositionLocus μ α β).obj T ↔
        F.map f x ∈ (wittRelativePositionLELocus μ α β).obj T ∧
          J.map (f.hom.hom : S.obj →+* T.obj) = ⊤ := by
  have := Fintype.ofFinite I
  choose J hJ using fun i ↦
    exists_ideal_hasWittRelativePosition_iff (μ i) ((α i).app S x) ((β i).app S x)
  refine ⟨∏ i, J i, fun {T} f ↦ ?_⟩
  have hmap := map_prod (Ideal.mapHom (f.hom.hom : S.obj →+* T.obj)) J Finset.univ
  simp only [Ideal.mapHom_apply] at hmap
  rw [hmap, ← Ideal.isUnit_iff, IsUnit.prod_univ_iff, mem_wittRelativePositionLocus,
    mem_wittRelativePositionLELocus, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  rw [Ideal.isUnit_iff, NatTrans.naturality_apply, NatTrans.naturality_apply,
    perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
  exact hJ i T.property.natCast_eq_zero (f.hom.hom : S.obj →+* T.obj)

/-- Let `x` be a point over a perfect field of a functor `F` with two families of maps to the affine
Grassmannian. The pairs of lattices attached to `x` have given relative positions if this holds over
some perfect extension field. -/
theorem isFieldwiseEmbedding_wittRelativePositionLocus_ι
    (μ : I → Fin n → ℤ) (α β : I → (F ⟶ perfectAlgebraWittLatticeFunctor.{u, w} p n k)) :
    IsFieldwiseEmbedding (wittRelativePositionLocus μ α β).ι :=
  isFieldwiseEmbedding_ι_iff.2 fun hK hL φ x hx ↦ mem_wittRelativePositionLocus.2 fun i ↦ by
    -- For a single index `i` the locus is locally closed.
    have h : IsFieldwiseEmbedding
        (wittRelativePositionLocus (fun _ : Unit ↦ μ i) (fun _ ↦ α i) fun _ ↦ β i).ι :=
      isFieldwiseEmbedding_ι_of_exists_ideal fun x ↦ by
        obtain ⟨J, hJ⟩ := exists_ideal_map_mem_wittRelativePositionLELocus_iff
          (fun _ : Unit ↦ μ i) (fun _ ↦ α i) (fun _ ↦ β i) x
        obtain ⟨J', hJ'⟩ := exists_ideal_map_mem_wittRelativePositionLocus_iff
          (fun _ : Unit ↦ μ i) (fun _ ↦ α i) (fun _ ↦ β i) x
        exact ⟨J, J', fun φ ↦ by rw [hJ', hJ]⟩
    exact mem_wittRelativePositionLocus.1 (isFieldwiseEmbedding_ι_iff.1 h hK hL φ x <|
      mem_wittRelativePositionLocus.2 fun _ ↦ mem_wittRelativePositionLocus.1 hx i) ()

end TauCeti.AffineGrassmannian
