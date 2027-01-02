/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Flag.Basic
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Convolution of relative positions in the Witt vector affine flag variety

Let `F` be a functor on perfect `k`-algebras with two natural maps `α` and `β` to tuples of `n`
lattices, and let `u` and `v` be elements of the Iwahori–Weyl group `ℤⁿ ⋊ S_n`. This file defines
the *convolution correspondence* `C_{u,v}` over `F`, the functor of the pairs `(x, Λ)` of a point
`x` of `F` and a flag `Λ` such that

* `α x` and `Λ` are in relative position `u`;
* `Λ` and `β x` are in relative position `v`,

at every perfect field point. If `F` is the product of two affine flag varieties and `α` and `β` are
the projections, this is the correspondence of the triples `(Λ₁, Λ, Λ₂)` with the relative positions
`u` and `v`, and its projection to `(Λ₁, Λ₂)` is the convolution map. In general it is the base
change of this correspondence along `(α, β)`. If `β` is the Frobenius twist `bσ` of `α`, one obtains
the correspondences between affine Deligne–Lusztig loci.

## Main definitions

* `TauCeti.AffineGrassmannian.wittIwahoriConvolution`: the convolution correspondence over `F`.

## Main results

* `TauCeti.AffineGrassmannian.mem_wittIwahoriConvolution_iff_of_isField`: the points over perfect
  fields.
* `TauCeti.AffineGrassmannian.preimage_wittIwahoriConvolution`: compatibility with base change along
  maps `G ⟶ F`.
* `TauCeti.AffineGrassmannian.isFieldwiseEmbedding_wittIwahoriConvolution_ι`: membership can be
  tested after an extension of perfect fields.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), 403–492.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.5.
-/

public section

open CategoryTheory TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n : ℕ}
  {F G : PerfectFpAlgCat.{w} p k ⥤ Type w} {S : PerfectFpAlgCat.{w} p k}
  {u v : PermutationWreathProduct (Multiplicative ℤ) (Equiv.Perm (Fin n)) (Fin n)}
  {α β : F ⟶ FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k}

local notation "𝕎" => WittVector p

variable (u v α β) in
/-- **The convolution correspondence** over a functor `F` with natural maps `α` and `β` to tuples of
lattices: the pairs `(x, Λ)` such that `α x` and `Λ` are flags in relative position `u`, and `Λ` and
`β x` are flags in relative position `v`, at every perfect field point. -/
noncomputable def wittIwahoriConvolution : Subfunctor (FunctorToTypes.prod F
    (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k)) :=
  wittChainPositionLocus u (FunctorToTypes.prod.fst ≫ α) FunctorToTypes.prod.snd ⊓
    wittChainPositionLocus v FunctorToTypes.prod.snd (FunctorToTypes.prod.fst ≫ β)

/-- The convolution correspondence as the intersection of two loci of a relative position. -/
theorem wittIwahoriConvolution_def : wittIwahoriConvolution u v α β =
    wittChainPositionLocus u (FunctorToTypes.prod.fst ≫ α) FunctorToTypes.prod.snd ⊓
      wittChainPositionLocus v FunctorToTypes.prod.snd (FunctorToTypes.prod.fst ≫ β) :=
  (rfl)

/-- At a point `(x, Λ)` of the convolution correspondence, `α x` and `Λ` are in relative position
`u`. -/
theorem wittIwahoriConvolution_le_left : wittIwahoriConvolution u v α β ≤
    wittChainPositionLocus u (FunctorToTypes.prod.fst ≫ α) FunctorToTypes.prod.snd :=
  inf_le_left

/-- At a point `(x, Λ)` of the convolution correspondence, `Λ` and `β x` are in relative position
`v`. -/
theorem wittIwahoriConvolution_le_right : wittIwahoriConvolution u v α β ≤
    wittChainPositionLocus v FunctorToTypes.prod.snd (FunctorToTypes.prod.fst ≫ β) :=
  inf_le_right

/-- A pair `(x, Λ)` is a point of the convolution correspondence exactly when, at every perfect
field point, `α x` and `Λ` are in relative position `u`, and `Λ` and `β x` in relative position
`v`. -/
@[simp↓]
theorem mem_wittIwahoriConvolution {q : (FunctorToTypes.prod F
    (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k)).obj S} :
    q ∈ (wittIwahoriConvolution u v α β).obj S ↔
      ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
        HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) u
          (fun i ↦ (α.app S q.1 i).awayNatCastBaseChange (WittVector.map φ))
          (fun i ↦ (q.2 i).awayNatCastBaseChange (WittVector.map φ)) ∧
        HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) v
          (fun i ↦ (q.2 i).awayNatCastBaseChange (WittVector.map φ))
          fun i ↦ (β.app S q.1 i).awayNatCastBaseChange (WittVector.map φ) := by
  rw [wittIwahoriConvolution, Subfunctor.min_obj, Set.mem_inter_iff, mem_wittChainPositionLocus,
    mem_wittChainPositionLocus]
  simp only [NatTrans.comp_app_apply, FunctorToTypes.prod.fst_app_apply,
    FunctorToTypes.prod.snd_app_apply]
  exact ⟨fun h K _ _ _ φ ↦ ⟨h.1 φ, h.2 φ⟩,
    fun h ↦ ⟨fun K _ _ _ φ ↦ (h φ).1, fun K _ _ _ φ ↦ (h φ).2⟩⟩

/-- Over a perfect field, `(x, Λ)` is a point of the convolution correspondence exactly when `α x`
and `Λ` are in relative position `u`, and `Λ` and `β x` are in relative position `v`. -/
theorem mem_wittIwahoriConvolution_iff_of_isField (hS : IsField S.obj)
    {q : (FunctorToTypes.prod F (FunctorToTypes.pi fun _ : Fin n ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k)).obj S} :
    q ∈ (wittIwahoriConvolution u v α β).obj S ↔
      HasChainPosition (B := 𝕎 S.obj) (K := Localization.Away (p : 𝕎 S.obj))
          (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S.obj)) u (α.app S q.1) q.2 ∧
        HasChainPosition (B := 𝕎 S.obj) (K := Localization.Away (p : 𝕎 S.obj))
          (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S.obj)) v q.2 (β.app S q.1) := by
  rw [wittIwahoriConvolution, Subfunctor.min_obj, Set.mem_inter_iff,
    mem_wittChainPositionLocus_iff_of_isField hS, mem_wittChainPositionLocus_iff_of_isField hS,
    NatTrans.comp_app_apply, NatTrans.comp_app_apply, FunctorToTypes.prod.fst_app_apply,
    FunctorToTypes.prod.snd_app_apply]

/-- **Base change of the convolution correspondence** along a natural map `f : G ⟶ F`: the
correspondence for `f ≫ α` and `f ≫ β` is the preimage of the one for `α` and `β` under the map
`(y, Λ) ↦ (f y, Λ)`. -/
@[simp]
theorem preimage_wittIwahoriConvolution (f : G ⟶ F) :
    (wittIwahoriConvolution u v α β).preimage
        (FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ f) FunctorToTypes.prod.snd) =
      wittIwahoriConvolution u v (f ≫ α) (f ≫ β) := by
  rw [wittIwahoriConvolution, wittIwahoriConvolution, Subfunctor.preimage_inf,
    preimage_wittChainPositionLocus, preimage_wittChainPositionLocus]
  simp only [← Category.assoc, FunctorToTypes.prod.lift_fst, FunctorToTypes.prod.lift_snd]

/-- Exchanging `α` and `β` inverts and exchanges the relative positions. -/
theorem wittIwahoriConvolution_inv :
    wittIwahoriConvolution v⁻¹ u⁻¹ β α = wittIwahoriConvolution u v α β := by
  rw [wittIwahoriConvolution, wittIwahoriConvolution, wittChainPositionLocus_inv,
    wittChainPositionLocus_inv, inf_comm]

variable (u v α β) in
/-- Membership in the convolution correspondence can be tested after an extension of perfect
fields. -/
theorem isFieldwiseEmbedding_wittIwahoriConvolution_ι :
    IsFieldwiseEmbedding (wittIwahoriConvolution u v α β).ι :=
  (isFieldwiseEmbedding_wittChainPositionLocus_ι _ _ _).inf
    (isFieldwiseEmbedding_wittChainPositionLocus_ι _ _ _)

end TauCeti.AffineGrassmannian
