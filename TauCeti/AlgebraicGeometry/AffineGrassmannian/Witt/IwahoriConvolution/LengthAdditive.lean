/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.IwahoriConvolution.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.LengthAdditive

/-!
# Convolution in the Witt vector affine flag variety if the lengths add up

Let `F` be a functor on perfect `k`-algebras with two natural maps `α` and `β` to tuples of `n + 1`
lattices, and let `u` and `v` be elements of the Iwahori–Weyl group with `ℓ(u v) = ℓ(u) + ℓ(v)`. For
a point `(x, Λ)` of the convolution correspondence of `u` and `v`
(`TauCeti.AffineGrassmannian.wittIwahoriConvolution`), the flags `α x` and `β x` are in relative
position `u v`. Conversely, over a perfect field, every point `x` of `F` with this property comes
from exactly one flag `Λ`. So the correspondence has the dimension of the locus in `F` where `α x`
and `β x` are in relative position `u v`.

## Main results

The names are in the namespace `TauCeti.AffineGrassmannian`.

* `fst_mem_wittChainPositionLocus_of_mem_wittIwahoriConvolution`: the projection of the
  correspondence to `F` lands in the locus of relative position `u v`.
* `bijOn_fst_wittIwahoriConvolution`: on points over a perfect field, the projection is a bijection
  onto this locus.
* `dimension_wittIwahoriConvolution_eq_dimension_wittChainPositionLocus_mul`: the dimension of the
  correspondence.

## References

* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.5.
-/

public section

open CategoryTheory Equiv TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.AffineGrassmannian

open GeneralLinear ProjectiveLattice

universe v w u

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
  [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {u v : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}

section Points

variable {k : Type u} [CommRing k] {F : PerfectFpAlgCat.{w} p k ⥤ Type w}
  {α β : F ⟶ FunctorToTypes.pi fun _ : Fin (n + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k}
  {S : PerfectFpAlgCat.{w} p k}

/-- If `ℓ(u v) = ℓ(u) + ℓ(v)`, and `(x, Λ)` is a point of the convolution correspondence of `u` and
`v`, then `α x` and `β x` are in relative position `u v`. -/
theorem fst_mem_wittChainPositionLocus_of_mem_wittIwahoriConvolution
    (huv : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (u * v)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v))
    {q : (FunctorToTypes.prod F (FunctorToTypes.pi fun _ : Fin (n + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k)).obj S}
    (hq : q ∈ (wittIwahoriConvolution u v α β).obj S) :
    q.1 ∈ (wittChainPositionLocus (u * v) α β).obj S := by
  refine mem_wittChainPositionLocus.2 fun K _ _ _ φ ↦ ?_
  obtain ⟨h, h'⟩ := mem_wittIwahoriConvolution.1 hq φ
  exact h.mul_of_length_mul_eq h' huv

/-- **The convolution map is bijective if the lengths add up.** If `ℓ(u v) = ℓ(u) + ℓ(v)`, the
projection `(x, Λ) ↦ x` is a bijection, on points over a perfect field, between the convolution
correspondence of `u` and `v` and the points `x` such that `α x` and `β x` are in relative position
`u v`. -/
theorem bijOn_fst_wittIwahoriConvolution
    (huv : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (u * v)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v))
    (hS : IsField S.obj) :
    Set.BijOn (FunctorToTypes.prod.fst.app S) ((wittIwahoriConvolution u v α β).obj S)
      ((wittChainPositionLocus (u * v) α β).obj S) := by
  have hmem {q} (hq : q ∈ (wittIwahoriConvolution u v α β).obj S) :=
    fst_mem_wittChainPositionLocus_of_mem_wittIwahoriConvolution huv hq
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hS
  refine ⟨fun q hq ↦ ?_, fun q hq q' hq' h ↦ ?_, fun x hx ↦ ?_⟩
  · rw [FunctorToTypes.prod.fst_app_apply]
    exact hmem hq
  · have hx := (mem_wittChainPositionLocus_iff_of_isField hS).1 (hmem hq)
    rw [mem_wittIwahoriConvolution_iff_of_isField hS] at hq hq'
    rw [FunctorToTypes.prod.fst_app_apply, FunctorToTypes.prod.fst_app_apply] at h
    obtain ⟨x, Λ⟩ := q
    obtain ⟨x', Λ'⟩ := q'
    obtain rfl : x = x' := h
    exact congrArg (Prod.mk x) ((hx.existsUnique_of_length_mul_eq huv).unique hq hq')
  · obtain ⟨Λ, h⟩ := ((mem_wittChainPositionLocus_iff_of_isField hS).1 hx).exists_of_mul
    exact ⟨(x, Λ), (mem_wittIwahoriConvolution_iff_of_isField hS).2 h,
      FunctorToTypes.prod.fst_app_apply _⟩

end Points

/-- **The dimension of the convolution correspondence if the lengths add up.** If
`ℓ(u v) = ℓ(u) + ℓ(v)`, the convolution correspondence of `u` and `v` has the dimension of the locus
where `α x` and `β x` are in relative position `u v`. -/
theorem dimension_wittIwahoriConvolution_eq_dimension_wittChainPositionLocus_mul
    {k : Type u} [Field k] {F : PerfectFpAlgCat.{w} p k ⥤ Type w}
    {α β : F ⟶ FunctorToTypes.pi fun _ : Fin (n + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k}
    (huv : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (u * v)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v)) :
    dimension (wittIwahoriConvolution u v α β).toFunctor =
      dimension (wittChainPositionLocus (u * v) α β).toFunctor :=
  dimension_toFunctor_eq_of_bijOn FunctorToTypes.prod.fst fun _ hK ↦
    bijOn_fst_wittIwahoriConvolution huv hK

end TauCeti.AffineGrassmannian
