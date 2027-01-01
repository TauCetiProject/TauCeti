/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.IwahoriConvolution.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.FieldIntersection
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Fibration
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.DemazureProduct
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FieldIntersection
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.IwahoriConvolution.LengthAdditive
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.IwahoriConvolution.SimpleReflection
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.DemazureProduct

/-!
# Lower bounds for the fibres of the convolution map of affine flag varieties

For `u` and `v` in the Iwahori–Weyl group of `GL_(n+1)`, let `C_{u,v}` be the functor of the triples
`(Λ₁, Λ, Λ₂)` of points of the Witt vector affine flag variety such that `Λ₁` and `Λ` are in
relative position `u`, and `Λ` and `Λ₂` are in relative position `v`. The convolution map sends such
a triple to `(Λ₁, Λ₂)`. This file gives lower bounds for the dimension of its fibre over a pair in
relative position `z`, in terms of the length `ℓ`:

* if `z = u v`, the dimension is at least `(ℓ(u) + ℓ(v) - ℓ(u v)) / 2`, where the numerator is even
  (`RootPairing.Base.iwahoriWeylLength_mul_mod_two`);
* if `z` is the Demazure product `u ⋆ v`, the dimension is at least `ℓ(u) + ℓ(v) - ℓ(u ⋆ v)`.

In particular these fibres are nonempty. The results are stated for the base change
`TauCeti.AffineGrassmannian.wittIwahoriConvolution` of the convolution map along any two maps `α`
and `β` from a functor `F` on perfect `k`-algebras to tuples of lattices. They hold for the fibres
over all perfect fields, for any commutative ring `k`. If `k` is a field, let `B` be a subfunctor of
`F` which preserves intersections of fields
(`TauCeti.FunctorOfPoints.Perfect.PreservesFieldIntersections`), such that the relative position of
`α x` and `β x` is `z` for all `x` in `B`. Then the part of the correspondence over `B` has at least
the dimension of `B` plus the given bound.

## The proof

Let `s` be the transposition of two adjacent indices with `ℓ(v s) > ℓ(v)`. A flag `Λ` in the
relative positions `u` and `v s` to `α x` and `β x` is the same as a pair of flags `(Λ₁, Λ)`, with
the relative positions `u`, `v` and `s` of `α x` and `Λ`, `Λ` and `Λ₁`, and `Λ₁` and `β x`. We bound
the dimension of the pairs for which `α x` and `Λ₁` are in a suitable relative position `y`, first
choosing `Λ₁` and then `Λ`. The choice of `Λ` is bounded by induction, and the choice of `Λ₁`
contributes dimension one if `ℓ(y s) < ℓ(y)` and `z` is `y` or `y s`
(`TauCeti.AffineGrassmannian.dimension_wittIwahoriConvolution_swap_inf_preimage`), and zero for
`z = y s` in general. For `z = u v s` take `y = u v`, and for `z = u ⋆ (v s)` take `y = u ⋆ v`.
Elements of length zero are treated in the same way, and with them the affine simple reflection
(`TauCeti.GeneralLinear.iwahoriWeyl_induction_right`). To run the induction it is essential that the
base `F` is arbitrary.

## Main results

The names are in the namespace `TauCeti.AffineGrassmannian`.

* `le_dimension_fiber_wittIwahoriConvolution_of_mem_wittChainPositionLocus_mul` and
  `le_dimension_fiber_wittIwahoriConvolution_of_mem_wittChainPositionLocus_demazureMul`: the bounds
  for the fibres.
* `exists_mem_wittIwahoriConvolution_of_mem_wittChainPositionLocus_mul` and
  `exists_mem_wittIwahoriConvolution_of_mem_wittChainPositionLocus_demazureMul`: the convolution map
  is surjective over the strata of `u v` and `u ⋆ v`, on points over any perfect field.
* `dimension_add_le_dimension_wittIwahoriConvolution_of_le_wittChainPositionLocus_mul` and
  `dimension_add_le_dimension_wittIwahoriConvolution_of_le_wittChainPositionLocus_demazureMul`: the
  bounds for the correspondence over a subfunctor of constant relative position which preserves
  intersections of fields.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.4.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.5.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), 403–492.
-/

public section

open CategoryTheory Equiv Matrix SemidirectProduct TauCeti.FunctorOfPoints.Perfect
open TauCeti.CommAlgCat

namespace TauCeti.AffineGrassmannian

open GeneralLinear ProjectiveLattice

universe v w u

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "𝕎" => WittVector p

/-- The Iwahori–Weyl group of `GL_n`. -/
local notation "Wₑ[" n "]" => PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)

/-! ### Lower bounds for the dimension of the correspondence over a stratum -/

section Bound

variable {k : Type u} [Field k]

variable (p k) in
/-- `d` is a lower bound for the relative dimension of the convolution correspondence of `u` and `v`
over all functors `F` which preserve intersections of fields, with maps `α` and `β` of constant
relative position `z`: `dim F + d` is at most the dimension of the correspondence. -/
private def IsRelativeDimensionBound (u v z : Wₑ[n]) (d : ℕ) : Prop :=
  ∀ ⦃F : PerfectFpAlgCat.{w} p k ⥤ Type w⦄
    ⦃α β : F ⟶ FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k⦄,
    PreservesFieldIntersections F → ⊤ ≤ wittChainPositionLocus z α β →
      dimension F + d ≤ dimension (wittIwahoriConvolution u v α β).toFunctor

/-- In relative position `u v`, the convolution correspondence of `u` and `v` is surjective, so zero
is a lower bound for its relative dimension. -/
private theorem isRelativeDimensionBound_mul (u v : Wₑ[n]) :
    IsRelativeDimensionBound.{w} p k u v (u * v) 0 := by
  intro F α β _ hz
  rw [Nat.cast_zero, add_zero]
  refine dimension_le_of_map_surjective (Subfunctor.ι _ ≫ FunctorToTypes.prod.fst) fun x ↦ ?_
  induction x with | mk K hK x =>
  obtain ⟨Λ, h⟩ := ((mem_wittChainPositionLocus_iff_of_isField hK).1
    (hz _ (Set.mem_univ x))).exists_of_mul
  refine ⟨pointSet.mk hK ⟨(x, Λ), (mem_wittIwahoriConvolution_iff_of_isField hK).2 h⟩, ?_⟩
  rw [pointSet.map_mk, NatTrans.comp_app_apply]
  exact congrArg (pointSet.mk hK) (FunctorToTypes.prod.fst_app_apply _)

/-- Let `s` be the transposition of two adjacent indices, with `ℓ(y s) < ℓ(y)`. In
relative position `y` or `y s`, one is a lower bound for the relative dimension of the
correspondence of `y` and `s`. -/
private theorem isRelativeDimensionBound_swap
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    {y z : Wₑ[n + 1]} {j : Fin n} (hz : z = y ∨ z = y * inr (swap j.castSucc j.succ))
    (hy : (diagonalRootBase.{v} n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv
        (n + 1) (y * inr (swap j.castSucc j.succ))) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)) :
    IsRelativeDimensionBound.{w} p k y (inr (swap j.castSucc j.succ)) z 1 := by
  intro F α β hF hαβ
  have h := dimension_wittIwahoriConvolution_swap_inf_preimage (hF.of_isFieldwiseEmbedding
    (isFieldwiseEmbedding_ι_iff.2 fun _ _ _ _ _ ↦ trivial)) hαβ hz hy
  rw [inf_eq_left.2 fun _ _ _ ↦ trivial, dimension_toFunctor_top] at h
  rw [h, Nat.cast_one]

variable {F : PerfectFpAlgCat.{w} p k ⥤ Type w}
  {α β : F ⟶ FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k}
  {u v t : Wₑ[n]}

/-- The part over a subfunctor `B` of the convolution correspondence for `α` and `β` has the
dimension of the convolution correspondence for the restrictions of `α` and `β` to `B`. -/
private theorem dimension_wittIwahoriConvolution_ι_comp (B : Subfunctor F) :
    dimension (wittIwahoriConvolution u v (B.ι ≫ α) (B.ι ≫ β)).toFunctor =
      dimension (wittIwahoriConvolution u v α β ⊓
        B.preimage FunctorToTypes.prod.fst).toFunctor := by
  let Fl := FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k
  let f : FunctorToTypes.prod B.toFunctor Fl ⟶ FunctorToTypes.prod F Fl :=
    FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ B.ι) FunctorToTypes.prod.snd
  have hf {K} (q) : f.app K q = (B.ι.app K q.1, q.2) := by
    rw [FunctorToTypes.prod.lift_app_apply, NatTrans.comp_app_apply,
      FunctorToTypes.prod.fst_app_apply, FunctorToTypes.prod.snd_app_apply]
  have hmem {K} (q) : q ∈ (wittIwahoriConvolution u v (B.ι ≫ α) (B.ι ≫ β)).obj K ↔
      f.app K q ∈ (wittIwahoriConvolution u v α β).obj K := by
    rw [← preimage_wittIwahoriConvolution, Subfunctor.preimage_obj, Set.mem_preimage]
  refine dimension_toFunctor_eq_of_bijOn f fun K _ ↦ ⟨fun q hq ↦ ?_, fun q _ q' _ h ↦ ?_,
    fun q hq ↦ ?_⟩
  · rw [Subfunctor.min_obj, Set.mem_inter_iff, Subfunctor.preimage_obj, Set.mem_preimage,
      FunctorToTypes.prod.fst_app_apply]
    refine ⟨(hmem q).1 hq, ?_⟩
    rw [hf]
    exact q.1.property
  · rw [hf, hf] at h
    exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  · rw [Subfunctor.min_obj, Set.mem_inter_iff, Subfunctor.preimage_obj, Set.mem_preimage,
      FunctorToTypes.prod.fst_app_apply] at hq
    have h : f.app K (⟨q.1, hq.2⟩, q.2) = q := hf _
    exact ⟨_, (hmem _).2 (h.symm ▸ hq.1), h⟩

variable (u v t α β) in
/-- The triples `((x, Λ₁), Λ)` such that `α x` and `Λ`, `Λ` and `Λ₁`, and `Λ₁` and `β x` are in the
relative positions `u`, `v` and `t`. -/
private noncomputable def convolutionTriples :
    Subfunctor (FunctorToTypes.prod (FunctorToTypes.prod F
      (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k))
      (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k)) :=
  wittIwahoriConvolution u v (FunctorToTypes.prod.fst ≫ α) FunctorToTypes.prod.snd ⊓
    (wittChainPositionLocus t FunctorToTypes.prod.snd
      (FunctorToTypes.prod.fst ≫ β)).preimage FunctorToTypes.prod.fst

/-- If `ℓ(v t) = ℓ(v) + ℓ(t)`, a triple `((x, Λ₁), Λ)` is determined by `(x, Λ)`. So the triples
have the dimension of the correspondence of `u` and `v t`. -/
private theorem dimension_convolutionTriples
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    {α β : F ⟶ FunctorToTypes.pi fun _ : Fin (n + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k} {u v t : Wₑ[n + 1]}
    (hvt : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (v * t)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) t)) :
    dimension (convolutionTriples α β u v t).toFunctor =
      dimension (wittIwahoriConvolution u (v * t) α β).toFunctor := by
  let Fl := FunctorToTypes.pi fun _ : Fin (n + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k
  let f : FunctorToTypes.prod (FunctorToTypes.prod F Fl) Fl ⟶ FunctorToTypes.prod F Fl :=
    FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ FunctorToTypes.prod.fst)
      FunctorToTypes.prod.snd
  refine dimension_toFunctor_eq_of_bijOn f fun K hK ↦ ?_
  -- Over the pairs `(x, Λ)` such that `α x` and `Λ` are in relative position `u`, the points
  -- `((x, Λ), Λ₁)` of the convolution correspondence of `v` and `t` for `Λ` and `β x` are the
  -- triples, with the two flags exchanged.
  let e : (FunctorToTypes.prod (FunctorToTypes.prod F Fl) Fl).obj K ≃
      (FunctorToTypes.prod (FunctorToTypes.prod F Fl) Fl).obj K :=
    { toFun q := ((q.1.1, q.2), q.1.2)
      invFun q := ((q.1.1, q.2), q.1.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  have he (q) : e q = ((q.1.1, q.2), q.1.2) := rfl
  have hf (q) : f.app K q = (q.1.1, q.2) := by
    rw [FunctorToTypes.prod.lift_app_apply, NatTrans.comp_app_apply,
      FunctorToTypes.prod.fst_app_apply, FunctorToTypes.prod.fst_app_apply,
      FunctorToTypes.prod.snd_app_apply]
  have h := (bijOn_fst_wittIwahoriConvolution (F := FunctorToTypes.prod F Fl)
    (α := FunctorToTypes.prod.snd) (β := FunctorToTypes.prod.fst ≫ β) hvt hK).inter_mapsTo
      (Set.mapsTo_preimage _ ((wittChainPositionLocus u
        (FunctorToTypes.prod.fst ≫ α) FunctorToTypes.prod.snd).obj K)) Set.inter_subset_right
  rw [wittIwahoriConvolution_def (v := v * t), Subfunctor.min_obj, Set.inter_comm]
  refine (h.comp (e.bijOn fun q ↦ ?_)).congr fun q _ ↦
    (FunctorToTypes.prod.fst_app_apply _).trans (hf q).symm
  refine (Set.mem_inter_iff _ _ _).trans <| (and_congr (mem_wittIwahoriConvolution_iff_of_isField
    hK) (Set.mem_preimage.trans (mem_wittChainPositionLocus_iff_of_isField hK))).trans ?_
  simp only [convolutionTriples, Subfunctor.min_obj, Subfunctor.preimage_obj, Set.mem_inter_iff,
    Set.mem_preimage, mem_wittIwahoriConvolution_iff_of_isField hK,
    mem_wittChainPositionLocus_iff_of_isField hK, NatTrans.comp_app_apply,
    FunctorToTypes.prod.fst_app_apply, FunctorToTypes.prod.snd_app_apply, he]
  tauto

/-- A bound for the relative dimension, over a subfunctor `B` of `F` of constant relative position
`z` which preserves intersections of fields. -/
private theorem IsRelativeDimensionBound.dimension_add_le {z : Wₑ[n]} {d : ℕ}
    (h : IsRelativeDimensionBound.{w} p k u v z d) {B : Subfunctor F}
    (hB : PreservesFieldIntersections B.toFunctor) (hBz : B ≤ wittChainPositionLocus z α β) :
    dimension B.toFunctor + d ≤
      dimension (wittIwahoriConvolution u v α β ⊓
        B.preimage FunctorToTypes.prod.fst).toFunctor := by
  rw [← dimension_wittIwahoriConvolution_ι_comp]
  refine h hB ?_
  rwa [← preimage_wittChainPositionLocus, top_le_iff, Subfunctor.preimage_eq_top_iff,
    Subfunctor.range_ι]

/-- **Relative dimension bounds add up.** If `d` is a bound for `u` and `v` in relative position
`y`, `e` is a bound for `y` and `t` in relative position `z`, and `ℓ(v t) = ℓ(v) + ℓ(t)`, then
`d + e` is a bound for `u` and `v t` in relative position `z`. -/
private theorem IsRelativeDimensionBound.mul
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    {u v t y z : Wₑ[n + 1]} {d e : ℕ}
    (hd : IsRelativeDimensionBound.{w} p k u v y d) (he : IsRelativeDimensionBound.{w} p k y t z e)
    (hvt : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (v * t)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) t)) :
    IsRelativeDimensionBound.{w} p k u (v * t) z (d + e) := by
  intro F α β hF hz
  -- First choose the flag `Λ₁` between `α x` and `β x` in the relative positions `y` and `t`, and
  -- then the flag `Λ` between `α x` and `Λ₁` in the relative positions `u` and `v`. Since the
  -- lengths of `v` and `t` add up, `Λ₁` is determined by `x` and `Λ`.
  let Fl := FunctorToTypes.pi fun _ : Fin (n + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k
  let α₁ : FunctorToTypes.prod F Fl ⟶ Fl := FunctorToTypes.prod.fst ≫ α
  let β₁ : FunctorToTypes.prod F Fl ⟶ Fl := FunctorToTypes.prod.snd
  -- The pairs `(x, Λ₁)` with relative positions `y` and `t`.
  let B := wittIwahoriConvolution y t α β
  have hB : IsFieldwiseEmbedding B.ι := isFieldwiseEmbedding_wittIwahoriConvolution_ι _ _ _ _
  have hF₁ : PreservesFieldIntersections (FunctorToTypes.prod F Fl) :=
    hF.prod (.pi fun _ ↦ preservesFieldIntersections_perfectAlgebraWittLatticeFunctor p k (n + 1))
  have hle : wittIwahoriConvolution u v α₁ β₁ ⊓ B.preimage FunctorToTypes.prod.fst ≤
      convolutionTriples α β u v t :=
    inf_le_inf_left _ fun _ _ h ↦ wittIwahoriConvolution_le_right _ h
  have h₁ := hd.dimension_add_le (α := α₁) (β := β₁) (hF₁.of_isFieldwiseEmbedding hB)
    wittIwahoriConvolution_le_left
  have h₂ := (((isFieldwiseEmbedding_wittIwahoriConvolution_ι u v α₁ β₁).inf
    (hB.preimage FunctorToTypes.prod.fst)).homOfLe hle).dimension_le
  calc dimension F + (d + e : ℕ) = dimension F + e + d := by
        rw [Nat.cast_add, add_assoc, add_comm (d : WithBot ℕ∞)]
    _ ≤ dimension B.toFunctor + d := add_le_add_left (he hF hz) _
    _ ≤ _ := h₁.trans (h₂.trans_eq (dimension_convolutionTriples hvt))

variable [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]

/-- In relative position `u v`, the number `d` with `ℓ(u) + ℓ(v) = ℓ(u v) + 2 d` is a lower bound
for the relative dimension of the correspondence of `u` and `v`. -/
private theorem exists_isRelativeDimensionBound_mul (u v : Wₑ[n + 1]) :
    ∃ d, (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (u * v)) + 2 * d ∧
      IsRelativeDimensionBound.{w} p k u v (u * v) d := by
  induction v using iwahoriWeyl_induction_right.{v} (n := n) with
  | one => exact ⟨0, by simp, isRelativeDimensionBound_mul u 1⟩
  | mul_zero v τ hτ ih =>
    obtain ⟨d, hd, h⟩ := ih
    rw [← mul_assoc, map_mul _ v, map_mul _ (u * v),
      RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _ _ hτ,
      RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _ _ hτ]
    exact ⟨d, hd, h.mul (isRelativeDimensionBound_mul _ τ)
      (by
        rw [map_mul, RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _ _ hτ, hτ, add_zero])⟩
  | mul_swap v j hv ih =>
    obtain ⟨d, hd, h⟩ := ih
    have hvs := iwahoriWeylLength_mul_affineSimpleReflection_of_lt.{v} (t := some j) (w := v)
      (by rwa [affineSimpleReflection_some])
    have hs := iwahoriWeylLength_mul_affineSimpleReflection_eq_or.{v} j.pos.ne' (some j)
    rw [affineSimpleReflection_some] at hvs hs
    have h₁ := hs v
    rw [← mul_assoc]
    obtain h₂ | h₂ := hs (u * v)
    · exact ⟨d, by omega, h.mul (isRelativeDimensionBound_mul _ _) hvs⟩
    · exact ⟨d + 1, by omega, h.mul (isRelativeDimensionBound_swap (.inr rfl) (by omega)) hvs⟩

/-- In relative position the Demazure product `z = u ⋆ v`, the number `d` with
`ℓ(u) + ℓ(v) = ℓ(z) + d` is a lower bound for the relative dimension of the correspondence of `u`
and `v`. -/
private theorem exists_isRelativeDimensionBound_demazureMul (u v : Wₑ[n + 1]) :
    ∃ z d, diagonalExtendedAffineWeylGroupMulEquiv (n + 1) z =
        (diagonalRootBase.{v} n).iwahoriWeylDemazureMul
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u)
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) ∧
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) z) + d ∧
      IsRelativeDimensionBound.{w} p k u v z d := by
  induction v using iwahoriWeyl_induction_right.{v} (n := n) with
  | one => exact ⟨u * 1, 0, by simp, by simp, isRelativeDimensionBound_mul u 1⟩
  | mul_zero v τ hτ ih =>
    obtain ⟨z, d, hz, hd, h⟩ := ih
    refine ⟨z * τ, d, ?_, ?_, h.mul (isRelativeDimensionBound_mul _ τ) <| by
      rw [map_mul, RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _ _ hτ, hτ, add_zero]⟩
    · rw [map_mul, map_mul, RootPairing.Base.iwahoriWeylDemazureMul_mul_of_length_eq_zero _ _ _ hτ,
        hz]
    · rw [map_mul _ v, map_mul _ z,
        RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _ _ hτ,
        RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _ _ hτ, hd]
  | mul_swap v j hv ih =>
    obtain ⟨z, d, hz, hd, h⟩ := ih
    rw [← affineSimpleReflection_some] at hv ⊢
    have hvs := iwahoriWeylLength_mul_affineSimpleReflection_of_lt.{v} hv
    have hs := iwahoriWeylLength_mul_affineSimpleReflection_eq_or.{v} j.pos.ne' (some j)
    have h₁ := hs v
    obtain h₂ | h₂ := hs z
    · exact ⟨_, d, iwahoriWeylDemazureMul_mul_affineSimpleReflection_of_lt hz (by omega), by omega,
        h.mul (isRelativeDimensionBound_mul z _) hvs⟩
    · have hzs := isRelativeDimensionBound_swap.{v, w} (p := p) (k := k) (y := z) (j := j)
        (.inl rfl) (by rw [← affineSimpleReflection_some]; omega)
      rw [← affineSimpleReflection_some] at hzs
      exact ⟨z, d + 1, iwahoriWeylDemazureMul_mul_affineSimpleReflection_of_gt hz hv (by omega),
        by omega, h.mul hzs hvs⟩

/-- **Lower bound for the convolution correspondence over the stratum of the product.** Let `B` be a
subfunctor of `F` which preserves intersections of fields, such that `α x` and `β x` are in relative
position `u v` for all points `x` of `B`. Then the part over `B` of the convolution correspondence
of `u` and `v` has at least the dimension `dim B + (ℓ(u) + ℓ(v) - ℓ(u v)) / 2`. The numerator is
even by `RootPairing.Base.iwahoriWeylLength_mul_mod_two`, so the division is exact. -/
theorem dimension_add_le_dimension_wittIwahoriConvolution_of_le_wittChainPositionLocus_mul
    {F : PerfectFpAlgCat.{w} p k ⥤ Type w}
    {α β : F ⟶ FunctorToTypes.pi fun _ : Fin (n + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k} {B : Subfunctor F}
    (hB : PreservesFieldIntersections B.toFunctor) (u v : Wₑ[n + 1])
    (hBz : B ≤ wittChainPositionLocus (u * v) α β) :
    dimension B.toFunctor + (((diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u) +
        (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) -
        (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (u * v))) / 2 : ℕ) ≤
      dimension (wittIwahoriConvolution u v α β ⊓
        B.preimage FunctorToTypes.prod.fst).toFunctor := by
  obtain ⟨d, hd, h⟩ := exists_isRelativeDimensionBound_mul.{v} (p := p) (k := k) u v
  rw [hd, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ two_pos]
  exact h.dimension_add_le hB hBz

/-- **Lower bound for the convolution correspondence over the stratum of the Demazure product.** Let
`z` be the Demazure product of `u` and `v`, and let `B` be a subfunctor of `F` which preserves
intersections of fields, such that `α x` and `β x` are in relative position `z` for all points `x`
of `B`. Then the part over `B` of the convolution correspondence of `u` and `v` has at least the
dimension `dim B + ℓ(u) + ℓ(v) - ℓ(z)`. -/
theorem dimension_add_le_dimension_wittIwahoriConvolution_of_le_wittChainPositionLocus_demazureMul
    {F : PerfectFpAlgCat.{w} p k ⥤ Type w}
    {α β : F ⟶ FunctorToTypes.pi fun _ : Fin (n + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k} {B : Subfunctor F}
    (hB : PreservesFieldIntersections B.toFunctor) {u v z : Wₑ[n + 1]}
    (hz : diagonalExtendedAffineWeylGroupMulEquiv (n + 1) z =
      (diagonalRootBase.{v} n).iwahoriWeylDemazureMul
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u)
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v))
    (hBz : B ≤ wittChainPositionLocus z α β) :
    dimension B.toFunctor + ((diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u) +
        (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) -
        (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) z) : ℕ) ≤
      dimension (wittIwahoriConvolution u v α β ⊓
        B.preimage FunctorToTypes.prod.fst).toFunctor := by
  obtain ⟨z', d, hz', hd, h⟩ :=
    exists_isRelativeDimensionBound_demazureMul.{v} (p := p) (k := k) u v
  obtain rfl := (diagonalExtendedAffineWeylGroupMulEquiv (n + 1)).injective (hz.trans hz'.symm)
  rw [hd, Nat.add_sub_cancel_left]
  exact h.dimension_add_le hB hBz

end Bound

/-! ### Lower bounds for the dimension of the fibres -/

section Point

variable {k : Type u} [CommRing k] {F : PerfectFpAlgCat.{w} p k ⥤ Type w}
  {K : Type w} [CommRing K] [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)}

variable {α β : F ⟶ FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k}

variable (α) in
/-- The map from the one-point functor on perfect `K`-algebras to tuples of lattices given by the
value of `α` at a point `x` of `F` over `K`. By definition, the functor of lattices over `K` is the
restriction of the one over `k`. -/
private noncomputable def pointChain (x : F.obj ⟨.of k K, hK⟩) : (Functor.const _).obj PUnit ⟶
    FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{w, w} p n K :=
  pointHom x ≫ Functor.whiskerLeft (perfectRestrictScalars (algebraMap k K)) α

/-- The value of `pointChain α x` is the value of `α` at the extension of `x`. -/
private theorem pointChain_app_apply (x : F.obj ⟨.of k K, hK⟩) (T : PerfectFpAlgCat.{w} p K)
    (a : PUnit) : (pointChain α x).app T a =
      α.app _ (F.map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) x) :=
  (NatTrans.comp_app_apply (pointHom x) (Functor.whiskerLeft _ α) T a).trans
    (congrArg (α.app _) (pointHom_app_apply x T a))

end Point

section Fiber

variable {k : Type u} [CommRing k] {F : PerfectFpAlgCat.{w} p k ⥤ Type w}
  {K : Type w} [Field K] [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)}
  {α β : F ⟶ FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k}
  {u v : Wₑ[n]}

/-- The fibre of the convolution correspondence over a point `x` of `F` in `K` consists of the flags
`Λ` over perfect `K`-algebras in the relative positions `u` and `v` to the flags `α x` and `β x`
over `K`. So it has the dimension of the convolution correspondence for these two flags. -/
private theorem dimension_fiber_eq_dimension_wittIwahoriConvolution_pointChain
    (x : F.obj ⟨.of k K, hK⟩) :
    dimension (fiber (S := ⟨.of k K, hK⟩)
        ((wittIwahoriConvolution u v α β).ι ≫ FunctorToTypes.prod.fst) x).toFunctor =
      dimension (wittIwahoriConvolution u v (pointChain α x) (pointChain β x)).toFunctor := by
  let R := perfectRestrictScalars (p := p) (algebraMap k K)
  let Fl := FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{w, w} p n K
  let C := wittIwahoriConvolution u v α β
  -- The map sending a point `(x', Λ)` of the correspondence over a perfect `K`-algebra to `Λ`. Here
  -- we use that the functor of lattices over `K` is by definition the restriction of the one over
  -- `k`.
  let q : R ⋙ C.toFunctor ⟶ FunctorToTypes.prod ((Functor.const _).obj PUnit) Fl :=
    { app T := ↾fun c ↦ (⟨⟩, c.val.2)
      naturality T T' f := rfl }
  have hq {T} (c) : q.app T c = (⟨⟩, c.val.2) := rfl
  refine dimension_toFunctor_eq_of_bijOn q fun T hT ↦ ?_
  -- The restriction of `T` to `k` is the ring `T`, so it is a field.
  have hT₀ : IsField (R.obj T).obj := hT
  have hfib (c : C.toFunctor.obj (R.obj T)) : c ∈ (fiber (S := ⟨.of k K, hK⟩)
      (C.ι ≫ FunctorToTypes.prod.fst) x).obj T ↔
        c.val.1 = F.map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) x := by
    rw [mem_fiber, NatTrans.comp_app_apply, FunctorToTypes.prod.fst_app_apply, Subfunctor.ι_app]
    simp
  have hmem (Λ : Fl.obj T) : (⟨⟩, Λ) ∈
      (wittIwahoriConvolution u v (pointChain α x) (pointChain β x)).obj T ↔
        (F.map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) x, Λ) ∈ C.obj (R.obj T) := by
    refine (mem_wittIwahoriConvolution_iff_of_isField hT).trans ?_
    simp only [pointChain_app_apply]
    exact (mem_wittIwahoriConvolution_iff_of_isField (α := α) (β := β)
      (q := (F.map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) x, Λ)) hT₀).symm
  refine ⟨fun c hc ↦ ?_, fun c hc c' hc' h ↦ ?_, fun ⟨⟨⟩, Λ⟩ hΛ ↦ ?_⟩
  · rw [hq]
    refine (hmem _).2 ?_
    rw [← (hfib c).1 hc]
    exact c.property
  · rw [hq, hq] at h
    exact Subtype.ext (Prod.ext (((hfib c).1 hc).trans ((hfib c').1 hc').symm) (Prod.ext_iff.1 h).2)
  · exact ⟨⟨_, (hmem Λ).1 hΛ⟩, (hfib _).2 rfl, rfl⟩

/-- A bound for the relative dimension over perfect `K`-algebras is a lower bound for the dimension
of the fibres over the points in `K`. -/
private theorem IsRelativeDimensionBound.le_dimension_fiber {z : Wₑ[n]} {d : ℕ}
    (h : IsRelativeDimensionBound.{w} p K u v z d) {x : F.obj ⟨.of k K, hK⟩}
    (hx : x ∈ (wittChainPositionLocus z α β).obj _) :
    (d : WithBot ℕ∞) ≤ dimension (fiber (S := ⟨.of k K, hK⟩)
      ((wittIwahoriConvolution u v α β).ι ≫ FunctorToTypes.prod.fst) x).toFunctor := by
  have hz : ⊤ ≤ wittChainPositionLocus z (pointChain α x) (pointChain β x) := fun T a _ ↦ by
    have h := mem_wittChainPositionLocus.1
      ((wittChainPositionLocus z α β).map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) hx)
    rw [mem_wittChainPositionLocus, pointChain_app_apply, pointChain_app_apply]
    -- The restriction of `T` to `k` is by definition the ring `T`.
    exact h
  have h := h (PreservesFieldIntersections.const _) hz
  rw [← dimension_fiber_eq_dimension_wittIwahoriConvolution_pointChain] at h
  have h₀ : 0 ≤ dimension ((Functor.const (PerfectFpAlgCat.{w} p K)).obj PUnit.{w + 1}) :=
    dimension_nonneg_iff.2 ⟨⟨.of K K, CommAlgCat.isPerfectFpAlgebra_iff.2
      ⟨hK.perfectRing, hK.natCast_eq_zero⟩⟩, Field.toIsField K, ⟨⟨⟩⟩⟩
  exact (le_add_of_nonneg_left h₀).trans h

/-- **The convolution map is surjective over the stratum of the product.** Let `x` be a point of `F`
over a perfect field `K` such that `α x` and `β x` are in relative position `u v`. Then the fibre
over `x` has a point over `K` itself: there is a flag `Λ` over `K` such that `α x` and `Λ` are in
relative position `u`, and `Λ` and `β x` are in relative position `v`. -/
theorem exists_mem_wittIwahoriConvolution_of_mem_wittChainPositionLocus_mul
    (u v : Wₑ[n]) {x : F.obj ⟨.of k K, hK⟩}
    (hx : x ∈ (wittChainPositionLocus (u * v) α β).obj _) :
    ∃ Λ, (x, Λ) ∈ (wittIwahoriConvolution u v α β).obj _ := by
  obtain ⟨Λ, h⟩ := ((mem_wittChainPositionLocus_iff_of_isField (Field.toIsField K)).1
    hx).exists_of_mul
  exact ⟨Λ, (mem_wittIwahoriConvolution_iff_of_isField (Field.toIsField K)).2 h⟩

end Fiber

section FiberBound

variable {k : Type u} [CommRing k] {F : PerfectFpAlgCat.{w} p k ⥤ Type w}
  {α β : F ⟶ FunctorToTypes.pi fun _ : Fin (n + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k}
  {K : Type w} [Field K] [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)}
  [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]

/-- **Lower bound for the fibres over the stratum of the product.** Let `x` be a point of `F` over a
perfect field `K` such that `α x` and `β x` are in relative position `u v`. The flags `Λ` such that
`α x` and `Λ` are in relative position `u`, and `Λ` and `β x` in relative position `v`, form a
functor of dimension at least `(ℓ(u) + ℓ(v) - ℓ(u v)) / 2` on perfect `K`-algebras. In particular it
is not empty. The numerator is even by `RootPairing.Base.iwahoriWeylLength_mul_mod_two`, so the
division is exact. -/
theorem le_dimension_fiber_wittIwahoriConvolution_of_mem_wittChainPositionLocus_mul
    (u v : Wₑ[n + 1]) {x : F.obj ⟨.of k K, hK⟩}
    (hx : x ∈ (wittChainPositionLocus (u * v) α β).obj _) :
    ((((diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u) +
        (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) -
        (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (u * v))) / 2 : ℕ) : WithBot ℕ∞) ≤
      dimension (fiber (S := ⟨.of k K, hK⟩)
        ((wittIwahoriConvolution u v α β).ι ≫ FunctorToTypes.prod.fst) x).toFunctor := by
  obtain ⟨d, hd, h⟩ := exists_isRelativeDimensionBound_mul.{v} (p := p) (k := K) u v
  rw [hd, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ two_pos]
  exact h.le_dimension_fiber hx

/-- **Lower bound for the fibres over the stratum of the Demazure product.** Let `z` be the Demazure
product of `u` and `v`, and let `x` be a point of `F` over a perfect field `K` such that `α x` and
`β x` are in relative position `z`. The flags `Λ` such that `α x` and `Λ` are in relative position
`u`, and `Λ` and `β x` in relative position `v`, form a functor of dimension at least
`ℓ(u) + ℓ(v) - ℓ(z)` on perfect `K`-algebras. In particular it is not empty. -/
theorem le_dimension_fiber_wittIwahoriConvolution_of_mem_wittChainPositionLocus_demazureMul
    {u v z : Wₑ[n + 1]}
    (hz : diagonalExtendedAffineWeylGroupMulEquiv (n + 1) z =
      (diagonalRootBase.{v} n).iwahoriWeylDemazureMul
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u)
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v))
    {x : F.obj ⟨.of k K, hK⟩} (hx : x ∈ (wittChainPositionLocus z α β).obj _) :
    (((diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u) +
        (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) -
        (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) z) : ℕ) : WithBot ℕ∞) ≤
      dimension (fiber (S := ⟨.of k K, hK⟩)
        ((wittIwahoriConvolution u v α β).ι ≫ FunctorToTypes.prod.fst) x).toFunctor := by
  obtain ⟨z', d, hz', hd, h⟩ :=
    exists_isRelativeDimensionBound_demazureMul.{v} (p := p) (k := K) u v
  obtain rfl := (diagonalExtendedAffineWeylGroupMulEquiv (n + 1)).injective (hz.trans hz'.symm)
  rw [hd, Nat.add_sub_cancel_left]
  exact h.le_dimension_fiber hx

/-- **The convolution map is surjective over the stratum of the Demazure product.** Let `z` be the
Demazure product of `u` and `v`, and let `x` be a point of `F` over a perfect field `K` such that
`α x` and `β x` are in relative position `z`. Then the fibre over `x` has a point over `K` itself:
there is a flag `Λ` over `K` such that `α x` and `Λ` are in relative position `u`, and `Λ` and `β x`
are in relative position `v`. -/
theorem exists_mem_wittIwahoriConvolution_of_mem_wittChainPositionLocus_demazureMul
    {u v z : Wₑ[n + 1]}
    (hz : diagonalExtendedAffineWeylGroupMulEquiv (n + 1) z =
      (diagonalRootBase.{v} n).iwahoriWeylDemazureMul
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u)
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v))
    {x : F.obj ⟨.of k K, hK⟩} (hx : x ∈ (wittChainPositionLocus z α β).obj _) :
    ∃ Λ, (x, Λ) ∈ (wittIwahoriConvolution u v α β).obj _ := by
  obtain ⟨Λ, h⟩ := ((mem_wittChainPositionLocus_iff_of_isField (Field.toIsField K)).1
    hx).exists_of_demazureMul hz
  exact ⟨Λ, (mem_wittIwahoriConvolution_iff_of_isField (Field.toIsField K)).2 h⟩

end FiberBound

end TauCeti.AffineGrassmannian
