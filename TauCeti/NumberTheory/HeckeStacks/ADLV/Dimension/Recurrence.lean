/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.IwahoriConvolution.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Iwahori
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.IwahoriConvolution.SimpleReflection
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.LengthAdditive
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection

/-!
# The dimension recurrence for affine Deligne–Lusztig loci of `GL_n`

Let `X_w(b)` be the affine Deligne–Lusztig loci of `GL_{n+1}` in the Witt vector affine flag
variety, for `w` in the Iwahori–Weyl group with length `ℓ`, over a field `k`. Let `s` be a simple
reflection of the affine Weyl group: the transposition of two adjacent indices, or the reflection
in the affine simple root. `σ` acts trivially on the Iwahori–Weyl group. This file proves the
recurrence for the dimension under the reduction method of Deligne and Lusztig:

* if `ℓ(s w s) < ℓ(w)`, then `dim X_w(b) = max (dim X_{s w}(b)) (dim X_{s w s}(b)) + 1`;
* if `ℓ(s w s) = ℓ(w)`, then `dim X_w(b) = dim X_{s w s}(b)`.

The dimension is the supremum of the transcendence degrees of the points over perfect fields
(`TauCeti.FunctorOfPoints.Perfect.dimension`), and the empty locus has dimension `⊥`. There is no
hypothesis on `b` or on `k`.

## The proof

The reduction map sends `Λ ∈ X_w(b)` to the flag `Λ'` in relative position `s` to `Λ` for which `Λ'`
and `bσ(Λ)` are in relative position `s w`. It is only defined on points over perfect fields. So we
use its graph instead, which is a subfunctor of the product of two flag varieties: for `x` and `y`
in the Iwahori–Weyl group, the *correspondence* of `x` and `y` consists of the pairs `(Λ, Λ')` such
that `Λ` and `Λ'` are in relative position `x`, and `Λ'` and `bσ(Λ)` are in relative position `y`.
On points over perfect fields, the correspondence has the following properties.

* If `ℓ(x y) = ℓ(x) + ℓ(y)`, the projection to `Λ` is a bijection onto `X_{x y}(b)`.
* If `ℓ(y x) = ℓ(y) + ℓ(x)`, the projection to `Λ'` is a bijection onto `X_{y x}(b)`.
* If `x = s` is the transposition of two adjacent indices and `ℓ(y s) < ℓ(y)`, then `Λ'` lies in
  `X_y(b)` or in `X_{y s}(b)`. The fibre over `Λ'` is contained in the affine line of the flags in
  relative position `s` to `Λ'`. It is the whole line for `Λ'` in `X_{y s}(b)`, and the line without
  one rational point for `Λ'` in `X_y(b)`.

By the first two properties, `dim X_{x y}(b) = dim X_{y x}(b)` if the lengths add up in both
products. This gives the recurrence when the length does not change, and it shows that conjugation
by an element of length zero preserves the dimension. For a transposition of two adjacent indices,
the recurrence when the length drops follows for `y = s w`, with the dimension formula for a map
whose geometric fibres have constant dimension. The reflection in the affine simple root is
conjugate to such a transposition by an element of length zero.

## Main definitions

* `TauCeti.ADLV.wittIwahoriCorrespondence`: the correspondence of `x` and `y`.

## Main results

* `TauCeti.ADLV.fst_mem_wittIwahoriLocus_of_mem_wittIwahoriCorrespondence` and
  `TauCeti.ADLV.snd_mem_wittIwahoriLocus_of_mem_wittIwahoriCorrespondence`: the images of the two
  projections of the correspondence of `x` and `y`, if the lengths add up.
* `TauCeti.ADLV.dimension_wittIwahoriCorrespondence_eq_dimension_wittIwahoriLocus_mul`,
  `TauCeti.ADLV.dimension_wittIwahoriCorrespondence_eq_dimension_wittIwahoriLocus_mul_flip` and
  `TauCeti.ADLV.dimension_wittIwahoriCorrespondence_eq_max_add_one`: the dimension of the
  correspondence in the three cases above.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_mul_comm`: cyclic shifts preserve the dimension if the
  lengths add up.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_mul_mul_inv_of_length_eq_zero`: conjugation by an element
  of length zero preserves the dimension.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_eq_max_add_one_of_lt` and
  `TauCeti.ADLV.dimension_wittIwahoriLocus_eq_of_eq`: the dimension recurrence.

## References

* P. Deligne and G. Lusztig, *Representations of reductive groups over finite fields*, Ann. of
  Math. 103 (1976), 103–161, Theorem 1.6.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, Proposition 2.5.2 and Corollary 2.5.3.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Proposition 3.3.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), 403–492.
-/

public section

open CategoryTheory Equiv Matrix SemidirectProduct TauCeti.FunctorOfPoints.Perfect
open TauCeti.CommAlgCat

namespace TauCeti.ADLV

open AffineGrassmannian GeneralLinear ProjectiveLattice

universe v w u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ### The correspondence -/

section Correspondence

variable {n : ℕ} {k : Type u} [CommRing k] {r : ℕ}
  {b : GL (Fin n) (Localization.Away (p : WittVector p k))}
  {x y : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}
  {S : PerfectFpAlgCat.{w} p k}

variable (r b x y) in
/-- **The correspondence of `x` and `y`**: the pairs `(Λ, Λ')` of flags such that `Λ` and `Λ'` are
in relative position `x`, and `Λ'` and `bσ(Λ)` are in relative position `y`, at every perfect field
point. If the lengths of `x` and `y` add up, see
`TauCeti.ADLV.fst_mem_wittIwahoriLocus_of_mem_wittIwahoriCorrespondence` and
`TauCeti.ADLV.snd_mem_wittIwahoriLocus_of_mem_wittIwahoriCorrespondence`. -/
noncomputable def wittIwahoriCorrespondence :
    Subfunctor (FunctorToTypes.prod
      (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k)
      (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k)) :=
  wittIwahoriConvolution x y (𝟙 _) (FunctorToTypes.piMap fun _ ↦ wittFrobeniusTwistHom r b)

/-- The correspondence as the convolution correspondence for the identity and the Frobenius twist
`Λ ↦ bσ(Λ)`. -/
theorem wittIwahoriCorrespondence_def : wittIwahoriCorrespondence.{w} r b x y =
    wittIwahoriConvolution x y (𝟙 _) (FunctorToTypes.piMap fun _ ↦ wittFrobeniusTwistHom r b) :=
  (rfl)

/-- A pair `(Λ, Λ')` is a point of the correspondence exactly when, at every perfect field point,
`Λ` and `Λ'` are in relative position `x`, and `Λ'` and `bσ(Λ)` are in relative position `y`. -/
@[simp↓]
theorem mem_wittIwahoriCorrespondence
    {q : (FunctorToTypes.prod
      (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k)
      (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k)).obj S} :
    q ∈ (wittIwahoriCorrespondence r b x y).obj S ↔
      ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
        HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) x
          (fun i ↦ (q.1 i).awayNatCastBaseChange (WittVector.map φ))
          (fun i ↦ (q.2 i).awayNatCastBaseChange (WittVector.map φ)) ∧
        HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) y
          (fun i ↦ (q.2 i).awayNatCastBaseChange (WittVector.map φ))
          fun i ↦ (wittFrobeniusTwist r (wittMapGL S.obj b) (q.1 i)).awayNatCastBaseChange
            (WittVector.map φ) := by
  rw [wittIwahoriCorrespondence, mem_wittIwahoriConvolution, NatTrans.id_app,
    ConcreteCategory.id_apply, piMap_wittFrobeniusTwistHom_app_apply]

/-- Over a perfect field, `(Λ, Λ')` is a point of the correspondence exactly when `Λ` and `Λ'` are
in relative position `x`, and `Λ'` and `bσ(Λ)` are in relative position `y`. -/
theorem mem_wittIwahoriCorrespondence_iff_of_isField (hS : IsField S.obj)
    {q : (FunctorToTypes.prod
      (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k)
      (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k)).obj S} :
    q ∈ (wittIwahoriCorrespondence r b x y).obj S ↔
      HasChainPosition (B := 𝕎 S.obj) (K := Localization.Away (p : 𝕎 S.obj))
          (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S.obj)) x q.1 q.2 ∧
        HasChainPosition (B := 𝕎 S.obj) (K := Localization.Away (p : 𝕎 S.obj))
          (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S.obj)) y q.2
            fun i ↦ wittFrobeniusTwist r (wittMapGL S.obj b) (q.1 i) := by
  rw [wittIwahoriCorrespondence, mem_wittIwahoriConvolution_iff_of_isField hS, NatTrans.id_app,
    ConcreteCategory.id_apply, piMap_wittFrobeniusTwistHom_app_apply]

/-- Membership in the correspondence can be tested after an extension of perfect fields. -/
theorem isFieldwiseEmbedding_wittIwahoriCorrespondence_ι :
    IsFieldwiseEmbedding (wittIwahoriCorrespondence.{w} r b x y).ι :=
  isFieldwiseEmbedding_wittIwahoriConvolution_ι _ _ _ _

end Correspondence

/-! ### The projections of the correspondence if the lengths add up -/

section LengthAdditive

variable {n : ℕ} {k : Type u} [CommRing k] {r : ℕ}
  {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))}
  {x y : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
  [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {S : PerfectFpAlgCat.{w} p k}
  {q : (FunctorToTypes.prod
    (FunctorToTypes.pi fun _ : Fin (n + 1) ↦ perfectAlgebraWittLatticeFunctor p (n + 1) k)
    (FunctorToTypes.pi fun _ : Fin (n + 1) ↦ perfectAlgebraWittLatticeFunctor p (n + 1) k)).obj S}

/-- If `ℓ(x y) = ℓ(x) + ℓ(y)`, and `(Λ, Λ')` is a point of the correspondence of `x` and `y`, then
`Λ` is a point of `X_{x y}(b)`. -/
theorem fst_mem_wittIwahoriLocus_of_mem_wittIwahoriCorrespondence
    (hxy : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (x * y)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y))
    (hq : q ∈ (wittIwahoriCorrespondence.{w} r b x y).obj S) :
    q.1 ∈ (wittIwahoriLocus.{w} r b (x * y)).obj S := by
  refine mem_wittIwahoriLocus_iff_forall_hasChainPosition.2 fun K _ _ _ φ ↦ ?_
  obtain ⟨h, h'⟩ := mem_wittIwahoriCorrespondence.1 hq φ
  exact h.mul_of_length_mul_eq h' hxy

/-- If `ℓ(y x) = ℓ(y) + ℓ(x)`, and `(Λ, Λ')` is a point of the correspondence of `x` and `y`, then
`Λ'` is a point of `X_{y x}(b)`. -/
theorem snd_mem_wittIwahoriLocus_of_mem_wittIwahoriCorrespondence
    (hyx : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (y * x)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x))
    (hq : q ∈ (wittIwahoriCorrespondence.{w} r b x y).obj S) :
    q.2 ∈ (wittIwahoriLocus.{w} r b (y * x)).obj S := by
  refine mem_wittIwahoriLocus_iff_forall_hasChainPosition.2 fun K _ _ _ φ ↦ ?_
  obtain ⟨h, h'⟩ := mem_wittIwahoriCorrespondence.1 hq φ
  simp only [awayNatCastBaseChange_wittFrobeniusTwist] at h' ⊢
  exact h'.mul_of_length_mul_eq (h.wittFrobeniusTwist r _) hyx

end LengthAdditive

/-! ### Dimensions -/

section Dimension

variable {n : ℕ} {k : Type u} [Field k] {r : ℕ}
  {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))}
  {w x y z : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
  {j : Fin n}

/-- The transposition of the indices `j` and `j + 1`, in the Iwahori–Weyl group. -/
local notation "s" => (inr (swap j.castSucc j.succ) :
  PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))

variable [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]

/-- If `ℓ(x y) = ℓ(x) + ℓ(y)`, the correspondence of `x` and `y` has the same dimension as
`X_{x y}(b)`. -/
theorem dimension_wittIwahoriCorrespondence_eq_dimension_wittIwahoriLocus_mul
    (hxy : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (x * y)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)) :
    dimension (wittIwahoriCorrespondence.{w} r b x y).toFunctor =
      dimension (wittIwahoriLocus.{w} r b (x * y)).toFunctor := by
  refine dimension_toFunctor_eq_of_bijOn FunctorToTypes.prod.fst fun T hT ↦ ⟨?_, ?_, ?_⟩
  · intro q hq
    rw [FunctorToTypes.prod.fst_app_apply]
    exact fst_mem_wittIwahoriLocus_of_mem_wittIwahoriCorrespondence hxy hq
  · intro q hq q' hq' h
    have hΛ := fst_mem_wittIwahoriLocus_of_mem_wittIwahoriCorrespondence hxy hq
    obtain ⟨T, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hT
    rw [mem_wittIwahoriLocus_iff_of_isField hT] at hΛ
    rw [mem_wittIwahoriCorrespondence_iff_of_isField hT] at hq hq'
    rw [FunctorToTypes.prod.fst_app_apply, FunctorToTypes.prod.fst_app_apply] at h
    obtain ⟨Λ, Λ'⟩ := q
    obtain ⟨M, M'⟩ := q'
    obtain rfl : Λ = M := h
    exact congrArg (Prod.mk Λ)
      ((hΛ.existsUnique_of_length_mul_eq hxy).unique hq hq')
  · intro Λ hΛ
    obtain ⟨T, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hT
    rw [mem_wittIwahoriLocus_iff_of_isField hT] at hΛ
    obtain ⟨Λ', h⟩ := hΛ.exists_of_mul
    exact ⟨(Λ, Λ'), (mem_wittIwahoriCorrespondence_iff_of_isField hT).2 h,
      FunctorToTypes.prod.fst_app_apply _⟩

/-- If `ℓ(y x) = ℓ(y) + ℓ(x)`, the correspondence of `x` and `y` has the same dimension as
`X_{y x}(b)`. -/
theorem dimension_wittIwahoriCorrespondence_eq_dimension_wittIwahoriLocus_mul_flip
    (hyx : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (y * x)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x)) :
    dimension (wittIwahoriCorrespondence.{w} r b x y).toFunctor =
      dimension (wittIwahoriLocus.{w} r b (y * x)).toFunctor := by
  refine dimension_toFunctor_eq_of_bijOn FunctorToTypes.prod.snd fun T hT ↦ ⟨?_, ?_, ?_⟩
  · intro q hq
    rw [FunctorToTypes.prod.snd_app_apply]
    exact snd_mem_wittIwahoriLocus_of_mem_wittIwahoriCorrespondence hyx hq
  · intro q hq q' hq' h
    have hΛ := snd_mem_wittIwahoriLocus_of_mem_wittIwahoriCorrespondence hyx hq
    obtain ⟨T, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hT
    rw [mem_wittIwahoriLocus_iff_of_isField hT] at hΛ
    rw [mem_wittIwahoriCorrespondence_iff_of_isField hT] at hq hq'
    rw [FunctorToTypes.prod.snd_app_apply, FunctorToTypes.prod.snd_app_apply] at h
    obtain ⟨Λ, Λ'⟩ := q
    obtain ⟨M, M'⟩ := q'
    obtain rfl : Λ' = M' := h
    exact congrArg (Prod.mk · Λ')
      ((HasChainPosition.existsUnique_wittFrobeniusTwist (A := T) hΛ hyx).unique hq hq')
  · intro Λ' hΛ'
    obtain ⟨T, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hT
    rw [mem_wittIwahoriLocus_iff_of_isField hT] at hΛ'
    obtain ⟨Λ, h, -⟩ := HasChainPosition.existsUnique_wittFrobeniusTwist (A := T) hΛ' hyx
    exact ⟨(Λ, Λ'), (mem_wittIwahoriCorrespondence_iff_of_isField hT).2 h,
      FunctorToTypes.prod.snd_app_apply _⟩

/-- **Cyclic shifts preserve the dimension if the lengths add up.** If `ℓ(x y) = ℓ(x) + ℓ(y)` and
`ℓ(y x) = ℓ(y) + ℓ(x)`, then `X_{x y}(b)` and `X_{y x}(b)` have the same dimension. In particular
one of them is empty if and only if the other is. -/
theorem dimension_wittIwahoriLocus_mul_comm
    (hxy : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (x * y)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y))
    (hyx : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (y * x)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x)) :
    dimension (wittIwahoriLocus.{w} r b (x * y)).toFunctor =
      dimension (wittIwahoriLocus.{w} r b (y * x)).toFunctor :=
  (dimension_wittIwahoriCorrespondence_eq_dimension_wittIwahoriLocus_mul hxy).symm.trans
    (dimension_wittIwahoriCorrespondence_eq_dimension_wittIwahoriLocus_mul_flip hyx)

/-- **Conjugation by an element of length zero preserves the dimension** of `X_w(b)`. -/
theorem dimension_wittIwahoriLocus_mul_mul_inv_of_length_eq_zero
    (hx : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) = 0)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    dimension (wittIwahoriLocus.{w} r b (x * w * x⁻¹)).toFunctor =
      dimension (wittIwahoriLocus.{w} r b w).toFunctor := by
  have hx' : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x⁻¹) = 0 := by
    rwa [map_inv, RootPairing.Base.iwahoriWeylLength_inv]
  have h := dimension_wittIwahoriLocus_mul_comm.{v, w} (r := r) (b := b) (x := x * w) (y := x⁻¹)
    (by rw [map_mul _ _ x⁻¹, RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _ _ hx', hx',
      add_zero])
    (by rw [map_mul _ x⁻¹, RootPairing.Base.iwahoriWeylLength_mul_of_left_eq_zero _ hx', hx',
      zero_add])
  rwa [inv_mul_cancel_left] at h

/-- **The strata of the correspondence.** Let `ℓ(y s) < ℓ(y)`, and let `z = y` or `z = y s`. The
part of the correspondence of `s` and `y` where `Λ'` lies in `X_z(b)` has dimension
`dim X_z(b) + 1`. -/
private theorem dimension_wittIwahoriCorrespondence_inf_preimage (hz : z = y ∨ z = y * s)
    (hy : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (y * s)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)) :
    dimension (wittIwahoriCorrespondence.{w} r b s y ⊓
        (wittIwahoriLocus.{w} r b z).preimage FunctorToTypes.prod.snd).toFunctor =
      dimension (wittIwahoriLocus.{w} r b z).toFunctor + 1 := by
  rw [← dimension_wittIwahoriConvolution_swap_inf_preimage
    (preservesFieldIntersections_wittIwahoriLocus r b z) (wittIwahoriLocus_def (r := r)).le hz hy]
  -- The map `(Λ, Λ') ↦ (Λ', bσ(Λ))` identifies the correspondence with a convolution.
  let Fl := FunctorToTypes.pi fun _ : Fin (n + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k
  let f := FunctorToTypes.prod.lift (FunctorToTypes.prod.snd (F := Fl) (G := Fl))
    (FunctorToTypes.prod.fst ≫ FunctorToTypes.piMap fun _ ↦ wittFrobeniusTwistHom r b)
  have hf {T} (x) : f.app T x =
      (x.2, fun i ↦ wittFrobeniusTwist r (wittMapGL T.obj b) (x.1 i)) := by
    rw [FunctorToTypes.prod.lift_app_apply, NatTrans.comp_app_apply,
      FunctorToTypes.prod.fst_app_apply, FunctorToTypes.prod.snd_app_apply]
    exact congrArg (Prod.mk x.2) (piMap_wittFrobeniusTwistHom_app_apply x.1)
  refine dimension_toFunctor_eq_of_bijOn f fun T hT ↦ ?_
  have hbij := wittFrobeniusTwist_bijective (ι := Fin (n + 1)) T.property.natCast_eq_zero r
    (wittMapGL T.obj b)
  have hmem (x) : f.app T x ∈ (wittIwahoriConvolution y s (𝟙 _)
      (FunctorToTypes.piMap fun _ ↦ wittFrobeniusTwistHom r b) ⊓
        (wittIwahoriLocus.{w} r b z).preimage FunctorToTypes.prod.fst).obj T ↔
      x ∈ (wittIwahoriCorrespondence.{w} r b s y ⊓
        (wittIwahoriLocus.{w} r b z).preimage FunctorToTypes.prod.snd).obj T := by
    rw [Subfunctor.min_obj, Subfunctor.min_obj, Set.mem_inter_iff, Set.mem_inter_iff,
      Subfunctor.preimage_obj, Subfunctor.preimage_obj, Set.mem_preimage, Set.mem_preimage,
      FunctorToTypes.prod.fst_app_apply, FunctorToTypes.prod.snd_app_apply, hf]
    refine and_congr_left' ((mem_wittIwahoriConvolution_iff_of_isField hT).trans ?_)
    obtain ⟨T, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hT
    rw [mem_wittIwahoriCorrespondence_iff_of_isField hT, and_comm, NatTrans.id_app,
      ConcreteCategory.id_apply, piMap_wittFrobeniusTwistHom_app_apply]
    exact and_congr_left' (hasChainPosition_wittFrobeniusTwist_iff r _)
  refine ⟨fun x hx ↦ (hmem x).2 hx, fun x _ x' _ h ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hf, hf] at h
    exact Prod.ext (hbij.injective.comp_left (Prod.ext_iff.1 h).2) (Prod.ext_iff.1 h).1
  · obtain ⟨Λ, hΛ⟩ := hbij.surjective.comp_left q.2
    have h : f.app T (Λ, q.1) = q := (hf _).trans (congrArg (Prod.mk q.1) hΛ)
    exact ⟨(Λ, q.1), (hmem _).1 (h.symm ▸ hq), h⟩

/-- **The dimension of the correspondence of `s` and `y` if `ℓ(y s) < ℓ(y)`**, for the transposition
`s` of two adjacent indices: it is the maximum of the dimensions of `X_y(b)` and `X_{y s}(b)`, plus
one. -/
theorem dimension_wittIwahoriCorrespondence_eq_max_add_one
    (hy : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (y * s)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)) :
    dimension (wittIwahoriCorrespondence.{w} r b s y).toFunctor =
      max (dimension (wittIwahoriLocus.{w} r b y).toFunctor)
        (dimension (wittIwahoriLocus.{w} r b (y * s)).toFunctor) + 1 := by
  let G (c : Bool) := wittIwahoriCorrespondence.{w} r b s y ⊓
    (wittIwahoriLocus.{w} r b (cond c y (y * s))).preimage FunctorToTypes.prod.snd
  have hG (c : Bool) : IsFieldwiseEmbedding (G c).ι := by
    refine isFieldwiseEmbedding_wittIwahoriCorrespondence_ι.inf ?_
    rw [wittIwahoriLocus_def, preimage_wittChainPositionLocus]
    exact isFieldwiseEmbedding_wittChainPositionLocus_ι _ _ _
  rw [dimension_toFunctor_eq_iSup hG (fun c ↦ inf_le_left) ?_, iSup_bool_eq, max_add]
  · exact congrArg₂ max (dimension_wittIwahoriCorrespondence_inf_preimage (.inl rfl) hy)
      (dimension_wittIwahoriCorrespondence_inf_preimage (.inr rfl) hy)
  · intro K hK x hx
    obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
    obtain ⟨h, h'⟩ := (mem_wittIwahoriCorrespondence_iff_of_isField hK).1 hx
    have hG (c) (h : x.2 ∈ (wittIwahoriLocus.{w} r b (cond c y (y * s))).obj _) :
        x ∈ (G c).obj _ :=
      ⟨hx, by rwa [Subfunctor.preimage_obj, Set.mem_preimage, FunctorToTypes.prod.snd_app_apply]⟩
    -- `Λ'` is in relative position `y` or `y s` to `bσ(Λ')`, as `bσ(Λ)` is in position `y`.
    obtain h | h := h'.or_mul_swap
      (PrincipalIdealRing.isMaximal_of_irreducible (WittVector.irreducible p))
      (h.wittFrobeniusTwist r _)
    · exact Set.mem_iUnion.2 ⟨true, hG true ((mem_wittIwahoriLocus_iff_of_isField hK).2 h)⟩
    · exact Set.mem_iUnion.2 ⟨false, hG false ((mem_wittIwahoriLocus_iff_of_isField hK).2 h)⟩

/-- The dimension recurrence when the length drops, for an adjacent transposition. -/
private theorem dimension_wittIwahoriLocus_eq_max_add_one_of_lt_some
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv
        (n + 1) (affineSimpleReflection n (some j) * w * affineSimpleReflection n (some j))) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w)) :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor =
      max (dimension (wittIwahoriLocus.{w} r b (affineSimpleReflection n (some j) * w)).toFunctor)
        (dimension (wittIwahoriLocus.{w} r b
          (affineSimpleReflection n (some j) * w * affineSimpleReflection n (some j))).toFunctor) +
        1 := by
  have hj : n ≠ 0 := Nat.ne_zero_of_lt j.isLt
  have hss : affineSimpleReflection n (some j) * (affineSimpleReflection n (some j) * w) = w := by
    rw [← mul_assoc, affineSimpleReflection_mul_self, one_mul]
  have h₁ := iwahoriWeylLength_affineSimpleReflection_mul_eq_or.{v} hj (some j) w
  have h₂ := iwahoriWeylLength_mul_affineSimpleReflection_eq_or.{v} hj (some j)
    (affineSimpleReflection n (some j) * w)
  have h := dimension_wittIwahoriCorrespondence_eq_dimension_wittIwahoriLocus_mul.{v, w}
    (r := r) (b := b) (iwahoriWeylLength_affineSimpleReflection_mul_of_lt.{v} (t := some j)
      (w := affineSimpleReflection n (some j) * w) (by rw [hss]; omega))
  rw [hss] at h
  rw [← h]
  rw [affineSimpleReflection_some] at h₁ h₂ hw ⊢
  exact dimension_wittIwahoriCorrespondence_eq_max_add_one (by omega)

/-- **The dimension recurrence when the length drops.** Let `s` be a simple reflection of the affine
Weyl group, possibly the affine one, and `w` an element of the Iwahori–Weyl group with
`ℓ(s w s) < ℓ(w)`, so that `ℓ(s w s) = ℓ(w) - 2`. Then `dim X_w(b)` is the maximum of
`dim X_{s w}(b)` and `dim X_{s w s}(b)`, plus one. The empty locus has dimension `⊥`. -/
theorem dimension_wittIwahoriLocus_eq_max_add_one_of_lt {t : Option (Fin n)}
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv
        (n + 1) (affineSimpleReflection n t * w * affineSimpleReflection n t)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w)) :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor =
      max (dimension (wittIwahoriLocus.{w} r b (affineSimpleReflection n t * w)).toFunctor)
        (dimension (wittIwahoriLocus.{w} r b
          (affineSimpleReflection n t * w * affineSimpleReflection n t)).toFunctor) + 1 := by
  obtain rfl | hn := eq_or_ne n 0
  · simp at hw
  -- Conjugation by an element `τ` of length zero carries `t` to an adjacent transposition.
  obtain ⟨τ, j, hτ, hj⟩ := exists_mul_affineSimpleReflection_eq_mul.{v} hn t
  have hτ' : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) τ⁻¹) = 0 := by
    rwa [map_inv, RootPairing.Base.iwahoriWeylLength_inv]
  have hlen (v) : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (τ * v * τ⁻¹)) =
        (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v) := by
    rw [map_mul, map_mul, RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _ _ hτ',
      RootPairing.Base.iwahoriWeylLength_mul_of_left_eq_zero _ hτ]
  have h₁ : affineSimpleReflection n (some j) * (τ * w * τ⁻¹) =
      τ * (affineSimpleReflection n t * w) * τ⁻¹ := by
    simp only [← mul_assoc, hj]
  have h₂ : affineSimpleReflection n (some j) * (τ * w * τ⁻¹) * affineSimpleReflection n (some j) =
      τ * (affineSimpleReflection n t * w * affineSimpleReflection n t) * τ⁻¹ := by
    have h : τ⁻¹ * affineSimpleReflection n (some j) = affineSimpleReflection n t * τ⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hj, mul_inv_cancel_right]
    rw [h₁, mul_assoc, h]
    simp only [mul_assoc]
  have key := dimension_wittIwahoriLocus_eq_max_add_one_of_lt_some.{v, w} (r := r) (b := b) (j := j)
    (w := τ * w * τ⁻¹) (by rwa [h₂, hlen, hlen])
  rw [h₂, h₁] at key
  simpa only [dimension_wittIwahoriLocus_mul_mul_inv_of_length_eq_zero hτ] using key

/-- **The dimension recurrence when the length does not change.** Let `s` be a simple reflection of
the affine Weyl group, possibly the affine one, and `w` an element of the Iwahori–Weyl group with
`ℓ(s w s) = ℓ(w)`. Then `X_w(b)` and `X_{s w s}(b)` have the same dimension. In particular one of
them is empty if and only if the other is. -/
theorem dimension_wittIwahoriLocus_eq_of_eq {t : Option (Fin n)}
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv
        (n + 1) (affineSimpleReflection n t * w * affineSimpleReflection n t)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w)) :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor =
      dimension (wittIwahoriLocus.{w} r b
        (affineSimpleReflection n t * w * affineSimpleReflection n t)).toFunctor := by
  have hl : affineSimpleReflection n t * (affineSimpleReflection n t * w) = w := by
    rw [← mul_assoc, affineSimpleReflection_mul_self, one_mul]
  have hr : w * affineSimpleReflection n t * affineSimpleReflection n t = w := by
    rw [mul_assoc, affineSimpleReflection_mul_self, mul_one]
  -- If `ℓ(t w) < ℓ(w)`, then `t w t` is a cyclic shift of `w = t (t w)`, and otherwise `w` is a
  -- cyclic shift of `t (w t)`.
  obtain h | h | h := iwahoriWeylLength_lt_or_lt_or_affineSimpleReflection_mul_eq_mul hw.le
  · have := dimension_wittIwahoriLocus_mul_comm.{v, w} (r := r) (b := b)
      (iwahoriWeylLength_affineSimpleReflection_mul_of_lt.{v} (t := t)
        (w := affineSimpleReflection n t * w) (by rwa [hl]))
      (iwahoriWeylLength_mul_affineSimpleReflection_of_lt.{v} (by rwa [hw]))
    rwa [hl] at this
  · have := dimension_wittIwahoriLocus_mul_comm.{v, w} (r := r) (b := b)
      (iwahoriWeylLength_affineSimpleReflection_mul_of_lt.{v} (t := t)
        (w := w * affineSimpleReflection n t) (by rwa [← mul_assoc, hw]))
      (iwahoriWeylLength_mul_affineSimpleReflection_of_lt.{v} (by rwa [hr]))
    rw [hr, ← mul_assoc] at this
    exact this.symm
  · rw [h, hr]

end Dimension

end TauCeti.ADLV
