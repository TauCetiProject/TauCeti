/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Iwahori
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.PanelLine
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Affine
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Fiber
import TauCeti.Data.Fin.Basic
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.LengthAdditive
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection
import TauCeti.RingTheory.WittVector.FractionRing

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
  `TauCeti.ADLV.dimension_wittIwahoriLocus_eq_of_eq`: the dimension recurrence. The lower bound for
  `dim X_w(b)` that it gives when the length drops is
  `TauCeti.ADLV.natCast_add_one_le_dimension_wittIwahoriLocus_of_lt`.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_eq_of_twistedReduces` and
  `TauCeti.ADLV.exists_natCast_le_dimension_wittIwahoriLocus_of_twistedReduces`: along a reduction
  of `w` to `y` by conjugations, the dimension is constant if the length is, and in general
  `dim X_y(b) + (ℓ(w) - ℓ(y)) / 2 ≤ dim X_w(b)`.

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

/-! ### Chains over a perfect field -/

section Field

variable {n : ℕ} [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {K : Type*} [Field K] [CharP K p] [PerfectRing K p] {r : ℕ}
  {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p K))}
  {v z : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))} {k : Fin n}

/-- The transposition of the indices `k` and `k + 1`, in the Iwahori–Weyl group. -/
local notation "s" => (inr (swap k.castSucc k.succ) :
  PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))

/-- **The fibre over a flag `Φ = g L` in `X_z(b)`**, for `z = v` or `z = v s` with `ℓ(v s) < ℓ(v)`.
Among the flags `g (1 + [t] E) s L` in relative position `s` to `Φ`, over extensions `T` of `K`, all
but finitely many `Λ` satisfy that `Φ` and `bσ(Λ)` are in relative position `v`. The exceptions are
defined over `K`. -/
private theorem exists_finset_forall_hasChainPosition_panelChain
    {g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 K))}
    (hz : z = v ∨ z = v * s)
    (hv : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (v * s)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v))
    (hg : HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) z
      (fun i ↦ g • standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) i)
      fun i ↦ wittFrobeniusTwist r b
        (g • standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) i)) :
    ∃ E : Finset K, ∀ (T : Type w) [Field T] [CharP T p] [PerfectRing T p] [Algebra K T] (t : T),
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T)) v
        (fun i ↦ wittMapGL T g • standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T)) i)
        (fun i ↦ wittFrobeniusTwist r (wittMapGL T b)
          (panelChain k.castSucc_lt_succ.ne (wittMapGL T g) t i)) ↔
      ∀ c ∈ E, t ≠ algebraMap K T c := by
  have hss : v * s * s = v := by rw [mul_assoc, ← map_mul, Equiv.swap_mul_self, map_one, mul_one]
  -- The flags `Φ = g L` and `bσ(Φ)`, and `Φ` and `Λ`, over `T`.
  have hΦ (T : Type w) [Field T] [CharP T p] [PerfectRing T p] [Algebra K T] :=
    hg.awayNatCastBaseChange (WittVector.map (algebraMap K T))
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T))
  simp only [awayNatCastBaseChange_wittFrobeniusTwist, awayNatCastBaseChange_GL_smul,
    ← wittMapGL_def, awayNatCastBaseChange_standardChain _ _
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 _))] at hΦ
  have hΛ (T : Type w) [Field T] [CharP T p] [PerfectRing T p] [Algebra K T] (t : T) :=
    ((hasChainPosition_swap_iff_exists_panelChain (Fin.castSucc_covBy_succ k)).2
      ⟨t, rfl⟩ : HasChainPosition _ s (fun i ↦ wittMapGL T g • standardChain
        (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T)) i) _)
  obtain rfl | rfl := hz
  · have hlen := iwahoriWeylLength_mul_affineSimpleReflection_of_lt.{v} (t := some k) (w := z * s)
      (by rwa [affineSimpleReflection_some, hss])
    rw [affineSimpleReflection_some] at hlen
    obtain ⟨Λ₀, ⟨hs₀, hM⟩, -⟩ := (hss.symm ▸ hg).existsUnique_wittFrobeniusTwist hlen
    rw [hasChainPosition_swap_comm] at hs₀
    obtain ⟨c, rfl⟩ :=
      (hasChainPosition_swap_iff_exists_panelChain (Fin.castSucc_covBy_succ k)).1 hs₀
    refine ⟨{c}, fun T _ _ _ _ t ↦ ?_⟩
    have hc := hM.awayNatCastBaseChange (WittVector.map (algebraMap K T))
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T))
    simp only [awayNatCastBaseChange_wittFrobeniusTwist, awayNatCastBaseChange_panelChain,
      awayNatCastBaseChange_GL_smul, ← wittMapGL_def, awayNatCastBaseChange_standardChain _ _
        (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T))] at hc
    simp only [Finset.mem_singleton, forall_eq]
    constructor
    · rintro h rfl
      have := h.unique hc (WittVector.irreducible p)
      rw [← this] at hv
      exact lt_irrefl _ hv
    · have hmax := PrincipalIdealRing.isMaximal_of_irreducible (WittVector.irreducible (k := T) p)
      exact fun ht ↦ ((hΦ T).or_mul_swap hmax ((hΛ T t).wittFrobeniusTwist r _)).resolve_right
        fun h ↦ ht (panelChain_injective k.castSucc_lt_succ (wittMapGL T g)
          (((hss.symm ▸ hΦ T).existsUnique_wittFrobeniusTwist hlen).unique
            ⟨hasChainPosition_swap_comm.1 (hΛ T t), h⟩ ⟨hasChainPosition_swap_comm.1 (hΛ T _), hc⟩))
  · refine ⟨∅, fun T _ _ _ _ t ↦ iff_of_true ?_ (by simp)⟩
    simpa only [hss] using
      (hΦ T).mul_swap_of_lt ((hΛ T t).wittFrobeniusTwist r _) (by rwa [hss])

end Field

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
  wittChainPositionLocus x FunctorToTypes.prod.fst FunctorToTypes.prod.snd ⊓
    wittChainPositionLocus y FunctorToTypes.prod.snd
      (FunctorToTypes.prod.fst ≫ FunctorToTypes.piMap fun _ ↦ wittFrobeniusTwistHom r b)

/-- The correspondence as the intersection of two loci of a relative position. -/
theorem wittIwahoriCorrespondence_def : wittIwahoriCorrespondence.{w} r b x y =
    wittChainPositionLocus x FunctorToTypes.prod.fst FunctorToTypes.prod.snd ⊓
      wittChainPositionLocus y FunctorToTypes.prod.snd
        (FunctorToTypes.prod.fst ≫ FunctorToTypes.piMap fun _ ↦ wittFrobeniusTwistHom r b) :=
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
  rw [wittIwahoriCorrespondence, Subfunctor.min_obj, Set.mem_inter_iff, mem_wittChainPositionLocus,
    mem_wittChainPositionLocus, NatTrans.comp_app_apply, piMap_wittFrobeniusTwistHom_app_apply,
    FunctorToTypes.prod.fst_app_apply, FunctorToTypes.prod.snd_app_apply]
  exact ⟨fun h K _ _ _ φ ↦ ⟨h.1 φ, h.2 φ⟩,
    fun h ↦ ⟨fun K _ _ _ φ ↦ (h φ).1, fun K _ _ _ φ ↦ (h φ).2⟩⟩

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
  rw [wittIwahoriCorrespondence, Subfunctor.min_obj, Set.mem_inter_iff,
    mem_wittChainPositionLocus_iff_of_isField hS, mem_wittChainPositionLocus_iff_of_isField hS,
    NatTrans.comp_app_apply, piMap_wittFrobeniusTwistHom_app_apply,
    FunctorToTypes.prod.fst_app_apply, FunctorToTypes.prod.snd_app_apply]

/-- Membership in the correspondence can be tested after an extension of perfect fields. -/
theorem isFieldwiseEmbedding_wittIwahoriCorrespondence_ι :
    IsFieldwiseEmbedding (wittIwahoriCorrespondence.{w} r b x y).ι :=
  (isFieldwiseEmbedding_wittChainPositionLocus_ι _ _ _).inf
    (isFieldwiseEmbedding_wittChainPositionLocus_ι _ _ _)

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

/-! ### The correspondence for an adjacent transposition -/

section SimpleReflection

variable {n : ℕ} {k : Type u} [CommRing k] {r : ℕ}
  {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))}
  {y z : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
  {j : Fin n}

/-- The transposition of the indices `j` and `j + 1`, in the Iwahori–Weyl group. -/
local notation "s" => (inr (swap j.castSucc j.succ) :
  PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))

variable (p n k) in
/-- The functor of tuples of `n + 1` lattices, which contains the affine flag variety. -/
private noncomputable abbrev tuples : PerfectFpAlgCat.{w} p k ⥤ Type w :=
  FunctorToTypes.pi fun _ : Fin (n + 1) ↦ perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k

section PanelPair

variable {K : Type w} [CommRing K] [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)}

variable (j) in
/-- The pairs `(Λ, Φ)`, for `Λ` in the affine line of flags in relative position `s` to a fixed flag
`Φ = g L` over a perfect `k`-algebra `K`. -/
private noncomputable def panelPair (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 K)))
    (Φ : (tuples p n k).obj ⟨.of k K, hK⟩) : PerfectFpAlgCat.affineSpace.{w} p K Unit ⟶
      perfectRestrictScalars (algebraMap k K) ⋙
        FunctorToTypes.prod (tuples p n k) (tuples p n k) where
  app T := ↾fun t ↦ ((panelLine j.castSucc_lt_succ.ne g).app T t,
    (tuples p n k).map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) Φ)
  naturality T T' f := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    have h := NatTrans.naturality_apply (panelLine j.castSucc_lt_succ.ne g) f t
    -- Maps act on pairs componentwise, and the functor of lattices over `K` is by definition the
    -- restriction of the one over `k`. So the first components agree by naturality of `panelLine`.
    refine Prod.ext h ?_
    exact (congrArg (fun φ ↦ (tuples p n k).map φ Φ) (perfectStructureMap_comp_map
      (S := ⟨.of k K, hK⟩) f).symm).trans (Functor.map_comp_apply _ _ _ _)

/-- The value of `panelPair` at a point `t` of the affine line. -/
private theorem panelPair_app_apply (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 K)))
    (Φ : (tuples p n k).obj ⟨.of k K, hK⟩) {T : PerfectFpAlgCat.{w} p K} (t : Unit → T.obj) :
    (panelPair j g Φ).app T t = (panelChain j.castSucc_lt_succ.ne (wittMapGL T.obj g) (t ()),
      (tuples p n k).map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) Φ) :=
  congrArg (Prod.mk · _) (panelLine_app_apply _ g t)

/-- The pair `(Λ, Φ)` determines the parameter of `Λ`. -/
private theorem panelPair_app_injective (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 K)))
    (Φ : (tuples p n k).obj ⟨.of k K, hK⟩) (T : PerfectFpAlgCat.{w} p K) :
    Function.Injective ((panelPair j g Φ).app T) := by
  intro t t' h
  have h := (panelPair_app_apply g Φ t).symm.trans (h.trans (panelPair_app_apply g Φ t'))
  refine panelLine_app_injective j.castSucc_lt_succ g T ?_
  exact (panelLine_app_apply _ g t).trans
    ((Prod.ext_iff.1 h).1.trans (panelLine_app_apply _ g t').symm)

end PanelPair

/-- Let `Φ = g L` be a point of `X_z(b)` over `K`, and `T` a perfect extension field of `K`. The
points `(Λ, Λ')` over `T` of the stratum of the correspondence with `Λ' = Φ` are the pairs
`(Λ, Φ)` with `Λ` in the affine line of flags in relative position `s` to `Φ`, such that `Φ` and
`bσ(Λ)` are in relative position `y`. -/
private theorem mem_inf_preimage_iff_exists_panelPair
    {K : Type w} [Field K] [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)}
    {g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 K))} {Φ : (tuples p n k).obj ⟨.of k K, hK⟩}
    (hg : ∀ i, g • standardChain (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)) i = Φ i)
    (hΦ : Φ ∈ (wittIwahoriLocus.{w} r b z).obj ⟨.of k K, hK⟩) {T : PerfectFpAlgCat.{w} p K}
    (hT : IsField T.obj)
    {x : (FunctorToTypes.prod (tuples p n k) (tuples p n k)).obj
      ((perfectRestrictScalars (algebraMap k K)).obj T)} :
    x ∈ (wittIwahoriCorrespondence.{w} r b s y ⊓ (wittIwahoriLocus.{w} r b z).preimage
        FunctorToTypes.prod.snd).obj ((perfectRestrictScalars (algebraMap k K)).obj T) ∧
      x.2 = (tuples p n k).map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) Φ ↔
    ∃ t : Unit → T.obj, (panelPair j g Φ).app T t = x ∧
      HasChainPosition (B := 𝕎 T.obj) (K := Localization.Away (p : 𝕎 T.obj))
        (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T.obj)) y
        (fun i ↦ wittMapGL T.obj g • standardChain
          (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T.obj)) i)
        (fun i ↦ wittFrobeniusTwist r (wittMapGL T.obj (wittMapGL K b))
          (panelChain j.castSucc_lt_succ.ne (wittMapGL T.obj g) (t ()) i)) := by
  obtain ⟨T, _, _, _, _, hT', rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hT
  -- By definition, the restriction of `T` to `k` is the ring `T` with this `k`-algebra structure.
  -- So `hT` also says that the restriction is a field (`hT₀`), and the relative positions in the
  -- description of its points are relative positions of chains over `𝕎 T`.
  let : Algebra k T := Algebra.compHom T (algebraMap k K)
  have : IsScalarTower k K T := .of_algebraMap_eq' rfl
  have hΦT := (congrArg ((tuples p n k).map _) (funext hg).symm).trans
    (pi_map_perfectStructureMap_smul_standardChain (S := ⟨.of k K, hK⟩) ⟨.of K T, hT'⟩ g)
  have hbT : wittMapGL T (wittMapGL K b) = wittMapGL T b := by
    rw [wittMapGL_def T (k := K)]
    exact map_wittMapGL (IsScalarTower.toAlgHom k K T) b
  have hT₀ : IsField ((perfectRestrictScalars (algebraMap k K)).obj ⟨.of K T, hT'⟩).obj := hT
  have hsnd (h : x.2 = (tuples p n k).map (perfectStructureMap (S := ⟨.of k K, hK⟩) _) Φ) :
      x ∈ ((wittIwahoriLocus.{w} r b z).preimage FunctorToTypes.prod.snd).obj _ := by
    rw [Subfunctor.preimage_obj, Set.mem_preimage, FunctorToTypes.prod.snd_app_apply, h]
    exact (wittIwahoriLocus.{w} r b z).map _ hΦ
  obtain ⟨Λ, Λ'⟩ := x
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨h, -⟩, hΛ'⟩
    obtain rfl := hΛ'.trans hΦT
    obtain ⟨h₁, h₂⟩ := (mem_wittIwahoriCorrespondence_iff_of_isField hT₀).1 h
    obtain ⟨t, rfl⟩ := (hasChainPosition_swap_iff_exists_panelChain (S := T)
      (Fin.castSucc_covBy_succ j)).1 (hasChainPosition_swap_comm.1 h₁)
    refine ⟨fun _ ↦ t, (panelPair_app_apply g Φ _).trans (congrArg (Prod.mk _) hΦT), ?_⟩
    rw [hbT]
    exact h₂
  · rintro ⟨t, ht, h⟩
    rw [panelPair_app_apply, hΦT] at ht
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ht
    rw [hbT] at h
    refine ⟨⟨(mem_wittIwahoriCorrespondence_iff_of_isField hT₀).2 ⟨hasChainPosition_swap_comm.1
      ((hasChainPosition_swap_iff_exists_panelChain (S := T) (Fin.castSucc_covBy_succ j)).2
        ⟨_, rfl⟩), h⟩, hsnd hΦT.symm⟩, hΦT.symm⟩

end SimpleReflection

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
  let C := wittIwahoriCorrespondence.{w} r b s y ⊓
    (wittIwahoriLocus.{w} r b z).preimage FunctorToTypes.prod.snd
  let π : C.toFunctor ⟶ (wittIwahoriLocus.{w} r b z).toFunctor :=
    Subfunctor.homOfLe inf_le_right ≫
      (wittIwahoriLocus.{w} r b z).fromPreimage FunctorToTypes.prod.snd
  refine dimension_eq_dimension_add_of_bijOn (π := π)
    (preservesFieldIntersections_wittIwahoriLocus r b z) fun K _ _ _ hK Φ ↦ ?_
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  have hΦ := (mem_wittIwahoriLocus_iff_of_isField (Field.toIsField K)).1 Φ.property
  obtain ⟨g, hg⟩ := isStandardChain_iff.1 hΦ.isStandardChain_left
  obtain ⟨E, hE⟩ := exists_finset_forall_hasChainPosition_panelChain.{v, w} (g := g) hz hy
    (b := wittMapGL K b) (r := r) (by simpa only [hg] using hΦ)
  -- The fibre is parametrised by the points of the affine line which are not in `E`.
  let R := perfectRestrictScalars (p := p) (algebraMap k K)
  let q := panelPair j g Φ.val
  let U := (C.whiskerLeft R).preimage q
  let q' : U.toFunctor ⟶ R ⋙ C.toFunctor :=
    (C.whiskerLeft R).fromPreimage q ≫ (C.whiskerLeftToFunctorIso R).inv
  have hU {T} {t} : t ∈ U.obj T ↔ q.app T t ∈ C.obj (R.obj T) := C.mem_whiskerLeft_obj_iff R _
  have hπ {T} (x : C.toFunctor.obj T) : (π.app T x).val = x.val.2 := by
    rw [NatTrans.comp_app_apply, Subfunctor.coe_fromPreimage_app_apply,
      FunctorToTypes.prod.snd_app_apply]
    -- The inclusion `Subfunctor.homOfLe` does not change the underlying element.
    rfl
  have hq' {T} (t : U.toFunctor.obj T) : (q'.app T t).val = q.app T t.val :=
    (C.whiskerLeftToFunctorIso_inv_app_val R T _).trans
      (Subfunctor.coe_fromPreimage_app_apply _ _ t)
  have hq {T : PerfectFpAlgCat.{w} p K} (t : Unit → T.obj) :
      (q.app T t).2 = (tuples p n k).map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) Φ.val :=
    congrArg Prod.snd (panelPair_app_apply g Φ.val t)
  refine ⟨U.toFunctor, q', fun T hT ↦ ?_, dimension_toFunctor_eq_one_of_forall_mem_iff E ?_⟩
  · refine ⟨fun t _ ↦ mem_fiber.2 (Subtype.ext
      ((hπ _).trans ((congrArg Prod.snd (hq' t)).trans (hq t.val)))),
      fun t _ t' _ h ↦ ?_, fun x hx ↦ ?_⟩
    · exact Subtype.ext (panelPair_app_injective g Φ.val T
        ((hq' t).symm.trans ((congrArg Subtype.val h).trans (hq' t'))))
    · obtain ⟨t, ht, -⟩ := (mem_inf_preimage_iff_exists_panelPair hg Φ.property hT).1
        ⟨x.property, (hπ x).symm.trans (congrArg Subtype.val (mem_fiber.1 hx))⟩
      let t : U.toFunctor.obj T := ⟨t, hU.2 (ht ▸ x.property)⟩
      exact ⟨t, trivial, Subtype.ext ((hq' t).trans ht)⟩
  · intro T hT t
    have hmem := mem_inf_preimage_iff_exists_panelPair (j := j) (y := y) (x := q.app T t) hg
      Φ.property hT
    obtain ⟨T, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hT
    rw [← hE T (t ())]
    refine ⟨fun h ↦ ?_, fun h ↦ hU.2 (hmem.2 ⟨t, rfl, h⟩).1⟩
    obtain ⟨t', ht', h⟩ := hmem.1 ⟨hU.1 h, hq t⟩
    exact panelPair_app_injective g Φ.val _ ht' ▸ h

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

/-- **A lower bound for the dimension when the length drops.** Let `s` be a simple reflection of the
affine Weyl group, possibly the affine one, and `w` an element of the Iwahori–Weyl group with
`ℓ(s w s) < ℓ(w)`. If a natural number `d` is at most `dim X_{s w}(b)` or at most
`dim X_{s w s}(b)`, then `d + 1 ≤ dim X_w(b)`. -/
theorem natCast_add_one_le_dimension_wittIwahoriLocus_of_lt {t : Option (Fin n)}
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv
        (n + 1) (affineSimpleReflection n t * w * affineSimpleReflection n t)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w))
    {d : ℕ} (hd : (d : WithBot ℕ∞) ≤
        dimension (wittIwahoriLocus.{w} r b (affineSimpleReflection n t * w)).toFunctor ∨
      (d : WithBot ℕ∞) ≤ dimension (wittIwahoriLocus.{w} r b
        (affineSimpleReflection n t * w * affineSimpleReflection n t)).toFunctor) :
    ((d + 1 : ℕ) : WithBot ℕ∞) ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor := by
  rw [dimension_wittIwahoriLocus_eq_max_add_one_of_lt hw, Nat.cast_add, Nat.cast_one]
  gcongr
  exact le_max_iff.2 hd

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

/-- **Reductions that preserve the length preserve the dimension.** Suppose that `w` is carried to
`y` by conjugations with simple reflections of the affine Weyl group, none of which increases the
length, and that `ℓ(w) ≤ ℓ(y)`, so that all of them preserve the length. Then `X_w(b)` and `X_y(b)`
have the same dimension. -/
theorem dimension_wittIwahoriLocus_eq_of_twistedReduces
    (h : (MonoidHom.id _).TwistedReduces
      (fun w ↦ (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w))
      (affineSimpleReflection n) w y)
    (hle : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) ≤
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)) :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor =
      dimension (wittIwahoriLocus.{w} r b y).toFunctor := by
  rw [MonoidHom.twistedReduces_iff_reflTransGen] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head w w' hstep hred ih =>
    have hred := (MonoidHom.twistedReduces_iff_reflTransGen.2 hred).length_le
    obtain ⟨t, rfl, ht⟩ := MonoidHom.twistedReductionStep_iff.1 hstep
    rw [← ih (ht.trans hle)]
    simp only [MonoidHom.id_apply, inv_affineSimpleReflection] at ht hred ⊢
    exact dimension_wittIwahoriLocus_eq_of_eq (ht.antisymm (hle.trans hred))

/-- **Lower bounds for the dimension along reductions.** Suppose that `w` is carried to `y` by
conjugations with simple reflections of the affine Weyl group, none of which increases the length.
Then `dim X_y(b) + (ℓ(w) - ℓ(y)) / 2 ≤ dim X_w(b)`: for every natural number `d ≤ dim X_y(b)` there
is a natural number `d' ≤ dim X_w(b)` with `2 d + ℓ(w) ≤ 2 d' + ℓ(y)`. -/
theorem exists_natCast_le_dimension_wittIwahoriLocus_of_twistedReduces
    (h : (MonoidHom.id _).TwistedReduces
      (fun w ↦ (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w))
      (affineSimpleReflection n) w y)
    {d : ℕ} (hd : (d : WithBot ℕ∞) ≤ dimension (wittIwahoriLocus.{w} r b y).toFunctor) :
    ∃ d' : ℕ, (d' : WithBot ℕ∞) ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor ∧
      2 * d + (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) ≤
        2 * d' + (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y) := by
  rw [MonoidHom.twistedReduces_iff_reflTransGen] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨d, hd, le_rfl⟩
  | @head w w' hstep _ ih =>
    obtain ⟨d', hd', hle⟩ := ih
    obtain ⟨t, rfl, ht⟩ := MonoidHom.twistedReductionStep_iff.1 hstep
    simp only [MonoidHom.id_apply, inv_affineSimpleReflection] at ht hd' hle
    obtain heq | hlt := ht.eq_or_lt
    · exact ⟨d', hd'.trans_eq (dimension_wittIwahoriLocus_eq_of_eq heq).symm, heq ▸ hle⟩
    · -- The length drops by two, and the dimension by at least one.
      have hn : n ≠ 0 := by
        rintro rfl
        simp at hlt
      have h₁ := iwahoriWeylLength_affineSimpleReflection_mul_eq_or.{v} hn t w
      have h₂ := iwahoriWeylLength_mul_affineSimpleReflection_eq_or.{v} hn t
        (affineSimpleReflection n t * w)
      exact ⟨d' + 1, natCast_add_one_le_dimension_wittIwahoriLocus_of_lt hlt (.inr hd'), by omega⟩

end Dimension

end TauCeti.ADLV
