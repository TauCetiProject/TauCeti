/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.IwahoriConvolution.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.FieldIntersection
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.PanelLine
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Affine
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Fiber
import TauCeti.Data.Fin.Basic
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection
import TauCeti.RingTheory.WittVector.FractionRing

/-!
# Convolution with a simple reflection in the Witt vector affine flag variety

Let `F` be a functor on perfect algebras over a field `k`, with two natural maps `α` and `β` to
tuples of `n + 1` lattices, and let `C_{y,s}` be the convolution correspondence
(`TauCeti.AffineGrassmannian.wittIwahoriConvolution`) for an element `y` of the Iwahori–Weyl group
and the transposition `s` of two adjacent indices. Its fibre over a point `x` of `F` consists of the
flags `Λ` in relative position `s` to `β x`, which form an affine line, such that `α x` and `Λ` are
in relative position `y`.

Suppose that `ℓ(y s) < ℓ(y)`. If `α x` and `β x` are in relative position `y s`, the fibre is the
whole line. If they are in relative position `y`, the fibre is the line without one point, and this
point is defined over the field of definition of `x`. In both cases the fibre has dimension one. So
if `B` is a subfunctor of `F` which preserves intersections of fields
(`TauCeti.FunctorOfPoints.Perfect.PreservesFieldIntersections`), and the relative position of `α x`
and `β x` is constant for `x` in `B`, and equal to `y` or `y s`, then the part of `C_{y,s}` over `B`
has the dimension of `B` plus one.

## Main results

* `TauCeti.AffineGrassmannian.dimension_wittIwahoriConvolution_swap_inf_preimage`: if
  `ℓ(y s) < ℓ(y)`, the dimension of the part of the convolution correspondence of `y` and `s` over a
  subfunctor of constant relative position `y` or `y s` which preserves intersections of fields.

## References

* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.5.
* P. Deligne and G. Lusztig, *Representations of reductive groups over finite fields*, Ann. of
  Math. 103 (1976), 103–161, Theorem 1.6.
-/

public section

open CategoryTheory Equiv Matrix SemidirectProduct TauCeti.FunctorOfPoints.Perfect
open TauCeti.CommAlgCat

namespace TauCeti.AffineGrassmannian

open GeneralLinear ProjectiveLattice

universe v w u

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "𝕎" => WittVector p

/-! ### Relative positions to the members of a panel -/

section Panel

variable [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {K : Type*} [CommRing K] [CharP K p] [PerfectRing K p]
  [FaithfulSMul (WittVector p K) (Localization.Away (p : WittVector p K))]
  {y z : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))} {j : Fin n}

/-- The transposition of the indices `j` and `j + 1`, in the Iwahori–Weyl group. -/
local notation "s" => (inr (swap j.castSucc j.succ) :
  PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))

/-- **The relative positions of a flag `Φ` and the members of a panel.** Let `Φ` and `g L` be flags
over a perfect ring `K` of characteristic `p`, in relative position `z`, for `z = y` or `z = y s`
with `ℓ(y s) < ℓ(y)`. Among the flags `g (1 + [t] E) s L` in relative position `s` to `g L`, over
perfect fields `T` over `K`, all but finitely many are such that `Φ` is in relative position `y` to
them. The exceptions are defined over `K`. -/
private theorem exists_finset_forall_hasChainPosition_panelChain
    {Φ : Fin (n + 1) → ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin (n + 1) → Localization.Away (p : 𝕎 K))}
    {g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 K))}
    (hz : z = y ∨ z = y * s)
    (hy : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (y * s)) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y))
    (hg : HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) z Φ
      fun i ↦ g • standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) i) :
    ∃ E : Finset K, ∀ (T : Type w) [Field T] [CharP T p] [PerfectRing T p] [Algebra K T] (t : T),
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T)) y
        (fun i ↦ (Φ i).awayNatCastBaseChange (WittVector.map (algebraMap K T)))
        (panelChain j.castSucc_lt_succ.ne (wittMapGL T g) t) ↔
      ∀ c ∈ E, t ≠ algebraMap K T c := by
  have hss : y * s * s = y := by rw [mul_assoc, ← map_mul, Equiv.swap_mul_self, map_one, mul_one]
  -- The relative positions of `Φ`, `g L` and the members of the panel, over `T`.
  have hΦ (T : Type w) [Field T] [CharP T p] [PerfectRing T p] [Algebra K T] :=
    hg.awayNatCastBaseChange (WittVector.map (algebraMap K T))
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T))
  simp only [awayNatCastBaseChange_GL_smul, ← wittMapGL_def, awayNatCastBaseChange_standardChain _ _
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 _))] at hΦ
  have hΛ (T : Type w) [Field T] [CharP T p] [PerfectRing T p] [Algebra K T] (t : T) :=
    ((hasChainPosition_swap_iff_exists_panelChain (Fin.castSucc_covBy_succ j)).2
      ⟨t, rfl⟩ : HasChainPosition _ s (fun i ↦ wittMapGL T g • standardChain
        (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T)) i) _)
  obtain rfl | rfl := hz
  · obtain ⟨Λ₀, hM, hs₀⟩ := (hss.symm ▸ hg).exists_of_mul
    rw [hasChainPosition_swap_comm] at hs₀
    obtain ⟨c, rfl⟩ :=
      (hasChainPosition_swap_iff_exists_panelChain (Fin.castSucc_covBy_succ j)).1 hs₀
    refine ⟨{c}, fun T _ _ _ _ t ↦ ?_⟩
    have hc := hM.awayNatCastBaseChange (WittVector.map (algebraMap K T))
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T))
    simp only [awayNatCastBaseChange_panelChain, ← wittMapGL_def] at hc
    simp only [Finset.mem_singleton, forall_eq]
    constructor
    · rintro h rfl
      have := h.unique hc (WittVector.irreducible p).not_isUnit
      rw [← this] at hy
      exact lt_irrefl _ hy
    · have hmax := PrincipalIdealRing.isMaximal_of_irreducible (WittVector.irreducible (k := T) p)
      exact fun ht ↦ ((hΦ T).or_mul_swap hmax (hΛ T t)).resolve_right
        fun h ↦ ht (panelChain_injective j.castSucc_lt_succ (wittMapGL T g)
          (((hΦ T).existsUnique_mul_swap hy).unique
            ⟨hΛ T t, h⟩ ⟨hΛ T _, hc⟩))
  · refine ⟨∅, fun T _ _ _ _ t ↦ iff_of_true ?_ (by simp)⟩
    simpa only [hss] using (hΦ T).mul_swap_of_lt (hΛ T t) (by rwa [hss])

end Panel

/-! ### The fibres of the correspondence -/

section Fiber

variable {k : Type u} [CommRing k] {F : PerfectFpAlgCat.{w} p k ⥤ Type w}
  {y : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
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
/-- The pairs `(x, Λ)`, for a fixed point `x` of `F` over a perfect `k`-algebra `K`, and `Λ` in the
affine line of flags in relative position `s` to a fixed flag `g L` over `K`. -/
private noncomputable def panelPair (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 K)))
    (x : F.obj ⟨.of k K, hK⟩) : PerfectFpAlgCat.affineSpace.{w} p K Unit ⟶
      perfectRestrictScalars (algebraMap k K) ⋙ FunctorToTypes.prod F (tuples p n k) where
  app T := ↾fun t ↦ ((pointHom x).app T ⟨⟩,
    (panelLine j.castSucc_lt_succ.ne g).app T t)
  naturality T T' f := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    -- Maps act on pairs componentwise, and the functor of lattices over `K` is by definition the
    -- restriction of the one over `k`. So the components agree by naturality of `pointHom` and
    -- `panelLine`.
    have h₁ := NatTrans.naturality_apply (pointHom x) f ⟨⟩
    have h₂ := NatTrans.naturality_apply (panelLine j.castSucc_lt_succ.ne g) f t
    exact Prod.ext h₁ h₂

/-- The value of `panelPair` at a point `t` of the affine line. -/
private theorem panelPair_app_apply (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 K)))
    (x : F.obj ⟨.of k K, hK⟩) {T : PerfectFpAlgCat.{w} p K} (t : Unit → T.obj) :
    (panelPair j g x).app T t = (F.map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) x,
      panelChain j.castSucc_lt_succ.ne (wittMapGL T.obj g) (t ())) :=
  congrArg₂ Prod.mk (pointHom_app_apply x T ⟨⟩) (panelLine_app_apply _ g t)

/-- The pair `(x, Λ)` determines the parameter of `Λ`. -/
private theorem panelPair_app_injective (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 K)))
    (x : F.obj ⟨.of k K, hK⟩) (T : PerfectFpAlgCat.{w} p K) :
    Function.Injective ((panelPair j g x).app T) := by
  intro t t' h
  have h := (panelPair_app_apply g x t).symm.trans (h.trans (panelPair_app_apply g x t'))
  refine panelLine_app_injective j.castSucc_lt_succ g T ?_
  exact (panelLine_app_apply _ g t).trans
    ((Prod.ext_iff.1 h).2.trans (panelLine_app_apply _ g t').symm)

end PanelPair

/-- Let `x` be a point of `F` over `K` with `β x = g L`, and `T` a perfect field over the ring `K`.
The points `(x', Λ)` over `T` of the correspondence of `y` and `s` with `x' = x` are the pairs
`(x, Λ)` with `Λ` in the affine line of flags in relative position `s` to `g L`, such that `α x` and
`Λ` are in relative position `y`. -/
private theorem mem_wittIwahoriConvolution_iff_exists_panelPair {α β : F ⟶ tuples p n k}
    {K : Type w} [CommRing K] [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)}
    [FaithfulSMul (𝕎 K) (Localization.Away (p : 𝕎 K))]
    {g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 K))} {x : F.obj ⟨.of k K, hK⟩}
    (hg : ∀ i, g • standardChain (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)) i = β.app _ x i)
    {T : PerfectFpAlgCat.{w} p K} (hT : IsField T.obj)
    {q : (FunctorToTypes.prod F (tuples p n k)).obj
      ((perfectRestrictScalars (algebraMap k K)).obj T)} :
    q ∈ (wittIwahoriConvolution y s α β).obj ((perfectRestrictScalars (algebraMap k K)).obj T) ∧
      q.1 = F.map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) x ↔
    ∃ t : Unit → T.obj, (panelPair j g x).app T t = q ∧
      HasChainPosition (B := 𝕎 T.obj) (K := Localization.Away (p : 𝕎 T.obj))
        (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T.obj)) y
        (fun i ↦ (α.app _ x i).awayNatCastBaseChange (WittVector.map (algebraMap K T.obj)))
        (panelChain j.castSucc_lt_succ.ne (wittMapGL T.obj g) (t ())) := by
  obtain ⟨T, _, _, _, _, hT', rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hT
  -- By definition, the restriction of `T` to `k` is the ring `T`. So `hT` also says that the
  -- restriction is a field (`hT₀`), and the relative positions in the description of its points are
  -- relative positions of chains over `𝕎 T`.
  have hT₀ : IsField ((perfectRestrictScalars (algebraMap k K)).obj ⟨.of K T, hT'⟩).obj := hT
  have hβ : β.app _ (F.map (perfectStructureMap (S := ⟨.of k K, hK⟩) ⟨.of K T, hT'⟩) x) =
      fun i ↦ wittMapGL T g • standardChain (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 T)) (p : 𝕎 T)) i :=
    (NatTrans.naturality_apply β _ x).trans <| (congrArg ((tuples p n k).map _)
      (funext hg).symm).trans (pi_map_perfectStructureMap_smul_standardChain
        (S := ⟨.of k K, hK⟩) ⟨.of K T, hT'⟩ g)
  have hα : α.app _ (F.map (perfectStructureMap (S := ⟨.of k K, hK⟩) ⟨.of K T, hT'⟩) x) =
      fun i ↦ (α.app _ x i).awayNatCastBaseChange (WittVector.map (algebraMap K T)) :=
    (NatTrans.naturality_apply α _ x).trans <| funext fun i ↦
      (FunctorToTypes.pi_map_apply ..).trans
        (perfectAlgebraWittLatticeFunctor_map_perfectStructureMap
          (S := ⟨.of k K, hK⟩) ⟨.of K T, hT'⟩ _)
  have hs {Λ} := (hasChainPosition_swap_comm.trans (hasChainPosition_swap_iff_exists_panelChain
    (S := T) (g := wittMapGL T g) (Λ := Λ) (Fin.castSucc_covBy_succ j)))
  obtain ⟨x', Λ⟩ := q
  refine (and_congr_left' (mem_wittIwahoriConvolution_iff_of_isField hT₀)).trans ?_
  constructor
  · rintro ⟨⟨h₁, h₂⟩, rfl⟩
    rw [hα] at h₁
    rw [hβ] at h₂
    obtain ⟨t, rfl⟩ := hs.1 h₂
    exact ⟨fun _ ↦ t, panelPair_app_apply g x _, h₁⟩
  · rintro ⟨t, ht, h⟩
    rw [panelPair_app_apply] at ht
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ht
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · rw [hα]
      exact h
    · rw [hβ]
      exact hs.2 ⟨_, rfl⟩

end Fiber

/-! ### The dimension -/

/-- **The dimension of the convolution with a simple reflection.** Let `s` be the transposition of
two adjacent indices and suppose that `ℓ(y s) < ℓ(y)`. Let `B` be a subfunctor of `F` which
preserves intersections of fields, such that `α x` and `β x` are in the same relative position `z`
for all points `x` of `B`, and `z = y` or `z = y s`. Then the part of the convolution correspondence
of `y` and `s` over `B` has dimension `dim B + 1`. -/
theorem dimension_wittIwahoriConvolution_swap_inf_preimage {k : Type u} [Field k]
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    {F : PerfectFpAlgCat.{w} p k ⥤ Type w}
    {α β : F ⟶ FunctorToTypes.pi fun _ : Fin (n + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k}
    {B : Subfunctor F} (hB : PreservesFieldIntersections B.toFunctor)
    {y z : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    {j : Fin n} (hBz : B ≤ wittChainPositionLocus z α β)
    (hz : z = y ∨ z = y * inr (swap j.castSucc j.succ))
    (hy : (diagonalRootBase.{v} n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv
        (n + 1) (y * inr (swap j.castSucc j.succ))) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)) :
    dimension (wittIwahoriConvolution y (inr (swap j.castSucc j.succ)) α β ⊓
      B.preimage FunctorToTypes.prod.fst).toFunctor = dimension B.toFunctor + 1 := by
  let C := wittIwahoriConvolution y (inr (swap j.castSucc j.succ)) α β ⊓
    B.preimage FunctorToTypes.prod.fst
  let π : C.toFunctor ⟶ B.toFunctor :=
    Subfunctor.homOfLe inf_le_right ≫ B.fromPreimage FunctorToTypes.prod.fst
  refine dimension_eq_dimension_add_of_bijOn (π := π) hB fun K _ _ _ hK x ↦ ?_
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  have hx := (mem_wittChainPositionLocus_iff_of_isField (Field.toIsField K)).1 (hBz _ x.property)
  obtain ⟨g, hg⟩ := isStandardChain_iff.1 hx.isStandardChain_right
  obtain ⟨E, hE⟩ := exists_finset_forall_hasChainPosition_panelChain.{v, w} (g := g) hz hy
    (by simpa only [hg] using hx)
  -- The fibre is parametrised by the points of the affine line which are not in `E`.
  let R := perfectRestrictScalars (p := p) (algebraMap k K)
  let q := panelPair j g x.val
  let U := (C.whiskerLeft R).preimage q
  let q' : U.toFunctor ⟶ R ⋙ C.toFunctor :=
    (C.whiskerLeft R).fromPreimage q ≫ (C.whiskerLeftToFunctorIso R).inv
  have hU {T} {t} : t ∈ U.obj T ↔ q.app T t ∈ C.obj (R.obj T) := C.mem_whiskerLeft_obj_iff R _
  have hπ {T} (c : C.toFunctor.obj T) : (π.app T c).val = c.val.1 := by
    rw [NatTrans.comp_app_apply, Subfunctor.coe_fromPreimage_app_apply, Subfunctor.homOfLe_app,
      FunctorToTypes.prod.fst_app_apply]
    simp
  have hq' {T} (t : U.toFunctor.obj T) : (q'.app T t).val = q.app T t.val :=
    (C.whiskerLeftToFunctorIso_inv_app_val R T _).trans
      (Subfunctor.coe_fromPreimage_app_apply _ _ t)
  have hq {T : PerfectFpAlgCat.{w} p K} (t : Unit → T.obj) :
      (q.app T t).1 = F.map (perfectStructureMap (S := ⟨.of k K, hK⟩) T) x.val :=
    congrArg Prod.fst (panelPair_app_apply g x.val t)
  have hqB {T : PerfectFpAlgCat.{w} p K} (t : Unit → T.obj) :
      q.app T t ∈ (B.preimage FunctorToTypes.prod.fst).obj (R.obj T) := by
    rw [Subfunctor.preimage_obj, Set.mem_preimage, FunctorToTypes.prod.fst_app_apply, hq]
    exact B.map _ x.property
  refine ⟨U.toFunctor, q', fun T hT ↦ ?_, dimension_toFunctor_eq_one_of_forall_mem_iff E ?_⟩
  · refine ⟨fun t _ ↦ mem_fiber.2 (Subtype.ext
      ((hπ _).trans ((congrArg Prod.fst (hq' t)).trans (hq t.val)))),
      fun t _ t' _ h ↦ ?_, fun c hc ↦ ?_⟩
    · exact Subtype.ext (panelPair_app_injective g x.val T
        ((hq' t).symm.trans ((congrArg Subtype.val h).trans (hq' t'))))
    · obtain ⟨t, ht, -⟩ := (mem_wittIwahoriConvolution_iff_exists_panelPair hg hT).1
        ⟨c.property.1, (hπ c).symm.trans (congrArg Subtype.val (mem_fiber.1 hc))⟩
      let t : U.toFunctor.obj T := ⟨t, hU.2 (ht ▸ c.property)⟩
      exact ⟨t, trivial, Subtype.ext ((hq' t).trans ht)⟩
  · intro T hT t
    have hmem := mem_wittIwahoriConvolution_iff_exists_panelPair (j := j) (y := y) (α := α)
      (q := q.app T t) hg hT
    obtain ⟨T, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hT
    rw [← hE T (t ())]
    refine ⟨fun h ↦ ?_, fun h ↦ hU.2 ⟨(hmem.2 ⟨t, rfl, h⟩).1, hqB t⟩⟩
    obtain ⟨t', ht', h⟩ := hmem.1 ⟨(hU.1 h).1, hq t⟩
    exact panelPair_app_injective g x.val _ ht' ▸ h

end TauCeti.AffineGrassmannian
