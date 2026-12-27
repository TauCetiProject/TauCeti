/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Bialgebra.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Augmentation
import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Quotient
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Product

/-!
# The largest central split torus of an affine group

Let `G = Spec H` be an affine group of finite type over a field `k`. Among the closed subgroups of
`G` which are central and split tori over `k` there is a largest one, the **split centre** `A_G` of
`G`. It is cut out by the Hopf ideal `TauCeti.FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H`,
the least Hopf ideal of `H` whose closed subgroup is a central split torus.

The product of two central split tori is again one: it is the image of the product homomorphism
`S × T → G`, which factors through the centre of `G`, and a quotient of a split torus is a split
torus. A largest one exists because the ranks are bounded. Every character of a central split torus
`S` has a positive power which extends to `G`, so the rank of `S` is at most the rank of the group
`X*_k(G)` of characters of `G`.

Neither smoothness nor connectedness of `G` is needed, and `k` may have any characteristic. For the
restriction `X*_k(G) → X*(A_G)` the image has finite index; it is injective when `G` is connected
and reductive, in characteristic zero
(`TauCeti.reductiveCommHopfAlgProperty.mapGroupLike_mkQuotient_splitCenterDefiningIdeal_injective`).

## Main declarations

* `TauCeti.HopfIdeal.IsCentralSplitTorus`: a Hopf ideal cuts out a central split torus.
* `TauCeti.HopfIdeal.IsCentralSplitTorus.exists_le_le`: two central split tori lie in a common one.
* `TauCeti.HopfIdeal.isCentralSplitTorus_ker`: the image of a split torus under a homomorphism with
  central image is a central split torus.
* `TauCeti.FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal`: the Hopf ideal cutting out the
  largest central split torus, with
  `TauCeti.FiniteTypeCommHopfAlgCat.isLeast_splitCenterDefiningIdeal`.
* `TauCeti.FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal_eq_centerDefiningIdeal_iff`: `A_G` is
  the centre of `G` exactly when the centre is a split torus.
* `TauCeti.FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal_eq_bot_iff`: `A_G = G` exactly when `G`
  is a split torus.
* `TauCeti.FiniteTypeCommHopfAlgCat.finite_quotient_range_mapGroupLike_splitCenterDefiningIdeal`:
  the restriction `X*_k(G) → X*(A_G)` has finite cokernel.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, pp. 15-16.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace HopfIdeal

/-- A Hopf ideal of `H` cuts out a **central split torus** of `G = Spec H`: the closed subgroup it
defines is central in `G` and is a split torus over `k`. -/
structure IsCentralSplitTorus (I : HopfIdeal k H) : Prop where
  /-- The closed subgroup is central. -/
  isCentral : I.IsCentral
  /-- The closed subgroup is a split torus. -/
  splitTorus : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)

variable (H) in
/-- The trivial subgroup is a central split torus, of rank zero. -/
theorem isCentralSplitTorus_augmentation : (augmentation k H).IsCentralSplitTorus where
  isCentral := CommHopfAlgCat.isCentral_augmentation H.obj
  splitTorus := (splitTorusCommHopfAlgProperty k).prop_of_iso (quotientAugmentationIso H).symm
    (splitTorusCommHopfAlgProperty_trivial k)

/-- **The image of a split torus in the centre is a central split torus.** Let `f : H → K` be the
coordinate map of a homomorphism from a split torus to `G = Spec H` which factors through the
centre of `G`. The image of the homomorphism, cut out by the kernel of `f`, is a central split
torus. -/
theorem isCentralSplitTorus_ker {K : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hK : splitTorusCommHopfAlgProperty k K) (f : H.obj ⟶ K.obj)
    (hf : (HopfIdeal.ker f.hom).IsCentral) : (HopfIdeal.ker f.hom).IsCentralSplitTorus where
  isCentral := hf
  splitTorus := by
    have hle : (HopfIdeal.ker f.hom).toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom :=
      (ker_toIdeal f.hom).le
    refine hK.of_injective (ObjectProperty.homMk (CommHopfAlgCat.liftQuotient _ f hle)) ?_
    refine (injective_iff_map_eq_zero (CommHopfAlgCat.liftQuotient _ f hle).hom).2 fun x hx ↦ ?_
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ x
    rw [CommHopfAlgCat.liftQuotient_mk] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem_ker f.hom).2 hx)

namespace IsCentralSplitTorus

variable {I J : HopfIdeal k H}

/-- **Two central split tori lie in a common central split torus**, namely their product. -/
theorem exists_le_le (hI : I.IsCentralSplitTorus) (hJ : J.IsCentralSplitTorus) :
    ∃ L : HopfIdeal k H, L.IsCentralSplitTorus ∧ L ≤ I ∧ L ≤ J := by
  -- Multiplication `S × T → Z → G` through the centre `Z`, in coordinates.
  let Z := CommHopfAlgCat.centerDefiningIdeal H.obj
  have hZ : Z.IsCentral := CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj
  have : Coalgebra.IsCocomm k (_root_.CommHopfAlgCat.quotient H.obj Z) := hZ.isCocomm_quotient
  let p := (_root_.CommHopfAlgCat.quotientMapOfLe H.obj
    ((CommHopfAlgCat.centerDefiningIdeal_le_iff H.obj I).2 hI.isCentral)).hom
  let q := (_root_.CommHopfAlgCat.quotientMapOfLe H.obj
    ((CommHopfAlgCat.centerDefiningIdeal_le_iff H.obj J).2 hJ.isCentral)).hom
  let m : H →ₐc[k] (H ⧸ I.toIdeal) ⊗[k] (H ⧸ J.toIdeal) :=
    ((Bialgebra.TensorProduct.map p q).comp
      (Bialgebra.comulBialgHom k (_root_.CommHopfAlgCat.quotient H.obj Z))).comp
        (_root_.CommHopfAlgCat.mkQuotient H.obj Z).hom
  have hp (h : H) : p ((_root_.CommHopfAlgCat.mkQuotient H.obj Z).hom h) =
      Ideal.Quotient.mk I.toIdeal h := _root_.CommHopfAlgCat.quotientMapOfLe_mk H.obj _ h
  have hq (h : H) : q ((_root_.CommHopfAlgCat.mkQuotient H.obj Z).hom h) =
      Ideal.Quotient.mk J.toIdeal h := _root_.CommHopfAlgCat.quotientMapOfLe_mk H.obj _ h
  -- The two factors are recovered from the product by the counits.
  have hl (h : H) : TensorProduct.rid k _ ((Coalgebra.counit (R := k)).lTensor _ (m h)) =
      Ideal.Quotient.mk I.toIdeal h := by
    have key (x) : (Coalgebra.counit (R := k)).lTensor _ (Bialgebra.TensorProduct.map p q x) =
        TensorProduct.map (p : _ →ₗ[k] _) LinearMap.id
          ((Coalgebra.counit (R := k)).lTensor _ x) := by
      induction x with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        rw [Bialgebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
          TensorProduct.map_tmul, CoalgHomClass.counit_comp_apply]
        rfl
    refine (congrArg _ ((key _).trans (congrArg _ (Coalgebra.lTensor_counit_comul _)))).trans ?_
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply, one_smul]
    exact hp h
  have hr (h : H) : TensorProduct.lid k _ ((Coalgebra.counit (R := k)).rTensor _ (m h)) =
      Ideal.Quotient.mk J.toIdeal h := by
    have key (x) : (Coalgebra.counit (R := k)).rTensor _ (Bialgebra.TensorProduct.map p q x) =
        TensorProduct.map LinearMap.id (q : _ →ₗ[k] _)
          ((Coalgebra.counit (R := k)).rTensor _ x) := by
      induction x with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        rw [Bialgebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          TensorProduct.map_tmul, CoalgHomClass.counit_comp_apply]
        rfl
    refine (congrArg _ ((key _).trans (congrArg _ (Coalgebra.rTensor_counit_comul _)))).trans ?_
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply, one_smul]
    exact hq h
  have hker : Z ≤ HopfIdeal.ker m := fun h hh ↦ (mem_ker m).2 <| by
    have : (_root_.CommHopfAlgCat.mkQuotient H.obj Z).hom h = 0 :=
      (_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj Z h).2 hh
    simp only [m, BialgHom.comp_apply, this, map_zero]
  refine ⟨HopfIdeal.ker m, isCentralSplitTorus_ker
    (hI.splitTorus.tensorProduct k _ _ hJ.splitTorus) (_root_.CommHopfAlgCat.ofHom m)
    (hZ.mono hker), fun h hh ↦ ?_, fun h hh ↦ ?_⟩
  · refine Ideal.Quotient.eq_zero_iff_mem.1 ((hl h).symm.trans ?_)
    exact (congrArg _ ((congrArg _ ((mem_ker m).1 hh)).trans (map_zero _))).trans (map_zero _)
  · refine Ideal.Quotient.eq_zero_iff_mem.1 ((hr h).symm.trans ?_)
    exact (congrArg _ ((congrArg _ ((mem_ker m).1 hh)).trans (map_zero _))).trans (map_zero _)

/-- The coordinate algebra of a central split torus is spanned by the characters of the torus. -/
theorem span_groupLike_eq_top (hI : I.IsCentralSplitTorus) :
    Submodule.span k (Set.range (GroupLike.val (R := k) (A := H ⧸ I.toIdeal))) = ⊤ :=
  Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1 <|
    (DiagonalizableGroup.groupLikeSpannedProperty_iff k _).1 (hI.splitTorus.groupLikeSpanned k _)

/-- **Every character of a central split torus has a positive power which extends to the ambient
group.** -/
theorem exists_mapGroupLike_eq_pow (hI : I.IsCentralSplitTorus) (ψ : GroupLike k (H ⧸ I.toIdeal)) :
    ∃ n, 0 < n ∧ ∃ χ : GroupLike k H,
      (Bialgebra.Quotient.mkBialgHom I.toIdeal).mapGroupLike χ = ψ ^ n :=
  BialgHom.exists_mapGroupLike_eq_pow (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal)
    (by rw [kerOfSurjective_mkBialgHom]; exact hI.isCentral) hI.span_groupLike_eq_top ψ

/-- The characters of a central split torus form a free abelian group. -/
theorem free_additive_groupLike (hI : I.IsCentralSplitTorus) :
    Module.Free ℤ (Additive (GroupLike k (H ⧸ I.toIdeal))) :=
  CommHopfAlgCat.free_additive_groupLike (_root_.CommHopfAlgCat.quotient H.obj I)
    (hI.splitTorus.torus.geometricallyReduced k _) (hI.splitTorus.torus.geometricallyConnected k _)

/-- **The restriction of characters to a central split torus has finite cokernel.** -/
theorem finite_quotient_range_mapGroupLike (hI : I.IsCentralSplitTorus) :
    Finite (GroupLike k (H ⧸ I.toIdeal) ⧸
      (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal).mapGroupLike.range) := by
  have : Group.FG (GroupLike k (H ⧸ I.toIdeal)) := inferInstance
  refine CommGroup.finite_of_fg_isMulTorsion _ fun x ↦ ?_
  obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨n, hn, χ, hχ⟩ := hI.exists_mapGroupLike_eq_pow ψ
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨χ, hχ⟩⟩

/-- A central split torus containing another one of at least the same rank is equal to it. The rank
is expressed through the real vector spaces `a_S` of the tori. -/
private theorem eq_of_le_of_finrank_le (hI : I.IsCentralSplitTorus) (hJ : J.IsCentralSplitTorus)
    (hle : J ≤ I) (hrank : Module.finrank ℝ (RealCharacterSpace k (H ⧸ J.toIdeal)) ≤
      Module.finrank ℝ (RealCharacterSpace k (H ⧸ I.toIdeal))) : J = I := by
  let φ := (_root_.CommHopfAlgCat.quotientMapOfLe H.obj hle).hom
  have hφ : Function.Injective (RealCharacterSpace.map φ) :=
    RealCharacterSpace.map_injective_of_forall_exists_pow fun ψ ↦ by
      obtain ⟨n, hn, χ, hχ⟩ := hI.exists_mapGroupLike_eq_pow ψ
      refine ⟨n, hn, (Bialgebra.Quotient.mkBialgHom J.toIdeal).mapGroupLike χ, hχ ▸ ?_⟩
      refine GroupLike.val_injective ?_
      rw [BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike]
      exact _root_.CommHopfAlgCat.quotientMapOfLe_mk H.obj hle _
  have hsurj : Function.Surjective (RealCharacterSpace.map φ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective hφ) hrank)).1 hφ
  have := hJ.free_additive_groupLike
  refine (_root_.CommHopfAlgCat.quotientMapOfLe_injective_iff H.obj hle).1 <|
    BialgHom.injective_of_mapGroupLike_injective φ hJ.span_groupLike_eq_top
      ((injective_iff_map_eq_one _).2 fun χ hχ ↦ ?_) linearIndep_groupLikeVal
  refine RealCharacterSpace.forall_apply_eq_zero_iff.1 fun b ↦ ?_
  obtain ⟨a, rfl⟩ := hsurj b
  rw [RealCharacterSpace.map_apply, hχ, RealCharacterSpace.apply_one]

end IsCentralSplitTorus

variable (H) in
/-- **There is a largest central split torus**: among the Hopf ideals of `H` which cut out central
split tori there is a least one. -/
theorem exists_isLeast_isCentralSplitTorus :
    ∃ I : HopfIdeal k H, IsLeast {I | I.IsCentralSplitTorus} I := by
  let rank (I : HopfIdeal k H) := Module.finrank ℝ (RealCharacterSpace k (H ⧸ I.toIdeal))
  -- The ranks of the central split tori are bounded by the rank of the characters of `G`.
  have hbdd : BddAbove (rank '' {I | I.IsCentralSplitTorus}) := by
    refine ⟨Module.finrank ℝ (RealCharacterSpace k H), ?_⟩
    rintro _ ⟨I, hI, rfl⟩
    exact LinearMap.finrank_le_finrank_of_injective <|
      RealCharacterSpace.map_injective_of_forall_exists_pow hI.exists_mapGroupLike_eq_pow
  obtain ⟨I, hI, hmax⟩ := Nat.sSup_mem
    (Set.Nonempty.image rank ⟨_, isCentralSplitTorus_augmentation H⟩) hbdd
  refine ⟨I, hI, fun J hJ ↦ ?_⟩
  obtain ⟨L, hL, hLI, hLJ⟩ := IsCentralSplitTorus.exists_le_le hI hJ
  exact (hI.eq_of_le_of_finrank_le hL hLI
    ((le_csSup hbdd ⟨L, hL, rfl⟩).trans_eq hmax.symm)).symm.trans_le hLJ

end HopfIdeal

namespace FiniteTypeCommHopfAlgCat

variable (H)

/-- The Hopf ideal cutting out the **split centre** `A_G` of `G = Spec H`: the largest closed
subgroup of `G` which is central and a split torus over `k`. -/
noncomputable def splitCenterDefiningIdeal : HopfIdeal k H :=
  (HopfIdeal.exists_isLeast_isCentralSplitTorus H).choose

/-- The split centre is the largest central split torus. -/
theorem isLeast_splitCenterDefiningIdeal :
    IsLeast {I : HopfIdeal k H | I.IsCentralSplitTorus} (splitCenterDefiningIdeal H) :=
  (HopfIdeal.exists_isLeast_isCentralSplitTorus H).choose_spec

/-- The split centre is a central split torus. -/
theorem isCentralSplitTorus_splitCenterDefiningIdeal :
    (splitCenterDefiningIdeal H).IsCentralSplitTorus :=
  (isLeast_splitCenterDefiningIdeal H).1

variable {H}

/-- Every central split torus lies in the split centre. -/
theorem splitCenterDefiningIdeal_le {I : HopfIdeal k H} (hI : I.IsCentralSplitTorus) :
    splitCenterDefiningIdeal H ≤ I :=
  (isLeast_splitCenterDefiningIdeal H).2 hI

/-- The split centre is determined by being the largest central split torus. -/
theorem eq_splitCenterDefiningIdeal_iff {I : HopfIdeal k H} :
    I = splitCenterDefiningIdeal H ↔ IsLeast {J : HopfIdeal k H | J.IsCentralSplitTorus} I :=
  ⟨fun h ↦ h ▸ isLeast_splitCenterDefiningIdeal H,
    fun h ↦ h.unique (isLeast_splitCenterDefiningIdeal H)⟩

/-- The split centre lies in the centre. -/
theorem centerDefiningIdeal_le_splitCenterDefiningIdeal :
    CommHopfAlgCat.centerDefiningIdeal H.obj ≤ splitCenterDefiningIdeal H :=
  (CommHopfAlgCat.centerDefiningIdeal_le_iff H.obj _).2
    (isCentralSplitTorus_splitCenterDefiningIdeal H).isCentral

/-- **The split centre is the whole centre exactly when the centre is a split torus.** -/
theorem splitCenterDefiningIdeal_eq_centerDefiningIdeal_iff :
    splitCenterDefiningIdeal H = CommHopfAlgCat.centerDefiningIdeal H.obj ↔
      splitTorusCommHopfAlgProperty k (quotient H (CommHopfAlgCat.centerDefiningIdeal H.obj)) :=
  ⟨fun h ↦ h ▸ (isCentralSplitTorus_splitCenterDefiningIdeal H).splitTorus,
    fun h ↦ (splitCenterDefiningIdeal_le
      ⟨CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj, h⟩).antisymm
        centerDefiningIdeal_le_splitCenterDefiningIdeal⟩

/-- **The split centre of `G` is all of `G` exactly when `G` is a split torus.** -/
theorem splitCenterDefiningIdeal_eq_bot_iff :
    splitCenterDefiningIdeal H = ⊥ ↔ splitTorusCommHopfAlgProperty k H := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_bot_iff.1 (splitCenterDefiningIdeal_le ⟨?_, ?_⟩)⟩
  · exact (splitTorusCommHopfAlgProperty k).prop_of_iso (quotientBotIso H)
      (h ▸ (isCentralSplitTorus_splitCenterDefiningIdeal H).splitTorus)
  · exact HopfIdeal.isCentral_bot_iff_isCocomm.2 (h.torus.isCocomm k H)
  · exact (splitTorusCommHopfAlgProperty k).prop_of_iso (quotientBotIso H).symm h

variable (H) in
/-- **The restriction `X*_k(G) → X*(A_G)` of characters to the split centre has finite
cokernel.** -/
theorem finite_quotient_range_mapGroupLike_splitCenterDefiningIdeal :
    Finite (GroupLike k (H ⧸ (splitCenterDefiningIdeal H).toIdeal) ⧸
      (Bialgebra.Quotient.mkBialgHom (R := k)
        (splitCenterDefiningIdeal H).toIdeal).mapGroupLike.range) :=
  (isCentralSplitTorus_splitCenterDefiningIdeal H).finite_quotient_range_mapGroupLike

end FiniteTypeCommHopfAlgCat

end TauCeti
