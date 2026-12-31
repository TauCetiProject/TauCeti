/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.IwahoriCoset.Polynomial
import TauCeti.GroupTheory.GroupAction.Quotient.Hom

/-!
# Changing the level of a loop flag

For closed subgroups `B ≤ P` of an affine group, forget from the inverse image of `B`
at zero to that of `P`. Over a specified loop representative the fibre consists of the
literal cosets `P(R)/B(R)`, embedded by translated constant loops. In particular this
describes the fibres for parahorics coming from finite simple roots.

The polynomial and formal projections form a pullback on actual cosets over every
coefficient algebra. This uses the comparison over the Grassmannian in
`IwahoriCoset.Polynomial` and does not require a factorization theorem for loops.
-/

public section

open CategoryTheory Opposite

universe u v w w'

noncomputable section

namespace TauCeti.AffineGrassmannian

open TauCeti.HopfAlgebra
open TauCeti.CategoryTheory (cosetPresheaf)

variable {k : Type u} [CommRing k]

section Formal

variable (H : _root_.CommHopfAlgCat.{u} k) {I J : HopfIdeal k H} (h : I ≤ J)

/-- Forget part of the reduction at zero, from the subgroup defined by `J` to the
larger subgroup defined by `I`. -/
def iwahoriCosetMap :
    iwahoriCosetPresheaf H J ⟶ iwahoriCosetPresheaf H I where
  app R := ↾(Subgroup.quotientMapOfLE (iwahoriLoopSubgroup_antitone H R.unop.unop h))
  naturality _ _ _ := by
    ext q
    induction q using Quotient.inductionOn with | _ g =>
      simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply,
        iwahoriCosetPresheaf_map_mk, Subgroup.quotientMapOfLE_apply_mk]

@[simp]
theorem iwahoriCosetMap_app_mk (R : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (g : (loopGroup k H).obj R.unop.unop) :
    (iwahoriCosetMap H h).app R (QuotientGroup.mk g) = QuotientGroup.mk g :=
  Subgroup.quotientMapOfLE_apply_mk (iwahoriLoopSubgroup_antitone H R.unop.unop h) g

@[simp]
theorem iwahoriCosetMap_refl (I : HopfIdeal k H) :
    iwahoriCosetMap H (le_refl I) = 𝟙 _ := by
  ext R q
  induction q using QuotientGroup.induction_on with | H g =>
    exact iwahoriCosetMap_app_mk H (le_refl I) R g

@[simp]
theorem iwahoriCosetMap_comp {K : HopfIdeal k H} (h' : J ≤ K) :
    iwahoriCosetMap H h' ≫ iwahoriCosetMap H h =
      iwahoriCosetMap H (h.trans h') := by
  ext R q
  induction q using QuotientGroup.induction_on with | H g =>
    simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply, iwahoriCosetMap_app_mk]

/-- For `I ≤ J`, forgetting the reduction from level `J` to level `I` commutes with every
action descending to both levels, including formal coordinate changes. -/
@[simp]
theorem iwahoriCosetMap_app_smul (R : CommAlgCat.{u} k)
    {M : Type*} [Monoid M] [MulAction M ((loopGroup k H).obj R)]
    [MulAction.QuotientAction M (iwahoriLoopSubgroup H J R)]
    [MulAction.QuotientAction M (iwahoriLoopSubgroup H I R)]
    (g : M) (q : IwahoriCoset H J R) :
    (iwahoriCosetMap H h).app (op (op R)) (g • q) =
      HSMul.hSMul (β := IwahoriCoset H I R)
        g ((iwahoriCosetMap H h).app (op (op R)) q) :=
  Subgroup.quotientMapOfLE_smul (iwahoriLoopSubgroup_antitone H R h) g q

@[simp]
theorem iwahoriCosetProjection_iwahoriCosetMap (R : CommAlgCat.{u} k)
    (q : IwahoriCoset H J R) :
    iwahoriCosetProjection H I R ((iwahoriCosetMap H h).app (op (op R)) q) =
      iwahoriCosetProjection H J R q := by
  induction q using Quotient.inductionOn with | _ g =>
    rw [iwahoriCosetMap_app_mk, iwahoriCosetProjection_mk, iwahoriCosetProjection_mk]

open TauCeti.CommHopfAlgCat (quotientPointsSubgroup)

/-- In the fibre over `gP`, a representative differs from `g` by a constant point
of `P` up to the finer level. -/
theorem iwahoriCosetMap_eq_mk_iff (R : CommAlgCat.{u} k) (g : (loopGroup k H).obj R)
    (q : IwahoriCoset H J R) :
    (iwahoriCosetMap H h).app (op (op R)) q = QuotientGroup.mk g ↔
      ∃ p : quotientPointsSubgroup H I R,
        g • constantIwahoriCoset H J R (QuotientGroup.mk p.val) = q := by
  constructor
  · induction q using Quotient.inductionOn with | _ x =>
    rw [iwahoriCosetMap_app_mk, eq_comm, QuotientGroup.eq, mem_iwahoriLoopSubgroup_iff]
    rintro ⟨a, ha, he⟩
    refine ⟨positiveLoopPreimageEvalZero H I R ⟨a, ha⟩, ?_⟩
    rw [coe_positiveLoopPreimageEvalZero_apply, constantIwahoriCoset_mk_positiveLoopEvalZero,
      he, MulAction.Quotient.smul_mk,
      smul_eq_mul, mul_inv_cancel_left]
  · rintro ⟨p, rfl⟩
    rw [iwahoriCosetMap_app_smul, constantIwahoriCoset_mk, iwahoriCosetMap_app_mk,
      MulAction.Quotient.smul_mk, smul_eq_mul]
    apply QuotientGroup.mk_mul_of_mem
    apply (mem_iwahoriLoopSubgroup_iff H I R _).mpr
    exact ⟨constantPositiveLoop k H R p.val,
      constantPositiveLoop_mem_positiveLoopPreimage (H := H) (I := I) (R := R) p.property, rfl⟩

/-- The fibre over a specified loop of the change of level `B ≤ P` is `P(R)/B(R)`.
The choice of loop specifies the translation used to identify this fibre. -/
def iwahoriCosetMapFiberEquiv (R : CommAlgCat.{u} k) (g : (loopGroup k H).obj R) :
    {q : IwahoriCoset H J R // (iwahoriCosetMap H h).app (op (op R)) q = QuotientGroup.mk g} ≃
      quotientPointsSubgroup H I R ⧸
        (quotientPointsSubgroup H J R).comap (quotientPointsSubgroup H I R).subtype := by
  let f := QuotientGroup.mapComap (quotientPointsSubgroup H I R).subtype
    (quotientPointsSubgroup H J R)
  have hf (a) : (iwahoriCosetMap H h).app (op (op R))
      (g • constantIwahoriCoset H J R (f a)) = QuotientGroup.mk g := by
    apply (iwahoriCosetMap_eq_mk_iff H h R g _).mpr
    induction a using Quotient.inductionOn with | _ p =>
      exact ⟨p, by simp only [f, QuotientGroup.mapComap_mk, Subgroup.coe_subtype]⟩
  refine (Equiv.ofBijective (fun a ↦ ⟨g • constantIwahoriCoset H J R (f a), hf a⟩)
    ⟨?_, ?_⟩).symm
  · intro a b hab
    exact QuotientGroup.injective_mapComap _ _ (constantIwahoriCoset_injective H J R
      (MulAction.injective g (congrArg Subtype.val hab)))
  · rintro ⟨q, hq⟩
    obtain ⟨p, hp⟩ := (iwahoriCosetMap_eq_mk_iff H h R g q).mp hq
    refine ⟨QuotientGroup.mk p, Subtype.ext ?_⟩
    simpa only [f, QuotientGroup.mapComap_mk, Subgroup.coe_subtype] using hp

/-- The inverse fibre coordinate translates a constant coset by the chosen loop. -/
@[simp]
theorem iwahoriCosetMapFiberEquiv_symm_coe (R : CommAlgCat.{u} k)
    (g : (loopGroup k H).obj R) (a : quotientPointsSubgroup H I R ⧸
      (quotientPointsSubgroup H J R).comap (quotientPointsSubgroup H I R).subtype) :
    dsimp% ((iwahoriCosetMapFiberEquiv H h R g).symm a).val =
      g • constantIwahoriCoset H J R (QuotientGroup.mapComap
        (quotientPointsSubgroup H I R).subtype (quotientPointsSubgroup H J R) a) := (rfl)

/-- Constant representatives give the inverse fibre coordinates. -/
@[simp]
theorem iwahoriCosetMapFiberEquiv_symm_mk_coe (R : CommAlgCat.{u} k)
    (g : (loopGroup k H).obj R) (p : quotientPointsSubgroup H I R) :
    dsimp% ((iwahoriCosetMapFiberEquiv H h R g).symm (QuotientGroup.mk p)).val =
      g • constantIwahoriCoset H J R (QuotientGroup.mk p.val) := by
  refine (iwahoriCosetMapFiberEquiv_symm_coe H h R g (QuotientGroup.mk p)).trans ?_
  simp only [QuotientGroup.mapComap_mk, Subgroup.coe_subtype]

/-- The coordinate of a translated positive representative is its reduction at zero. -/
@[simp]
theorem iwahoriCosetMapFiberEquiv_mk (R : CommAlgCat.{u} k)
    (g : (loopGroup k H).obj R) (a : positiveLoopPreimage H I R) :
    dsimp% iwahoriCosetMapFiberEquiv H h R g
      ⟨QuotientGroup.mk (g * ((positiveLoopToLoop k H).app R).hom a.val), by
        rw [iwahoriCosetMap_app_mk]
        apply QuotientGroup.mk_mul_of_mem
        exact (mem_iwahoriLoopSubgroup_iff H I R _).mpr ⟨a.val, a.property, rfl⟩⟩ =
      QuotientGroup.mk (positiveLoopPreimageEvalZero H I R a) := by
  apply (Equiv.eq_symm_apply _).mp
  apply Subtype.ext
  symm
  refine (iwahoriCosetMapFiberEquiv_symm_mk_coe H h R g
    (positiveLoopPreimageEvalZero H I R a)).trans ?_
  rw [coe_positiveLoopPreimageEvalZero_apply]
  exact (congrArg (fun x : IwahoriCoset H J R ↦ g • x)
    (constantIwahoriCoset_mk_positiveLoopEvalZero H J R a.val)).trans
      (MulAction.Quotient.smul_mk (iwahoriLoopSubgroup H J R) g _)

end Formal

section Polynomial

variable (H : _root_.CommHopfAlgCat.{v} k) {I J : HopfIdeal k H} (h : I ≤ J)

/-- Change the level of a polynomial loop flag by enlarging the subgroup at zero. -/
def polynomialIwahoriCosetMap :
    cosetPresheaf.{w'} (polynomialIwahoriIncl H J) ⟶
      cosetPresheaf.{w'} (polynomialIwahoriIncl H I) :=
  cosetPresheaf.map (𝟙 _) fun R g hg ↦ by
    rw [polynomialIwahoriIncl_app] at hg
    rw [NatTrans.id_app, GrpCat.id_apply, polynomialIwahoriIncl_app]
    -- The components of the bundled inclusions are subgroup subtype homomorphisms.
    change g ∈ (polynomialIwahoriLoopSubgroup H J R).subtype.range at hg
    change g ∈ (polynomialIwahoriLoopSubgroup H I R).subtype.range
    rw [Subgroup.range_subtype] at hg ⊢
    exact polynomialIwahoriLoopSubgroup_antitone H R h hg

@[simp]
theorem polynomialIwahoriCosetMap_app_mk (R : CommAlgCat.{w} k)
    (g : (polynomialLoopGroup k H).obj R) :
    (polynomialIwahoriCosetMap H h).app R (cosetPresheaf.mk.{w'} _ R g) =
      cosetPresheaf.mk _ R g := by
  simp [polynomialIwahoriCosetMap]

@[simp]
theorem polynomialIwahoriCosetMap_refl (I : HopfIdeal k H) :
    polynomialIwahoriCosetMap.{u, v, w, w'} H (le_refl I) = 𝟙 _ := by
  simp [polynomialIwahoriCosetMap]

@[simp]
theorem polynomialIwahoriCosetMap_comp {K : HopfIdeal k H} (h' : J ≤ K) :
    polynomialIwahoriCosetMap.{u, v, w, w'} H h' ≫ polynomialIwahoriCosetMap H h =
      polynomialIwahoriCosetMap H (h.trans h') := by
  simp [polynomialIwahoriCosetMap]

@[simp]
theorem polynomialIwahoriCosetMap_app_smul (R : CommAlgCat.{w} k)
    (g : (polynomialLoopGroup k H).obj R)
    (q : (cosetPresheaf.{w'} (polynomialIwahoriIncl H J)).obj R) :
    (polynomialIwahoriCosetMap H h).app R (g • q) =
      g • (polynomialIwahoriCosetMap H h).app R q := by
  unfold polynomialIwahoriCosetMap
  simpa only [NatTrans.id_app, GrpCat.id_apply] using
    cosetPresheaf.map_app_smul (𝟙 _) _ R g q

@[simp]
theorem polynomialIwahoriCosetProjection_polynomialIwahoriCosetMap (R : CommAlgCat.{w} k)
    (q : (cosetPresheaf.{w'} (polynomialIwahoriIncl H J)).obj R) :
    (polynomialIwahoriCosetProjection H I).app R ((polynomialIwahoriCosetMap H h).app R q) =
      (polynomialIwahoriCosetProjection H J).app R q := by
  induction q using cosetPresheaf.induction_on with | h g =>
    rw [polynomialIwahoriCosetMap_app_mk, polynomialIwahoriCosetProjection_app_mk,
      polynomialIwahoriCosetProjection_app_mk]

end Polynomial

variable (H : _root_.CommHopfAlgCat.{u} k) {I J : HopfIdeal k H} (h : I ≤ J)

/-- Expanding a polynomial flag commutes with changing level. -/
theorem iwahoriCosetMap_polynomialIwahoriCosetToIwahoriCoset (R : CommAlgCat.{u} k)
    (x : (cosetPresheaf.{0} (polynomialIwahoriIncl H J)).obj R) :
    (iwahoriCosetMap H h).app (op (op R)) ((polynomialIwahoriCosetToIwahoriCoset H J).app R x) =
      (polynomialIwahoriCosetToIwahoriCoset H I).app R
        ((polynomialIwahoriCosetMap H h).app R x) := by
  induction x using cosetPresheaf.induction_on with | h g =>
    rw [polynomialIwahoriCosetMap_app_mk, polynomialIwahoriCosetToIwahoriCoset_app_mk,
      polynomialIwahoriCosetToIwahoriCoset_app_mk, iwahoriCosetMap_app_mk]

/-- **Change of level is cartesian under polynomial expansion.** Every formal refinement
of the expansion of a polynomial flag comes from a unique polynomial refinement. -/
theorem existsUnique_polynomialIwahoriCoset_of_map_eq (R : CommAlgCat.{u} k)
    (p : (cosetPresheaf.{0} (polynomialIwahoriIncl H I)).obj R)
    (q : IwahoriCoset H J R)
    (hq : (iwahoriCosetMap H h).app (op (op R)) q =
      (polynomialIwahoriCosetToIwahoriCoset H I).app R p) :
    ∃! x : (cosetPresheaf.{0} (polynomialIwahoriIncl H J)).obj R,
      (polynomialIwahoriCosetMap H h).app R x = p ∧
        (polynomialIwahoriCosetToIwahoriCoset H J).app R x = q := by
  obtain ⟨x, ⟨_, hx⟩, _⟩ := existsUnique_polynomialIwahoriCoset H J R
    ((polynomialIwahoriCosetProjection H I).app R p) q (by
      rw [← iwahoriCosetProjection_iwahoriCosetMap H h, hq,
        iwahoriCosetProjection_polynomialIwahoriCosetToIwahoriCoset])
  refine ⟨x, ⟨?_, hx⟩, fun y hy ↦
    polynomialIwahoriCosetToIwahoriCoset_app_injective H J R (hy.2.trans hx.symm)⟩
  apply polynomialIwahoriCosetToIwahoriCoset_app_injective H I R
  rw [← iwahoriCosetMap_polynomialIwahoriCosetToIwahoriCoset, hx, hq]

end TauCeti.AffineGrassmannian
