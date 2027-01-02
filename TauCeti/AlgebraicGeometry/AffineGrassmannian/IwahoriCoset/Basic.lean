/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Preimage
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Basic
import TauCeti.GroupTheory.GroupAction.Quotient.Hom
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Iwahori cosets and the fibre over the positive-loop coset

For an affine group `G` and a closed subgroup `B`, let `I` be the inverse image of `B`
under evaluation at zero on positive loops. This file constructs the presheaf of literal
left cosets `LG/I`. Its subfunctor of cosets admitting a positive-loop representative is
naturally `G/B`: reduction gives one direction, and constant loops give the inverse.
The projection to literal positive-loop cosets has precisely this subfunctor as its
identity fibre. Translation describes the fibre over any loop coset as well.

All coefficient algebras are allowed, including nonreduced algebras. Laurent series use
the coefficientwise algebra structure `HahnSeries.instAlgebra`, as do the loop-group APIs.
These are pointwise coset statements, before sheafification.

The construction uses the preimage API of `LoopGroup.Preimage` and the homogeneous quotient
presheaf of `Fppf.Quotient.Homogeneous.Basic`. For the geometric interpretation see
Pappas–Rapoport, *Twisted loop groups and their affine flag varieties*, §1.b, and
Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.4.
-/

public section

open CategoryTheory Opposite WithConv

universe u

noncomputable section

-- Match the coefficientwise algebra used by the loop-group functors.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.AffineGrassmannian

open TauCeti.HopfAlgebra

variable {k : Type u} [CommRing k] (H : _root_.CommHopfAlgCat.{u} k) (J : HopfIdeal k H)

/-- The image in `LG(R)` of the inverse image of `B(R)` under reduction at zero. -/
noncomputable def iwahoriLoopSubgroup (R : CommAlgCat.{u} k) :
    Subgroup ((loopGroup k H).obj R) :=
  (positiveLoopPreimage H J R).map ((positiveLoopToLoop k H).app R).hom

/-- A loop belongs to the Iwahori subgroup exactly when it is the image of a positive
loop whose reduction belongs to the closed subgroup. -/
theorem mem_iwahoriLoopSubgroup_iff (R : CommAlgCat.{u} k)
    (g : (loopGroup k H).obj R) :
    g ∈ iwahoriLoopSubgroup H J R ↔
      ∃ a ∈ positiveLoopPreimage H J R, ((positiveLoopToLoop k H).app R).hom a = g :=
  Iff.rfl

/-- Enlarging the defining ideal shrinks the level subgroup in the loop group. -/
theorem iwahoriLoopSubgroup_antitone (R : CommAlgCat.{u} k) :
    Antitone fun J : HopfIdeal k H ↦ iwahoriLoopSubgroup H J R := by
  intro I J hIJ g hg
  obtain ⟨a, ha, rfl⟩ := (mem_iwahoriLoopSubgroup_iff H J R g).mp hg
  exact (mem_iwahoriLoopSubgroup_iff H I R _).mpr
    ⟨a, positiveLoopPreimage_antitone H R hIJ ha, rfl⟩

/-- The literal left cosets of the Iwahori subgroup in the loop group. -/
abbrev IwahoriCoset (R : CommAlgCat.{u} k) :=
  (loopGroup k H).obj R ⧸ iwahoriLoopSubgroup H J R

/-- Inclusion into loops detects membership in the preimage subgroup. -/
@[simp]
theorem positiveLoopToLoop_mem_iwahoriLoopSubgroup (R : CommAlgCat.{u} k)
    (a : WithConv (H →ₐ[k] PowerSeries R)) :
    dsimp% ((positiveLoopToLoop k H).app R).hom a ∈ iwahoriLoopSubgroup H J R ↔
      a ∈ positiveLoopPreimage H J R :=
  Subgroup.mem_map_iff_mem (positiveLoopToLoop_app_injective k H R)

/-- Coefficient maps carry the Iwahori subgroup into the Iwahori subgroup. -/
theorem map_mem_iwahoriLoopSubgroup {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    {a : (loopGroup k H).obj R} (ha : a ∈ iwahoriLoopSubgroup H J R) :
    (loopGroup k H).map f a ∈ iwahoriLoopSubgroup H J S := by
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨(positiveLoopGroup k H).map f b,
    mapValue_mem_positiveLoopPreimage f.hom hb,
    NatTrans.naturality_apply (positiveLoopToLoop k H) f b⟩

/-- The presheaf of literal left Iwahori cosets on affine `k`-algebras. -/
-- Implicit transparency identifies sections with native cosets when matching API lemmas,
-- without making the map implementation reducible to simp.
@[expose, implicit_reducible]
noncomputable def iwahoriCosetPresheaf : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ Type u where
  obj R := IwahoriCoset H J R.unop.unop
  map f := ↾Quotient.map' ((loopGroup k H).map f.unop.unop) (fun a b hab ↦ by
    apply QuotientGroup.leftRel_apply.mpr
    simpa only [map_mul, map_inv] using
      map_mem_iwahoriLoopSubgroup H J f.unop.unop (QuotientGroup.leftRel_apply.mp hab))
  map_id R := by
    ext q
    induction q using Quotient.inductionOn with | _ a =>
      exact congrArg QuotientGroup.mk (congrArg (fun m ↦ m.hom a) ((loopGroup k H).map_id _))
  map_comp f g := by
    ext q
    induction q using Quotient.inductionOn with | _ a =>
      exact congrArg QuotientGroup.mk
        (congrArg (fun m ↦ m.hom a) ((loopGroup k H).map_comp f.unop.unop g.unop.unop))

/-- The sections of the Iwahori-coset presheaf are literal left cosets. -/
@[simp]
theorem iwahoriCosetPresheaf_obj (R : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    (iwahoriCosetPresheaf H J).obj R = IwahoriCoset H J R.unop.unop := (rfl)

/-- Coefficient extension maps a coset by mapping its loop representative. -/
@[simp]
theorem iwahoriCosetPresheaf_map_mk {R S : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (f : R ⟶ S)
    (a : (loopGroup k H).obj R.unop.unop) :
    (iwahoriCosetPresheaf H J).map f (QuotientGroup.mk a) =
      QuotientGroup.mk ((loopGroup k H).map f.unop.unop a) := (rfl)

/-- Positive representatives define the same coset exactly when their reductions do. -/
theorem mk_positiveLoopToLoop_eq_iff (R : CommAlgCat.{u} k)
    (a b : WithConv (H →ₐ[k] PowerSeries R)) :
    (QuotientGroup.mk (((positiveLoopToLoop k H).app R).hom a) : IwahoriCoset H J R) =
        QuotientGroup.mk (((positiveLoopToLoop k H).app R).hom b) ↔
      (QuotientGroup.mk (positiveLoopEvalZero k H R a) :
        WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) =
      QuotientGroup.mk (positiveLoopEvalZero k H R b) := by
  rw [QuotientGroup.eq, QuotientGroup.eq]
  calc
    _ ↔ ((positiveLoopToLoop k H).app R).hom (a⁻¹ * b) ∈ iwahoriLoopSubgroup H J R := by
      -- The bundled positive-loop object is definitionally the concrete WithConv type;
      -- constructing the equality first avoids the rewrite matcher's transparency limit.
      exact (congrArg (fun x ↦ x ∈ iwahoriLoopSubgroup H J R)
        ((map_mul ((positiveLoopToLoop k H).app R).hom (a⁻¹) b).trans
          (congrArg (· * ((positiveLoopToLoop k H).app R).hom b)
            (map_inv ((positiveLoopToLoop k H).app R).hom a)))).symm.to_iff
    _ ↔ a⁻¹ * b ∈ positiveLoopPreimage H J R :=
      positiveLoopToLoop_mem_iwahoriLoopSubgroup H J R _
    _ ↔ _ := by
      -- The preimage API uses CommAlgCat.of k R, definitionally the original object R.
      simp only [mem_positiveLoopPreimage, map_mul, map_inv]
      rfl

/-- The cosets with a positive-loop representative form a subfunctor. -/
noncomputable def positiveIwahoriCosets : Subfunctor (iwahoriCosetPresheaf H J) where
  obj R := {q | ∃ a : WithConv (H →ₐ[k] PowerSeries R.unop.unop),
    QuotientGroup.mk (((positiveLoopToLoop k H).app R.unop.unop).hom a) = q}
  map f := by
    rintro q ⟨a, rfl⟩
    refine ⟨(positiveLoopGroup k H).map f.unop.unop a, ?_⟩
    rw [iwahoriCosetPresheaf_map_mk]
    exact congrArg QuotientGroup.mk
      (NatTrans.naturality_apply (positiveLoopToLoop k H) f.unop.unop a)

/-- Membership in the positive-representative subfunctor is existence of a positive loop
representing the given coset. -/
theorem mem_positiveIwahoriCosets_iff (R : CommAlgCat.{u} k) (q : IwahoriCoset H J R) :
    q ∈ (positiveIwahoriCosets H J).obj (op (op R)) ↔
      ∃ a : WithConv (H →ₐ[k] PowerSeries R),
        QuotientGroup.mk (((positiveLoopToLoop k H).app R).hom a) = q := Iff.rfl

/-- Constant loops embed the literal homogeneous space into the Iwahori cosets. -/
noncomputable def constantIwahoriCoset (R : CommAlgCat.{u} k) :
    (WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) →
      IwahoriCoset H J R :=
  Quotient.map' (fun a ↦ ((positiveLoopToLoop k H).app R).hom (constantPositiveLoop k H R a))
    fun a b hab ↦ Quotient.exact' <|
      (mk_positiveLoopToLoop_eq_iff H J R _ _).mpr <| by
        simpa only [positiveLoopEvalZero_constantPositiveLoop] using Quotient.sound' hab

/-- The constant-coset map on representatives. -/
@[simp]
theorem constantIwahoriCoset_mk (R : CommAlgCat.{u} k) (a : WithConv (H →ₐ[k] R)) :
    constantIwahoriCoset H J R (QuotientGroup.mk a) =
      QuotientGroup.mk ((positiveLoopToLoop k H).app R
        (constantPositiveLoop k H R a)) := (rfl)

/-- A positive-loop coset is represented by the constant loop of its reduction. -/
theorem constantIwahoriCoset_mk_positiveLoopEvalZero (R : CommAlgCat.{u} k)
    (a : WithConv (H →ₐ[k] PowerSeries R)) :
    constantIwahoriCoset H J R (QuotientGroup.mk (positiveLoopEvalZero k H R a)) =
      QuotientGroup.mk (((positiveLoopToLoop k H).app R).hom a) := by
  rw [constantIwahoriCoset_mk]
  apply (mk_positiveLoopToLoop_eq_iff H J R _ _).mpr
  rw [positiveLoopEvalZero_constantPositiveLoop]

/-- An arc acts on the finite flag fibre through its value at zero. -/
@[simp]
theorem positiveLoopToLoop_smul_constantIwahoriCoset (R : CommAlgCat.{u} k)
    (b : WithConv (H →ₐ[k] PowerSeries R))
    (q : WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) :
    dsimp% ((positiveLoopToLoop k H).app R).hom b • constantIwahoriCoset H J R q =
      constantIwahoriCoset H J R (positiveLoopEvalZero k H R b • q) := by
  induction q using Quotient.inductionOn with | _ a =>
    rw [← positiveLoopEvalZero_constantPositiveLoop a,
      constantIwahoriCoset_mk_positiveLoopEvalZero]
    -- On representatives the left action multiplies the two included arcs.
    refine (congrArg QuotientGroup.mk
      (map_mul ((positiveLoopToLoop k H).app R).hom b (constantPositiveLoop k H R a)).symm).trans ?_
    refine (constantIwahoriCoset_mk_positiveLoopEvalZero H J R
      (b * constantPositiveLoop k H R a)).symm.trans ?_
    rw [map_mul, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- Constant loops give distinct Iwahori cosets for distinct `G/B` cosets. -/
theorem constantIwahoriCoset_injective (R : CommAlgCat.{u} k) :
    Function.Injective (constantIwahoriCoset H J R) := by
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      intro hab
      rw [constantIwahoriCoset_mk, constantIwahoriCoset_mk] at hab
      simpa only [positiveLoopEvalZero_constantPositiveLoop] using
        (mk_positiveLoopToLoop_eq_iff H J R _ _).mp hab

/-- The image of constant cosets is precisely the cosets with a positive representative. -/
theorem range_constantIwahoriCoset (R : CommAlgCat.{u} k) :
    Set.range (constantIwahoriCoset H J R) = (positiveIwahoriCosets H J).obj (op (op R)) := by
  ext q
  rw [mem_positiveIwahoriCosets_iff]
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Quotient.inductionOn with | _ a =>
      exact ⟨constantPositiveLoop k H R a, (constantIwahoriCoset_mk H J R a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨QuotientGroup.mk (positiveLoopEvalZero k H R a),
      constantIwahoriCoset_mk_positiveLoopEvalZero H J R a⟩

/-- Reduction identifies the positive-representative cosets with the literal `G/B` cosets.
The displayed direction is induced by constant loops. -/
def positiveIwahoriCosetEquiv (R : CommAlgCat.{u} k) :
    (WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) ≃
      (positiveIwahoriCosets H J).obj (op (op R)) :=
  Equiv.ofBijective
    (fun q ↦ ⟨constantIwahoriCoset H J R q,
      (range_constantIwahoriCoset H J R).le ⟨q, rfl⟩⟩)
    ⟨fun _ _ h ↦ constantIwahoriCoset_injective H J R (congrArg Subtype.val h),
      fun q ↦ by
        obtain ⟨a, ha⟩ := (range_constantIwahoriCoset H J R).ge q.property
        exact ⟨a, Subtype.ext ha⟩⟩

/-- The inclusion of the positive-coset equivalence is the constant-coset map. -/
@[simp]
theorem coe_positiveIwahoriCosetEquiv (R : CommAlgCat.{u} k)
    (q : WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) :
    (positiveIwahoriCosetEquiv H J R q).val = constantIwahoriCoset H J R q := (rfl)

/-- The inverse equivalence is reduction of any positive representative. -/
@[simp]
theorem positiveIwahoriCosetEquiv_symm_mk_positiveLoopToLoop (R : CommAlgCat.{u} k)
    (a : WithConv (H →ₐ[k] PowerSeries R)) :
    dsimp% (positiveIwahoriCosetEquiv H J R).symm
      ⟨QuotientGroup.mk (((positiveLoopToLoop k H).app R).hom a),
        (mem_positiveIwahoriCosets_iff H J R _).mpr ⟨a, rfl⟩⟩ =
        QuotientGroup.mk (positiveLoopEvalZero k H R a) := by
  apply (positiveIwahoriCosetEquiv H J R).symm_apply_eq.mpr
  apply Subtype.ext
  exact (constantIwahoriCoset_mk_positiveLoopEvalZero H J R a).symm

/-- The Iwahori image is contained in the positive-loop image. -/
theorem iwahoriLoopSubgroup_le_positiveLoopRange (R : CommAlgCat.{u} k) :
    iwahoriLoopSubgroup H J R ≤ ((positiveLoopToLoop k H).app R).hom.range := by
  rintro _ ⟨a, _, rfl⟩
  exact ⟨a, rfl⟩

/-- Forgetting the Iwahori level gives a literal positive-loop coset. -/
def iwahoriCosetProjection (R : CommAlgCat.{u} k) :
    IwahoriCoset H J R →
      ((loopGroup k H).obj R ⧸ ((positiveLoopToLoop k H).app R).hom.range) :=
  Subgroup.quotientMapOfLE (iwahoriLoopSubgroup_le_positiveLoopRange H J R)

/-- The pointwise projection preserves representatives. -/
@[simp]
theorem iwahoriCosetProjection_mk (R : CommAlgCat.{u} k)
    (g : (loopGroup k H).obj R) :
    iwahoriCosetProjection H J R (QuotientGroup.mk g) = QuotientGroup.mk g := (rfl)

/-- The identity fibre of the literal coset projection consists exactly of the cosets
with a positive-loop representative. -/
theorem iwahoriCosetProjection_eq_one_iff (R : CommAlgCat.{u} k)
    (q : IwahoriCoset H J R) :
    iwahoriCosetProjection H J R q = QuotientGroup.mk 1 ↔
      q ∈ (positiveIwahoriCosets H J).obj (op (op R)) := by
  induction q using Quotient.inductionOn with | _ g =>
    rw [iwahoriCosetProjection_mk, QuotientGroup.mk_eq_one_iff, mem_positiveIwahoriCosets_iff]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      have h := iwahoriLoopSubgroup_le_positiveLoopRange H J R (QuotientGroup.eq.mp ha)
      have hi : ((positiveLoopToLoop k H).app R).hom a ∈
          ((positiveLoopToLoop k H).app R).hom.range := ⟨a, rfl⟩
      simpa using (((positiveLoopToLoop k H).app R).hom.range).mul_mem hi h

/-- Every homogeneous-space coset lies over the identity positive-loop coset. -/
@[simp]
theorem iwahoriCosetProjection_constantIwahoriCoset (R : CommAlgCat.{u} k)
    (q : WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) :
    iwahoriCosetProjection H J R (constantIwahoriCoset H J R q) = QuotientGroup.mk 1 :=
  (iwahoriCosetProjection_eq_one_iff H J R _).mpr
    ((range_constantIwahoriCoset H J R).le ⟨q, rfl⟩)

/-- Constant cosets commute with every coefficient map. The homogeneous-space map is the
existing map of `homogeneousQuotientPresheaf`. -/
theorem constantIwahoriCoset_naturality {R S : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (f : R ⟶ S)
    (q : (_root_.CommHopfAlgCat.homogeneousQuotientPresheaf H J).obj R) :
    (iwahoriCosetPresheaf H J).map f (constantIwahoriCoset H J R.unop.unop
      (_root_.CommHopfAlgCat.homogeneousQuotientPresheafObjEquiv H J R q)) =
      constantIwahoriCoset H J S.unop.unop
        (_root_.CommHopfAlgCat.homogeneousQuotientPresheafObjEquiv H J S
          ((_root_.CommHopfAlgCat.homogeneousQuotientPresheaf H J).map f q)) := by
  induction q using _root_.CommHopfAlgCat.homogeneousQuotientPresheaf_induction_on H J with
  | h a =>
    rw [_root_.CommHopfAlgCat.homogeneousQuotientPresheaf_map_mk,
      _root_.CommHopfAlgCat.homogeneousQuotientPresheafObjEquiv_mk,
      _root_.CommHopfAlgCat.homogeneousQuotientPresheafObjEquiv_mk]
    rw [constantIwahoriCoset_mk]
    rw [iwahoriCosetPresheaf_map_mk]
    have hn := NatTrans.naturality_apply (positiveLoopToLoop k H) f.unop.unop
      (constantPositiveLoop k H R.unop.unop a)
    calc
      _ = QuotientGroup.mk (((positiveLoopToLoop k H).app S.unop.unop).hom
          ((positiveLoopGroup k H).map f.unop.unop
            (constantPositiveLoop k H R.unop.unop a))) := congrArg QuotientGroup.mk hn.symm
      _ = constantIwahoriCoset H J S.unop.unop (QuotientGroup.mk
          (positiveLoopEvalZero k H S.unop.unop
            ((positiveLoopGroup k H).map f.unop.unop
              (constantPositiveLoop k H R.unop.unop a)))) :=
        (constantIwahoriCoset_mk_positiveLoopEvalZero H J S.unop.unop _).symm
      _ = _ := by
        congr 2
        exact (positiveLoopEvalZero_naturality f.unop.unop.hom _).trans
          (congrArg (AlgHom.mapValue f.unop.unop.hom)
            (positiveLoopEvalZero_constantPositiveLoop a))

/-- The component equivalence from the homogeneous quotient to lifted positive cosets. -/
private def positiveIwahoriCosetsComponentEquiv (R : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    (_root_.CommHopfAlgCat.homogeneousQuotientPresheaf H J).obj R ≃
      ULift.{u + 1} ((positiveIwahoriCosets H J).obj R) :=
  ((_root_.CommHopfAlgCat.homogeneousQuotientPresheafObjEquiv H J R).trans
    (positiveIwahoriCosetEquiv H J R.unop.unop)).trans Equiv.ulift.{u + 1, u}.symm

/-- On underlying cosets, the component equivalence is the constant-loop map. -/
@[simp]
private theorem positiveIwahoriCosetsComponentEquiv_val (R : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (q : (_root_.CommHopfAlgCat.homogeneousQuotientPresheaf H J).obj R) :
    (positiveIwahoriCosetsComponentEquiv H J R q).down.val =
      constantIwahoriCoset H J R.unop.unop
        (_root_.CommHopfAlgCat.homogeneousQuotientPresheafObjEquiv H J R q) := (rfl)

/-- The subfunctor of positive representatives is naturally the existing homogeneous
quotient presheaf `G/B`. The lift only aligns the presheaves' value universes. -/
def positiveIwahoriCosetsIso :
    _root_.CommHopfAlgCat.homogeneousQuotientPresheaf H J ≅
      (positiveIwahoriCosets H J).toFunctor ⋙ uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents (fun R ↦ (positiveIwahoriCosetsComponentEquiv H J R).toIso) (by
    intro R S f
    ext q
    apply ULift.ext
    apply Subtype.ext
    -- Composition with uliftFunctor maps a section by the subfunctor map and rewraps it.
    change (positiveIwahoriCosetsComponentEquiv H J S
        ((_root_.CommHopfAlgCat.homogeneousQuotientPresheaf H J).map f q)).down.val =
      (iwahoriCosetPresheaf H J).map f
        (positiveIwahoriCosetsComponentEquiv H J R q).down.val
    rw [positiveIwahoriCosetsComponentEquiv_val, positiveIwahoriCosetsComponentEquiv_val]
    exact (constantIwahoriCoset_naturality H J f q).symm)

/-- On representatives, the natural base-fibre identification is the constant-loop map. -/
@[simp]
theorem positiveIwahoriCosetsIso_hom_mk (R : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (a : WithConv (H →ₐ[k] R.unop.unop)) :
    dsimp% ((positiveIwahoriCosetsIso H J).hom.app R
      (_root_.CommHopfAlgCat.homogeneousQuotientPresheafMk H J R a)).down.val =
        constantIwahoriCoset H J R.unop.unop (QuotientGroup.mk a) := by
  -- NatIso.ofComponents uses the named component equivalence as its component function.
  change (positiveIwahoriCosetsComponentEquiv H J R
    (_root_.CommHopfAlgCat.homogeneousQuotientPresheafMk H J R a)).down.val = _
  rw [positiveIwahoriCosetsComponentEquiv_val,
    _root_.CommHopfAlgCat.homogeneousQuotientPresheafObjEquiv_mk]

/-- On a positive representative, the inverse natural identification is reduction at zero. -/
@[simp]
theorem positiveIwahoriCosetsIso_inv_mk_positiveLoopToLoop
    (R : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (a : WithConv (H →ₐ[k] PowerSeries R.unop.unop)) :
    dsimp% (positiveIwahoriCosetsIso H J).inv.app R
      ⟨⟨QuotientGroup.mk (((positiveLoopToLoop k H).app R.unop.unop).hom a),
        (mem_positiveIwahoriCosets_iff H J R.unop.unop _).mpr ⟨a, rfl⟩⟩⟩ =
      _root_.CommHopfAlgCat.homogeneousQuotientPresheafMk H J R
        (positiveLoopEvalZero k H R.unop.unop a) := by
  apply ((positiveIwahoriCosetsIso H J).app R).toEquiv.symm_apply_eq.mpr
  apply ULift.ext
  apply Subtype.ext
  exact ((positiveIwahoriCosetsIso_hom_mk H J R (positiveLoopEvalZero k H R.unop.unop a)).trans
    (constantIwahoriCoset_mk_positiveLoopEvalZero H J R.unop.unop a)).symm

/-- The Grassmannian projection commutes with any action descending to both coset spaces,
including loop translation and formal coordinate changes. -/
@[simp]
theorem iwahoriCosetProjection_smul (R : CommAlgCat.{u} k)
    {M : Type*} [Monoid M] [MulAction M ((loopGroup k H).obj R)]
    [MulAction.QuotientAction M (iwahoriLoopSubgroup H J R)]
    [MulAction.QuotientAction M ((positiveLoopToLoop k H).app R).hom.range]
    (g : M) (q : IwahoriCoset H J R) :
    iwahoriCosetProjection H J R (g • q) = g • iwahoriCosetProjection H J R q :=
  Subgroup.quotientMapOfLE_smul (iwahoriLoopSubgroup_le_positiveLoopRange H J R) g q

/-- A coset lies over `gL⁺G` exactly when translating it by `g⁻¹` gives a positive
representative. -/
theorem iwahoriCosetProjection_eq_mk_iff (R : CommAlgCat.{u} k)
    (g : (loopGroup k H).obj R) (q : IwahoriCoset H J R) :
    iwahoriCosetProjection H J R q = QuotientGroup.mk g ↔
      g⁻¹ • q ∈ (positiveIwahoriCosets H J).obj (op (op R)) := by
  rw [← iwahoriCosetProjection_eq_one_iff, iwahoriCosetProjection_smul]
  constructor
  · intro h
    rw [h, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
  · intro h
    have he := congrArg (g • ·) h
    simpa using he

/-- The fibre over the coset of a specified loop is `G/B`: translate by `g⁻¹`,
then reduce a positive representative to its coset in `G(R)/B(R)`. -/
def iwahoriCosetFiberEquiv (R : CommAlgCat.{u} k) (g : (loopGroup k H).obj R) :
    {q : IwahoriCoset H J R // iwahoriCosetProjection H J R q = QuotientGroup.mk g} ≃
      (WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) where
  toFun q := (positiveIwahoriCosetEquiv H J R).symm
    ⟨g⁻¹ • q.val, (iwahoriCosetProjection_eq_mk_iff H J R g q.val).mp q.property⟩
  invFun a := ⟨g • constantIwahoriCoset H J R a, by
    rw [iwahoriCosetProjection_smul, iwahoriCosetProjection_constantIwahoriCoset,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]⟩
  left_inv q := by
    apply Subtype.ext
    have he : constantIwahoriCoset H J R ((positiveIwahoriCosetEquiv H J R).symm
        ⟨g⁻¹ • q.val, (iwahoriCosetProjection_eq_mk_iff H J R g q.val).mp q.property⟩) =
        g⁻¹ • q.val :=
      congrArg Subtype.val ((positiveIwahoriCosetEquiv H J R).apply_symm_apply _)
    exact (congrArg (fun x : IwahoriCoset H J R ↦ g • x) he).trans (smul_inv_smul g q.val)
  right_inv a := by
    apply (positiveIwahoriCosetEquiv H J R).symm_apply_eq.mpr
    apply Subtype.ext
    have hs : g⁻¹ • (g • constantIwahoriCoset H J R a) = constantIwahoriCoset H J R a :=
      inv_smul_smul g _
    exact hs.trans (coe_positiveIwahoriCosetEquiv H J R a).symm

/-- Inverse fibre coordinates are constant loops translated on the left by `g`. -/
@[simp]
theorem iwahoriCosetFiberEquiv_symm_coe (R : CommAlgCat.{u} k)
    (g : (loopGroup k H).obj R)
    (a : WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) :
    ((iwahoriCosetFiberEquiv H J R g).symm a).val = g • constantIwahoriCoset H J R a := (rfl)

/-- Embedding the forward fibre coordinate with `constantIwahoriCoset` recovers the
original Iwahori coset translated by `g⁻¹`. -/
theorem constantIwahoriCoset_iwahoriCosetFiberEquiv (R : CommAlgCat.{u} k)
    (g : (loopGroup k H).obj R)
    (q : {q : IwahoriCoset H J R // iwahoriCosetProjection H J R q = QuotientGroup.mk g}) :
    constantIwahoriCoset H J R (iwahoriCosetFiberEquiv H J R g q) = g⁻¹ • q.val :=
  congrArg Subtype.val ((positiveIwahoriCosetEquiv H J R).apply_symm_apply _)

/-- Coefficient maps commute with the left loop action on cosets. -/
@[simp]
theorem iwahoriCosetPresheaf_map_smul {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : (loopGroup k H).obj R) (q : IwahoriCoset H J R) :
    (iwahoriCosetPresheaf H J).map f.op.op (g • q) =
      HSMul.hSMul (β := IwahoriCoset H J S) (γ := IwahoriCoset H J S)
        (((loopGroup k H).map f).hom g) ((iwahoriCosetPresheaf H J).map f.op.op q) := by
  induction q using Quotient.inductionOn with | _ a =>
    rw [MulAction.Quotient.smul_mk, iwahoriCosetPresheaf_map_mk,
      iwahoriCosetPresheaf_map_mk, MulAction.Quotient.smul_mk]
    exact congrArg QuotientGroup.mk (map_mul ((loopGroup k H).map f).hom g a)

/-- Coefficient extension maps the fibre over `gL⁺G` to the fibre over its image. -/
def iwahoriCosetFiberMap {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : (loopGroup k H).obj R)
    (q : {q : IwahoriCoset H J R // iwahoriCosetProjection H J R q = QuotientGroup.mk g}) :
    {q : IwahoriCoset H J S // iwahoriCosetProjection H J S q =
      QuotientGroup.mk (((loopGroup k H).map f).hom g)} :=
  ⟨(iwahoriCosetPresheaf H J).map f.op.op q.val, by
    apply (iwahoriCosetProjection_eq_mk_iff H J S _ _).mpr
    rw [← map_inv, ← iwahoriCosetPresheaf_map_smul]
    exact (positiveIwahoriCosets H J).map f.op.op
      ((iwahoriCosetProjection_eq_mk_iff H J R g q.val).mp q.property)⟩

/-- On underlying cosets, the fibre map is the coefficient map of the coset presheaf. -/
@[simp]
theorem iwahoriCosetFiberMap_coe {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : (loopGroup k H).obj R)
    (q : {q : IwahoriCoset H J R // iwahoriCosetProjection H J R q = QuotientGroup.mk g}) :
    (iwahoriCosetFiberMap H J f g q).val =
      (iwahoriCosetPresheaf H J).map f.op.op q.val := (rfl)

/-- The fibre trivializations commute with coefficient maps, using the existing
homogeneous quotient presheaf to map the `G/B` coordinate. -/
theorem iwahoriCosetFiberEquiv_naturality {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : (loopGroup k H).obj R)
    (q : (_root_.CommHopfAlgCat.homogeneousQuotientPresheaf H J).obj (op (op R))) :
    iwahoriCosetFiberMap H J f g ((iwahoriCosetFiberEquiv H J R g).symm
      (_root_.CommHopfAlgCat.homogeneousQuotientPresheafObjEquiv H J _ q)) =
    (iwahoriCosetFiberEquiv H J S (((loopGroup k H).map f).hom g)).symm
      (_root_.CommHopfAlgCat.homogeneousQuotientPresheafObjEquiv H J _
        ((_root_.CommHopfAlgCat.homogeneousQuotientPresheaf H J).map f.op.op q)) := by
  apply Subtype.ext
  rw [iwahoriCosetFiberMap_coe, iwahoriCosetFiberEquiv_symm_coe,
    iwahoriCosetFiberEquiv_symm_coe, iwahoriCosetPresheaf_map_smul]
  exact congrArg (fun a : IwahoriCoset H J S ↦ ((loopGroup k H).map f).hom g • a)
    (constantIwahoriCoset_naturality H J f.op.op q)

/-- Pairs of a loop and an Iwahori coset over its positive-loop coset are pairs of a loop
and a `G/B` coset. This is a trivialization over the loop group, before sheafification. -/
def iwahoriCosetPairsEquiv (R : CommAlgCat.{u} k) :
    {p : (loopGroup k H).obj R × IwahoriCoset H J R //
      iwahoriCosetProjection H J R p.2 = QuotientGroup.mk p.1} ≃
      (loopGroup k H).obj R ×
        (WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) :=
  (Equiv.subtypeProdEquivSigmaSubtype fun g q ↦
    iwahoriCosetProjection H J R q = QuotientGroup.mk g).trans
      (Equiv.sigmaEquivProdOfEquiv (iwahoriCosetFiberEquiv H J R))

/-- The inverse pair coordinates retain the loop and translate its constant-loop flag. -/
@[simp]
theorem iwahoriCosetPairsEquiv_symm_coe (R : CommAlgCat.{u} k)
    (p : (loopGroup k H).obj R ×
      (WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R)) :
    dsimp% ((iwahoriCosetPairsEquiv H J R).symm p).val =
      (p.1, p.1 • constantIwahoriCoset H J R p.2) := by
  rw [iwahoriCosetPairsEquiv, Equiv.symm_trans_apply]
  -- Mathlib has no computation lemma for subtypeProdEquivSigmaSubtype; its inverse
  -- repackages a sigma of subtypes as a subtype of pairs, preserving both values.
  simp only [Equiv.sigmaEquivProdOfEquiv, Equiv.symm_trans_apply,
    Equiv.sigmaEquivProd_symm_apply, Equiv.sigmaCongrRight_symm,
    Equiv.sigmaCongrRight_apply]
  exact Prod.ext rfl (iwahoriCosetFiberEquiv_symm_coe H J R p.1 p.2)

/-- The forward pair coordinate retains the loop. Embedding its second coordinate with
`constantIwahoriCoset` recovers the flag translated by the inverse loop. -/
theorem prodMap_constantIwahoriCoset_iwahoriCosetPairsEquiv (R : CommAlgCat.{u} k)
    (p : {p : (loopGroup k H).obj R × IwahoriCoset H J R //
      iwahoriCosetProjection H J R p.2 = QuotientGroup.mk p.1}) :
    Prod.map id (constantIwahoriCoset H J R) (iwahoriCosetPairsEquiv H J R p) =
      (p.val.1, p.val.1⁻¹ • p.val.2) := by
  have h := iwahoriCosetPairsEquiv_symm_coe H J R (iwahoriCosetPairsEquiv H J R p)
  rw [Equiv.symm_apply_apply] at h
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  dsimp only [Prod.fst, Prod.snd] at hfst hsnd
  rw [← hfst] at hsnd
  exact Prod.ext hfst.symm (eq_inv_smul_iff.mpr hsnd.symm)

/-- At the identity loop the fibre coordinates are the base-fibre coordinates. -/
@[simp]
theorem iwahoriCosetFiberEquiv_one_symm_coe (R : CommAlgCat.{u} k)
    (q : WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) :
    ((iwahoriCosetFiberEquiv H J R 1).symm q).val = constantIwahoriCoset H J R q := by
  rw [iwahoriCosetFiberEquiv_symm_coe, one_smul]

/-- For `B = G`, the Iwahori image is the entire positive-loop image. Thus the literal
projection forgets no additional level structure. -/
@[simp]
theorem iwahoriLoopSubgroup_bot (R : CommAlgCat.{u} k) :
    iwahoriLoopSubgroup H ⊥ R = ((positiveLoopToLoop k H).app R).hom.range := by
  rw [iwahoriLoopSubgroup, positiveLoopPreimage_bot]
  exact Subgroup.map_top _

/-- For `B = G`, the positive-representative fibre has at most one coset. -/
theorem subsingleton_positiveIwahoriCosets_bot (R : CommAlgCat.{u} k) :
    Subsingleton ((positiveIwahoriCosets H ⊥).obj (op (op R))) := by
  have hs : Subsingleton (WithConv (H →ₐ[k] R) ⧸
      CommHopfAlgCat.quotientPointsSubgroup H ⊥ R) := by
    rw [CommHopfAlgCat.quotientPointsSubgroup_bot]
    exact QuotientGroup.subsingleton_quotient_top
  exact (positiveIwahoriCosetEquiv H ⊥ R).surjective.subsingleton

/-- For the trivial subgroup, positive-representative cosets at each coefficient algebra
are the points of `G`. The Iwahori subgroup is the image of the first congruence subgroup
(see `iwahoriLoopSubgroup_augmentation`). -/
def positiveIwahoriCosetsAugmentationEquiv (R : CommAlgCat.{u} k) :
    (positiveIwahoriCosets H (HopfIdeal.augmentation k H)).obj (op (op R)) ≃
      WithConv (H →ₐ[k] R) :=
  (positiveIwahoriCosetEquiv H (HopfIdeal.augmentation k H) R).symm.trans
    ((Subgroup.quotientEquivOfEq (by
      ext a
      rw [CommHopfAlgCat.mem_quotientPointsSubgroup_augmentation_iff, Subgroup.mem_bot])).trans
        (QuotientGroup.quotientEquivSelf _))

/-- Coefficient extension on pairs consisting of a loop and a coset above its image. -/
def iwahoriCosetPairsMap {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (p : {p : (loopGroup k H).obj R × IwahoriCoset H J R //
      iwahoriCosetProjection H J R p.2 = QuotientGroup.mk p.1}) :
    {p : (loopGroup k H).obj S × IwahoriCoset H J S //
      iwahoriCosetProjection H J S p.2 = QuotientGroup.mk p.1} :=
  ⟨(((loopGroup k H).map f).hom p.val.1,
      (iwahoriCosetFiberMap H J f p.val.1 ⟨p.val.2, p.property⟩).val),
    (iwahoriCosetFiberMap H J f p.val.1 ⟨p.val.2, p.property⟩).property⟩

/-- On underlying pairs, coefficient extension maps the loop and the coset separately. -/
@[simp]
theorem iwahoriCosetPairsMap_coe {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (p : {p : (loopGroup k H).obj R × IwahoriCoset H J R //
      iwahoriCosetProjection H J R p.2 = QuotientGroup.mk p.1}) :
    (iwahoriCosetPairsMap H J f p).val =
      (((loopGroup k H).map f).hom p.val.1,
        (iwahoriCosetPresheaf H J).map f.op.op p.val.2) := (rfl)

/-- The pair trivialization commutes with coefficient extension. The inverse direction
expresses the map explicitly as left multiplication of constant-loop flags. -/
theorem iwahoriCosetPairsEquiv_naturality {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : (loopGroup k H).obj R)
    (q : (_root_.CommHopfAlgCat.homogeneousQuotientPresheaf H J).obj (op (op R))) :
    iwahoriCosetPairsMap H J f ((iwahoriCosetPairsEquiv H J R).symm
      (g, _root_.CommHopfAlgCat.homogeneousQuotientPresheafObjEquiv H J _ q)) =
      (iwahoriCosetPairsEquiv H J S).symm
        (((loopGroup k H).map f).hom g,
          _root_.CommHopfAlgCat.homogeneousQuotientPresheafObjEquiv H J _
            ((_root_.CommHopfAlgCat.homogeneousQuotientPresheaf H J).map f.op.op q)) := by
  apply Subtype.ext
  rw [iwahoriCosetPairsMap_coe, iwahoriCosetPairsEquiv_symm_coe,
    iwahoriCosetPairsEquiv_symm_coe]
  apply Prod.ext
  · rfl
  · have h := congrArg Subtype.val (iwahoriCosetFiberEquiv_naturality H J f g q)
    rw [iwahoriCosetFiberMap_coe, iwahoriCosetFiberEquiv_symm_coe,
      iwahoriCosetFiberEquiv_symm_coe] at h
    exact h

/-- The inverse fibre equivalence sends the coset of the reduction of `a` to the
Iwahori coset of `g * a`, with `a` included into the loop group. -/
@[simp]
theorem iwahoriCosetFiberEquiv_symm_mk_positiveLoopEvalZero (R : CommAlgCat.{u} k)
    (g : (loopGroup k H).obj R) (a : WithConv (H →ₐ[k] PowerSeries R)) :
    ((iwahoriCosetFiberEquiv H J R g).symm
      (QuotientGroup.mk (positiveLoopEvalZero k H R a))).val =
        QuotientGroup.mk (g * ((positiveLoopToLoop k H).app R).hom a) := by
  rw [iwahoriCosetFiberEquiv_symm_coe, constantIwahoriCoset_mk_positiveLoopEvalZero,
    MulAction.Quotient.smul_mk, smul_eq_mul]

/-- The forward fibre coordinate of a translated positive representative is its reduction. -/
@[simp]
theorem iwahoriCosetFiberEquiv_mk_positiveLoopToLoop (R : CommAlgCat.{u} k)
    (g : (loopGroup k H).obj R) (a : WithConv (H →ₐ[k] PowerSeries R))
    (h : iwahoriCosetProjection H J R
      (QuotientGroup.mk (g * ((positiveLoopToLoop k H).app R).hom a)) =
        QuotientGroup.mk g) :
    dsimp% iwahoriCosetFiberEquiv H J R g
      ⟨QuotientGroup.mk (g * ((positiveLoopToLoop k H).app R).hom a), h⟩ =
        QuotientGroup.mk (positiveLoopEvalZero k H R a) := by
  apply (iwahoriCosetFiberEquiv H J R g).eq_symm_apply.mp
  apply Subtype.ext
  exact (iwahoriCosetFiberEquiv_symm_mk_positiveLoopEvalZero H J R g a).symm

/-- Forward pair coordinates retain the translating loop and reduce the positive representative. -/
@[simp]
theorem iwahoriCosetPairsEquiv_mk_positiveLoopToLoop (R : CommAlgCat.{u} k)
    (g : (loopGroup k H).obj R) (a : WithConv (H →ₐ[k] PowerSeries R))
    (h : iwahoriCosetProjection H J R
      (QuotientGroup.mk (g * ((positiveLoopToLoop k H).app R).hom a)) =
        QuotientGroup.mk g) :
    dsimp% iwahoriCosetPairsEquiv H J R
      ⟨(g, QuotientGroup.mk (g * ((positiveLoopToLoop k H).app R).hom a)), h⟩ =
        (g, QuotientGroup.mk (positiveLoopEvalZero k H R a)) := by
  apply (iwahoriCosetPairsEquiv H J R).eq_symm_apply.mp
  apply Subtype.ext
  rw [iwahoriCosetPairsEquiv_symm_coe]
  exact Prod.ext rfl
    ((iwahoriCosetFiberEquiv_symm_mk_positiveLoopEvalZero H J R g a).symm.trans
      (iwahoriCosetFiberEquiv_symm_coe H J R g _))

/-- With trivial `B`, the Iwahori image is the image of the first congruence subgroup. -/
theorem iwahoriLoopSubgroup_augmentation (R : CommAlgCat.{u} k) :
    iwahoriLoopSubgroup H (HopfIdeal.augmentation k H) R =
      (congruenceSubgroup k H (Ideal.span {(PowerSeries.X : PowerSeries R)})).map
        ((positiveLoopToLoop k H).app R).hom := by
  rw [iwahoriLoopSubgroup, positiveLoopPreimage_augmentation]

/-- For trivial `B`, the inverse base-fibre equivalence sends a group point to its
constant-loop coset. -/
@[simp]
theorem positiveIwahoriCosetsAugmentationEquiv_symm_coe (R : CommAlgCat.{u} k)
    (a : WithConv (H →ₐ[k] R)) :
    ((positiveIwahoriCosetsAugmentationEquiv H R).symm a).val =
      QuotientGroup.mk (((positiveLoopToLoop k H).app R).hom
        (constantPositiveLoop k H R a)) := by
  rw [positiveIwahoriCosetsAugmentationEquiv, Equiv.symm_trans_apply,
    Equiv.symm_trans_apply]
  rw [Equiv.symm_symm, coe_positiveIwahoriCosetEquiv]
  rw [← constantIwahoriCoset_mk]
  apply congrArg (constantIwahoriCoset H (HopfIdeal.augmentation k H) R)
  apply (Subgroup.quotientEquivOfEq _).symm_apply_eq.mpr
  -- quotientEquivSelf has no inverse computation lemma; its inverse is the quotient map.
  exact (Subgroup.quotientEquivOfEq_mk _ a).symm

/-- For trivial `B`, forward base-fiber coordinates reduce a positive representative at zero. -/
@[simp]
theorem positiveIwahoriCosetsAugmentationEquiv_mk_positiveLoopToLoop
    (R : CommAlgCat.{u} k) (a : WithConv (H →ₐ[k] PowerSeries R)) :
    dsimp% positiveIwahoriCosetsAugmentationEquiv H R
      ⟨QuotientGroup.mk (((positiveLoopToLoop k H).app R).hom a),
        (mem_positiveIwahoriCosets_iff H (HopfIdeal.augmentation k H) R _).mpr ⟨a, rfl⟩⟩ =
      positiveLoopEvalZero k H R a := by
  apply (positiveIwahoriCosetsAugmentationEquiv H R).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  rw [positiveIwahoriCosetsAugmentationEquiv_symm_coe, ← constantIwahoriCoset_mk,
    constantIwahoriCoset_mk_positiveLoopEvalZero]

end TauCeti.AffineGrassmannian
