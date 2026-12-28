/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.PolynomialPreimage
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.IwahoriCoset.Basic
import TauCeti.GroupTheory.QuotientGroup.Congr

/-!
# Polynomial representatives of Iwahori cosets

For an affine group `G` and a closed subgroup `B`, the polynomial Iwahori subgroup is the
inverse image of `B(R)` under evaluation at zero on `G(R[t])`. Its image in `G(R[t,t⁻¹])` is
the intersection with the formal Iwahori subgroup, so the comparison of left cosets is
injective. The square formed by forgetting Iwahori level is a pullback on actual cosets.
The fibre calculation uses the constant-loop representatives for `G(R)/B(R)` in
`IwahoriCoset.Basic`. All statements apply over arbitrary, possibly nonreduced coefficient
algebras.
-/

public section

open CategoryTheory Opposite

universe u v w

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.AffineGrassmannian

open TauCeti.HopfAlgebra
open TauCeti.CategoryTheory (cosetPresheaf)

section Polynomial

variable {k : Type u} [CommRing k] (H : _root_.CommHopfAlgCat.{v} k) (J : HopfIdeal k H)

/-- The polynomial Iwahori as a subgroup of the polynomial loop group. -/
def polynomialIwahoriLoopSubgroup (R : CommAlgCat.{w} k) :
    Subgroup ((polynomialLoopGroup k H).obj R) :=
  (positivePolynomialLoopPreimage H J R).map
    ((positivePolynomialLoopToPolynomialLoop k H).app R).hom

/-- A polynomial loop lies in the polynomial Iwahori exactly when it comes from a
positive polynomial loop with evaluation in `B(R)`. -/
theorem mem_polynomialIwahoriLoopSubgroup_iff (R : CommAlgCat.{w} k)
    (g : (polynomialLoopGroup k H).obj R) :
    g ∈ polynomialIwahoriLoopSubgroup H J R ↔
      ∃ a ∈ positivePolynomialLoopPreimage H J R,
        (positivePolynomialLoopToPolynomialLoop k H).app R a = g :=
  Iff.rfl

/-- Inclusion of a positive polynomial loop detects membership in the polynomial Iwahori. -/
@[simp]
theorem positivePolynomialLoopToPolynomialLoop_mem_polynomialIwahoriLoopSubgroup
    (R : CommAlgCat.{w} k) (a : (positivePolynomialLoopGroup k H).obj R) :
    dsimp% (positivePolynomialLoopToPolynomialLoop k H).app R a ∈
      polynomialIwahoriLoopSubgroup H J R ↔ a ∈ positivePolynomialLoopPreimage H J R :=
  Subgroup.mem_map_iff_mem (positivePolynomialLoopToPolynomialLoop_app_injective k H R)

/-- Coefficient extension preserves the polynomial Iwahori subgroup. -/
theorem polynomialIwahoriLoopSubgroup_le_comap {R S : CommAlgCat.{w} k} (f : R ⟶ S) :
    polynomialIwahoriLoopSubgroup H J R ≤
      (polynomialIwahoriLoopSubgroup H J S).comap ((polynomialLoopGroup k H).map f).hom := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨(positivePolynomialLoopGroup k H).map f a, ?_,
    NatTrans.naturality_apply (positivePolynomialLoopToPolynomialLoop k H) f a⟩
  apply (mem_positivePolynomialLoopPreimage_iff H J S _).mpr
  exact (NatTrans.naturality_apply (positivePolynomialLoopEvalZero k H) f a).symm ▸
    CommHopfAlgCat.mapPoints_mem_quotientPointsSubgroup H J f
      ((mem_positivePolynomialLoopPreimage_iff H J R a).mp ha)

/-- The inclusion of the polynomial Iwahori into the polynomial loop group, natural in
the coefficient algebra. -/
def polynomialIwahoriIncl :=
  GrpCat.subgroupFunctorIncl (polynomialLoopGroup k H)
    (polynomialIwahoriLoopSubgroup H J) (polynomialIwahoriLoopSubgroup_le_comap H J)

/-- Each component of the natural inclusion is the subgroup embedding. -/
@[simp]
theorem polynomialIwahoriIncl_app (R : CommAlgCat.{w} k) :
    (polynomialIwahoriIncl H J).app R =
      GrpCat.ofHom (polynomialIwahoriLoopSubgroup H J R).subtype :=
  GrpCat.subgroupFunctorIncl_app _ _ _ R

/-- The range of the natural inclusion is the polynomial Iwahori subgroup. -/
theorem range_polynomialIwahoriIncl_app (R : CommAlgCat.{w} k) :
    ((polynomialIwahoriIncl H J).app R).hom.range = polynomialIwahoriLoopSubgroup H J R := by
  rw [polynomialIwahoriIncl_app]
  exact Subgroup.range_subtype _

/-- Forget Iwahori level in the polynomial coset functor. -/
def polynomialIwahoriCosetProjection :
    cosetPresheaf.{0} (polynomialIwahoriIncl H J) ⟶
      cosetPresheaf.{0} (positivePolynomialLoopToPolynomialLoop k H) :=
  cosetPresheaf.map (𝟙 _) fun R g hg ↦ by
    rw [range_polynomialIwahoriIncl_app] at hg
    rw [NatTrans.id_app, GrpCat.id_apply]
    exact (positivePolynomialLoopPreimage H J R).map_le_range
      ((positivePolynomialLoopToPolynomialLoop k H).app R).hom hg

/-- Forgetting polynomial Iwahori level preserves the loop representative. -/
@[simp]
theorem polynomialIwahoriCosetProjection_app_mk (R : CommAlgCat.{w} k)
    (g : (polynomialLoopGroup k H).obj R) :
    (polynomialIwahoriCosetProjection H J).app R (cosetPresheaf.mk _ R g) =
      cosetPresheaf.mk _ R g := by
  simp [polynomialIwahoriCosetProjection]

/-- Forgetting polynomial Iwahori level is equivariant for the left action of polynomial loops. -/
@[simp]
theorem polynomialIwahoriCosetProjection_app_smul (R : CommAlgCat.{w} k)
    (g : (polynomialLoopGroup k H).obj R)
    (q : (cosetPresheaf.{0} (polynomialIwahoriIncl H J)).obj R) :
    (polynomialIwahoriCosetProjection H J).app R (g • q) =
      g • (polynomialIwahoriCosetProjection H J).app R q := by
  unfold polynomialIwahoriCosetProjection
  simpa only [NatTrans.id_app, GrpCat.id_apply] using
    cosetPresheaf.map_app_smul (𝟙 _) _ R g q

end Polynomial

variable {k : Type u} [CommRing k] (H : _root_.CommHopfAlgCat.{u} k) (J : HopfIdeal k H)

/-- Inside the formal loop group, the formal Iwahori meets the polynomial loops exactly
in the polynomial Iwahori. -/
@[simp]
theorem comap_iwahoriLoopSubgroup_polynomialLoopToLoop (R : CommAlgCat.{u} k) :
    (iwahoriLoopSubgroup H J R).comap ((polynomialLoopToLoop k H).app R).hom =
      polynomialIwahoriLoopSubgroup H J R := by
  ext g
  rw [Subgroup.mem_comap, mem_polynomialIwahoriLoopSubgroup_iff]
  constructor
  · intro hg
    have hpos := iwahoriLoopSubgroup_le_positiveLoopRange H J R hg
    obtain ⟨a, rfl⟩ := (SetLike.ext_iff.mp (comap_range_positiveLoopToLoop_app k H R) g).mp hpos
    refine ⟨a, (positivePolynomialLoopToPositiveLoop_mem_preimage H J R a).mp ?_, rfl⟩
    apply (positiveLoopToLoop_mem_iwahoriLoopSubgroup H J R _).mp
    rw [← positivePolynomialLoopToPolynomialLoop_comp_polynomialLoopToLoop_app_apply]
    exact hg
  · rintro ⟨a, ha, rfl⟩
    exact (positivePolynomialLoopToPolynomialLoop_comp_polynomialLoopToLoop_app_apply
      k H R a).symm ▸ (positiveLoopToLoop_mem_iwahoriLoopSubgroup H J R _).mpr
        ((positivePolynomialLoopToPositiveLoop_mem_preimage H J R a).mpr ha)

/-- Identify polynomial Iwahori cosets with cosets of the preimage of the formal Iwahori. -/
private def polynomialIwahoriCosetComapEquiv (R : CommAlgCat.{u} k) :
    (cosetPresheaf.{0} (polynomialIwahoriIncl H J)).obj R ≃
      (polynomialLoopGroup k H).obj R ⧸
        (iwahoriLoopSubgroup H J R).comap ((polynomialLoopToLoop k H).app R).hom :=
  (cosetPresheaf.objEquiv _ R).trans (Subgroup.quotientEquivOfEq
    ((range_polynomialIwahoriIncl_app H J R).trans
      (comap_iwahoriLoopSubgroup_polynomialLoopToLoop H J R).symm))

/-- The preimage identification preserves polynomial loop representatives. -/
private theorem polynomialIwahoriCosetComapEquiv_mk (R : CommAlgCat.{u} k)
    (g : (polynomialLoopGroup k H).obj R) :
    polynomialIwahoriCosetComapEquiv H J R (cosetPresheaf.mk _ R g) = QuotientGroup.mk g := by
  simp only [polynomialIwahoriCosetComapEquiv, Equiv.trans_apply, cosetPresheaf.objEquiv_mk,
    Subgroup.quotientEquivOfEq_mk]

/-- The literal polynomial Iwahori coset functor maps into the formal Iwahori coset
functor by expanding each representative as a Laurent series. -/
def polynomialIwahoriCosetToIwahoriCoset :
    cosetPresheaf.{0} (polynomialIwahoriIncl H J) ⟶
      opOp (CommAlgCat.{u} k) ⋙ iwahoriCosetPresheaf H J where
  app R := ↾(QuotientGroup.mapComap ((polynomialLoopToLoop k H).app R).hom
    (iwahoriLoopSubgroup H J R) ∘ polynomialIwahoriCosetComapEquiv H J R)
  naturality R S f := by
    ext q
    induction q using cosetPresheaf.induction_on with | h g =>
    -- Evaluate the two components on a representative.
    change QuotientGroup.mapComap ((polynomialLoopToLoop k H).app S).hom
        (iwahoriLoopSubgroup H J S)
        (polynomialIwahoriCosetComapEquiv H J S
          ((cosetPresheaf (polynomialIwahoriIncl H J)).map f (cosetPresheaf.mk _ R g))) =
      (iwahoriCosetPresheaf H J).map ((opOp (CommAlgCat k)).map f)
        (QuotientGroup.mapComap ((polynomialLoopToLoop k H).app R).hom (iwahoriLoopSubgroup H J R)
          (polynomialIwahoriCosetComapEquiv H J R (cosetPresheaf.mk _ R g)))
    simp only [cosetPresheaf.map_mk, polynomialIwahoriCosetComapEquiv_mk,
      QuotientGroup.mapComap_mk, opOp_map]
    exact congrArg QuotientGroup.mk (NatTrans.naturality_apply (polynomialLoopToLoop k H) f g)

/-- Polynomial-to-formal comparison on representatives. -/
@[simp]
theorem polynomialIwahoriCosetToIwahoriCoset_app_mk (R : CommAlgCat.{u} k)
    (g : (polynomialLoopGroup k H).obj R) :
    dsimp% (polynomialIwahoriCosetToIwahoriCoset H J).app R (cosetPresheaf.mk _ R g) =
      QuotientGroup.mk ((polynomialLoopToLoop k H).app R g) := by
  simp only [polynomialIwahoriCosetToIwahoriCoset, TypeCat.ofHom_apply, Function.comp_apply,
    polynomialIwahoriCosetComapEquiv_mk, QuotientGroup.mapComap_mk]

/-- Expansion is equivariant for the left action of polynomial loops. -/
@[simp]
theorem polynomialIwahoriCosetToIwahoriCoset_app_smul (R : CommAlgCat.{u} k)
    (g : (polynomialLoopGroup k H).obj R)
    (q : (cosetPresheaf.{0} (polynomialIwahoriIncl H J)).obj R) :
    dsimp% (polynomialIwahoriCosetToIwahoriCoset H J).app R (g • q) =
      SMul.smul (M := (loopGroup k H).obj R) (α := IwahoriCoset H J R)
        ((polynomialLoopToLoop k H).app R g)
        ((polynomialIwahoriCosetToIwahoriCoset H J).app R q) := by
  have hsmul : polynomialIwahoriCosetComapEquiv H J R (g • q) =
      g • polynomialIwahoriCosetComapEquiv H J R q := by
    induction q using cosetPresheaf.induction_on with | h a =>
    simp only [cosetPresheaf.smul_mk, polynomialIwahoriCosetComapEquiv_mk,
      MulAction.Quotient.smul_mk, smul_eq_mul]
  simp only [polynomialIwahoriCosetToIwahoriCoset, TypeCat.ofHom_apply, Function.comp_apply,
    hsmul, QuotientGroup.mapComap_smul]
  rfl

/-- Two polynomial loops define the same formal Iwahori coset exactly when they
define the same polynomial Iwahori coset. -/
theorem polynomialIwahoriCosetToIwahoriCoset_app_injective (R : CommAlgCat.{u} k) :
    Function.Injective ((polynomialIwahoriCosetToIwahoriCoset H J).app R) :=
  (QuotientGroup.injective_mapComap ((polynomialLoopToLoop k H).app R).hom
    (iwahoriLoopSubgroup H J R)).comp (polynomialIwahoriCosetComapEquiv H J R).injective

/-- Expansion commutes with forgetting Iwahori level. -/
theorem iwahoriCosetProjection_polynomialIwahoriCosetToIwahoriCoset (R : CommAlgCat.{u} k)
    (q : (cosetPresheaf.{0} (polynomialIwahoriIncl H J)).obj R) :
    iwahoriCosetProjection H J R ((polynomialIwahoriCosetToIwahoriCoset H J).app R q) =
      cosetPresheaf.objEquiv _ R ((polynomialLoopCosetToLoopCoset k H).app R
        ((polynomialIwahoriCosetProjection H J).app R q)) := by
  induction q using cosetPresheaf.induction_on with | h g =>
  rw [polynomialIwahoriCosetToIwahoriCoset_app_mk, iwahoriCosetProjection_mk,
    polynomialIwahoriCosetProjection_app_mk, polynomialLoopCosetToLoopCoset_app_mk,
    cosetPresheaf.objEquiv_mk]

/-- A constant formal flag is represented by the corresponding constant polynomial loop. -/
private theorem comparison_constant (R : CommAlgCat.{u} k)
    (a : (pointsFunctor (H := H)).obj R) :
    (polynomialIwahoriCosetToIwahoriCoset H J).app R (cosetPresheaf.mk _ R
      ((positivePolynomialLoopToPolynomialLoop k H).app R
        ((constantPositivePolynomialLoop k H).app R a))) =
      constantIwahoriCoset H J R (QuotientGroup.mk a) := by
  rw [polynomialIwahoriCosetToIwahoriCoset_app_mk,
    positivePolynomialLoopToPolynomialLoop_comp_polynomialLoopToLoop_app_apply]
  let b := (constantPositivePolynomialLoop k H).app R a
  have hev := NatTrans.congr_app
    (constantPositivePolynomialLoop_comp_positivePolynomialLoopEvalZero k H) R
  rw [NatTrans.comp_app, NatTrans.id_app] at hev
  have ha : (positivePolynomialLoopEvalZero k H).app R b = a :=
    (GrpCat.comp_apply ((constantPositivePolynomialLoop k H).app R)
      ((positivePolynomialLoopEvalZero k H).app R) a).symm.trans
      ((ConcreteCategory.congr_hom hev a).trans (GrpCat.id_apply _ _))
  exact (constantIwahoriCoset_mk_positiveLoopEvalZero H J R
    ((positivePolynomialLoopToPositiveLoop k H).app R b)).symm.trans
      (congrArg (fun x ↦ constantIwahoriCoset H J R (QuotientGroup.mk x))
        ((positiveLoopEvalZero_positivePolynomialLoopToPositiveLoop H R b).trans ha))

/-- **The square forgetting Iwahori level is a pullback on cosets.** Given a polynomial
Grassmannian coset and a formal Iwahori coset above its expansion, there is a unique
polynomial Iwahori coset above the given polynomial Grassmannian coset expanding to
the given formal Iwahori coset. -/
theorem existsUnique_polynomialIwahoriCoset (R : CommAlgCat.{u} k)
    (p : (cosetPresheaf.{0} (positivePolynomialLoopToPolynomialLoop k H)).obj R)
    (q : IwahoriCoset H J R)
    (hq : iwahoriCosetProjection H J R q =
      cosetPresheaf.objEquiv _ R ((polynomialLoopCosetToLoopCoset k H).app R p)) :
    ∃! x : (cosetPresheaf.{0} (polynomialIwahoriIncl H J)).obj R,
      (polynomialIwahoriCosetProjection H J).app R x = p ∧
        (polynomialIwahoriCosetToIwahoriCoset H J).app R x = q := by
  induction p using cosetPresheaf.induction_on with | h g =>
  simp only [polynomialLoopCosetToLoopCoset_app_mk, cosetPresheaf.objEquiv_mk] at hq
  let e := iwahoriCosetFiberEquiv H J R ((polynomialLoopToLoop k H).app R g)
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e ⟨q, hq⟩)
  let b := (positivePolynomialLoopToPolynomialLoop k H).app R
    ((constantPositivePolynomialLoop k H).app R a)
  have heq : (polynomialIwahoriCosetToIwahoriCoset H J).app R
      (cosetPresheaf.mk _ R (g * b)) = q := by
    calc
      _ = (polynomialLoopToLoop k H).app R g • constantIwahoriCoset H J R (QuotientGroup.mk a) := by
        rw [← cosetPresheaf.smul_mk, polynomialIwahoriCosetToIwahoriCoset_app_smul]
        exact congrArg (fun x : IwahoriCoset H J R ↦ (polynomialLoopToLoop k H).app R g • x)
          (comparison_constant H J R a)
      _ = q := by
        rw [ha, ← iwahoriCosetFiberEquiv_symm_coe]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨q, hq⟩)
  refine ⟨cosetPresheaf.mk _ R (g * b), ⟨?_, heq⟩, fun x hx ↦
    polynomialIwahoriCosetToIwahoriCoset_app_injective H J R (hx.2.trans heq.symm)⟩
  rw [polynomialIwahoriCosetProjection_app_mk]
  exact cosetPresheaf.mk_mul_of_mem _ g ⟨(constantPositivePolynomialLoop k H).app R a, rfl⟩

/-- A formal Iwahori coset admits a polynomial representative exactly when its
underlying Grassmannian coset does. -/
theorem mem_range_polynomialIwahoriCosetToIwahoriCoset_app_iff (R : CommAlgCat.{u} k)
    (q : IwahoriCoset H J R) :
    q ∈ Set.range ((polynomialIwahoriCosetToIwahoriCoset H J).app R) ↔
      (cosetPresheaf.objEquiv _ R).symm (iwahoriCosetProjection H J R q) ∈
        Set.range ((polynomialLoopCosetToLoopCoset.{u, u, u, 0} k H).app R) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(polynomialIwahoriCosetProjection H J).app R x,
      ((cosetPresheaf.objEquiv _ R).eq_symm_apply).mpr
        (iwahoriCosetProjection_polynomialIwahoriCosetToIwahoriCoset H J R x).symm⟩
  · rintro ⟨p, hp⟩
    have hq := (cosetPresheaf.objEquiv _ R).eq_symm_apply.mp hp
    obtain ⟨x, hx, _⟩ := existsUnique_polynomialIwahoriCoset H J R p q hq.symm
    exact ⟨x, hx.2⟩

end TauCeti.AffineGrassmannian
