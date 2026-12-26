/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Germs of pulled-back sections and stalk algebras over a specified image

For a morphism of schemes `f : X ⟶ Y`, opens `U` of `Y` and `V ≤ f ⁻¹ᵁ U` of `X`, and a point
`x ∈ V`, the square `appLE_germ` moves the germ at `x` past the pulled-back sections
`f.appLE U V e` through the stalk map at `x`. It is a simp lemma, after which `simp` continues
with Mathlib's `germ_stalkMap`; `appLE_germ_of_apply_eq` is its version at a point `y` specified
to equal `f x`.

For such a point `y`, `stalkAlgebraOfApplyEq` makes `𝒪_{X,x}` an algebra over `𝒪_{Y,y}` through
the specialization map of stalks and the stalk map of `f`. It is characterised by
`algebraMap_stalkAlgebraOfApplyEq`, its compatibility with germs
`algebraMap_stalkAlgebraOfApplyEq_comp_germ`, and its value
`algebraMap_stalkAlgebraOfApplyEq_rfl` at `y = f x`; its algebra map is local by
`isLocalHom_algebraMap_stalkAlgebraOfApplyEq`. Stating these over a specified `y` avoids
transporting along an equation of points when the image is only known propositionally, as for
points of a fibre.

The germ and stalk-algebra declarations above are adapted from the
[lookahead formalization](https://github.com/roed-math/TauCeti-w2-fresh/tree/678c1bad7a8c53d6cffb49946b9fefc73d4c0435).

The stalk maps and the corresponding algebra maps commute around a commutative square of schemes
(`stalkMap_comp_congr` and `algebraMap_stalkAlgebraOfApplyEq_comp_congr`). For a composite `a ≫ b`,
the ideal of the fibre through `x` is computed in two steps (`map_maximalIdeal_stalkMap_comp`).

Whether the maximal ideal of `𝒪_{Y, f x}` generates that of `𝒪_{X, x}` can be checked on the
localized map of sections over affine opens around `x` and `f x`
(`map_maximalIdeal_stalkMap_eq_of_appLE`).

A morphism from the spectrum of a local ring factors through `Spec 𝒪_{X,x} ⟶ X` at the image `x` of
the closed point, also when `x` is only propositionally that image
(`AlgebraicGeometry.Scheme.exists_eq_SpecMap_comp_fromSpecStalk`). For such a morphism
`t : Spec V ⟶ Y` and any morphism `g : Y ⟶ X`, the local homomorphism defined by `t ≫ g` factors
through the stalk map of `g`
(`AlgebraicGeometry.Scheme.stalkClosedPointTo_comp_apply`), so ratios of its values pass down to
`t` (`AlgebraicGeometry.Scheme.stalkClosedPointTo_stalkMap_eq_mul_and_ne_zero`).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}}

/-- Pullback to a smaller open commutes with taking germs at a point over a specified image. -/
@[reassoc]
theorem appLE_germ_of_apply_eq (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) {x : X} {y : Y} (h : f x = y) (hx : x ∈ V) (hy : y ∈ U) :
    f.appLE U V e ≫ X.presheaf.germ V x hx =
      Y.presheaf.germ U y hy ≫ Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫
        f.stalkMap x := by
  subst y
  simp only [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.app_eq_appLE,
    ← X.presheaf.germ_res (homOfLE e) x hx, Scheme.Hom.appLE_map_assoc]

/-- Pullback to a smaller open commutes with taking germs at a point, through the stalk map at
that point. The membership `f x ∈ U` is stated through `mem_preimage`, so that `simp` continues
with Mathlib's `germ_stalkMap`. -/
@[reassoc (attr := simp)]
theorem appLE_germ (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) {x : X}
    (hx : x ∈ V) :
    f.appLE U V e ≫ X.presheaf.germ V x hx =
      Y.presheaf.germ U (f x) (f.mem_preimage.mp (e hx)) ≫ f.stalkMap x := by
  have := f.appLE_germ_of_apply_eq U V e rfl hx (f.mem_preimage.mp (e hx))
  rwa [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] at this

/-- The local ring `𝒪_{Y,y}` maps to the local ring `𝒪_{X,x}` of a point over `y`, through the
stalk map of `f` at `x`. -/
@[instance_reducible]
noncomputable def stalkAlgebraOfApplyEq (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) :
    Algebra (Y.presheaf.stalk y) (X.presheaf.stalk x) :=
  (Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap x).hom.toAlgebra

/-- The algebra map of `stalkAlgebraOfApplyEq` is the specialization map of stalks followed by
the stalk map of `f`. -/
@[simp]
theorem algebraMap_stalkAlgebraOfApplyEq (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) :
    letI := f.stalkAlgebraOfApplyEq h
    algebraMap (Y.presheaf.stalk y) (X.presheaf.stalk x) =
      (Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap x).hom := by
  -- The definition is unexposed; its body is `RingHom.toAlgebra` of this ring hom.
  unfold stalkAlgebraOfApplyEq
  rfl

/-- The algebra map on stalks at equal image points commutes with germs of pulled-back sections. -/
theorem algebraMap_stalkAlgebraOfApplyEq_comp_germ (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    {x : X} {y : Y} (h : f x = y) (hx : x ∈ V) (hy : y ∈ U) :
    letI := f.stalkAlgebraOfApplyEq h
    (algebraMap (Y.presheaf.stalk y) (X.presheaf.stalk x)).comp
        (Y.presheaf.germ U y hy).hom =
      (X.presheaf.germ V x hx).hom.comp (f.appLE U V e).hom := by
  let _ := f.stalkAlgebraOfApplyEq h
  rw [f.algebraMap_stalkAlgebraOfApplyEq h]
  exact (congrArg CommRingCat.Hom.hom (f.appLE_germ_of_apply_eq U V e h hx hy)).symm

/-- Over the image point itself, the algebra map of `stalkAlgebraOfApplyEq` is the stalk map
of `f`. -/
theorem algebraMap_stalkAlgebraOfApplyEq_rfl (f : X ⟶ Y) (x : X) :
    letI := f.stalkAlgebraOfApplyEq (rfl : f x = f x)
    algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) = (f.stalkMap x).hom := by
  simp [algebraMap_stalkAlgebraOfApplyEq]

/-- The algebra map of `stalkAlgebraOfApplyEq` is a local homomorphism, so it induces a map of
residue fields. -/
theorem isLocalHom_algebraMap_stalkAlgebraOfApplyEq (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) :
    letI := f.stalkAlgebraOfApplyEq h
    IsLocalHom (algebraMap (Y.presheaf.stalk y) (X.presheaf.stalk x)) := by
  subst h
  rw [algebraMap_stalkAlgebraOfApplyEq_rfl]
  infer_instance

/-- A commutative square of schemes gives a commutative square of stalk maps at matching
points, up to the canonical stalk congruences. -/
lemma stalkMap_comp_congr {A B C D : Scheme.{u}}
    (f₁ : A ⟶ B) (g₁ : B ⟶ D) (f₂ : A ⟶ C) (g₂ : C ⟶ D) (hcomm : f₁ ≫ g₁ = f₂ ≫ g₂)
    {a : A} {b : B} {c : C} {d : D}
    (hb : f₁ a = b) (hc : f₂ a = c) (hd₁ : g₁ b = d) (hd₂ : g₂ c = d) :
    (D.presheaf.stalkCongr (.of_eq hd₁.symm)).hom ≫ g₁.stalkMap b ≫
      (B.presheaf.stalkCongr (.of_eq hb.symm)).hom ≫ f₁.stalkMap a =
    (D.presheaf.stalkCongr (.of_eq hd₂.symm)).hom ≫ g₂.stalkMap c ≫
      (C.presheaf.stalkCongr (.of_eq hc.symm)).hom ≫ f₂.stalkMap a := by
  subst hb hc hd₁
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp]
  rw [← Scheme.Hom.stalkMap_comp f₁ g₁ a, Scheme.Hom.stalkMap_congr_hom _ _ hcomm a,
    Scheme.Hom.stalkMap_comp f₂ g₂ a, TopCat.Presheaf.stalkCongr_hom]
  -- The remaining stalk congruence uses the specialization induced by the same equality.
  rfl

/-- The stalk algebra maps at corresponding points of a commutative square commute. -/
theorem algebraMap_stalkAlgebraOfApplyEq_comp_congr {A B C D : Scheme.{u}}
    (f₁ : A ⟶ B) (g₁ : B ⟶ D) (f₂ : A ⟶ C) (g₂ : C ⟶ D) (hcomm : f₁ ≫ g₁ = f₂ ≫ g₂)
    {a : A} {b : B} {c : C} {d : D}
    (hb : f₁ a = b) (hc : f₂ a = c) (hd₁ : g₁ b = d) (hd₂ : g₂ c = d) :
    letI := f₁.stalkAlgebraOfApplyEq hb
    letI := f₂.stalkAlgebraOfApplyEq hc
    letI := g₁.stalkAlgebraOfApplyEq hd₁
    letI := g₂.stalkAlgebraOfApplyEq hd₂
    (algebraMap (B.presheaf.stalk b) (A.presheaf.stalk a)).comp
        (algebraMap (D.presheaf.stalk d) (B.presheaf.stalk b)) =
      (algebraMap (C.presheaf.stalk c) (A.presheaf.stalk a)).comp
        (algebraMap (D.presheaf.stalk d) (C.presheaf.stalk c)) := by
  simpa only [algebraMap_stalkAlgebraOfApplyEq, TopCat.Presheaf.stalkCongr_hom,
    Category.assoc, CommRingCat.hom_comp, RingHom.comp_assoc] using
      congrArg CommRingCat.Hom.hom (stalkMap_comp_congr f₁ g₁ f₂ g₂ hcomm hb hc hd₁ hd₂)

/-- The ideal `𝔪_{(a ≫ b) x} 𝒪_{U,x}` of the fibre of a composite `a ≫ b` through `x` is the image
under the stalk map of `a` of the ideal `𝔪_{b (a x)} 𝒪_{V,a x}` of the fibre of `b`. -/
theorem map_maximalIdeal_stalkMap_comp {U V W : Scheme.{u}} (a : U ⟶ V) (b : V ⟶ W) (x : U) :
    (IsLocalRing.maximalIdeal (W.presheaf.stalk ((a ≫ b) x))).map ((a ≫ b).stalkMap x).hom =
      ((IsLocalRing.maximalIdeal (W.presheaf.stalk (b (a x)))).map (b.stalkMap (a x)).hom).map
        (a.stalkMap x).hom :=
  -- The stalks of `W` at `(a ≫ b) x` and at `b (a x)` agree by definition, as in the statement of
  -- `Scheme.Hom.stalkMap_comp`. The type of `φ` puts the maximal ideal in the second one.
  (congrArg (fun φ : W.presheaf.stalk (b (a x)) ⟶ _ ↦ Ideal.map φ.hom _)
    (Scheme.Hom.stalkMap_comp a b x)).trans (Ideal.map_map _ _).symm

/-- The image of the maximal ideal of `𝒪_{Y, f x}` under the stalk map of a morphism `f` generates
the maximal ideal of `𝒪_{X, x}` as soon as the image of the source maximal ideal generates the
target maximal ideal for the localized map of sections over affine opens `V ∋ x` and `U ∋ f x`
with `V ≤ f⁻¹ U`, at the primes of `x` and `f x`. -/
theorem map_maximalIdeal_stalkMap_eq_of_appLE (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) {x : X}
    (hx : x ∈ V)
    (h : (IsLocalRing.maximalIdeal
        (Localization.AtPrime (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal)).map
        (Localization.localRingHom _ (hV.primeIdealOf ⟨x, hx⟩).asIdeal (f.appLE U V hVU).hom
          congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).asIdeal).symm) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (hV.primeIdealOf ⟨x, hx⟩).asIdeal)) :
    (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  let e := IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx
  -- the commutative square of `e`, with its vertical isomorphisms as ring equivalences
  have hcomm : (Arrow.rightFunc.mapIso e).commRingCatIsoToRingEquiv.toRingHom.comp
      (f.stalkMap x).hom = (Localization.localRingHom _ _ (f.appLE U V hVU).hom
        congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).asIdeal).symm).comp
      (Arrow.leftFunc.mapIso e).commRingCatIsoToRingEquiv.toRingHom := by
    have hw := CommRingCat.hom_ext_iff.mp e.hom.w
    simp only [Arrow.mk_hom, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hw
    simp only [RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom,
      Functor.mapIso_hom, Arrow.leftFunc_map, Arrow.rightFunc_map]
    exact hw.symm
  -- retype the equivalences into `Localization.AtPrime`, where `IsLocalRing` is inferred
  let eL : Y.presheaf.stalk (f x) ≃+*
      Localization.AtPrime (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal :=
    (Arrow.leftFunc.mapIso e).commRingCatIsoToRingEquiv
  let eR : X.presheaf.stalk x ≃+* Localization.AtPrime (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    (Arrow.rightFunc.mapIso e).commRingCatIsoToRingEquiv
  exact RingHom.map_maximalIdeal_eq_of_comm _ _ eL eR hcomm h

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

universe u

/-- A morphism `l : Spec A ⟶ X` from the spectrum of a local ring sending the closed point to `x`
factors through `Spec 𝒪_{X,x} ⟶ X`. This is Mathlib's
`AlgebraicGeometry.Scheme.Spec_stalkClosedPointTo_fromSpecStalk` at a point `x` only
propositionally equal to the image of the closed point. -/
theorem exists_eq_SpecMap_comp_fromSpecStalk {X : Scheme.{u}} {A : CommRingCat.{u}}
    [IsLocalRing A] (l : Spec A ⟶ X) {x : X} (h : l (IsLocalRing.closedPoint A) = x) :
    ∃ φ : X.presheaf.stalk x ⟶ A, l = Spec.map φ ≫ X.fromSpecStalk x := by
  subst h
  exact ⟨_, (Spec_stalkClosedPointTo_fromSpecStalk l).symm⟩

/-- Pointwise form of Mathlib's `AlgebraicGeometry.Scheme.stalkClosedPointTo_comp`: the local
homomorphism defined by `t ≫ g` is the stalk map of `g` followed by the one defined by `t`. -/
theorem stalkClosedPointTo_comp_apply {X Y : Scheme.{u}} {V : CommRingCat.{u}} [IsLocalRing V]
    (t : Spec V ⟶ Y) (g : Y ⟶ X) (a : X.presheaf.stalk ((t ≫ g) (IsLocalRing.closedPoint V))) :
    (stalkClosedPointTo (t ≫ g)).hom a =
      (stalkClosedPointTo t).hom ((g.stalkMap (t (IsLocalRing.closedPoint V))).hom a) :=
  congr($(stalkClosedPointTo_comp t g).hom a)

/-- **Ratios of images pass down a composite.** Let `t : Spec V ⟶ Y` and `g : Y ⟶ X`, with `V`
local. If `φ a = u * φ b` and `φ b ≠ 0` for the local homomorphism `φ` defined by `t ≫ g`, the
images of `a` and `b` under the stalk map of `g` satisfy the same relations for the local
homomorphism defined by `t`, through which `φ` factors. -/
theorem stalkClosedPointTo_stalkMap_eq_mul_and_ne_zero {X Y : Scheme.{u}} {V : CommRingCat.{u}}
    [IsLocalRing V] (t : Spec V ⟶ Y) (g : Y ⟶ X)
    {a b : X.presheaf.stalk ((t ≫ g) (IsLocalRing.closedPoint V))} {u : V}
    (hab : (stalkClosedPointTo (t ≫ g)).hom a = u * (stalkClosedPointTo (t ≫ g)).hom b)
    (hb : (stalkClosedPointTo (t ≫ g)).hom b ≠ 0) :
    (stalkClosedPointTo t).hom ((g.stalkMap (t (IsLocalRing.closedPoint V))).hom a) =
        u * (stalkClosedPointTo t).hom ((g.stalkMap (t (IsLocalRing.closedPoint V))).hom b) ∧
      (stalkClosedPointTo t).hom ((g.stalkMap (t (IsLocalRing.closedPoint V))).hom b) ≠ 0 := by
  rw [← stalkClosedPointTo_comp_apply, ← stalkClosedPointTo_comp_apply]
  exact ⟨hab, hb⟩

end AlgebraicGeometry.Scheme
