/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk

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

These declarations are adapted from the
[lookahead formalization](https://github.com/roed-math/TauCeti-w2-fresh/tree/678c1bad7a8c53d6cffb49946b9fefc73d4c0435).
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

open IsLocalRing IsLocalRing.PrimeSpectrum in
/-- Compatibility of stalk maps with `Y.fromSpecStalk y` on an affine chart `Spec B ⟶ Z`. -/
theorem stalkMap_comp_fromSpecStalk_apply {B : Type u} [CommRing B]
    {Z : Scheme.{u}} {y : Y} [Algebra (Y.presheaf.stalk y) B]
    (b : Z ⟶ Y) (c : Spec (.of B) ⟶ Z)
    (hc : c ≫ b = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) B)) ≫
      Y.fromSpecStalk y)
    {𝔭 : Ideal B} [𝔭.IsPrime] {η : Z} (hcη : c ⟨𝔭, inferInstance⟩ = η) (hby : b η = y)
    (hunder : maximalIdeal (Y.presheaf.stalk y) = 𝔭.comap (algebraMap (Y.presheaf.stalk y) B))
    (x : Y.presheaf.stalk y) :
    (((Z.presheaf.stalkCongr (.of_eq hcη.symm)).hom ≫ c.stalkMap ⟨𝔭, inferInstance⟩).hom)
      (((Y.presheaf.stalkCongr (.of_eq hby.symm)).hom ≫ b.stalkMap η).hom x) =
      (StructureSheaf.toStalk (CommRingCat.of B) ⟨𝔭, inferInstance⟩).hom
        (algebraMap (Y.presheaf.stalk y) B x) := by
  let R := Y.presheaf.stalk y; let fB : R ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R B)
  have hpt : Spec.map fB ⟨𝔭, inferInstance⟩ = closedPoint R := PrimeSpectrum.ext hunder.symm
  have hres : (Y.presheaf.stalkCongr (.of_eq Y.fromSpecStalk_closedPoint.symm)).hom ≫
      (Y.fromSpecStalk y).stalkMap (closedPoint R) = (stalkClosedPointIso R).inv :=
    (cancel_mono (stalkClosedPointIso R).hom).mp <| by
      rw [Category.assoc, Iso.inv_hom_id, ← Scheme.stalkClosedPointTo,
        Scheme.stalkClosedPointTo_fromSpecStalk y]
      exact (Y.presheaf.stalkCongr (.of_eq Y.fromSpecStalk_closedPoint)).inv_hom_id
  have hst := Scheme.Hom.stalkMap_comp_congr c b (Spec.map fB) (Y.fromSpecStalk y) hc hcη hpt hby
    Y.fromSpecStalk_closedPoint
  have hts : ∀ (q₁ q₂ : PrimeSpectrum R) (hq : q₁ = q₂),
      StructureSheaf.toStalk R q₂ ≫
        ((Spec R).presheaf.stalkCongr (.of_eq hq.symm)).hom = StructureSheaf.toStalk R q₁ := by
    rintro q _ rfl; exact (congrArg (StructureSheaf.toStalk R q ≫ ·)
      ((Spec R).presheaf.stalkSpecializes_refl q)).trans (Category.comp_id _)
  have hlin : (Y.presheaf.stalkCongr (.of_eq hby.symm)).hom ≫ b.stalkMap η ≫
      (Z.presheaf.stalkCongr (.of_eq hcη.symm)).hom ≫ c.stalkMap ⟨𝔭, inferInstance⟩ =
      fB ≫ StructureSheaf.toStalk (CommRingCat.of B) ⟨𝔭, inferInstance⟩ :=
    by
      rw [hst, ← Category.assoc, hres, stalkClosedPointIso_inv]
      exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (hts _ _ hpt)).trans (stalkMap_toStalk fB ⟨𝔭, inferInstance⟩)
  exact congrArg (fun k : R ⟶ _ ↦ k.hom x) hlin

end AlgebraicGeometry.Scheme.Hom
