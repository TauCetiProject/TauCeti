/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.CategoryTheory.EffectiveEpi.Descent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

import TauCeti.AlgebraicGeometry.Descent.Gluing
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.AffineCover
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.CategoryTheory.EffectiveEpi.DescentDatum
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.Points
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.ReflectsIsomorphisms

/-!
# Effective descent of elliptic curves

Let `p : S' ⟶ S` be a surjective, flat and quasi-compact morphism of schemes. A descent datum
relative to `p` on an elliptic curve `E` over `S'` need only preserve the zero section to be
effective: `E` with its zero section descends to a scheme over `S` with a section, and this pointed
scheme admits a Weierstrass atlas, so it is an elliptic curve
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_baseChange_hom_isIso`). No choice of local
Weierstrass equations of `E` is preserved. The descended curve, together with the identification of
its base change with `E`, is unique up to a unique isomorphism compatible with the identifications,
and this isomorphism preserves the zero sections
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero_comp_descendIso_hom_left`).

Descent data on schemes are not effective in general, and the usual proof for elliptic curves uses
the relatively ample line bundle `𝒪(3[0])`. The proof here descends Weierstrass equations instead.
Over an affine open `Spec A` of `S`, the curve `E` has a global Weierstrass equation `W` over an
affine étale cover of the quasi-compact preimage of `Spec A`, hence over a faithfully flat
`A`-algebra `B`.

1. The action of the descent datum on the fibres of `projModel W` is by pointed isomorphisms, so it
   is given by changes of variables. They form a descent cocycle over `B ⊗[A] B`.
2. Locally on `Spec A`, the cocycle is a coboundary, so that a change of variables carries `W` to
   an equation `W₀` with coefficients in a localization `A'` of `A`
   (`WeierstrassCurve.VariableChange.IsDescentCocycle.exists_notMem_and_smul_map_eq_map`).
3. The resulting morphism to `E` from the extension of `projModel W₀` to `A' ⊗[A] B` is equivariant,
   so it descends to an isomorphism of descent data from the canonical descent datum of
   `projModel W₀` to the restriction of the given one.
4. These restrictions are to stable opens, which cover `E`, and effectivity is local for such
   covers. The projective models of the equations `W₀` form the Weierstrass atlas of the descended
   curve.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_baseChange_hom_isIso`: a descent datum on an
  elliptic curve which preserves the zero section is effective.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero_comp_descendIso_hom_left`: the isomorphism
  between two descended elliptic curves which is compatible with the identifications preserves the
  zero sections.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 4.7.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, II.1.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII.
-/

public section

open CategoryTheory Limits AlgebraicGeometry WeierstrassCurve TensorProduct

universe u

namespace TauCeti.DescentDatum

/-! ### The cocycle of a Weierstrass presentation -/

section Cocycle

-- The ring homomorphism of a composite of algebra homomorphisms is the composite.
private theorem toRingHom_comp_toRingHom {A B R R' : Type u} [CommRing A] [CommRing B] [CommRing R]
    [CommRing R'] [Algebra A B] [Algebra A R] [Algebra A R'] (ψ : R →ₐ[A] R') (x : B →ₐ[A] R) :
    ψ.toRingHom.comp x.toRingHom = (ψ.comp x).toRingHom := by
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom]

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)
  {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {g : Spec (.of A) ⟶ S}
  {t : Spec (.of B) ⟶ S'} (ht : t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g)
  {W : WeierstrassCurve B} {κ : W.projModel ⟶ X.left} (hκ : IsPullback κ W.projModelOver X.hom t)

include ht in
private theorem specMap_comp_eq {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R) :
    Spec.map (CommRingCat.ofHom x.toRingHom) ≫ t ≫ p =
      Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t ≫ p := by
  have h (x : B →ₐ[A] R) : CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom x.toRingHom =
      CommRingCat.ofHom (algebraMap A R) := by
    rw [← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, x.comp_algebraMap]
  rw [ht, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, h, h]

include ht hκ in
private theorem point_comp_eq {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R)
    {V : WeierstrassCurve R} {C : VariableChange R} (hC : C • W.map x.toRingHom = V) :
    (V.projModelOver ≫ Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t) ≫ p =
      (projModelHom x.toRingHom C hC ≫ κ) ≫ X.hom ≫ p := by
  simp only [Category.assoc, reassoc_of% hκ.w, projModelHom_projModelOver_assoc,
    specMap_comp_eq ht x y]

-- `C` is the change of variables given by the action of the point `y` of `Spec B` on the fibre
-- over the point `x`.
private def IsTransition {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R)
    (C : VariableChange R) : Prop :=
  ∃ h : C • W.map y.toRingHom = W.map x.toRingHom,
    D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t)
        (projModelHom x.toRingHom 1 (one_smul _ _) ≫ κ)
        (point_comp_eq ht hκ x y (one_smul _ _)) = projModelHom y.toRingHom C h ≫ κ

section

variable {R : Type u} [CommRing R] [Algebra A R]

-- Points of the restriction of `X` to `Spec B` over the same point of `Spec B` are determined by
-- their images in `X`.
include hκ in
private theorem projModelHom_comp_inj {V : WeierstrassCurve R} {y : B →+* R}
    {C C' : VariableChange R} {h : C • W.map y = V} {h' : C' • W.map y = V}
    (H : projModelHom y C h ≫ κ = projModelHom y C' h' ≫ κ) : C = C' :=
  (projModelHom_inj h h').mp (hκ.hom_ext H (by simp))

private theorem IsTransition.smul_eq {x y : B →ₐ[A] R} {C : VariableChange R}
    (H : IsTransition D ht hκ x y C) {V : WeierstrassCurve R} {C₀ : VariableChange R}
    (h₀ : C₀ • W.map x.toRingHom = V) :
    D.smul (V.projModelOver ≫ Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t)
        (projModelHom x.toRingHom C₀ h₀ ≫ κ) (point_comp_eq ht hκ x y h₀) =
      projModelHom y.toRingHom (C₀ * C) (by rw [mul_smul, H.choose, h₀]) ≫ κ := by
  have hid := projModelHom_projModelOver (.id R) C₀ (W := W.map x.toRingHom) (V := V)
    (by rwa [WeierstrassCurve.map_id])
  rw [CommRingCat.ofHom_id, Spec.map_id] at hid
  obtain ⟨h, hC⟩ := H
  calc
    _ = projModelHom (.id R) C₀ (by rwa [WeierstrassCurve.map_id]) ≫
        D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t)
          (projModelHom x.toRingHom 1 (one_smul _ _) ≫ κ)
          (point_comp_eq ht hκ x y (one_smul _ _)) := by
      rw [D.comp_smul]
      refine D.smul_congr ?_ ?_ _
      · rw [reassoc_of% hid]
      · rw [projModelHom_id_comp_assoc (one_smul _ _) h₀]
        rw [projModelHom_congr rfl (mul_one C₀)]
    _ = _ := (congrArg (_ ≫ ·) hC).trans (projModelHom_id_comp_assoc h h₀ κ)

private theorem IsTransition.unique {x y : B →ₐ[A] R} {C C' : VariableChange R}
    (H : IsTransition D ht hκ x y C) (H' : IsTransition D ht hκ x y C') : C = C' :=
  projModelHom_comp_inj hκ (H.choose_spec.symm.trans H'.choose_spec)

private theorem IsTransition.mul {x y z : B →ₐ[A] R} {C C' : VariableChange R}
    (H : IsTransition D ht hκ x y C) (H' : IsTransition D ht hκ y z C') :
    IsTransition D ht hκ x z (C * C') := by
  refine ⟨by rw [mul_smul, H'.choose, H.choose], ?_⟩
  rw [← H'.smul_eq D ht hκ H.choose]
  refine (D.smul_smul (point_comp_eq ht hκ x y (one_smul _ _)) ?_).symm.trans
    (D.smul_congr rfl H.choose_spec _)
  rw [D.smul_hom_assoc]
  simp only [Category.assoc, specMap_comp_eq ht z y]

private theorem IsTransition.map {x y : B →ₐ[A] R} {C : VariableChange R}
    (H : IsTransition D ht hκ x y C) {R' : Type u} [CommRing R'] [Algebra A R'] (ψ : R →ₐ[A] R') :
    IsTransition D ht hκ (ψ.comp x) (ψ.comp y) (C.map ψ.toRingHom) := by
  obtain ⟨h, hC⟩ := H
  have key {z : B →ₐ[A] R} {V : WeierstrassCurve R} {V' : WeierstrassCurve R'}
      {C₀ : VariableChange R} (h : C₀ • W.map z.toRingHom = V)
      (h' : (1 : VariableChange R') • V.map ψ.toRingHom = V') :
      projModelHom ψ.toRingHom 1 h' ≫ projModelHom z.toRingHom C₀ h =
        projModelHom (ψ.comp z).toRingHom (C₀.map ψ.toRingHom) (by
          rw [← toRingHom_comp_toRingHom, ← W.map_map, map_variableChange, h, ← h', one_smul]) := by
    rw [projModelHom_comp]
    exact projModelHom_congr (toRingHom_comp_toRingHom ψ z) (one_mul _) _
  refine ⟨by rw [← toRingHom_comp_toRingHom, ← toRingHom_comp_toRingHom, ← W.map_map, ← W.map_map,
    map_variableChange, h], ?_⟩
  calc
    _ = projModelHom ψ.toRingHom 1 (one_smul_map_map (toRingHom_comp_toRingHom ψ x)) ≫
        D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t)
          (projModelHom x.toRingHom 1 (one_smul _ _) ≫ κ)
          (point_comp_eq ht hκ x y (one_smul _ _)) := by
      rw [D.comp_smul]
      refine D.smul_congr ?_ ?_ _
      · rw [projModelHom_projModelOver_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
          toRingHom_comp_toRingHom]
      · rw [reassoc_of% (key (one_smul _ (W.map x.toRingHom))
          (one_smul_map_map (toRingHom_comp_toRingHom ψ x))),
          projModelHom_congr rfl (VariableChange.map_one _)]
    _ = _ := by
      rw [hC, reassoc_of% (key h (one_smul_map_map (toRingHom_comp_toRingHom ψ x)))]

-- The action of `y` on the fibre over `x` is a pointed isomorphism, hence a change of variables.
private theorem exists_isTransition {z : S' ⟶ X.left} (hκz : W.projModelZero ≫ κ = t ≫ z)
    (hz : z ≫ X.hom = 𝟙 S')
    (hDz : ∀ {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p),
      D.smul s (s' ≫ z) (by rw [Category.assoc, reassoc_of% hz, h]) = s ≫ z)
    (x y : B →ₐ[A] R) : ∃ C, IsTransition D ht hκ x y C := by
  -- the action of `y` transports the fibre over `x` to the fibre over `y`
  have hG := D.isPullback_smul (s' := Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t)
    ((isPullback_projModelHom x.toRingHom 1 (one_smul _ (W.map x.toRingHom))).paste_horiz hκ)
    (by simpa only [Category.assoc] using specMap_comp_eq ht y x)
  let G : (W.map x.toRingHom).projModel ⟶ X.left :=
    D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t)
      (projModelHom x.toRingHom 1 (one_smul _ _) ≫ κ) (point_comp_eq ht hκ x y (one_smul _ _))
  let g' := hκ.lift G (projModelOver _ ≫ Spec.map (CommRingCat.ofHom y.toRingHom))
    (by rw [hG.w, Category.assoc])
  have hg' : g' ≫ κ = G := hκ.lift_fst _ _ _
  have hgpb : IsPullback g' (projModelOver _) W.projModelOver
      (Spec.map (CommRingCat.ofHom y.toRingHom)) :=
    .of_right (by rw [hg']; exact hG) (hκ.lift_snd _ _ _) hκ
  obtain ⟨C, ⟨h, hC⟩, -⟩ := existsUnique_eq_projModelHom hgpb (hκ.hom_ext (by
      rw [Category.assoc, hg', D.comp_smul]
      refine (D.smul_congr ?_ ?_ _).trans ((hDz (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t)
        (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ t)
        (by simpa only [Category.assoc] using specMap_comp_eq ht y x)).trans ?_)
      · rw [projModelZero_projModelOver_assoc]
      · rw [projModelZero_projModelHom_assoc, hκz, Category.assoc]
      · rw [Category.assoc, Category.assoc, hκz]) (by
      rw [Category.assoc, hgpb.w, projModelZero_projModelOver_assoc, Category.assoc,
        projModelZero_projModelOver]
      exact (Category.comp_id _).symm))
  exact ⟨C, h, by rw [← hC, hg']⟩

end

open _root_.Algebra.TensorProduct in
-- A descent datum preserving the point at infinity of a Weierstrass presentation gives a descent
-- cocycle of changes of variables, whose value at each pair of points is the transition between
-- the fibres.
private theorem exists_isDescentCocycle {z : S' ⟶ X.left} (hκz : W.projModelZero ≫ κ = t ≫ z)
    (hz : z ≫ X.hom = 𝟙 S')
    (hDz : ∀ {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p),
      D.smul s (s' ≫ z) (by rw [Category.assoc, reassoc_of% hz, h]) = s ≫ z) :
    ∃ C : VariableChange (B ⊗[A] B), C.IsDescentCocycle ∧
      ∀ {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R),
        IsTransition D ht hκ x y (C.evalPair x y) := by
  obtain ⟨C, hC⟩ := exists_isTransition D ht hκ hκz hz hDz
    (includeLeft : B →ₐ[A] B ⊗[A] B) includeRight
  have h {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R) :
      IsTransition D ht hκ x y (C.evalPair x y) := by
    let ψ : B ⊗[A] B →ₐ[A] R := lift x y fun _ _ ↦ .all _ _
    have hx : ψ.comp includeLeft = x := lift_comp_includeLeft _ _ _
    have hy : ψ.comp includeRight = y := lift_comp_includeRight' _ _ _
    have := hC.map D ht hκ ψ
    rwa [← C.evalPair_includeLeft_includeRight, VariableChange.map_evalPair, hx, hy] at this
  exact ⟨C, VariableChange.isDescentCocycle_iff.mpr
    (((h _ _).mul D ht hκ (h _ _)).unique D ht hκ (h _ _)), h⟩

end Cocycle

/-! ### The local model -/

section Model

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)
  {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {g : Spec (.of A) ⟶ S}
  {t : Spec (.of B) ⟶ S'} (ht : t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g)
  {W : WeierstrassCurve B} {κ : W.projModel ⟶ X.left} (hκ : IsPullback κ W.projModelOver X.hom t)
  {A' B' : Type u} [CommRing A'] [CommRing B'] [Algebra A A'] [Algebra A' B'] [Algebra A B']
  [IsScalarTower A A' B'] (j : B →ₐ[A] B') {W₀ : WeierstrassCurve A'} {C₀ : VariableChange B'}
  (h₀ : C₀ • W.map j.toRingHom = W₀.map (algebraMap A' B'))

include ht in
private theorem specMap_comp_eq_algebraMap :
    (Spec.map (CommRingCat.ofHom j.toRingHom) ≫ t) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap A' B')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A A')) ≫ g := by
  rw [Category.assoc, ht, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq A A' B', AlgHom.toRingHom_eq_coe,
    j.comp_algebraMap]

-- The local model `projModel W₀`, extended to `B'`, maps to `X` by the change of variables `C₀`.
private noncomputable def modelMap : (W₀.map (algebraMap A' B')).projModel ⟶ X.left :=
  projModelHom j.toRingHom C₀ h₀ ≫ κ

omit [Algebra A A'] [IsScalarTower A A' B'] in
include hκ in
private theorem isPullback_modelMap : IsPullback (modelMap (κ := κ) j h₀) (projModelOver _) X.hom
    (Spec.map (CommRingCat.ofHom j.toRingHom) ≫ t) :=
  (isPullback_projModelHom _ _ _).paste_horiz hκ

section

variable {R : Type u} [CommRing R] [Algebra A' R] [Algebra A R] [IsScalarTower A A' R]

private theorem toRingHom_comp_toRingHom_restrictScalars (x : B' →ₐ[A'] R) :
    x.toRingHom.comp j.toRingHom = ((x.restrictScalars A).comp j).toRingHom := by
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, AlgHom.coe_restrictScalars]

include h₀ in
private theorem smul_map_comp (x : B' →ₐ[A'] R) :
    C₀.map x.toRingHom • W.map ((x.restrictScalars A).comp j).toRingHom =
      W₀.map (algebraMap A' R) := by
  rw [← toRingHom_comp_toRingHom_restrictScalars, ← W.map_map, map_variableChange, h₀, W₀.map_map,
    AlgHom.toRingHom_eq_coe, x.comp_algebraMap]

private theorem projModelHom_modelMap (x : B' →ₐ[A'] R) :
    projModelHom x.toRingHom 1 (one_smul_map_map (W := W₀) x.comp_algebraMap) ≫
        modelMap (κ := κ) j h₀ =
      projModelHom ((x.restrictScalars A).comp j).toRingHom (C₀.map x.toRingHom)
        (smul_map_comp j h₀ x) ≫ κ := by
  rw [modelMap, projModelHom_comp_assoc,
    projModelHom_congr (toRingHom_comp_toRingHom_restrictScalars j x) (one_mul _)]

end

-- Let `Spec R` be the product of `Spec B'` with itself over `Spec A'`. Two points of the extension
-- of `projModel W₀` to `B'` with the same image in `projModel W₀` are the two projections of a
-- point of its extension to `R`.
private theorem exists_comp_projModelHom_eq {R : Type u} [CommRing R] [Algebra A' R]
    {x y : B' →ₐ[A'] R} (hR : IsKernelPair (Spec.map (CommRingCat.ofHom (algebraMap A' B')))
      (Spec.map (CommRingCat.ofHom x.toRingHom)) (Spec.map (CommRingCat.ofHom y.toRingHom)))
    {Z : Scheme.{u}} {a b : Z ⟶ (W₀.map (algebraMap A' B')).projModel}
    (h : a ≫ W₀.projModelBaseChange _ = b ≫ W₀.projModelBaseChange _) :
    ∃ c : Z ⟶ (W₀.map (algebraMap A' R)).projModel,
      c ≫ projModelHom x.toRingHom 1 (one_smul_map_map x.comp_algebraMap) = a ∧
        c ≫ projModelHom y.toRingHom 1 (one_smul_map_map y.comp_algebraMap) = b :=
  let c := (W₀.isKernelPair_projModelBaseChange x.comp_algebraMap y.comp_algebraMap hR).lift' a b h
  ⟨c.val, c.property⟩

-- The map to `X` from the extension of the local model to `B'` is equivariant.
private theorem smul_modelMap {C : VariableChange (B ⊗[A] B)}
    (hC : ∀ {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R),
      IsTransition D ht hκ x y (C.evalPair x y))
    (hC₀ : ∀ {R : Type u} [CommRing R] [Algebra A R] [Algebra A' R] [IsScalarTower A A' R]
      (x y : B' →ₐ[A'] R), C₀.map x.toRingHom *
        C.evalPair ((x.restrictScalars A).comp j) ((y.restrictScalars A).comp j) =
          C₀.map y.toRingHom)
    {Z : Scheme.{u}} {a b : Z ⟶ (W₀.map (algebraMap A' B')).projModel}
    (h : a ≫ W₀.projModelBaseChange _ = b ≫ W₀.projModelBaseChange _)
    (h' : (b ≫ projModelOver _ ≫ Spec.map (CommRingCat.ofHom j.toRingHom) ≫ t) ≫ p =
      (a ≫ modelMap (κ := κ) j h₀) ≫ X.hom ≫ p) :
    D.smul (b ≫ projModelOver _ ≫ Spec.map (CommRingCat.ofHom j.toRingHom) ≫ t)
      (a ≫ modelMap (κ := κ) j h₀) h' =
        b ≫ modelMap (κ := κ) j h₀ := by
  -- it suffices to treat the two coordinate points of `B'` in `B' ⊗ B'`
  let x : B' →ₐ[A'] B' ⊗[A'] B' := _root_.Algebra.TensorProduct.includeLeft
  let y : B' →ₐ[A'] B' ⊗[A'] B' := _root_.Algebra.TensorProduct.includeRight
  obtain ⟨c, ha, hb⟩ := exists_comp_projModelHom_eq (x := x) (y := y)
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A' B' B')) h
  have hT := hC ((x.restrictScalars A).comp j) ((y.restrictScalars A).comp j)
  have hs := hT.smul_eq D ht hκ (smul_map_comp j h₀ x)
  calc
    _ = c ≫ D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom
          ((y.restrictScalars A).comp j).toRingHom) ≫ t) _
          (point_comp_eq ht hκ _ _ (smul_map_comp j h₀ x)) := by
      rw [D.comp_smul]
      refine D.smul_congr ?_ (by rw [← projModelHom_modelMap j h₀ x, reassoc_of% ha]) _
      rw [← hb, Category.assoc, projModelHom_projModelOver_assoc, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp, toRingHom_comp_toRingHom_restrictScalars]
    _ = _ := by
      rw [hs, projModelHom_congr rfl (hC₀ x y), ← projModelHom_modelMap j h₀ y,
        reassoc_of% hb]

section Descend

variable {g' : Spec (.of A') ⟶ S} (ht' : (Spec.map (CommRingCat.ofHom j.toRingHom) ≫ t) ≫ p =
    Spec.map (CommRingCat.ofHom (algebraMap A' B')) ≫ g')
  [Flat (pullback.lift _ _ ht'.symm)] [Surjective (pullback.lift _ _ ht'.symm)]
  [LocallyOfFinitePresentation (pullback.lift _ _ ht'.symm)]

include ht' in
-- The local model `projModel W₀` presents `D` over `Spec A'`.
private theorem exists_hom_projModel (h₀ : C₀ • W.map j.toRingHom = W₀.map (algebraMap A' B'))
    {C : VariableChange (B ⊗[A] B)}
    (hC : ∀ {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R),
      IsTransition D ht hκ x y (C.evalPair x y))
    (hC₀ : ∀ {R : Type u} [CommRing R] [Algebra A R] [Algebra A' R] [IsScalarTower A A' R]
      (x y : B' →ₐ[A'] R), C₀.map x.toRingHom *
        C.evalPair ((x.restrictScalars A).comp j) ((y.restrictScalars A).comp j) =
          C₀.map y.toRingHom)
    {z : S' ⟶ X.left} (hκz : W.projModelZero ≫ κ = t ≫ z) :
    ∃ f : Hom (baseChange p (Over.mk (W₀.projModelOver ≫ g'))) D,
      IsPullback f.hom.left (pullback.lift (pullback.fst (W₀.projModelOver ≫ g') p ≫
        W₀.projModelOver) (pullback.snd _ _) (by simp [pullback.condition])) X.hom
          (pullback.snd g' p) ∧
      pullback.lift (pullback.fst g' p ≫ W₀.projModelZero) (pullback.snd _ _)
        (by simp [pullback.condition]) ≫ f.hom.left = pullback.snd _ _ ≫ z := by
  have hb := W₀.isPullback_projModelBaseChange (algebraMap A' B')
  have hk := isPullback_modelMap hκ j h₀
  obtain ⟨f, hf⟩ := exists_hom_of_cover D ht' hb hk.w (smul_modelMap D ht hκ j h₀ hC hC₀)
  refine ⟨f, .of_left_of_reflectsIsomorphisms (h₂₁ := pullback.lift _ _ ht'.symm)
    (v₁₁ := projModelOver _) ?_ (hb.flip.pullbackLift_pullbackLift ht').flip ?_, ?_⟩
  · rw [pullback.lift_snd]
    exact hk.of_iso (.refl _) (.refl _) (.refl _) (.refl _) (by simpa using hf.symm) (by simp)
      (by simp) (by simp)
  · rw [pullback.lift_snd]
    exact Over.w f.hom
  · rw [← cancel_epi (pullback.lift _ _ ht'.symm)]
    have hz : pullback.lift _ _ ht'.symm ≫ pullback.lift (f := W₀.projModelOver ≫ g') (g := p)
        (pullback.fst g' p ≫ W₀.projModelZero) (pullback.snd _ _)
          (by simp [pullback.condition]) = projModelZero _ ≫
          pullback.lift (f := W₀.projModelOver ≫ g') (g := p)
            (W₀.projModelBaseChange (algebraMap A' B'))
            (projModelOver _ ≫ Spec.map (CommRingCat.ofHom j.toRingHom) ≫ t)
              (by simp only [ht', hb.w_assoc, Category.assoc]) := by
      apply pullback.hom_ext <;> simp [projModelZero_projModelBaseChange]
    rw [pullback.lift_snd_assoc]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.hom.left) hz).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf).trans ?_)))
    rw [modelMap, projModelZero_projModelHom_assoc, hκz, Category.assoc]

end Descend

end Model

open _root_.Algebra.TensorProduct in
-- If `X` has an elliptic Weierstrass equation over an affine étale cover of the base change of
-- `Spec A`, compatible with the descent datum on the zero section, then the descent datum is that
-- of an elliptic Weierstrass curve over a principal open of `Spec A`, defined by an element outside
-- any given proper ideal of `A`.
private theorem exists_notMem_and_hom_projModel {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'}
    (D : DescentDatum p X) {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] {g : Spec (.of A) ⟶ S} {t : Spec (.of B) ⟶ S'}
    (ht : t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g)
    [Etale (pullback.lift _ _ ht.symm)] [Surjective (pullback.lift _ _ ht.symm)]
    {W : WeierstrassCurve B} [W.IsElliptic] {κ : W.projModel ⟶ X.left}
    (hκ : IsPullback κ W.projModelOver X.hom t) {z : S' ⟶ X.left}
    (hκz : W.projModelZero ≫ κ = t ≫ z) (hz : z ≫ X.hom = 𝟙 S')
    (hDz : ∀ {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p),
      D.smul s (s' ≫ z) (by rw [Category.assoc, reassoc_of% hz, h]) = s ≫ z)
    {I : Ideal A} (hI : I ≠ ⊤) :
    ∃ f ∉ I, ∃ (W₀ : WeierstrassCurve (Localization.Away f)) (g' : Spec _ ⟶ S)
      (φ : Hom (baseChange p (Over.mk (W₀.projModelOver ≫ g'))) D),
      g' = Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) ≫ g ∧
      W₀.IsElliptic ∧
      IsPullback φ.hom.left (pullback.lift (pullback.fst (W₀.projModelOver ≫ g') p ≫
        W₀.projModelOver) (pullback.snd _ _) (by simp [pullback.condition])) X.hom
          (pullback.snd g' p) ∧
      pullback.lift (pullback.fst g' p ≫ W₀.projModelZero) (pullback.snd _ _)
        (by simp [pullback.condition]) ≫ φ.hom.left = pullback.snd _ _ ≫ z := by
  -- the cocycle of changes of variables is a coboundary on a principal open
  obtain ⟨C, hC, hCD⟩ := exists_isDescentCocycle D ht hκ hκz hz hDz
  obtain ⟨f, hf, hloc⟩ := hC.exists_notMem_and_smul_map_eq_map (W := W)
    (by simpa using (hCD (includeLeft : B →ₐ[A] B ⊗[A] B) includeRight).choose) hI
  obtain ⟨W₀, C₀, h₀, hC₀⟩ := hloc (Localization.Away f)
  have ht' := specMap_comp_eq_algebraMap (A' := Localization.Away f) ht
    (includeRight : B →ₐ[A] Localization.Away f ⊗[A] B)
  have hq := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct A (Localization.Away f) B)).flip.pullbackLift_pullbackLift
      ht
  have : Etale (pullback.lift _ _ ht'.symm) := MorphismProperty.of_isPullback hq ‹_›
  have : Surjective (pullback.lift _ _ ht'.symm) := MorphismProperty.of_isPullback hq ‹_›
  obtain ⟨φ, hφ, hφz⟩ := exists_hom_projModel D ht hκ _ ht' h₀ hCD hC₀ hκz
  have : (W₀.map (algebraMap _ (Localization.Away f ⊗[A] B))).IsElliptic :=
    h₀ ▸ (isElliptic_smul_iff _ _).mpr inferInstance
  exact ⟨f, hf, W₀, _, φ, rfl, (isElliptic_map_iff (algebraMap _ _)).mp this, hφ, hφz⟩

/-! ### Descent of elliptic curves -/

section Main

open TauCeti.AlgebraicGeometry

variable {S S' : Scheme.{u}} {p : S' ⟶ S} [Surjective p] [Flat p] [QuasiCompact p]
  {E : EllipticCurveGeom S'} (D : DescentDatum p (Over.mk E.structureMap))

-- Around every point of `S`, the elliptic curve with its descent datum is the projective model of
-- an elliptic Weierstrass curve over a principal open subscheme of an affine open.
private theorem exists_localModel
    (hD : ∀ {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p),
      D.smul s (s' ≫ E.zero) (by simp [h]) = s ≫ E.zero) (s : S) :
    ∃ (A' : Type u) (_ : CommRing A') (g' : Spec (.of A') ⟶ S) (W₀ : WeierstrassCurve A')
      (f : Hom (baseChange p (Over.mk (W₀.projModelOver ≫ g'))) D),
      IsOpenImmersion g' ∧ s ∈ Set.range g' ∧ W₀.IsElliptic ∧
      IsPullback f.hom.left (pullback.lift (pullback.fst (W₀.projModelOver ≫ g') p ≫
        W₀.projModelOver) (pullback.snd _ _) (by simp [pullback.condition])) E.structureMap
          (pullback.snd g' p) ∧
      pullback.lift (pullback.fst g' p ≫ W₀.projModelZero) (pullback.snd _ _)
        (by simp [pullback.condition]) ≫ f.hom.left = pullback.snd _ _ ≫ E.zero := by
  -- a global Weierstrass equation over an affine étale cover `q` of the preimage of an affine open
  obtain ⟨V, hV, hsV, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  let g : Spec (.of Γ(S, V)) ⟶ S := hV.fromSpec
  have : IsOpenImmersion g := hV.isOpenImmersion_fromSpec
  obtain ⟨x, hx⟩ : s ∈ Set.range g := by
    rw [hV.range_fromSpec]
    exact hsV
  have : CompactSpace ↥(pullback g p) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst g p)
  obtain ⟨B, _, q, W, κ, _, _, _, hκ, hκz⟩ :=
    (E.baseChange (pullback.snd g p)).exists_isPullback_projModel
  let := (Spec.preimage (q ≫ pullback.fst g p)).hom.toAlgebra
  have hqg : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) B)) = q ≫ pullback.fst g p :=
    Spec.map_preimage _
  have ht : (q ≫ pullback.snd g p) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) B)) ≫ g := by
    rw [hqg, Category.assoc, Category.assoc, pullback.condition]
  have : Module.FaithfullyFlat Γ(S, V) B := by
    have h : Flat (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) B))) ∧
        Surjective (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) B))) := by
      rw [hqg]
      exact ⟨inferInstance, inferInstance⟩
    exact RingHom.faithfullyFlat_algebraMap_iff.mp ((flat_and_surjective_SpecMap_iff _).mp h)
  have hq : pullback.lift _ _ ht.symm = q := by apply pullback.hom_ext <;> simp [hqg]
  have : Etale (pullback.lift _ _ ht.symm) := by rwa [hq]
  have : Surjective (pullback.lift _ _ ht.symm) := by rwa [hq]
  let 𝔭 : PrimeSpectrum Γ(S, V) := x
  obtain ⟨f, hf, W₀, g', φ, rfl, h⟩ := exists_notMem_and_hom_projModel D ht
    (hκ.paste_horiz (E.isPullback_baseChange (pullback.snd g p)))
    (z := E.zero) (by rw [reassoc_of% hκz]; simp) E.zero_comp hD 𝔭.isPrime.ne_top
  refine ⟨Localization.Away f, inferInstance, _, W₀, φ, inferInstance, ?_, h⟩
  obtain ⟨y, hy⟩ : 𝔭 ∈ Set.range (PrimeSpectrum.comap (algebraMap _ (Localization.Away f))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ f]
    exact hf
  exact ⟨y, (Scheme.Hom.comp_apply _ _ _).trans ((congrArg g hy).trans hx)⟩

-- The descent datum is effective: the local models present it on a cover by stable opens.
private theorem exists_hom_isIso
    (hD : ∀ {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p),
      D.smul s (s' ≫ E.zero) (by simp [h]) = s ≫ E.zero) :
    ∃ (Y : Over S) (f : Hom (baseChange p Y) D), IsIso f.hom := by
  choose A' _ g' W₀ φ hg' hs _ hφ _ using exists_localModel D hD
  have (s : S) : IsOpenImmersion (φ s).hom.left :=
    MorphismProperty.of_isPullback (hφ s).flip inferInstance
  have hU : ⨆ s, (φ s).hom.left.opensRange = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
    let s : S := p (E.structureMap x)
    obtain ⟨y, hy⟩ := hs s
    obtain ⟨y', -, hy'⟩ := Scheme.Pullback.exists_preimage_pullback y (E.structureMap x) hy
    obtain ⟨x', hx', -⟩ := Scheme.exists_preimage_of_isPullback (hφ s) x y' hy'.symm
    exact ⟨s, x', hx'⟩
  exact exists_baseChange_hom_isIso_of_iSup_eq_top _ hU (fun s ↦ (φ s).isStable_opensRange)
    fun s ↦ ⟨_, _, (φ s).isIso_codRestrict_hom (φ s).isStable_opensRange rfl⟩

-- The local model over `S`: the presentation `φ` of `D` over `Spec A'`, compared with an effective
-- presentation `f`, descends to a presentation of `Y` over `Spec A'`.
private theorem exists_isPullback_of_localModel {Y : Over S} (f : Hom (baseChange p Y) D)
    [IsIso f.hom] {zero : S ⟶ Y.left} (hzero : p ≫ zero = E.zero ≫ (inv f.hom).left ≫
      pullback.fst Y.hom p) {A' : Type u} [CommRing A'] {g' : Spec (.of A') ⟶ S}
    {W₀ : WeierstrassCurve A'} (φ : Hom (baseChange p (Over.mk (W₀.projModelOver ≫ g'))) D)
    (hφ : IsPullback φ.hom.left (pullback.lift (pullback.fst (W₀.projModelOver ≫ g') p ≫
        W₀.projModelOver) (pullback.snd _ _) (by simp [pullback.condition])) E.structureMap
          (pullback.snd g' p))
    (hφz : pullback.lift (pullback.fst g' p ≫ W₀.projModelZero) (pullback.snd _ _)
        (by simp [pullback.condition]) ≫ φ.hom.left = pullback.snd _ _ ≫ E.zero) :
    ∃ k : W₀.projModel ⟶ Y.left, IsPullback k W₀.projModelOver Y.hom g' ∧
      W₀.projModelZero ≫ k = g' ≫ zero := by
  let k : Over.mk (W₀.projModelOver ≫ g') ⟶ Y := (f.inv.comp φ).descend
  have hk : pullback.fst (W₀.projModelOver ≫ g') p ≫ k.left =
      φ.hom.left ≫ (inv f.hom).left ≫ pullback.fst Y.hom p := by
    refine (Hom.fst_comp_descend_left (f.inv.comp φ)).trans ?_
    simp
  have hf : IsPullback (inv f.hom).left E.structureMap (pullback.snd Y.hom p) (𝟙 S') := by
    have : IsIso (inv f.hom).left := (Over.forget S').map_isIso (inv f.hom)
    exact .of_horiz_isIso ⟨by simpa using Over.w (inv f.hom)⟩
  have hb : IsPullback (pullback.fst (W₀.projModelOver ≫ g') p) (pullback.lift
      (pullback.fst _ _ ≫ W₀.projModelOver) (pullback.snd _ _) (by simp [pullback.condition]))
        W₀.projModelOver (pullback.fst g' p) := by
    have h := isPullback_baseChangeHom p (Over.homMk W₀.projModelOver rfl :
      Over.mk (W₀.projModelOver ≫ g') ⟶ Over.mk g')
    rw [baseChangeHom_hom] at h
    exact h.flip
  refine ⟨k.left, .of_left_of_reflectsIsomorphisms (h₂₁ := pullback.fst g' p) ?_ hb (Over.w k), ?_⟩
  · rw [hk, pullback.condition (f := g') (g := p)]
    simpa using hφ.paste_horiz (hf.paste_horiz (.of_hasPullback Y.hom p))
  · rw [← cancel_epi (pullback.fst g' p), pullback.condition_assoc, hzero, ← reassoc_of% hφz, ← hk]
    simp

-- The local models form a Weierstrass atlas of an effective presentation `Y` of `D`.
private theorem nonempty_atlas
    (hD : ∀ {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p),
      D.smul s (s' ≫ E.zero) (by simp [h]) = s ≫ E.zero)
    {Y : Over S} (f : Hom (baseChange p Y) D) [IsIso f.hom] {zero : S ⟶ Y.left}
    (hzero : p ≫ zero = E.zero ≫ (inv f.hom).left ≫ pullback.fst Y.hom p) :
    Nonempty (PointedWeierstrassAtlas Y.hom zero) := by
  choose A' _ g' W₀ φ hg' hs hW hφ hφz using exists_localModel D hD
  choose k hk hkz using fun s ↦ exists_isPullback_of_localModel D f hzero (φ s) (hφ s) (hφz s)
  exact ⟨{
    index := S
    chart s := {
      base := Spec (.of (A' s))
      baseMap := g' s
      baseMap_open := hg' s
      ring := .of (A' s)
      baseIso := .refl _
      equation := W₀ s
      equation_elliptic := hW s
      pullbackCarrier := (W₀ s).projModel
      toTotal := k s
      toBase := (W₀ s).projModelOver
      isPullback := hk s
      modelIso := .refl _
      modelIso_over := by simp
      pulledZero := (W₀ s).projModelZero
      pulledZero_toBase := projModelZero_projModelOver _
      pulledZero_toTotal := hkz s
      modelIso_zero := by simp }
    covers s := ⟨s, hs s⟩ }⟩

end Main

end TauCeti.DescentDatum

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

open DescentDatum

variable {S S' : Scheme.{u}} {p : S' ⟶ S}

/-- **Effective descent of elliptic curves.** Let `p : S' ⟶ S` be surjective, flat and
quasi-compact, let `E` be an elliptic curve over `S'`, and let `D` be a descent datum on `E`
relative to `p` which preserves the zero section: a point `s` of `S'` moves the zero of the fibre
over `s'` to the zero of the fibre over `s`. Then `D` is effective: there are an elliptic curve `E₀`
over `S` and an isomorphism `f` from the canonical descent datum on `E₀ ×_S S'` to `D`, which
carries the zero section to the zero section. -/
theorem exists_baseChange_hom_isIso [Surjective p] [Flat p] [QuasiCompact p]
    (E : EllipticCurveGeom S')
    (D : DescentDatum p (Over.mk E.structureMap))
    (hD : pullback.lift (pullback.fst p p) (pullback.snd p p ≫ E.zero)
      (by simp [pullback.condition]) ≫ D.act = pullback.fst p p ≫ E.zero) :
    ∃ (E₀ : EllipticCurveGeom S) (f : Hom (baseChange p (Over.mk E₀.structureMap)) D),
      IsIso f.hom ∧ pullback.lift (p ≫ E₀.zero) (𝟙 S') (by simp) ≫ f.hom.left = E.zero := by
  have hD' {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p) :
      D.smul s (s' ≫ E.zero) (by simp [h]) = s ≫ E.zero := by
    have := pullback.lift s s' h ≫= hD
    rw [pullback.lift_fst_assoc, ← Category.assoc] at this
    rw [← this, smul_def]
    congr 1
    apply pullback.hom_ext <;> simp
  obtain ⟨Y, f, hf⟩ := exists_hom_isIso D hD'
  have hfz : (E.zero ≫ (inv f.hom).left) ≫ pullback.snd Y.hom p = 𝟙 S' := by
    rw [Category.assoc]
    exact (congrArg (E.zero ≫ ·) (Over.w (inv f.hom))).trans E.zero_comp
  have hs : pullback.fst p p ≫ (E.zero ≫ (inv f.hom).left) ≫ pullback.fst Y.hom p =
      pullback.snd p p ≫ (E.zero ≫ (inv f.hom).left) ≫ pullback.fst Y.hom p := by
    have h := f.inv.lift_act_comp_fst (pullback.fst p p) (pullback.snd p p ≫ E.zero)
      (by simp [pullback.condition])
    rw [reassoc_of% hD] at h
    simpa using h
  let zero : S ⟶ Y.left := descendSection p Y.hom (E.zero ≫ (inv f.hom).left) hs
  have hzero : p ≫ zero = E.zero ≫ (inv f.hom).left ≫ pullback.fst Y.hom p :=
    (comp_descendSection _ _ _ _).trans (Category.assoc _ _ _)
  refine ⟨⟨Y.left, Y.hom, zero, nonempty_atlas D hD' f hzero⟩, f, hf, ?_⟩
  have h : pullback.lift (p ≫ zero) (𝟙 S') (by
      rw [Category.assoc, descendSection_comp _ _ _ hfz, Category.comp_id, Category.id_comp]) =
        E.zero ≫ (inv f.hom).left :=
    .trans (by ext <;> simp [hzero]) (pullbackSection_descendSection p Y.hom _ hfz hs)
  refine (congrArg (· ≫ f.hom.left) h).trans ?_
  rw [Category.assoc, ← Over.comp_left, IsIso.inv_hom_id]
  exact Category.comp_id _

/-- **Uniqueness of the descended elliptic curve.** Let `E₀` and `E₁` be elliptic curves over `S`
whose canonical descent data are identified with the same descent datum `D`, by `f₀` and `f₁`, and
suppose that both identifications carry the zero section to the same section `z`. Then the unique
isomorphism `E₀ ≅ E₁` compatible with `f₀` and `f₁` (`DescentDatum.Hom.descendIso`) preserves the
zero sections. The base changes `Eᵢ ×_S S' ⟶ Eᵢ` of `p` need only be effective epimorphisms, as they
are if `p` is flat, surjective, and quasi-compact or locally of finite presentation. -/
theorem zero_comp_descendIso_hom_left {E₀ E₁ : EllipticCurveGeom S}
    [EffectiveEpi (pullback.fst (Over.mk E₀.structureMap).hom p)]
    [EffectiveEpi (pullback.fst (Over.mk E₁.structureMap).hom p)]
    {X : Over S'} {D : DescentDatum p X} {z : S' ⟶ X.left}
    (f₀ : Hom (baseChange p (Over.mk E₀.structureMap)) D) [IsIso f₀.hom]
    (f₁ : Hom (baseChange p (Over.mk E₁.structureMap)) D) [IsIso f₁.hom]
    (h₀ : pullback.lift (p ≫ E₀.zero) (𝟙 S') (by simp) ≫ f₀.hom.left = z)
    (h₁ : pullback.lift (p ≫ E₁.zero) (𝟙 S') (by simp) ≫ f₁.hom.left = z) :
    E₀.zero ≫ (f₀.descendIso f₁).hom.left = E₁.zero := by
  -- `p` is an epimorphism, as its base change to `E₀` is one and `E₀` has a section
  have : Epi p := ⟨fun u v h ↦ by
    have h' : (Over.mk E₀.structureMap).hom ≫ u = (Over.mk E₀.structureMap).hom ≫ v := by
      rw [← cancel_epi (pullback.fst (Over.mk E₀.structureMap).hom p), pullback.condition_assoc,
        pullback.condition_assoc, h]
    simpa using E₀.zero ≫= h'⟩
  have h : z ≫ (inv f₁.hom).left = pullback.lift (p ≫ E₁.zero) (𝟙 S') (by simp) := by
    rw [← h₁, Category.assoc, ← Over.comp_left, IsIso.hom_inv_id]
    exact Category.comp_id _
  have h' := Hom.fst_comp_descend_left (f₁.inv.comp f₀)
  rw [Hom.comp_hom, Hom.inv_hom, Over.comp_left, Category.assoc] at h'
  have h'' := pullback.lift (p ≫ E₀.zero) (𝟙 S') (by simp) ≫= h'
  rw [reassoc_of% h₀, reassoc_of% h] at h''
  rw [← cancel_epi p, Hom.descendIso_hom]
  simpa using h''

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
