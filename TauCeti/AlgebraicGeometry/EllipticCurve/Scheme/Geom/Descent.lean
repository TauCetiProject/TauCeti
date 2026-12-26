/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.CategoryTheory.EffectiveEpi.Descent.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.Points
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover

import TauCeti.AlgebraicGeometry.Descent.Gluing
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.AffineCover
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.CategoryTheory.EffectiveEpi.Descent.DescentDatum
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.KernelPair
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.ReflectsIsomorphisms

/-!
# Effective descent of elliptic curves

Let `p : S' ⟶ S` be an fpqc cover of schemes (`TauCeti.AlgebraicGeometry.IsFpqcCover`), for instance
a surjective flat morphism which is quasi-compact or locally of finite presentation. A descent datum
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
Over an affine open `Spec A` of `S`, some quasi-compact open of the preimage of `Spec A` still
covers `Spec A`, and `E` has a global Weierstrass equation `W` over an affine Zariski cover `Spec B`
of it. Here `B` is a faithfully flat `A`-algebra, although `Spec B` need not cover the preimage of
`Spec A`.

1. The action of the descent datum on the fibres of `projModel W` is by pointed isomorphisms, so it
   is given by changes of variables. They form a descent cocycle over `B ⊗[A] B`.
2. Locally on `Spec A`, the cocycle is a coboundary, so that a change of variables carries `W` to
   an equation `W₀` with coefficients in a localization `A'` of `A`
   (`WeierstrassCurve.VariableChange.IsDescentCocycle.exists_notMem_and_smul_map_eq_map`).
3. The resulting morphism to `E` from the extension of `projModel W₀` to `A' ⊗[A] B` is equivariant,
   so it descends to an isomorphism of descent data from the canonical descent datum of
   `projModel W₀` to the restriction of the given one
   (`TauCeti.DescentDatum.exists_hom_of_cover`, `TauCeti.DescentDatum.Hom.isPullback_of_cover`).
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

open TauCeti.AlgebraicGeometry

/-! ### The cocycle of a Weierstrass presentation -/

section Cocycle

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)
  {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {g : Spec (.of A) ⟶ S}
  {t : Spec (.of B) ⟶ S'} (ht : t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g)
  {W : WeierstrassCurve B} {κ : W.projModel ⟶ X.left} (hκ : IsPullback κ W.projModelOver X.hom t)

include ht hκ in
private theorem point_comp_eq {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R)
    {V : WeierstrassCurve R} {C : VariableChange R} (hC : C • W.map (x : B →+* R) = V) :
    (V.projModelOver ≫ Spec.map (CommRingCat.ofHom (y : B →+* R)) ≫ t) ≫ p =
      (projModelHom (x : B →+* R) C hC ≫ κ) ≫ X.hom ≫ p := by
  simp only [Category.assoc, reassoc_of% hκ.w, projModelHom_projModelOver_assoc,
    ht, Spec.map_algHom_comp_map_algebraMap_assoc]

-- `C` is the change of variables given by the action of the point `y` of `Spec B` on the fibre
-- over the point `x`.
private def IsTransition {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R)
    (C : VariableChange R) : Prop :=
  ∃ h : C • W.map (y : B →+* R) = W.map (x : B →+* R),
    D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom (y : B →+* R)) ≫ t)
        (projModelHom (x : B →+* R) 1 (one_smul _ _) ≫ κ)
        (point_comp_eq ht hκ x y (one_smul _ _)) = projModelHom (y : B →+* R) C h ≫ κ

section

variable {R : Type u} [CommRing R] [Algebra A R]

-- Points of the restriction of `X` to `Spec B` over the same point of `Spec B` are determined by
-- their images in `X`.
include hκ in
private theorem projModelHom_comp_inj {V : WeierstrassCurve R} {y : B →+* R}
    {C C' : VariableChange R} {h : C • W.map y = V} {h' : C' • W.map y = V}
    (H : projModelHom y C h ≫ κ = projModelHom y C' h' ≫ κ) : C = C' :=
  (projModelHom_inj h h').mp (hκ.hom_ext H (by simp))

-- Transitions are compatible with extensions of coefficients `ψ` and with changes of variables `C₀`
-- in the source.
private theorem IsTransition.smul_projModelHom {x y : B →ₐ[A] R} {C : VariableChange R}
    (H : IsTransition D ht hκ x y C) {R' : Type u} [CommRing R'] [Algebra A R'] (ψ : R →ₐ[A] R')
    {V : WeierstrassCurve R'} {C₀ : VariableChange R'}
    (h₀ : C₀ • W.map (ψ.comp x : B →+* R') = V) :
    D.smul (V.projModelOver ≫ Spec.map (CommRingCat.ofHom (ψ.comp y : B →+* R')) ≫ t)
        (projModelHom (ψ.comp x : B →+* R') C₀ h₀ ≫ κ) (point_comp_eq ht hκ _ _ h₀) =
      projModelHom (ψ.comp y : B →+* R') (C₀ * C.map (ψ : R →+* R')) (by
        rw [mul_smul, map_smul_map_of_comp_eq H.choose (AlgHom.comp_toRingHom ψ y).symm
          (AlgHom.comp_toRingHom ψ x).symm, h₀]) ≫ κ := by
  obtain ⟨h, hC⟩ := H
  have h₁ : C₀ • (W.map (x : B →+* R)).map (ψ : R →+* R') = V := by
    rw [W.map_map, ← AlgHom.comp_toRingHom, h₀]
  calc
    _ = projModelHom (ψ : R →+* R') C₀ h₁ ≫
        D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom (y : B →+* R)) ≫ t)
          (projModelHom (x : B →+* R) 1 (one_smul _ _) ≫ κ)
          (point_comp_eq ht hκ x y (one_smul _ _)) := by
      rw [D.comp_smul]
      refine D.smul_congr ?_ ?_ _
      · rw [projModelHom_projModelOver_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
          ← AlgHom.comp_toRingHom]
      · rw [projModelHom_comp_assoc, projModelHom_congr (AlgHom.comp_toRingHom ψ x).symm
          (by rw [VariableChange.map_one, mul_one])]
    _ = _ := (congrArg (_ ≫ ·) hC).trans (by
      rw [projModelHom_comp_assoc, projModelHom_congr (AlgHom.comp_toRingHom ψ y).symm rfl])

private theorem IsTransition.smul_eq {x y : B →ₐ[A] R} {C : VariableChange R}
    (H : IsTransition D ht hκ x y C) {V : WeierstrassCurve R} {C₀ : VariableChange R}
    (h₀ : C₀ • W.map (x : B →+* R) = V) :
    D.smul (V.projModelOver ≫ Spec.map (CommRingCat.ofHom (y : B →+* R)) ≫ t)
        (projModelHom (x : B →+* R) C₀ h₀ ≫ κ) (point_comp_eq ht hκ x y h₀) =
      projModelHom (y : B →+* R) (C₀ * C) (by rw [mul_smul, H.choose, h₀]) ≫ κ := by
  simpa only [AlgHom.id_comp, AlgHom.id_toRingHom, VariableChange.map_id] using
    H.smul_projModelHom D ht hκ (.id A R) (C₀ := C₀) (V := V) (by rwa [AlgHom.id_comp])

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
  simp only [Category.assoc, ht, Spec.map_algHom_comp_map_algebraMap_assoc]

private theorem IsTransition.map {x y : B →ₐ[A] R} {C : VariableChange R}
    (H : IsTransition D ht hκ x y C) {R' : Type u} [CommRing R'] [Algebra A R'] (ψ : R →ₐ[A] R') :
    IsTransition D ht hκ (ψ.comp x) (ψ.comp y) (C.map (ψ : R →+* R')) :=
  ⟨map_smul_map_of_comp_eq H.choose (AlgHom.comp_toRingHom ψ y).symm
    (AlgHom.comp_toRingHom ψ x).symm, by
      simpa only [one_mul] using H.smul_projModelHom D ht hκ ψ (one_smul _ _)⟩

-- The action of `y` on the fibre over `x` is a pointed isomorphism, hence a change of variables.
private theorem exists_isTransition {z : S' ⟶ X.left} (hκz : W.projModelZero ≫ κ = t ≫ z)
    (hz : z ≫ X.hom = 𝟙 S')
    (hDz : ∀ {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p),
      D.smul s (s' ≫ z) (by rw [Category.assoc, reassoc_of% hz, h]) = s ≫ z)
    (x y : B →ₐ[A] R) : ∃ C, IsTransition D ht hκ x y C := by
  -- the action of `y` transports the fibre over `x` to the fibre over `y`
  have hG := D.isPullback_smul (s' := Spec.map (CommRingCat.ofHom (y : B →+* R)) ≫ t)
    ((isPullback_projModelHom (x : B →+* R) 1 (one_smul _ (W.map (x : B →+* R)))).paste_horiz hκ)
    (by simp only [Category.assoc, ht, Spec.map_algHom_comp_map_algebraMap_assoc])
  let G : (W.map (x : B →+* R)).projModel ⟶ X.left :=
    D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom (y : B →+* R)) ≫ t)
      (projModelHom (x : B →+* R) 1 (one_smul _ _) ≫ κ) (point_comp_eq ht hκ x y (one_smul _ _))
  let g' := hκ.lift G (projModelOver _ ≫ Spec.map (CommRingCat.ofHom (y : B →+* R)))
    (by rw [hG.w, Category.assoc])
  have hg' : g' ≫ κ = G := hκ.lift_fst _ _ _
  have hgpb : IsPullback g' (projModelOver _) W.projModelOver
      (Spec.map (CommRingCat.ofHom (y : B →+* R))) :=
    .of_right (by rw [hg']; exact hG) (hκ.lift_snd _ _ _) hκ
  obtain ⟨C, ⟨h, hC⟩, -⟩ := existsUnique_eq_projModelHom hgpb (hκ.hom_ext (by
      rw [Category.assoc, hg', D.comp_smul]
      refine (D.smul_congr ?_ ?_ _).trans ((hDz (Spec.map (CommRingCat.ofHom (y : B →+* R)) ≫ t)
        (Spec.map (CommRingCat.ofHom (x : B →+* R)) ≫ t)
        (by simp only [Category.assoc, ht, Spec.map_algHom_comp_map_algebraMap_assoc])).trans ?_)
      · rw [projModelZero_projModelOver_assoc]
      · rw [projModelZero_projModelHom_assoc, hκz, Category.assoc]
      · rw [Category.assoc, Category.assoc, hκz]) (by
      simp only [Category.assoc, hgpb.w, projModelZero_projModelOver_assoc,
        projModelZero_projModelOver, Category.comp_id]))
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
    let ψ : B ⊗[A] B →ₐ[A] R := productMap x y
    have hx : ψ.comp includeLeft = x := productMap_left _ _
    have hy : ψ.comp includeRight = y := productMap_right _ _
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
  (h₀ : C₀ • W.map (j : B →+* B') = W₀.map (algebraMap A' B'))

-- The local model `projModel W₀`, extended to `B'`, maps to `X` by the change of variables `C₀`.
private noncomputable def modelMap : (W₀.map (algebraMap A' B')).projModel ⟶ X.left :=
  projModelHom (j : B →+* B') C₀ h₀ ≫ κ

omit [Algebra A A'] [IsScalarTower A A' B'] in
include hκ in
private theorem isPullback_modelMap : IsPullback (modelMap (κ := κ) j h₀) (projModelOver _) X.hom
    (Spec.map (CommRingCat.ofHom (j : B →+* B')) ≫ t) :=
  (isPullback_projModelHom _ _ _).paste_horiz hκ

section

variable {R : Type u} [CommRing R] [Algebra A' R] [Algebra A R] [IsScalarTower A A' R]

private theorem projModelHom_modelMap (x : B' →ₐ[A'] R) :
    projModelHom (x : B' →+* R) 1 (one_smul_map_map (W := W₀) x.comp_algebraMap) ≫
        modelMap (κ := κ) j h₀ =
      projModelHom ((x.restrictScalars A).comp j : B →+* R) (C₀.map (x : B' →+* R))
        (map_smul_map_of_comp_eq h₀ (by rw [AlgHom.comp_toRingHom, AlgHom.coe_restrictScalars])
          x.comp_algebraMap) ≫ κ := by
  rw [modelMap, projModelHom_comp_assoc]
  exact congrArg (· ≫ κ) (projModelHom_congr
    (by rw [AlgHom.comp_toRingHom, AlgHom.coe_restrictScalars]) (one_mul _) _)

end

-- The map to `X` from the extension of the local model to `B'` is equivariant.
private theorem smul_modelMap {C : VariableChange (B ⊗[A] B)}
    (hC : ∀ {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R),
      IsTransition D ht hκ x y (C.evalPair x y))
    (hC₀ : ∀ {R : Type u} [CommRing R] [Algebra A R] [Algebra A' R] [IsScalarTower A A' R]
      (x y : B' →ₐ[A'] R), C₀.map (x : B' →+* R) *
        C.evalPair ((x.restrictScalars A).comp j) ((y.restrictScalars A).comp j) =
          C₀.map (y : B' →+* R))
    {Z : Scheme.{u}} {a b : Z ⟶ (W₀.map (algebraMap A' B')).projModel}
    (h : a ≫ W₀.projModelBaseChange _ = b ≫ W₀.projModelBaseChange _)
    (h' : (b ≫ projModelOver _ ≫ Spec.map (CommRingCat.ofHom (j : B →+* B')) ≫ t) ≫ p =
      (a ≫ modelMap (κ := κ) j h₀) ≫ X.hom ≫ p) :
    D.smul (b ≫ projModelOver _ ≫ Spec.map (CommRingCat.ofHom (j : B →+* B')) ≫ t)
      (a ≫ modelMap (κ := κ) j h₀) h' =
        b ≫ modelMap (κ := κ) j h₀ := by
  -- it suffices to treat the two coordinate points of `B'` in `B' ⊗ B'`
  let x : B' →ₐ[A'] B' ⊗[A'] B' := _root_.Algebra.TensorProduct.includeLeft
  let y : B' →ₐ[A'] B' ⊗[A'] B' := _root_.Algebra.TensorProduct.includeRight
  obtain ⟨c, ha, hb⟩ := (W₀.isKernelPair_projModelBaseChange x.comp_algebraMap y.comp_algebraMap
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct A' B' B'))).exists_lift a b h
  have hT := hC ((x.restrictScalars A).comp j) ((y.restrictScalars A).comp j)
  have hx := map_smul_map_of_comp_eq h₀ (ψ := (x : B' →+* B' ⊗[A'] B'))
    (χ := ((x.restrictScalars A).comp j : B →+* B' ⊗[A'] B'))
    (by rw [AlgHom.comp_toRingHom, AlgHom.coe_restrictScalars]) x.comp_algebraMap
  have hs := hT.smul_eq D ht hκ hx
  calc
    _ = c ≫ D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom
          ((y.restrictScalars A).comp j : B →+* B' ⊗[A'] B')) ≫ t) _
          (point_comp_eq ht hκ _ _ hx) := by
      rw [D.comp_smul]
      refine D.smul_congr ?_ (by rw [← projModelHom_modelMap j h₀ x, reassoc_of% ha]) _
      rw [← hb, Category.assoc, projModelHom_projModelOver_assoc, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp, AlgHom.comp_toRingHom, AlgHom.coe_restrictScalars]
    _ = _ := by
      rw [hs, projModelHom_congr rfl (hC₀ x y), ← projModelHom_modelMap j h₀ y,
        reassoc_of% hb]

-- The local model `projModel W₀` presents `D` over `Spec A'`.
private theorem exists_hom_projModel [Module.FaithfullyFlat A' B'] {g' : Spec (.of A') ⟶ S}
    (ht' : (Spec.map (CommRingCat.ofHom (j : B →+* B')) ≫ t) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap A' B')) ≫ g')
    (h₀ : C₀ • W.map (j : B →+* B') = W₀.map (algebraMap A' B'))
    {C : VariableChange (B ⊗[A] B)}
    (hC : ∀ {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R),
      IsTransition D ht hκ x y (C.evalPair x y))
    (hC₀ : ∀ {R : Type u} [CommRing R] [Algebra A R] [Algebra A' R] [IsScalarTower A A' R]
      (x y : B' →ₐ[A'] R), C₀.map (x : B' →+* R) *
        C.evalPair ((x.restrictScalars A).comp j) ((y.restrictScalars A).comp j) =
          C₀.map (y : B' →+* R))
    {z : S' ⟶ X.left} (hκz : W.projModelZero ≫ κ = t ≫ z) (hz : z ≫ X.hom = 𝟙 S')
    (hDz : ∀ {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p),
      D.smul s (s' ≫ z) (by rw [Category.assoc, reassoc_of% hz, h]) = s ≫ z) :
    ∃ f : Hom (baseChange p (Over.mk (W₀.projModelOver ≫ g'))) D,
      IsPullback f.hom.left (pullback.lift (pullback.fst (W₀.projModelOver ≫ g') p ≫
        W₀.projModelOver) (pullback.snd _ _) (by simp [pullback.condition])) X.hom
          (pullback.snd g' p) ∧
      pullback.lift (pullback.fst g' p ≫ W₀.projModelZero) (pullback.snd _ _)
        (by simp [pullback.condition]) ≫ f.hom.left = pullback.snd _ _ ≫ z := by
  have hb := W₀.isPullback_projModelBaseChange (algebraMap A' B')
  have hk := isPullback_modelMap hκ j h₀
  have hi : IsFpqcCover (Spec.algebraMap A' B') := inferInstance
  have : IsFpqcCover (W₀.projModelBaseChange (algebraMap A' B')) :=
    MorphismProperty.of_isPullback hb.flip hi
  obtain ⟨f, hf⟩ := exists_hom_of_cover D (P := Over.mk (W₀.projModelOver ≫ g'))
    (b := W₀.projModelBaseChange (algebraMap A' B')) (k := modelMap (κ := κ) j h₀)
    (by simp only [hk.w_assoc, ht', ← hb.w_assoc, Over.mk_hom])
    fun h ↦ (D.smul_congr (by rw [hk.w]) rfl _).trans (smul_modelMap D ht hκ j h₀ hC hC₀ h _)
  simp only [hk.w] at hf
  refine ⟨f, f.isPullback_of_cover ht' hb (by rw [hf]; exact hk), ?_⟩
  -- on a cover, a point `(x, s)` of the source lies over a point `v` of `Spec B'`
  let c := pullback.fst (pullback.fst g' p) (Spec.map (CommRingCat.ofHom (algebraMap A' B')))
  let v := pullback.snd (pullback.fst g' p) (Spec.map (CommRingCat.ofHom (algebraMap A' B')))
  have hc : c ≫ pullback.fst g' p = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A' B')) :=
    pullback.condition
  have hs : (c ≫ pullback.snd g' p) ≫ p =
      (v ≫ Spec.map (CommRingCat.ofHom (j : B →+* B')) ≫ t) ≫ p := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% hc, Category.assoc, ht']
  have hv : (v ≫ projModelZero _) ≫ modelMap (κ := κ) j h₀ =
      (v ≫ Spec.map (CommRingCat.ofHom (j : B →+* B')) ≫ t) ≫ z := by
    simp only [modelMap, Category.assoc, projModelZero_projModelHom_assoc, hκz]
  have h := f.lift_comp_hom_left (x := c ≫ pullback.fst g' p ≫ W₀.projModelZero)
    (s := c ≫ pullback.snd g' p) (by simp [pullback.condition])
    (by simp [projModelZero_projModelBaseChange, reassoc_of% hc])
    ((Category.assoc _ _ _).trans ((congrArg _ hf).trans hv))
  rw [← cancel_epi c, ← Category.assoc c (pullback.snd g' p), ← hDz _ _ hs]
  refine Eq.trans ?_ h
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

end Model

open _root_.Algebra.TensorProduct in
-- If `X` has an elliptic Weierstrass equation over a scheme `Spec B` over `S'`, for a faithfully
-- flat `A`-algebra `B`, compatible with the descent datum on the zero section, then the descent
-- datum is that of an elliptic Weierstrass curve over a principal open of `Spec A`, defined by an
-- element outside any given proper ideal of `A`.
private theorem exists_notMem_and_hom_projModel {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'}
    (D : DescentDatum p X) {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] {g : Spec (.of A) ⟶ S} {t : Spec (.of B) ⟶ S'}
    (ht : t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g)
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
  obtain ⟨φ, hφ, hφz⟩ := exists_hom_projModel D ht hκ
    (includeRight : B →ₐ[A] Localization.Away f ⊗[A] B)
    (g' := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) ≫ g)
    (by rw [Category.assoc, ht, Spec.map_algHom_comp_map_algebraMap_assoc,
      Spec.algebraMap_comp_algebraMap_assoc]) h₀ hCD hC₀ hκz hz hDz
  have : (W₀.map (algebraMap _ (Localization.Away f ⊗[A] B))).IsElliptic :=
    h₀ ▸ (isElliptic_smul_iff _ _).mpr inferInstance
  exact ⟨f, hf, W₀, _, φ, rfl, (isElliptic_map_iff (algebraMap _ _)).mp this, hφ, hφz⟩

/-! ### Descent of elliptic curves -/

section Main

variable {S S' : Scheme.{u}} {p : S' ⟶ S} [IsFpqcCover p]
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
  obtain ⟨V, hV, hsV, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  let g : Spec (.of Γ(S, V)) ⟶ S := hV.fromSpec
  have : IsOpenImmersion g := hV.isOpenImmersion_fromSpec
  obtain ⟨x, hx⟩ : s ∈ Set.range g := by
    rw [hV.range_fromSpec]
    exact hsV
  -- a quasi-compact open `U` of the preimage of `V` still covers `V`, and there is a global
  -- Weierstrass equation over an affine Zariski cover `q` of `U`
  obtain ⟨U, _, _, _⟩ := IsFpqcCover.exists_opens_quasiCompact (pullback.fst g p)
  have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace (U.ι ≫ pullback.fst g p)
  obtain ⟨B, _, q, W, κ, _, _, _, hκ, hκz⟩ :=
    (E.baseChange (U.ι ≫ pullback.snd g p)).exists_isPullback_projModel
  have : Flat q := by
    let P : MorphismProperty Scheme.{u} := @Flat
    have : P.IsMultiplicative := inferInstanceAs (MorphismProperty.IsMultiplicative @Flat)
    have : IsZariskiLocalAtSource P :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
    exact IsLocalIso.le_of_isZariskiLocalAtSource P _ _ q inferInstance
  let := (Spec.preimage (q ≫ U.ι ≫ pullback.fst g p)).hom.toAlgebra
  have hqg : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) B)) = q ≫ U.ι ≫ pullback.fst g p :=
    Spec.map_preimage _
  have ht : (q ≫ U.ι ≫ pullback.snd g p) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) B)) ≫ g := by
    simp only [hqg, Category.assoc, pullback.condition]
  have : Module.FaithfullyFlat Γ(S, V) B := by
    have h : Flat (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) B))) ∧
        Surjective (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) B))) := by
      rw [hqg]
      exact ⟨inferInstance, inferInstance⟩
    exact RingHom.faithfullyFlat_algebraMap_iff.mp ((flat_and_surjective_SpecMap_iff _).mp h)
  obtain ⟨f, hf, W₀, g', φ, rfl, h⟩ := exists_notMem_and_hom_projModel D ht
    (hκ.paste_horiz (E.isPullback_baseChange (U.ι ≫ pullback.snd g p)))
    (z := E.zero) (by rw [reassoc_of% hκz]; simp) E.zero_comp hD x.isPrime.ne_top
  refine ⟨Localization.Away f, inferInstance, _, W₀, φ, inferInstance, ?_, h⟩
  obtain ⟨y, hy⟩ : x ∈ (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(S, V) (Localization.Away f)))).opensRange := by
    rw [Scheme.Hom.opensRange_localizationAway (R := .of Γ(S, V))]
    exact (PrimeSpectrum.mem_basicOpen _ _).mpr hf
  exact ⟨y, by rw [Scheme.Hom.comp_apply, hy, hx]⟩

-- The descent datum is effective: the local models present it on a cover by stable opens.
private theorem exists_hom_isIso
    (hD : ∀ {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p),
      D.smul s (s' ≫ E.zero) (by simp [h]) = s ≫ E.zero) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ S) (f : Hom (baseChange p (Over.mk π)) D), IsIso f.hom := by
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
  obtain ⟨Y, f, hf⟩ := exists_baseChange_hom_isIso_of_iSup_eq_top _ hU
    (fun s ↦ (φ s).isStable_opensRange)
    fun s ↦ ⟨_, _, (φ s).isIso_codRestrict_hom (φ s).isStable_opensRange rfl⟩
  obtain ⟨Y, π, rfl⟩ := Over.mk_surjective Y
  exact ⟨Y, π, f, hf⟩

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
  have hf := f.isPullback_hom
  have hinv : (inv f.hom).left = inv f.hom.left := by
    simpa only [Over.forget_map] using (Over.forget S').map_inv f.hom
  rw [← hinv] at hf
  have hb : IsPullback (pullback.fst (W₀.projModelOver ≫ g') p) (pullback.lift
      (pullback.fst _ _ ≫ W₀.projModelOver) (pullback.snd _ _) (by simp [pullback.condition]))
        W₀.projModelOver (pullback.fst g' p) :=
    (IsPullback.pullbackLift_fst_comp W₀.projModelOver g' p).flip
  refine ⟨k.left, .of_left_of_reflectsIsomorphisms (h₂₁ := pullback.fst g' p) ?_ hb (Over.w k), ?_⟩
  · rw [hk, pullback.condition (f := g') (g := p)]
    exact hφ.paste_horiz hf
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
    chart s := .ofIsPullback (g' s) (W₀ s) (k s) (hk s) (hkz s)
    covers s := ⟨s, by rw [PointedWeierstrassChart.ofIsPullback_baseMap]; exact hs s⟩ }⟩

end Main

end TauCeti.DescentDatum

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

open DescentDatum

variable {S S' : Scheme.{u}} {p : S' ⟶ S}

/-- **Effective descent of elliptic curves.** Let `p : S' ⟶ S` be an fpqc cover, for instance a
surjective flat morphism which is quasi-compact or locally of finite presentation, let `E` be an
elliptic curve over `S'`, and let `D` be a descent datum on `E` relative to `p` which preserves the
zero section: a point `s` of `S'` moves the zero of the fibre over `s'` to the zero of the fibre
over `s`. Then `D` is effective: there are an elliptic curve `E₀` over `S` and an isomorphism `f`
from the canonical descent datum on `E₀ ×_S S'` to `D`, which carries the zero section to the zero
section. -/
theorem exists_baseChange_hom_isIso [IsFpqcCover p] (E : EllipticCurveGeom S')
    (D : DescentDatum p (Over.mk E.structureMap))
    (hD : D.smul (pullback.fst p p) (pullback.snd p p ≫ E.zero) (by simp [pullback.condition]) =
      pullback.fst p p ≫ E.zero) :
    ∃ (E₀ : EllipticCurveGeom S) (f : Hom (baseChange p (Over.mk E₀.structureMap)) D),
      IsIso f.hom ∧
        pullbackSection E₀.structureMap p (p ≫ E₀.zero) (by simp) ≫ f.hom.left = E.zero := by
  have hD' {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p) :
      D.smul s (s' ≫ E.zero) (by simp [h]) = s ≫ E.zero := by
    have := pullback.lift s s' h ≫= hD
    rw [D.comp_smul, pullback.lift_fst_assoc] at this
    exact (D.smul_congr (by simp) (by simp) _).trans this
  obtain ⟨Y, π, f, hf⟩ := exists_hom_isIso D hD'
  have hfz : (E.zero ≫ (inv f.hom).left) ≫ pullback.snd π p = 𝟙 S' := by
    have h : (inv f.hom).left ≫ pullback.snd π p = E.structureMap := by
      simpa only [Over.pullback_obj_hom, Over.mk_hom] using Over.w (inv f.hom)
    rw [Category.assoc, h, E.zero_comp]
  have hs : pullback.fst p p ≫ (E.zero ≫ (inv f.hom).left) ≫ pullback.fst π p =
      pullback.snd p p ≫ (E.zero ≫ (inv f.hom).left) ≫ pullback.fst π p := by
    have h := f.inv.smul_comp (s := pullback.fst p p) (e := pullback.snd p p ≫ E.zero)
      (by simp [pullback.condition]) =≫ pullback.fst (Over.mk π).hom p
    rw [hD, baseChange_smul_fst] at h
    simpa using h
  let zero : S ⟶ Y := descendSection p π (E.zero ≫ (inv f.hom).left) hs
  have hzero : p ≫ zero = E.zero ≫ (inv f.hom).left ≫ pullback.fst π p :=
    (comp_descendSection _ _ _ _).trans (Category.assoc _ _ _)
  refine ⟨⟨Y, π, zero, nonempty_atlas D hD' f hzero⟩, f, hf, ?_⟩
  have h : pullbackSection π p (p ≫ zero) (by
      rw [Category.assoc, descendSection_comp p π _ hfz, Category.comp_id]) =
        E.zero ≫ (inv f.hom).left :=
    pullbackSection_descendSection p π _ hfz hs
  refine (congrArg (· ≫ f.hom.left) h).trans ?_
  rw [Category.assoc, ← Hom.inv_hom, Hom.inv_hom_left_comp_hom_left]
  simp only [Over.mk_left, Category.comp_id]

/-- **Uniqueness of the descended elliptic curve.** Let `E₀` and `E₁` be elliptic curves over `S`
whose canonical descent data are identified with the same descent datum `D`, by `f₀` and `f₁`, and
suppose that both identifications carry the zero section to the same section `z`. Then the unique
isomorphism `E₀ ≅ E₁` compatible with `f₀` and `f₁` (`DescentDatum.Hom.descendIso`) preserves the
zero sections. The base changes `Eᵢ ×_S S' ⟶ Eᵢ` of `p` need only be effective epimorphisms, as they
are if `p` is an fpqc cover. -/
theorem zero_comp_descendIso_hom_left {E₀ E₁ : EllipticCurveGeom S}
    [EffectiveEpi (pullback.fst (Over.mk E₀.structureMap).hom p)]
    [EffectiveEpi (pullback.fst (Over.mk E₁.structureMap).hom p)]
    {X : Over S'} {D : DescentDatum p X} {z : S' ⟶ X.left}
    (f₀ : Hom (baseChange p (Over.mk E₀.structureMap)) D) [IsIso f₀.hom]
    (f₁ : Hom (baseChange p (Over.mk E₁.structureMap)) D) [IsIso f₁.hom]
    (h₀ : pullbackSection E₀.structureMap p (p ≫ E₀.zero) (by simp) ≫ f₀.hom.left = z)
    (h₁ : pullbackSection E₁.structureMap p (p ≫ E₁.zero) (by simp) ≫ f₁.hom.left = z) :
    E₀.zero ≫ (f₀.descendIso f₁).hom.left = E₁.zero :=
  f₀.comp_descendIso_hom_left f₁ E₀.zero_comp E₁.zero_comp (h₀.trans h₁.symm)

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
