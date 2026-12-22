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
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.ReflectsIsomorphisms

/-!
# Effective descent of elliptic curves

Let `p : S' ⟶ S` be a surjective, flat and quasi-compact morphism of schemes. A descent datum
relative to `p` on an elliptic curve `E` over `S'` need only preserve the zero section to be
effective: `E` descends to an elliptic curve over `S`, together with its zero section and its local
Weierstrass equations
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_baseChange_hom_isIso`). The descended curve is
unique up to a unique isomorphism, which preserves the zero sections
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
  between two descended elliptic curves preserves the zero sections.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 4.7.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, II.1.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII.
-/

public section

open CategoryTheory Limits AlgebraicGeometry WeierstrassCurve TensorProduct

universe u

namespace TauCeti.DescentDatum

/-! ### The action of a descent datum on generalized points -/

section Points

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)

-- The action `s · e` of a `Z`-valued point `s` of `S'` on a `Z`-valued point `e` of `X`.
private noncomputable def smul {Z : Scheme.{u}} (s : Z ⟶ S') (e : Z ⟶ X.left)
    (h : s ≫ p = e ≫ X.hom ≫ p) : Z ⟶ X.left :=
  pullback.lift s e h ≫ D.act

variable {Z Z' : Scheme.{u}} {s s' : Z ⟶ S'} {e : Z ⟶ X.left}

@[reassoc]
private theorem smul_hom (h : s ≫ p = e ≫ X.hom ≫ p) : D.smul s e h ≫ X.hom = s := by
  simp [smul]

private theorem smul_congr {e' : Z ⟶ X.left} (hs : s = s') (he : e = e')
    (h : s ≫ p = e ≫ X.hom ≫ p) : D.smul s e h = D.smul s' e' (by rw [← hs, ← he, h]) := by
  subst hs he
  rfl

private theorem comp_smul (f : Z' ⟶ Z) (h : s ≫ p = e ≫ X.hom ≫ p) :
    f ≫ D.smul s e h = D.smul (f ≫ s) (f ≫ e) (by simp only [Category.assoc, h]) := by
  rw [smul, smul, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

private theorem smul_eq_self (h : s = e ≫ X.hom) :
    D.smul s e (by rw [h, Category.assoc]) = e := by
  subst h
  have : pullback.lift (e ≫ X.hom) e (by simp) =
      e ≫ pullback.lift (f := p) (g := X.hom ≫ p) X.hom (𝟙 _) (by simp) := by
    apply pullback.hom_ext <;> simp
  rw [smul, this, Category.assoc, D.lift_act, Category.comp_id]

private theorem smul_smul (h : s ≫ p = e ≫ X.hom ≫ p) (h' : s' ≫ p = e ≫ X.hom ≫ p) :
    D.smul s' (D.smul s e h) (by rw [D.smul_hom_assoc, h, h']) = D.smul s' e h' := by
  have key := pullback.lift (f := p) (g := pullback.fst p (X.hom ≫ p) ≫ p) s'
    (pullback.lift s e h) (by simp [h, h']) ≫= D.act_assoc
  simp only [← Category.assoc] at key
  unfold smul
  convert key using 2 <;> apply pullback.hom_ext <;> simp

end Points

/-! ### Descent of equivariant morphisms from a covering of the source -/

section Cover

variable {S S' T T' P P' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)
  {g : T ⟶ S} {i : T' ⟶ T} {t : T' ⟶ S'} (ht : t ≫ p = i ≫ g)
  {π : P ⟶ T} {b : P' ⟶ P} {π' : P' ⟶ T'} (hb : IsPullback b π' π i)
  {k : P' ⟶ X.left} (hk : k ≫ X.hom = π' ≫ t)

include ht hb hk in
private theorem comp_comp_eq_of_comp_eq {Z : Scheme.{u}} {a₁ a₂ : Z ⟶ P'} (h : a₁ ≫ b = a₂ ≫ b) :
    (a₂ ≫ π' ≫ t) ≫ p = (a₁ ≫ k) ≫ X.hom ≫ p := by
  simp only [Category.assoc, reassoc_of% hk, ht, ← reassoc_of% hb.w, reassoc_of% h]

-- The base change of `P` along `p`, as a scheme over the base change of `T`.
private theorem isPullback_fst_lift : IsPullback (pullback.fst (π ≫ g) p)
    (pullback.lift (pullback.fst _ _ ≫ π) (pullback.snd _ _) (by simp [pullback.condition])) π
    (pullback.fst g p) :=
  .of_bot (v₂₁ := pullback.snd g p) (v₂₂ := g) (h₃₁ := p)
    (by simpa using IsPullback.of_hasPullback (π ≫ g) p) (by simp) (.of_hasPullback g p)

-- The base change to `U` of a morphism from a scheme over `T` to the base change of `T` along `p`.
private theorem isPullback_lift_lift {U U' : Scheme.{u}} {α : U ⟶ T} {i' : U' ⟶ U} {β : U' ⟶ T'}
    (hβ : IsPullback β i' i α) : IsPullback β
      (pullback.lift i' (β ≫ t) (by simp [ht, hβ.w_assoc]) : U' ⟶ pullback (α ≫ g) p)
      (pullback.lift i t ht.symm : T' ⟶ pullback g p)
      (pullback.lift (pullback.fst _ _ ≫ α) (pullback.snd _ _) (by simp [pullback.condition])) :=
  .of_bot (by simpa using hβ) (by ext <;> simp [hβ.w]) isPullback_fst_lift.flip

private theorem isPullback_lift : IsPullback
    (pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc]) : P' ⟶ pullback (π ≫ g) p) π'
    (pullback.lift (pullback.fst _ _ ≫ π) (pullback.snd _ _) (by simp [pullback.condition]))
    (pullback.lift i t ht.symm : T' ⟶ pullback g p) :=
  .of_right (by simpa using hb) (by ext <;> simp [hb.w]) isPullback_fst_lift

-- A morphism `l` over `S'` from the base change of `P` along `p` to `X` is a morphism of descent
-- data if it is so after covering the base change of `P` by `P'`.
private theorem exists_hom_hom_eq
    [Flat (pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc]) : P' ⟶ pullback (π ≫ g) p)]
    [Surjective (pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc]) : P' ⟶ pullback (π ≫ g) p)]
    [LocallyOfFinitePresentation
      (pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc]) : P' ⟶ pullback (π ≫ g) p)]
    (H : ∀ {Z : Scheme.{u}} {a₁ a₂ : Z ⟶ P'} (h : a₁ ≫ b = a₂ ≫ b),
      D.smul (a₂ ≫ π' ≫ t) (a₁ ≫ k) (comp_comp_eq_of_comp_eq ht hb hk h) = a₂ ≫ k)
    (l : (Over.pullback p).obj (Over.mk (π ≫ g)) ⟶ X)
    (hl : pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc]) ≫ l.left = k) :
    ∃ f : Hom (baseChange p (Over.mk (π ≫ g))) D, f.hom = l := by
  let ε : P' ⟶ pullback (π ≫ g) p := pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc])
  have hl : ε ≫ l.left = k := hl
  -- the point `r` of the base change of `P` and its translate `r'`, covered by points of `P'`
  let r : pullback p (((Over.pullback p).obj (Over.mk (π ≫ g))).hom ≫ p) ⟶ pullback (π ≫ g) p :=
    pullback.snd _ _
  let r' : pullback p (((Over.pullback p).obj (Over.mk (π ≫ g))).hom ≫ p) ⟶ pullback (π ≫ g) p :=
    (baseChange p (Over.mk (π ≫ g))).act
  let c := pullback.fst r ε
  let c' := pullback.fst (c ≫ r') ε
  have h₁ : c' ≫ c ≫ r = (c' ≫ pullback.snd r ε) ≫ ε := by
    rw [Category.assoc, pullback.condition]
  have h₂ : c' ≫ c ≫ r' = pullback.snd (c ≫ r') ε ≫ ε := pullback.condition
  have hr : r ≫ pullback.fst _ _ = r' ≫ pullback.fst _ _ :=
    (baseChange_act_fst p (Over.mk (π ≫ g))).symm
  have hr' : r' ≫ pullback.snd _ _ = pullback.fst _ _ :=
    baseChange_act_snd p (Over.mk (π ≫ g))
  have h : (c' ≫ pullback.snd r ε) ≫ b = pullback.snd (c ≫ r') ε ≫ b := by
    have h := (c' ≫ c) ≫= hr
    simp only [Category.assoc] at h
    rw [reassoc_of% h₁, reassoc_of% h₂] at h
    simpa [ε] using h
  have hmap : pullback.map p (((Over.pullback p).obj (Over.mk (π ≫ g))).hom ≫ p) p (X.hom ≫ p)
      (𝟙 S') l.left (𝟙 S) (by simp) (by simp) ≫ D.act =
        D.smul (pullback.fst _ _) (r ≫ l.left) (by
          rw [Category.assoc, Over.w_assoc l]
          exact pullback.condition) := by
    rw [smul]
    congr 1
  refine ⟨⟨l, ?_⟩, rfl⟩
  rw [← cancel_epi c, ← cancel_epi c']
  calc
    _ = D.smul (pullback.snd (c ≫ r') ε ≫ π' ≫ t) ((c' ≫ pullback.snd r ε) ≫ k)
        (comp_comp_eq_of_comp_eq ht hb hk h) := by
      refine (congrArg (c' ≫ c ≫ ·) hmap).trans ?_
      rw [D.comp_smul, D.comp_smul]
      refine D.smul_congr ?_ (by rw [reassoc_of% h₁, hl, Category.assoc]) _
      rw [← hr', reassoc_of% h₂]
      simp [ε]
    _ = _ := by
      rw [H h, ← hl, ← reassoc_of% h₂]

-- A morphism `k` to `X` from the base change `P'` of `P` along `T' ⟶ T`, which is equivariant for
-- pairs of points of `P'` over the same point of `P`, descends to a morphism of descent data from
-- the canonical descent datum of `P` over `S`.
private theorem exists_hom_of_cover
    [Flat (pullback.lift i t ht.symm : T' ⟶ pullback g p)] [Surjective (pullback.lift i t ht.symm)]
    [LocallyOfFinitePresentation (pullback.lift i t ht.symm)]
    (H : ∀ {Z : Scheme.{u}} {a₁ a₂ : Z ⟶ P'} (h : a₁ ≫ b = a₂ ≫ b),
      D.smul (a₂ ≫ π' ≫ t) (a₁ ≫ k) (comp_comp_eq_of_comp_eq ht hb hk h) = a₂ ≫ k) :
    ∃ f : Hom (baseChange p (Over.mk (π ≫ g))) D,
      pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc]) ≫ f.hom.left = k := by
  let ε : P' ⟶ pullback (π ≫ g) p := pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc])
  have hε := isPullback_lift ht hb
  have : Flat ε := MorphismProperty.of_isPullback hε.flip ‹_›
  have : Surjective ε := MorphismProperty.of_isPullback hε.flip ‹_›
  have : LocallyOfFinitePresentation ε := MorphismProperty.of_isPullback hε.flip ‹_›
  -- points of `P'` with the same image under `ε` have the same image in `X`
  have hεk {Z : Scheme.{u}} (a₁ a₂ : Z ⟶ P') (h : a₁ ≫ ε = a₂ ≫ ε) : a₁ ≫ k = a₂ ≫ k := by
    have h₁ : a₁ ≫ b = a₂ ≫ b := by simpa [ε] using h =≫ pullback.fst _ _
    have h₂ : a₁ ≫ π' ≫ t = a₂ ≫ π' ≫ t := by simpa [ε] using h =≫ pullback.snd _ _
    rw [← H h₁]
    exact (D.smul_eq_self (by rw [← h₂, Category.assoc, hk])).symm
  let l : pullback (π ≫ g) p ⟶ X.left := EffectiveEpi.desc ε k hεk
  have hl : ε ≫ l = k := EffectiveEpi.fac ε k hεk
  have hlX : l ≫ X.hom = pullback.snd _ _ := by
    rw [← cancel_epi ε, reassoc_of% hl, hk]
    exact (pullback.lift_snd _ _ _).symm
  obtain ⟨f, hf⟩ := exists_hom_hom_eq D ht hb hk H (Over.homMk l hlX) hl
  exact ⟨f, by rw [hf]; exact hl⟩

end Cover

/-! ### The cocycle of a Weierstrass presentation -/

section Cocycle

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
    rw [← CommRingCat.ofHom_comp]
    exact congrArg _ x.comp_algebraMap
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
  rw [← H'.smul_eq D ht hκ H.choose, ← D.smul_smul (point_comp_eq ht hκ x y (one_smul _ _))]
  exact D.smul_congr rfl H.choose_spec _

private theorem IsTransition.map {x y : B →ₐ[A] R} {C : VariableChange R}
    (H : IsTransition D ht hκ x y C) {R' : Type u} [CommRing R'] [Algebra A R'] (ψ : R →ₐ[A] R') :
    IsTransition D ht hκ (ψ.comp x) (ψ.comp y) (C.map ψ.toRingHom) := by
  obtain ⟨h, hC⟩ := H
  refine ⟨(map_variableChange (W.map y.toRingHom) C ψ.toRingHom).trans
    (congrArg (WeierstrassCurve.map · ψ.toRingHom) h), ?_⟩
  have key {z : B →ₐ[A] R} {V : WeierstrassCurve R} {C₀ : VariableChange R}
      (h : C₀ • W.map z.toRingHom = V) :
      projModelHom ψ.toRingHom 1 (one_smul _ (V.map ψ.toRingHom)) ≫
          projModelHom z.toRingHom C₀ h =
        projModelHom (ψ.comp z).toRingHom (C₀.map ψ.toRingHom)
          ((map_variableChange (W.map z.toRingHom) C₀ ψ.toRingHom).trans
            (congrArg (WeierstrassCurve.map · ψ.toRingHom) h)) := by
    rw [projModelHom_comp]
    congr 1
    exact one_mul _
  calc
    _ = projModelHom ψ.toRingHom 1 (one_smul _ ((W.map x.toRingHom).map ψ.toRingHom)) ≫
        D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t)
          (projModelHom x.toRingHom 1 (one_smul _ _) ≫ κ)
          (point_comp_eq ht hκ x y (one_smul _ _)) := by
      rw [D.comp_smul]
      refine D.smul_congr ?_ ?_ _
      · rw [projModelHom_projModelOver_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
        rfl
      · rw [reassoc_of% key]
        congr 2
        exact (VariableChange.map_one _).symm
    _ = _ := (congrArg (_ ≫ ·) hC).trans (by rw [reassoc_of% key]; rfl)

-- The action of `y` on the fibre over `x` is a pointed isomorphism, hence a change of variables.
private theorem exists_isTransition {z : S' ⟶ X.left} (hκz : W.projModelZero ≫ κ = t ≫ z)
    (hz : z ≫ X.hom = 𝟙 S')
    (hDz : ∀ {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p),
      D.smul s (s' ≫ z) (by rw [Category.assoc, reassoc_of% hz, h]) = s ≫ z)
    (x y : B →ₐ[A] R) : ∃ C, IsTransition D ht hκ x y C := by
  let k (x : B →ₐ[A] R) : (W.map x.toRingHom).projModel ⟶ X.left :=
    projModelHom x.toRingHom 1 (one_smul _ _) ≫ κ
  have hk (x : B →ₐ[A] R) : IsPullback (k x) (projModelOver _) X.hom
      (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ t) :=
    (isPullback_projModelHom _ _ _).paste_horiz hκ
  let G (x y : B →ₐ[A] R) : (W.map x.toRingHom).projModel ⟶ X.left :=
    D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t) (k x)
      (point_comp_eq ht hκ x y (one_smul _ _))
  have hG (x y : B →ₐ[A] R) : G x y ≫ X.hom =
      projModelOver _ ≫ Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t := D.smul_hom _
  -- the action of `y` lifts to a morphism `e x y` between the fibres, with inverse `e y x`
  let e (x y : B →ₐ[A] R) : (W.map x.toRingHom).projModel ⟶ (W.map y.toRingHom).projModel :=
    (hk y).lift (G x y) (projModelOver _) (hG x y)
  have he₁ (x y : B →ₐ[A] R) : e x y ≫ k y = G x y := (hk y).lift_fst _ _ _
  have he₂ (x y : B →ₐ[A] R) : e x y ≫ projModelOver _ = projModelOver _ :=
    (hk y).lift_snd _ _ _
  have hinv (x y : B →ₐ[A] R) : e x y ≫ e y x = 𝟙 _ := by
    refine (hk x).hom_ext ?_ (by rw [Category.assoc, he₂, he₂, Category.id_comp])
    rw [Category.assoc, he₁, Category.id_comp]
    have hx : projModelOver _ ≫ Spec.map (CommRingCat.ofHom x.toRingHom) ≫ t = k x ≫ X.hom :=
      (hk x).w.symm
    calc
      _ = D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom x.toRingHom) ≫ t) (G x y) _ := by
        rw [D.comp_smul]
        exact D.smul_congr (by rw [reassoc_of% he₂]) (he₁ x y) _
      _ = _ := D.smul_smul _ (by rw [hx, Category.assoc])
      _ = _ := D.smul_eq_self hx
  have hGpb : IsPullback (G x y) (projModelOver _) X.hom
      (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ t) :=
    (hk y).of_iso ⟨e y x, e x y, hinv y x, hinv x y⟩ (.refl _) (.refl _) (.refl _)
      ((Category.comp_id _).trans (by rw [← he₁, reassoc_of% hinv]))
      ((Category.comp_id _).trans (he₂ y x).symm) (by simp) (by simp)
  let g' := hκ.lift (G x y) (projModelOver _ ≫ Spec.map (CommRingCat.ofHom y.toRingHom))
    (by rw [hG, Category.assoc])
  have hg' : g' ≫ κ = G x y := hκ.lift_fst _ _ _
  have hgpb : IsPullback g' (projModelOver _) W.projModelOver
      (Spec.map (CommRingCat.ofHom y.toRingHom)) :=
    .of_right (by rwa [hg']) (hκ.lift_snd _ _ _) hκ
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
    have hx : ψ.comp includeLeft = x := by ext; simp [ψ]
    have hy : ψ.comp includeRight = y := by ext; simp [ψ]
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
    ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq A A' B']
  exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ) ≫ g) j.comp_algebraMap

-- The local model `projModel W₀`, extended to `B'`, maps to `X` by the change of variables `C₀`.
private noncomputable def modelMap : (W₀.map (algebraMap A' B')).projModel ⟶ X.left :=
  projModelHom j.toRingHom C₀ h₀ ≫ κ

omit [Algebra A A'] [IsScalarTower A A' B'] in
include hκ in
private theorem isPullback_modelMap : IsPullback (modelMap (κ := κ) j h₀) (projModelOver _) X.hom
    (Spec.map (CommRingCat.ofHom j.toRingHom) ≫ t) :=
  (isPullback_projModelHom _ _ _).paste_horiz hκ

include ht hκ in
private theorem comp_modelMap_eq {Z : Scheme.{u}}
    {a b : Z ⟶ (W₀.map (algebraMap A' B')).projModel}
    (h : a ≫ W₀.projModelBaseChange _ = b ≫ W₀.projModelBaseChange _) :
    (b ≫ projModelOver _ ≫ Spec.map (CommRingCat.ofHom j.toRingHom) ≫ t) ≫ p =
      (a ≫ modelMap (κ := κ) j h₀) ≫ X.hom ≫ p := by
  have h' := congrArg (· ≫ W₀.projModelOver ≫ Spec.map (CommRingCat.ofHom (algebraMap A A')) ≫ g) h
  simp only [Category.assoc, projModelBaseChange_projModelOver_assoc] at h'
  have hp := specMap_comp_eq_algebraMap (A' := A') ht j
  rw [Category.assoc] at hp
  simp only [Category.assoc, reassoc_of% (isPullback_modelMap hκ j h₀).w, hp, h']

section

variable {R : Type u} [CommRing R] [Algebra A' R]

private theorem one_smul_map_map (x : B' →ₐ[A'] R) : (1 : VariableChange R) •
    (W₀.map (algebraMap A' B')).map x.toRingHom = W₀.map (algebraMap A' R) := by
  rw [one_smul, WeierstrassCurve.map_map]
  exact congrArg _ x.comp_algebraMap

private theorem projModelHom_projModelBaseChange (x : B' →ₐ[A'] R) :
    projModelHom x.toRingHom 1 (one_smul_map_map (W₀ := W₀) x) ≫
      W₀.projModelBaseChange (algebraMap A' B') = W₀.projModelBaseChange (algebraMap A' R) := by
  rw [← projModelHom_one, ← projModelHom_one, projModelHom_comp]
  exact projModelHom_congr x.comp_algebraMap (by rw [VariableChange.map_one, one_mul]) _

variable [Algebra A R] [IsScalarTower A A' R]

include h₀ in
private theorem smul_map_comp (x : B' →ₐ[A'] R) :
    C₀.map x.toRingHom • W.map ((x.restrictScalars A).comp j).toRingHom =
      W₀.map (algebraMap A' R) := by
  rw [← one_smul_map_map x, ← h₀, one_smul, ← map_variableChange, WeierstrassCurve.map_map]
  rfl

private theorem projModelHom_modelMap (x : B' →ₐ[A'] R) :
    projModelHom x.toRingHom 1 (one_smul_map_map (W₀ := W₀) x) ≫ modelMap (κ := κ) j h₀ =
      projModelHom ((x.restrictScalars A).comp j).toRingHom (C₀.map x.toRingHom)
        (smul_map_comp j h₀ x) ≫ κ := by
  rw [modelMap, projModelHom_comp_assoc]
  exact congrArg (· ≫ κ) (projModelHom_congr rfl (one_mul _) _)

end

-- The map to `X` from the extension of the local model to `B'` is equivariant.
private theorem smul_modelMap {C : VariableChange (B ⊗[A] B)}
    (hC : ∀ {R : Type u} [CommRing R] [Algebra A R] (x y : B →ₐ[A] R),
      IsTransition D ht hκ x y (C.evalPair x y))
    (hC₀ : ∀ {R : Type u} [CommRing R] [Algebra A R] [Algebra A' R] [IsScalarTower A A' R]
      (x y : B' →ₐ[A'] R), C₀.map x.toRingHom *
        C.evalPair ((x.restrictScalars A).comp j) ((y.restrictScalars A).comp j) =
          C₀.map y.toRingHom)
    {Z : Scheme.{u}} {a b : Z ⟶ (W₀.map (algebraMap A' B')).projModel}
    (h : a ≫ W₀.projModelBaseChange _ = b ≫ W₀.projModelBaseChange _) :
    D.smul (b ≫ projModelOver _ ≫ Spec.map (CommRingCat.ofHom j.toRingHom) ≫ t)
      (a ≫ modelMap (κ := κ) j h₀) (comp_modelMap_eq ht hκ j h₀ h) =
        b ≫ modelMap (κ := κ) j h₀ := by
  -- it suffices to treat the two coordinate points of `B'` in `R = B' ⊗ B'`
  let R := B' ⊗[A'] B'
  let x : B' →ₐ[A'] R := _root_.Algebra.TensorProduct.includeLeft
  let y : B' →ₐ[A'] R := _root_.Algebra.TensorProduct.includeRight
  have hR : IsPullback (Spec.map (CommRingCat.ofHom x.toRingHom))
      (Spec.map (CommRingCat.ofHom y.toRingHom)) (Spec.map (CommRingCat.ofHom (algebraMap A' B')))
      (Spec.map (CommRingCat.ofHom (algebraMap A' B'))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A' B' B')
  have h' := congrArg (· ≫ W₀.projModelOver) h
  simp only [Category.assoc, projModelBaseChange_projModelOver] at h'
  let r : Z ⟶ Spec (.of R) := hR.lift (a ≫ projModelOver _) (b ≫ projModelOver _)
    (by simpa only [Category.assoc] using h')
  have hrx : r ≫ Spec.map (CommRingCat.ofHom x.toRingHom) = a ≫ projModelOver _ :=
    hR.lift_fst _ _ _
  have hry : r ≫ Spec.map (CommRingCat.ofHom y.toRingHom) = b ≫ projModelOver _ :=
    hR.lift_snd _ _ _
  have hx : Spec.map (CommRingCat.ofHom (algebraMap A' R)) =
      Spec.map (CommRingCat.ofHom x.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A' B')) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) x.comp_algebraMap.symm
  have hW := W₀.isPullback_projModelBaseChange (algebraMap A' R)
  let c : Z ⟶ (W₀.map (algebraMap A' R)).projModel :=
    hW.lift (a ≫ W₀.projModelBaseChange _) r (by
      rw [hx, reassoc_of% hrx, Category.assoc, projModelBaseChange_projModelOver])
  have hc₁ : c ≫ W₀.projModelBaseChange _ = a ≫ W₀.projModelBaseChange _ := hW.lift_fst _ _ _
  have hc₂ : c ≫ projModelOver _ = r := hW.lift_snd _ _ _
  have ha : c ≫ projModelHom x.toRingHom 1 (one_smul_map_map (W₀ := W₀) x) = a :=
    (W₀.isPullback_projModelBaseChange _).hom_ext
      (by rw [Category.assoc, projModelHom_projModelBaseChange, hc₁])
      (by rw [Category.assoc, projModelHom_projModelOver, reassoc_of% hc₂, hrx])
  have hb : c ≫ projModelHom y.toRingHom 1 (one_smul_map_map (W₀ := W₀) y) = b :=
    (W₀.isPullback_projModelBaseChange _).hom_ext
      (by rw [Category.assoc, projModelHom_projModelBaseChange, hc₁, h])
      (by rw [Category.assoc, projModelHom_projModelOver, reassoc_of% hc₂, hry])
  have hT := hC ((x.restrictScalars A).comp j) ((y.restrictScalars A).comp j)
  have hs := hT.smul_eq D ht hκ (smul_map_comp j h₀ x)
  calc
    _ = c ≫ D.smul (projModelOver _ ≫ Spec.map (CommRingCat.ofHom
          ((y.restrictScalars A).comp j).toRingHom) ≫ t) _
          (point_comp_eq ht hκ _ _ (smul_map_comp j h₀ x)) := by
      rw [D.comp_smul]
      refine D.smul_congr ?_ (by rw [← projModelHom_modelMap j h₀ x, reassoc_of% ha]) _
      rw [← hb, Category.assoc, projModelHom_projModelOver_assoc, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp]
      rfl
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
    (v₁₁ := projModelOver _) ?_ (isPullback_lift ht' hb) ?_, ?_⟩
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
  have hq := isPullback_lift_lift ht (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct A (Localization.Away f) B)).flip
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
  refine ⟨k.left, .of_left_of_reflectsIsomorphisms (h₂₁ := pullback.fst g' p) ?_ isPullback_fst_lift
    (Over.w k), ?_⟩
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

variable {S S' : Scheme.{u}} {p : S' ⟶ S} [Surjective p] [Flat p] [QuasiCompact p]

/-- **Effective descent of elliptic curves.** Let `p : S' ⟶ S` be surjective, flat and
quasi-compact, let `E` be an elliptic curve over `S'`, and let `D` be a descent datum on `E`
relative to `p` which preserves the zero section: a point `s` of `S'` moves the zero of the fibre
over `s'` to the zero of the fibre over `s`. Then `D` is effective: there are an elliptic curve `E₀`
over `S` and an isomorphism `f` from the canonical descent datum on `E₀ ×_S S'` to `D`, which
carries the zero section to the zero section. -/
theorem exists_baseChange_hom_isIso (E : EllipticCurveGeom S')
    (D : DescentDatum p (Over.mk E.structureMap))
    (hD : pullback.lift (pullback.fst p p) (pullback.snd p p ≫ E.zero)
      (by simp [pullback.condition]) ≫ D.act = pullback.fst p p ≫ E.zero) :
    ∃ (E₀ : EllipticCurveGeom S) (f : Hom (baseChange p (Over.mk E₀.structureMap)) D),
      IsIso f.hom ∧ pullback.lift (p ≫ E₀.zero) (𝟙 S') (by simp) ≫ f.hom.left = E.zero := by
  have hD' {Z : Scheme.{u}} (s s' : Z ⟶ S') (h : s ≫ p = s' ≫ p) :
      D.smul s (s' ≫ E.zero) (by simp [h]) = s ≫ E.zero := by
    have := pullback.lift s s' h ≫= hD
    rw [pullback.lift_fst_assoc, ← Category.assoc] at this
    rw [← this, smul]
    congr 1
    apply pullback.hom_ext <;> simp
  obtain ⟨Y, f, hf⟩ := exists_hom_isIso D hD'
  have hfz : (E.zero ≫ (inv f.hom).left) ≫ pullback.snd Y.hom p = 𝟙 S' := by
    rw [Category.assoc]
    exact (congrArg (E.zero ≫ ·) (Over.w (inv f.hom))).trans E.zero_comp
  let zero : S ⟶ Y.left := descendSection p Y.hom (E.zero ≫ (inv f.hom).left) (by
    have h := f.inv.lift_act_comp_fst (pullback.fst p p) (pullback.snd p p ≫ E.zero)
      (by simp [pullback.condition])
    rw [reassoc_of% hD] at h
    simpa using h)
  have hzero : p ≫ zero = E.zero ≫ (inv f.hom).left ≫ pullback.fst Y.hom p :=
    (comp_descendSection _ _ _ _).trans (Category.assoc _ _ _)
  refine ⟨⟨Y.left, Y.hom, zero, nonempty_atlas D hD' f hzero⟩, f, hf, ?_⟩
  have h : pullback.lift (p ≫ zero) (𝟙 S') (by
      rw [Category.assoc, descendSection_comp _ _ _ hfz, Category.comp_id, Category.id_comp]) =
        E.zero ≫ (inv f.hom).left := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hzero, Category.assoc]
    · rw [pullback.lift_snd, hfz]
  refine (congrArg (· ≫ f.hom.left) h).trans ?_
  rw [Category.assoc, ← Over.comp_left, IsIso.inv_hom_id]
  exact Category.comp_id _

/-- **Uniqueness of the descended elliptic curve.** Let `E₀` and `E₁` be elliptic curves over `S`
whose canonical descent data are identified with the same descent datum `D`, by `f₀` and `f₁`, and
suppose that both identifications carry the zero section to the same section `z`. Then the unique
isomorphism `E₀ ≅ E₁` compatible with `f₀` and `f₁` (`DescentDatum.Hom.descendIso`) preserves the
zero sections. -/
theorem zero_comp_descendIso_hom_left {E₀ E₁ : EllipticCurveGeom S} {X : Over S'}
    {D : DescentDatum p X} {z : S' ⟶ X.left}
    (f₀ : Hom (baseChange p (Over.mk E₀.structureMap)) D) [IsIso f₀.hom]
    (f₁ : Hom (baseChange p (Over.mk E₁.structureMap)) D) [IsIso f₁.hom]
    (h₀ : pullback.lift (p ≫ E₀.zero) (𝟙 S') (by simp) ≫ f₀.hom.left = z)
    (h₁ : pullback.lift (p ≫ E₁.zero) (𝟙 S') (by simp) ≫ f₁.hom.left = z) :
    E₀.zero ≫ (f₀.descendIso f₁).hom.left = E₁.zero := by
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
