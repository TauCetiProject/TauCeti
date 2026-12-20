/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Limits.GeometricPushout
public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms

import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Category.Ring.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.QuasiFinite.Basic

/-!
# Global units, local unit lifting, and uniqueness of line-bundle descent on geometric pushouts

Consider a geometric pushout square of schemes (`TauCeti.AlgebraicGeometry.IsGeometricPushout`)

```
W ──i──▶ X
│        │
j        f
▼        ▼
Y ──g──▶ Z
```

This file establishes three building blocks for Ferrand/Milnor descent of line bundles and the
Picard Mayer–Vietoris exact sequence on such a square:

1. **Global sections and global units exactness:** the global section rings form a pullback square
   in `CommRingCat` (`TauCeti.AlgebraicGeometry.IsGeometricPushout.isPullback_appTop`), giving
   exactness of `1 → Γ(Z, ⊤)ˣ → Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ → Γ(W, ⊤)ˣ`.
2. **Local unit lifting:** when `i` is a closed immersion and `f` is finite, any unit on `W`
   over the preimage of an open neighbourhood of `z ∈ Z` lifts to a unit on `X` over a smaller
   open neighbourhood of `z` (`TauCeti.AlgebraicGeometry.exists_open_mem_unit_lift`).
3. **Uniqueness of glued line bundles:** two invertible sheaves on `Z` whose pullbacks to `X` and
   `Y` are identified compatibly with a gluing isomorphism on `W` are isomorphic
   (`TauCeti.AlgebraicGeometry.IsGeometricPushout.nonempty_iso_of_pullback_compatible`).

## Main definitions

* `TauCeti.AlgebraicGeometry.IsGeometricPushout.unitsPullbackProdHom`: the map
  `u ↦ (f^* u, g^* u)` on global units.
* `TauCeti.AlgebraicGeometry.IsGeometricPushout.unitsDiffHom`: the map
  `(uX, uY) ↦ i^* uX * (j^* uY)⁻¹` on global units.
* `TauCeti.AlgebraicGeometry.IsCompatibleGluing`: compatibility of pullback
  identifications `L_X ≅ f^* L` and `L_Y ≅ g^* L` with a gluing isomorphism `i^* L_X ≅ j^* L_Y`.

## Main results

* `TauCeti.AlgebraicGeometry.IsGeometricPushout.isPullback_appTop`,
  `TauCeti.AlgebraicGeometry.IsGeometricPushout.unitsPullbackProdHom_injective`, and
  `TauCeti.AlgebraicGeometry.IsGeometricPushout.mem_range_unitsPullbackProdHom_iff`: exactness on
  global units.
* `TauCeti.AlgebraicGeometry.exists_open_mem_unit_lift`: local unit lifting along a closed
  immersion over a finite morphism.
* `TauCeti.AlgebraicGeometry.IsGeometricPushout.nonempty_iso_of_pullback_compatible`: uniqueness of
  a glued line bundle on `Z`.

## References

* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131 (2003), Théorème 2.2.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §§2–3.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry.Scheme.Modules Descent

section Helpers

/-- Extracting the unique element of a pullback square of commutative rings. -/
private theorem existsUnique_of_isPullback_commRingCat {A B C D : CommRingCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D} (hp : IsPullback f g p q)
    (x : B) (y : C) (hxy : p x = q y) :
    ∃! r : A, f r = x ∧ g r = y := by
  let e : A ≅ CommRingCat.of (p.hom.pullback q.hom) :=
    hp.isoIsPullback _ _ (RingHom.isPullback_pullback p.hom q.hom)
  have hf : e.hom ≫ CommRingCat.ofHom (p.hom.pullbackFst q.hom) = f :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have hg : e.hom ≫ CommRingCat.ofHom (p.hom.pullbackSnd q.hom) = g :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  have hinv : e.hom (e.inv ⟨(x, y), hxy⟩) = ⟨(x, y), hxy⟩ := e.inv_hom_id_apply _
  refine ⟨e.inv ⟨(x, y), hxy⟩, ⟨?_, ?_⟩, fun r ⟨hx, hy⟩ ↦ ?_⟩
  · have h := congrArg (fun k : A ⟶ B ↦ k (e.inv ⟨(x, y), hxy⟩)) hf
    rw [CommRingCat.comp_apply, hinv] at h; exact h.symm
  · have h := congrArg (fun k : A ⟶ C ↦ k (e.inv ⟨(x, y), hxy⟩)) hg
    rw [CommRingCat.comp_apply, hinv] at h; exact h.symm
  · apply e.commRingCatIsoToRingEquiv.injective
    apply Subtype.ext; apply Prod.ext
    · have h := congrArg (fun k : A ⟶ B ↦ k r) hf
      rw [CommRingCat.comp_apply] at h
      exact (show (e.hom r).val.1 = x from h.trans hx).trans
        (congrArg (fun z ↦ z.val.1) hinv.symm)
    · have h := congrArg (fun k : A ⟶ C ↦ k r) hg
      rw [CommRingCat.comp_apply] at h
      exact (show (e.hom r).val.2 = y from h.trans hy).trans
        (congrArg (fun z ↦ z.val.2) hinv.symm)

/-- Extracting the unique unit of a pullback square of commutative rings. -/
private theorem existsUnique_unit_of_isPullback_commRingCat {A B C D : CommRingCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D} (hp : IsPullback f g p q)
    (x : Bˣ) (y : Cˣ) (hxy : p x.val = q y.val) :
    ∃! r : Aˣ, f r.val = x.val ∧ g r.val = y.val := by
  have huxy : Units.map p.hom.toMonoidHom x = Units.map q.hom.toMonoidHom y := Units.ext hxy
  have hinv : p (↑x⁻¹) = q (↑y⁻¹) := congrArg (fun u : Dˣ ↦ (u⁻¹ : Dˣ).val) huxy
  obtain ⟨r, ⟨hrX, hrY⟩, hrU⟩ := existsUnique_of_isPullback_commRingCat hp x.val y.val hxy
  obtain ⟨r', ⟨hr'X, hr'Y⟩, -⟩ := existsUnique_of_isPullback_commRingCat hp (↑x⁻¹) (↑y⁻¹) hinv
  have hmul : r * r' = 1 :=
    (existsUnique_of_isPullback_commRingCat hp 1 1 (by simp)).unique
      ⟨by rw [map_mul, hrX, hr'X, Units.mul_inv], by rw [map_mul, hrY, hr'Y, Units.mul_inv]⟩
      ⟨map_one _, map_one _⟩
  exact ⟨⟨r, r', hmul, by rw [mul_comm, hmul]⟩, ⟨hrX, hrY⟩, fun s hs ↦ Units.ext (hrU s.val hs)⟩

/-- Pullback of global sections along a commutative square satisfies `isPullback_appTop`. -/
private theorem isPullback_appTop_of_isPullback_app_top
    {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : CommSq i j f g)
    (hpb : IsPullback (f.app ⊤) (g.app ⊤) (i.app (f ⁻¹ᵁ ⊤))
      (j.appLE (g ⁻¹ᵁ ⊤) (i ⁻¹ᵁ f ⁻¹ᵁ ⊤) (h.preimage_preimage_eq ⊤).le)) :
    IsPullback f.appTop g.appTop i.appTop j.appTop := by
  have hX : f ⁻¹ᵁ (⊤ : Z.Opens) = ⊤ := f.preimage_top
  have hY : g ⁻¹ᵁ (⊤ : Z.Opens) = ⊤ := g.preimage_top
  have hW : i ⁻¹ᵁ (f ⁻¹ᵁ (⊤ : Z.Opens)) = ⊤ := by rw [hX, i.preimage_top]
  let eX : Γ(X, f ⁻¹ᵁ ⊤) ≅ Γ(X, ⊤) := X.presheaf.mapIso (eqToIso hX.symm).op
  let eY : Γ(Y, g ⁻¹ᵁ ⊤) ≅ Γ(Y, ⊤) := Y.presheaf.mapIso (eqToIso hY.symm).op
  let eW : Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ ⊤) ≅ Γ(W, ⊤) := W.presheaf.mapIso (eqToIso hW.symm).op
  have he (S : Scheme.{u}) (U : S.Opens) (hU : U = ⊤) :
      (S.presheaf.mapIso (eqToIso hU.symm).op).hom = S.presheaf.map (eqToHom hU.symm).op := rfl
  have hX1 : X.presheaf.map (eqToHom hX.symm).op = 𝟙 _ := by
    rw [show (eqToHom hX.symm).op = 𝟙 (op (⊤ : X.Opens)) from Subsingleton.elim _ _]
    exact CategoryTheory.Functor.map_id X.presheaf (op ⊤)
  have hY1 : Y.presheaf.map (eqToHom hY.symm).op = 𝟙 _ := by
    rw [show (eqToHom hY.symm).op = 𝟙 (op (⊤ : Y.Opens)) from Subsingleton.elim _ _]
    exact CategoryTheory.Functor.map_id Y.presheaf (op ⊤)
  have hW1 : W.presheaf.map (eqToHom hW.symm).op = 𝟙 _ := by
    rw [show (eqToHom hW.symm).op = 𝟙 (op (⊤ : W.Opens)) from Subsingleton.elim _ _]
    exact CategoryTheory.Functor.map_id W.presheaf (op ⊤)
  refine hpb.of_iso (Iso.refl _) eX eY eW ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp, he X _ hX]
    change f.app ⊤ ≫ X.presheaf.map (eqToHom hX.symm).op = f.app ⊤
    rw [hX1]; exact Category.comp_id _
  · rw [Iso.refl_hom, Category.id_comp, he Y _ hY]
    change g.app ⊤ ≫ Y.presheaf.map (eqToHom hY.symm).op = g.app ⊤
    rw [hY1]; exact Category.comp_id _
  · rw [he X _ hX, he W _ hW]
    change i.app (f ⁻¹ᵁ ⊤) ≫ W.presheaf.map (eqToHom hW.symm).op =
      X.presheaf.map (eqToHom hX.symm).op ≫ i.app ⊤
    rw [hX1, hW1]; exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [he Y _ hY, he W _ hW, Scheme.Hom.appLE, Category.assoc, ← W.presheaf.map_comp]
    change j.app (g ⁻¹ᵁ ⊤) ≫ W.presheaf.map _ = Y.presheaf.map (eqToHom hY.symm).op ≫ j.app ⊤
    have hmap : W.presheaf.map ((homOfLE (h.preimage_preimage_eq ⊤).le).op ≫
        (eqToHom hW.symm).op) = 𝟙 _ := by
      rw [show (homOfLE (h.preimage_preimage_eq ⊤).le).op ≫ (eqToHom hW.symm).op =
        𝟙 (op (⊤ : W.Opens)) from Subsingleton.elim _ _]
      exact CategoryTheory.Functor.map_id W.presheaf (op ⊤)
    rw [hY1]
    exact (congrArg (j.app (g ⁻¹ᵁ ⊤) ≫ ·) hmap).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- After localizing a finite algebra `A` over `R` at a prime `p`, a unit in a surjective
quotient `φ : A →ₐ[R] C` lifts to `A` up to denominators in `p.primeCompl`. -/
private theorem exists_unit_lift_data_of_finite_surjective
    {R A C : Type u} [CommRing R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] [Module.Finite R A]
    (φ : A →ₐ[R] C) (hφ : Function.Surjective φ)
    (p : Ideal R) [p.IsPrime] (u : Cˣ) :
    ∃ (s₁ s₂ s₃ s₄ : p.primeCompl) (a b : A),
      algebraMap R A s₃.val * (a * b) = algebraMap R A (s₃.val * (s₁.val * s₂.val)) ∧
      algebraMap R C s₄.val * φ a = algebraMap R C s₄.val * (u.val * algebraMap R C s₁.val) := by
  let S := p.primeCompl
  let Rp := Localization.AtPrime p
  let Ap := Rp ⊗[R] A
  let Cp := Rp ⊗[R] C
  let _ : Algebra A Ap := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra C Cp := Algebra.TensorProduct.rightAlgebra
  let hlocA : IsLocalization (Algebra.algebraMapSubmonoid A S) Ap :=
    IsLocalization.tensorRight Rp S
  let hlocC : IsLocalization (Algebra.algebraMapSubmonoid C S) Cp :=
    IsLocalization.tensorRight Rp S
  have : Finite (MaximalSpectrum Ap) :=
    TauCeti.finite_maximalSpectrum_of_isIntegral_of_quasiFinite Rp
  let φp : Ap →ₐ[Rp] Cp := Algebra.TensorProduct.map (AlgHom.id Rp Rp) φ
  have hφp : Function.Surjective φp := LinearMap.lTensor_surjective Rp (g := φ.toLinearMap) hφ
  obtain ⟨vp, hvp⟩ := RingHom.surjective_units_map_of_surjective φp.toRingHom hφp
    (Units.map (algebraMap C Cp).toMonoidHom u)
  have hvp_val : φp vp.val = algebraMap C Cp u.val := congrArg Units.val hvp
  obtain ⟨⟨a, t₁⟩, h₁⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid A S) vp.val
  obtain ⟨⟨b, t₂⟩, h₂⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid A S) (↑vp⁻¹ : Ap)
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := t₁.property
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := t₂.property
  dsimp only at h₁ h₂
  rw [← hs₁_eq] at h₁; rw [← hs₂_eq] at h₂
  have hprod : algebraMap A Ap (a * b) = algebraMap A Ap (algebraMap R A (s₁ * s₂)) := by
    rw [map_mul, map_mul, map_mul, ← h₁, ← h₂]
    linear_combination algebraMap A Ap (algebraMap R A s₁) *
      algebraMap A Ap (algebraMap R A s₂) * vp.mul_inv
  obtain ⟨⟨_, ⟨s₃, hs₃, rfl⟩⟩, h₃⟩ :=
    IsLocalization.exists_of_eq (M := Algebra.algebraMapSubmonoid A S) hprod
  have hliftC : algebraMap C Cp (φ a) = algebraMap C Cp (u.val * algebraMap R C s₁) := by
    have hmap (x : A) : φp (algebraMap A Ap x) = algebraMap C Cp (φ x) :=
      Algebra.TensorProduct.map_tmul (AlgHom.id Rp Rp) φ 1 x
    rw [← hmap a, ← h₁, map_mul, hvp_val, hmap, AlgHom.commutes, map_mul]
  obtain ⟨⟨_, ⟨s₄, hs₄, rfl⟩⟩, h₄⟩ :=
    IsLocalization.exists_of_eq (M := Algebra.algebraMapSubmonoid C S) hliftC
  exact ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, ⟨s₃, hs₃⟩, ⟨s₄, hs₄⟩, a, b,
    by simpa only [map_mul] using h₃, by simpa only [map_mul] using h₄⟩

/-- The overlap transition function of a pulled-back unit cocycle agrees with pulling back the
overlap transition function along the restricted morphism. -/
private lemma pull_valInf_eq_appTop {Z : Scheme.{u}} {κ : Type u} {U : κ → Z.Opens}
    {S : Scheme.{u}} (q : S ⟶ Z) (c : UnitCocycle fun a ↦ (U a).ι)
    (p' : ∀ k, (q ⁻¹ᵁ U k).toScheme ⟶ (U k).toScheme)
    (w : ∀ k, p' k ≫ (U k).ι = (q ⁻¹ᵁ U k).ι ≫ q) (a b : κ)
    (pab : (q ⁻¹ᵁ (U a ⊓ U b)).toScheme ⟶ (U a ⊓ U b).toScheme)
    (ha : pab ≫ Z.homOfLE inf_le_left = S.homOfLE (q.preimage_mono inf_le_left) ≫ p' a)
    (hb : pab ≫ Z.homOfLE inf_le_right = S.homOfLE (q.preimage_mono inf_le_right) ≫ p' b) :
    (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (q ⁻¹ᵁ U a).ι) (α := id) (p' := p') w).valInf
        a b = pab.appTop (c.valInf a b) := by
  have hlift : (isPullback_opens_inf (U a) (U b)).lift
      (S.homOfLE (q.preimage_mono inf_le_left) ≫ p' a)
      (S.homOfLE (q.preimage_mono inf_le_right) ≫ p' b)
      (by simp only [Category.assoc, w, Scheme.homOfLE_ι_assoc]) = pab :=
    (isPullback_opens_inf (U a) (U b)).hom_ext
      ((IsPullback.lift_fst _ _ _ _).trans ha.symm)
      ((IsPullback.lift_snd _ _ _ _).trans hb.symm)
  rw [← UnitCocycle.val_homOfLE_inf, UnitCocycle.pull_val]
  exact (UnitCocycle.val_eq_appTop_valInf c
      (S.homOfLE (q.preimage_mono inf_le_left) ≫ p' a)
      (S.homOfLE (q.preimage_mono inf_le_right) ≫ p' b) _).trans
    (congrArg (fun k ↦ k.appTop (c.valInf a b)) hlift)

end Helpers

section SectionsAndUnits

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

namespace IsGeometricPushout

/-- The map `u ↦ (f^* u, g^* u)` on global units. -/
def unitsPullbackProdHom (f : X ⟶ Z) (g : Y ⟶ Z) : Γ(Z, ⊤)ˣ →* Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ :=
  MonoidHom.prod (Units.map f.appTop.hom.toMonoidHom) (Units.map g.appTop.hom.toMonoidHom)

/-- The difference map `(uX, uY) ↦ i^* uX * (j^* uY)⁻¹` on global units. -/
def unitsDiffHom (i : W ⟶ X) (j : W ⟶ Y) : Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ →* Γ(W, ⊤)ˣ where
  toFun p :=
    Units.map i.appTop.hom.toMonoidHom p.1 * (Units.map j.appTop.hom.toMonoidHom p.2)⁻¹
  map_one' := by simp
  map_mul' p q := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv_rev]; ac_rfl

@[simp]
theorem unitsPullbackProdHom_apply (f : X ⟶ Z) (g : Y ⟶ Z) (u : Γ(Z, ⊤)ˣ) :
    unitsPullbackProdHom f g u =
      (Units.map f.appTop.hom.toMonoidHom u, Units.map g.appTop.hom.toMonoidHom u) := (rfl)

@[simp]
theorem unitsDiffHom_apply (i : W ⟶ X) (j : W ⟶ Y) (p : Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ) :
    unitsDiffHom i j p =
      Units.map i.appTop.hom.toMonoidHom p.1 * (Units.map j.appTop.hom.toMonoidHom p.2)⁻¹ := (rfl)

/-- The global sections of a geometric pushout form a pullback square of commutative rings. -/
theorem isPullback_appTop (h : IsGeometricPushout i j f g) :
    IsPullback f.appTop g.appTop i.appTop j.appTop :=
  isPullback_appTop_of_isPullback_app_top h.toCommSq (h.isPullback_app ⊤)

/-- Two global sections on `Z` with equal pullbacks to `X` and `Y` are equal. -/
theorem appTop_ext (h : IsGeometricPushout i j f g) {r₁ r₂ : Γ(Z, ⊤)}
    (hX : f.appTop r₁ = f.appTop r₂) (hY : g.appTop r₁ = g.appTop r₂) : r₁ = r₂ :=
  (existsUnique_of_isPullback_commRingCat h.isPullback_appTop (f.appTop r₁) (g.appTop r₁) (by
    have := congrArg (fun k : W ⟶ Z ↦ k.appTop r₁) h.w
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using this)).unique
    ⟨rfl, rfl⟩ ⟨hX.symm, hY.symm⟩

/-- Compatible global sections on `X` and `Y` glue uniquely to a global section on `Z`. -/
theorem existsUnique_section_top (h : IsGeometricPushout i j f g) (x : Γ(X, ⊤)) (y : Γ(Y, ⊤))
    (hxy : i.appTop x = j.appTop y) :
    ∃! r : Γ(Z, ⊤), f.appTop r = x ∧ g.appTop r = y :=
  existsUnique_of_isPullback_commRingCat h.isPullback_appTop x y hxy

/-- Compatible global units on `X` and `Y` glue uniquely to a global unit on `Z`. -/
theorem existsUnique_unit_top (h : IsGeometricPushout i j f g) (x : Γ(X, ⊤)ˣ) (y : Γ(Y, ⊤)ˣ)
    (hxy : i.appTop x.val = j.appTop y.val) :
    ∃! r : Γ(Z, ⊤)ˣ, f.appTop r.val = x.val ∧ g.appTop r.val = y.val :=
  existsUnique_unit_of_isPullback_commRingCat h.isPullback_appTop x y hxy

/-- The pullback map `Γ(Z, ⊤)ˣ → Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ` is injective. -/
theorem unitsPullbackProdHom_injective (h : IsGeometricPushout i j f g) :
    Function.Injective (unitsPullbackProdHom f g) := fun _ _ hu ↦
  Units.ext (h.appTop_ext (congrArg (fun p ↦ p.1.val) hu) (congrArg (fun p ↦ p.2.val) hu))

/-- A pair of global units on `X` and `Y` descends to `Z` if and only if they agree on `W`. -/
theorem mem_range_unitsPullbackProdHom_iff (h : IsGeometricPushout i j f g)
    (p : Γ(X, ⊤)ˣ × Γ(Y, ⊤)ˣ) :
    p ∈ Set.range (unitsPullbackProdHom f g) ↔ unitsDiffHom i j p = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp only [unitsPullbackProdHom_apply, unitsDiffHom_apply, mul_inv_eq_one]
    ext
    have := congrArg (fun k : W ⟶ Z ↦ k.appTop u.val) h.w
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using this
  · intro hp
    rw [unitsDiffHom_apply, mul_inv_eq_one] at hp
    obtain ⟨u, ⟨huX, huY⟩, -⟩ := h.existsUnique_unit_top p.1 p.2 (congrArg Units.val hp)
    exact ⟨u, Prod.ext (Units.ext huX) (Units.ext huY)⟩

end IsGeometricPushout

end SectionsAndUnits

section UnitLifting

variable {W X Z : Scheme.{u}} {i : W ⟶ X} {f : X ⟶ Z}

/-- Restricting `f.app U₀ t` to `Z.basicOpen s` gives a unit whenever `t ∣ s`. -/
private lemma isUnit_res_app_of_dvd_basicOpen (f : X ⟶ Z) {U₀ : Z.Opens}
    {s t : Γ(Z, U₀)} (ht : t ∣ s) :
    IsUnit (X.presheaf.map (homOfLE (f.preimage_mono (Z.basicOpen_le s))).op (f.app U₀ t)) := by
  obtain ⟨c, hc⟩ := ht
  have hu : IsUnit (Z.presheaf.map (homOfLE (Z.basicOpen_le s)).op s) :=
    Z.isUnit_res_of_le_basicOpen s le_rfl
  have hut : IsUnit (Z.presheaf.map (homOfLE (Z.basicOpen_le s)).op t) :=
    isUnit_of_mul_isUnit_left (by simpa only [hc, map_mul] using hu)
  have hnat : X.presheaf.map (homOfLE (f.preimage_mono (Z.basicOpen_le s))).op (f.app U₀ t) =
      f.app (Z.basicOpen s) (Z.presheaf.map (homOfLE (Z.basicOpen_le s)).op t) :=
    congrArg (fun k : Γ(Z, U₀) ⟶ Γ(X, f ⁻¹ᵁ Z.basicOpen s) ↦ k t)
      (f.naturality (homOfLE (Z.basicOpen_le s)).op).symm
  rw [hnat]
  exact hut.map (f.app (Z.basicOpen s)).hom

/-- **Local unit lifting along a closed immersion over a finite morphism.** Given a finite
morphism `f : X ⟶ Z`, a closed immersion `i : W ⟶ X`, an open `U ⊆ Z`, a point `z ∈ U`, and a
unit `u` on `i ⁻¹ᵁ f ⁻¹ᵁ U`, there is a smaller open neighbourhood `V ⊆ U` of `z` on which `u`
lifts to a unit on `f ⁻¹ᵁ V`. -/
theorem exists_open_mem_unit_lift [IsFinite f] [IsClosedImmersion i]
    (U : Z.Opens) {z : Z} (hz : z ∈ U) (u : Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ U)ˣ) :
    ∃ (V : Z.Opens) (hVU : V ≤ U), z ∈ V ∧
      ∃ v : Γ(X, f ⁻¹ᵁ V)ˣ,
        i.app (f ⁻¹ᵁ V) v.val =
          W.presheaf.map (homOfLE (i.preimage_mono (f.preimage_mono hVU))).op u.val := by
  obtain ⟨U₀, hU₀, hz₀, hU₀U⟩ := exists_isAffineOpen_mem_and_subset hz
  let _ : Algebra Γ(Z, U₀) Γ(X, f ⁻¹ᵁ U₀) := (f.app U₀).hom.toAlgebra
  let _ : Algebra Γ(Z, U₀) Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ U₀) := (f.app U₀ ≫ i.app (f ⁻¹ᵁ U₀)).hom.toAlgebra
  have _ : Module.Finite Γ(Z, U₀) Γ(X, f ⁻¹ᵁ U₀) := f.finite_app U₀ hU₀
  let φ : Γ(X, f ⁻¹ᵁ U₀) →ₐ[Γ(Z, U₀)] Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ U₀) :=
    { (i.app (f ⁻¹ᵁ U₀)).hom with commutes' := fun _ ↦ rfl }
  let u₀ := Units.map
    (W.presheaf.map (homOfLE (i.preimage_mono (f.preimage_mono hU₀U))).op).hom.toMonoidHom u
  obtain ⟨s₁, s₂, s₃, s₄, a, b, hmul, hlift⟩ := exists_unit_lift_data_of_finite_surjective φ
    (i.app_surjective (f ⁻¹ᵁ U₀) (hU₀.preimage f)) (hU₀.primeIdealOf ⟨z, hz₀⟩).asIdeal u₀
  let s : (hU₀.primeIdealOf ⟨z, hz₀⟩).asIdeal.primeCompl := ⟨s₁.val * s₂.val * s₃.val * s₄.val,
    mul_mem (mul_mem (mul_mem s₁.property s₂.property) s₃.property) s₄.property⟩
  let V : Z.Opens := Z.basicOpen s.val
  let ρX := X.presheaf.map (homOfLE (f.preimage_mono (Z.basicOpen_le s.val))).op
  let ρW := W.presheaf.map (homOfLE (i.preimage_mono (f.preimage_mono (Z.basicOpen_le s.val)))).op
  have hu1 := isUnit_res_app_of_dvd_basicOpen f (s := s.val) (t := s₁.val)
    ⟨↑s₂ * ↑s₃ * ↑s₄, by dsimp [s]; ring⟩
  have hu2 := isUnit_res_app_of_dvd_basicOpen f (s := s.val) (t := s₂.val)
    ⟨↑s₁ * ↑s₃ * ↑s₄, by dsimp [s]; ring⟩
  have hu3 := isUnit_res_app_of_dvd_basicOpen f (s := s.val) (t := s₃.val)
    ⟨↑s₁ * ↑s₂ * ↑s₄, by dsimp [s]; ring⟩
  have hu4W := (isUnit_res_app_of_dvd_basicOpen f (s := s.val) (t := s₄.val)
    ⟨↑s₁ * ↑s₂ * ↑s₃, by dsimp [s]; ring⟩).map (i.app (f ⁻¹ᵁ V)).hom
  have ha_unit : IsUnit (ρX a) := isUnit_of_mul_isUnit_left
    ((hu3.mul_left_cancel (by simpa only [map_mul, Algebra.algebraMap_eq_smul_one,
      RingHom.algebraMap_toAlgebra] using congrArg ρX hmul)).symm ▸ hu1.mul hu2)
  have hnatW (x : Γ(X, f ⁻¹ᵁ U₀)) : ρW (i.app (f ⁻¹ᵁ U₀) x) = i.app (f ⁻¹ᵁ V) (ρX x) :=
    congrArg (fun k : Γ(X, f ⁻¹ᵁ U₀) ⟶ Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ V) ↦ k x)
      (i.naturality (homOfLE (f.preimage_mono (Z.basicOpen_le s.val))).op).symm
  have hliftV : i.app (f ⁻¹ᵁ V) (ρX a) = ρW u₀.val * i.app (f ⁻¹ᵁ V) (ρX (f.app U₀ s₁.val)) :=
    hu4W.mul_left_cancel (by simpa only [map_mul, hnatW, φ, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, Algebra.algebraMap_eq_smul_one,
      RingHom.algebraMap_toAlgebra, CommRingCat.comp_apply] using congrArg ρW hlift)
  refine ⟨V, (Z.basicOpen_le s.val).trans hU₀U,
    (hU₀.mem_basicOpen_iff_notMem_primeIdealOf ⟨z, hz₀⟩ s.val).mpr s.property,
    ha_unit.unit * hu1.unit⁻¹, ?_⟩
  change i.app (f ⁻¹ᵁ V) (ρX a * (hu1.unit⁻¹).val) = _
  rw [map_mul, hliftV, mul_assoc, ← map_mul, hu1.mul_val_inv, map_one, mul_one]
  exact (congrArg (fun k : Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ U) ⟶ Γ(W, i ⁻¹ᵁ f ⁻¹ᵁ V) ↦ k u.val)
    (W.presheaf.map_comp (homOfLE (i.preimage_mono (f.preimage_mono hU₀U))).op
      (homOfLE (i.preimage_mono (f.preimage_mono (Z.basicOpen_le s.val)))).op)).symm

end UnitLifting

section GluingUniqueness

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- An isomorphism `L_X ≅ f^* L` and `L_Y ≅ g^* L` is compatible with a gluing isomorphism
`φ : i^* L_X ≅ j^* L_Y` around a commutative square `i ≫ f = j ≫ g`. -/
def IsCompatibleGluing (sq : CommSq i j f g)
    {L_X : X.Modules} {L_Y : Y.Modules} (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    (L : Z.Modules) (eX : L_X ≅ (pullback f).obj L) (eY : L_Y ≅ (pullback g).obj L) : Prop :=
  (pullback i).map eX.hom ≫ (pullbackCompIsoOfCommSq sq).hom.app L =
    φ.hom ≫ (pullback j).map eY.hom

/-- On an open cover, an isomorphism between `(pullFunctor w).obj D` and its twist by `c.pull w`
yields chart units obeying the overlap equation for `c.pull w`. -/
private lemma descentData_twist_iso_units {κ : Type u} {U : κ → Z.Opens}
    {S : Scheme.{u}} (q : S ⟶ Z) {c : UnitCocycle fun a ↦ (U a).ι}
    {D : qcohPseudofunctor.DescentData fun a ↦ (U a).ι}
    (hD : ∀ a, SheafOfModules.isInvertible (U a).toScheme (D.obj a).obj)
    (ψ : (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
      (f := fun a ↦ (U a).ι) (f' := fun a ↦ (q ⁻¹ᵁ U a).ι) (α := id)
      (p' := fun a ↦ q ∣_ U a) (fun a ↦ morphismRestrict_ι q (U a))).obj D ≅
      (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (q ⁻¹ᵁ U a).ι) (α := id)
        (p' := fun a ↦ q ∣_ U a) (fun a ↦ morphismRestrict_ι q (U a))).twist
        ((Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
          (f := fun a ↦ (U a).ι) (f' := fun a ↦ (q ⁻¹ᵁ U a).ι) (α := id)
          (p' := fun a ↦ q ∣_ U a) (fun a ↦ morphismRestrict_ι q (U a))).obj D)) :
    ∃ u : ∀ a, Γ((q ⁻¹ᵁ U a).toScheme, ⊤)ˣ,
      (∀ a, globalSectionsSmul _ (u a).val = (ψ.hom.hom a).hom) ∧
      ∀ a b,
        (S.homOfLE (inf_le_left : q ⁻¹ᵁ U a ⊓ q ⁻¹ᵁ U b ≤ q ⁻¹ᵁ U a)).appTop (u a).val *
          (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (q ⁻¹ᵁ U a).ι) (α := id)
            (p' := fun a ↦ q ∣_ U a) (fun a ↦ morphismRestrict_ι q (U a))).valInf a b =
        (S.homOfLE (inf_le_right : q ⁻¹ᵁ U a ⊓ q ⁻¹ᵁ U b ≤ q ⁻¹ᵁ U b)).appTop (u b).val := by
  let w := fun a ↦ morphismRestrict_ι q (U a)
  let DQ := (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
    (f := fun a ↦ (U a).ι) (f' := fun a ↦ (q ⁻¹ᵁ U a).ι) (α := id)
    (p' := fun a ↦ q ∣_ U a) w).obj D
  have hDQ (a : κ) : SheafOfModules.isInvertible (q ⁻¹ᵁ U a).toScheme (DQ.obj a).obj :=
    @SheafOfModules.isInvertible_pullback _ _ (q ∣_ U a) (D.obj a).obj (hD a)
  have hex (a : κ) : ∃ u : Γ((q ⁻¹ᵁ U a).toScheme, ⊤)ˣ,
      globalSectionsSmul (DQ.obj a).obj u.val = (ψ.hom.hom a).hom := by
    have _ : SheafOfModules.isInvertible (q ⁻¹ᵁ U a).toScheme (DQ.obj a).obj := hDQ a
    have hunit {T : Scheme.{u}} (M : T.Modules) [SheafOfModules.isInvertible T M] (e : M ≅ M) :
        ∃ u : Γ(T, ⊤)ˣ, globalSectionsSmul M u.val = e.hom :=
      ⟨(unitsGlobalSectionsMulEquivAut M).symm (Aut.of e),
        globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm M (Aut.of e)⟩
    rw [← Pseudofunctor.DescentData.isoApp_hom ψ a]
    exact hunit (DQ.obj a).obj ((ObjectProperty.ι _).mapIso (Pseudofunctor.DescentData.isoApp ψ a))
  choose u hu_eq using hex
  have hu (a : κ) : qcohSmul (DQ.obj a) (u a).val = ψ.hom.hom a :=
    ObjectProperty.hom_ext _ (hu_eq a)
  refine ⟨u, fun a ↦ congrArg InducedCategory.Hom.hom (hu a), fun a b ↦ ?_⟩
  let p₁ := S.homOfLE (inf_le_left : q ⁻¹ᵁ U a ⊓ q ⁻¹ᵁ U b ≤ q ⁻¹ᵁ U a)
  let p₂ := S.homOfLE (inf_le_right : q ⁻¹ᵁ U a ⊓ q ⁻¹ᵁ U b ≤ q ⁻¹ᵁ U b)
  let hcomm := ψ.hom.comm _ p₁ p₂ rfl (isPullback_opens_inf (q ⁻¹ᵁ U a) (q ⁻¹ᵁ U b)).w.symm
  rw [← hu a, ← hu b, UnitCocycle.twist_hom, map_qcohSmul, map_qcohSmul,
    ← Category.assoc, ← qcohSmul_mul, ← qcohSmul_naturality] at hcomm
  have hcancel := (cancel_mono (DQ.hom _ p₁ p₂ rfl
    (isPullback_opens_inf (q ⁻¹ᵁ U a) (q ⁻¹ᵁ U b)).w.symm)).mp hcomm
  exact @qcohSmul_injective _ ((qcohPseudofunctor.map p₁.op.toLoc).toFunctor.obj (DQ.obj a))
    (@SheafOfModules.isInvertible_pullback _ _ p₁ (DQ.obj a).obj (hDQ a)) _ _
    (by rw [← UnitCocycle.val_homOfLE_inf]; exact hcancel)

/-- The pulled-back descent-data comparison isomorphism used in
`nonempty_iso_of_pullback_compatible`. -/
private def descentDataComparisonIso {κ : Type u} {U : κ → Z.Opens}
    {S : Scheme.{u}} (q : S ⟶ Z) {L₁ L₂ : Z.Modules}
    [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    (α : (pullback q).obj L₁ ≅ (pullback q).obj L₂)
    (σQ : ∀ a, ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)).obj a ≅
      ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)).obj a)
    (hinv : ∀ a, SheafOfModules.isInvertible (U a).toScheme
      (((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)).obj a).obj) :
    let fZ a := (U a).ι; let fS a := (q ⁻¹ᵁ U a).ι; let w a := morphismRestrict_ι q (U a)
    let D₂ := (qcohPseudofunctor.toDescentData fZ).obj
      ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)
    let c := UnitCocycle.ofIso ((qcohPseudofunctor.toDescentData fZ).obj
      ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)) D₂ σQ hinv
    (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
        (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).obj D₂ ≅
      (c.pull (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).twist
        ((Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
          (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).obj D₂) :=
  let fZ a := (U a).ι; let fS a := (q ⁻¹ᵁ U a).ι; let w a := morphismRestrict_ι q (U a)
  let Q₁ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩
  let Q₂ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩
  let D₁ := (qcohPseudofunctor.toDescentData fZ).obj Q₁
  let D₂ := (qcohPseudofunctor.toDescentData fZ).obj Q₂
  let αQ : (qcohPseudofunctor.map q.op.toLoc).toFunctor.obj Q₁ ≅
      (qcohPseudofunctor.map q.op.toLoc).toFunctor.obj Q₂ := ObjectProperty.isoMk _ α
  ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).app Q₂) ≪≫
    ((qcohPseudofunctor.toDescentData fS).mapIso αQ).symm ≪≫
    ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).app Q₁).symm ≪≫
    (Pseudofunctor.DescentData.pullFunctor qcohPseudofunctor
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w).mapIso
      (UnitCocycle.isoTwistOfIso D₁ D₂ σQ hinv) ≪≫
    (UnitCocycle.ofIso D₁ D₂ σQ hinv).pullFunctorObjTwistIso
      (f := fZ) (f' := fS) (α := id) (p' := fun a ↦ q ∣_ U a) w D₂

/-- Component formula for `descentDataComparisonIso`. -/
private lemma descentDataComparisonIso_hom_app {κ : Type u} {U : κ → Z.Opens}
    {S : Scheme.{u}} (q : S ⟶ Z) {L₁ L₂ : Z.Modules}
    [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    (α : (pullback q).obj L₁ ≅ (pullback q).obj L₂)
    (σQ : ∀ a, ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)).obj a ≅
      ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)).obj a)
    (hinv : ∀ a, SheafOfModules.isInvertible (U a).toScheme
      (((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj
        ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)).obj a).obj)
    (a : κ) :
    ((descentDataComparisonIso q α σQ hinv).hom.hom a).hom =
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι q (U a)))).hom.app L₂ ≫
        (pullback (q ⁻¹ᵁ U a).ι).map α.inv ≫
        (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι q (U a)))).inv.app L₁ ≫
        (pullback (q ∣_ U a)).map (σQ a).hom.hom := by
  let Q₁ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩
  let Q₂ := (InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩
  have h1 := qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_hom_hom_hom
    (fun a ↦ (U a).ι) (fun a ↦ (q ⁻¹ᵁ U a).ι) q (fun a ↦ q ∣_ U a)
    (fun a ↦ morphismRestrict_ι q (U a)) Q₂ a
  have h2 := qcohPseudofunctor_toDescentDataCompPullFunctorIso_app_inv_hom_hom
    (fun a ↦ (U a).ι) (fun a ↦ (q ⁻¹ᵁ U a).ι) q (fun a ↦ q ∣_ U a)
    (fun a ↦ morphismRestrict_ι q (U a)) Q₁ a
  have h3 := UnitCocycle.isoTwistOfIso_hom_hom
    ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj Q₁)
    ((qcohPseudofunctor.toDescentData fun a ↦ (U a).ι).obj Q₂) σQ hinv a
  simp only [descentDataComparisonIso, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.DescentData.comp_hom, UnitCocycle.pullFunctorObjTwistIso_hom_hom]
  exact congrArg₂ (· ≫ ·) h1 (congrArg₂ (· ≫ ·) rfl
    (congrArg₂ (· ≫ ·) h2
      ((congrArg InducedCategory.Hom.hom (Category.comp_id _)).trans
        (congrArg (fun k ↦ (pullback (q ∣_ U a)).map k.hom) h3))))

/-- Diagram chase comparing the pulled-back endomorphisms around the restricted square. -/
private lemma pullback_cube_comp_eq {κ : Type*} {U : κ → Z.Opens}
    (h : IsGeometricPushout i j f g) {L₁ L₂ : Z.Modules}
    (αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂)
    (αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂)
    (hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h.toCommSq).hom.app L₂ =
      (pullbackCompIsoOfCommSq h.toCommSq).hom.app L₁ ≫ (pullback j).map αY.hom)
    (a : κ) (σ : (pullback (U a).ι).obj L₁ ≅ (pullback (U a).ι).obj L₂)
    {φX : (pullback (f ∣_ U a)).obj ((pullback (U a).ι).obj L₂) ⟶
      (pullback (f ∣_ U a)).obj ((pullback (U a).ι).obj L₂)}
    {φY : (pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂) ⟶
      (pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂)}
    (hφX : φX = (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).hom.app L₂ ≫
      (pullback (f ⁻¹ᵁ U a).ι).map αX.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).inv.app L₁ ≫
      (pullback (f ∣_ U a)).map σ.hom)
    (hφY : φY = (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).hom.app L₂ ≫
      (pullback (g ⁻¹ᵁ U a).ι).map αY.inv ≫
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).inv.app L₁ ≫
      (pullback (g ∣_ U a)).map σ.hom) :
    (pullback (i ∣_ f ⁻¹ᵁ U a)).map φX ≫
        (pullbackCompIsoOfCommSq (h.restrict (U a)).toCommSq).hom.app ((pullback (U a).ι).obj L₂) =
      (pullbackCompIsoOfCommSq (h.restrict (U a)).toCommSq).hom.app ((pullback (U a).ι).obj L₂) ≫
        (pullback (j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a)
          (h.toCommSq.preimage_preimage_eq (U a)).le)).map φY := by
  let iU := i ∣_ f ⁻¹ᵁ U a
  let jU := j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a) (h.toCommSq.preimage_preimage_eq (U a)).le
  let sqF := CommSq.mk (morphismRestrict_ι f (U a)).symm
  let sqG := CommSq.mk (morphismRestrict_ι g (U a)).symm
  let sqI := CommSq.mk (morphismRestrict_ι i (f ⁻¹ᵁ U a)).symm
  let sqJ := CommSq.mk (Scheme.Hom.resLE_comp_ι j (h.toCommSq.preimage_preimage_eq (U a)).le).symm
  have hαinv : (pullback i).map αX.inv ≫ (pullbackCompIsoOfCommSq h.toCommSq).hom.app L₁ =
      (pullbackCompIsoOfCommSq h.toCommSq).hom.app L₂ ≫ (pullback j).map αY.inv := by
    rw [← cancel_epi ((pullback i).map αX.hom), ← CategoryTheory.Functor.map_comp_assoc,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ← cancel_mono ((pullback j).map αY.hom), Category.assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact hα.symm.trans (congrArg ((pullback i).map αX.hom ≫ ·)
      (Category.comp_id ((pullbackCompIsoOfCommSq h.toCommSq).hom.app L₂)).symm)
  have hc₁ := pullbackCompIsoOfCommSq_cube_comm h.toCommSq (h.restrict (U a)).toCommSq
    sqF sqG sqI sqJ L₁
  have hc₂ := reassoc_of% (pullbackCompIsoOfCommSq_cube_comm h.toCommSq
    (h.restrict (U a)).toCommSq sqF sqG sqI sqJ L₂)
  have hnatσ := (pullbackCompIsoOfCommSq (h.restrict (U a)).toCommSq).hom.naturality σ.hom
  have hnatX := reassoc_of% ((pullbackCompIsoOfCommSq sqI).inv.naturality αX.inv)
  have hnatY := (pullbackCompIsoOfCommSq sqJ).hom.naturality αY.inv
  simp only [Functor.comp_map] at hnatσ hnatX hnatY
  rw [hφX, hφY, ← pullbackCompIsoOfCommSq_inv_app_eq_flip sqF L₂,
    pullbackCompIsoOfCommSq_inv_app_eq_flip sqF.flip L₁,
    ← pullbackCompIsoOfCommSq_inv_app_eq_flip sqG L₂,
    pullbackCompIsoOfCommSq_inv_app_eq_flip sqG.flip L₁,
    show sqF.flip.flip = sqF from rfl, show sqG.flip.flip = sqG from rfl]
  simp only [Functor.map_comp, Category.assoc]
  rw [hnatσ, ← cancel_mono ((pullback jU).map ((pullback (g ∣_ U a)).map σ.inv)),
    ← cancel_mono ((pullback jU).map ((pullbackCompIsoOfCommSq sqG).inv.app L₁))]
  simp only [Category.assoc, jU]
  have hσinv : (pullback (j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a)
        (h.toCommSq.preimage_preimage_eq (U a)).le)).map ((pullback (g ∣_ U a)).map σ.hom) ≫
      (pullback (j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a)
        (h.toCommSq.preimage_preimage_eq (U a)).le)).map ((pullback (g ∣_ U a)).map σ.inv) =
      𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% hσinv,
    ← Functor.map_comp (pullback _) ((pullbackCompIsoOfCommSq sqG).hom.app L₁)
      ((pullbackCompIsoOfCommSq sqG).inv.app L₁),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id, hc₁, hc₂,
    ← Functor.map_comp_assoc (pullback iU) ((pullbackCompIsoOfCommSq sqF).hom.app L₁),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, hnatX,
    ← Functor.map_comp_assoc, hαinv, Functor.map_comp_assoc, hnatY]

/-- Compatibility of the chart units extracted in `nonempty_iso_of_pullback_compatible`. -/
private lemma units_agree_of_pullback_compatible {κ : Type*} {U : κ → Z.Opens}
    (h : IsGeometricPushout i j f g) {L₁ L₂ : Z.Modules} [SheafOfModules.isInvertible Z L₂]
    (αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂)
    (αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂)
    (hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h.toCommSq).hom.app L₂ =
      (pullbackCompIsoOfCommSq h.toCommSq).hom.app L₁ ≫ (pullback j).map αY.hom)
    (a : κ) (σ : (pullback (U a).ι).obj L₁ ≅ (pullback (U a).ι).obj L₂)
    {uX : Γ((f ⁻¹ᵁ U a).toScheme, ⊤)ˣ} {uY : Γ((g ⁻¹ᵁ U a).toScheme, ⊤)ˣ}
    (huX : globalSectionsSmul ((pullback (f ∣_ U a)).obj ((pullback (U a).ι).obj L₂)) uX.val =
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).hom.app L₂ ≫
        (pullback (f ⁻¹ᵁ U a).ι).map αX.inv ≫
        (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f (U a)))).inv.app L₁ ≫
        (pullback (f ∣_ U a)).map σ.hom)
    (huY : globalSectionsSmul ((pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂)) uY.val =
      (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).hom.app L₂ ≫
        (pullback (g ⁻¹ᵁ U a).ι).map αY.inv ≫
        (pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι g (U a)))).inv.app L₁ ≫
        (pullback (g ∣_ U a)).map σ.hom) :
    (i ∣_ f ⁻¹ᵁ U a).appTop uX.val =
      (j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a) (h.toCommSq.preimage_preimage_eq (U a)).le).appTop
        uY.val := by
  let jU := j.resLE (g ⁻¹ᵁ U a) (i ⁻¹ᵁ f ⁻¹ᵁ U a) (h.toCommSq.preimage_preimage_eq (U a)).le
  have hcomp_eq := pullback_cube_comp_eq h αX αY hα a σ huX huY
  rw [pullback_map_globalSectionsSmul, pullback_map_globalSectionsSmul,
    globalSectionsSmul_naturality] at hcomp_eq
  have : SheafOfModules.isInvertible (i ⁻¹ᵁ f ⁻¹ᵁ U a).toScheme
      ((pullback jU).obj ((pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂))) :=
    @SheafOfModules.isInvertible_pullback _ _ jU _
      (@SheafOfModules.isInvertible_pullback _ _ (g ∣_ U a) _
        (@SheafOfModules.isInvertible_pullback _ _ (U a).ι L₂ inferInstance))
  exact globalSectionsSmul_injective
    ((pullback jU).obj ((pullback (g ∣_ U a)).obj ((pullback (U a).ι).obj L₂)))
    ((cancel_epi ((pullbackCompIsoOfCommSq (h.restrict (U a)).toCommSq).hom.app
      ((pullback (U a).ι).obj L₂))).mp hcomp_eq)

/-- Any two invertible sheaves on `Z` admit a common open trivializing cover. -/
private lemma exists_common_trivialization_cover (L₁ L₂ : Z.Modules)
    [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂] :
    ∃ U : Z → Z.Opens, ⨆ z, U z = ⊤ ∧
      (∀ z, Nonempty (𝟙_ (U z).toScheme.Modules ≅ L₁.restrict (U z).ι)) ∧
      (∀ z, Nonempty (𝟙_ (U z).toScheme.Modules ≅ L₂.restrict (U z).ι)) := by
  have htriv (z : Z) : ∃ U : Z.Opens, z ∈ U ∧
      Nonempty (𝟙_ U.toScheme.Modules ≅ L₁.restrict U.ι) ∧
      Nonempty (𝟙_ U.toScheme.Modules ≅ L₂.restrict U.ι) := by
    obtain ⟨U₁, -, hz₁, -, t₁⟩ := exists_isAffineOpen_mem_trivialization_le L₁ (Opens.mem_top z)
    obtain ⟨U₂, -, hz₂, -, t₂⟩ := exists_isAffineOpen_mem_trivialization_le L₂ (Opens.mem_top z)
    exact ⟨U₁ ⊓ U₂, ⟨hz₁, hz₂⟩,
      nonempty_unitIsoRestrict_of_le inf_le_left t₁,
      nonempty_unitIsoRestrict_of_le inf_le_right t₂⟩
  choose U hzU hU₁ hU₂ using htriv
  exact ⟨U, eq_top_iff.mpr fun z _ ↦ Opens.mem_iSup.mpr ⟨z, hzU z⟩, hU₁, hU₂⟩

/-- Units on `Z` whose restrictions to `X` and `Y` satisfy the pulled-back cocycle overlap
equations satisfy the cocycle overlap equation on `Z`. -/
private lemma cocycle_overlap_of_pullback {κ : Type u} {U : κ → Z.Opens}
    (h : IsGeometricPushout i j f g) (c : UnitCocycle fun a ↦ (U a).ι)
    {uX : ∀ a, Γ((f ⁻¹ᵁ U a).toScheme, ⊤)ˣ} {uY : ∀ a, Γ((g ⁻¹ᵁ U a).toScheme, ⊤)ˣ}
    {uZ : ∀ a, Γ((U a).toScheme, ⊤)ˣ}
    (hspec : ∀ a, (f ∣_ U a).appTop (uZ a).val = (uX a).val ∧
      (g ∣_ U a).appTop (uZ a).val = (uY a).val)
    (hovX : ∀ a b,
      (X.homOfLE (inf_le_left : f ⁻¹ᵁ U a ⊓ f ⁻¹ᵁ U b ≤ f ⁻¹ᵁ U a)).appTop (uX a).val *
        (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (f ⁻¹ᵁ U a).ι) (α := id)
          (p' := fun a ↦ f ∣_ U a) (fun a ↦ morphismRestrict_ι f (U a))).valInf a b =
      (X.homOfLE (inf_le_right : f ⁻¹ᵁ U a ⊓ f ⁻¹ᵁ U b ≤ f ⁻¹ᵁ U b)).appTop (uX b).val)
    (hovY : ∀ a b,
      (Y.homOfLE (inf_le_left : g ⁻¹ᵁ U a ⊓ g ⁻¹ᵁ U b ≤ g ⁻¹ᵁ U a)).appTop (uY a).val *
        (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (g ⁻¹ᵁ U a).ι) (α := id)
          (p' := fun a ↦ g ∣_ U a) (fun a ↦ morphismRestrict_ι g (U a))).valInf a b =
      (Y.homOfLE (inf_le_right : g ⁻¹ᵁ U a ⊓ g ⁻¹ᵁ U b ≤ g ⁻¹ᵁ U b)).appTop (uY b).val)
    (a b : κ) :
    (Z.homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).appTop (uZ a).val * c.valInf a b =
      (Z.homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).appTop (uZ b).val := by
  apply (h.restrict (U a ⊓ U b)).appTop_ext
  · rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      morphismRestrict_homOfLE f (U a ⊓ U b) (U a) inf_le_left,
      morphismRestrict_homOfLE f (U a ⊓ U b) (U b) inf_le_right,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, (hspec a).1, (hspec b).1,
      ← pull_valInf_eq_appTop f c (fun k ↦ f ∣_ U k) (fun k ↦ morphismRestrict_ι f (U k)) a b
        (f ∣_ (U a ⊓ U b)) (morphismRestrict_homOfLE f (U a ⊓ U b) (U a) inf_le_left)
        (morphismRestrict_homOfLE f (U a ⊓ U b) (U b) inf_le_right)]
    exact hovX a b
  · rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      morphismRestrict_homOfLE g (U a ⊓ U b) (U a) inf_le_left,
      morphismRestrict_homOfLE g (U a ⊓ U b) (U b) inf_le_right,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, (hspec a).2, (hspec b).2,
      ← pull_valInf_eq_appTop g c (fun k ↦ g ∣_ U k) (fun k ↦ morphismRestrict_ι g (U k)) a b
        (g ∣_ (U a ⊓ U b)) (morphismRestrict_homOfLE g (U a ⊓ U b) (U a) inf_le_left)
        (morphismRestrict_homOfLE g (U a ⊓ U b) (U b) inf_le_right)]
    exact hovY a b

namespace IsGeometricPushout

/-- **Uniqueness of glued line bundles.** Two invertible sheaves on `Z` whose pullbacks to `X`
and `Y` are identified with `(L_X, L_Y)` compatibly with `φ` on `W` are isomorphic. -/
theorem nonempty_iso_of_pullback_compatible (h : IsGeometricPushout i j f g)
    {L_X : X.Modules} {L_Y : Y.Modules}
    (φ : (pullback i).obj L_X ≅ (pullback j).obj L_Y)
    {L₁ L₂ : Z.Modules} [SheafOfModules.isInvertible Z L₁] [SheafOfModules.isInvertible Z L₂]
    {eX₁ : L_X ≅ (pullback f).obj L₁} {eY₁ : L_Y ≅ (pullback g).obj L₁}
    {eX₂ : L_X ≅ (pullback f).obj L₂} {eY₂ : L_Y ≅ (pullback g).obj L₂}
    (h₁ : IsCompatibleGluing h.toCommSq φ L₁ eX₁ eY₁)
    (h₂ : IsCompatibleGluing h.toCommSq φ L₂ eX₂ eY₂) :
    Nonempty (L₁ ≅ L₂) := by
  let αX : (pullback f).obj L₁ ≅ (pullback f).obj L₂ := eX₁.symm ≪≫ eX₂
  let αY : (pullback g).obj L₁ ≅ (pullback g).obj L₂ := eY₁.symm ≪≫ eY₂
  have hα : (pullback i).map αX.hom ≫ (pullbackCompIsoOfCommSq h.toCommSq).hom.app L₂ =
      (pullbackCompIsoOfCommSq h.toCommSq).hom.app L₁ ≫ (pullback j).map αY.hom := by
    rw [← cancel_epi ((pullback i).map eX₁.hom)]
    dsimp only [αX, αY, Iso.trans_hom, Iso.symm_hom]
    rw [← Functor.map_comp_assoc, ← Category.assoc eX₁.hom, Iso.hom_inv_id, Category.id_comp,
      h₂, ← Category.assoc, h₁, Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← Category.assoc eY₁.hom, Iso.hom_inv_id, Category.id_comp]
  obtain ⟨U, hcov, hU₁, hU₂⟩ := exists_common_trivialization_cover L₁ L₂
  let fZ z := (U z).ι
  let D₁ := (qcohPseudofunctor.toDescentData fZ).obj
    ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₁, inferInstance⟩)
  let D₂ := (qcohPseudofunctor.toDescentData fZ).obj
    ((InvertibleSheaf.toQuasicoherent Z).obj ⟨L₂, inferInstance⟩)
  have hinv (z : Z) : SheafOfModules.isInvertible (U z).toScheme (D₂.obj z).obj :=
    @SheafOfModules.isInvertible_pullback _ _ (U z).ι L₂ inferInstance
  let σQ (z : Z) : D₁.obj z ≅ D₂.obj z := ObjectProperty.isoMk _
    (((restrictFunctorIsoPullback (U z).ι).app L₁).symm ≪≫ (hU₁ z).some.symm ≪≫
      (hU₂ z).some ≪≫ (restrictFunctorIsoPullback (U z).ι).app L₂)
  let c := UnitCocycle.ofIso D₁ D₂ σQ hinv
  let hc : D₁ ≅ c.twist D₂ := UnitCocycle.isoTwistOfIso D₁ D₂ σQ hinv
  obtain ⟨uX, huX, hovX⟩ := descentData_twist_iso_units f hinv
    (descentDataComparisonIso f αX σQ hinv)
  obtain ⟨uY, huY, hovY⟩ := descentData_twist_iso_units g hinv
    (descentDataComparisonIso g αY σQ hinv)
  have hagree (z : Z) : (i ∣_ f ⁻¹ᵁ U z).appTop (uX z).val =
      (j.resLE (g ⁻¹ᵁ U z) (i ⁻¹ᵁ f ⁻¹ᵁ U z) (h.toCommSq.preimage_preimage_eq (U z)).le).appTop
        (uY z).val :=
    units_agree_of_pullback_compatible h αX αY hα z ((ObjectProperty.ι _).mapIso (σQ z))
      ((huX z).trans (descentDataComparisonIso_hom_app f αX σQ hinv z))
      ((huY z).trans (descentDataComparisonIso_hom_app g αY σQ hinv z))
  choose uZ huZ_spec _ using fun z ↦
    (h.restrict (U z)).existsUnique_unit_top (uX z) (uY z) (hagree z)
  let ψZ : D₂ ⟶ c.twist D₂ :=
    c.smulToTwistHom D₂ (fun z ↦ (uZ z).val) (cocycle_overlap_of_pullback h c huZ_spec hovX hovY)
  have _ (z : Z) : IsIso (ψZ.hom z) := by
    rw [UnitCocycle.smulToTwistHom_hom]
    exact ⟨⟨ObjectProperty.homMk (globalSectionsSmul (D₂.obj z).obj ↑(uZ z)⁻¹),
      ObjectProperty.hom_ext _ (globalSectionsSmul_units_comp_inv _ _),
      ObjectProperty.hom_ext _ (globalSectionsSmul_units_inv_comp _ _)⟩⟩
  let eD₂ : D₂ ≅ c.twist D₂ := Pseudofunctor.DescentData.isoMk (fun z ↦ asIso (ψZ.hom z)) ψZ.comm
  exact ⟨(ObjectProperty.ι (SheafOfModules.isQuasicoherent Z.ringCatSheaf)).mapIso
    ((qcohPseudofunctor.fullyFaithfulToDescentData fZ
      (Scheme.ofArrows_opens_mem_fpqcTopology U hcov)).preimageIso (hc ≪≫ eD₂.symm))⟩

end IsGeometricPushout

end GluingUniqueness

end TauCeti.AlgebraicGeometry
