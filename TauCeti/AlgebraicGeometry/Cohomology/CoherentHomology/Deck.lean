/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.CoherentHomology.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
public import TauCeti.CategoryTheory.Comma.Over.OverClass

/-!
# The deck action on coherent homology

Let `O` be a commutative ring with fraction field `K`, let `X` be a scheme over `O`, let
`f : Y ⟶ X` be a morphism over `Spec O` and let `G` be a sheaf of modules on `X`. An automorphism
`δ` of `Y` over `X` (a deck transformation when `f` is a Galois cover) carries a canonical
isomorphism `δ^* (f^* G) ≅ (δ ≫ f)^* G = f^* G`, so it acts on the cohomology
`Hⁱ(Y, Hom(f^* G, Ωᵈ) ⊗ O/(a))` of the Serre-dual coefficient by pullback, and on the coherent
homology `H_i(Y, f^* G ⊗ O/(a))`, the Matlis dual of that cohomology, by pushforward. This file
constructs these two actions as representations of the automorphism group `Aut (Over.mk f)` and
proves that the action on homology is the contragredient of the action on cohomology,
`⟨δ λ, x⟩ = ⟨λ, δ⁻¹ x⟩`, so that evaluation is invariant: `⟨δ λ, δ x⟩ = ⟨λ, x⟩`.
This is the deck action of Calegari–Geraghty on the homology of a finite étale Galois cover,
through which that homology becomes a module over the group ring of the deck group.

More generally, for morphisms `f₁ : Y₁ ⟶ X` and `f₂ : Y₂ ⟶ X` over `Spec O` and a morphism
`g : Y₁ ⟶ Y₂` over `X`, that is `g ≫ f₂ = f₁`, the file constructs the pullback
`Hⁱ(Y₂, Hom(f₂^* G, Ωᵈ) ⊗ O/(a)) → Hⁱ(Y₁, Hom(f₁^* G, Ωᵈ) ⊗ O/(a))` and its Matlis dual, the
pushforward `H_i(Y₁, f₁^* G ⊗ O/(a)) → H_i(Y₂, f₂^* G ⊗ O/(a))`, which are functorial in `g`
and natural in `G`. The two representations are their restrictions to automorphisms.

## Main definitions

* `CoherentHomology.dualCoefficientPullbackOfCompEq`: the pullback along a morphism over `X`
  on the cohomology of the Serre-dual coefficients of pulled-back sheaves.
* `CoherentHomology.pushforwardOfCompEq`: the pushforward along a morphism over `X` on coherent
  homology with pulled-back coefficients.
* `CoherentHomology.dualCoefficientDeckRepresentation`: the action `δ ↦ (δ⁻¹)^*` of
  `Aut (Over.mk f)` on `Hⁱ(Y, Hom(f^* G, Ωᵈ) ⊗ O/(a))`.
* `CoherentHomology.deckRepresentation`: the action `δ ↦ δ_*` of `Aut (Over.mk f)` on
  `H_i(Y, f^* G ⊗ O/(a))`.

## Main results

* `CoherentHomology.pushforwardOfCompEq_id` and `CoherentHomology.pushforwardOfCompEq_comp`:
  functoriality of the pushforward in the morphism over `X`.
* `CoherentHomology.pushforward_comp_pushforwardOfCompEq`: compatibility of the pushforward with
  the pushforwards to `X`; in particular `pushforward_comp_deckRepresentation`, the pushforward to
  `X` is deck invariant.
* `CoherentHomology.deckRepresentation_apply`: the action on homology is contragredient,
  `⟨δ λ, x⟩ = ⟨λ, δ⁻¹ x⟩`.
* `CoherentHomology.equivLinearMap_deckRepresentation_dualCoefficientDeckRepresentation`:
  evaluation is invariant, `⟨δ λ, δ x⟩ = ⟨λ, x⟩`.
* `CoherentHomology.equivDual_deckRepresentation`: for `a ≠ 0`, under the identification of
  coherent homology with the `O/(a)`-linear dual, the deck action is the contragredient action.
* `CoherentHomology.deckRepresentation_comp_map`: the deck action commutes with the maps induced
  by morphisms of coefficients on `X`.

## References

* [F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018)], Section 7.2, pp. 395–396.
* [F. Calegari and D. Geraghty, *Minimal modularity lifting for non-regular symplectic
  representations*, Duke Math. J. 169 (2020)], Section 7.2, p. 51 of the author manuscript.
-/

public section

noncomputable section

open CategoryTheory MonoidalClosed AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules.CoherentHomology

universe u v

section CompEq

variable {O : Type u} [CommRing O] {X Y₁ Y₂ Y₃ : Scheme.{u}} [X.Over (Spec (.of O))]
  [Y₁.Over (Spec (.of O))] [Y₂.Over (Spec (.of O))] [Y₃.Over (Spec (.of O))] (d : ℕ)
  {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X} {f₃ : Y₃ ⟶ X} [f₁.IsOver (Spec (.of O))]
  [f₂.IsOver (Spec (.of O))] [f₃.IsOver (Spec (.of O))]

/-- The `O`-linear pullback
`Hⁱ(Y₂, Hom(f₂^* G, Ωᵈ_{Y₂/O}) ⊗ O/(a)) → Hⁱ(Y₁, Hom(f₁^* G, Ωᵈ_{Y₁/O}) ⊗ O/(a))` along a
morphism `g : Y₁ ⟶ Y₂` with `g ≫ f₂ = f₁`: the pullback `dualCoefficientPullback` along `g`,
read through the canonical isomorphism `g^* f₂^* G ≅ f₁^* G`. -/
def dualCoefficientPullbackOfCompEq {g : Y₁ ⟶ Y₂} (hg : g ≫ f₂ = f₁) (G : X.Modules) (a : O)
    (i : ℕ) :
    Cohomology (((ihom ((pullback f₂).obj G)).obj
        (differentialForms O (Y₂ ↘ Spec (.of O)) d)).scalarQuotient
        (baseRingToGlobalSections O Y₂ a)) i →ₗ[O]
      Cohomology (((ihom ((pullback f₁).obj G)).obj
          (differentialForms O (Y₁ ↘ Spec (.of O)) d)).scalarQuotient
        (baseRingToGlobalSections O Y₁ a)) i :=
  haveI := homIsOver_of_comp_eq (S := Spec (.of O)) f₂ hg
  dualCoefficientMap d (((pullbackCongr hg).inv.app G ≫ (pullbackComp g f₂).inv.app G)) a i ∘ₗ
    dualCoefficientPullback d g ((pullback f₂).obj G) a i

/-- `dualCoefficientPullbackOfCompEq` is `dualCoefficientPullback` along `g` followed by the map
induced by `f₁^* G ≅ g^* f₂^* G`. -/
theorem dualCoefficientPullbackOfCompEq_def {g : Y₁ ⟶ Y₂} [g.IsOver (Spec (.of O))]
    (hg : g ≫ f₂ = f₁) (G : X.Modules) (a : O) (i : ℕ) :
    dualCoefficientPullbackOfCompEq d hg G a i =
      dualCoefficientMap d (((pullbackCongr hg).inv.app G ≫ (pullbackComp g f₂).inv.app G)) a i ∘ₗ
        dualCoefficientPullback d g ((pullback f₂).obj G) a i :=
  (rfl)

/-- `dualCoefficientPullbackOfCompEq` is natural in the coefficient `G`. -/
theorem dualCoefficientPullbackOfCompEq_dualCoefficientMap {g : Y₁ ⟶ Y₂} (hg : g ≫ f₂ = f₁)
    {G G' : X.Modules} (φ : G ⟶ G') (a : O) (i : ℕ) (x) :
    dualCoefficientPullbackOfCompEq d hg G a i (dualCoefficientMap d ((pullback f₂).map φ) a i x) =
      dualCoefficientMap d ((pullback f₁).map φ) a i
        (dualCoefficientPullbackOfCompEq d hg G' a i x) := by
  have := homIsOver_of_comp_eq (S := Spec (.of O)) f₂ hg
  have hnat : (pullback f₁).map φ ≫ (pullbackCongr hg).inv.app G' ≫
      (pullbackComp g f₂).inv.app G' =
      ((pullbackCongr hg).inv.app G ≫ (pullbackComp g f₂).inv.app G) ≫
        (pullback g).map ((pullback f₂).map φ) := by
    simp
  rw [dualCoefficientPullbackOfCompEq_def, dualCoefficientPullbackOfCompEq_def,
    LinearMap.comp_apply, LinearMap.comp_apply, dualCoefficientPullback_dualCoefficientMap,
    ← dualCoefficientMap_comp_apply, ← hnat, dualCoefficientMap_comp_apply]

/-- **The pullback along the identity** is the identity. -/
@[simp]
theorem dualCoefficientPullbackOfCompEq_id (G : X.Modules) (a : O) (i : ℕ) :
    dualCoefficientPullbackOfCompEq d (Category.id_comp f₁) G a i = LinearMap.id := by
  ext x
  simp [dualCoefficientPullbackOfCompEq_def, ← dualCoefficientMap_comp_apply,
    pullbackCongr_inv_app_comp_pullbackComp_inv_app_id]

/-- **The pullback is functorial**: pulling back along `g ≫ h` is pulling back along `h` and
then along `g`. -/
theorem dualCoefficientPullbackOfCompEq_comp {g : Y₁ ⟶ Y₂} {h : Y₂ ⟶ Y₃} (hg : g ≫ f₂ = f₁)
    (hh : h ≫ f₃ = f₂) (G : X.Modules) (a : O) (i : ℕ) :
    dualCoefficientPullbackOfCompEq d (by rw [Category.assoc, hh, hg] : (g ≫ h) ≫ f₃ = f₁) G a i =
      dualCoefficientPullbackOfCompEq d hg G a i ∘ₗ
        dualCoefficientPullbackOfCompEq d hh G a i := by
  have := homIsOver_of_comp_eq (S := Spec (.of O)) f₂ hg
  have := homIsOver_of_comp_eq (S := Spec (.of O)) f₃ hh
  ext x
  -- Rewrite the identification for `g ≫ h` by the cocycle condition, cancel
  -- `g^* h^* ≅ (g ≫ h)^*` against the same isomorphism in the pullback along `g ≫ h`, and move
  -- the identification for `h` past the pullback along `g`.
  rw [dualCoefficientPullbackOfCompEq_def, LinearMap.comp_apply, dualCoefficientPullback_comp_apply,
    pullbackCongr_inv_app_comp_pullbackComp_inv_app_comp hg hh, ← dualCoefficientMap_comp_apply,
    LinearMap.comp_apply, dualCoefficientPullbackOfCompEq_def, dualCoefficientPullbackOfCompEq_def,
    LinearMap.comp_apply, LinearMap.comp_apply, dualCoefficientPullback_dualCoefficientMap]
  simp

/-- **The pullback is compatible with the projections to `X`**: pulling back from `X` to `Y₂` along
`f₂` and then along `g` is pulling back along `f₁`. -/
theorem dualCoefficientPullbackOfCompEq_comp_dualCoefficientPullback {g : Y₁ ⟶ Y₂}
    (hg : g ≫ f₂ = f₁) (G : X.Modules) (a : O) (i : ℕ) :
    dualCoefficientPullbackOfCompEq d hg G a i ∘ₗ dualCoefficientPullback d f₂ G a i =
      dualCoefficientPullback d f₁ G a i := by
  have := homIsOver_of_comp_eq (S := Spec (.of O)) f₂ hg
  subst hg
  ext x
  simp [dualCoefficientPullbackOfCompEq_def, dualCoefficientPullback_comp_apply, pullbackCongr]

variable (K : Type v) [CommRing K] [Algebra O K]

/-- The **pushforward on coherent homology** along a morphism `g : Y₁ ⟶ Y₂` with
`g ≫ f₂ = f₁`: the map `H_i(Y₁, f₁^* G ⊗ O/(a)) → H_i(Y₂, f₂^* G ⊗ O/(a))`, the pushforward along
`g` read through the canonical isomorphism `f₁^* G ≅ g^* f₂^* G`. -/
def pushforwardOfCompEq {g : Y₁ ⟶ Y₂} (hg : g ≫ f₂ = f₁) (G : X.Modules) (a : O) (i : ℕ) :
    CoherentHomology O K d ((pullback f₁).obj G) a i →ₗ[O]
      CoherentHomology O K d ((pullback f₂).obj G) a i :=
  haveI := homIsOver_of_comp_eq (S := Spec (.of O)) f₂ hg
  pushforward d K g ((pullback f₂).obj G) a i ∘ₗ
    map K d (((pullbackCongr hg).inv.app G ≫ (pullbackComp g f₂).inv.app G)) a i

/-- `pushforwardOfCompEq` is the map induced by `f₁^* G ≅ g^* f₂^* G` followed by `pushforward`
along `g`. -/
theorem pushforwardOfCompEq_def {g : Y₁ ⟶ Y₂} [g.IsOver (Spec (.of O))] (hg : g ≫ f₂ = f₁)
    (G : X.Modules) (a : O) (i : ℕ) :
    pushforwardOfCompEq d K hg G a i =
      pushforward d K g ((pullback f₂).obj G) a i ∘ₗ
        map K d (((pullbackCongr hg).inv.app G ≫ (pullbackComp g f₂).inv.app G)) a i :=
  (rfl)

/-- **Pushforward and pullback are adjoint under evaluation**: `⟨g_* λ, x⟩ = ⟨λ, g^* x⟩`. -/
@[simp]
theorem pushforwardOfCompEq_apply {g : Y₁ ⟶ Y₂} (hg : g ≫ f₂ = f₁) (G : X.Modules) (a : O)
    (i : ℕ) (l : CoherentHomology O K d ((pullback f₁).obj G) a i) (x) :
    MatlisDual.equivLinearMap _ _ _ (pushforwardOfCompEq d K hg G a i l) x =
      MatlisDual.equivLinearMap _ _ _ l (dualCoefficientPullbackOfCompEq d hg G a i x) := by
  have := homIsOver_of_comp_eq (S := Spec (.of O)) f₂ hg
  simp [pushforwardOfCompEq_def, dualCoefficientPullbackOfCompEq_def]

/-- **The pushforward is natural in the coefficient**: for `φ : G ⟶ G'` on `X`, it commutes with
the maps induced by `f₁^* φ` and `f₂^* φ`. -/
theorem pushforwardOfCompEq_comp_map {g : Y₁ ⟶ Y₂} (hg : g ≫ f₂ = f₁) {G G' : X.Modules}
    (φ : G ⟶ G') (a : O) (i : ℕ) :
    pushforwardOfCompEq d K hg G' a i ∘ₗ map K d ((pullback f₁).map φ) a i =
      map K d ((pullback f₂).map φ) a i ∘ₗ pushforwardOfCompEq d K hg G a i := by
  ext l x
  simp [dualCoefficientPullbackOfCompEq_dualCoefficientMap]

/-- **The pushforward along the identity** is the identity. -/
@[simp]
theorem pushforwardOfCompEq_id (G : X.Modules) (a : O) (i : ℕ) :
    pushforwardOfCompEq d K (Category.id_comp f₁) G a i = LinearMap.id := by
  ext l x
  simp

/-- **The pushforward is functorial**: pushing forward along `g ≫ h` is pushing forward along `g`
and then along `h`. -/
theorem pushforwardOfCompEq_comp {g : Y₁ ⟶ Y₂} {h : Y₂ ⟶ Y₃} (hg : g ≫ f₂ = f₁)
    (hh : h ≫ f₃ = f₂) (G : X.Modules) (a : O) (i : ℕ) :
    pushforwardOfCompEq d K (by rw [Category.assoc, hh, hg] : (g ≫ h) ≫ f₃ = f₁) G a i =
      pushforwardOfCompEq d K hh G a i ∘ₗ pushforwardOfCompEq d K hg G a i := by
  ext l x
  simp [dualCoefficientPullbackOfCompEq_comp d hg hh]

/-- **The pushforward is compatible with the projections to `X`**: pushing forward from `Y₁` to
`Y₂` along `g` and then to `X` along `f₂` is pushing forward along `f₁`. -/
theorem pushforward_comp_pushforwardOfCompEq {g : Y₁ ⟶ Y₂} (hg : g ≫ f₂ = f₁) (G : X.Modules)
    (a : O) (i : ℕ) :
    pushforward d K f₂ G a i ∘ₗ pushforwardOfCompEq d K hg G a i = pushforward d K f₁ G a i := by
  ext l x
  simp [← dualCoefficientPullbackOfCompEq_comp_dualCoefficientPullback d hg]

end CompEq

section Deck

variable {O : Type u} [CommRing O] {X Y : Scheme.{u}} [X.Over (Spec (.of O))]
  [Y.Over (Spec (.of O))] (d : ℕ) (K : Type v) [CommRing K] [Algebra O K] (f : Y ⟶ X)
  [f.IsOver (Spec (.of O))]

/-- The **deck action on the cohomology of the Serre-dual coefficient**: the representation of the
group of automorphisms of `Y` over `X` on `Hⁱ(Y, Hom(f^* G, Ωᵈ_{Y/O}) ⊗ O/(a))` in which `δ` acts
by pullback along `δ⁻¹`. -/
def dualCoefficientDeckRepresentation (G : X.Modules) (a : O) (i : ℕ) :
    Representation O (Aut (Over.mk f))
      (Cohomology (((ihom ((pullback f).obj G)).obj
          (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
        (baseRingToGlobalSections O Y a)) i) where
  toFun δ := dualCoefficientPullbackOfCompEq (Y₁ := Y) (Y₂ := Y) (f₁ := f) (f₂ := f) d
    (Over.w δ.asIso.inv) G a i
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' δ ε := by
    simp only [Aut.mul_asIso, Iso.trans_inv, Over.comp_left, Module.End.mul_eq_comp]
    exact dualCoefficientPullbackOfCompEq_comp (Y₁ := Y) (Y₂ := Y) (Y₃ := Y) (f₁ := f) (f₂ := f)
      (f₃ := f) d (Over.w δ.asIso.inv) (Over.w ε.asIso.inv) G a i

/-- An automorphism `δ` of `Y` over `X` acts on `Hⁱ(Y, Hom(f^* G, Ωᵈ_{Y/O}) ⊗ O/(a))` by pullback
along `δ⁻¹`. -/
theorem dualCoefficientDeckRepresentation_apply (G : X.Modules) (a : O) (i : ℕ)
    (δ : Aut (Over.mk f)) (x) :
    dualCoefficientDeckRepresentation d f G a i δ x =
      dualCoefficientPullbackOfCompEq (Y₁ := Y) (Y₂ := Y) (f₁ := f) (f₂ := f) d
        (Over.w δ.asIso.inv) G a i x :=
  (rfl)

/-- The deck action on the cohomology of the Serre-dual coefficient commutes with the maps induced
by morphisms of coefficients on `X`. -/
theorem dualCoefficientDeckRepresentation_dualCoefficientMap {G G' : X.Modules} (φ : G ⟶ G')
    (a : O) (i : ℕ) (δ : Aut (Over.mk f)) (x) :
    dualCoefficientDeckRepresentation d f G a i δ
        (dualCoefficientMap d ((pullback f).map φ) a i x) =
      dualCoefficientMap d ((pullback f).map φ) a i
        (dualCoefficientDeckRepresentation d f G' a i δ x) :=
  dualCoefficientPullbackOfCompEq_dualCoefficientMap d _ φ a i x

/-- **The pullback from `X` is deck invariant**: the deck action fixes the image of
`Hⁱ(X, Hom(G, Ωᵈ) ⊗ O/(a)) → Hⁱ(Y, Hom(f^* G, Ωᵈ) ⊗ O/(a))`. -/
theorem dualCoefficientDeckRepresentation_comp_dualCoefficientPullback (G : X.Modules) (a : O)
    (i : ℕ) (δ : Aut (Over.mk f)) :
    dualCoefficientDeckRepresentation d f G a i δ ∘ₗ dualCoefficientPullback d f G a i =
      dualCoefficientPullback d f G a i :=
  dualCoefficientPullbackOfCompEq_comp_dualCoefficientPullback d _ G a i

/-- The **deck action on coherent homology**: the representation of the group of automorphisms of
`Y` over `X` on `H_i(Y, f^* G ⊗ O/(a))` in which `δ` acts by pushforward along `δ`. By
`deckRepresentation_apply` it is the contragredient of `dualCoefficientDeckRepresentation`. -/
def deckRepresentation (G : X.Modules) (a : O) (i : ℕ) :
    Representation O (Aut (Over.mk f)) (CoherentHomology O K d ((pullback f).obj G) a i) where
  toFun δ := pushforwardOfCompEq (Y₁ := Y) (Y₂ := Y) (f₁ := f) (f₂ := f) d K
    (Over.w δ.asIso.hom) G a i
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' δ ε := by
    simp only [Aut.mul_asIso, Iso.trans_hom, Over.comp_left, Module.End.mul_eq_comp]
    exact pushforwardOfCompEq_comp (Y₁ := Y) (Y₂ := Y) (Y₃ := Y) (f₁ := f) (f₂ := f) (f₃ := f) d K
      (Over.w ε.asIso.hom) (Over.w δ.asIso.hom) G a i

/-- An automorphism `δ` of `Y` over `X` acts on `H_i(Y, f^* G ⊗ O/(a))` by pushforward along
`δ`. -/
theorem deckRepresentation_eq_pushforwardOfCompEq (G : X.Modules) (a : O) (i : ℕ)
    (δ : Aut (Over.mk f)) :
    deckRepresentation d K f G a i δ =
      pushforwardOfCompEq (Y₁ := Y) (Y₂ := Y) (f₁ := f) (f₂ := f) d K (Over.w δ.asIso.hom) G a i :=
  (rfl)

/-- **The deck action on coherent homology is contragredient**: `⟨δ λ, x⟩ = ⟨λ, δ⁻¹ x⟩`. -/
@[simp]
theorem deckRepresentation_apply (G : X.Modules) (a : O) (i : ℕ) (δ : Aut (Over.mk f))
    (l : CoherentHomology O K d ((pullback f).obj G) a i) (x) :
    MatlisDual.equivLinearMap _ _ _ (deckRepresentation d K f G a i δ l) x =
      MatlisDual.equivLinearMap _ _ _ l (dualCoefficientDeckRepresentation d f G a i δ⁻¹ x) := by
  simp [deckRepresentation_eq_pushforwardOfCompEq, dualCoefficientDeckRepresentation_apply]

/-- **Evaluation is invariant under the deck action**: `⟨δ λ, δ x⟩ = ⟨λ, x⟩`. -/
theorem equivLinearMap_deckRepresentation_dualCoefficientDeckRepresentation (G : X.Modules)
    (a : O) (i : ℕ) (δ : Aut (Over.mk f)) (l : CoherentHomology O K d ((pullback f).obj G) a i)
    (x) :
    MatlisDual.equivLinearMap _ _ _ (deckRepresentation d K f G a i δ l)
        (dualCoefficientDeckRepresentation d f G a i δ x) =
      MatlisDual.equivLinearMap _ _ _ l x := by
  rw [deckRepresentation_apply, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self]

/-- The deck action on coherent homology commutes with the maps induced by morphisms of
coefficients on `X`. -/
theorem deckRepresentation_comp_map {G G' : X.Modules} (φ : G ⟶ G') (a : O) (i : ℕ)
    (δ : Aut (Over.mk f)) :
    deckRepresentation d K f G' a i δ ∘ₗ map K d ((pullback f).map φ) a i =
      map K d ((pullback f).map φ) a i ∘ₗ deckRepresentation d K f G a i δ :=
  pushforwardOfCompEq_comp_map d K _ φ a i

/-- **The pushforward to `X` is deck invariant**: `f_* (δ λ) = f_* λ`. -/
theorem pushforward_comp_deckRepresentation (G : X.Modules) (a : O) (i : ℕ)
    (δ : Aut (Over.mk f)) :
    pushforward d K f G a i ∘ₗ deckRepresentation d K f G a i δ = pushforward d K f G a i :=
  pushforward_comp_pushforwardOfCompEq d K _ G a i

end Deck

section EquivDual

variable {O : Type u} [CommRing O] (K : Type v) [Field K] [Algebra O K] [IsFractionRing O K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of O))] [Y.Over (Spec (.of O))] (d : ℕ) (f : Y ⟶ X)
  [f.IsOver (Spec (.of O))]

/-- **The deck action on the `O/(a)`-linear dual is contragredient**: for `a ≠ 0`, under the
identification `equivDual` of coherent homology with the `O/(a)`-linear dual of
`Hⁱ(Y, Hom(f^* G, Ωᵈ_{Y/O}) ⊗ O/(a))`, the action of `δ` is precomposition with the action of
`δ⁻¹` on that cohomology. -/
theorem equivDual_deckRepresentation (G : X.Modules) {a : O} (ha : a ≠ 0) (i : ℕ)
    (δ : Aut (Over.mk f)) (l : CoherentHomology O K d ((pullback f).obj G) a i) :
    equivDual K d ((pullback f).obj G) ha i (deckRepresentation d K f G a i δ l) =
      equivDual K d ((pullback f).obj G) ha i l ∘ₗ
        (dualCoefficientDeckRepresentation d f G a i δ⁻¹).extendScalarsOfSurjective
          Ideal.Quotient.mk_surjective := by
  ext x
  apply divQuotient_injective (K := K) ha
  simp

end EquivDual

end AlgebraicGeometry.Scheme.Modules.CoherentHomology
