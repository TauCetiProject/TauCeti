/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Pullback of morphisms out of a pulled-back module

Let `E` be a sheaf of modules on a scheme `X`, let `g : T ⟶ X` and let `p : g^* E ⟶ M` be a
morphism of modules on `T`. For `h : T' ⟶ T` and `h ≫ g = g'`, the pullback of `p` along `h` can be
read as a morphism `g'^* E ⟶ h^* M` through `g'^* E ≅ h^* g^* E`. This file defines it and proves
its compatibility with identities and composition. If `p` is an epimorphism then so is its pullback,
so this is the pullback of quotients of `g^* E`, used for the functors of points of Grassmannians.
If `p` is an isomorphism then so is its pullback.

The composition law and the formula on sections generalize those for the quotient given by a
morphism to a projective bundle, by Axel Delaval, Jie Xu and Shitan Xu
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.quotientOfMap`).

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.Hom.pullbackOfEq`: the pullback along `h` of a morphism out of
  `g^* E`, as a morphism out of `g'^* E`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.Hom.pullbackOfEq_id` and
  `AlgebraicGeometry.Scheme.Modules.Hom.pullbackOfEq_pullbackOfEq`: pullback along identities and
  composites.
* `AlgebraicGeometry.Scheme.Modules.Hom.pullback_map_comp_pullbackOfEq` and
  `AlgebraicGeometry.Scheme.Modules.Hom.pullbackOfEq_comp_map`: naturality in `E` and in `M`.
* `AlgebraicGeometry.Scheme.Modules.Hom.pullbackOfEq_pullback_map`: the pullback of `g^* φ` for a
  morphism `φ` of modules on `X`.
* `AlgebraicGeometry.Scheme.Modules.Hom.pullbackOfEq_pullbackOfEq_comp`: the pullback of a
  composite `g'^* E ⟶ h^* M ⟶ N`.
* `AlgebraicGeometry.Scheme.Modules.Hom.pullbackOfEq_app_pullbackSectionsLE`: the value of the
  pullback of `p` on the pullback of a section of `E`.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X T T' T'' : Scheme.{u}} {E : X.Modules} {g : T ⟶ X} {g' : T' ⟶ X} {g'' : T'' ⟶ X}
  {h : T' ⟶ T} {h' : T'' ⟶ T'}

namespace Hom

variable {M : T.Modules}

/-- The **pullback along `h` of a morphism `p : g^* E ⟶ M`**, for `h ≫ g = g'`, as a morphism out of
`g'^* E`: the isomorphism `g'^* E ≅ h^* g^* E` followed by `h^* p`. -/
def pullbackOfEq (hg : h ≫ g = g') (p : (pullback g).obj E ⟶ M) :
    (pullback g').obj E ⟶ (pullback h).obj M :=
  (pullbackCongr hg).inv.app E ≫ (pullbackComp h g).inv.app E ≫ (pullback h).map p

/-- The defining formula of `pullbackOfEq`. -/
theorem pullbackOfEq_def (hg : h ≫ g = g') (p : (pullback g).obj E ⟶ M) :
    p.pullbackOfEq hg =
      (pullbackCongr hg).inv.app E ≫ (pullbackComp h g).inv.app E ≫ (pullback h).map p :=
  (rfl)

/-- Over the composite `h ≫ g`, the pullback of `p` is `(h ≫ g)^* E ≅ h^* g^* E` followed by
`h^* p`. -/
@[reassoc]
theorem pullbackOfEq_rfl (p : (pullback g).obj E ⟶ M) :
    p.pullbackOfEq (rfl : h ≫ g = h ≫ g) =
      (pullbackComp h g).inv.app E ≫ (pullback h).map p := by
  simp [pullbackOfEq_def, pullbackCongr_refl]

/-- An equation `p.pullbackOfEq hg ≫ r = s` of morphisms out of `g'^* E`, written as an equation of
morphisms out of `(h ≫ g)^* E`. -/
theorem pullbackOfEq_comp_eq_iff (hg : h ≫ g = g') (p : (pullback g).obj E ⟶ M) {N : T'.Modules}
    (r : (pullback h).obj M ⟶ N) (s : (pullback g').obj E ⟶ N) :
    p.pullbackOfEq hg ≫ r = s ↔
      (pullbackComp h g).inv.app E ≫ (pullback h).map p ≫ r =
        (pullbackCongr hg).hom.app E ≫ s := by
  rw [pullbackOfEq_def, Category.assoc, Category.assoc, ← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom]

/-- The pullback of a quotient is a quotient. -/
instance epi_pullbackOfEq (hg : h ≫ g = g') (p : (pullback g).obj E ⟶ M) [Epi p] :
    Epi (p.pullbackOfEq hg) := by
  rw [pullbackOfEq_def]
  infer_instance

/-- The pullback of an isomorphism is an isomorphism. -/
instance isIso_pullbackOfEq (hg : h ≫ g = g') (p : (pullback g).obj E ⟶ M) [IsIso p] :
    IsIso (p.pullbackOfEq hg) := by
  rw [pullbackOfEq_def]
  infer_instance

/-- The pullback of `p` followed by the pullback of `r` is the pullback of `p ≫ r`. -/
@[reassoc (attr := simp)]
theorem pullbackOfEq_comp_map (hg : h ≫ g = g') (p : (pullback g).obj E ⟶ M) {N : T.Modules}
    (r : M ⟶ N) : p.pullbackOfEq hg ≫ (pullback h).map r = (p ≫ r).pullbackOfEq hg := by
  simp [pullbackOfEq_def]

/-- The pullback along `g'` of `φ : E' ⟶ E` followed by the pullback of `p` is the pullback of
`g^* φ ≫ p`. -/
@[reassoc (attr := simp)]
theorem pullback_map_comp_pullbackOfEq (hg : h ≫ g = g') {E' : X.Modules} (φ : E' ⟶ E)
    (p : (pullback g).obj E ⟶ M) :
    (pullback g').map φ ≫ p.pullbackOfEq hg = ((pullback g).map φ ≫ p).pullbackOfEq hg := by
  subst hg
  have hφ : (pullback (h ≫ g)).map φ ≫ (pullbackComp h g).inv.app E =
      (pullbackComp h g).inv.app E' ≫ (pullback h).map ((pullback g).map φ) :=
    (pullbackComp h g).inv.naturality φ
  rw [pullbackOfEq_rfl, pullbackOfEq_rfl, reassoc_of% hφ, Functor.map_comp]

/-- The pullback along `h` of `g^* φ`, for `φ : E ⟶ E'` on `X`, is `g'^* φ`, through the isomorphism
`h^* g^* E' ≅ g'^* E'`. -/
@[reassoc (attr := simp)]
theorem pullbackOfEq_pullback_map (hg : h ≫ g = g') {E' : X.Modules} (φ : E ⟶ E') :
    Hom.pullbackOfEq hg ((pullback g).map φ) ≫ (pullbackComp h g).hom.app E' ≫
      (pullbackCongr hg).hom.app E' = (pullback g').map φ := by
  subst hg
  have hφ : (pullback h).map ((pullback g).map φ) ≫ (pullbackComp h g).hom.app E' =
      (pullbackComp h g).hom.app E ≫ (pullback (h ≫ g)).map φ :=
    (pullbackComp h g).hom.naturality φ
  rw [pullbackOfEq_rfl, Category.assoc, reassoc_of% hφ, Iso.inv_hom_id_app_assoc]
  simp [pullbackCongr]

/-- The pullback of `p` along the identity is `p`, through the isomorphism `𝟙^* M ≅ M`. -/
@[reassoc (attr := simp)]
theorem pullbackOfEq_id (p : (pullback g).obj E ⟶ M) :
    p.pullbackOfEq (Category.id_comp g) ≫ (pullbackId T).hom.app M = p := by
  have hp : (pullback (𝟙 T)).map p ≫ (pullbackId T).hom.app M =
      (pullbackId T).hom.app ((pullback g).obj E) ≫ p :=
    (pullbackId T).hom.naturality p
  rw [pullbackOfEq_def, Category.assoc, Category.assoc, hp, pseudofunctor_right_unitality_app_assoc]
  simp [pullbackCongr]

/-- The pullback along `h'` of the pullback of `p` along `h` is the pullback of `p` along `h' ≫ h`,
through the isomorphism `h'^* h^* M ≅ (h' ≫ h)^* M`. -/
@[reassoc (attr := simp)]
theorem pullbackOfEq_pullbackOfEq (hg : h ≫ g = g') (hg' : h' ≫ g' = g'')
    (p : (pullback g).obj E ⟶ M) :
    (p.pullbackOfEq hg).pullbackOfEq hg' ≫ (pullbackComp h' h).hom.app M =
      p.pullbackOfEq (h := h' ≫ h) (by rw [Category.assoc, hg, hg']) := by
  subst hg hg'
  have hp : (pullback h').map ((pullback h).map p) ≫ (pullbackComp h' h).hom.app M =
      (pullbackComp h' h).hom.app ((pullback g).obj E) ≫ (pullback (h' ≫ h)).map p :=
    (pullbackComp h' h).hom.naturality p
  simp only [pullbackOfEq_rfl, Functor.map_comp, Category.assoc, hp]
  rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  simp [pullbackOfEq_def, pullbackCongr]

/-- The pullback along `h'` of the pullback of `p` along `h` followed by `r : h^* M ⟶ N` is the
pullback of `p` along `k = h' ≫ h` followed by the pullback of `r` along `h'`. -/
@[reassoc]
theorem pullbackOfEq_pullbackOfEq_comp (hg : h ≫ g = g') (hg' : h' ≫ g' = g'') {k : T'' ⟶ T}
    (hk : h' ≫ h = k) (p : (pullback g).obj E ⟶ M) {N : T'.Modules}
    (r : (pullback h).obj M ⟶ N) :
    (p.pullbackOfEq hg ≫ r).pullbackOfEq hg' =
      p.pullbackOfEq (by rw [← hk, Category.assoc, hg, hg']) ≫ r.pullbackOfEq hk := by
  subst hk
  rw [← pullbackOfEq_pullbackOfEq hg hg', pullbackOfEq_rfl, Category.assoc,
    Iso.hom_inv_id_app_assoc, pullbackOfEq_comp_map]

/-- The pullback of the isomorphism `(𝟙 T)^* M ≅ M` along `h` is the identification of the pullbacks
of `M` along `h ≫ 𝟙 T` and `h`. -/
@[simp]
theorem pullbackOfEq_pullbackId_hom_app {f : T' ⟶ T} (hf : h ≫ 𝟙 T = f) (M : T.Modules) :
    ((pullbackId T).hom.app M).pullbackOfEq hf =
      (pullbackCongr (hf.symm.trans (Category.comp_id h))).hom.app M := by
  subst hf
  rw [pullbackOfEq_rfl, ← pullbackComp_id_hom, Iso.inv_hom_id_app_assoc]

/-- The pullback of `p : g^* E ⟶ M` along `h` sends the pullback along `g'` of a section `s` of `E`
to the pullback along `h` of the value of `p` on the pullback of `s` along `g`. -/
theorem pullbackOfEq_app_pullbackSectionsLE (hg : h ≫ g = g') (p : (pullback g).obj E ⟶ M)
    {U : X.Opens} {V : T.Opens} (hV : V ≤ g ⁻¹ᵁ U) {W : T'.Opens} (hW : W ≤ h ⁻¹ᵁ V)
    (s : Γ(E, U)) :
    (p.pullbackOfEq hg).app W (g'.pullbackSectionsLE E U W
        (by rw [← hg]; exact hW.trans (h.preimage_mono hV)) s) =
      h.pullbackSectionsLE M V W hW (p.app V (g.pullbackSectionsLE E U V hV s)) := by
  subst hg
  rw [pullbackOfEq_rfl]
  exact Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE g E U h V hV p hW s

end Hom

end AlgebraicGeometry.Scheme.Modules
