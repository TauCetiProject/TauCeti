/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.LastBundle

/-!
# Deformations of global shtukas are deformations of their modifications

Let `k` be a finite field with `q` elements and let `i : S₀ ⟶ S` be the inclusion of a closed
subscheme over `k` whose ideal sheaf `I` satisfies `I ^ q = 0`. The `q`-power Frobenius of `S`
factors as `r ≫ i` with `r : S ⟶ S₀`, and `i ≫ r` is the `q`-power Frobenius of `S₀`
(`AlgebraicGeometry.Scheme.exists_comp_eq_qPowerFrobeniusOver_pow`).

Let `E₀ ⤳ ⋯ ⤳ E_m` with `(Frob_S × id_X)^* E₀ ≅ E_m` be a global shtuka on `X` over `S`. Its last
bundle is the pullback along `r × id_X` of the restriction of `E₀` to `S₀ × X`
(`TauCeti.AlgebraicGeometry.GlobalShtuka.lastBundleIso`), so it is known once the shtuka is known
over `S₀`. This is the infinitesimal form of the vanishing of the derivative of Frobenius.

Therefore a global shtuka over `S` is the same as a global shtuka over `S₀` together with an
extension to `S` of its chain of modifications in which the last bundle is the given one
(`TauCeti.AlgebraicGeometry.GlobalShtuka.isEquivalence_toDeformationDatum`). The Frobenius
isomorphism does not appear in the extension problem. The scheme `X` is arbitrary here.

This is motivated by the statement that the Beilinson--Drinfeld Grassmannian is a local model of the
stack of shtukas on a curve. Points of the iterated Grassmannian are chains of modifications with a
trivialization of the last bundle. So if `X` is a curve and the prescribed last bundle is
trivialized, which in general is possible only locally, the extensions with this last bundle are
deformations of such a point. The Grassmannian is not used in this file.

Only the two factorizations of Frobenius are used, so the results are stated for morphisms `i` and
`r` with these properties.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.lastBundleIso`: the last bundle of a shtuka over `S` in
  terms of the restriction of its first bundle to `S₀`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.DeformationDatum`: shtukas over `S₀` with an extension of
  the chain of modifications to `S` that has the prescribed last bundle;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.toDeformationDatum`, and
  `TauCeti.AlgebraicGeometry.GlobalShtuka.isEquivalence_toDeformationDatum`: shtukas over `S` are
  equivalent to deformation data;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.exists_baseChange_iso_iff`: a shtuka over `S₀` extends to
  `S` exactly when its chain extends compatibly with the prescribed last bundle.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Proposition 2.8.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank frobeniusTwistIsoOfComp
  frobeniusBaseChangeIso_hom_app_comp_map_frobeniusTwistIsoOfComp_hom_app)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S₀ : Over (Spec (.of k))} {ha : Nat.card k = p ^ a}
  {I I₀ : Type*} [Fintype I] [Fintype I₀] {m n : ℕ}
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {c₀ : I₀ → Fin m} {x₀ : I₀ → (S₀ ⟶ Over.mk f)}
  {i : S₀ ⟶ S} {r : S ⟶ S₀}

section LastBundle

variable (hr : r ≫ i = qPowerFrobeniusOver k a ha S)

/-- If the `q`-power Frobenius of `S` is a composite `r ≫ i` with `i : S₀ ⟶ S`, the last bundle of a
global shtuka over `S` is the pullback along `r × id_X` of the restriction of its first bundle along
`i × id_X`. -/
def lastBundleIso (E : GlobalShtuka ha c n x) :
    (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).obj
        ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).obj (E.chain.bundle 0).obj) ≅
      (E.chain.bundle (Fin.last m)).obj :=
  ((frobeniusTwistIsoOfComp f hr).app _).symm ≪≫ E.frobeniusIso

/-- The isomorphism `lastBundleIso` is the Frobenius isomorphism, up to the description of the
Frobenius twist as a pullback along `i × id_X` and `r × id_X`. -/
@[reassoc (attr := simp)]
theorem frobeniusTwistIsoOfComp_hom_app_comp_lastBundleIso_hom (E : GlobalShtuka ha c n x) :
    (frobeniusTwistIsoOfComp f hr).hom.app (E.chain.bundle 0).obj ≫ (lastBundleIso hr E).hom =
      E.frobeniusIso.hom := by
  rw [lastBundleIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.hom_inv_id_app_assoc]

/-- A morphism of the chains of two shtukas commutes with the Frobenius isomorphisms exactly when it
commutes with the isomorphisms `lastBundleIso`. -/
theorem lastBundleIso_hom_comp_eq_iff {E F : GlobalShtuka ha c n x} (φ : E.chain ⟶ F.chain) :
    (lastBundleIso hr E).hom ≫ φ.app (Fin.last m) =
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).map
          ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map (φ.app 0)) ≫
            (lastBundleIso hr F).hom ↔
      E.frobeniusIso.hom ≫ φ.app (Fin.last m) =
        (FiniteLocallyFreeSheaf.frobeniusTwist f S ha).map (φ.app 0) ≫ F.frobeniusIso.hom := by
  have h := (frobeniusTwistIsoOfComp f hr).hom.naturality (φ.app 0)
  rw [← cancel_epi ((frobeniusTwistIsoOfComp f hr).hom.app (E.chain.bundle 0).obj),
    frobeniusTwistIsoOfComp_hom_app_comp_lastBundleIso_hom_assoc,
    ← frobeniusTwistIsoOfComp_hom_app_comp_lastBundleIso_hom hr F, reassoc_of% h]

/-- The isomorphism `lastBundleIso` is natural in the shtuka. -/
@[reassoc]
theorem lastBundleIso_hom_naturality {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).map
        ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map (φ.hom.hom.app 0)) ≫
          (lastBundleIso hr F).hom =
      (lastBundleIso hr E).hom ≫ φ.hom.hom.app (Fin.last m) :=
  ((lastBundleIso_hom_comp_eq_iff hr φ.hom.hom).mpr (frobeniusIso_hom_app_last φ)).symm

/-- Let both composites of `i` and `r` be the `q`-power Frobenius morphisms. Then `lastBundleIso`
commutes with base change along `i`. -/
theorem lastBundleIso_baseChange_hom (hi : i ≫ r = qPowerFrobeniusOver k a ha S₀)
    (h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j)
    (E : GlobalShtuka ha c n x) :
    (lastBundleIso hi ((baseChange i h).obj E)).hom =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map (lastBundleIso hr E).hom := by
  have h₁ := frobeniusBaseChangeIso_hom_app_comp_map_frobeniusTwistIsoOfComp_hom_app hr hi
    (E.chain.bundle 0).obj
  have h₂ := congrArg (FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map
    (frobeniusTwistIsoOfComp_hom_app_comp_lastBundleIso_hom hr E)
  rw [CategoryTheory.Functor.map_comp] at h₂
  -- The bundles of the base change are the pullbacks of the bundles, by definition.
  refine (cancel_epi ((frobeniusTwistIsoOfComp f hi).hom.app
    ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).obj (E.chain.bundle 0).obj))).mp ?_
  refine (frobeniusTwistIsoOfComp_hom_app_comp_lastBundleIso_hom hi _).trans ?_
  rw [baseChange_obj_frobeniusIso]
  exact (congrArg (_ ≫ ·) h₂.symm).trans ((reassoc_of% h₁) _)

/-- Let `φ` be a morphism over `S₀` between the base changes of two global shtukas over `S`, and let
`u` be a morphism of their chains over `S` which restricts to `φ`. If `u` is the morphism prescribed
by `φ` on the last bundle, it is a morphism of global shtukas over `S`. -/
theorem exists_hom_of_baseChange
    (h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j)
    {E F : GlobalShtuka ha c n x} (φ : (baseChange i h).obj E ⟶ (baseChange i h).obj F)
    (u : E.chain ⟶ F.chain)
    (h₁ : φ.hom.hom = (ModificationChain.pullback (baseChangeMap f i) h).map u)
    (h₂ : (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).map (φ.hom.hom.app 0) ≫
      (lastBundleIso hr F).hom = (lastBundleIso hr E).hom ≫ u.app (Fin.last m)) :
    ∃ ψ : E ⟶ F, ψ.hom.hom = u ∧ (baseChange i h).map ψ = φ := by
  rw [h₁] at h₂
  refine ⟨homMk u ((lastBundleIso_hom_comp_eq_iff hr u).mp h₂.symm), homMk_hom_hom _ _,
    (forget ha c₀ n x₀).map_injective ?_⟩
  rw [forget_map, forget_map, baseChange_map_hom_hom, homMk_hom_hom, h₁]

end LastBundle

section DeformationDatum

/-- The functor sending a global shtuka over `S₀` to its chain of modifications and the pullback of
its first bundle along `r × id_X`, a bundle on `S × X`. By `lastBundleIso` this bundle is an
extension to `S` of the last bundle of the shtuka. -/
-- Exposed, since the components of its values are used as chains and bundles below.
@[expose]
def toLastBundleExtension (hi : i ≫ r = qPowerFrobeniusOver k a ha S₀) :
    GlobalShtuka ha c₀ n x₀ ⥤
      ModificationChain.LastBundleExtension n (legsCompl c₀ x₀) (baseChangeMap f i) :=
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    { fst := forget ha c₀ n x₀
      snd := forget ha c₀ n x₀ ⋙ ModificationChain.bundleFunctor n _ 0 ⋙
        FixedRank.toFiniteLocallyFree _ n ⋙ FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)
      iso := (NatIso.ofComponents (lastBundleIso hi) (lastBundleIso_hom_naturality hi)).symm }

@[simp] theorem toLastBundleExtension_obj_fst (hi : i ≫ r = qPowerFrobeniusOver k a ha S₀)
    (E : GlobalShtuka ha c₀ n x₀) : ((toLastBundleExtension hi).obj E).fst = E.chain := (rfl)

@[simp] theorem toLastBundleExtension_obj_snd (hi : i ≫ r = qPowerFrobeniusOver k a ha S₀)
    (E : GlobalShtuka ha c₀ n x₀) : ((toLastBundleExtension hi).obj E).snd =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).obj (E.chain.bundle 0).obj := (rfl)

@[simp] theorem toLastBundleExtension_obj_iso (hi : i ≫ r = qPowerFrobeniusOver k a ha S₀)
    (E : GlobalShtuka ha c₀ n x₀) :
    ((toLastBundleExtension hi).obj E).iso = (lastBundleIso hi E).symm := (rfl)

@[simp] theorem toLastBundleExtension_map_fst (hi : i ≫ r = qPowerFrobeniusOver k a ha S₀)
    {E F : GlobalShtuka ha c₀ n x₀} (φ : E ⟶ F) :
    ((toLastBundleExtension hi).map φ).fst = φ.hom.hom := (rfl)

@[simp] theorem toLastBundleExtension_map_snd (hi : i ≫ r = qPowerFrobeniusOver k a ha S₀)
    {E F : GlobalShtuka ha c₀ n x₀} (φ : E ⟶ F) :
    ((toLastBundleExtension hi).map φ).snd =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).map (φ.hom.hom.app 0) := (rfl)

/-- **Deformation data.** Let `i : S₀ ⟶ S` and `r : S ⟶ S₀` have the `q`-power Frobenius morphisms
as composites. A deformation datum consists of a global shtuka `E₀ ⤳ ⋯ ⤳ E_m` over `S₀`, a chain of
modifications `C₀ ⤳ ⋯ ⤳ C_m` on `S × X`, an isomorphism of the chain of the shtuka with the
restriction of `C`, and an isomorphism of `C_m` with the pullback of `E₀` along `r × id_X`,
compatible over `S₀`. There is no Frobenius isomorphism on `S × X` in these data. -/
abbrev DeformationDatum (h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j)
    (hi : i ≫ r = qPowerFrobeniusOver k a ha S₀) :=
  CategoricalPullback (toLastBundleExtension (n := n) hi)
    (ModificationChain.pullbackWithLast (n := n) (baseChangeMap f i) h)

namespace DeformationDatum

variable {h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j}
  {hi : i ≫ r = qPowerFrobeniusOver k a ha S₀}

/-- The isomorphism of the chain of the shtuka over `S₀` with the restriction of the chain over `S`
in a deformation datum. -/
def chainIso (D : DeformationDatum (n := n) h hi) :
    D.fst.chain ≅ (ModificationChain.pullback (baseChangeMap f i) h).obj D.snd :=
  (CategoricalPullback.π₁ _ _).mapIso D.iso

/-- The isomorphism of the pullback along `r × id_X` of the first bundle of the shtuka over `S₀`
with the last bundle of the chain over `S` in a deformation datum. -/
def lastIso (D : DeformationDatum (n := n) h hi) :
    (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).obj (D.fst.chain.bundle 0).obj ≅
      (D.snd.bundle (Fin.last m)).obj :=
  (CategoricalPullback.π₂ _ _).mapIso D.iso

/-! The next four lemmas compute `chainIso` and `lastIso` for data given by their fields. They are
not `simp` lemmas, since the results below are stated in terms of `chainIso` and `lastIso`. -/

theorem chainIso_hom (D : DeformationDatum (n := n) h hi) : D.chainIso.hom = D.iso.hom.fst := (rfl)

theorem chainIso_inv (D : DeformationDatum (n := n) h hi) : D.chainIso.inv = D.iso.inv.fst := (rfl)

theorem lastIso_hom (D : DeformationDatum (n := n) h hi) : D.lastIso.hom = D.iso.hom.snd := (rfl)

theorem lastIso_inv (D : DeformationDatum (n := n) h hi) : D.lastIso.inv = D.iso.inv.snd := (rfl)

/-- The two isomorphisms of a deformation datum agree on the restriction of the last bundle. -/
@[reassoc]
theorem lastBundleIso_hom_comp_chainIso_hom_app_last (D : DeformationDatum (n := n) h hi) :
    (lastBundleIso hi D.fst).hom ≫ D.chainIso.hom.app (Fin.last m) =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map D.lastIso.hom :=
  -- The isomorphisms of `toLastBundleExtension` and `pullbackWithLast` are
  -- `(lastBundleIso hi D.fst).symm` and `Iso.refl _`, by definition.
  (Iso.eq_inv_comp _).mp ((Category.comp_id _).symm.trans D.iso.hom.w)

/-- A deformation datum from a shtuka `E` over `S₀`, a chain `C` on `S × X`, an isomorphism `u` of
the chain of `E` with the restriction of `C` and a compatible isomorphism `v` of the last bundle of
`C` with the prescribed bundle. -/
-- Exposed, since its shtuka and its chain are `E` and `C` by definition.
@[expose]
def mk (E : GlobalShtuka ha c₀ n x₀) (C : ModificationChain n (legsCompl c x))
    (u : E.chain ≅ (ModificationChain.pullback (baseChangeMap f i) h).obj C)
    (v : (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).obj (E.chain.bundle 0).obj ≅
      (C.bundle (Fin.last m)).obj)
    (w : (lastBundleIso hi E).hom ≫ u.hom.app (Fin.last m) =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map v.hom) :
    DeformationDatum (n := n) h hi where
  fst := E
  snd := C
  iso := CategoricalPullback.mkIso u v
    -- The isomorphisms of `toLastBundleExtension` and `pullbackWithLast` are
    -- `(lastBundleIso hi E).symm` and `Iso.refl _`, by definition.
    ((Category.comp_id _).trans ((Iso.eq_inv_comp _).mpr w))

section mk

variable (E : GlobalShtuka ha c₀ n x₀) (C : ModificationChain n (legsCompl c x))
  (u : E.chain ≅ (ModificationChain.pullback (baseChangeMap f i) h).obj C)
  (v : (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).obj (E.chain.bundle 0).obj ≅
    (C.bundle (Fin.last m)).obj)
  (w : (lastBundleIso hi E).hom ≫ u.hom.app (Fin.last m) =
    (FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map v.hom)

@[simp] theorem mk_fst : (mk E C u v w).fst = E := (rfl)

@[simp] theorem mk_snd : (mk E C u v w).snd = C := (rfl)

@[simp] theorem mk_chainIso : (mk E C u v w).chainIso = u := Iso.ext (rfl)

@[simp] theorem mk_lastIso : (mk E C u v w).lastIso = v := Iso.ext (rfl)

end mk

/-- The first component of a morphism of deformation data commutes with the restriction of the
second. -/
@[reassoc]
theorem hom_comp_chainIso_hom {D D' : DeformationDatum (n := n) h hi} (φ : D ⟶ D') :
    φ.fst.hom.hom ≫ D'.chainIso.hom =
      D.chainIso.hom ≫ (ModificationChain.pullback (baseChangeMap f i) h).map φ.snd := by
  rw [chainIso_hom, chainIso_hom, ← toLastBundleExtension_map_fst hi,
    ← ModificationChain.pullbackWithLast_map_fst]
  -- This is the first component of `φ.w`: the objects in the composites are the first components of
  -- the values of the two functors, which are the chains above by definition.
  exact congr(($φ.w).fst)

/-- On the last bundle, the second component of a morphism of deformation data is determined by the
first component. -/
@[reassoc]
theorem map_hom_app_zero_comp_lastIso_hom {D D' : DeformationDatum (n := n) h hi} (φ : D ⟶ D') :
    (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).map (φ.fst.hom.hom.app 0) ≫
        D'.lastIso.hom =
      D.lastIso.hom ≫ φ.snd.app (Fin.last m) := by
  rw [lastIso_hom, lastIso_hom, ← toLastBundleExtension_map_snd hi,
    ← ModificationChain.pullbackWithLast_map_snd (baseChangeMap f i) h]
  -- This is the second component of `φ.w`: the objects in the composites are the second components
  -- of the values of the two functors, which are the bundles above by definition.
  exact congr(($φ.w).snd)

/-- A morphism of deformation data from a morphism of shtukas over `S₀` and a compatible morphism of
chains over `S`. -/
def homMk {D D' : DeformationDatum (n := n) h hi} (φ : D.fst ⟶ D'.fst) (u : D.snd ⟶ D'.snd)
    (h₁ : φ.hom.hom ≫ D'.chainIso.hom =
      D.chainIso.hom ≫ (ModificationChain.pullback (baseChangeMap f i) h).map u)
    (h₂ : (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).map (φ.hom.hom.app 0) ≫
      D'.lastIso.hom = D.lastIso.hom ≫ u.app (Fin.last m)) : D ⟶ D' where
  fst := φ
  snd := u
  -- The components of the two sides are the sides of `h₁` and `h₂`, by the definitions of
  -- `chainIso`, `lastIso` and of the values of the two functors on morphisms.
  w := CategoricalPullback.hom_ext h₁ h₂

@[simp] theorem homMk_fst {D D' : DeformationDatum (n := n) h hi} (φ : D.fst ⟶ D'.fst)
    (u : D.snd ⟶ D'.snd) (h₁) (h₂) : (homMk φ u h₁ h₂).fst = φ := (rfl)

@[simp] theorem homMk_snd {D D' : DeformationDatum (n := n) h hi} (φ : D.fst ⟶ D'.fst)
    (u : D.snd ⟶ D'.snd) (h₁) (h₂) : (homMk φ u h₁ h₂).snd = u := (rfl)

/-- An isomorphism of deformation data from an isomorphism of shtukas over `S₀` and a compatible
isomorphism of chains over `S`. -/
def isoMk {D D' : DeformationDatum (n := n) h hi} (e : D.fst ≅ D'.fst) (u : D.snd ≅ D'.snd)
    (h₁ : e.hom.hom.hom ≫ D'.chainIso.hom =
      D.chainIso.hom ≫ (ModificationChain.pullback (baseChangeMap f i) h).map u.hom)
    (h₂ : (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).map (e.hom.hom.hom.app 0) ≫
      D'.lastIso.hom = D.lastIso.hom ≫ u.hom.app (Fin.last m)) : D ≅ D' :=
  CategoricalPullback.mkIso e u (homMk e.hom u.hom h₁ h₂).w

section isoMk

variable {D D' : DeformationDatum (n := n) h hi} (e : D.fst ≅ D'.fst) (u : D.snd ≅ D'.snd)

@[simp] theorem isoMk_hom_fst (h₁) (h₂) : (isoMk e u h₁ h₂).hom.fst = e.hom := (rfl)

@[simp] theorem isoMk_hom_snd (h₁) (h₂) : (isoMk e u h₁ h₂).hom.snd = u.hom := (rfl)

@[simp] theorem isoMk_inv_fst (h₁) (h₂) : (isoMk e u h₁ h₂).inv.fst = e.inv := (rfl)

@[simp] theorem isoMk_inv_snd (h₁) (h₂) : (isoMk e u h₁ h₂).inv.snd = u.inv := (rfl)

end isoMk

end DeformationDatum

variable (hr : r ≫ i = qPowerFrobeniusOver k a ha S)
  (h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j)
  (hi : i ≫ r = qPowerFrobeniusOver k a ha S₀)

/-- The functor sending a global shtuka over `S` to its restriction to `S₀` and its chain of
modifications. The last bundle of the chain is the prescribed one by `lastBundleIso`. -/
-- Exposed, since the components of its values are used as shtukas and chains below.
@[expose]
def toDeformationDatum : GlobalShtuka ha c n x ⥤ DeformationDatum (n := n) h hi where
  obj E := .mk ((baseChange i h).obj E) E.chain (Iso.refl _) (lastBundleIso hr E)
    -- The component of `Iso.refl _` at the last bundle is the identity, by definition.
    ((Category.comp_id _).trans (lastBundleIso_baseChange_hom hr hi h E))
  map {E F} φ := DeformationDatum.homMk ((baseChange i h).map φ) φ.hom.hom
    -- The isomorphisms in these data are `Iso.refl _` and `lastBundleIso`, by definition.
    (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (by exact lastBundleIso_hom_naturality hr φ)

@[simp] theorem toDeformationDatum_obj_fst (E : GlobalShtuka ha c n x) :
    ((toDeformationDatum hr h hi).obj E).fst = (baseChange i h).obj E := (rfl)

@[simp] theorem toDeformationDatum_obj_snd (E : GlobalShtuka ha c n x) :
    ((toDeformationDatum hr h hi).obj E).snd = E.chain := (rfl)

@[simp] theorem toDeformationDatum_obj_chainIso (E : GlobalShtuka ha c n x) :
    ((toDeformationDatum hr h hi).obj E).chainIso =
      Iso.refl ((ModificationChain.pullback (baseChangeMap f i) h).obj E.chain) :=
  Iso.ext (rfl)

@[simp] theorem toDeformationDatum_obj_lastIso (E : GlobalShtuka ha c n x) :
    ((toDeformationDatum hr h hi).obj E).lastIso = lastBundleIso hr E :=
  Iso.ext (rfl)

@[simp] theorem toDeformationDatum_map_fst {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    ((toDeformationDatum hr h hi).map φ).fst = (baseChange i h).map φ := (rfl)

@[simp] theorem toDeformationDatum_map_snd {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    ((toDeformationDatum hr h hi).map φ).snd = φ.hom.hom := (rfl)

namespace DeformationDatum

variable {h hi} (D : DeformationDatum (n := n) h hi)

/-- The global shtuka over `S` given by a deformation datum `D`. Its chain is the chain `C` of `D`.
Its Frobenius isomorphism is the composite of the isomorphisms of the Frobenius twist of `C₀` with
the pullback along `r × id_X` of the first bundle of the shtuka over `S₀`, and of this pullback with
`C_m`. -/
-- Exposed, since its chain is the chain of `D` by definition.
@[expose]
def toGlobalShtuka : GlobalShtuka ha c n x :=
  GlobalShtuka.mk D.snd ((frobeniusTwistIsoOfComp f hr).app _ ≪≫
    (FiniteLocallyFreeSheaf.pullback _).mapIso
      ((ModificationChain.bundleFunctor n _ 0 ⋙ FixedRank.toFiniteLocallyFree _ n).mapIso
        D.chainIso).symm ≪≫ D.lastIso)

@[simp] theorem toGlobalShtuka_chain : (D.toGlobalShtuka hr).chain = D.snd := (rfl)

@[simp] theorem toGlobalShtuka_frobeniusIso_hom :
    (D.toGlobalShtuka hr).frobeniusIso.hom =
      (frobeniusTwistIsoOfComp f hr).hom.app (D.snd.bundle 0).obj ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).map (D.chainIso.inv.app 0) ≫
          D.lastIso.hom :=
  -- The morphism of `mapIso` of the inverse of `D.chainIso`, for the functor sending a chain to its
  -- first bundle, is `D.chainIso.inv.app 0`, by definition. Rewriting is not possible, since the
  -- first bundle of the restriction of a chain is the pullback of its first bundle by definition.
  congrArg Iso.hom (mk_frobeniusIso _ _)

/-- The last bundle of the shtuka given by `D` is identified with the prescribed bundle by the
isomorphism contained in `D`. -/
@[simp]
theorem lastBundleIso_toGlobalShtuka_hom :
    (lastBundleIso hr (D.toGlobalShtuka hr)).hom =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).map (D.chainIso.inv.app 0) ≫
        D.lastIso.hom :=
  -- The chain of `D.toGlobalShtuka hr` is the chain of `D`, by definition.
  (cancel_epi ((frobeniusTwistIsoOfComp f hr).hom.app (D.snd.bundle 0).obj)).mp
    ((frobeniusTwistIsoOfComp_hom_app_comp_lastBundleIso_hom hr _).trans
      (D.toGlobalShtuka_frobeniusIso_hom hr))

/-- The isomorphism of the pullback of the first bundle with the last bundle contained in `D` is the
one of the shtuka given by `D`, up to the isomorphism of the chains over `S₀`. -/
theorem map_chainIso_hom_app_zero_comp_lastBundleIso_hom :
    (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).map (D.chainIso.hom.app 0) ≫
      (lastBundleIso hr (D.toGlobalShtuka hr)).hom = D.lastIso.hom := by
  have h₁ : D.chainIso.hom.app 0 ≫ D.chainIso.inv.app 0 = 𝟙 _ := by
    rw [← ModificationChain.comp_app, Iso.hom_inv_id, ModificationChain.id_app]
  rw [lastBundleIso_toGlobalShtuka_hom]
  -- The restriction of the first bundle of the chain of `D` is the first bundle of the restriction,
  -- by definition.
  exact ((Functor.map_comp_assoc _ _ _ _).symm.trans
    (by rw [h₁, CategoryTheory.Functor.map_id])).trans (Category.id_comp _)

/-- The restriction to `S₀` of the global shtuka given by a deformation datum `D` is the shtuka
of `D`. -/
def toGlobalShtukaIso : D.fst ≅ (baseChange i h).obj (D.toGlobalShtuka hr) :=
  GlobalShtuka.isoMk D.chainIso (by
    refine (lastBundleIso_hom_comp_eq_iff hi (F := (baseChange i h).obj (D.toGlobalShtuka hr))
      D.chainIso.hom).mp ?_
    have h₁ := (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      (congrArg (FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map
        (D.map_chainIso_hom_app_zero_comp_lastBundleIso_hom hr))
    -- The bundles of a base change are the pullbacks of the bundles, by definition.
    exact D.lastBundleIso_hom_comp_chainIso_hom_app_last.trans (h₁.symm.trans
      (congrArg (_ ≫ ·) (lastBundleIso_baseChange_hom hr hi h (D.toGlobalShtuka hr)).symm)))

@[simp] theorem toGlobalShtukaIso_hom_hom_hom :
    (D.toGlobalShtukaIso hr).hom.hom.hom = D.chainIso.hom :=
  isoMk_hom_hom_hom _ _

@[simp] theorem toGlobalShtukaIso_inv_hom_hom :
    (D.toGlobalShtukaIso hr).inv.hom.hom = D.chainIso.inv :=
  isoMk_inv_hom_hom _ _

/-- The deformation datum of the global shtuka given by a deformation datum `D` is isomorphic to
`D`. -/
def toDeformationDatumObjIso :
    (toDeformationDatum hr h hi).obj (D.toGlobalShtuka hr) ≅ D :=
  isoMk (D.toGlobalShtukaIso hr).symm (Iso.refl _)
    -- The chain of the shtuka given by `D` is the chain of `D`, by definition.
    (by
      rw [Iso.symm_hom, toGlobalShtukaIso_inv_hom_hom, toDeformationDatum_obj_chainIso]
      exact D.chainIso.inv_hom_id.trans ((congrArg (𝟙 _ ≫ ·)
        (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).symm)
    (by
      rw [Iso.symm_hom, toGlobalShtukaIso_inv_hom_hom, toDeformationDatum_obj_lastIso]
      exact (D.lastBundleIso_toGlobalShtuka_hom hr).symm.trans (Category.comp_id _).symm)

@[simp] theorem toDeformationDatumObjIso_hom_fst :
    (D.toDeformationDatumObjIso hr).hom.fst = (D.toGlobalShtukaIso hr).inv :=
  isoMk_hom_fst _ _ _ _

@[simp] theorem toDeformationDatumObjIso_hom_snd :
    (D.toDeformationDatumObjIso hr).hom.snd = 𝟙 D.snd :=
  isoMk_hom_snd _ _ _ _

@[simp] theorem toDeformationDatumObjIso_inv_fst :
    (D.toDeformationDatumObjIso hr).inv.fst = (D.toGlobalShtukaIso hr).hom :=
  isoMk_inv_fst _ _ _ _

@[simp] theorem toDeformationDatumObjIso_inv_snd :
    (D.toDeformationDatumObjIso hr).inv.snd = 𝟙 D.snd :=
  isoMk_inv_snd _ _ _ _

end DeformationDatum

/-- **Deforming a global shtuka is deforming its modifications.** Let `i : S₀ ⟶ S` and `r : S ⟶ S₀`
have the `q`-power Frobenius morphisms as composites, for instance let `i` be the inclusion of a
closed subscheme whose ideal sheaf `I` satisfies `I ^ q = 0`. Then global shtukas over `S` are
equivalent to global shtukas over `S₀` with an extension of the chain of modifications to `S` whose
last bundle is the pullback of the first bundle along `r × id_X`. -/
theorem isEquivalence_toDeformationDatum :
    (toDeformationDatum (n := n) hr h hi).IsEquivalence where
  faithful := ⟨fun e ↦ (forget ha c n x).map_injective (by
    rw [forget_map, forget_map, ← toDeformationDatum_map_snd hr h hi, e,
      toDeformationDatum_map_snd])⟩
  full := ⟨fun {E F} φ ↦ by
    obtain ⟨ψ, hψ, e⟩ := exists_hom_of_baseChange hr h φ.fst φ.snd
      -- The isomorphisms of chains in the deformation data of `E` and `F` are identities, and those
      -- of last bundles are `lastBundleIso hr E` and `lastBundleIso hr F`, by definition.
      ((Category.comp_id _).symm.trans
        ((DeformationDatum.hom_comp_chainIso_hom φ).trans (Category.id_comp _)))
      (DeformationDatum.map_hom_app_zero_comp_lastIso_hom φ)
    exact ⟨ψ, CategoricalPullback.hom_ext ((toDeformationDatum_map_fst hr h hi ψ).trans e)
      ((toDeformationDatum_map_snd hr h hi ψ).trans hψ)⟩⟩
  essSurj := ⟨fun D ↦ ⟨D.toGlobalShtuka hr, ⟨D.toDeformationDatumObjIso hr⟩⟩⟩

include hr in
/-- **Extension of global shtukas along thickenings.** Let `E₀` be a global shtuka over `S₀`, and
let `B` be the pullback along `r × id_X` of its first bundle. Then `E₀` extends to `S` exactly when
there are a chain `C` of modifications on `S × X`, an isomorphism `u` of the chain of `E₀` with the
restriction of `C`, and an isomorphism `v` of `B` with the last bundle of `C` which is compatible
with `u`: over `S₀` it is the composite of `lastBundleIso hi E₀` and `u` on the last bundles. -/
theorem exists_baseChange_iso_iff (E₀ : GlobalShtuka ha c₀ n x₀) :
    (∃ E : GlobalShtuka ha c n x, Nonempty ((baseChange i h).obj E ≅ E₀)) ↔
      ∃ (C : ModificationChain n (legsCompl c x))
        (u : E₀.chain ≅ (ModificationChain.pullback (baseChangeMap f i) h).obj C)
        (v : (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).obj (E₀.chain.bundle 0).obj ≅
          (C.bundle (Fin.last m)).obj),
        (lastBundleIso hi E₀).hom ≫ u.hom.app (Fin.last m) =
          (FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map v.hom := by
  refine ⟨fun ⟨E, ⟨e⟩⟩ ↦ ⟨E.chain, (forget ha c₀ n x₀).mapIso e.symm,
    (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).mapIso ((forget ha c₀ n x₀ ⋙
      ModificationChain.bundleFunctor n _ 0 ⋙ FixedRank.toFiniteLocallyFree _ n).mapIso e.symm) ≪≫
        lastBundleIso hr E, ?_⟩, fun ⟨C, u, v, w⟩ ↦
    -- The shtuka over `S₀` of the deformation datum is `E₀`, by definition.
    ⟨_, ⟨((DeformationDatum.mk E₀ C u v w).toGlobalShtukaIso hr).symm⟩⟩⟩
  -- The components of the two functors `mapIso` is applied to are `e.inv.hom.hom` and its value on
  -- the first bundle, and the bundles of a base change are the pullbacks of the bundles, by
  -- definition.
  exact (lastBundleIso_hom_naturality hi e.inv).symm.trans
    ((congrArg (_ ≫ ·) (lastBundleIso_baseChange_hom hr hi h E)).trans
      (CategoryTheory.Functor.map_comp _ _ _).symm)

end DeformationDatum

end

end TauCeti.AlgebraicGeometry.GlobalShtuka
