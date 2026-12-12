/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.AlgebraicGeometry.VectorBundle.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# Relative difference connections on schemes

Let `X` be a scheme with an endomorphism `σ : X ⟶ X` and an ideal sheaf `I : X.IdealSheafData`
defining a closed subscheme `D = V(I)`. A *relative difference connection* on `(X, σ, D)` consists
of a finite locally free `𝒪_X`-module `E` together with an isomorphism `A : E|_U ≅ (σ^* E)|_U` on
the open complement `U = X ∖ D` (`RelativeDifferenceConnection σ I`). When `D` is an effective
Cartier divisor (in particular, a relative effective Cartier divisor over a base `B`), localizing
at `D` agrees with restricting to `X ∖ D`.

This file constructs:
* the category `RelativeDifferenceConnection σ I` of regular horizontal morphisms, its faithful
  isomorphism-reflecting forgetful functor to `FiniteLocallyFreeSheaf X`, its preadditive
  structure, zero object, and binary biproducts;
* divisor enlargement functors `enlarge : Q_I ⥤ Q_{I'}` for `I' ≤ I` (fully faithful when `I'` is
  effective Cartier) and common-divisor comparisons `enlargeMulLeft`, `enlargeMulRight`;
* equivariant pullback `pullback` along `h : X' ⟶ X` with `h ≫ σ = σ' ≫ h` and base change
  `baseChange` along `S' ⟶ S`;
* invariant pullback connections `ofPullbackInvariant` for `σ ≫ π = π` with section recovery
  `sectionPullbackIso`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

/-- A relative difference connection on `(X, σ, I)`: a finite locally free `𝒪_X`-module `sheaf`
equipped with an isomorphism `iso : E|_U ≅ (σ^* E)|_U` on `U = I.support.compl`. -/
@[ext]
structure RelativeDifferenceConnection {X : Scheme.{u}} (σ : X ⟶ X) (I : X.IdealSheafData) where
  /-- The underlying finite locally free sheaf on `X`. -/
  sheaf : FiniteLocallyFreeSheaf X
  /-- The connection isomorphism `E|_U ≅ (σ^* E)|_U` away from the support of `I`. -/
  iso : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj sheaf ≅
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj
      ((FiniteLocallyFreeSheaf.pullback σ).obj sheaf)

namespace RelativeDifferenceConnection

section Category

variable {X : Scheme.{u}} {σ : X ⟶ X} {I : X.IdealSheafData}

/-- A regular horizontal morphism of relative difference connections: a morphism of underlying
sheaves intertwining the connection isomorphisms over `I.support.compl`. -/
@[ext]
structure Hom (E F : RelativeDifferenceConnection σ I) where
  /-- The underlying morphism of finite locally free sheaves. -/
  hom : E.sheaf ⟶ F.sheaf
  /-- Compatibility with the connection isomorphisms on `I.support.compl`. -/
  comm : E.iso.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
      ((FiniteLocallyFreeSheaf.pullback σ).map hom) =
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map hom ≫ F.iso.hom := by
    aesop_cat

instance : Category (RelativeDifferenceConnection σ I) where
  Hom := Hom
  id E := Hom.mk (𝟙 E.sheaf) (by simp)
  comp f g := Hom.mk (f.hom ≫ g.hom) (by
    simp only [CategoryTheory.Functor.map_comp, ← Category.assoc, f.comm]
    simp only [Category.assoc, g.comm])

@[ext] lemma hom_ext {E F : RelativeDifferenceConnection σ I} {f g : E ⟶ F}
    (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] lemma id_hom (E : RelativeDifferenceConnection σ I) :
    (𝟙 E : E ⟶ E).hom = 𝟙 E.sheaf := (rfl)

@[simp] lemma comp_hom {E F G : RelativeDifferenceConnection σ I} (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).hom = f.hom ≫ g.hom := (rfl)

/-- Construct an isomorphism of relative difference connections from an isomorphism of underlying
sheaves intertwining the connection isomorphisms. -/
def isoMk {E F : RelativeDifferenceConnection σ I} (e : E.sheaf ≅ F.sheaf)
    (h : E.iso.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ).map e.hom) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map e.hom ≫
        F.iso.hom) : E ≅ F where
  hom := Hom.mk e.hom h
  inv := Hom.mk e.inv (by
    have h' := congrArg (fun k ↦
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map e.inv ≫ k ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ).map e.inv)) h
    simpa [← CategoryTheory.Functor.map_comp] using h'.symm)

@[simp] lemma isoMk_hom_hom {E F : RelativeDifferenceConnection σ I} (e : E.sheaf ≅ F.sheaf) (h) :
    (isoMk e h).hom.hom = e.hom := (rfl)

@[simp] lemma isoMk_inv_hom {E F : RelativeDifferenceConnection σ I} (e : E.sheaf ≅ F.sheaf) (h) :
    (isoMk e h).inv.hom = e.inv := (rfl)

variable (σ I) in
/-- The forgetful functor from relative difference connections to finite locally free sheaves. -/
@[expose]
def forget : RelativeDifferenceConnection σ I ⥤ FiniteLocallyFreeSheaf X where
  obj E := E.sheaf
  map f := f.hom

@[simp] lemma forget_obj (E : RelativeDifferenceConnection σ I) :
    (forget σ I).obj E = E.sheaf := (rfl)

@[simp] lemma forget_map {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    (forget σ I).map f = f.hom := (rfl)

instance : (forget σ I).Faithful where
  map_injective h := Hom.ext h

instance : (forget σ I).ReflectsIsomorphisms where
  reflects f hf :=
    haveI : IsIso f.hom := hf
    ⟨(isoMk (asIso f.hom) f.comm).inv,
      Hom.ext (IsIso.hom_inv_id f.hom), Hom.ext (IsIso.inv_hom_id f.hom)⟩

theorem isIso_iff_isIso_hom {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    IsIso f ↔ IsIso f.hom :=
  ⟨fun _ ↦ (forget σ I).map_isIso f, fun hf ↦
    haveI : IsIso ((forget σ I).map f) := hf
    isIso_of_reflects_iso f (forget σ I)⟩

instance : Preadditive (RelativeDifferenceConnection σ I) where
  homGroup E F :=
    { zero := Hom.mk 0 (by simp)
      add f g := Hom.mk (f.hom + g.hom) (by simp [Preadditive.comp_add, f.comm, g.comm])
      neg f := Hom.mk (-f.hom) (by simp [f.comm])
      sub f g := Hom.mk (f.hom - g.hom) (by simp [Preadditive.comp_sub, f.comm, g.comm])
      nsmul n f := Hom.mk (n • f.hom) (by simp [f.comm])
      zsmul n f := Hom.mk (n • f.hom) (by simp [f.comm])
      add_assoc _ _ _ := Hom.ext (add_assoc _ _ _), zero_add _ := Hom.ext (zero_add _)
      add_zero _ := Hom.ext (add_zero _), nsmul_zero _ := Hom.ext (zero_smul ℕ _)
      nsmul_succ _ _ := Hom.ext (succ_nsmul _ _), sub_eq_add_neg _ _ := Hom.ext (sub_eq_add_neg _ _)
      zsmul_zero' _ := Hom.ext (zero_smul ℤ _)
      zsmul_succ' _ f := Hom.ext (SubNegMonoid.zsmul_succ' _ f.hom)
      zsmul_neg' _ f := Hom.ext (SubNegMonoid.zsmul_neg' _ f.hom)
      neg_add_cancel _ := Hom.ext (neg_add_cancel _), add_comm _ _ := Hom.ext (add_comm _ _) }
  add_comp _ _ _ _ _ _ := Hom.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (Preadditive.comp_add _ _ _ _ _ _)

instance : (forget σ I).Additive where
  map_add := rfl

instance : HasZeroObject (RelativeDifferenceConnection σ I) := by
  obtain ⟨Z₀, hZ₀⟩ := HasZeroObject.zero (C := FiniteLocallyFreeSheaf X)
  let Z : RelativeDifferenceConnection σ I :=
    ⟨Z₀, IsZero.iso (Functor.map_isZero _ hZ₀) (Functor.map_isZero _ (Functor.map_isZero _ hZ₀))⟩
  exact ⟨Z, ⟨fun _ ↦ ⟨⟨Hom.mk 0 (by simp)⟩, fun _ ↦ Hom.ext (hZ₀.eq_of_src _ _)⟩,
    fun _ ↦ ⟨⟨Hom.mk 0 (by simp)⟩, fun _ ↦ Hom.ext (hZ₀.eq_of_tgt _ _)⟩⟩⟩

private def biprodIso {Y Z : Scheme.{u}} (G : FiniteLocallyFreeSheaf Y ⥤ FiniteLocallyFreeSheaf Z)
    [G.Additive] (A B : FiniteLocallyFreeSheaf Y) : G.obj (A ⊞ B) ≅ G.obj A ⊞ G.obj B where
  hom := G.biprodComparison A B
  inv := G.biprodComparison' A B
  hom_inv_id := by
    simp [CategoryTheory.Functor.biprodComparison, CategoryTheory.Functor.biprodComparison',
      biprod.lift_desc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_add,
      biprod.total]
  inv_hom_id := G.biprodComparison'_comp_biprodComparison A B

private theorem hasBinaryBiproduct (E F : RelativeDifferenceConnection σ I) :
    HasBinaryBiproduct E F := by
  let Uj := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)
  let σp := FiniteLocallyFreeSheaf.pullback σ
  let P : RelativeDifferenceConnection σ I :=
    { sheaf := E.sheaf ⊞ F.sheaf
      iso := biprodIso Uj E.sheaf F.sheaf ≪≫ biprod.mapIso E.iso F.iso ≪≫
        (biprodIso Uj (σp.obj E.sheaf) (σp.obj F.sheaf)).symm ≪≫
        Uj.mapIso (biprodIso σp E.sheaf F.sheaf).symm }
  have hfst : P.iso.hom ≫ Uj.map (σp.map biprod.fst) = Uj.map biprod.fst ≫ E.iso.hom := by
    simp only [P, Iso.trans_hom, biprod.mapIso_hom, Iso.symm_hom, Functor.mapIso_hom, biprodIso,
      Category.assoc, ← CategoryTheory.Functor.map_comp, ← σp.biprodComparison_fst E.sheaf F.sheaf,
      CategoryTheory.Functor.biprodComparison'_comp_biprodComparison_assoc]
    rw [← Uj.biprodComparison_fst (σp.obj E.sheaf) (σp.obj F.sheaf),
      CategoryTheory.Functor.biprodComparison'_comp_biprodComparison_assoc, biprod.map_fst]
    simp [← Category.assoc]
  have hsnd : P.iso.hom ≫ Uj.map (σp.map biprod.snd) = Uj.map biprod.snd ≫ F.iso.hom := by
    simp only [P, Iso.trans_hom, biprod.mapIso_hom, Iso.symm_hom, Functor.mapIso_hom, biprodIso,
      Category.assoc, ← CategoryTheory.Functor.map_comp, ← σp.biprodComparison_snd E.sheaf F.sheaf,
      CategoryTheory.Functor.biprodComparison'_comp_biprodComparison_assoc]
    rw [← Uj.biprodComparison_snd (σp.obj E.sheaf) (σp.obj F.sheaf),
      CategoryTheory.Functor.biprodComparison'_comp_biprodComparison_assoc, biprod.map_snd]
    simp [← Category.assoc]
  have hinj {G : RelativeDifferenceConnection σ I} (ιG : G.sheaf ⟶ E.sheaf ⊞ F.sheaf)
      (h1 : G.iso.hom ≫ Uj.map (σp.map (ιG ≫ biprod.fst)) =
        Uj.map (ιG ≫ biprod.fst) ≫ E.iso.hom)
      (h2 : G.iso.hom ≫ Uj.map (σp.map (ιG ≫ biprod.snd)) =
        Uj.map (ιG ≫ biprod.snd) ≫ F.iso.hom) :
      G.iso.hom ≫ Uj.map (σp.map ιG) = Uj.map ιG ≫ P.iso.hom := by
    let cIso := Uj.mapIso (biprodIso σp E.sheaf F.sheaf) ≪≫
      biprodIso Uj (σp.obj E.sheaf) (σp.obj F.sheaf)
    rw [← cancel_mono cIso.hom]
    apply biprod.hom_ext
    · simpa [cIso, biprodIso, Category.assoc, hfst, ← CategoryTheory.Functor.map_comp] using
        h1.trans (by simp [Category.assoc])
    · simpa [cIso, biprodIso, Category.assoc, hsnd, ← CategoryTheory.Functor.map_comp] using
        h2.trans (by simp [Category.assoc])
  exact hasBinaryBiproduct_of_total
    { pt := P, fst := Hom.mk biprod.fst hfst, snd := Hom.mk biprod.snd hsnd,
      inl := Hom.mk biprod.inl
        (hinj biprod.inl (by dsimp [Uj, σp]; simp) (by dsimp [Uj, σp]; simp)),
      inr := Hom.mk biprod.inr
        (hinj biprod.inr (by dsimp [Uj, σp]; simp) (by dsimp [Uj, σp]; simp)),
      inl_fst := Hom.ext biprod.inl_fst, inl_snd := Hom.ext biprod.inl_snd,
      inr_fst := Hom.ext biprod.inr_fst, inr_snd := Hom.ext biprod.inr_snd }
    (Hom.ext biprod.total)

instance : HasBinaryBiproducts (RelativeDifferenceConnection σ I) :=
  HasBinaryBiproducts.mk hasBinaryBiproduct

end Category

section Enlargement

variable {X : Scheme.{u}} (σ : X ⟶ X)

private lemma trans_naturality_iff {C D : Type*} [Category C] [Category D]
    {K₁ K₂ L₁ L₂ : C ⥤ D} (α : K₁ ≅ L₁) (β : L₂ ≅ K₂) {E F : C}
    (φE : L₁.obj E ≅ L₂.obj E) (φF : L₁.obj F ≅ L₂.obj F) (f : E ⟶ F) :
    (α.app E ≪≫ φE ≪≫ β.app E).hom ≫ K₂.map f =
        K₁.map f ≫ (α.app F ≪≫ φF ≪≫ β.app F).hom ↔
      φE.hom ≫ L₂.map f = L₁.map f ≫ φF.hom := by
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [← β.hom.naturality f, α.hom.naturality_assoc f]
  simp only [← Category.assoc]
  rw [cancel_mono (β.hom.app F)]
  simp only [Category.assoc]
  rw [cancel_epi (α.hom.app E)]

private lemma support_compl_le_of_le {I' I : X.IdealSheafData} (h : I' ≤ I) :
    (I'.support.compl : X.Opens) ≤ I.support.compl :=
  fun _ hx hmem ↦ hx (Scheme.IdealSheafData.support_antitone h hmem)

private def enlargeLeftIso {I' I : X.IdealSheafData} (h : I' ≤ I) :
    FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I'.support.compl) ≅
      FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl) ⋙
        FiniteLocallyFreeSheaf.pullback (X.homOfLE (support_compl_le_of_le h)) :=
  (FiniteLocallyFreeSheaf.pullbackCongr (X.homOfLE_ι (support_compl_le_of_le h))).symm ≪≫
    (FiniteLocallyFreeSheaf.pullbackComp (X.homOfLE (support_compl_le_of_le h))
      (Scheme.Opens.ι I.support.compl)).symm

/-- Enlarging the allowed pole divisor `D` to `D' ≥ D` (i.e. `I' ≤ I`) restricts the connection
isomorphism from `X ∖ D` to `X ∖ D'`. -/
def enlarge {I' I : X.IdealSheafData} (h : I' ≤ I) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ I' where
  obj E :=
    let j := X.homOfLE (support_compl_le_of_le h)
    { sheaf := E.sheaf
      iso := (enlargeLeftIso h).app E.sheaf ≪≫ (FiniteLocallyFreeSheaf.pullback j).mapIso E.iso ≪≫
        (enlargeLeftIso h).symm.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf) }
  map f := Hom.mk f.hom ((trans_naturality_iff (enlargeLeftIso h)
    (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) (enlargeLeftIso h).symm)
    ((FiniteLocallyFreeSheaf.pullback _).mapIso _)
    ((FiniteLocallyFreeSheaf.pullback _).mapIso _) f.hom).mpr (by
      simp only [Functor.comp_map, Functor.mapIso_hom, ← CategoryTheory.Functor.map_comp, f.comm]))
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

@[simp] lemma enlarge_obj_sheaf {I' I : X.IdealSheafData} (h : I' ≤ I)
    (E : RelativeDifferenceConnection σ I) : ((enlarge σ h).obj E).sheaf = E.sheaf := (rfl)

@[simp] lemma enlarge_map_hom {I' I : X.IdealSheafData} (h : I' ≤ I)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((enlarge σ h).map f).hom =
      eqToHom (enlarge_obj_sheaf σ h E) ≫ f.hom ≫ eqToHom (enlarge_obj_sheaf σ h F).symm := by
  -- Rewrite the `eqToHom` object transports to identities by unfolding `enlarge`.
  change f.hom = 𝟙 E.sheaf ≫ f.hom ≫ 𝟙 F.sheaf; simp

instance enlarge_faithful {I' I : X.IdealSheafData} (h : I' ≤ I) : (enlarge σ h).Faithful where
  map_injective h' := Hom.ext (by simpa [enlarge] using congrArg Hom.hom h')

private lemma pullback_homOfLE_faithful_of_isEffectiveCartier {I' I : X.IdealSheafData}
    (h : I' ≤ I) (hI' : I'.IsEffectiveCartier) :
    (FiniteLocallyFreeSheaf.pullback (X.homOfLE (support_compl_le_of_le h))).Faithful := by
  let hle := support_compl_le_of_le h
  let j := X.homOfLE hle
  let I'' := I'.comap (Scheme.Opens.ι I.support.compl)
  have hI'' : I''.IsEffectiveCartier := hI'.comap (Scheme.Opens.ι I.support.compl)
  have hU : I''.support.compl = Scheme.Opens.ι I.support.compl ⁻¹ᵁ I'.support.compl :=
    I'.compl_support_comap (Scheme.Opens.ι I.support.compl)
  let r := Scheme.Opens.ι I.support.compl ∣_ (I'.support.compl : X.Opens)
  have hfac : r ≫ j = Scheme.Opens.ι (Scheme.Opens.ι I.support.compl ⁻¹ᵁ I'.support.compl) := by
    rw [← cancel_mono (Scheme.Opens.ι I.support.compl), Category.assoc, X.homOfLE_ι,
      morphismRestrict_ι]
  have hr : IsIso r := (isIso_iff_isOpenImmersion_and_surjective r).mpr
    ⟨inferInstance, ⟨fun ⟨y, hy⟩ ↦ by
      refine ⟨⟨⟨y, hle hy⟩, hy⟩,
        (inferInstance : IsOpenImmersion (Scheme.Opens.ι I'.support.compl)).base_open.injective
          ?_⟩
      -- Express `r x` via `r ≫ Scheme.Opens.ι` so `morphismRestrict_ι` applies directly.
      change (r ≫ Scheme.Opens.ι I'.support.compl) ⟨⟨y, hle hy⟩, hy⟩ =
        (Scheme.Opens.ι I'.support.compl) ⟨y, hy⟩
      rw [morphismRestrict_ι]; rfl⟩⟩
  have : IsAffineHom (Scheme.Opens.ι I''.support.compl) :=
    I''.isAffineHom_support_compl_ι_of_locallyPrincipal hI''.locallyPrincipal
  have : IsSchemeTheoreticallyDominant (Scheme.Opens.ι I''.support.compl) :=
    hI''.isSchemeTheoreticallyDominant_support_compl_ι
  let U : Scheme := (I.support.compl : X.Opens)
  let e := U.isoOfEq hU
  have hj_eq : j = inv (e.hom ≫ r) ≫ Scheme.Opens.ι I''.support.compl := by
    rw [← Scheme.isoOfEq_hom_ι _ hU, ← hfac, ← Category.assoc e.hom r j, IsIso.inv_hom_id_assoc]
  have : QuasiCompact j := by rw [hj_eq]; infer_instance
  have : IsSchemeTheoreticallyDominant j := by rw [hj_eq]; infer_instance
  exact FiniteLocallyFreeSheaf.pullback_faithful_of_isSchemeTheoreticallyDominant j

/-- Enlarging an effective Cartier divisor `D` to `D' ≥ D` (`I' ≤ I` with `I'` effective Cartier)
induces a **fully faithful** functor on regular horizontal morphisms. -/
theorem enlarge_full {I' I : X.IdealSheafData} (h : I' ≤ I) (hI' : I'.IsEffectiveCartier) :
    (enlarge σ h).Full where
  map_surjective {E F} g := by
    have : (FiniteLocallyFreeSheaf.pullback (X.homOfLE (support_compl_le_of_le h))).Faithful :=
      pullback_homOfLE_faithful_of_isEffectiveCartier h hI'
    let j := X.homOfLE (support_compl_le_of_le h)
    have hc := g.comm
    dsimp only [enlarge] at hc
    refine ⟨Hom.mk g.hom ((FiniteLocallyFreeSheaf.pullback j).map_injective ?_), Hom.ext rfl⟩
    have hnat := (trans_naturality_iff (enlargeLeftIso h)
      (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) (enlargeLeftIso h).symm)
      ((FiniteLocallyFreeSheaf.pullback j).mapIso E.iso)
      ((FiniteLocallyFreeSheaf.pullback j).mapIso F.iso) g.hom).mp hc
    -- Unfold composite functor maps (`(F ⋙ G).map`) to match `map_comp` of `pullback j`.
    change (FiniteLocallyFreeSheaf.pullback j).map E.iso.hom ≫
        (FiniteLocallyFreeSheaf.pullback j).map
          ((FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
            ((FiniteLocallyFreeSheaf.pullback σ).map g.hom)) =
      (FiniteLocallyFreeSheaf.pullback j).map
          ((FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map g.hom) ≫
        (FiniteLocallyFreeSheaf.pullback j).map F.iso.hom at hnat
    exact (CategoryTheory.Functor.map_comp _ _ _).trans
      (hnat.trans (CategoryTheory.Functor.map_comp _ _ _).symm)

/-- Fully faithful enlargement functor when `I'` is effective Cartier. -/
def enlargeFullyFaithful {I' I : X.IdealSheafData} (h : I' ≤ I) (hI' : I'.IsEffectiveCartier) :
    (enlarge σ h).FullyFaithful :=
  @Functor.FullyFaithful.ofFullyFaithful _ _ _ _ (enlarge σ h) (enlarge_full σ h hI')
    (enlarge_faithful σ h)

/-- Enlargement to the common divisor `I * J` (representing `D₁ + D₂`) from `I`. -/
def enlargeMulLeft (I J : X.IdealSheafData) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ (I * J) :=
  enlarge σ (mul_le_of_le_one_right bot_le le_top)

/-- Enlargement to the common divisor `I * J` (representing `D₁ + D₂`) from `J`. -/
def enlargeMulRight (I J : X.IdealSheafData) :
    RelativeDifferenceConnection σ J ⥤ RelativeDifferenceConnection σ (I * J) :=
  enlarge σ (mul_le_of_le_one_left bot_le le_top)

end Enlargement

section Pullback

private def pullbackLeftIso {X X' : Scheme.{u}} (h : X' ⟶ X) (I : X.IdealSheafData) :
    FiniteLocallyFreeSheaf.pullback h ⋙
        FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl) ≅
      FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl) ⋙
        FiniteLocallyFreeSheaf.pullback
          (h.resLE I.support.compl (I.comap h).support.compl (I.compl_support_comap h).le) :=
  (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
    ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).symm

/-- Pullback of relative difference connections along an equivariant morphism `h : X' ⟶ X`
satisfying `h ≫ σ = σ' ≫ h`. -/
def pullback {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ' (I.comap h) where
  obj E :=
    let hU := h.resLE I.support.compl (I.comap h).support.compl (I.compl_support_comap h).le
    { sheaf := (FiniteLocallyFreeSheaf.pullback h).obj E.sheaf
      iso := (pullbackLeftIso h I).app E.sheaf ≪≫
        (FiniteLocallyFreeSheaf.pullback hU).mapIso E.iso ≪≫
        (pullbackLeftIso h I).symm.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf) ≪≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl)).mapIso
          ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).symm.app E.sheaf) }
  map f := Hom.mk ((FiniteLocallyFreeSheaf.pullback h).map f.hom)
    ((trans_naturality_iff (pullbackLeftIso h I)
      ((Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) (pullbackLeftIso h I).symm) ≪≫
        Functor.isoWhiskerRight (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).symm
          (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl)))
      ((FiniteLocallyFreeSheaf.pullback _).mapIso _)
      ((FiniteLocallyFreeSheaf.pullback _).mapIso _) f.hom).mpr (by
        simp only [Functor.comp_map, Functor.mapIso_hom, ← CategoryTheory.Functor.map_comp,
          f.comm]))
  map_id _ := Hom.ext (CategoryTheory.Functor.map_id _ _)
  map_comp _ _ := Hom.ext (CategoryTheory.Functor.map_comp _ _ _)

@[simp] lemma pullback_obj_sheaf {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    ((pullback h hcomm I).obj E).sheaf = (FiniteLocallyFreeSheaf.pullback h).obj E.sheaf := (rfl)

@[simp] lemma pullback_map_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((pullback h hcomm I).map f).hom =
      eqToHom (pullback_obj_sheaf h hcomm I E) ≫ (FiniteLocallyFreeSheaf.pullback h).map f.hom ≫
        eqToHom (pullback_obj_sheaf h hcomm I F).symm := by
  -- Rewrite the `eqToHom` object transports to identities by unfolding `pullback`.
  change (FiniteLocallyFreeSheaf.pullback h).map f.hom =
    𝟙 _ ≫ (FiniteLocallyFreeSheaf.pullback h).map f.hom ≫ 𝟙 _; simp

/-- Base change of relative difference connections along `g : S' ⟶ S` for a scheme `X ⟶ B` with
`B`-endomorphism `σ`, using `X ×_B S' ⟶ X ×_B S`. -/
def baseChange {B S S' X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (g : S' ⟶ S)
    (σ : X ⟶ X) (hσ : σ ≫ f = f) (I : (Limits.pullback f s).IdealSheafData) :
    RelativeDifferenceConnection
        (Limits.pullback.map f s f s σ (𝟙 S) (𝟙 B) (by simp [hσ]) (by simp)) I ⥤
      RelativeDifferenceConnection
        (Limits.pullback.map f (g ≫ s) f (g ≫ s) σ (𝟙 S') (𝟙 B) (by simp [hσ]) (by simp))
        (I.comap (Limits.pullback.map f (g ≫ s) f s (𝟙 X) g (𝟙 B) (by simp) (by simp))) :=
  pullback (Limits.pullback.map f (g ≫ s) f s (𝟙 X) g (𝟙 B) (by simp) (by simp))
    (by ext <;> simp) I

/-- For a projection `π : Y ⟶ B` invariant under `σ : Y ⟶ Y` (`σ ≫ π = π`) and any finite
locally free sheaf `L` on `B`, the pullback `π^* L` carries a canonical relative difference
connection on `(Y, σ, I)`. -/
def ofPullbackInvariant {Y B : Scheme.{u}} (π : Y ⟶ B) {σ : Y ⟶ Y} (hπ : σ ≫ π = π)
    (I : Y.IdealSheafData) (L : FiniteLocallyFreeSheaf B) :
    RelativeDifferenceConnection σ I where
  sheaf := (FiniteLocallyFreeSheaf.pullback π).obj L
  iso := (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).mapIso
    ((FiniteLocallyFreeSheaf.pullbackComp σ π ≪≫
      FiniteLocallyFreeSheaf.pullbackCongr hπ).symm.app L)

@[simp] lemma ofPullbackInvariant_sheaf {Y B : Scheme.{u}} (π : Y ⟶ B) {σ : Y ⟶ Y}
    (hπ : σ ≫ π = π) (I : Y.IdealSheafData) (L : FiniteLocallyFreeSheaf B) :
    (ofPullbackInvariant π hπ I L).sheaf = (FiniteLocallyFreeSheaf.pullback π).obj L := (rfl)

/-- Along any section `s : B ⟶ Y` of `π` (`s ≫ π = 𝟙 B`), restricting the underlying sheaf of
`ofPullbackInvariant π hπ I L` recovers `L`. -/
def sectionPullbackIso {Y B : Scheme.{u}} (π : Y ⟶ B) {σ : Y ⟶ Y} (hπ : σ ≫ π = π)
    (I : Y.IdealSheafData) (L : FiniteLocallyFreeSheaf B) (s : B ⟶ Y) (hs : s ≫ π = 𝟙 B) :
    (FiniteLocallyFreeSheaf.pullback s).obj (ofPullbackInvariant π hπ I L).sheaf ≅ L :=
  (FiniteLocallyFreeSheaf.pullbackCompIsoId hs).app L

end Pullback

end RelativeDifferenceConnection

end

end TauCeti.AlgebraicGeometry
