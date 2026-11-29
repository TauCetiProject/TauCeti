/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.Modules.Unit

/-!
# Local lifting along epimorphisms of `𝒪_X`-modules

Over any scheme `X`, morphisms out of a finite free `𝒪_X`-module
(`exists_restrict_lift_of_epi_free`) and out of any finite locally free `𝒪_X`-module
(`exists_restrict_lift_of_epi`) lift locally along any epimorphism `p : M ⟶ N` of `𝒪_X`-modules.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

/-- The inverse of `restrictUnitIso f` on `⊤` sends `1` to `1`. -/
private lemma restrictUnitIso_inv_app_one {X U : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f] :
    ((restrictUnitIso f).inv.val.app (op (⊤ : U.Opens))) (1 : Γ(U, ⊤)) =
      (1 : Γ(X, f ''ᵁ ⊤)) := by
  have hhom : ((restrictUnitIso f).hom.val.app (op (⊤ : U.Opens))) (1 : Γ(X, f ''ᵁ ⊤)) =
      (1 : Γ(U, ⊤)) :=
    map_one (f.appIso ⊤).hom.hom
  have hid :
      ((restrictUnitIso f).inv.val.app (op (⊤ : U.Opens)))
        (((restrictUnitIso f).hom.val.app (op (⊤ : U.Opens))) (1 : Γ(X, f ''ᵁ ⊤))) =
        (1 : Γ(X, f ''ᵁ ⊤)) :=
    congrArg (fun φ ↦ φ.val.app (op ⊤) (1 : Γ(X, f ''ᵁ ⊤))) (restrictUnitIso f).hom_inv_id
  exact (congrArg ((restrictUnitIso f).inv.val.app (op (⊤ : U.Opens))) hhom).symm.trans hid

/-- Compatibility of `freeHomEquiv` with `unitHomEquiv` in `SheafOfModules`. -/
private lemma freeHomEquiv_eq_unitHomEquiv {X : TopCat} {R : TopCat.Sheaf RingCat X}
    (M : SheafOfModules.{u} R) {I : Type u} (f : SheafOfModules.free I ⟶ M) (i : I) :
    M.freeHomEquiv f i = M.unitHomEquiv (SheafOfModules.ιFree i ≫ f) := by
  apply M.unitHomEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  exact SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (M := M) f i

/-- Restricting a morphism `𝒪_X ⟶ N` along an open immersion `U.ι` and reading its global section
through `restrictUnitIso` and `restrictAppIso` gives the restriction of the global section of `N`
to `U.ι ''ᵁ ⊤`. -/
private lemma restrictAppIso_hom_unitHomEquiv_restrictUnitIso_inv {X : Scheme.{u}}
    (U : X.Opens) (N : X.Modules) (f : unit X ⟶ N) :
    (N.restrictAppIso U.ι ⊤).hom
        ((N.restrict U.ι).sectionsEquivTop
          ((N.restrict U.ι : SheafOfModules U.toScheme.ringCatSheaf).unitHomEquiv
            ((restrictUnitIso U.ι).inv ≫ (restrictFunctor U.ι).map f))) =
      N.presheaf.map (U.ι ''ᵁ ⊤).leTop.op (N.unitHomEquivTop f) := by
  let NU : SheafOfModules U.toScheme.ringCatSheaf := N.restrict U.ι
  have hf_val :
      (N.restrict U.ι).sectionsEquivTop
          (NU.unitHomEquiv ((restrictUnitIso U.ι).inv ≫ (restrictFunctor U.ι).map f)) =
        ((restrictFunctor U.ι).map f).app ⊤ (1 : Γ(X, U.ι ''ᵁ ⊤)) := by
    rw [sectionsEquivTop_apply, SheafOfModules.unitHomEquiv_apply_coe]
    -- `((restrictUnitIso U.ι).inv ≫ (restrictFunctor U.ι).map f).val.app (op ⊤) 1` evaluates
    -- `(restrictFunctor U.ι).map f` at `(restrictUnitIso U.ι).inv.val.app (op ⊤) 1 = 1`.
    exact congrArg (((restrictFunctor U.ι).map f).app ⊤) (restrictUnitIso_inv_app_one U.ι)
  rw [hf_val]
  have hcomm :
      (N.restrictAppIso U.ι ⊤).hom (((restrictFunctor U.ι).map f).app ⊤ (1 : Γ(X, U.ι ''ᵁ ⊤))) =
        f.app (U.ι ''ᵁ ⊤) (1 : Γ(X, U.ι ''ᵁ ⊤)) :=
    ConcreteCategory.congr_hom
      (restrictFunctor_map_app_restrictAppIso_hom U.ι f ⊤)
      (1 : Γ(X, U.ι ''ᵁ ⊤))
  rw [hcomm]
  have h1 : (1 : Γ(X, U.ι ''ᵁ ⊤)) =
      (unit X).presheaf.map (U.ι ''ᵁ ⊤).leTop.op (1 : Γ(X, ⊤)) :=
    (map_one (X.presheaf.map (U.ι ''ᵁ ⊤).leTop.op).hom).symm
  have hnat := f.mapPresheaf.naturality_apply (U.ι ''ᵁ ⊤).leTop.op (1 : Γ(X, ⊤))
  refine (congrArg (f.app (U.ι ''ᵁ ⊤)) h1).trans (hnat.trans ?_)
  rw [unitHomEquivTop_apply N f]
  rfl

/-- Applying `(restrictFunctor U.ι).map p` to the global section of `M.restrict U.ι` corresponding
to `s : Γ(M, U.ι ''ᵁ ⊤)` matches `p.app (U.ι ''ᵁ ⊤) s` under `N.restrictAppIso U.ι ⊤`. -/
private lemma restrictFunctor_map_app_top_restrictAppIso_inv {X : Scheme.{u}} (U : X.Opens)
    {M N : X.Modules} (p : M ⟶ N) (s : Γ(M, U.ι ''ᵁ ⊤)) :
    (N.restrictAppIso U.ι ⊤).hom
        (((restrictFunctor U.ι).map p).app ⊤ ((M.restrictAppIso U.ι ⊤).inv s)) =
      p.app (U.ι ''ᵁ ⊤) s := by
  rw [← ConcreteCategory.comp_apply, restrictFunctor_map_app_restrictAppIso_hom,
    ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]

/-- Along an epimorphism `p : M ⟶ N` of `𝒪_X`-modules, any morphism from a finite free
`𝒪_X`-module `free I ⟶ N` lifts to `M` over an open neighbourhood of any given point `x : X`. -/
theorem exists_restrict_lift_of_epi_free {X : Scheme.{u}} {M N : X.Modules} (p : M ⟶ N)
    [Epi p] {I : Type u} [Finite I] (f : SheafOfModules.free (R := X.ringCatSheaf) I ⟶ N)
    (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U)
      (g : restrict (SheafOfModules.free (R := X.ringCatSheaf) I) U.ι ⟶ M.restrict U.ι),
      g ≫ (restrictFunctor U.ι).map p = (restrictFunctor U.ι).map f := by
  have : Fintype I := Fintype.ofFinite I
  -- Lift the global section corresponding to each basis generator near `x`.
  have hlift : ∀ i : I, ∃ (W : X.Opens), x ∈ W ∧ ∃ t : Γ(M, W),
      p.app W t = N.presheaf.map W.leTop.op (N.sectionsEquivTop (N.freeHomEquiv f i)) := by
    intro i
    obtain ⟨W, hxW, _, t, ht⟩ := exists_restrict_section_of_epi p
      (V := ⊤) (N.sectionsEquivTop (N.freeHomEquiv f i)) x trivial
    exact ⟨W, hxW, t, ht⟩
  choose W hxW t ht using hlift
  let U : X.Opens := Finset.univ.inf W
  have hxU : x ∈ U := by
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf, Finset.inf_eq_iInf]
    simpa using hxW
  have hU_le (i : I) : U ≤ W i := Finset.inf_le (Finset.mem_univ i)
  have htop : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  -- Rebind `restrictFunctor U.ι` and the sheaves in `SheafOfModules` so `mapFreeIso` and
  -- `freeHomEquiv` apply without unfolding `X.Modules`.
  let G : SheafOfModules.{u} X.ringCatSheaf ⥤ SheafOfModules.{u} U.toScheme.ringCatSheaf :=
    restrictFunctor U.ι
  have : PreservesColimitsOfShape (Discrete I) G :=
    (restrictAdjunction U.ι).leftAdjoint_preservesColimits.preservesColimitsOfShape
  let eU : G.obj (SheafOfModules.unit X.ringCatSheaf) ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
    restrictUnitIso U.ι
  let eF : SheafOfModules.free (R := U.toScheme.ringCatSheaf) I ≅
      G.obj (SheafOfModules.free (R := X.ringCatSheaf) I) :=
    SheafOfModules.mapFreeIso G I eU.symm
  let MX : SheafOfModules.{u} X.ringCatSheaf := M
  let NX : SheafOfModules.{u} X.ringCatSheaf := N
  let MU : SheafOfModules.{u} U.toScheme.ringCatSheaf := M.restrict U.ι
  let NU : SheafOfModules.{u} U.toScheme.ringCatSheaf := N.restrict U.ι
  let p' : MX ⟶ NX := p
  let f' : SheafOfModules.free (R := X.ringCatSheaf) I ⟶ NX := f
  let u (i : I) : Γ(M.restrict U.ι, ⊤) :=
    (M.restrictAppIso U.ι ⊤).inv
      (M.presheaf.map (eqToHom htop ≫ homOfLE (hU_le i)).op (t i))
  let g₀ : SheafOfModules.free (R := U.toScheme.ringCatSheaf) I ⟶ MU :=
    MU.freeHomEquiv.symm fun i ↦ (M.restrict U.ι).sectionsEquivTop.symm (u i)
  refine ⟨U, hxU, eF.inv ≫ g₀, ?_⟩
  -- Restate the goal at `SheafOfModules` transparency so `eF.inv_comp_eq` and `NU.freeHomEquiv`
  -- rewrite the morphisms directly.
  change (eF.inv ≫ g₀) ≫ G.map p' = G.map f'
  rw [Category.assoc, eF.inv_comp_eq]
  refine NU.freeHomEquiv.injective ?_
  ext i : 1
  apply (N.restrict U.ι).sectionsEquivTop.injective
  apply (ConcreteCategory.bijective_of_isIso (N.restrictAppIso U.ι ⊤).hom).injective
  have hLHS :
      (N.restrictAppIso U.ι ⊤).hom
        ((N.restrict U.ι).sectionsEquivTop (NU.freeHomEquiv (g₀ ≫ G.map p') i)) =
      N.presheaf.map (U.ι ''ᵁ ⊤).leTop.op (N.sectionsEquivTop (NX.freeHomEquiv f' i)) := by
    rw [SheafOfModules.freeHomEquiv_comp_apply]
    simp only [g₀, Equiv.apply_symm_apply]
    have hu : ((M.restrict U.ι).sectionsEquivTop.symm (u i)).val (op ⊤) = u i :=
      (sectionsEquivTop_apply _ _).symm.trans ((M.restrict U.ι).sectionsEquivTop.apply_symm_apply _)
    have hact :
        (N.restrict U.ι).sectionsEquivTop
          (SheafOfModules.sectionsMap (G.map p') ((M.restrict U.ι).sectionsEquivTop.symm (u i))) =
        ((restrictFunctor U.ι).map p).app ⊤ (u i) := by
      rw [sectionsEquivTop_apply]
      exact congrArg (((restrictFunctor U.ι).map p).app ⊤) hu
    rw [hact, restrictFunctor_map_app_top_restrictAppIso_inv]
    have hnat : p.app (U.ι ''ᵁ ⊤)
        (M.presheaf.map (eqToHom htop ≫ homOfLE (hU_le i)).op (t i)) =
        N.presheaf.map (eqToHom htop ≫ homOfLE (hU_le i)).op (p.app (W i) (t i)) :=
      p.mapPresheaf.naturality_apply (eqToHom htop ≫ homOfLE (hU_le i)).op (t i)
    rw [hnat, ht i, ← ConcreteCategory.comp_apply, ← N.presheaf.map_comp]
    rfl
  have hRHS :
      (N.restrictAppIso U.ι ⊤).hom
        ((N.restrict U.ι).sectionsEquivTop (NU.freeHomEquiv (eF.hom ≫ G.map f') i)) =
      N.presheaf.map (U.ι ''ᵁ ⊤).leTop.op (N.sectionsEquivTop (NX.freeHomEquiv f' i)) := by
    rw [freeHomEquiv_eq_unitHomEquiv NU, ← Category.assoc, SheafOfModules.ιFree_mapFreeIso_hom,
      Category.assoc]
    have hgf : eU.symm.hom ≫ G.map (SheafOfModules.ιFree i) ≫ G.map f' =
        eU.inv ≫ G.map (SheafOfModules.ιFree i ≫ f') :=
      congrArg (eU.inv ≫ ·) (G.map_comp (SheafOfModules.ιFree i) f').symm
    rw [hgf]
    -- Rebind `SheafOfModules.ιFree i ≫ f'` as a morphism `unit X ⟶ N` in `X.Modules`.
    let fi : unit X ⟶ N := SheafOfModules.ιFree i ≫ f'
    have hfi := restrictAppIso_hom_unitHomEquiv_restrictUnitIso_inv U N fi
    have hX : N.unitHomEquivTop fi = N.sectionsEquivTop (NX.freeHomEquiv f' i) := by
      rw [freeHomEquiv_eq_unitHomEquiv NX, sectionsEquivTop_apply,
        SheafOfModules.unitHomEquiv_apply_coe, unitHomEquivTop_apply N fi]
      rfl
    exact hfi.trans (congrArg (N.presheaf.map (U.ι ''ᵁ ⊤).leTop.op) hX)
  exact hLHS.trans hRHS.symm

/-- Along an epimorphism `p : M ⟶ N` of `𝒪_X`-modules, any morphism `f : E ⟶ N` from a finite
locally free `𝒪_X`-module `E` lifts to `M` over an open neighbourhood of any given point `x : X`. -/
theorem exists_restrict_lift_of_epi {X : Scheme.{u}} {E M N : X.Modules}
    (hE : isFiniteLocallyFree X E) (p : M ⟶ N) [Epi p] (f : E ⟶ N) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (g : E.restrict U.ι ⟶ M.restrict U.ι),
      g ≫ (restrictFunctor U.ι).map p = (restrictFunctor U.ι).map f := by
  obtain ⟨V, hxV, I, hI, ⟨e⟩⟩ := (isFiniteLocallyFree_iff_forall_exists_iso_free E).mp hE x
  have : Finite I := hI
  have : Epi ((restrictFunctor V.ι).map p) := (restrictFunctor V.ι).map_epi p
  obtain ⟨W, hxW, gW, hgW⟩ := exists_restrict_lift_of_epi_free
    ((restrictFunctor V.ι).map p) (e.inv ≫ (restrictFunctor V.ι).map f) (⟨x, hxV⟩ : V.toScheme)
  let U := (W.ι ≫ V.ι).opensRange
  let α := restrictOpensRangeIso V W
  let gV : (E.restrict V.ι).restrict W.ι ⟶ (M.restrict V.ι).restrict W.ι :=
    (restrictFunctor W.ι).map e.hom ≫ gW
  have hgV : gV ≫ (restrictFunctor W.ι).map ((restrictFunctor V.ι).map p) =
      (restrictFunctor W.ι).map ((restrictFunctor V.ι).map f) := by
    calc gV ≫ (restrictFunctor W.ι).map ((restrictFunctor V.ι).map p)
      _ = (restrictFunctor W.ι).map e.hom ≫
            (gW ≫ (restrictFunctor W.ι).map ((restrictFunctor V.ι).map p)) :=
          Category.assoc _ _ _
      _ = (restrictFunctor W.ι).map e.hom ≫
            (restrictFunctor W.ι).map (e.inv ≫ (restrictFunctor V.ι).map f) :=
          congrArg ((restrictFunctor W.ι).map e.hom ≫ ·) hgW
      _ = (restrictFunctor W.ι).map (e.hom ≫ e.inv ≫ (restrictFunctor V.ι).map f) :=
          ((restrictFunctor W.ι).map_comp _ _).symm
      _ = (restrictFunctor W.ι).map ((restrictFunctor V.ι).map f) :=
          congrArg (restrictFunctor W.ι).map (Iso.hom_inv_id_assoc e _)
  let g : E.restrict U.ι ⟶ M.restrict U.ι :=
    α.hom.app E ≫ (restrictFunctor (W.ι ≫ V.ι).isoOpensRange.inv).map gV ≫ α.inv.app M
  refine ⟨U, (W.ι ≫ V.ι).mem_opensRange.mpr ⟨⟨⟨x, hxV⟩, hxW⟩, rfl⟩, g, ?_⟩
  simp only [g, Category.assoc]
  rw [← α.inv.naturality p]
  dsimp only [Functor.comp_map]
  rw [← Functor.map_comp_assoc, hgV]
  have hnat := α.hom.naturality f
  dsimp only [Functor.comp_map] at hnat
  rw [← reassoc_of% hnat, Iso.hom_inv_id_app, Category.comp_id]

end

end AlgebraicGeometry.Scheme.Modules
