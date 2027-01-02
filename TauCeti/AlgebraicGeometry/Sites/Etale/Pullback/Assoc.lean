/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Unit

/-!
# Associativity for inverse image on the small étale site

The composition comparisons of inverse images on small étale sites along arbitrary factorizations,
`Functor.sheafPullbackComp' (smallEtaleBaseChangeComp f g fg hfg).symm`, satisfy the associativity
law of a pseudofunctor: for `W --f--> X --g--> Y --k--> Z` and factorizations `fg = f ≫ g`,
`gk = g ≫ k`, `fgk = fg ≫ k = f ≫ gk`, the two identifications `k⁻¹ ⋙ g⁻¹ ⋙ f⁻¹ ≅ fgk⁻¹` agree.
It is `Functor.sheafPullbackComp'_assoc` applied to the associativity
`smallEtaleBaseChangeComp_associativity` of small étale base change. The square comparison
`smallEtalePullbackSquareIso` of a commutative square is the composite of two such comparisons
along the common diagonal. Consequently the square comparisons of two commutative squares paste
to the square comparison of the pasted square.

## Main results

* `AlgebraicGeometry.Scheme.Hom.sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app`: the
  associativity law, on components.
* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackComp_assoc_hom_app`: associativity for
  `smallEtalePullbackComp` and `smallEtalePullbackCongr`, on components.
* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_eq_sheafPullbackComp'`: the square
  comparison through the diagonal of the square.
* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_hom_app_comp`: the square comparison
  of a pasted square is the pasting of the square comparisons, on components.
-/

public section

universe u

open CategoryTheory Functor

namespace AlgebraicGeometry.Scheme.Hom

variable (A : Type*) [Category* A]

/-- **Associativity of inverse image**, on components. For `W --f--> X --g--> Y --k--> Z` and
factorizations `fg = f ≫ g`, `gk = g ≫ k` and `fgk = fg ≫ k = f ≫ gk`, the identifications
`f⁻¹ g⁻¹ k⁻¹ F ≅ fg⁻¹ k⁻¹ F ≅ fgk⁻¹ F` and `f⁻¹ g⁻¹ k⁻¹ F ≅ f⁻¹ gk⁻¹ F ≅ fgk⁻¹ F` agree. -/
@[reassoc]
theorem sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (k : Y ⟶ Z) (fg : W ⟶ Y) (gk : X ⟶ Z) (fgk : W ⟶ Z)
    (hfg : fg = f ≫ g) (hgk : gk = g ≫ k) (hfgk : fgk = fg ≫ k) (hfgk' : fgk = f ≫ gk)
    [(f.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint]
    [(k.smallEtalePushforward A).IsRightAdjoint] [(fg.smallEtalePushforward A).IsRightAdjoint]
    [(gk.smallEtalePushforward A).IsRightAdjoint] [(fgk.smallEtalePushforward A).IsRightAdjoint]
    (F : Sheaf (smallEtaleTopology Z) A) :
    (sheafPullbackComp' (smallEtaleBaseChangeComp f g fg hfg).symm A _ _ _).hom.app
        ((k.smallEtalePullback A).obj F) ≫
        (sheafPullbackComp' (smallEtaleBaseChangeComp fg k fgk hfgk).symm A _ _ _).hom.app F =
      (f.smallEtalePullback A).map
          ((sheafPullbackComp' (smallEtaleBaseChangeComp g k gk hgk).symm A _ _ _).hom.app F) ≫
        (sheafPullbackComp' (smallEtaleBaseChangeComp f gk fgk hfgk').symm A _ _ _).hom.app F := by
  have hc := sheafPullbackComp'_assoc (smallEtaleBaseChangeComp g k gk hgk).symm
    (smallEtaleBaseChangeComp f g fg hfg).symm (smallEtaleBaseChangeComp f gk fgk hfgk').symm
    (smallEtaleBaseChangeComp fg k fgk hfgk).symm A (smallEtaleTopology Z)
    (smallEtaleTopology Y) (smallEtaleTopology X) (smallEtaleTopology W)
    (smallEtaleBaseChangeComp_associativity f g k fg gk fgk hfg hgk hfgk hfgk')
  have := congrArg (fun e ↦ e.hom.app F) hc
  simpa using this

/-- **Associativity of `smallEtalePullbackComp`**, on components, for arbitrary factorizations
`fg = f ≫ g`, `gk = g ≫ k`, and `fgk = fg ≫ k = f ≫ gk`. -/
@[reassoc]
theorem smallEtalePullbackComp_assoc_hom_app {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (k : Y ⟶ Z) (fg : W ⟶ Y) (gk : X ⟶ Z) (fgk : W ⟶ Z)
    (hfg : fg = f ≫ g) (hgk : gk = g ≫ k) (hfgk : fgk = fg ≫ k) (hfgk' : fgk = f ≫ gk)
    [(f.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint]
    [(k.smallEtalePushforward A).IsRightAdjoint] [(fg.smallEtalePushforward A).IsRightAdjoint]
    [(gk.smallEtalePushforward A).IsRightAdjoint] [(fgk.smallEtalePushforward A).IsRightAdjoint]
    [((f ≫ g).smallEtalePushforward A).IsRightAdjoint]
    [((g ≫ k).smallEtalePushforward A).IsRightAdjoint]
    [((fg ≫ k).smallEtalePushforward A).IsRightAdjoint]
    [((f ≫ gk).smallEtalePushforward A).IsRightAdjoint]
    (F : Sheaf (smallEtaleTopology Z) A) :
    (smallEtalePullbackCongr hfgk' A ≪≫ f.smallEtalePullbackComp gk A).hom.app F ≫
        (f.smallEtalePullback A).map
          ((smallEtalePullbackCongr hgk A ≪≫ g.smallEtalePullbackComp k A).hom.app F) =
      (smallEtalePullbackCongr hfgk A ≪≫ fg.smallEtalePullbackComp k A).hom.app F ≫
        (smallEtalePullbackCongr hfg A ≪≫ f.smallEtalePullbackComp g A).hom.app
          ((k.smallEtalePullback A).obj F) := by
  have ha := sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app A f g k fg gk fgk
    hfg hgk hfgk hfgk' F
  have hinv {A₁ A₂ A₃ : Scheme.{u}} (x : A₁ ⟶ A₂) (y : A₂ ⟶ A₃) (xy : A₁ ⟶ A₃)
      (hxy : xy = x ≫ y) [(x.smallEtalePushforward A).IsRightAdjoint]
      [(y.smallEtalePushforward A).IsRightAdjoint] [(xy.smallEtalePushforward A).IsRightAdjoint]
      [((x ≫ y).smallEtalePushforward A).IsRightAdjoint] :
      (sheafPullbackComp' (x.smallEtaleBaseChangeComp y xy hxy).symm A _ _ _).symm =
        smallEtalePullbackCongr hxy A ≪≫ x.smallEtalePullbackComp y A := by
    rw [sheafPullbackComp'_smallEtaleBaseChangeComp]
    simp
  rw [← hinv f gk fgk hfgk', ← hinv g k gk hgk, ← hinv fg k fgk hfgk, ← hinv f g fg hfg,
    ← cancel_mono ((sheafPullbackComp' (f.smallEtaleBaseChangeComp g fg hfg).symm A _ _ _).hom.app
      ((k.smallEtalePullback A).obj F) ≫
      (sheafPullbackComp' (fg.smallEtaleBaseChangeComp k fgk hfgk).symm A _ _ _).hom.app F)]
  simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  rw [ha, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id_app]

/-- The square comparison `g⁻¹ ⋙ f'⁻¹ ≅ f⁻¹ ⋙ g'⁻¹` of a commutative square `f' ≫ g = g' ≫ f`
is the composite of the composition comparisons along `f' ≫ g` and along `g' ≫ f`, both onto the
inverse image along the diagonal `f' ≫ g`. -/
theorem smallEtalePullbackSquareIso_eq_sheafPullbackComp' {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    [(f.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint]
    [(g.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]
    (h : f' ≫ g = g' ≫ f) :
    have := f'.isRightAdjoint_smallEtalePushforward_comp g A
    f.smallEtalePullbackSquareIso g f' g' A h =
      sheafPullbackComp' (smallEtaleBaseChangeComp f' g).symm A _ _ _ ≪≫
        (sheafPullbackComp' (smallEtaleBaseChangeComp g' f (f' ≫ g) h).symm A _ _ _).symm := by
  intro _
  have := g'.isRightAdjoint_smallEtalePushforward_comp f A
  rw [smallEtalePullbackSquareIso_def, sheafPullbackComp'_smallEtaleBaseChangeComp,
    sheafPullbackComp'_smallEtaleBaseChangeComp]
  ext1
  simp

section Paste

attribute [local instance] isRightAdjoint_smallEtalePushforward_comp

variable {X Y X' Y' X'' Y'' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X') (p'' : Y'' ⟶ X'')
  (g : X' ⟶ X) (h : Y' ⟶ Y) (w : h ≫ p = p' ≫ g)
  (g' : X'' ⟶ X') (h' : Y'' ⟶ Y') (w' : h' ≫ p' = p'' ≫ g')
  (w'' : (h' ≫ h) ≫ p = p'' ≫ (g' ≫ g))

/-- **Pasting the coefficient comparisons.** The comparison `(h ∘ h')⁻¹ p⁻¹ ≅ p''⁻¹ (g ∘ g')⁻¹`
of the pasted square `(h' ≫ h) ≫ p = p'' ≫ (g' ≫ g)` is `(h ∘ h')⁻¹ ≅ h'⁻¹ h⁻¹`, followed by
`h'⁻¹` of the comparison of `h ≫ p = p' ≫ g`, the comparison of `h' ≫ p' = p'' ≫ g'`, and
`p''⁻¹` of `g'⁻¹ g⁻¹ ≅ (g ∘ g')⁻¹`. -/
@[reassoc]
theorem smallEtalePullbackSquareIso_hom_app_comp
    [(p.smallEtalePushforward A).IsRightAdjoint] [(p'.smallEtalePushforward A).IsRightAdjoint]
    [(p''.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint]
    [(h.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]
    [(h'.smallEtalePushforward A).IsRightAdjoint] (F : Sheaf (smallEtaleTopology X) A) :
    ((g' ≫ g).smallEtalePullbackSquareIso p (h' ≫ h) p'' A w'').hom.app F =
      (h'.smallEtalePullbackComp h A).hom.app ((p.smallEtalePullback A).obj F) ≫
        (h'.smallEtalePullback A).map ((g.smallEtalePullbackSquareIso p h p' A w).hom.app F) ≫
          (g'.smallEtalePullbackSquareIso p' h' p'' A w').hom.app
              ((g.smallEtalePullback A).obj F) ≫
            (p''.smallEtalePullback A).map ((g'.smallEtalePullbackComp g A).inv.app F) := by
  have := h.isRightAdjoint_smallEtalePushforward_comp p A
  have := h'.isRightAdjoint_smallEtalePushforward_comp p' A
  have := (h' ≫ h).isRightAdjoint_smallEtalePushforward_comp p A
  -- Write every comparison through the composition comparisons onto the diagonals.
  rw [smallEtalePullbackSquareIso_eq_sheafPullbackComp',
    smallEtalePullbackSquareIso_eq_sheafPullbackComp',
    smallEtalePullbackSquareIso_eq_sheafPullbackComp']
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app, Functor.map_comp,
    Category.assoc]
  -- Associativity for `h', h, p` turns the comparison along `h' ≫ h, p` into those along
  -- `h, p` and `h', h ≫ p`; the common factor cancels.
  rw [← cancel_epi ((sheafPullbackComp' (smallEtaleBaseChangeComp h' h).symm A
    (smallEtaleTopology Y) (smallEtaleTopology Y') (smallEtaleTopology Y'')).hom.app _),
    Iso.hom_inv_id_app_assoc,
    sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app_assoc A h' h p (h' ≫ h) (h ≫ p)
      ((h' ≫ h) ≫ p) rfl rfl rfl (Category.assoc _ _ _) F]
  congr 1
  -- Associativity for `h', p', g`: the comparison along `h', h ≫ p` becomes those along
  -- `p', g` and `h' ≫ p', g`; the next common factor cancels.
  rw [← cancel_epi ((h'.smallEtalePullback A).map
      ((sheafPullbackComp' (smallEtaleBaseChangeComp p' g (h ≫ p) w).symm A
        (smallEtaleTopology X) (smallEtaleTopology X') (smallEtaleTopology Y')).hom.app F)),
    ← sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app_assoc A h' p' g (h' ≫ p') (h ≫ p)
      ((h' ≫ h) ≫ p) rfl w (by rw [Category.assoc, Category.assoc, w])
      (Category.assoc _ _ _) F,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  congr 1
  -- Associativity for `p'', g', g` gives the remaining identification.
  rw [← cancel_mono ((sheafPullbackComp' (smallEtaleBaseChangeComp p'' (g' ≫ g) ((h' ≫ h) ≫ p)
    w'').symm A (smallEtaleTopology X) (smallEtaleTopology X'')
    (smallEtaleTopology Y'')).hom.app F)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app A p'' g' g (h' ≫ p') (g' ≫ g)
      ((h' ≫ h) ≫ p) w' rfl (by rw [Category.assoc, Category.assoc, w]) w'' F,
    Iso.inv_hom_id_app_assoc]

/-- The inverse-image comparison of the outer rectangle is the composite of the two
square comparisons and the composition isomorphisms of the outer edges. -/
theorem smallEtalePullbackSquareIso_paste
    [(p.smallEtalePushforward A).IsRightAdjoint] [(p'.smallEtalePushforward A).IsRightAdjoint]
    [(p''.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint]
    [(h.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]
    [(h'.smallEtalePushforward A).IsRightAdjoint] :
    (g' ≫ g).smallEtalePullbackSquareIso p (h' ≫ h) p'' A (CommSq.horiz_comp ⟨w'⟩ ⟨w⟩).w =
      isoWhiskerLeft (p.smallEtalePullback A) (h'.smallEtalePullbackComp h A) ≪≫
        ((CatCommSq.vComp'
          ⟨g.smallEtalePullbackSquareIso p h p' A w⟩
          ⟨g'.smallEtalePullbackSquareIso p' h' p'' A w'⟩).iso ≪≫
          isoWhiskerRight (g'.smallEtalePullbackComp g A).symm (p''.smallEtalePullback A)) := by
  ext F
  simp [smallEtalePullbackSquareIso_hom_app_comp A p p' p'' g h w g' h' w'
    (CommSq.horiz_comp ⟨w'⟩ ⟨w⟩).w]

/-- The inverse-image square comparisons paste, with the composition isomorphisms for the
outer edges. The square is oriented so that taking mates gives direct-image exchange. -/
theorem smallEtalePullbackSquareIso_hom_paste
    [(p.smallEtalePushforward A).IsRightAdjoint] [(p'.smallEtalePushforward A).IsRightAdjoint]
    [(p''.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint]
    [(h.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]
    [(h'.smallEtalePushforward A).IsRightAdjoint] :
    (p.smallEtalePullbackSquareIso (g' ≫ g) p'' (h' ≫ h) A
      (CommSq.horiz_comp ⟨w'⟩ ⟨w⟩).w.symm).hom =
      ((TwoSquare.hComp
        (p.smallEtalePullbackSquareIso g p' h A w.symm).hom
        (p'.smallEtalePullbackSquareIso g' p'' h' A w'.symm).hom).whiskerTop
          (g'.smallEtalePullbackComp g A).hom).whiskerBottom
          (h'.smallEtalePullbackComp h A).inv := by
  rw [← smallEtalePullbackSquareIso_symm (g' ≫ g) p (h' ≫ h) p'' A
      (CommSq.horiz_comp ⟨w'⟩ ⟨w⟩).w,
    smallEtalePullbackSquareIso_paste A p p' p'' g h w g' h' w']
  have he := congrArg Iso.hom (smallEtalePullbackSquareIso_symm g p h p' A w)
  have he' := congrArg Iso.hom (smallEtalePullbackSquareIso_symm g' p' h' p'' A w')
  simp only [Iso.symm_hom] at he he'
  ext F : 2
  simp [he, he']

end Paste

end AlgebraicGeometry.Scheme.Hom
