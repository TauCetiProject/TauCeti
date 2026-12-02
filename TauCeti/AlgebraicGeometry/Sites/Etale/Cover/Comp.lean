/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Map
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Assoc

/-!
# Composition law for morphisms of covers on étale cohomology

Let `h ≫ p = p' ≫ g` and `h' ≫ p' = p'' ≫ g'` be commutative squares of schemes, with
`p : Y ⟶ X`, `p' : Y' ⟶ X'` and `p'' : Y'' ⟶ X''`. Pasting them gives the square
`(h' ≫ h) ≫ p = p'' ≫ (g' ≫ g)`, and the maps of covers compose:
`(h ∘ h')^♯ = h'^♯ ∘ h^♯` on `Hⁿ(Y, p⁻¹ F)`, up to the identification
`g'⁻¹ g⁻¹ F ≅ (g ∘ g')⁻¹ F` of `smallEtalePullbackComp` on coefficients
(`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_comp`).

This is the general `CategoryTheory.Sheaf.H.coverMap_comp_apply`, transported along the
composition comparisons `(h ∘ h')⁻¹ ≅ h'⁻¹ h⁻¹` on the top and `(g ∘ g')⁻¹ ≅ g'⁻¹ g⁻¹` on the
bottom. Two inputs are needed. The coefficient comparison of the pasted square is the pasting of
the coefficient comparisons of the two squares
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_hom_app_comp`); after writing every
comparison through the diagonals of the squares, this is three instances of the associativity of
inverse image (`sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app`). The identifications of
the constant sheaves compose (`smallEtalePullbackConstantSheafIso_comp`).

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w u

open CategoryTheory Functor

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' X'' Y'' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X') (p'' : Y'' ⟶ X'')
  (g : X' ⟶ X) (h : Y' ⟶ Y) (w : h ≫ p = p' ≫ g)
  (g' : X'' ⟶ X') (h' : Y'' ⟶ Y') (w' : h' ≫ p' = p'' ≫ g')
  (w'' : (h' ≫ h) ≫ p = p'' ≫ (g' ≫ g))

/-- **Pasting the coefficient comparisons.** The comparison `(h ∘ h')⁻¹ p⁻¹ ≅ p''⁻¹ (g ∘ g')⁻¹`
of the pasted square `(h' ≫ h) ≫ p = p'' ≫ (g' ≫ g)` is `(h ∘ h')⁻¹ ≅ h'⁻¹ h⁻¹`, followed by
`h'⁻¹` of the comparison of `h ≫ p = p' ≫ g`, the comparison of `h' ≫ p' = p'' ≫ g'`, and
`p''⁻¹` of `g'⁻¹ g⁻¹ ≅ (g ∘ g')⁻¹`. -/
@[reassoc]
theorem smallEtalePullbackSquareIso_hom_app_comp (A : Type*) [Category* A]
    [(p.smallEtalePushforward A).IsRightAdjoint] [(p'.smallEtalePushforward A).IsRightAdjoint]
    [(p''.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint]
    [(h.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]
    [(h'.smallEtalePushforward A).IsRightAdjoint]
    [((g' ≫ g).smallEtalePushforward A).IsRightAdjoint]
    [((h' ≫ h).smallEtalePushforward A).IsRightAdjoint] (F : Sheaf (smallEtaleTopology X) A) :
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

noncomputable section

/-- **Composition law for morphisms of covers**: for squares `h ≫ p = p' ≫ g` and
`h' ≫ p' = p'' ≫ g'`, the map of the pasted square `(h' ≫ h) ≫ p = p'' ≫ (g' ≫ g)` is
`(h ∘ h')^♯ = h'^♯ ∘ h^♯`, followed by the identification `g'⁻¹ g⁻¹ F ≅ (g ∘ g')⁻¹ F` of
`smallEtalePullbackComp` on coefficients (de Jong–van der Put, §3.6). -/
theorem smallEtaleCoverMap_comp
    [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (smallEtaleTopology Y'') AddCommGrpCat.{u})]
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMap p p'' (g' ≫ g) (h' ≫ h) w'' F n x =
      Sheaf.H.map ((p''.smallEtalePullback AddCommGrpCat.{u}).map
          ((g'.smallEtalePullbackComp g AddCommGrpCat.{u}).inv.app F)) n
        (smallEtaleCoverMap p' p'' g' h' w' ((g.smallEtalePullback AddCommGrpCat.{u}).obj F) n
          (smallEtaleCoverMap p p' g h w F n x)) := by
  let M := AddCommGrpCat.of (ULift.{u} ℤ)
  let ψ := (g'.smallEtalePullbackComp g AddCommGrpCat.{u}).symm
  let e := g.smallEtalePullbackSquareIso p h p' AddCommGrpCat.{u} w
  let e' := g'.smallEtalePullbackSquareIso p' h' p'' AddCommGrpCat.{u} w'
  let e₂ := (CatCommSq.vComp' ⟨e⟩ ⟨e'⟩).iso ≪≫
    Functor.isoWhiskerRight ψ (p''.smallEtalePullback AddCommGrpCat.{u})
  have he : (g' ≫ g).smallEtalePullbackSquareIso p (h' ≫ h) p'' AddCommGrpCat.{u} w'' =
      Functor.isoWhiskerLeft (p.smallEtalePullback AddCommGrpCat.{u})
        (h'.smallEtalePullbackComp h AddCommGrpCat.{u}) ≪≫ e₂ := by
    ext F
    simp [e₂, ψ, e, e', smallEtalePullbackSquareIso_hom_app_comp p p' p'' g h w g' h' w' w'']
  have hεG : ((g' ≫ g).smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).symm =
      ((g'.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).symm ≪≫
        (g'.smallEtalePullback AddCommGrpCat.{u}).mapIso
          (g.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).symm) ≪≫ ψ.app _ := by
    rw [smallEtalePullbackConstantSheafIso_comp]
    ext1
    simp [ψ]
  simp only [smallEtaleCoverMap_eq_coverMap]
  rw [hεG, he, Sheaf.H.coverMap_congr]
  refine (Sheaf.H.coverMap_congr_base _ _ _ _ _ _ _ (CatCommSq.vComp' ⟨e⟩ ⟨e'⟩).iso ψ F x).trans ?_
  rw [Sheaf.H.coverMap_comp_apply]
  rfl

end

end AlgebraicGeometry.Scheme.Hom
