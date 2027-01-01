/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTwo

/-!
# Postcomposition absoluteness and one-variable specialization for derived functors

Let `Φ : LocalizerMorphism W₁ W₂`. If a functor on the localization at `W₂` is computed by `F` on
the objects `Φ.functor.obj X₁`, then `Φ.Derives F` holds, that is, `Φ.functor ⋙ F` inverts `W₁`
(`CategoryTheory.LocalizerMorphism.Derives.of_isIso_app`).

When a localizer morphism `Φ : LocalizerMorphism W₁ W₂` is a left derivability structure and
`h : Φ.Derives F` holds (meaning `Φ.functor ⋙ F` inverts `W₁`), any left derived functor `(LF, α)`
of `F` is computed pointwise on `Φ.functor.obj X₁`, so it remains a left derived functor of
`F ⋙ G` after postcomposition with any functor `G : H ⥤ E`
(`CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor_comp`); dually, right derived
functors obtained from a right derivability structure are absolute
(`CategoryTheory.LocalizerMorphism.Derives.isRightDerivedFunctor_comp`). If two composable functors
are derived in this way and the first one sends the objects `Φ.functor.obj X₁` to objects of the
same kind for the second one, then the composite of their derived functors is a derived functor of
the composite (`CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor_vComp`,
`CategoryTheory.LocalizerMorphism.Derives.isRightDerivedFunctor_hComp`). Specializing to product
localizers yields two-variable postcomposition absoluteness for
`CategoryTheory.Functor.IsLeftDerivedFunctor₂`
(`CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor₂_comp`), the existence of left
derived bifunctors (`CategoryTheory.LocalizerMorphism.Derives.hasLeftDerivedFunctor₂`) and their
recognition (`CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor₂_iff_isIso`), and
one-variable left derived functor characterizations via
`CategoryTheory.Functor.bifunctorCounit₁` and
`CategoryTheory.Functor.bifunctorCounit₂`
(`CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor_bifunctorCounit₁`,
`CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor_bifunctorCounit₂`).

For localizer morphisms `Φ₁` and `Φ₂`, a bifunctor `F₀` is derived by `Φ₁.prod Φ₂` as soon as `Φ₂`
derives `F₀.obj (Φ₁.functor.obj X₁)` for every `X₁` and `Φ₁` derives
`F₀.flip.obj (Φ₂.functor.obj X₂)` for every `X₂`
(`CategoryTheory.LocalizerMorphism.Derives.prod_uncurry`). Conversely, if `Φ₁.prod Φ₂` derives `F₀`,
then the first condition holds when the source class of `Φ₁` contains identities
(`CategoryTheory.LocalizerMorphism.Derives.obj`), and the second when the source class of `Φ₂` does
(`CategoryTheory.LocalizerMorphism.Derives.flip_obj`).

## References

* B. Kahn and G. Maltsiniotis, *Structures de dérivabilité*, Adv. Math. 218 (2008), 1286–1318.
* J. Riou, *Formalization of derived categories in Lean/mathlib*, Ann. Formaliz. Math. 1 (2025),
  1–42, §5.3.
-/

public section

namespace CategoryTheory.LocalizerMorphism.Derives

section OneVariable

variable {C₁ C₂ D₂ H E : Type*} [Category* C₁] [Category* C₂] [Category* D₂]
  [Category* H] [Category* E]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {Φ : LocalizerMorphism W₁ W₂} {F : C₂ ⥤ H}

/-- If a functor `F` receives a natural transformation `α : L₂ ⋙ LF ⟶ F` which is invertible on the
objects `Φ.functor.obj X₁`, where `L₂` inverts `W₂`, then `Φ` derives `F`. This is the case for a
functor computed by `F` on these objects, before it is known to be a derived functor. -/
lemma of_isIso_app {L₂ : C₂ ⥤ D₂} (hL₂ : W₂.IsInvertedBy L₂) {LF : D₂ ⥤ H} (α : L₂ ⋙ LF ⟶ F)
    (hα : ∀ X₁, IsIso (α.app (Φ.functor.obj X₁))) : Φ.Derives F := by
  intro X₁ Y₁ f hf
  have := hL₂ _ (Φ.map _ hf)
  have : IsIso ((L₂ ⋙ LF).map (Φ.functor.map f)) := by dsimp; infer_instance
  exact IsIso.of_isIso_fac_left (α.naturality (Φ.functor.map f)).symm

/-- If `Φ` derives `F : C₂ ⥤ H`, then `Φ` also derives `F ⋙ G` for every functor `G : H ⥤ E`. -/
lemma comp (h : Φ.Derives F) (G : H ⥤ E) : Φ.Derives (F ⋙ G) :=
  MorphismProperty.IsInvertedBy.of_comp W₁ (Φ.functor ⋙ F) h G

/-- **Absoluteness under postcomposition.** If `Φ` is a left derivability structure deriving
`F : C₂ ⥤ H`, then postcomposing any left derived functor `(LF, α)` of `F` with an arbitrary
functor `G : H ⥤ E` yields a left derived functor of `F ⋙ G`. -/
lemma isLeftDerivedFunctor_comp (h : Φ.Derives F) [Φ.IsLeftDerivabilityStructure]
    {L₂ : C₂ ⥤ D₂} [L₂.IsLocalization W₂] {LF : D₂ ⥤ H}
    (α : L₂ ⋙ LF ⟶ F) [LF.IsLeftDerivedFunctor α W₂] (G : H ⥤ E) :
    (LF ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator L₂ LF G).inv ≫ Functor.whiskerRight α G) W₂ := by
  rw [(h.comp G).isLeftDerivedFunctor_iff_isIso]
  intro X₁
  have := h.isIso' α X₁
  dsimp
  infer_instance

/-- **Absoluteness under postcomposition**, right-derived version. If `Φ` is a right derivability
structure deriving `F : C₂ ⥤ H`, then postcomposing any right derived functor `(RF, α)` of `F` with
an arbitrary functor `G : H ⥤ E` yields a right derived functor of `F ⋙ G`. -/
lemma isRightDerivedFunctor_comp (h : Φ.Derives F) [Φ.IsRightDerivabilityStructure]
    {L₂ : C₂ ⥤ D₂} [L₂.IsLocalization W₂] {RF : D₂ ⥤ H}
    (α : F ⟶ L₂ ⋙ RF) [RF.IsRightDerivedFunctor α W₂] (G : H ⥤ E) :
    (RF ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight α G ≫ (Functor.associator L₂ RF G).hom) W₂ := by
  refine (h.comp G).isRightDerivedFunctor_of_isIso _ fun X₁ ↦ ?_
  have : IsIso (α.app (Φ.functor.obj X₁)) := h.isIso_of_isRightDerivedFunctor α X₁
  dsimp
  rw [Category.comp_id]
  infer_instance

end OneVariable

section Composition

open scoped TwoSquare

variable {C₁ C₂ C₁' C₂' C₂'' D D' D'' : Type*} [Category* C₁] [Category* C₂] [Category* C₁']
  [Category* C₂'] [Category* C₂''] [Category* D] [Category* D'] [Category* D'']
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {W₁' : MorphismProperty C₁'} {W₂' : MorphismProperty C₂'}
  {Φ : LocalizerMorphism W₁ W₂} {Φ' : LocalizerMorphism W₁' W₂'}
  {F : C₂ ⥤ C₂'} {F' : C₂' ⥤ C₂''} {L : C₂ ⥤ D} {L' : C₂' ⥤ D'} {L'' : C₂'' ⥤ D''}
  [L.IsLocalization W₂] [L'.IsLocalization W₂']

/-- **Composition of left derived functors.** Let `Φ` and `Φ'` be left derivability structures
deriving `F ⋙ L'` and `F' ⋙ L''`, where `L'` is a localization functor, and suppose that `F` sends
the objects `Φ.functor.obj X` into the essential image of `Φ'.functor`. If `(LF, α)` and
`(LF', α')` are left derived functors of `F ⋙ L'` and `F' ⋙ L''`, then `LF ⋙ LF'` is a left derived
functor of `(F ⋙ F') ⋙ L''`. Its counit is the vertical composition of the squares `α` and `α'`,
with components `LF'.map (α.app X) ≫ α'.app (F.obj X)`. -/
lemma isLeftDerivedFunctor_vComp [Φ.IsLeftDerivabilityStructure] [Φ'.IsLeftDerivabilityStructure]
    (h : Φ.Derives (F ⋙ L')) (h' : Φ'.Derives (F' ⋙ L''))
    (hF : ∀ X, Φ'.functor.essImage (F.obj (Φ.functor.obj X)))
    {LF : D ⥤ D'} {LF' : D' ⥤ D''} (α : TwoSquare L F LF L') (α' : TwoSquare L' F' LF' L'')
    [LF.IsLeftDerivedFunctor α W₂] [LF'.IsLeftDerivedFunctor α' W₂'] :
    (LF ⋙ LF').IsLeftDerivedFunctor (α ≫ᵥ α') W₂ := by
  have hα (X : C₁) : IsIso ((α ≫ᵥ α').app (Φ.functor.obj X)) := by
    have := h.isIso' α X
    obtain ⟨Y, ⟨e⟩⟩ := hF X
    have : IsIso (α'.app (F.obj (Φ.functor.obj X))) :=
      (NatTrans.isIso_app_iff_of_iso α' e).1 (h'.isIso' α' Y)
    rw [TwoSquare.vComp_app]
    infer_instance
  exact (of_isIso_app (Localization.inverts L W₂) (α ≫ᵥ α') hα).isLeftDerivedFunctor_of_isIso _ hα

/-- **Composition of right derived functors.** Let `Φ` and `Φ'` be right derivability structures
deriving `F ⋙ L'` and `F' ⋙ L''`, where `L'` is a localization functor, and suppose that `F` sends
the objects `Φ.functor.obj X` into the essential image of `Φ'.functor`. If `(RF, α)` and
`(RF', α')` are right derived functors of `F ⋙ L'` and `F' ⋙ L''`, then `RF ⋙ RF'` is a right
derived functor of `(F ⋙ F') ⋙ L''`. Its unit is the horizontal composition of the squares `α` and
`α'`, with components `α'.app (F.obj X) ≫ RF'.map (α.app X)`. In particular, Mathlib's comparison
morphism `Functor.natTransOfIsRightDerivedFunctorComp` is an isomorphism in this case. -/
lemma isRightDerivedFunctor_hComp [Φ.IsRightDerivabilityStructure]
    [Φ'.IsRightDerivabilityStructure]
    (h : Φ.Derives (F ⋙ L')) (h' : Φ'.Derives (F' ⋙ L''))
    (hF : ∀ X, Φ'.functor.essImage (F.obj (Φ.functor.obj X)))
    {RF : D ⥤ D'} {RF' : D' ⥤ D''} (α : TwoSquare F L L' RF) (α' : TwoSquare F' L' L'' RF')
    [RF.IsRightDerivedFunctor α W₂] [RF'.IsRightDerivedFunctor α' W₂'] :
    (RF ⋙ RF').IsRightDerivedFunctor (α ≫ₕ α') W₂ := by
  have hα (X : C₁) : IsIso ((α ≫ₕ α').app (Φ.functor.obj X)) := by
    have := h.isIso_of_isRightDerivedFunctor α X
    obtain ⟨Y, ⟨e⟩⟩ := hF X
    have : IsIso (α'.app (F.obj (Φ.functor.obj X))) :=
      (NatTrans.isIso_app_iff_of_iso α' e).1 (h'.isIso_of_isRightDerivedFunctor α' Y)
    rw [TwoSquare.hComp_app]
    infer_instance
  have hd : Φ.Derives ((F ⋙ F') ⋙ L'') := by
    intro X Y f hf
    have : IsIso ((L ⋙ RF ⋙ RF').map (Φ.functor.map f)) :=
      MorphismProperty.IsInvertedBy.of_comp W₁ _ (Φ.inverts L) (RF ⋙ RF') f hf
    exact IsIso.of_isIso_fac_right ((α ≫ₕ α').naturality (Φ.functor.map f))
  exact hd.isRightDerivedFunctor_of_isIso _ hα

end Composition

section TwoVariables

open CategoryTheory.Functor

variable {C₀ C₁ C₂ D₁ D₂ H E : Type*}
  [Category* C₀] [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [Category* H] [Category* E]
  {W₀ : MorphismProperty C₀} {F₀ : C₁ ⥤ C₂ ⥤ H}

/-- If `Φ` derives the uncurried bifunctor `uncurry.obj F₀`, then `Φ` also derives the uncurried
postcomposition `uncurry.obj (F₀ ⋙ (whiskeringRight C₂ H E).obj G)` for every `G : H ⥤ E`. -/
lemma uncurry_postcompose {W' : MorphismProperty (C₁ × C₂)} {Φ : LocalizerMorphism W₀ W'}
    (h : Φ.Derives (uncurry.obj F₀)) (G : H ⥤ E) :
    Φ.Derives (uncurry.obj (F₀ ⋙ (whiskeringRight C₂ H E).obj G)) :=
  (MorphismProperty.IsInvertedBy.iff_of_iso W₀
    (Functor.isoWhiskerLeft Φ.functor
      (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩; simp) :
        uncurry.obj (F₀ ⋙ (whiskeringRight C₂ H E).obj G) ≅ uncurry.obj F₀ ⋙ G))).2
    (h.comp G)

/-- **Two-variable absoluteness under postcomposition.** If `Φ` is a left derivability structure on
`W₁.prod W₂` deriving `uncurry.obj F₀`, then postcomposing any left derived bifunctor `(LF, α)` of
`F₀` with an arbitrary functor `G : H ⥤ E` yields a left derived bifunctor of
`F₀ ⋙ (whiskeringRight C₂ H E).obj G`. -/
lemma isLeftDerivedFunctor₂_comp
    {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
    [W₁.ContainsIdentities] [W₂.ContainsIdentities]
    {Φ : LocalizerMorphism W₀ (W₁.prod W₂)} [Φ.IsLeftDerivabilityStructure]
    (h : Φ.Derives (uncurry.obj F₀))
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
    {LF : D₁ ⥤ D₂ ⥤ H} (α : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶ F₀)
    [LF.IsLeftDerivedFunctor₂ α W₁ W₂] (G : H ⥤ E) :
    (LF ⋙ (whiskeringRight D₂ H E).obj G).IsLeftDerivedFunctor₂
      (Functor.whiskerRight α ((whiskeringRight C₂ H E).obj G)) W₁ W₂ := by
  rw [Functor.IsLeftDerivedFunctor₂, (h.uncurry_postcompose G).isLeftDerivedFunctor_iff_isIso]
  intro X₀
  have := h.isIso' (whiskeringLeft₂HomEquiv α) X₀
  dsimp [whiskeringLeft₂HomEquiv] at this ⊢
  infer_instance

/-- If a left derivability structure `Φ` on `W₁.prod W₂` derives `uncurry.obj F₀`, then the
bifunctor `F₀` has a left derived bifunctor with respect to `W₁` and `W₂`. -/
lemma hasLeftDerivedFunctor₂ {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
    {Φ : LocalizerMorphism W₀ (W₁.prod W₂)} [Φ.IsLeftDerivabilityStructure]
    (h : Φ.Derives (uncurry.obj F₀)) : F₀.HasLeftDerivedFunctor₂ W₁ W₂ := by
  have := h.hasPointwiseLeftDerivedFunctor
  exact hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _

section Prod

variable {C₀₁ C₀₂ : Type*} [Category* C₀₁] [Category* C₀₂]
  {W₀₁ : MorphismProperty C₀₁} {W₀₂ : MorphismProperty C₀₂}
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {Φ₁ : LocalizerMorphism W₀₁ W₁} {Φ₂ : LocalizerMorphism W₀₂ W₂}

/-- If `Φ₁.prod Φ₂` derives `uncurry.obj F₀`, then fixing an object `X₁ : C₀₁` in the first
variable yields `Φ₂.Derives (F₀.obj (Φ₁.functor.obj X₁))`. -/
lemma obj [W₀₁.ContainsIdentities]
    (h : (Φ₁.prod Φ₂).Derives (uncurry.obj F₀)) (X₁ : C₀₁) :
    Φ₂.Derives (F₀.obj (Φ₁.functor.obj X₁)) := by
  intro X₂ Y₂ f₂ hf₂
  simpa [LocalizerMorphism.prod, uncurry] using
    h ((𝟙 X₁, f₂) : (X₁, X₂) ⟶ (X₁, Y₂)) ⟨W₀₁.id_mem X₁, hf₂⟩

/-- If `Φ₁.prod Φ₂` derives `uncurry.obj F₀`, then fixing an object `X₂ : C₀₂` in the second
variable yields `Φ₁.Derives (F₀.flip.obj (Φ₂.functor.obj X₂))`. -/
lemma flip_obj [W₀₂.ContainsIdentities]
    (h : (Φ₁.prod Φ₂).Derives (uncurry.obj F₀)) (X₂ : C₀₂) :
    Φ₁.Derives (F₀.flip.obj (Φ₂.functor.obj X₂)) := by
  intro X₁ Y₁ f₁ hf₁
  simpa [LocalizerMorphism.prod, uncurry] using
    h ((f₁, 𝟙 X₂) : (X₁, X₂) ⟶ (Y₁, X₂)) ⟨hf₁, W₀₂.id_mem X₂⟩

/-- If `Φ₂` derives `F₀.obj (Φ₁.functor.obj X₁)` for every object `X₁`, and `Φ₁` derives
`F₀.flip.obj (Φ₂.functor.obj X₂)` for every object `X₂`, then `Φ₁.prod Φ₂` derives
`uncurry.obj F₀`. -/
lemma prod_uncurry (h₁ : ∀ X₁ : C₀₁, Φ₂.Derives (F₀.obj (Φ₁.functor.obj X₁)))
    (h₂ : ∀ X₂ : C₀₂, Φ₁.Derives (F₀.flip.obj (Φ₂.functor.obj X₂))) :
    (Φ₁.prod Φ₂).Derives (uncurry.obj F₀) := by
  intro X Y f hf
  have h₁' : IsIso ((F₀.obj (Φ₁.functor.obj Y.1)).map (Φ₂.functor.map f.2)) := h₁ Y.1 f.2 hf.2
  have h₂' : IsIso ((F₀.map (Φ₁.functor.map f.1)).app (Φ₂.functor.obj X.2)) := h₂ X.2 f.1 hf.1
  simpa [LocalizerMorphism.prod, uncurry] using IsIso.comp_isIso' h₂' h₁'

/-- Suppose that the left derivability structure `Φ₁.prod Φ₂` derives `uncurry.obj F₀`. A bifunctor
`LF` with `α : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶ F₀` is a left derived bifunctor of
`F₀` if and only if `α` is invertible at the pairs `(Φ₁.functor.obj X₁, Φ₂.functor.obj X₂)`. -/
lemma isLeftDerivedFunctor₂_iff_isIso [W₁.ContainsIdentities] [W₂.ContainsIdentities]
    [(Φ₁.prod Φ₂).IsLeftDerivabilityStructure] (h : (Φ₁.prod Φ₂).Derives (uncurry.obj F₀))
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
    {LF : D₁ ⥤ D₂ ⥤ H} (α : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶ F₀) :
    LF.IsLeftDerivedFunctor₂ α W₁ W₂ ↔
      ∀ (X₁ : C₀₁) (X₂ : C₀₂),
        IsIso ((α.app (Φ₁.functor.obj X₁)).app (Φ₂.functor.obj X₂)) := by
  rw [Functor.IsLeftDerivedFunctor₂, h.isLeftDerivedFunctor_iff_isIso]
  -- The component of `whiskeringLeft₂HomEquiv α` at a pair is by definition that of `α`.
  exact Prod.forall

section BifunctorCounit

variable [W₁.ContainsIdentities] [W₂.ContainsIdentities]
  [(Φ₁.prod Φ₂).IsLeftDerivabilityStructure]
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  {LF : D₁ ⥤ D₂ ⥤ H} (h : (Φ₁.prod Φ₂).Derives (uncurry.obj F₀))
  (α : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶ F₀) [LF.IsLeftDerivedFunctor₂ α W₁ W₂]

include h in
/-- If `Φ₁.prod Φ₂` is a left derivability structure deriving `uncurry.obj F₀` and `Φ₂` is a left
derivability structure, then evaluating any left derived bifunctor `(LF, α)` of `F₀` at
`L₁.obj (Φ₁.functor.obj X₁)` yields a left derived functor of `F₀.obj (Φ₁.functor.obj X₁)` via
`Functor.bifunctorCounit₁`. -/
lemma isLeftDerivedFunctor_bifunctorCounit₁ [W₀₁.ContainsIdentities]
    [Φ₂.IsLeftDerivabilityStructure] (X₁ : C₀₁) :
    (LF.obj (L₁.obj (Φ₁.functor.obj X₁))).IsLeftDerivedFunctor
      (bifunctorCounit₁ α (Φ₁.functor.obj X₁)) W₂ := by
  rw [(h.obj X₁).isLeftDerivedFunctor_iff_isIso]
  intro X₂
  simpa [bifunctorCounit₁, whiskeringLeft₂HomEquiv, LocalizerMorphism.prod] using
    h.isIso' (whiskeringLeft₂HomEquiv α) (X₁, X₂)

include h in
/-- If `Φ₁.prod Φ₂` is a left derivability structure deriving `uncurry.obj F₀` and `Φ₁` is a left
derivability structure, then evaluating the flipped left derived bifunctor `(LF.flip, α)` at
`L₂.obj (Φ₂.functor.obj X₂)` yields a left derived functor of `F₀.flip.obj (Φ₂.functor.obj X₂)` via
`Functor.bifunctorCounit₂`. -/
lemma isLeftDerivedFunctor_bifunctorCounit₂ [W₀₂.ContainsIdentities]
    [Φ₁.IsLeftDerivabilityStructure] (X₂ : C₀₂) :
    (LF.flip.obj (L₂.obj (Φ₂.functor.obj X₂))).IsLeftDerivedFunctor
      (bifunctorCounit₂ α (Φ₂.functor.obj X₂)) W₁ := by
  rw [(h.flip_obj X₂).isLeftDerivedFunctor_iff_isIso]
  intro X₁
  simpa [bifunctorCounit₂, whiskeringLeft₂HomEquiv, LocalizerMorphism.prod] using
    h.isIso' (whiskeringLeft₂HomEquiv α) (X₁, X₂)

end BifunctorCounit

end Prod

end TwoVariables

end CategoryTheory.LocalizerMorphism.Derives
