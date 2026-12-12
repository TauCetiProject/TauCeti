/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.PullbackHom
import TauCeti.CategoryTheory.Adjunction.Unique
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Mapping spaces and level smash products

The isomorphism `mappingSpaceLevelSmashIso` identifies `Map(X ∧ K, E)` with
`Map_*(K, Map(X, E))` naturally in the spectrum `X`, pointed simplicial set `K`, and target
`E`. Its construction uses the module associator and the free degree-zero comparison.

Thus mapping out of a pushout-product gives a pullback-hom corner. In particular the property
of inducing a trivial fibration into a fixed target is closed under pushout-products with
based monomorphisms and under passing from a class to its generated left lifting class.
For any family of maps of spectra the localization cells built from free horns and boundary
pushout-products therefore give the expected mapping-space test
(`rlp_monomorphisms_mappingSpace_of_boundary_cells`).

## References

* Hovey, Shipley and Smith, *Symmetric spectra*, §§3.4 and 5.1.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial DayFunctor

namespace CategoryTheory.Mod

/-- Tensoring a left module twice on the right is naturally isomorphic to tensoring it
by the product. The associator respects the action carried by the first factor. -/
noncomputable def tensorLeftAssoc {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (M : Mod C A) (K : C) :
    tensorLeft ((tensorLeft M).obj K) ≅ MonoidalCategory.tensorLeft K ⋙ tensorLeft M :=
  NatIso.ofComponents (fun L ↦ mkIso
    (M := (tensorLeft ((tensorLeft M).obj K)).obj L)
    (N := (tensorLeft M).obj (K ⊗ L)) (α_ M.X K L) (by
    change ((tensorLeft ((tensorLeft M).obj K)).obj L).mod.smul ≫ (α_ M.X K L).hom = _
    rw [tensorLeft_smul]
    simp only [tensorLeft_smul, selfLeftAction_actionHomRight, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left]
    dsimp only [selfLeftAction_actionObj]
    rw [pentagon_inv_inv_hom_hom_inv_assoc])) (by
      intro L L' f
      apply Mod.Hom.ext
      simp only [comp_hom', Hom.mk'_hom, mkIso_hom_hom, Functor.comp_map]
      exact associator_naturality_right _ _ f)

/-- The inverse of the module associator is the ordinary inverse associator on carriers. -/
@[simp]
lemma tensorLeftAssoc_inv_app_hom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (M : Mod C A) (K L : C) :
    ((tensorLeftAssoc M K).inv.app L).hom = (α_ M.X K L).inv := by
  simp [tensorLeftAssoc]

end CategoryTheory.Mod

namespace TauCeti.SymmetricSpectrum

open PointedSSet

/-- Two successive levelwise smash products with pointed simplicial sets agree with one
levelwise smash product with their smash product. -/
noncomputable def levelSmashAssoc (X : SymmetricSpectrum) (K : PointedSSet.{0}) :
    levelSmash ((levelSmash X).obj K) ≅ tensorLeft K ⋙ levelSmash X :=
  Functor.isoWhiskerLeft (SymmetricSequence.free 0)
    (Mod.tensorLeftAssoc X ((SymmetricSequence.free 0).obj K)) ≪≫
  (Functor.associator _ _ _).symm ≪≫
  Functor.isoWhiskerRight (SymmetricSequence.freeTensorFreeZeroIso 0 K) (Mod.tensorLeft X) ≪≫
  Functor.associator _ _ _

/-- The inverse level associator first expands the degree-zero generators and then
reassociates the Day convolution. -/
lemma levelSmashAssoc_inv_app_hom (X : SymmetricSpectrum) (K L : PointedSSet.{0}) :
    ((levelSmashAssoc X K).inv.app L).hom =
      X.X ◁ (SymmetricSequence.freeTensorFreeZeroIso 0 K).inv.app L ≫
        (α_ X.X ((SymmetricSequence.free 0).obj K) ((SymmetricSequence.free 0).obj L)).inv := by
  simp [levelSmashAssoc]

/-- Naturality of the level associator in the spectrum. -/
@[reassoc]
lemma levelSmashAssoc_inv_app_naturality_left {X Y : SymmetricSpectrum}
    (f : X ⟶ Y) (K L : PointedSSet.{0}) :
    (levelSmashRight (K ⊗ L)).map f ≫ (levelSmashAssoc Y K).inv.app L =
      (levelSmashAssoc X K).inv.app L ≫
        (levelSmashRight L).map ((levelSmashRight K).map f) := by
  apply Mod.Hom.ext
  rw [Mod.comp_hom', Mod.comp_hom', levelSmashAssoc_inv_app_hom, levelSmashAssoc_inv_app_hom]
  simp only [levelSmashRight, Mod.tensorRight, Mod.Hom.mk'_hom]
  rw [← whisker_exchange_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (associator_inv_naturality_left f.hom _ _)

/-- Naturality of the level associator in the first pointed simplicial set. -/
@[reassoc]
lemma levelSmashAssoc_inv_app_naturality_middle (X : SymmetricSpectrum)
    {K K' : PointedSSet.{0}} (g : K ⟶ K') (L : PointedSSet.{0}) :
    (levelSmash X).map (g ▷ L) ≫ (levelSmashAssoc X K').inv.app L =
      (levelSmashAssoc X K).inv.app L ≫ (levelSmashRight L).map ((levelSmash X).map g) := by
  apply Mod.Hom.ext
  rw [Mod.comp_hom', Mod.comp_hom', levelSmashAssoc_inv_app_hom, levelSmashAssoc_inv_app_hom]
  simp only [levelSmash, Mod.tensorLeft, Mod.Hom.mk'_hom]
  rw [← whiskerLeft_comp_assoc, SymmetricSequence.freeTensorFreeZeroIso_inv_app_naturality,
    whiskerLeft_comp_assoc, Category.assoc, associator_inv_naturality_middle]

/-- The based mapping space turns a level smash product in the source into an internal hom
in pointed simplicial sets: `Map(X ∧ K, E) ≅ Map_*(K, Map(X, E))`. -/
noncomputable def mappingSpaceLevelSmashIso (X : SymmetricSpectrum) (K : PointedSSet.{0}) :
    mappingSpace ((levelSmash X).obj K) ≅ mappingSpace X ⋙ CategoryTheory.ihom K :=
  (levelSmashMappingSpaceAdjunction ((levelSmash X).obj K)).rightAdjointUniq
    (((CategoryTheory.ihom.adjunction K).comp (levelSmashMappingSpaceAdjunction X)).ofNatIsoLeft
      (levelSmashAssoc X K).symm)

/-- Under the mapping-space isomorphism, a family parametrized by `L` is the transpose
of the corresponding family parametrized by `K ∧ L`. -/
@[reassoc]
lemma homEquiv_comp_mappingSpaceLevelSmashIso_hom_app (X : SymmetricSpectrum)
    (K L : PointedSSet.{0}) (E : SymmetricSpectrum)
    (f : (levelSmash ((levelSmash X).obj K)).obj L ⟶ E) :
    (levelSmashMappingSpaceAdjunction ((levelSmash X).obj K)).homEquiv L E f ≫
        (mappingSpaceLevelSmashIso X K).hom.app E =
      MonoidalClosed.curry ((levelSmashMappingSpaceAdjunction X).homEquiv (K ⊗ L) E
        ((levelSmashAssoc X K).inv.app L ≫ f)) := by
  let adj := ((CategoryTheory.ihom.adjunction K).comp
    (levelSmashMappingSpaceAdjunction X)).ofNatIsoLeft (levelSmashAssoc X K).symm
  rw [mappingSpaceLevelSmashIso, Adjunction.homEquiv_comp_rightAdjointUniq_hom_app _ adj]
  dsimp only [adj]
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv]
  rfl

/-- The transpose of the comparison is evaluation, reassociated and transposed once. -/
lemma uncurry_mappingSpaceLevelSmashIso_hom_app (X : SymmetricSpectrum) (K : PointedSSet.{0})
    (E : SymmetricSpectrum) :
    MonoidalClosed.uncurry ((mappingSpaceLevelSmashIso X K).hom.app E) =
      (levelSmashMappingSpaceAdjunction X).homEquiv
        (K ⊗ (mappingSpace ((levelSmash X).obj K)).obj E) E
        ((levelSmashAssoc X K).inv.app _ ≫
          (levelSmashMappingSpaceAdjunction ((levelSmash X).obj K)).counit.app E) := by
  rw [← Category.id_comp ((mappingSpaceLevelSmashIso X K).hom.app E),
    ← Adjunction.right_triangle_components
      (levelSmashMappingSpaceAdjunction ((levelSmash X).obj K)),
    ← Adjunction.homEquiv_unit, homEquiv_comp_mappingSpaceLevelSmashIso_hom_app,
    MonoidalClosed.uncurry_curry]

/-- Naturality in the smashed spectrum. -/
@[reassoc]
lemma mappingSpaceLevelSmashIso_hom_app_naturality_left
    {X Y : SymmetricSpectrum} (f : X ⟶ Y) (K : PointedSSet.{0}) (E : SymmetricSpectrum) :
    (mappingSpaceBifunctor.map ((levelSmashRight K).map f).op).app E ≫
      (mappingSpaceLevelSmashIso X K).hom.app E =
    (mappingSpaceLevelSmashIso Y K).hom.app E ≫
      (CategoryTheory.ihom K).map ((mappingSpaceBifunctor.map f.op).app E) := by
  let L := (mappingSpace ((levelSmash Y).obj K)).obj E
  let c := (levelSmashMappingSpaceAdjunction ((levelSmash Y).obj K)).counit.app E
  rw [← levelSmashMappingSpaceAdjunction₂.homEquiv_map_app_counit_app _ E,
    ParametrizedAdjunction.homEquiv_eq, levelSmashMappingSpaceAdjunction₂_adj,
    levelSmashMappingSpaceAdjunction₂_adj]
  change (levelSmashMappingSpaceAdjunction ((levelSmash X).obj K)).homEquiv L E
    ((levelSmashRight L).map ((levelSmashRight K).map f) ≫ c) ≫ _ = _
  rw [homEquiv_comp_mappingSpaceLevelSmashIso_hom_app]
  apply MonoidalClosed.uncurry_injective
  erw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_right,
    uncurry_mappingSpaceLevelSmashIso_hom_app,
    ← levelSmashAssoc_inv_app_naturality_left_assoc f K L c]
  have h := levelSmashMappingSpaceAdjunction₂.homEquiv_naturality_one f
    (X₂ := K ⊗ L) ((levelSmashAssoc Y K).inv.app L ≫ c)
  simp only [ParametrizedAdjunction.homEquiv_eq, levelSmashMappingSpaceAdjunction₂_adj] at h
  exact h

/-- Naturality in the pointed simplicial set. -/
@[reassoc]
lemma mappingSpaceLevelSmashIso_hom_app_naturality_middle
    (X : SymmetricSpectrum) {K K' : PointedSSet.{0}} (g : K ⟶ K') (E : SymmetricSpectrum) :
    (mappingSpaceBifunctor.map ((levelSmash X).map g).op).app E ≫
      (mappingSpaceLevelSmashIso X K).hom.app E =
    (mappingSpaceLevelSmashIso X K').hom.app E ≫
      (MonoidalClosed.pre g).app ((mappingSpace X).obj E) := by
  let L := (mappingSpace ((levelSmash X).obj K')).obj E
  let c := (levelSmashMappingSpaceAdjunction ((levelSmash X).obj K')).counit.app E
  rw [← levelSmashMappingSpaceAdjunction₂.homEquiv_map_app_counit_app _ E,
    ParametrizedAdjunction.homEquiv_eq, levelSmashMappingSpaceAdjunction₂_adj,
    levelSmashMappingSpaceAdjunction₂_adj]
  change (levelSmashMappingSpaceAdjunction ((levelSmash X).obj K)).homEquiv L E
    ((levelSmashRight L).map ((levelSmash X).map g) ≫ c) ≫ _ = _
  rw [homEquiv_comp_mappingSpaceLevelSmashIso_hom_app]
  apply MonoidalClosed.uncurry_injective
  erw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app,
    uncurry_mappingSpaceLevelSmashIso_hom_app,
    ← levelSmashAssoc_inv_app_naturality_middle_assoc X g L c]
  exact (levelSmashMappingSpaceAdjunction X).homEquiv_naturality_left (g ▷ L)
    ((levelSmashAssoc X K').inv.app L ≫ c)

/-- Compatibility of precomposition with either leg of a pushout-product, conjugated by
mapping-space isomorphisms. -/
private lemma mappingSpacePushout_leg {A B C E : SymmetricSpectrum}
    {a : A ⟶ B} {b : B ⟶ C} {c : A ⟶ C} (w : a ≫ b = c)
    {X Y : PointedSSet.{0}} (e : (mappingSpace C).obj E ≅ X)
    (u : (mappingSpace A).obj E ⟶ Y) {v : X ⟶ Y}
    (h : (mappingSpaceBifunctor.map c.op).app E ≫ u = e.hom ≫ v) :
    (e.inv ≫ (mappingSpaceBifunctor.map b.op).app E) ≫
      (mappingSpaceBifunctor.map a.op).app E ≫ u = v := by
  let G := mappingSpaceBifunctor.flip.obj E
  have he : G.map b.op ≫ G.map a.op = G.map c.op := by
    rw [← G.map_comp, ← op_comp, w]
  exact (Category.assoc e.inv (G.map b.op) (G.map a.op ≫ u)).trans
    ((Iso.inv_comp_eq e).2 ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) he).trans h)))

/-! ### Pushout-products and the mapping-space test -/

/-- Mapping out of a pushout-product gives a based pullback-hom corner. Its comparison map
is precomposition with the pushout-product after the inverse mapping-space isomorphism. -/
private noncomputable def mappingSpacePushoutObjObj
    {X Y E : SymmetricSpectrum} {i : X ⟶ Y} {K L : PointedSSet.{0}} {j : K ⟶ L}
    (Q : levelSmashBifunctor.PushoutObjObj i j) :
    MonoidalClosed.internalHom.PullbackObjObj j ((mappingSpaceBifunctor.map i.op).app E) where
  pt := (mappingSpace Q.pt).obj E
  fst := (mappingSpaceBifunctor.map Q.inl.op).app E ≫ (mappingSpaceLevelSmashIso Y K).hom.app E
  snd := (mappingSpaceBifunctor.map Q.inr.op).app E ≫ (mappingSpaceLevelSmashIso X L).hom.app E
  isPullback :=
    (Q.isPushout.op.flip.map (mappingSpaceBifunctor.flip.obj E)).of_iso
      (Iso.refl _) ((mappingSpaceLevelSmashIso Y K).app E)
      ((mappingSpaceLevelSmashIso X L).app E) ((mappingSpaceLevelSmashIso X K).app E)
      (Category.id_comp _).symm (Category.id_comp _).symm
      (mappingSpaceLevelSmashIso_hom_app_naturality_left i K E)
      (mappingSpaceLevelSmashIso_hom_app_naturality_middle X j E)
  π := (mappingSpaceLevelSmashIso Y L).inv.app E ≫ (mappingSpaceBifunctor.map Q.ι.op).app E
  π_fst := mappingSpacePushout_leg Q.inl_ι ((mappingSpaceLevelSmashIso Y L).app E)
    ((mappingSpaceLevelSmashIso Y K).hom.app E)
    (mappingSpaceLevelSmashIso_hom_app_naturality_middle Y j E)
  π_snd := mappingSpacePushout_leg Q.inr_ι ((mappingSpaceLevelSmashIso Y L).app E)
    ((mappingSpaceLevelSmashIso X L).hom.app E)
    (mappingSpaceLevelSmashIso_hom_app_naturality_left i L E)

/-- If mapping into `E` sends `i` to a trivial fibration, it does the same for the pushout
product with any based monomorphism. -/
theorem rlp_monomorphisms_mappingSpace_pushoutObjObjι
    {X Y E : SymmetricSpectrum} {i : X ⟶ Y} {K L : PointedSSet.{0}} {j : K ⟶ L}
    (hi : (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map i.op).app E).right)
    [Mono j.right] (Q : levelSmashBifunctor.PushoutObjObj i j) :
    (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map Q.ι.op).app E).right := by
  let e := (mappingSpaceLevelSmashIso Y L).app E
  have : IsIso e.inv.right := inferInstanceAs (IsIso (forgetBasepoint.map e.inv))
  refine ((monomorphisms SSet.{0}).rlp.cancel_left_of_respectsIso e.inv.right _).1 ?_
  exact rlp_monomorphisms_pullbackObjObjπ_of_rlp j ((mappingSpaceBifunctor.map i.op).app E)
    hi (mappingSpacePushoutObjObj Q)

/-- The mapping-space trivial fibration test, checked on a class of generators, extends to
its whole left lifting class. By adjunction it suffices to lift against the corresponding
cotensor corners. -/
theorem rlp_monomorphisms_mappingSpace_of_llp_rlp
    {T : MorphismProperty SymmetricSpectrum} {E : SymmetricSpectrum}
    (hT : ∀ ⦃X Y⦄ (i : X ⟶ Y), T i →
      (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map i.op).app E).right)
    {A B : SymmetricSpectrum} {f : A ⟶ B} (hf : T.rlp.llp f) :
    (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map f.op).app E).right := by
  intro K L j hj
  let P := Functor.PullbackObjObj.ofHasPullback simplicialCotensor j (terminal.from E)
  have he {X Y : SymmetricSpectrum} (i : X ⟶ Y) : HasLiftingProperty i P.π ↔
      HasLiftingProperty j ((mappingSpaceBifunctor.map i.op).app E).right := by
    let Q := Functor.PushoutObjObj.ofHasPushout simplicialTensor j i
    let R := Functor.PullbackObjObj.ofIsTerminal simplicialMappingSpace i
      (terminal.from E) terminalIsTerminal
    exact (simplicialTensorCotensorAdjunction₂.hasLiftingProperty_iff Q P).symm.trans
      (simplicialTensorMappingSpaceAdjunction₂.hasLiftingProperty_iff Q.flip R)
  exact (he f).1 (hf _ fun _ _ i hi ↦ (he i).2 (hT i hi j hj))

/-- For any family of maps of spectra, adjoin the pushout-products with the boundary
inclusions to the free horns. Mapping into an object lifting against these cells sends
every map in the generated left class to a trivial fibration. No smallness or model category
hypothesis is needed. -/
theorem rlp_monomorphisms_mappingSpace_of_boundary_cells
    {ι : Type u} {X Y : ι → SymmetricSpectrum} (i : ∀ a, X a ⟶ Y a)
    (Q : ∀ (m : ℕ) (a : ι),
      levelSmashBifunctor.PushoutObjObj (i a) (addBasepoint.map (SSet.boundary m).ι))
    {E : SymmetricSpectrum}
    (hE : (freeCells J.{0} ⊔ ofHoms fun b : ℕ × ι ↦ (Q b.1 b.2).ι).rlp (terminal.from E))
    {A B : SymmetricSpectrum} {f : A ⟶ B}
    (hf : (freeCells J.{0} ⊔ ofHoms fun b : ℕ × ι ↦ (Q b.1 b.2).ι).rlp.llp f) :
    (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map f.op).app E).right := by
  have h : levelFibrations (terminal.from E) := by
    rw [← rlp_freeCells_J]
    exact fun _ _ g hg ↦ hE _ (Or.inl hg)
  have := (levelFibrations_terminal_from_iff E).1 h
  have hi (a : ι) :
      (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map (i a).op).app E).right := by
    let P := Functor.PullbackObjObj.ofIsTerminal mappingSpaceBifunctor (i a)
      (terminal.from E) terminalIsTerminal
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    exact (addBasepointForgetAdjunction.hasLiftingProperty_iff (SSet.boundary m).ι P.π).1
      ((levelSmashMappingSpaceAdjunction₂.hasLiftingProperty_iff (Q m a) P).1
        (hE _ (Or.inr ⟨(m, a)⟩)))
  refine rlp_monomorphisms_mappingSpace_of_llp_rlp ?_ hf
  rintro _ _ g (hg | ⟨⟨m, a⟩⟩)
  · have hg' := le_llp_rlp (freeCells J.{0}) g hg
    rw [rlp_freeCells_J] at hg'
    exact rlp_monomorphisms_mappingSpaceBifunctor_map_app hg'
  · exact rlp_monomorphisms_mappingSpace_pushoutObjObjι (hi a) (Q m a)

end TauCeti.SymmetricSpectrum
