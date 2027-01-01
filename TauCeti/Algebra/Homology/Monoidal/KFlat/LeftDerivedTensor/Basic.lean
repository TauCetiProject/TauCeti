/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.Bifunctor
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
public import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Product
import TauCeti.Algebra.Homology.Monoidal.KFlat.Total

/-!
# Left derived tensor bifunctors from K-flat derivability structures

Let `C` be an abelian braided monoidal preadditive category satisfying the graded-tensor hypotheses
of `HomologicalComplex.monoidalCategory`. Whenever `(CochainComplex.KFlat.localizerMorphism C)` is a
left derivability structure on `CochainComplex C ℤ` with respect to quasi-isomorphisms, combining it
with `CategoryTheory.LocalizerMorphism.prod` produces product left derivability structures on
`CochainComplex C ℤ × CochainComplex C ℤ` that resolve either the first or the second factor by
K-flat complexes.

Consequently, for any functor `F : CochainComplex C ℤ ⥤ H` inverting quasi-isomorphisms, the
postcomposed total tensor bifunctor
`curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F`
satisfies `CategoryTheory.Functor.HasLeftDerivedFunctor₂` with respect to quasi-isomorphisms in both
variables (`CategoryTheory.Functor.hasLeftDerivedFunctor₂_tensor_of_inverts`). Moreover:
* any left derived bifunctor `(LF, α)` is computed on the nose whenever either factor is K-flat
  (`CategoryTheory.Functor.isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_isKFlat_left` and
  `CategoryTheory.Functor.isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_isKFlat_right`);
* fixing either variable yields a one-variable left derived functor via
  `CategoryTheory.Functor.bifunctorCounit₁` and `CategoryTheory.Functor.bifunctorCounit₂`
  (`CategoryTheory.Functor.isLeftDerivedFunctor_bifunctorCounit₁_of_isLeftDerivedFunctor₂_tensor`
  and
  `CategoryTheory.Functor.isLeftDerivedFunctor_bifunctorCounit₂_of_isLeftDerivedFunctor₂_tensor`);
* for a functor `F` derived by K-flat complexes which need not invert all quasi-isomorphisms, the
  same bifunctor is derived by resolving both factors, and a left derived bifunctor is one computed
  on pairs of K-flat complexes
  (`CochainComplex.KFlat.prod_localizerMorphism_derives_tensor_of_derives`,
  `CochainComplex.KFlat.isLeftDerivedFunctor₂_tensor_iff_isIso_of_derives`);
* `(LF, α)` is absolute, remaining a left derived bifunctor after postcomposition with any functor
  `G : H ⥤ E`
  (`CategoryTheory.Functor.isLeftDerivedFunctor₂_comp_of_isLeftDerivedFunctor₂_tensor`);
* when `HasDerivedCategory C` holds, `TauCeti.hasLeftDerivedFunctor₂_tensor` and
  `TauCeti.derivedTensor C` provide the canonical left derived tensor bifunctor `⊗^L` on
  `DerivedCategory C`, together with its universal counit `TauCeti.derivedTensorCounit C`,
  its naturality in both cochain variables (`TauCeti.derivedTensorCounit_naturality`),
  one-variable `IsLeftDerivedFunctor` instances, and K-flat object isomorphisms
  `CochainComplex.derivedTensorKFlatLeftIso` and `CochainComplex.derivedTensorKFlatRightIso`;
* for any left derived bifunctor `(LF, α)` of the tensor product on `DerivedCategory C`, the partial
  counits `Functor.bifunctorCounit₁ α P` and `Functor.bifunctorCounit₂ α Q` are isomorphisms when
  `P` or `Q` is K-flat, in particular a bounded-above complex of flat objects
  (`TauCeti.isIso_bifunctorCounit₁_of_boundedAbove_flat_of_isLeftDerivedFunctor₂_tensor`), for
  K-flat `P` the functor `LF.obj (DerivedCategory.Q.obj P)` is naturally isomorphic to
  `P.kFlatTensor` compatibly with morphisms of K-flat models
  (`TauCeti.leftDerivedTensorObjIsoKFlatTensor`,
  `TauCeti.leftDerivedTensorObjIsoKFlatTensor_naturality`), on the homotopy category the functors
  `LF.obj (DerivedCategory.Q.obj P)` and `LF.flip.obj (DerivedCategory.Q.obj P)` are the
  totalized tensor products with `P` on the left and on the right
  (`TauCeti.qhCompObjIsoOfIsKFlat`, `TauCeti.qhCompFlipObjIsoOfIsKFlat`), naturally in `P`
  (`TauCeti.Qh_map_whiskerRight_comp_qhCompObjIsoOfIsKFlat_inv`,
  `TauCeti.Qh_map_whiskerLeft_comp_qhCompFlipObjIsoOfIsKFlat_inv`), and derived tensoring
  with the unit complex `𝟙_ (CochainComplex C ℤ)` on either side is naturally isomorphic to the
  identity
  (`TauCeti.leftDerivedTensorLeftUnitor`, `TauCeti.leftDerivedTensorRightUnitor`).

When sequential colimits in `C` exist, are exact and commute with tensoring, and tensoring is right
exact, bounded-above complexes of flat objects are K-flat. The statements of this file about such
complexes assume this. On either side these complexes then compute the derived tensor product on
complex models as the ordinary totalized tensor product followed by `DerivedCategory.Q`
(`TauCeti.leftDerivedTensorObjModelIsoOfIsStrictlyLEFlat`,
`TauCeti.leftDerivedTensorFlipObjModelIsoOfIsStrictlyLEFlat`, and, for any target `F`,
`CategoryTheory.Functor.isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_boundedAbove_flat_left` and
`CategoryTheory.Functor.isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_boundedAbove_flat_right`).

For the canonical bifunctor `TauCeti.derivedTensor C`, the unit `𝟙_ C` placed in degree `0` is a
unit on both sides (`TauCeti.derivedTensorLeftUnitor`, `TauCeti.derivedTensorRightUnitor`), and
the two unitors agree on the unit (`TauCeti.derivedTensor_unitors_equal`, and
`TauCeti.leftDerivedTensor_unitors_equal` for any left derived tensor bifunctor).
The Koszul braiding induces `TauCeti.derivedTensorBraiding`, compatible in both directions with
the universal counit on complexes.
Modules over a commutative ring and sheaves of modules over a sheaf of commutative rings on a small
site are the main examples.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* B. Kahn and G. Maltsiniotis, *Structures de dérivabilité*, Adv. Math. 218 (2008), 1286–1318.
* J. Riou, *Formalization of derived categories in Lean/mathlib*, Ann. Formaliz. Math. 1 (2025),
  1–42, §5.3.4.
* [Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4),
  [Stacks Project, Tag 064L](https://stacks.math.columbia.edu/tag/064L), and
  [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]

namespace CategoryTheory.Functor

section GeneralTarget

variable {H : Type*} [Category* H]
  (F : CochainComplex C ℤ ⥤ H)
  (hF : (quasiIso C (.up ℤ)).IsInvertedBy F)

include hF

section HasLeftResolutions

variable [(CochainComplex.KFlat.localizerMorphism C).HasLeftResolutions]

/-- Resolving the first factor by K-flat complexes derives the postcomposition
`curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F` with any functor `F` that
inverts quasi-isomorphisms. -/
theorem derives_tensor_left_of_inverts :
    ((CochainComplex.KFlat.localizerMorphism C).prod
      (LocalizerMorphism.id (quasiIso C (.up ℤ)))).Derives
      (uncurry.obj (MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
        (whiskeringRight _ _ _).obj F)) := by
  rintro ⟨P₁, L₁⟩ ⟨P₂, L₂⟩ ⟨f₁, f₂⟩ ⟨hf₁, hf₂⟩
  have : QuasiIso f₁.hom := (CochainComplex.KFlat.quasiIso_iff _).1 hf₁
  have : QuasiIso f₂ := (mem_quasiIso_iff _).1 hf₂
  have : IsIso (F.map (f₁.hom ▷ L₁)) := hF _ ((mem_quasiIso_iff _).2 inferInstance)
  have : IsIso (F.map (P₂.obj ◁ f₂)) := hF _ ((mem_quasiIso_iff _).2 inferInstance)
  dsimp [uncurry, LocalizerMorphism.prod, LocalizerMorphism.id]
  rw [CochainComplex.KFlat.localizerMorphism_functor]
  simp only [ObjectProperty.ι_map, ObjectProperty.ι_obj]
  infer_instance

/-- Resolving the second factor by K-flat complexes derives the postcomposition
`curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F` with any functor `F` that
inverts quasi-isomorphisms. -/
theorem derives_tensor_right_of_inverts :
    ((LocalizerMorphism.id (quasiIso C (.up ℤ))).prod
      (CochainComplex.KFlat.localizerMorphism C)).Derives
      (uncurry.obj (MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
        (whiskeringRight _ _ _).obj F)) := by
  rintro ⟨K₁, Q₁⟩ ⟨K₂, Q₂⟩ ⟨f₁, f₂⟩ ⟨hf₁, hf₂⟩
  have : QuasiIso f₁ := (mem_quasiIso_iff _).1 hf₁
  have : QuasiIso f₂.hom := (CochainComplex.KFlat.quasiIso_iff _).1 hf₂
  have : IsIso (F.map (f₁ ▷ Q₁.obj)) := hF _ ((mem_quasiIso_iff _).2 inferInstance)
  have : IsIso (F.map (K₂ ◁ f₂.hom)) := hF _ ((mem_quasiIso_iff _).2 inferInstance)
  dsimp [uncurry, LocalizerMorphism.prod, LocalizerMorphism.id]
  rw [CochainComplex.KFlat.localizerMorphism_functor]
  simp only [ObjectProperty.ι_map, ObjectProperty.ι_obj]
  infer_instance

/-- For a fixed left complex `K`, resolving the right factor by K-flat complexes derives
`(curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F).obj K` whenever `F` inverts
quasi-isomorphisms. -/
theorem derives_tensor_obj_of_inverts (K : CochainComplex C ℤ) :
    (CochainComplex.KFlat.localizerMorphism C).Derives
      ((MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
        (whiskeringRight _ _ _).obj F).obj K) :=
  (derives_tensor_right_of_inverts F hF).obj K

/-- For a fixed right complex `L`, resolving the left factor by K-flat complexes derives
`(curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F).flip.obj L` whenever `F`
inverts quasi-isomorphisms. -/
theorem derives_tensor_flip_obj_of_inverts (L : CochainComplex C ℤ) :
    (CochainComplex.KFlat.localizerMorphism C).Derives
      ((MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
        (whiskeringRight _ _ _).obj F).flip.obj L) :=
  (derives_tensor_left_of_inverts F hF).flip_obj L

end HasLeftResolutions

section DerivabilityStructure

variable [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]

/-- Postcomposing the total tensor product on `CochainComplex C ℤ` with any functor `F` that
inverts quasi-isomorphisms yields a bifunctor admitting a left derived bifunctor with respect to
quasi-isomorphisms in both variables. -/
theorem hasLeftDerivedFunctor₂_tensor_of_inverts :
    (MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
      (whiskeringRight _ _ _).obj F).HasLeftDerivedFunctor₂
      (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) := by
  have := (derives_tensor_left_of_inverts F hF).hasPointwiseLeftDerivedFunctor
  infer_instance

section Characterization

variable {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
  {L₁ : CochainComplex C ℤ ⥤ D₁} {L₂ : CochainComplex C ℤ ⥤ D₂}
  [L₁.IsLocalization (quasiIso C (.up ℤ))] [L₂.IsLocalization (quasiIso C (.up ℤ))]
  {LF : D₁ ⥤ D₂ ⥤ H}
  (α : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶
    MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F)

/-- When `F` inverts quasi-isomorphisms, a bifunctor `(LF, α)` is a left derived bifunctor of
`curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F` if and only if
`(α.app P).app L` is an isomorphism whenever `P` is K-flat. -/
theorem isLeftDerivedFunctor₂_tensor_iff_isIso_left :
    LF.IsLeftDerivedFunctor₂ α (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) ↔
      ∀ (P : CochainComplex C ℤ) [P.IsKFlat] (L : CochainComplex C ℤ),
        IsIso ((α.app P).app L) := by
  rw [Functor.IsLeftDerivedFunctor₂,
    (derives_tensor_left_of_inverts F hF).isLeftDerivedFunctor_iff_isIso]
  dsimp [whiskeringLeft₂HomEquiv, LocalizerMorphism.prod, LocalizerMorphism.id]
  rw [CochainComplex.KFlat.localizerMorphism_functor]
  exact ⟨fun h P hP L ↦ h (⟨P, (CochainComplex.kFlat_iff P).2 hP⟩, L),
    fun h ⟨⟨P, hP⟩, L⟩ ↦ @h P ((CochainComplex.kFlat_iff P).1 hP) L⟩

/-- When `F` inverts quasi-isomorphisms, a bifunctor `(LF, α)` is a left derived bifunctor of
`curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F` if and only if
`(α.app K).app Q` is an isomorphism whenever `Q` is K-flat. -/
theorem isLeftDerivedFunctor₂_tensor_iff_isIso_right :
    LF.IsLeftDerivedFunctor₂ α (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) ↔
      ∀ (K : CochainComplex C ℤ) (Q : CochainComplex C ℤ) [Q.IsKFlat],
        IsIso ((α.app K).app Q) := by
  rw [Functor.IsLeftDerivedFunctor₂,
    (derives_tensor_right_of_inverts F hF).isLeftDerivedFunctor_iff_isIso]
  dsimp [whiskeringLeft₂HomEquiv, LocalizerMorphism.prod, LocalizerMorphism.id]
  rw [CochainComplex.KFlat.localizerMorphism_functor]
  exact ⟨fun h K Q hQ ↦ h (K, ⟨Q, (CochainComplex.kFlat_iff Q).2 hQ⟩),
    fun h ⟨K, ⟨Q, hQ⟩⟩ ↦ @h K Q ((CochainComplex.kFlat_iff Q).1 hQ)⟩

/-- When `F` inverts quasi-isomorphisms, any left derived bifunctor `(LF, α)` of
`curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F` has invertible comparison
component `(α.app P).app L` whenever the left factor `P` is K-flat. -/
theorem isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_isKFlat_left
    [LF.IsLeftDerivedFunctor₂ α (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))]
    (P : CochainComplex C ℤ) [P.IsKFlat] (L : CochainComplex C ℤ) :
    IsIso ((α.app P).app L) :=
  (isLeftDerivedFunctor₂_tensor_iff_isIso_left F hF α).1 inferInstance P L

/-- When `F` inverts quasi-isomorphisms, any left derived bifunctor `(LF, α)` of
`curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F` has invertible comparison
component `(α.app K).app Q` whenever the right factor `Q` is K-flat. -/
theorem isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_isKFlat_right
    [LF.IsLeftDerivedFunctor₂ α (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))]
    (K : CochainComplex C ℤ) (Q : CochainComplex C ℤ) [Q.IsKFlat] :
    IsIso ((α.app K).app Q) :=
  (isLeftDerivedFunctor₂_tensor_iff_isIso_right F hF α).1 inferInstance K Q

/-- **Flat-model comparison on the left.** When `F` inverts quasi-isomorphisms, sequential colimits
in `C` are exact and commute with tensoring, and tensoring is right exact, any left derived
bifunctor `(LF, α)` of `curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F` has
invertible comparison component `(α.app P).app L` whenever `P` is a bounded-above complex of flat
objects. -/
theorem isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_boundedAbove_flat_left
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    [∀ X : C, PreservesColimitsOfShape ℕ (MonoidalCategory.tensorRight X)]
    [∀ X : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft X)]
    [LF.IsLeftDerivedFunctor₂ α (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))]
    (P : CochainComplex C ℤ) (b : ℤ) [P.IsStrictlyLE b]
    [∀ n, PreservesFiniteLimits (MonoidalCategory.tensorLeft (P.X n))]
    (L : CochainComplex C ℤ) : IsIso ((α.app P).app L) :=
  have := P.isKFlat_of_boundedAbove_flat b
  isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_isKFlat_left F hF α P L

/-- **Flat-model comparison on the right.** When `F` inverts quasi-isomorphisms, sequential colimits
in `C` are exact and commute with tensoring, and tensoring is right exact, any left derived
bifunctor `(LF, α)` of `curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F` has
invertible comparison component `(α.app K).app Q` whenever `Q` is a bounded-above complex of flat
objects. -/
theorem isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_boundedAbove_flat_right
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    [∀ X : C, PreservesColimitsOfShape ℕ (MonoidalCategory.tensorRight X)]
    [∀ X : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft X)]
    [LF.IsLeftDerivedFunctor₂ α (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))]
    (K Q : CochainComplex C ℤ) (b : ℤ) [Q.IsStrictlyLE b]
    [∀ n, PreservesFiniteLimits (MonoidalCategory.tensorLeft (Q.X n))] :
    IsIso ((α.app K).app Q) :=
  have := Q.isKFlat_of_boundedAbove_flat b
  isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_isKFlat_right F hF α K Q

/-- When `F` inverts quasi-isomorphisms and `(LF, α)` is a left derived bifunctor of
`curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F`, evaluating at `L₁.obj K`
exhibits `LF.obj (L₁.obj K)` as a left derived functor of
`(curriedTensor ⋙ whiskeringRight F).obj K` via `Functor.bifunctorCounit₁ α K`. -/
theorem isLeftDerivedFunctor_bifunctorCounit₁_of_isLeftDerivedFunctor₂_tensor
    [LF.IsLeftDerivedFunctor₂ α (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))]
    (K : CochainComplex C ℤ) :
    (LF.obj (L₁.obj K)).IsLeftDerivedFunctor
      (Functor.bifunctorCounit₁ α K) (quasiIso C (.up ℤ)) :=
  (derives_tensor_right_of_inverts F hF).isLeftDerivedFunctor_bifunctorCounit₁ α K

/-- When `F` inverts quasi-isomorphisms and `(LF, α)` is a left derived bifunctor of
`curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F`, evaluating the flipped
bifunctor at `L₂.obj L` exhibits `LF.flip.obj (L₂.obj L)` as a left derived functor of
`(curriedTensor ⋙ whiskeringRight F).flip.obj L` via `Functor.bifunctorCounit₂ α L`. -/
theorem isLeftDerivedFunctor_bifunctorCounit₂_of_isLeftDerivedFunctor₂_tensor
    [LF.IsLeftDerivedFunctor₂ α (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))]
    (L : CochainComplex C ℤ) :
    (LF.flip.obj (L₂.obj L)).IsLeftDerivedFunctor
      (Functor.bifunctorCounit₂ α L) (quasiIso C (.up ℤ)) :=
  (derives_tensor_left_of_inverts F hF).isLeftDerivedFunctor_bifunctorCounit₂ α L

/-- **The left derived tensor bifunctor is absolute.** When `F` inverts quasi-isomorphisms,
postcomposing any left derived bifunctor `(LF, α)` of
`curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj F` with an arbitrary functor
`G : H ⥤ E` yields a left derived bifunctor of
`curriedTensor (CochainComplex C ℤ) ⋙ (whiskeringRight _ _ _).obj (F ⋙ G)`. -/
theorem isLeftDerivedFunctor₂_comp_of_isLeftDerivedFunctor₂_tensor
    {E : Type*} [Category* E] (G : H ⥤ E)
    [LF.IsLeftDerivedFunctor₂ α (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))] :
    (LF ⋙ (whiskeringRight D₂ H E).obj G).IsLeftDerivedFunctor₂
      (Functor.whiskerRight α ((whiskeringRight _ _ _).obj G))
      (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) :=
  (derives_tensor_left_of_inverts F hF).isLeftDerivedFunctor₂_comp α G

end Characterization

end DerivabilityStructure

end GeneralTarget

end CategoryTheory.Functor

namespace CochainComplex.KFlat

/-- If resolving by K-flat complexes derives a functor `F` on complexes, then resolving both factors
by K-flat complexes derives the uncurried tensor product of complexes followed by `F`. Unlike in
`CategoryTheory.Functor.derives_tensor_left_of_inverts`, the functor `F` need not invert all
quasi-isomorphisms. -/
theorem prod_localizerMorphism_derives_tensor_of_derives {H : Type*} [Category* H]
    {F : CochainComplex C ℤ ⥤ H} (hF : (localizerMorphism C).Derives F) :
    ((localizerMorphism C).prod (localizerMorphism C)).Derives
      (Functor.uncurry.obj
        (MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
          (Functor.whiskeringRight _ _ _).obj F)) := by
  rw [LocalizerMorphism.Derives, LocalizerMorphism.prod_functor]
  rw [LocalizerMorphism.Derives, localizerMorphism_functor] at hF
  rw [localizerMorphism_functor]
  rintro ⟨K₁, L₁⟩ ⟨K₂, L₂⟩ f ⟨hf₁, hf₂⟩
  have : QuasiIso f.1.hom := (quasiIso_iff f.1).1 hf₁
  have : QuasiIso f.2.hom := (quasiIso_iff f.2).1 hf₂
  have := (kFlat_iff _).1 K₁.property
  have := (kFlat_iff _).1 K₂.property
  have := (kFlat_iff _).1 L₁.property
  have := (kFlat_iff _).1 L₂.property
  have h := hF (ObjectProperty.homMk (X := ⟨K₁.obj ⊗ L₁.obj, (kFlat_iff _).2 inferInstance⟩)
    (Y := ⟨K₂.obj ⊗ L₂.obj, (kFlat_iff _).2 inferInstance⟩) (f.1.hom ⊗ₘ f.2.hom))
    ((quasiIso_iff _).2 (quasiIso_tensorHom_of_isKFlat_left_right f.1.hom f.2.hom))
  rw [Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.homMk_hom,
    MonoidalCategory.tensorHom_def, F.map_comp] at h
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.prod_map, Functor.prod_obj,
    ObjectProperty.ι_map, ObjectProperty.ι_obj, Functor.uncurry_obj_map, Functor.uncurry_obj_obj,
    Functor.whiskeringRight_obj_map, Functor.whiskeringRight_obj_obj, whiskerRight_app,
    MonoidalCategory.curriedTensor_map_app, MonoidalCategory.curriedTensor_obj_map,
    MonoidalCategory.curriedTensor_obj_obj] at h ⊢
  exact h

/-- The product of the K-flat localizer morphism with itself derives the uncurried tensor product
of complexes followed by `DerivedCategory.Q`. -/
theorem prod_localizerMorphism_derives_tensor [HasDerivedCategory C] :
    ((localizerMorphism C).prod (localizerMorphism C)).Derives
      (Functor.uncurry.obj
        (MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
          (Functor.whiskeringRight _ _ _).obj (DerivedCategory.Q (C := C)))) :=
  prod_localizerMorphism_derives_tensor_of_derives fun _ _ _ hf ↦
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ)) _
      ((localizerMorphism C).map _ hf)

/-- Let `F` be a functor on complexes derived by K-flat resolutions. A bifunctor `(LF, α)` is a left
derived bifunctor of the tensor product followed by `F` if and only if `(α.app P).app Q` is an
isomorphism whenever both `P` and `Q` are K-flat. -/
theorem isLeftDerivedFunctor₂_tensor_iff_isIso_of_derives
    [(localizerMorphism C).IsLeftDerivabilityStructure]
    {H D₁ D₂ : Type*} [Category* H] [Category* D₁] [Category* D₂]
    {F : CochainComplex C ℤ ⥤ H} (hF : (localizerMorphism C).Derives F)
    {L₁ : CochainComplex C ℤ ⥤ D₁} {L₂ : CochainComplex C ℤ ⥤ D₂}
    [L₁.IsLocalization (HomologicalComplex.quasiIso C (.up ℤ))]
    [L₂.IsLocalization (HomologicalComplex.quasiIso C (.up ℤ))] {LF : D₁ ⥤ D₂ ⥤ H}
    (α : (((Functor.whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶
      MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj F) :
    LF.IsLeftDerivedFunctor₂ α (HomologicalComplex.quasiIso C (.up ℤ))
        (HomologicalComplex.quasiIso C (.up ℤ)) ↔
      ∀ (P Q : CochainComplex C ℤ) [P.IsKFlat] [Q.IsKFlat], IsIso ((α.app P).app Q) := by
  rw [Functor.IsLeftDerivedFunctor₂,
    (prod_localizerMorphism_derives_tensor_of_derives hF).isLeftDerivedFunctor_iff_isIso]
  simp only [LocalizerMorphism.prod_functor, Functor.prod_obj,
    Functor.whiskeringLeft₂HomEquiv_apply_app]
  rw [localizerMorphism_functor]
  exact ⟨fun h P Q hP hQ ↦ h (⟨P, (kFlat_iff P).2 hP⟩, ⟨Q, (kFlat_iff Q).2 hQ⟩),
    fun h ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ ↦ @h P Q ((kFlat_iff P).1 hP) ((kFlat_iff Q).1 hQ)⟩

end CochainComplex.KFlat

section DerivedCategory

variable [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory C]

namespace TauCeti

variable (C)

/-- **Existence of the derived tensor product.** For an abelian braided monoidal preadditive
category `C` satisfying the graded-tensor hypotheses and admitting a K-flat left derivability
structure, the total tensor product of cochain complexes followed by localization to
`DerivedCategory C` admits a left derived bifunctor `⊗^L` with respect to quasi-isomorphisms in
both variables. -/
instance hasLeftDerivedFunctor₂_tensor :
    (MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj (DerivedCategory.Q (C := C))).HasLeftDerivedFunctor₂
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) :=
  hasLeftDerivedFunctor₂_tensor_of_inverts (DerivedCategory.Q (C := C))
    (Localization.inverts DerivedCategory.Q (quasiIso C (.up ℤ)))

/-- The canonical left derived tensor bifunctor `⊗^L` on the unbounded derived category
`DerivedCategory C`. -/
def derivedTensor : DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C :=
  Functor.leftDerived₂
    (MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
      (whiskeringRight _ _ _).obj (DerivedCategory.Q (C := C)))
    DerivedCategory.Q DerivedCategory.Q (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))

/-- The universal counit comparing `derivedTensor C` on localized complexes with the ordinary
total tensor product of cochain complexes. -/
def derivedTensorCounit :
    (((whiskeringLeft₂ (DerivedCategory C)).obj DerivedCategory.Q).obj
      DerivedCategory.Q).obj (derivedTensor C) ⟶
      MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
        (whiskeringRight _ _ _).obj (DerivedCategory.Q (C := C)) :=
  Functor.leftDerivedCounit₂
    (MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
      (whiskeringRight _ _ _).obj (DerivedCategory.Q (C := C)))
    DerivedCategory.Q DerivedCategory.Q (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))

instance : (derivedTensor C).IsLeftDerivedFunctor₂ (derivedTensorCounit C)
    (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) := by
  dsimp [derivedTensor, derivedTensorCounit]; infer_instance

variable {C}

/-- The universal tensor counit is natural with respect to cochain maps in both variables. -/
@[reassoc]
lemma derivedTensorCounit_naturality {K K' L L' : CochainComplex C ℤ} (f : K ⟶ K') (g : L ⟶ L') :
    ((derivedTensor C).map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) ≫
        ((derivedTensor C).obj (DerivedCategory.Q.obj K')).map (DerivedCategory.Q.map g) ≫
        ((derivedTensorCounit C).app K').app L' =
      ((derivedTensorCounit C).app K).app L ≫ DerivedCategory.Q.map (f ⊗ₘ g) := by
  -- Naturality in the second variable at `K'` along `g`.
  have h₂ := ((derivedTensorCounit C).app K').naturality g
  -- Naturality in the first variable along `f`, evaluated at `L`.
  have h₁ := NatTrans.congr_app ((derivedTensorCounit C).naturality f) L
  dsimp at h₁ h₂
  rw [h₂, reassoc_of% h₁, ← Functor.map_comp, ← MonoidalCategory.tensorHom_def]

instance (K : CochainComplex C ℤ) :
    ((derivedTensor C).obj (DerivedCategory.Q.obj K)).IsLeftDerivedFunctor
      (Functor.bifunctorCounit₁ (derivedTensorCounit C) K) (quasiIso C (.up ℤ)) :=
  isLeftDerivedFunctor_bifunctorCounit₁_of_isLeftDerivedFunctor₂_tensor DerivedCategory.Q
    (Localization.inverts _ _) (derivedTensorCounit C) K

instance (L : CochainComplex C ℤ) :
    ((derivedTensor C).flip.obj (DerivedCategory.Q.obj L)).IsLeftDerivedFunctor
      (Functor.bifunctorCounit₂ (derivedTensorCounit C) L) (quasiIso C (.up ℤ)) :=
  isLeftDerivedFunctor_bifunctorCounit₂_of_isLeftDerivedFunctor₂_tensor DerivedCategory.Q
    (Localization.inverts _ _) (derivedTensorCounit C) L

instance (P L : CochainComplex C ℤ) [P.IsKFlat] :
    IsIso (((derivedTensorCounit C).app P).app L) :=
  isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_isKFlat_left DerivedCategory.Q
    (Localization.inverts _ _) (derivedTensorCounit C) P L

instance (K P : CochainComplex C ℤ) [P.IsKFlat] :
    IsIso (((derivedTensorCounit C).app K).app P) :=
  isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_isKFlat_right DerivedCategory.Q
    (Localization.inverts _ _) (derivedTensorCounit C) K P

end TauCeti

namespace CochainComplex

/-- The object isomorphism `((TauCeti.derivedTensor C).obj (DerivedCategory.Q.obj P)).obj
(DerivedCategory.Q.obj L) ≅ DerivedCategory.Q.obj (P ⊗ L)` induced by
`TauCeti.derivedTensorCounit C` when the left complex `P` is K-flat. -/
def derivedTensorKFlatLeftIso (P L : CochainComplex C ℤ) [P.IsKFlat] :
    ((TauCeti.derivedTensor C).obj (DerivedCategory.Q.obj P)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (P ⊗ L) :=
  asIso (((TauCeti.derivedTensorCounit C).app P).app L)

/-- The forward morphism of `derivedTensorKFlatLeftIso` is the counit component. -/
@[simp]
lemma derivedTensorKFlatLeftIso_hom (P L : CochainComplex C ℤ) [P.IsKFlat] :
    (derivedTensorKFlatLeftIso P L).hom = ((TauCeti.derivedTensorCounit C).app P).app L := (rfl)

/-- The inverse morphism of `derivedTensorKFlatLeftIso` is the inverse of the counit component. -/
@[simp]
lemma derivedTensorKFlatLeftIso_inv (P L : CochainComplex C ℤ) [P.IsKFlat] :
    (derivedTensorKFlatLeftIso P L).inv = inv (((TauCeti.derivedTensorCounit C).app P).app L) :=
  (rfl)

/-- The object isomorphism `((TauCeti.derivedTensor C).obj (DerivedCategory.Q.obj K)).obj
(DerivedCategory.Q.obj P) ≅ DerivedCategory.Q.obj (K ⊗ P)` induced by
`TauCeti.derivedTensorCounit C` when the right complex `P` is K-flat. -/
def derivedTensorKFlatRightIso (K P : CochainComplex C ℤ) [P.IsKFlat] :
    ((TauCeti.derivedTensor C).obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj P) ≅
      DerivedCategory.Q.obj (K ⊗ P) :=
  asIso (((TauCeti.derivedTensorCounit C).app K).app P)

/-- The forward morphism of `derivedTensorKFlatRightIso` is the counit component. -/
@[simp]
lemma derivedTensorKFlatRightIso_hom (K P : CochainComplex C ℤ) [P.IsKFlat] :
    (derivedTensorKFlatRightIso K P).hom = ((TauCeti.derivedTensorCounit C).app K).app P := (rfl)

/-- The inverse morphism of `derivedTensorKFlatRightIso` is the inverse of the counit component. -/
@[simp]
lemma derivedTensorKFlatRightIso_inv (K P : CochainComplex C ℤ) [P.IsKFlat] :
    (derivedTensorKFlatRightIso K P).inv = inv (((TauCeti.derivedTensorCounit C).app K).app P) :=
  (rfl)

end CochainComplex

end DerivedCategory

section ModelComparison

variable [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory C]
  (LF : DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C)
  (α : (((whiskeringLeft₂ (DerivedCategory C)).obj DerivedCategory.Q).obj
    DerivedCategory.Q).obj LF ⟶
      MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
        (whiskeringRight _ _ _).obj (DerivedCategory.Q (C := C)))
  [LF.IsLeftDerivedFunctor₂ α (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))]

namespace TauCeti

/-- For any left derived bifunctor `(LF, α)` of the tensor product on `DerivedCategory C`,
`(α.app P).app L` is an isomorphism whenever `P` is K-flat, for every (possibly unbounded)
complex `L`. -/
instance isIso_app_app_of_isKFlat_left_of_isLeftDerivedFunctor₂_tensor
    (P L : CochainComplex C ℤ) [P.IsKFlat] :
    IsIso ((α.app P).app L) :=
  isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_isKFlat_left DerivedCategory.Q
    (Localization.inverts _ _) α P L

/-- For any left derived bifunctor `(LF, α)` of the tensor product on `DerivedCategory C`,
`(α.app K).app Q` is an isomorphism whenever `Q` is K-flat, for every (possibly unbounded)
complex `K`. -/
instance isIso_app_app_of_isKFlat_right_of_isLeftDerivedFunctor₂_tensor
    (K Q : CochainComplex C ℤ) [Q.IsKFlat] :
    IsIso ((α.app K).app Q) :=
  isIso_app_app_of_isLeftDerivedFunctor₂_tensor_of_isKFlat_right DerivedCategory.Q
    (Localization.inverts _ _) α K Q

/-- For any complex `K` (without any K-flatness assumption), `LF.obj (Q.obj K)` is a left derived
functor of `K ⊗ - ⋙ Q` via `Functor.bifunctorCounit₁ α K`. -/
instance isLeftDerivedFunctor_bifunctorCounit₁_of_isLeftDerivedFunctor₂_tensor
    (K : CochainComplex C ℤ) :
    (LF.obj (DerivedCategory.Q.obj K)).IsLeftDerivedFunctor (Functor.bifunctorCounit₁ α K)
      (quasiIso C (.up ℤ)) :=
  Functor.isLeftDerivedFunctor_bifunctorCounit₁_of_isLeftDerivedFunctor₂_tensor DerivedCategory.Q
    (Localization.inverts _ _) α K

/-- For any complex `L` (without any K-flatness assumption), `LF.flip.obj (Q.obj L)` is a left
derived functor of `- ⊗ L ⋙ Q` via `Functor.bifunctorCounit₂ α L`. -/
instance isLeftDerivedFunctor_bifunctorCounit₂_of_isLeftDerivedFunctor₂_tensor
    (L : CochainComplex C ℤ) :
    (LF.flip.obj (DerivedCategory.Q.obj L)).IsLeftDerivedFunctor (Functor.bifunctorCounit₂ α L)
      (quasiIso C (.up ℤ)) :=
  Functor.isLeftDerivedFunctor_bifunctorCounit₂_of_isLeftDerivedFunctor₂_tensor DerivedCategory.Q
    (Localization.inverts _ _) α L

/-- When `P` is K-flat, the partial counit `Functor.bifunctorCounit₁ α P` is a natural isomorphism
`DerivedCategory.Q ⋙ LF.obj (DerivedCategory.Q.obj P) ≅ tensorLeft P ⋙ DerivedCategory.Q`. -/
instance isIso_bifunctorCounit₁_of_isKFlat_of_isLeftDerivedFunctor₂_tensor
    (P : CochainComplex C ℤ) [P.IsKFlat] :
    IsIso (Functor.bifunctorCounit₁ α P) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro L
  rw [Functor.bifunctorCounit₁_app]
  infer_instance

/-- When `Q` is K-flat, the partial counit `Functor.bifunctorCounit₂ α Q` is a natural isomorphism
`DerivedCategory.Q ⋙ LF.flip.obj (DerivedCategory.Q.obj Q) ≅ tensorRight Q ⋙ DerivedCategory.Q`. -/
instance isIso_bifunctorCounit₂_of_isKFlat_of_isLeftDerivedFunctor₂_tensor
    (Q : CochainComplex C ℤ) [Q.IsKFlat] :
    IsIso (Functor.bifunctorCounit₂ α Q) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  rw [Functor.bifunctorCounit₂_app]
  infer_instance

/-- For a K-flat complex `P`, the derived tensor product `LF(-, P)` on the homotopy category is
the totalized tensor product with `P`: this is the partial counit `Functor.bifunctorCounit₂ α P`,
an isomorphism since `P` is K-flat, descended to the homotopy category. -/
def qhCompFlipObjIsoOfIsKFlat (P : CochainComplex C ℤ) [P.IsKFlat] :
    DerivedCategory.Qh ⋙ LF.flip.obj (DerivedCategory.Q.obj P) ≅
      ((MonoidalCategory.curriedTensor C).map₂HomotopyCategory (.up ℤ) (.up ℤ) (.up ℤ)).flip.obj
        ((HomotopyCategory.quotient _ _).obj P) ⋙ DerivedCategory.Qh :=
  -- The class of `K ⊗ P` is the totalized tensor product of the classes of `K` and `P`
  -- (`Functor.map₂HomotopyCategory_obj_obj`, `Functor.map₂HomotopyCategory_map_app`), so the
  -- functor `(- ⊗ P) ⋙ quotient` is the composite `quotient ⋙ (- ⊗ P)` on homotopy categories.
  CategoryTheory.Quotient.natIsoLift _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso _) _ ≪≫
      asIso (Functor.bifunctorCounit₂ α P) ≪≫
      Functor.isoWhiskerLeft ((MonoidalCategory.curriedTensor _).flip.obj P)
        (DerivedCategory.quotientCompQhIso _).symm :
      HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh ⋙ LF.flip.obj (DerivedCategory.Q.obj P) ≅
        (MonoidalCategory.curriedTensor _).flip.obj P ⋙ HomotopyCategory.quotient _ _ ⋙
          DerivedCategory.Qh)

/-- The component of `qhCompFlipObjIsoOfIsKFlat` at the class of a complex `K` is the derived
tensor comparison `(α.app K).app P`, conjugated by `DerivedCategory.quotientCompQhIso`. -/
@[simp]
lemma qhCompFlipObjIsoOfIsKFlat_hom_app (P : CochainComplex C ℤ) [P.IsKFlat]
    (K : CochainComplex C ℤ) :
    (qhCompFlipObjIsoOfIsKFlat LF α P).hom.app ((HomotopyCategory.quotient _ _).obj K) =
      (LF.map ((DerivedCategory.quotientCompQhIso _).hom.app K)).app (DerivedCategory.Q.obj P) ≫
        (α.app K).app P ≫ (DerivedCategory.quotientCompQhIso _).inv.app (K ⊗ P) := by
  refine (CategoryTheory.Quotient.natTransLift_app _ _ _ _ K).trans ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, asIso_hom,
    Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.bifunctorCounit₂_app,
    Functor.flip_obj_map, Category.id_comp]
  -- The two sides are the same composite; they differ only in writing its target as
  -- `Qh.obj (quotient.obj (K ⊗ P))` or as its image under the homotopy-category tensor bifunctor
  -- (`Functor.map₂HomotopyCategory_obj_obj`).
  rfl

/-- The isomorphisms `qhCompFlipObjIsoOfIsKFlat` are natural in the K-flat complex: for
`q : P' ⟶ P`, they identify `K ◁ q` with the action of `q` on the second variable of `LF`. -/
@[reassoc]
lemma Qh_map_whiskerLeft_comp_qhCompFlipObjIsoOfIsKFlat_inv {P P' : CochainComplex C ℤ}
    [P.IsKFlat] [P'.IsKFlat] (q : P' ⟶ P) (K : CochainComplex C ℤ) :
    -- `X` and `Y` are the classes of `K ⊗ P'` and `K ⊗ P`, written as values of the tensor
    -- bifunctor on homotopy categories. `reassoc` needs this form.
    CategoryStruct.comp
        (X := (((MonoidalCategory.curriedTensor C).map₂HomotopyCategory _ _ (.up ℤ)).flip.obj
          ((HomotopyCategory.quotient _ _).obj P') ⋙ DerivedCategory.Qh).obj
            ((HomotopyCategory.quotient _ _).obj K))
        (Y := (((MonoidalCategory.curriedTensor C).map₂HomotopyCategory _ _ (.up ℤ)).flip.obj
          ((HomotopyCategory.quotient _ _).obj P) ⋙ DerivedCategory.Qh).obj
            ((HomotopyCategory.quotient _ _).obj K))
        (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map (K ◁ q)))
        ((qhCompFlipObjIsoOfIsKFlat LF α P).inv.app ((HomotopyCategory.quotient _ _).obj K)) =
      (qhCompFlipObjIsoOfIsKFlat LF α P').inv.app ((HomotopyCategory.quotient _ _).obj K) ≫
        (LF.flip.map (DerivedCategory.Q.map q)).app
          (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K)) := by
  let e := DerivedCategory.quotientCompQhIso C
  have hα : (LF.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map q) ≫ (α.app K).app P =
      (α.app K).app P' ≫ DerivedCategory.Q.map (K ◁ q) := (α.app K).naturality q
  have he : DerivedCategory.Q.map (K ◁ q) ≫ e.inv.app (K ⊗ P) = e.inv.app (K ⊗ P') ≫
      (HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh).map (K ◁ q) := e.inv.naturality _
  have h : (LF.obj _).map (DerivedCategory.Q.map q) ≫
        (LF.map (e.hom.app K)).app (DerivedCategory.Q.obj P) ≫ (α.app K).app P ≫
          e.inv.app (K ⊗ P) =
      ((LF.map (e.hom.app K)).app (DerivedCategory.Q.obj P') ≫ (α.app K).app P' ≫
        e.inv.app (K ⊗ P')) ≫ (HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh).map (K ◁ q) := by
    simp only [Category.assoc, NatTrans.naturality_assoc, reassoc_of% hα, he]
  -- The target of `h` is the class of `K ⊗ P`, which is the value of the tensor bifunctor on
  -- homotopy categories (`Functor.map₂HomotopyCategory_obj_obj`). Its last map
  -- `(quotient _ _ ⋙ Qh).map (K ◁ q)` is `Qh.map ((quotient _ _).map (K ◁ q))` by
  -- `Functor.comp_map`.
  have h' : (LF.obj _).map (DerivedCategory.Q.map q) ≫
        (qhCompFlipObjIsoOfIsKFlat LF α P).hom.app _ =
      (qhCompFlipObjIsoOfIsKFlat LF α P').hom.app ((HomotopyCategory.quotient _ _).obj K) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map (K ◁ q)) := by
    simp only [qhCompFlipObjIsoOfIsKFlat_hom_app]
    exact h
  -- The same identification of the classes of `K ⊗ P'` and `K ⊗ P` relates `h'` to the goal.
  exact (CommSq.horiz_inv (f := (qhCompFlipObjIsoOfIsKFlat LF α P').app _)
    (i := (qhCompFlipObjIsoOfIsKFlat LF α P).app _) ⟨h'.symm⟩).w.symm

/-- For a K-flat complex `P`, the derived tensor product `LF(P, -)` on the homotopy category is
the totalized tensor product with `P` on the left: this is the partial counit
`Functor.bifunctorCounit₁ α P`, an isomorphism since `P` is K-flat, descended to the homotopy
category. -/
def qhCompObjIsoOfIsKFlat (P : CochainComplex C ℤ) [P.IsKFlat] :
    DerivedCategory.Qh ⋙ LF.obj (DerivedCategory.Q.obj P) ≅
      ((MonoidalCategory.curriedTensor C).map₂HomotopyCategory (.up ℤ) (.up ℤ) (.up ℤ)).obj
        ((HomotopyCategory.quotient _ _).obj P) ⋙ DerivedCategory.Qh :=
  -- The class of `P ⊗ L` is the totalized tensor product of the classes of `P` and `L`
  -- (`Functor.map₂HomotopyCategory_obj_obj`, `Functor.map₂HomotopyCategory_obj_map`), so the
  -- functor `(P ⊗ -) ⋙ quotient` is the composite `quotient ⋙ (P ⊗ -)` on homotopy categories.
  CategoryTheory.Quotient.natIsoLift _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso _) _ ≪≫
      asIso (Functor.bifunctorCounit₁ α P) ≪≫
      Functor.isoWhiskerLeft ((MonoidalCategory.curriedTensor _).obj P)
        (DerivedCategory.quotientCompQhIso _).symm :
      HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh ⋙ LF.obj (DerivedCategory.Q.obj P) ≅
        (MonoidalCategory.curriedTensor _).obj P ⋙ HomotopyCategory.quotient _ _ ⋙
          DerivedCategory.Qh)

/-- The component of `qhCompObjIsoOfIsKFlat` at the class of a complex `L` is the derived
tensor comparison `(α.app P).app L`, conjugated by `DerivedCategory.quotientCompQhIso`. -/
@[simp]
lemma qhCompObjIsoOfIsKFlat_hom_app (P : CochainComplex C ℤ) [P.IsKFlat]
    (L : CochainComplex C ℤ) :
    (qhCompObjIsoOfIsKFlat LF α P).hom.app ((HomotopyCategory.quotient _ _).obj L) =
      (LF.obj (DerivedCategory.Q.obj P)).map ((DerivedCategory.quotientCompQhIso _).hom.app L) ≫
        (α.app P).app L ≫ (DerivedCategory.quotientCompQhIso _).inv.app (P ⊗ L) := by
  refine (CategoryTheory.Quotient.natTransLift_app _ _ _ _ L).trans ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, asIso_hom,
    Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.bifunctorCounit₁_app,
    Category.id_comp]
  -- The two sides are the same composite; they differ only in writing its target as
  -- `Qh.obj (quotient.obj (P ⊗ L))` or as its image under the homotopy-category tensor bifunctor
  -- (`Functor.map₂HomotopyCategory_obj_obj`).
  rfl

/-- The isomorphisms `qhCompObjIsoOfIsKFlat` are natural in the K-flat complex: for
`q : P' ⟶ P`, they identify `q ▷ L` with the action of `q` on the first variable of `LF`. -/
@[reassoc]
lemma Qh_map_whiskerRight_comp_qhCompObjIsoOfIsKFlat_inv {P P' : CochainComplex C ℤ}
    [P.IsKFlat] [P'.IsKFlat] (q : P' ⟶ P) (L : CochainComplex C ℤ) :
    -- `X` and `Y` are the classes of `P' ⊗ L` and `P ⊗ L`, written as values of the tensor
    -- bifunctor on homotopy categories. `reassoc` needs this form.
    CategoryStruct.comp
        (X := (((MonoidalCategory.curriedTensor C).map₂HomotopyCategory _ _ (.up ℤ)).obj
          ((HomotopyCategory.quotient _ _).obj P') ⋙ DerivedCategory.Qh).obj
            ((HomotopyCategory.quotient _ _).obj L))
        (Y := (((MonoidalCategory.curriedTensor C).map₂HomotopyCategory _ _ (.up ℤ)).obj
          ((HomotopyCategory.quotient _ _).obj P) ⋙ DerivedCategory.Qh).obj
            ((HomotopyCategory.quotient _ _).obj L))
        (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map (q ▷ L)))
        ((qhCompObjIsoOfIsKFlat LF α P).inv.app ((HomotopyCategory.quotient _ _).obj L)) =
      (qhCompObjIsoOfIsKFlat LF α P').inv.app ((HomotopyCategory.quotient _ _).obj L) ≫
        (LF.map (DerivedCategory.Q.map q)).app
          (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj L)) := by
  let e := DerivedCategory.quotientCompQhIso C
  -- This is the naturality square of `α` at `q`, evaluated at `L`. The source and target of `α` are
  -- composites with whiskering functors, whose values on `q` unfold by definition.
  have hα : (LF.map (DerivedCategory.Q.map q)).app (DerivedCategory.Q.obj L) ≫ (α.app P).app L =
      (α.app P').app L ≫ DerivedCategory.Q.map (q ▷ L) := congr_app (α.naturality q) L
  have he : DerivedCategory.Q.map (q ▷ L) ≫ e.inv.app (P ⊗ L) = e.inv.app (P' ⊗ L) ≫
      (HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh).map (q ▷ L) := e.inv.naturality _
  have h : (LF.map (DerivedCategory.Q.map q)).app _ ≫
        (LF.obj (DerivedCategory.Q.obj P)).map (e.hom.app L) ≫ (α.app P).app L ≫
          e.inv.app (P ⊗ L) =
      ((LF.obj (DerivedCategory.Q.obj P')).map (e.hom.app L) ≫ (α.app P').app L ≫
        e.inv.app (P' ⊗ L)) ≫ (HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh).map (q ▷ L) := by
    simp only [Category.assoc, ← NatTrans.naturality_assoc, reassoc_of% hα, he]
  -- The target of `h` is the class of `P ⊗ L`, which is the value of the tensor bifunctor on
  -- homotopy categories (`Functor.map₂HomotopyCategory_obj_obj`). Its last map
  -- `(quotient _ _ ⋙ Qh).map (q ▷ L)` is `Qh.map ((quotient _ _).map (q ▷ L))` by
  -- `Functor.comp_map`.
  have h' : (LF.map (DerivedCategory.Q.map q)).app _ ≫ (qhCompObjIsoOfIsKFlat LF α P).hom.app _ =
      (qhCompObjIsoOfIsKFlat LF α P').hom.app ((HomotopyCategory.quotient _ _).obj L) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map (q ▷ L)) := by
    simp only [qhCompObjIsoOfIsKFlat_hom_app]
    exact h
  -- The same identification of the classes of `P' ⊗ L` and `P ⊗ L` relates `h'` to the goal.
  exact (CommSq.horiz_inv (f := (qhCompObjIsoOfIsKFlat LF α P').app _)
    (i := (qhCompObjIsoOfIsKFlat LF α P).app _) ⟨h'.symm⟩).w.symm

section BoundedAbove

variable [∀ M : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft M)]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
  [∀ X : C, PreservesColimitsOfShape ℕ (MonoidalCategory.tensorRight X)]

/-- When `P` is bounded above with flat terms, sequential colimits in `C` are exact and commute with
tensoring, and tensoring is right exact, `Functor.bifunctorCounit₁ α P` is a natural isomorphism. -/
theorem isIso_bifunctorCounit₁_of_boundedAbove_flat_of_isLeftDerivedFunctor₂_tensor
    (P : CochainComplex C ℤ) (b : ℤ)
    [P.IsStrictlyLE b] [∀ i, PreservesFiniteLimits (MonoidalCategory.tensorLeft (P.X i))] :
    IsIso (Functor.bifunctorCounit₁ α P) :=
  have := P.isKFlat_of_boundedAbove_flat b
  inferInstance

/-- When `Q` is bounded above with flat terms, sequential colimits in `C` are exact and commute with
tensoring, and tensoring is right exact, `Functor.bifunctorCounit₂ α Q` is a natural isomorphism. -/
theorem isIso_bifunctorCounit₂_of_boundedAbove_flat_of_isLeftDerivedFunctor₂_tensor
    (Q : CochainComplex C ℤ) (b : ℤ)
    [Q.IsStrictlyLE b] [∀ i, PreservesFiniteLimits (MonoidalCategory.tensorLeft (Q.X i))] :
    IsIso (Functor.bifunctorCounit₂ α Q) :=
  have := Q.isKFlat_of_boundedAbove_flat b
  inferInstance

/-- **Bounded-above flat models compute derived tensor products in the left variable.** If `P` is a
bounded-above complex of flat objects, then `DerivedCategory.Q ⋙ LF.obj (DerivedCategory.Q.obj P)`
is naturally isomorphic to the ordinary totalized tensor functor `P ⊗ -` followed by
`DerivedCategory.Q`. Here sequential colimits in `C` are assumed to exist, to be exact and to
commute with tensoring, and tensoring is assumed to be right exact. -/
def leftDerivedTensorObjModelIsoOfIsStrictlyLEFlat
    (P : CochainComplex C ℤ) (b : ℤ)
    [P.IsStrictlyLE b] [∀ i, PreservesFiniteLimits (MonoidalCategory.tensorLeft (P.X i))] :
    DerivedCategory.Q ⋙ LF.obj (DerivedCategory.Q.obj P) ≅
      (MonoidalCategory.curriedTensor (CochainComplex C ℤ)).obj P ⋙
        DerivedCategory.Q := by
  have : P.IsKFlat := P.isKFlat_of_boundedAbove_flat b
  exact asIso (Functor.bifunctorCounit₁ α P)

/-- The forward natural transformation of `leftDerivedTensorObjModelIsoOfIsStrictlyLEFlat` is
`Functor.bifunctorCounit₁ α P`. -/
@[simp]
theorem leftDerivedTensorObjModelIsoOfIsStrictlyLEFlat_hom
    (P : CochainComplex C ℤ) (b : ℤ)
    [P.IsStrictlyLE b] [∀ i, PreservesFiniteLimits (MonoidalCategory.tensorLeft (P.X i))] :
    (leftDerivedTensorObjModelIsoOfIsStrictlyLEFlat LF α P b).hom =
      Functor.bifunctorCounit₁ α P := by
  have : P.IsKFlat := P.isKFlat_of_boundedAbove_flat b
  simp [leftDerivedTensorObjModelIsoOfIsStrictlyLEFlat]

/-- **Bounded-above flat models compute derived tensor products in the right variable.** If `Q` is a
bounded-above complex of flat objects, then
`DerivedCategory.Q ⋙ LF.flip.obj (DerivedCategory.Q.obj Q)` is naturally isomorphic to the ordinary
totalized tensor functor `- ⊗ Q` followed by `DerivedCategory.Q`. Here sequential colimits in `C`
are assumed to exist, to be exact and to commute with tensoring, and tensoring is assumed to be
right exact. -/
def leftDerivedTensorFlipObjModelIsoOfIsStrictlyLEFlat
    (Q : CochainComplex C ℤ) (b : ℤ)
    [Q.IsStrictlyLE b] [∀ i, PreservesFiniteLimits (MonoidalCategory.tensorLeft (Q.X i))] :
    DerivedCategory.Q ⋙ LF.flip.obj (DerivedCategory.Q.obj Q) ≅
      (MonoidalCategory.curriedTensor (CochainComplex C ℤ)).flip.obj Q ⋙
        DerivedCategory.Q := by
  have : Q.IsKFlat := Q.isKFlat_of_boundedAbove_flat b
  exact asIso (Functor.bifunctorCounit₂ α Q)

/-- The forward natural transformation of `leftDerivedTensorFlipObjModelIsoOfIsStrictlyLEFlat` is
`Functor.bifunctorCounit₂ α Q`. -/
@[simp]
theorem leftDerivedTensorFlipObjModelIsoOfIsStrictlyLEFlat_hom
    (Q : CochainComplex C ℤ) (b : ℤ)
    [Q.IsStrictlyLE b] [∀ i, PreservesFiniteLimits (MonoidalCategory.tensorLeft (Q.X i))] :
    (leftDerivedTensorFlipObjModelIsoOfIsStrictlyLEFlat LF α Q b).hom =
      Functor.bifunctorCounit₂ α Q := by
  have : Q.IsKFlat := Q.isKFlat_of_boundedAbove_flat b
  simp [leftDerivedTensorFlipObjModelIsoOfIsStrictlyLEFlat]

end BoundedAbove

/-- For a K-flat complex `P`, evaluating any left derived tensor bifunctor `(LF, α)` at
`DerivedCategory.Q.obj P` is naturally isomorphic to `P.kFlatTensor`. -/
def leftDerivedTensorObjIsoKFlatTensor (P : CochainComplex C ℤ) [P.IsKFlat] :
    LF.obj (DerivedCategory.Q.obj P) ≅ P.kFlatTensor :=
  letI : Localization.Lifting DerivedCategory.Q (quasiIso C (.up ℤ))
      ((MonoidalCategory.curriedTensor (CochainComplex C ℤ)).obj P ⋙ DerivedCategory.Q)
      (LF.obj (DerivedCategory.Q.obj P)) :=
    ⟨asIso (Functor.bifunctorCounit₁ α P)⟩
  Localization.liftNatIso DerivedCategory.Q (quasiIso C (.up ℤ))
    ((MonoidalCategory.curriedTensor (CochainComplex C ℤ)).obj P ⋙ DerivedCategory.Q)
    (((MonoidalCategory.curriedTensor C).map₂CochainComplex.obj P) ⋙ DerivedCategory.Q)
    (LF.obj (DerivedCategory.Q.obj P)) P.kFlatTensor
    -- Both functors send `L` to `HomologicalComplex.mapBifunctor P L (curriedTensor C) (.up ℤ)`
    -- and act on morphisms by `HomologicalComplex.mapBifunctorMap`, by definition of Mathlib's
    -- monoidal structure on complexes; see `TauCeti/Algebra/Homology/Monoidal/Basic.lean`.
    (Iso.refl _)

/-- On a complex model `L`, `leftDerivedTensorObjIsoKFlatTensor LF α P` intertwines
`P.kFlatTensorModelIso` with `(α.app P).app L`. -/
@[reassoc (attr := simp)]
theorem leftDerivedTensorObjIsoKFlatTensor_hom_app_Q_comp
    (P L : CochainComplex C ℤ) [P.IsKFlat] :
    (leftDerivedTensorObjIsoKFlatTensor LF α P).hom.app (DerivedCategory.Q.obj L) ≫
      P.kFlatTensorModelIso.hom.app L = (α.app P).app L := by
  let : Localization.Lifting DerivedCategory.Q (quasiIso C (.up ℤ))
      ((MonoidalCategory.curriedTensor (CochainComplex C ℤ)).obj P ⋙ DerivedCategory.Q)
      (LF.obj (DerivedCategory.Q.obj P)) :=
    ⟨asIso (Functor.bifunctorCounit₁ α P)⟩
  have h := Localization.liftNatTrans_app DerivedCategory.Q (quasiIso C (.up ℤ))
    ((MonoidalCategory.curriedTensor (CochainComplex C ℤ)).obj P ⋙ DerivedCategory.Q)
    (((MonoidalCategory.curriedTensor C).map₂CochainComplex.obj P) ⋙ DerivedCategory.Q)
    (LF.obj (DerivedCategory.Q.obj P)) P.kFlatTensor (Iso.refl _).hom L
  rw [← CochainComplex.kFlatTensorModelIso_eq_liftingIso P] at h
  have h' := h =≫ P.kFlatTensorModelIso.hom.app L
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at h'
  exact h'.trans (by dsimp [Functor.bifunctorCounit₁]; simp; rfl)

/-- Compatibility of `leftDerivedTensorObjIsoKFlatTensor` with morphisms `f : P₁ ⟶ P₂` between
K-flat models: `LF.map (DerivedCategory.Q.map f)` corresponds to `CochainComplex.kFlatTensorMap f`.
-/
@[reassoc]
theorem leftDerivedTensorObjIsoKFlatTensor_naturality
    {P₁ P₂ : CochainComplex C ℤ} [P₁.IsKFlat] [P₂.IsKFlat] (f : P₁ ⟶ P₂) :
    LF.map (DerivedCategory.Q.map f) ≫ (leftDerivedTensorObjIsoKFlatTensor LF α P₂).hom =
      (leftDerivedTensorObjIsoKFlatTensor LF α P₁).hom ≫ CochainComplex.kFlatTensorMap f := by
  refine Localization.natTrans_ext DerivedCategory.Q (quasiIso C (.up ℤ)) fun L ↦ ?_
  rw [← cancel_mono (P₂.kFlatTensorModelIso.hom.app L)]
  simp only [NatTrans.comp_app, Category.assoc, leftDerivedTensorObjIsoKFlatTensor_hom_app_Q_comp,
    CochainComplex.kFlatTensorMap_app_Q_comp,
    leftDerivedTensorObjIsoKFlatTensor_hom_app_Q_comp_assoc]
  have hnat := NatTrans.congr_app (α.naturality f) L
  dsimp at hnat
  rw [whiskerRight_eq_mapBifunctorMap] at hnat
  exact hnat

/-- **Left unitor.** Left derived tensoring with the monoidal unit complex `𝟙_ (CochainComplex C ℤ)`
(the unit of `C` in degree `0`) is naturally isomorphic to the identity of `DerivedCategory C`, for
any left derived tensor bifunctor `(LF, α)`. -/
def leftDerivedTensorLeftUnitor :
    LF.obj (DerivedCategory.Q.obj (𝟙_ (CochainComplex C ℤ))) ≅ 𝟭 (DerivedCategory C) :=
  Localization.liftNatIso DerivedCategory.Q (quasiIso C (.up ℤ))
    (DerivedCategory.Q ⋙ LF.obj (DerivedCategory.Q.obj (𝟙_ (CochainComplex C ℤ))))
    (DerivedCategory.Q ⋙ 𝟭 (DerivedCategory C))
    (LF.obj (DerivedCategory.Q.obj (𝟙_ (CochainComplex C ℤ)))) (𝟭 (DerivedCategory C))
    (asIso (Functor.bifunctorCounit₁ α (𝟙_ (CochainComplex C ℤ))) ≪≫
      Functor.isoWhiskerRight (MonoidalCategory.leftUnitorNatIso _) DerivedCategory.Q ≪≫
      DerivedCategory.Q.leftUnitor ≪≫ DerivedCategory.Q.rightUnitor.symm)

/-- On complex models, `leftDerivedTensorLeftUnitor` is the derived tensor counit followed by the
left unitor of `CochainComplex C ℤ`. -/
@[simp]
theorem leftDerivedTensorLeftUnitor_hom_app_Q (L : CochainComplex C ℤ) :
    (leftDerivedTensorLeftUnitor LF α).hom.app (DerivedCategory.Q.obj L) =
      (α.app (𝟙_ (CochainComplex C ℤ))).app L ≫ DerivedCategory.Q.map (λ_ L).hom := by
  simp [leftDerivedTensorLeftUnitor]

/-- **Right unitor.** Right derived tensoring with the monoidal unit complex
`𝟙_ (CochainComplex C ℤ)` is naturally isomorphic to the identity of `DerivedCategory C`, for any
left derived tensor bifunctor `(LF, α)`. -/
def leftDerivedTensorRightUnitor :
    LF.flip.obj (DerivedCategory.Q.obj (𝟙_ (CochainComplex C ℤ))) ≅ 𝟭 (DerivedCategory C) :=
  Localization.liftNatIso DerivedCategory.Q (quasiIso C (.up ℤ))
    (DerivedCategory.Q ⋙ LF.flip.obj (DerivedCategory.Q.obj (𝟙_ (CochainComplex C ℤ))))
    (DerivedCategory.Q ⋙ 𝟭 (DerivedCategory C))
    (LF.flip.obj (DerivedCategory.Q.obj (𝟙_ (CochainComplex C ℤ)))) (𝟭 (DerivedCategory C))
    (asIso (Functor.bifunctorCounit₂ α (𝟙_ (CochainComplex C ℤ))) ≪≫
      Functor.isoWhiskerRight (MonoidalCategory.rightUnitorNatIso _) DerivedCategory.Q ≪≫
      DerivedCategory.Q.leftUnitor ≪≫ DerivedCategory.Q.rightUnitor.symm)

/-- On complex models, `leftDerivedTensorRightUnitor` is the derived tensor counit followed by the
right unitor of `CochainComplex C ℤ`. -/
@[simp]
theorem leftDerivedTensorRightUnitor_hom_app_Q (K : CochainComplex C ℤ) :
    (leftDerivedTensorRightUnitor LF α).hom.app (DerivedCategory.Q.obj K) =
      (α.app K).app (𝟙_ (CochainComplex C ℤ)) ≫ DerivedCategory.Q.map (ρ_ K).hom := by
  simp [leftDerivedTensorRightUnitor]

/-- The left and right unitors of a left derived tensor bifunctor `(LF, α)` agree on the unit
complex, as the left and right unitors of a monoidal category agree on its unit. -/
theorem leftDerivedTensor_unitors_equal :
    (leftDerivedTensorLeftUnitor LF α).hom.app
        (DerivedCategory.Q.obj (𝟙_ (CochainComplex C ℤ))) =
      (leftDerivedTensorRightUnitor LF α).hom.app
        (DerivedCategory.Q.obj (𝟙_ (CochainComplex C ℤ))) := by
  rw [leftDerivedTensorLeftUnitor_hom_app_Q, leftDerivedTensorRightUnitor_hom_app_Q,
    MonoidalCategory.unitors_equal]

end TauCeti

end ModelComparison

section Unit

variable [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory C]

namespace TauCeti

variable (C)

/-- The derived tensor product with the unit `𝟙_ C` placed in degree `0` on the left is naturally
isomorphic to the identity of the derived category. -/
def derivedTensorLeftUnitor :
    (derivedTensor C).obj ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) ≅ 𝟭 _ :=
  leftDerivedTensorLeftUnitor (derivedTensor C) (derivedTensorCounit C)

/-- On a complex model `L`, the derived left unitor is the derived tensor comparison followed by
the left unitor of cochain complexes. -/
@[simp]
theorem derivedTensorLeftUnitor_hom_app_Q (L : CochainComplex C ℤ) :
    (derivedTensorLeftUnitor C).hom.app (DerivedCategory.Q.obj L) =
      ((derivedTensorCounit C).app (𝟙_ (CochainComplex C ℤ))).app L ≫
        DerivedCategory.Q.map (λ_ L).hom :=
  leftDerivedTensorLeftUnitor_hom_app_Q (derivedTensor C) (derivedTensorCounit C) L

/-- The derived tensor product with the unit `𝟙_ C` placed in degree `0` on the right is naturally
isomorphic to the identity of the derived category. -/
def derivedTensorRightUnitor :
    (derivedTensor C).flip.obj ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) ≅ 𝟭 _ :=
  leftDerivedTensorRightUnitor (derivedTensor C) (derivedTensorCounit C)

/-- On a complex model `K`, the derived right unitor is the derived tensor comparison followed by
the right unitor of cochain complexes. -/
@[simp]
theorem derivedTensorRightUnitor_hom_app_Q (K : CochainComplex C ℤ) :
    (derivedTensorRightUnitor C).hom.app (DerivedCategory.Q.obj K) =
      ((derivedTensorCounit C).app K).app (𝟙_ (CochainComplex C ℤ)) ≫
        DerivedCategory.Q.map (ρ_ K).hom :=
  leftDerivedTensorRightUnitor_hom_app_Q (derivedTensor C) (derivedTensorCounit C) K

/-- The derived left and right unitors agree on the unit `𝟙_ C` placed in degree `0`, as the left
and right unitors of a monoidal category agree on its unit. -/
theorem derivedTensor_unitors_equal :
    (derivedTensorLeftUnitor C).hom.app ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) =
      (derivedTensorRightUnitor C).hom.app ((DerivedCategory.singleFunctor C 0).obj (𝟙_ C)) :=
  leftDerivedTensor_unitors_equal (derivedTensor C) (derivedTensorCounit C)

end TauCeti

end Unit

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory D] [HasDerivedCategory D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]

namespace TauCeti

open DerivedCategory CochainComplex.KFlat

variable (D)

-- Lift the interchange with the arguments reversed, since the universal
-- property supplies maps into the derived tensor product.
private def derivedTensorBraidingHom : derivedTensor D ⟶ (derivedTensor D).flip :=
  (flipFunctor _ _ _).map (leftDerived₂Lift (derivedTensor D) (derivedTensorCounit D)
    (HomologicalComplex.quasiIso D (.up ℤ)) (HomologicalComplex.quasiIso D (.up ℤ))
    (derivedTensor D).flip
    ((flipFunctor _ _ _).map (derivedTensorCounit D) ≫
      whiskerRight ((flipFunctor _ _ _).map
        (BraidedCategory.curriedBraidingNatIso (CochainComplex D ℤ)).hom)
        ((whiskeringRight _ _ _).obj Q)))

private lemma derivedTensorBraidingHom_fac (P R : CochainComplex D ℤ) :
    ((derivedTensorBraidingHom D).app (Q.obj P)).app (Q.obj R) ≫
      ((derivedTensorCounit D).app R).app P =
    ((derivedTensorCounit D).app P).app R ≫ Q.map (β_ P R).hom := by
  simp [derivedTensorBraidingHom]

private instance : IsIso (derivedTensorBraidingHom D) := by
  rw [(localizerMorphism D).isIso_iff_of_hasLeftResolutions Q]
  intro P
  rw [(localizerMorphism D).isIso_iff_of_hasLeftResolutions Q]
  intro R
  rw [localizerMorphism_functor, ObjectProperty.ι_obj, ObjectProperty.ι_obj]
  exact IsIso.of_isIso_fac_right (derivedTensorBraidingHom_fac D P.obj R.obj)

/-- The Koszul braiding lifted through the universal derived tensor counit. -/
def derivedTensorBraiding : derivedTensor D ≅ (derivedTensor D).flip :=
  asIso (derivedTensorBraidingHom D)

variable {D}

/-- On complexes the derived braiding intertwines the counits with the Koszul braiding. -/
@[reassoc (attr := simp)]
lemma _root_.CochainComplex.derivedTensorBraiding_hom_app_app_comp_counit
    (P R : CochainComplex D ℤ) :
    ((derivedTensorBraiding D).hom.app (Q.obj P)).app (Q.obj R) ≫
      ((derivedTensorCounit D).app R).app P =
    ((derivedTensorCounit D).app P).app R ≫ Q.map (β_ P R).hom := by
  simpa only [derivedTensorBraiding, asIso_hom] using derivedTensorBraidingHom_fac D P R

/-- The inverse derived braiding intertwines the counits with the inverse Koszul braiding. -/
@[reassoc (attr := simp)]
lemma _root_.CochainComplex.derivedTensorBraiding_inv_app_app_comp_counit
    (P R : CochainComplex D ℤ) :
    ((derivedTensorBraiding D).inv.app (Q.obj P)).app (Q.obj R) ≫
      ((derivedTensorCounit D).app P).app R =
    ((derivedTensorCounit D).app R).app P ≫ Q.map (β_ P R).inv := by
  rw [← cancel_epi (((derivedTensorBraiding D).hom.app (Q.obj P)).app (Q.obj R))]
  simp [← Q.map_comp]

end TauCeti
