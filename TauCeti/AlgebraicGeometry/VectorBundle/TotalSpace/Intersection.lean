/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public import TauCeti.AlgebraicGeometry.VectorBundle.Subbundle.Pullback
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Scheme-theoretic intersection of vector subbundles

The total-space square of a diagram of finite locally free sheaves is cartesian if the square of
module sheaves remains cartesian on every test scheme. Indeed a point in a total space over a test
scheme is a section of the pulled-back module, and the two sections with common image lift
uniquely to a section of the pulled-back intersection.

On a reduced Jacobson scheme, if the dimension of the intersection of the closed fibres of two
subbundles is locally constant, the total space of their finite locally free intersection is
therefore the scheme-theoretic fibre product of their total spaces over the ambient total space.
This includes all test schemes, including nonreduced ones.

See Breuil–Hellmann–Schraen, *A local model for the trianguline variety and applications*,
Lemma 2.2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

section UniversallyCartesian

variable {K E₁ E₂ E : FiniteLocallyFreeSheaf X}
  {p₁ : K ⟶ E₁} {p₂ : K ⟶ E₂} {i₁ : E₁ ⟶ E} {i₂ : E₂ ⟶ E}

/-- A square of bundles which is cartesian as module sheaves after every scheme pullback gives
a cartesian square of total spaces over the base scheme. -/
theorem isPullback_totalSpaceScheme_map_of_forall
    (h : ∀ (T : Scheme.{u}) (q : T ⟶ X),
      IsPullback ((Scheme.Modules.pullback q).map p₁.hom) ((Scheme.Modules.pullback q).map p₂.hom)
        ((Scheme.Modules.pullback q).map i₁.hom) ((Scheme.Modules.pullback q).map i₂.hom)) :
    let F := totalSpaceScheme X ⋙ MorphismProperty.Over.forget _ _ X
    IsPullback (F.map p₁) (F.map p₂) (F.map i₁) (F.map i₂) := by
  let F := totalSpaceScheme X ⋙ MorphismProperty.Over.forget _ _ X
  have w : p₁ ≫ i₁ = p₂ ≫ i₂ := by
    apply (ObjectProperty.ι _).map_injective
    apply (Scheme.Modules.pullback (𝟙 X)).map_injective
    exact ((Scheme.Modules.pullback (𝟙 X)).map_comp p₁.hom i₁.hom).trans
      ((h X (𝟙 X)).w.trans ((Scheme.Modules.pullback (𝟙 X)).map_comp p₂.hom i₂.hom).symm)
  have w' : F.map p₁ ≫ F.map i₁ = F.map p₂ ≫ F.map i₂ := by
    rw [← F.map_comp, ← F.map_comp, w]
  refine IsPullback.of_isLimit' ⟨w'⟩ (PullbackCone.IsLimit.mk w' (fun s ↦ ?_) ?_ ?_ ?_)
  · let T := s.pt
    have hs : totalSpaceHomEquiv E₁ T s.fst ≫ (Scheme.Modules.pullback T.hom).map i₁.hom =
        totalSpaceHomEquiv E₂ T s.snd ≫ (Scheme.Modules.pullback T.hom).map i₂.hom := by
      rw [← totalSpaceHomEquiv_comp_map, ← totalSpaceHomEquiv_comp_map]
      exact congrArg (totalSpaceHomEquiv E T) s.condition
    exact (totalSpaceHomEquiv K T).symm
      ((h T.left T.hom).lift (totalSpaceHomEquiv E₁ T s.fst)
        (totalSpaceHomEquiv E₂ T s.snd) hs)
  · intro s
    apply (totalSpaceHomEquiv E₁ s.pt).injective
    exact (totalSpaceHomEquiv_comp_map p₁ s.pt _).trans
      ((congrArg (· ≫ _) (Equiv.apply_symm_apply (totalSpaceHomEquiv K s.pt) _)).trans
        ((h s.pt.left s.pt.hom).lift_fst _ _ _))
  · intro s
    apply (totalSpaceHomEquiv E₂ s.pt).injective
    exact (totalSpaceHomEquiv_comp_map p₂ s.pt _).trans
      ((congrArg (· ≫ _) (Equiv.apply_symm_apply (totalSpaceHomEquiv K s.pt) _)).trans
        ((h s.pt.left s.pt.hom).lift_snd _ _ _))
  · intro s m hm₁ hm₂
    apply (totalSpaceHomEquiv K s.pt).injective
    rw [Equiv.apply_symm_apply]
    refine (h s.pt.left s.pt.hom).hom_ext ?_ ?_
    · exact (totalSpaceHomEquiv_comp_map p₁ s.pt m).symm.trans
        ((congrArg (totalSpaceHomEquiv E₁ s.pt) hm₁).trans
          ((h s.pt.left s.pt.hom).lift_fst _ _ _).symm)
    · exact (totalSpaceHomEquiv_comp_map p₂ s.pt m).symm.trans
        ((congrArg (totalSpaceHomEquiv E₂ s.pt) hm₂).trans
          ((h s.pt.left s.pt.hom).lift_snd _ _ _).symm)

end UniversallyCartesian

open Scheme.Modules.AffineSubmoduleData

/-- If the dimension of the intersection of the fibres at closed points is locally constant,
the total space of the intersection subbundle is the pullback of the two subbundle total spaces
over the ambient total space. The pullback projections are the maps induced by the inclusions
into the two subbundles. -/
theorem isPullback_totalSpaceScheme_subbundle_inf [IsReduced X] [JacobsonSpace X]
    {E : FiniteLocallyFreeSheaf X} {D₁ D₂ : E.obj.AffineSubmoduleData}
    {a : X → ℕ} (ha : IsLocallyConstant a) (h₁ : D₁.IsLocallySplit) (h₂ : D₂.IsLocallySplit)
    (h : ∀ U, D₁.FinrankFiberInfEq D₂ a U) :
    let E₁ : FiniteLocallyFreeSheaf X := ⟨D₁.sheaf, isFiniteLocallyFree_sheaf E.property h₁⟩
    let E₂ : FiniteLocallyFreeSheaf X := ⟨D₂.sheaf, isFiniteLocallyFree_sheaf E.property h₂⟩
    let K : FiniteLocallyFreeSheaf X :=
      ⟨(D₁ ⊓ D₂).sheaf, isFiniteLocallyFree_sheaf_inf ha h₁ h₂ h⟩
    let F := totalSpaceScheme X
    IsPullback (F.map (ObjectProperty.homMk (X := K) (Y := E₁) (D₁.infFst D₂))).left
      (F.map (ObjectProperty.homMk (X := K) (Y := E₂) (D₁.infSnd D₂))).left
      (F.map (ObjectProperty.homMk (X := E₁) (Y := E) D₁.ι)).left
      (F.map (ObjectProperty.homMk (X := E₂) (Y := E) D₂.ι)).left := by
  dsimp only
  exact (isPullback_totalSpaceScheme_map_of_forall fun _ g ↦
    isPullback_pullback_map_inf ha g h₁ h₂ h).map (Over.forget X)

end TauCeti.AlgebraicGeometry
