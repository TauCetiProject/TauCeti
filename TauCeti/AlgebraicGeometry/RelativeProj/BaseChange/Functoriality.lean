/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.Map

/-!
# Functoriality of the base change of relative `Proj`

For a morphism of schemes `g : X ⟶ Y` and a graded quasicoherent algebra `A` on `Y`, the relative
`Proj` of the pullback `g^* A` maps to that of `A` by
`GradedQuasicoherentAlgebra.relativeProjPullbackHom A g : Proj_X(g^* A) ⟶ Proj_Y(A)`, a base change
of `Proj_Y(A) ⟶ Y` along `g`. This file proves that these projections are compatible with the
morphisms of relative `Proj`s induced by morphisms of graded algebras, and with composition of
base changes around a commutative square.

* `GradedQuasicoherentAlgebra.relativeProjMap_pullback_map_comp_relativeProjPullbackHom`: for
  `φ : C ⟶ D`, the projections intertwine `Proj_X(g^* D) ⟶ Proj_X(g^* C)` induced by `g^* φ`
  with `Proj_Y(D) ⟶ Proj_Y(C)` induced by `φ`.
* `relativeProjMap_pullbackCompIsoOfCommSq_hom_comp_relativeProjPullbackHom`:
  for a commutative square `t ≫ r = l ≫ b`, projecting `Proj(l^* b^* A)` to `Proj(A)` through
  `Proj(b^* A)` agrees with projecting it through `Proj(r^* A)`, after the identification
  `t^* r^* A ≅ l^* b^* A` (`GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq`).

Both are checked on the charts `Proj (⨁ n, Γ(Aₙ, U))` over affine opens, where every morphism is
induced by pullback of sections; the second uses charts over affine opens small enough to lie over
affine opens of every scheme of the square.

## References

* [The Stacks Project, Lemma 27.16.10](https://stacks.math.columbia.edu/tag/01O3), for base change
  of relative `Proj`.
-/

public section

open CategoryTheory DirectSum

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (g : X ⟶ Y) {C D : GradedQuasicoherentAlgebra Y} (φ : C ⟶ D)

/-- Transporting a section along `eqToHom`, applying `eqToHom ≫ k ≫ eqToHom` and transporting
back is applying `k`. -/
private lemma eqToHom_comp_comp_eqToHom_app {Z : Scheme.{u}} {M M' N N' : Z.Modules}
    (h₁ : M' = M) (k : M ⟶ N) (h₂ : N = N') (V : Z.Opens) (y : Γ(M, V)) :
    (eqToHom h₁ ≫ k ≫ eqToHom h₂).app V ((eqToHom h₁.symm).app V y) =
      (eqToHom h₂).app V (k.app V y) := by
  subst h₁ h₂
  simp

private lemma pullback_map_app_pullbackSectionsLE {U : Y.Opens} {V : X.Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (n : ℕ) (x : Γ(C.obj.X n, U)) :
    (((pullback g).map φ).hom.hom.hom n).app V
        ((eqToHom (pullback_obj_obj_X g C n).symm).app V
          (g.pullbackSectionsLE (C.obj.X n) U V hV x)) =
      (eqToHom (pullback_obj_obj_X g D n).symm).app V
        (g.pullbackSectionsLE (D.obj.X n) U V hV ((φ.hom.hom.hom n).app U x)) := by
  rw [pullback_map_hom_hom_hom]
  exact (eqToHom_comp_comp_eqToHom_app _ _ _ V _).trans
    (congrArg _ (Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _))

/-- Pullback of graded sections is natural in the graded algebra. -/
private lemma gradedSectionsMap_pullback_map_pullbackGradedSections {U : Y.Opens} {V : X.Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (x : ⨁ n, Γ(C.obj.X n, U)) :
    CommMon.gradedSectionsMap ((pullback g).map φ).hom V (pullbackGradedSections g C hV x) =
      pullbackGradedSections g D hV (CommMon.gradedSectionsMap φ.hom U x) := by
  ext n
  rw [CommMon.gradedSectionsMap_apply, pullbackGradedSections_apply, pullbackGradedSections_apply,
    CommMon.gradedSectionsMap_apply]
  exact pullback_map_app_pullbackSectionsLE g φ hV n (x n)

/-- **Base change of relative `Proj` is natural in the graded algebra.** For a morphism
`φ : C ⟶ D` of graded quasicoherent algebras on `Y` and `g : X ⟶ Y`, the projections
`Proj_X(g^* D) ⟶ Proj_Y(D)` and `Proj_X(g^* C) ⟶ Proj_Y(C)` intertwine the morphisms of relative
`Proj`s induced by `φ` and by its pullback `g^* φ`. -/
@[reassoc]
theorem relativeProjMap_pullback_map_comp_relativeProjPullbackHom
    (hφ : ∀ U : Y.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (D.obj.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (C.obj.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ.hom U))
    (hφ' : ∀ V : X.Opens, IsAffineOpen V →
      HomogeneousIdeal.irrelevant (((pullback g).obj D).obj.gradedSectionsGrading V) ≤
        (HomogeneousIdeal.irrelevant (((pullback g).obj C).obj.gradedSectionsGrading V)).map
          (CommMon.gradedSectionsGradedHom ((pullback g).map φ).hom V)) :
    CommMon.relativeProjMap ((pullback g).map φ).hom hφ' ≫ relativeProjPullbackHom C g =
      relativeProjPullbackHom D g ≫ CommMon.relativeProjMap φ.hom hφ := by
  refine relativeProj_pullback_hom_ext D g fun V U hV ↦ ?_
  -- The charts `relativeProjCover.X V` are the projective spectra of sections only up to
  -- unfolding, so the chart equations are chained as terms.
  have hC := relativeProjCover_f_relativeProjPullbackHom C g V U hV
  have hD := relativeProjCover_f_relativeProjPullbackHom_assoc D g V U hV
    (CommMon.relativeProjMap φ.hom hφ)
  have hφU := CommMon.relativeProjCover_f_relativeProjMap φ.hom hφ U
  have hφV := CommMon.relativeProjCover_f_relativeProjMap_assoc ((pullback g).map φ).hom hφ' V
    (relativeProjPullbackHom C g)
  rw [CommMon.relativeProjFunctorMap_app] at hφU hφV
  refine hφV.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hC).trans (Eq.trans ?_
    (hD.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hφU))).symm)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  refine (Proj.map_comp _ _ _ _).symm.trans ((Proj.map_congr ?_ _ _).trans (Proj.map_comp _ _ _ _))
  refine GradedRingHom.ext fun x ↦ ?_
  rw [GradedRingHom.comp_apply, GradedRingHom.comp_apply, CommMon.gradedSectionsGradedHom_apply,
    CommMon.gradedSectionsGradedHom_apply, pullbackGradedSectionsGradedHom_apply,
    pullbackGradedSectionsGradedHom_apply]
  exact gradedSectionsMap_pullback_map_pullbackGradedSections g φ hV x

section CommSq

/-- Two morphisms out of a relative `Proj` agree once they agree on the charts over a family of
affine opens of the base covering it. -/
private lemma relativeProj_hom_ext_of_forall_mem {X : Scheme.{u}}
    {A : CommMon (GradedObject ℕ X.Modules)} [∀ n, (A.X n).IsQuasicoherent] {T : Scheme.{u}}
    {f₁ f₂ : A.relativeProj ⟶ T} (P : X.AffineZariskiSite → Prop)
    (hP : ∀ x : X, ∃ O, P O ∧ x ∈ O.toOpens)
    (h : ∀ O, P O → A.relativeProjCover.f O ≫ f₁ = A.relativeProjCover.f O ≫ f₂) :
    f₁ = f₂ := by
  refine Scheme.hom_ext_of_forall _ _ fun z ↦ ?_
  obtain ⟨O, hO, hz⟩ := hP (A.relativeProjToBase z)
  refine ⟨(A.relativeProjCover.f O).opensRange, ?_, ?_⟩
  · rw [← CommMon.relativeProjToBase_preimage]
    exact hz
  · rw [← cancel_epi (A.relativeProjCover.f O).isoOpensRange.hom,
      Scheme.Hom.isoOpensRange_hom_ι_assoc, Scheme.Hom.isoOpensRange_hom_ι_assoc]
    exact h O hO

variable {X W Z : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}

/-- Transporting along `eqToHom` before and after pulling back a section is pulling back the
section directly, transported along the composite identification. -/
private lemma eqToHom_app_pullbackSectionsLE_eqToHom_app {Q : X.Modules} {M N : Y.Modules}
    (p₁ : Q = (Scheme.Modules.pullback t).obj M) (p₂ : M = N) {V : Y.Opens} {O : X.Opens}
    (hO : O ≤ t ⁻¹ᵁ V) (y : Γ(N, V)) :
    (eqToHom p₁.symm).app O (t.pullbackSectionsLE M V O hO ((eqToHom p₂.symm).app V y)) =
      (eqToHom (p₁.trans (congrArg (Scheme.Modules.pullback t).obj p₂)).symm).app O
        (t.pullbackSectionsLE N V O hO y) := by
  subst p₂ p₁
  simp

/-- Every point of `X` lies in an affine open `O` with `t(O) ⊆ V` and `l(O) ⊆ V'` for affine opens
`V ⊆ Y`, `V' ⊆ W` with `r(V) ⊆ U` and `b(V') ⊆ U` for an affine open `U ⊆ Z`. -/
private lemma exists_affine_chart_of_commSq (sq : CommSq t l r b) (x : X) :
    ∃ O : X.AffineZariskiSite, (∃ (U : Z.AffineZariskiSite) (V : Y.AffineZariskiSite)
      (V' : W.AffineZariskiSite), V.toOpens ≤ r ⁻¹ᵁ U.toOpens ∧
        V'.toOpens ≤ b ⁻¹ᵁ U.toOpens ∧ O.toOpens ≤ t ⁻¹ᵁ V.toOpens ∧
          O.toOpens ≤ l ⁻¹ᵁ V'.toOpens) ∧ x ∈ O.toOpens := by
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top (r (t x)))
  obtain ⟨_, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    ((Scheme.Hom.mem_preimage r).mpr hxU)
  have hxU' : b (l x) ∈ U := by rwa [← Scheme.Hom.comp_apply, ← sq.w]
  obtain ⟨_, hV', hxV', hV'U⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens
    ((Scheme.Hom.mem_preimage b).mpr hxU')
  obtain ⟨_, hO, hxO, hOV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ t ⁻¹ᵁ _ ⊓ l ⁻¹ᵁ _ from ⟨hxV, hxV'⟩)
  exact ⟨⟨_, hO⟩, ⟨⟨U, hU⟩, ⟨_, hV⟩, ⟨_, hV'⟩, hVU, hV'U, hOV.trans inf_le_left,
    hOV.trans inf_le_right⟩, hxO⟩

/-- **Base change of relative `Proj` along a commutative square.** For a commutative square
`t ≫ r = l ≫ b` and a graded quasicoherent algebra `A` on `Z`, the two projections from the
relative `Proj` of the iterated pullbacks of `A` to `Proj_Z(A)` agree, through the identification
of `l^* b^* A` with `t^* r^* A` (`GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq`). -/
@[reassoc]
theorem relativeProjMap_pullbackCompIsoOfCommSq_hom_comp_relativeProjPullbackHom
    (sq : CommSq t l r b) (A : GradedQuasicoherentAlgebra Z) :
    CommMon.relativeProjMap
        (((pullbackCompIsoOfCommSq sq).hom.app A :
          (pullback t).obj ((pullback r).obj A) ⟶ (pullback l).obj ((pullback b).obj A)).hom)
        (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) ≫
        relativeProjPullbackHom ((pullback r).obj A) t ≫ relativeProjPullbackHom A r =
      relativeProjPullbackHom ((pullback b).obj A) l ≫ relativeProjPullbackHom A b := by
  refine relativeProj_hom_ext_of_forall_mem _ (exists_affine_chart_of_commSq sq) ?_
  rintro O ⟨U, V, V', hV, hV', hO, hO'⟩
  -- The charts are the projective spectra of sections only up to unfolding, so the chart
  -- equations are chained as terms.
  have h₁ := CommMon.relativeProjCover_f_relativeProjMap_assoc
    (((pullbackCompIsoOfCommSq sq).hom.app A :
      (pullback t).obj ((pullback r).obj A) ⟶ (pullback l).obj ((pullback b).obj A)).hom)
    (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) O
    (relativeProjPullbackHom ((pullback r).obj A) t ≫ relativeProjPullbackHom A r)
  have h₂ := relativeProjCover_f_relativeProjPullbackHom_assoc ((pullback r).obj A) t O V hO
    (relativeProjPullbackHom A r)
  have h₃ := relativeProjCover_f_relativeProjPullbackHom A r V U hV
  have h₄ := relativeProjCover_f_relativeProjPullbackHom_assoc ((pullback b).obj A) l O V' hO'
    (relativeProjPullbackHom A b)
  have h₅ := relativeProjCover_f_relativeProjPullbackHom A b V' U hV'
  rw [CommMon.relativeProjFunctorMap_app] at h₁
  refine (h₁.trans ?_).trans (h₄.trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h₅))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₂.trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h₃)))).trans ?_)
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)))
  refine (congrArg (_ ≫ ·) (Proj.map_comp _ _ _ _).symm).trans ((Proj.map_comp _ _ _ _).symm.trans
    ((Proj.map_congr ?_ _ _).trans (Proj.map_comp _ _ _ _)))
  refine GradedRingHom.ext fun x ↦ ?_
  simp only [GradedRingHom.comp_apply, CommMon.gradedSectionsGradedHom_apply,
    pullbackGradedSectionsGradedHom_apply]
  ext n
  rw [CommMon.gradedSectionsMap_apply, pullbackGradedSections_apply, pullbackGradedSections_apply,
    pullbackGradedSections_apply, pullbackGradedSections_apply]
  rw [eqToHom_app_pullbackSectionsLE_eqToHom_app (pullback_obj_obj_X t _ n)
      (pullback_obj_obj_X r A n),
    eqToHom_app_pullbackSectionsLE_eqToHom_app (pullback_obj_obj_X l _ n)
      (pullback_obj_obj_X b A n), pullbackCompIsoOfCommSq_hom_app_hom_hom_hom]
  exact (eqToHom_comp_comp_eqToHom_app _ _ _ _ _).trans (congrArg _
    (Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq _ _ _ hV _ hV' _ hO hO'
      _))

end CommSq

end

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
