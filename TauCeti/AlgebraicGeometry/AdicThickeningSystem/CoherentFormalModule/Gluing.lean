/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Basic
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.DirectedOpenCover
public import TauCeti.AlgebraicGeometry.Modules.Gluing
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.HomGluing
import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation

/-!
# Gluing coherent formal modules along a locally directed open cover

Let `𝒰` be a locally directed open cover of an adic thickening system `𝔛`
(`TauCeti.AlgebraicGeometry.AdicThickeningSystem.DirectedOpenCover`), such as the cover of the
formal completion `X/V(I)` of a scheme by the formal completions of its affine opens
(`AlgebraicGeometry.Scheme.formalCompletion.directedAffineCover`). A *gluing datum* of coherent
formal modules along `𝒰` (`CoherentFormalModule.GlueData`) is a coherent formal module on every
member `X i` of the cover, with isomorphisms identifying the restriction of the module on `X j` to
`X i` with the module on `X i` for `i ≤ j`, compatible with identities and composition. This file
proves that such a datum is effective (`CoherentFormalModule.GlueData.exists_pullback_iso`): there
is a coherent formal module on `𝔛` whose restrictions to the members of the cover are the modules
of the datum, compatibly with its isomorphisms.

This is the gluing step of the proof that coherent formal modules on the formal completion of a
noetherian scheme form an abelian category (Stacks, Lemma 30.23.2): kernels exist on the formal
completions of the affine opens, where coherent formal modules are equivalent to finite modules,
and they glue along the affine opens of the scheme since restriction between affine opens is
exact.

The glued module is constructed level by level. At level `n`, the modules of the datum form a
gluing datum of modules on the diagram of the `n`-th levels of the members of the cover, whose
colimit is `𝔛.X n` (`DirectedOpenCover.levelIso`), and its glued module
(`TauCeti.ModulesGlueData.glued`) restricts to the `n`-th level of every module of the datum. The
reduction isomorphisms of the glued module are glued from the transposes of those of the modules of
the datum, and are isomorphisms since isomorphisms of modules are local on an open cover. Every
level is finitely presented, finite presentation being local.

Morphisms glue as well (`CoherentFormalModule.existsUnique_pullback_map_eq`): morphisms between the
restrictions of two coherent formal modules to the members of the cover which are compatible with
the restrictions along the transition morphisms are the restrictions of a unique morphism. At every
level this is the gluing of morphisms of quasi-coherent modules along the locally directed open
cover `DirectedOpenCover.levelCover`
(`TauCeti.AlgebraicGeometry.Descent.existsUnique_pullback_map_eq_of_locallyDirected`), and the
glued components are compatible with the reduction isomorphisms because they are so on the cover.
Together with the gluing of objects, this is what glues kernels from the formal completions of the
affine opens of a noetherian scheme.

## Main definitions

* `CoherentFormalModule.GlueData`: a gluing datum of coherent formal modules along a locally
  directed open cover.

## Main results

* `CoherentFormalModule.GlueData.exists_pullback_iso`: every gluing datum of coherent formal
  modules is effective.
* `CoherentFormalModule.existsUnique_pullback_map_eq`: morphisms of coherent formal modules glue
  along a locally directed open cover.

## References

* [Stacks Project, Section 30.23](https://stacks.math.columbia.edu/tag/087W), and Section 6.33,
  *Glueing sheaves*.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem

namespace CoherentFormalModule

open Scheme.Modules

variable {𝔛 : AdicThickeningSystem.{u}} (𝒰 : 𝔛.DirectedOpenCover)

/-- A *gluing datum* of coherent formal modules along a locally directed open cover `𝒰` of an
adic thickening system: a coherent formal module on every member of the cover, with isomorphisms
identifying the restriction of the module on `X j` to `X i` with the module on `X i` for `i ≤ j`,
compatible with identities and composition. -/
structure GlueData where
  /-- The coherent formal module on the member `X i` of the cover. -/
  obj (i : 𝒰.I₀) : CoherentFormalModule (𝒰.X i)
  /-- The identification of the restriction of `obj j` to `X i` with `obj i`. -/
  iso {i j : 𝒰.I₀} (h : i ≤ j) : (pullback (𝒰.trans h)).obj (obj j) ≅ obj i
  /-- The identification along `i ≤ i` is the identity, level by level. -/
  iso_refl (i : 𝒰.I₀) (n : ℕ) : (iso (le_refl i)).hom.app n =
    (pullbackCongr (𝒰.trans_rfl_app i n)).hom.app ((obj i).obj n) ≫
      (Scheme.Modules.pullbackId _).hom.app ((obj i).obj n)
  /-- The cocycle condition: the identification along `i ≤ k` is the restriction of the one along
  `j ≤ k` followed by the one along `i ≤ j`, level by level. -/
  iso_trans {i j k : 𝒰.I₀} (h : i ≤ j) (h' : j ≤ k) (n : ℕ) :
    (iso (h.trans h')).hom.app n =
      (pullbackCongr (𝒰.trans_trans_app h h' n)).hom.app ((obj k).obj n) ≫
        (Scheme.Modules.pullbackComp ((𝒰.trans h).app n) ((𝒰.trans h').app n)).inv.app
          ((obj k).obj n) ≫
          (Scheme.Modules.pullback ((𝒰.trans h).app n)).map ((iso h').hom.app n) ≫
            (iso h).hom.app n

namespace GlueData

variable {𝒰} (D : GlueData 𝒰)

/-- The `n`-th level of the gluing isomorphism `D.iso h`, typed as a morphism out of the pullback
of the `n`-th level of `D.obj j`. -/
private noncomputable def isoApp (n : ℕ) {i j : 𝒰.I₀} (h : i ≤ j) :
    (Scheme.Modules.pullback ((𝒰.trans h).app n)).obj ((D.obj j).obj n) ⟶ (D.obj i).obj n :=
  (D.iso h).hom.app n

private instance isIso_isoApp (n : ℕ) {i j : 𝒰.I₀} (h : i ≤ j) : IsIso (D.isoApp n h) :=
  isIso_app_of_isIso (D.iso h).hom n

/-- The levels of the gluing isomorphisms commute with the reduction isomorphisms. -/
private lemma isoApp_naturality (n : ℕ) {i j : 𝒰.I₀} (h : i ≤ j) :
    (Scheme.Modules.pullback ((𝒰.X i).ι n)).map (D.isoApp (n + 1) h) ≫
        ((D.obj i).transitionIso n).hom =
      (pullbackCompIsoOfCommSq ⟨(𝒰.trans h).naturality n⟩).hom.app ((D.obj j).obj (n + 1)) ≫
        (Scheme.Modules.pullback ((𝒰.trans h).app n)).map ((D.obj j).transitionIso n).hom ≫
          D.isoApp n h :=
  ((D.iso h).hom.naturality n).trans (Category.assoc _ _ _)

/-- The gluing datum of modules formed by the `n`-th levels of a gluing datum of coherent formal
modules. -/
private noncomputable abbrev levelGlueData (n : ℕ) :
    ModulesGlueData (𝒰.levelFunctor n) :=
  ModulesGlueData.ofPullback (fun i ↦ (D.obj i).obj n) (fun h ↦ D.isoApp n h.le)
    (fun i ↦ D.iso_refl i n) (fun f g ↦ D.iso_trans f.le g.le n)

private theorem bijective_levelGlueData_map_app (n : ℕ) {i j : 𝒰.I₀} (h : i ⟶ j)
    (V : ((𝒰.levelFunctor n).obj j).Opens)
    (hV : V ≤ ((𝒰.levelFunctor n).map h).opensRange) :
    Function.Bijective (((D.levelGlueData n).map h).app V) :=
  ModulesGlueData.bijective_ofPullback_map_app (F := 𝒰.levelFunctor n) (fun i ↦ (D.obj i).obj n)
    (fun h ↦ D.isoApp n h.le) (fun i ↦ D.iso_refl i n) (fun f g ↦ D.iso_trans f.le g.le n) h V hV

/-- The `n`-th level of the glued coherent formal module: the module on `𝔛.X n` glued from the
`n`-th levels of the modules of the datum. -/
private noncomputable def levelModule (n : ℕ) : (𝔛.X n).Modules :=
  (pushforward (𝒰.levelIso n).hom).obj (D.levelGlueData n).glued

/-- The open immersion of the `n`-th level of `X i` into the `n`-th level of `𝔛` through the
colimit. -/
private noncomputable abbrev levelι (n : ℕ) (i : 𝒰.I₀) : (𝒰.X i).X n ⟶ 𝔛.X n :=
  colimit.ι (𝒰.levelFunctor n) i ≫ (𝒰.levelIso n).hom

/-- The projection from the `n`-th level of the glued module to the pushforward of the `n`-th level
of the module on the member `X i` of the cover. -/
private noncomputable abbrev levelπ (n : ℕ) (i : 𝒰.I₀) :
    D.levelModule n ⟶ (pushforward (levelι n i)).obj ((D.obj i).obj n) :=
  (D.levelGlueData n).pushforwardπ (𝒰.levelIso n).hom i

private lemma bijective_levelπ_app (n : ℕ) {i : 𝒰.I₀} {W : (𝔛.X n).Opens}
    (hW : W ≤ ((𝒰.f i).app n).opensRange) : Function.Bijective ((D.levelπ n i).app W) :=
  (D.levelGlueData n).bijective_pushforwardπ_app (𝒰.levelIso n).hom
    (D.bijective_levelGlueData_map_app n) (𝒰.preimage_levelIso_hom_le n i hW)

/-- The `n`-th level of the glued module restricts on the `n`-th level of `X i` to the `n`-th level
of the module on `X i`. -/
private noncomputable def levelRestrictIso (n : ℕ) (i : 𝒰.I₀) :
    (Scheme.Modules.pullback (levelι n i)).obj (D.levelModule n) ≅ (D.obj i).obj n :=
  have := isIso_pullbackPushforwardAdjunction_homEquiv_symm_of_bijective (levelι n i) _ _
    (D.levelπ n i) fun _ hW ↦
      D.bijective_levelπ_app n (hW.trans (by simp only [levelι, 𝒰.ι_levelIso_hom, le_refl]))
  asIso (((pullbackPushforwardAdjunction (levelι n i)).homEquiv _ _).symm (D.levelπ n i))

private lemma levelι_comp_ι (n : ℕ) (i : 𝒰.I₀) :
    levelι n i ≫ 𝔛.ι n = (𝒰.X i).ι n ≫ levelι (n + 1) i := by
  simp only [levelι, DirectedOpenCover.ι_levelIso_hom]
  exact ((𝒰.f i).naturality n).symm

private lemma trans_app_levelι (n : ℕ) {i j : 𝒰.I₀} (h : i ≤ j) :
    (𝒰.trans h).app n ≫ levelι n j = levelι n i := by
  simp only [levelι, DirectedOpenCover.ι_levelIso_hom, DirectedOpenCover.trans_f_app]

/-- The restriction isomorphisms of the levels of the glued module are compatible with the gluing
isomorphisms of the datum. -/
private lemma levelRestrictIso_hom_eq (n : ℕ) {i j : 𝒰.I₀} (h : i ≤ j) :
    (D.levelRestrictIso n i).hom =
      (pullbackCongr (trans_app_levelι n h)).inv.app _ ≫
        (Scheme.Modules.pullbackComp ((𝒰.trans h).app n) (levelι n j)).inv.app _ ≫
          (Scheme.Modules.pullback ((𝒰.trans h).app n)).map (D.levelRestrictIso n j).hom ≫
            D.isoApp n h := by
  apply ((pullbackPushforwardAdjunction (levelι n i)).homEquiv _ _).injective
  rw [homEquiv_pullbackComp_congr, Adjunction.comp_homEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [levelRestrictIso, asIso_hom, Equiv.apply_symm_apply]
  exact ((D.levelGlueData n).pushforwardπ_map (𝒰.levelIso n).hom (homOfLE h)).symm

/-- The transposes of the components of the transition morphism of the glued module. -/
private noncomputable def levelψ (n : ℕ) (i : 𝒰.I₀) :
    (Scheme.Modules.pullback (levelι n i ≫ 𝔛.ι n)).obj (D.levelModule (n + 1)) ⟶
      (D.obj i).obj n :=
  (pullbackCongr (levelι_comp_ι n i)).hom.app _ ≫
    (Scheme.Modules.pullbackComp ((𝒰.X i).ι n) (levelι (n + 1) i)).inv.app _ ≫
      (Scheme.Modules.pullback ((𝒰.X i).ι n)).map (D.levelRestrictIso (n + 1) i).hom ≫
        ((D.obj i).transitionIso n).hom

private instance (n : ℕ) (i : 𝒰.I₀) : IsIso (D.levelψ n i) := by
  unfold levelψ
  infer_instance

/-- The transposed components of the transition morphism are compatible with the gluing
isomorphisms of the datum. -/
private lemma levelψ_eq (n : ℕ) {i j : 𝒰.I₀} (h : i ≤ j) :
    D.levelψ n i =
      (pullbackCongr (by rw [← Category.assoc, trans_app_levelι] :
          (𝒰.trans h).app n ≫ levelι n j ≫ 𝔛.ι n = levelι n i ≫ 𝔛.ι n)).inv.app _ ≫
        (Scheme.Modules.pullbackComp ((𝒰.trans h).app n) (levelι n j ≫ 𝔛.ι n)).inv.app _ ≫
          (Scheme.Modules.pullback ((𝒰.trans h).app n)).map (D.levelψ n j) ≫ D.isoApp n h := by
  have hR : (D.levelRestrictIso (n + 1) i).hom =
      ((pullbackCongr (trans_app_levelι (n + 1) h)).inv.app _ ≫
        (Scheme.Modules.pullbackComp ((𝒰.trans h).app (n + 1)) (levelι (n + 1) j)).inv.app _ ≫
          (Scheme.Modules.pullback ((𝒰.trans h).app (n + 1))).map
            (D.levelRestrictIso (n + 1) j).hom) ≫ D.isoApp (n + 1) h := by
    rw [D.levelRestrictIso_hom_eq (n + 1) h]
    simp only [Category.assoc]
  rw [levelψ, hR, Functor.map_comp]
  simp only [Category.assoc]
  rw [D.isoApp_naturality n h,
    reassoc_of% pullbackCongr_hom_app_comp_pullbackComp_inv_app_comp_map_comp
      ((𝒰.trans h).naturality n) (trans_app_levelι (n + 1) h) (levelι_comp_ι n i)
      (levelι_comp_ι n j)]
  simp [levelψ]

/-- The components of the transition morphism of the glued module. -/
private noncomputable def levelTransitionComponent (n : ℕ) (i : 𝒰.I₀) :
    D.levelModule (n + 1) ⟶ (pushforward (colimit.ι (𝒰.levelFunctor n) i ≫
      (𝒰.levelIso n).hom ≫ 𝔛.ι n)).obj ((D.obj i).obj n) :=
  (pullbackPushforwardAdjunction (levelι n i ≫ 𝔛.ι n)).homEquiv _ _ (D.levelψ n i)

private lemma levelTransitionComponent_comp (n : ℕ) {i j : 𝒰.I₀} (f : i ⟶ j) :
    D.levelTransitionComponent n j ≫
      (pushforward (colimit.ι (𝒰.levelFunctor n) j ≫ (𝒰.levelIso n).hom ≫ 𝔛.ι n)).map
        ((D.levelGlueData n).map f) ≫
      (pushforwardComp ((𝒰.levelFunctor n).map f)
        (colimit.ι (𝒰.levelFunctor n) j ≫ (𝒰.levelIso n).hom ≫ 𝔛.ι n)).hom.app _ ≫
      (pushforwardCongr (by rw [← Category.assoc, colimit.w])).hom.app _ =
    D.levelTransitionComponent n i := by
  rw [levelTransitionComponent, levelTransitionComponent, D.levelψ_eq n f.le,
    homEquiv_pullbackComp_congr, Adjunction.comp_homEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  -- Both sides are the same composite, up to the association of the composites of morphisms of
  -- schemes along which the modules are pushed forward.
  exact Scheme.Modules.hom_ext _ _ fun W ↦ rfl

/-- The morphism from the `(n + 1)`-st level of the glued module to the pushforward of its `n`-th
level, glued from the transposes of the reduction isomorphisms of the modules of the datum. -/
private noncomputable def levelTransition (n : ℕ) :
    D.levelModule (n + 1) ⟶ (pushforward (𝔛.ι n)).obj (D.levelModule n) :=
  (D.levelGlueData n).liftPushforward ((𝒰.levelIso n).hom ≫ 𝔛.ι n)
      (D.levelTransitionComponent n) (D.levelTransitionComponent_comp n) ≫
    (pushforwardComp (𝒰.levelIso n).hom (𝔛.ι n)).inv.app _

private lemma levelTransition_comp_levelπ (n : ℕ) (i : 𝒰.I₀) :
    D.levelTransition n ≫ (pushforward (𝔛.ι n)).map (D.levelπ n i) =
      D.levelTransitionComponent n i ≫ (pushforwardComp (levelι n i) (𝔛.ι n)).inv.app _ := by
  calc D.levelTransition n ≫ (pushforward (𝔛.ι n)).map (D.levelπ n i)
      = (D.levelGlueData n).liftPushforward ((𝒰.levelIso n).hom ≫ 𝔛.ι n)
          (D.levelTransitionComponent n) (D.levelTransitionComponent_comp n) ≫
          ((pushforwardComp (𝒰.levelIso n).hom (𝔛.ι n)).inv.app _ ≫
            (pushforward (𝔛.ι n)).map (D.levelπ n i)) := Category.assoc _ _ _
    _ = (D.levelGlueData n).liftPushforward ((𝒰.levelIso n).hom ≫ 𝔛.ι n)
          (D.levelTransitionComponent n) (D.levelTransitionComponent_comp n) ≫
          ((D.levelGlueData n).pushforwardπ ((𝒰.levelIso n).hom ≫ 𝔛.ι n) i ≫
            (pushforwardComp (levelι n i) (𝔛.ι n)).inv.app _) := by
      rw [ModulesGlueData.pushforwardComp_inv_app_comp_map_pushforwardπ]
    _ = _ := (Category.assoc _ _ _).symm.trans
        (congrArg (fun φ ↦ φ ≫ (pushforwardComp (levelι n i) (𝔛.ι n)).inv.app ((D.obj i).obj n))
          ((D.levelGlueData n).liftPushforward_pushforwardπ _ _ _ i))

/-- The images of the `n`-th levels of the members of the cover cover the `n`-th level of `𝔛`. -/
private lemma isOpenCover_levelι (n : ℕ) :
    TopologicalSpace.IsOpenCover fun i : 𝒰.I₀ ↦ (levelι n i).opensRange := by
  simp only [levelι, DirectedOpenCover.ι_levelIso_hom]
  exact (𝒰.levelCover n).isOpenCover_opensRange

/-- The transposed transition morphism of the glued module restricts to the transposed
components. -/
private lemma pullback_map_homEquiv_symm_levelTransition_comp (n : ℕ) (i : 𝒰.I₀) :
    (Scheme.Modules.pullback (levelι n i)).map
        (((pullbackPushforwardAdjunction (𝔛.ι n)).homEquiv _ _).symm (D.levelTransition n)) ≫
      (D.levelRestrictIso n i).hom =
    (Scheme.Modules.pullbackComp (levelι n i) (𝔛.ι n)).hom.app _ ≫ D.levelψ n i := by
  rw [levelRestrictIso, asIso_hom, ← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_right_symm, levelTransition_comp_levelπ, ← Iso.app_hom,
    ← Iso.inv_comp_eq, Iso.app_inv]
  apply ((pullbackPushforwardAdjunction (levelι n i ≫ 𝔛.ι n)).homEquiv _ _).injective
  rw [homEquiv_pullbackComp, Adjunction.comp_homEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, levelTransitionComponent]
  -- The two composition isomorphisms of pushforwards cancel.
  exact Scheme.Modules.hom_ext _ _ fun W ↦ rfl

/-- The reduction isomorphism of the glued module at level `n`. -/
private noncomputable def levelTransitionIso (n : ℕ) :
    (Scheme.Modules.pullback (𝔛.ι n)).obj (D.levelModule (n + 1)) ≅ D.levelModule n :=
  have : IsIso (((pullbackPushforwardAdjunction (𝔛.ι n)).homEquiv _ _).symm
      (D.levelTransition n)) := by
    refine (Scheme.Modules.isIso_iff_of_isOpenCover_opensRange
      (U := fun i : 𝒰.I₀ ↦ (𝒰.X i).X n) (fun i ↦ levelι n i) (isOpenCover_levelι n) _).mpr
      fun i ↦ ?_
    have h := D.pullback_map_homEquiv_symm_levelTransition_comp n i
    have : IsIso ((Scheme.Modules.pullback (levelι n i)).map
        (((pullbackPushforwardAdjunction (𝔛.ι n)).homEquiv _ _).symm (D.levelTransition n)) ≫
          (D.levelRestrictIso n i).hom) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (D.levelRestrictIso n i).hom
  asIso (((pullbackPushforwardAdjunction (𝔛.ι n)).homEquiv _ _).symm (D.levelTransition n))

/-- The reduction isomorphisms of the glued module restrict to those of the modules of the
datum. -/
private lemma pullback_map_levelTransitionIso_hom_comp (n : ℕ) (i : 𝒰.I₀) :
    (Scheme.Modules.pullback (levelι n i)).map (D.levelTransitionIso n).hom ≫
        (D.levelRestrictIso n i).hom =
      (Scheme.Modules.pullbackComp (levelι n i) (𝔛.ι n)).hom.app _ ≫
        (pullbackCongr (levelι_comp_ι n i)).hom.app _ ≫
        (Scheme.Modules.pullbackComp ((𝒰.X i).ι n) (levelι (n + 1) i)).inv.app _ ≫
        (Scheme.Modules.pullback ((𝒰.X i).ι n)).map (D.levelRestrictIso (n + 1) i).hom ≫
        ((D.obj i).transitionIso n).hom :=
  D.pullback_map_homEquiv_symm_levelTransition_comp n i

/-- Every level of the glued module is finitely presented, finite presentation being local. -/
private lemma isFinitePresentation_levelModule (n : ℕ) :
    (D.levelModule n).IsFinitePresentation := by
  refine isFinitePresentation_of_isFinitePresentation_restrict _
    (fun i : 𝒰.I₀ ↦ (levelι n i).opensRange) (isOpenCover_levelι n) fun i ↦ ?_
  rw [← isFinitePresentation_restrict_iff_of_isIso _ (levelι n i).isoOpensRange.hom]
  exact (SheafOfModules.isFinitePresentation ((𝒰.X i).X n).ringCatSheaf).prop_of_iso
    ((restrictFunctorComp _ _).symm.app _ ≪≫
      (restrictFunctorCongr (levelι n i).isoOpensRange_hom_ι).app _ ≪≫
      (restrictFunctorIsoPullback _).app _ ≪≫ D.levelRestrictIso n i).symm inferInstance

end GlueData

open GlueData in
/-- The **coherent formal module glued from a gluing datum** along a locally directed open cover:
at every level, the module glued from the levels of the modules of the datum. -/
private noncomputable def GlueData.glued (D : GlueData 𝒰) : CoherentFormalModule 𝔛 where
  obj n := D.levelModule n
  isFinitePresentation n := D.isFinitePresentation_levelModule n
  transitionIso n := D.levelTransitionIso n


namespace GlueData

variable {𝒰} (D : GlueData 𝒰)

private lemma f_app_eq_levelι (n : ℕ) (i : 𝒰.I₀) : (𝒰.f i).app n = levelι n i := by
  rw [levelι, DirectedOpenCover.ι_levelIso_hom]

/-- **The glued module restricts to the modules of the datum**: its pullback to every member
`X i` of the cover is `D.obj i`. -/
private noncomputable def restrictGluedIso (i : 𝒰.I₀) : (pullback (𝒰.f i)).obj D.glued ≅ D.obj i :=
  isoMk (fun n ↦ (pullbackCongr (f_app_eq_levelι n i)).app _ ≪≫ D.levelRestrictIso n i)
    fun n ↦ pullback_map_pullbackCongr_hom_app_comp_comp_of_commSq (f_app_eq_levelι n i)
      (f_app_eq_levelι (n + 1) i) ((𝒰.f i).naturality n) _ _ _ _
      (D.pullback_map_levelTransitionIso_hom_comp n i)

private lemma restrictGluedIso_hom_app (i : 𝒰.I₀) (n : ℕ) :
    (D.restrictGluedIso i).hom.app n =
      (pullbackCongr (f_app_eq_levelι n i)).hom.app (D.levelModule n) ≫
        (D.levelRestrictIso n i).hom :=
  isoMk_hom_app _ _ n

/-- The restriction isomorphisms of the glued module are compatible with the gluing isomorphisms
of the datum. -/
private lemma pullback_map_restrictGluedIso_hom_comp {i j : 𝒰.I₀} (h : i ≤ j) :
    (pullback (𝒰.trans h)).map (D.restrictGluedIso j).hom ≫ (D.iso h).hom =
      (pullbackComp (𝒰.trans h) (𝒰.f j)).hom.app D.glued ≫ eqToHom (by rw [𝒰.trans_f]) ≫
        (D.restrictGluedIso i).hom := by
  refine hom_ext fun n ↦ ?_
  rw [comp_app, comp_app, comp_app, pullback_map_app, pullbackComp_hom_app_app, eqToHom_app,
    restrictGluedIso_hom_app, restrictGluedIso_hom_app]
  refine (pullback_map_pullbackCongr_hom_app_comp_comp_of_comp_eq (f_app_eq_levelι n j)
    (f_app_eq_levelι n i) (trans_app_levelι n h) _ _ _
    (D.levelRestrictIso_hom_eq n h)).trans ?_
  simp only [pullbackCongr, eqToIso.hom, CategoryTheory.eqToHom_app, eqToHom_trans_assoc]
  -- The two sides differ only in how the `n`-th level of the glued module is written, which
  -- `simp` does not see through when composing the two transports.
  erw [eqToHom_trans_assoc]
  rfl

end GlueData

/-- **Coherent formal modules glue along a locally directed open cover.** For a gluing datum `D`
along a locally directed open cover `𝒰` of an adic thickening system `𝔛`, there is a coherent
formal module `M` on `𝔛` with isomorphisms `e i : (f i)^* M ≅ D.obj i` from its restrictions to
the members of the cover, compatible with the gluing isomorphisms of `D`: for `i ≤ j`, the
restriction of `e j` to `X i`, followed by `D.iso`, is `e i`. -/
theorem GlueData.exists_pullback_iso (D : GlueData 𝒰) :
    ∃ (M : CoherentFormalModule 𝔛) (e : ∀ i, (pullback (𝒰.f i)).obj M ≅ D.obj i),
      ∀ {i j : 𝒰.I₀} (h : i ≤ j), (pullback (𝒰.trans h)).map (e j).hom ≫ (D.iso h).hom =
        (pullbackComp (𝒰.trans h) (𝒰.f j)).hom.app M ≫ eqToHom (by rw [𝒰.trans_f]) ≫ (e i).hom :=
  ⟨D.glued, D.restrictGluedIso, fun h ↦ D.pullback_map_restrictGluedIso_hom_comp h⟩


section Hom

variable {M N : CoherentFormalModule 𝔛}

/-- **Morphisms of coherent formal modules glue along a locally directed open cover.** Let `𝒰` be
a locally directed open cover of an adic thickening system `𝔛` and `M`, `N` coherent formal
modules on `𝔛`. Morphisms `φ i` between the restrictions of `M` and `N` to the members `X i` of
the cover such that, for `i ≤ j`, the restriction of `φ j` to `X i` is `φ i`, are the restrictions
of a unique morphism `M ⟶ N`. -/
theorem existsUnique_pullback_map_eq
    (φ : ∀ i, (pullback (𝒰.f i)).obj M ⟶ (pullback (𝒰.f i)).obj N)
    (hφ : ∀ {i j : 𝒰.I₀} (h : i ≤ j), (pullback (𝒰.trans h)).map (φ j) ≫
        (pullbackComp (𝒰.trans h) (𝒰.f j)).hom.app N ≫ eqToHom (by rw [𝒰.trans_f]) =
      (pullbackComp (𝒰.trans h) (𝒰.f j)).hom.app M ≫ eqToHom (by rw [𝒰.trans_f]) ≫ φ i) :
    ∃! ψ : M ⟶ N, ∀ i, (pullback (𝒰.f i)).map ψ = φ i := by
  -- At every level, the components of `φ` glue to a morphism of modules.
  have hφ' (n : ℕ) {i j : (𝒰.levelCover n).I₀} (h : i ⟶ j) :
      (Scheme.Modules.pullback ((𝒰.levelCover n).trans h)).map ((φ j).app n) ≫
          (Scheme.Modules.pullbackComp ((𝒰.levelCover n).trans h)
            ((𝒰.levelCover n).f j)).hom.app (N.obj n) ≫
            (Scheme.Modules.pullbackCongr ((𝒰.levelCover n).trans_map h)).hom.app (N.obj n) =
        (Scheme.Modules.pullbackComp ((𝒰.levelCover n).trans h)
            ((𝒰.levelCover n).f j)).hom.app (M.obj n) ≫
          (Scheme.Modules.pullbackCongr ((𝒰.levelCover n).trans_map h)).hom.app (M.obj n) ≫
            (φ i).app n := by
    have := congrArg (fun f ↦ Hom.app f n) (hφ h.le)
    simp only [comp_app, pullback_map_app, pullbackComp_hom_app_app, eqToHom_app] at this
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, CategoryTheory.eqToHom_app]
    -- The members and transition maps of `𝒰.levelCover n` are the levels of those of `𝒰`
    -- (`DirectedOpenCover.levelCover_f`, `DirectedOpenCover.levelCover_trans`, both `rfl`); they
    -- occur in the types of the modules here, so `rw` and `simp` cannot replace them.
    exact this
  choose ψ hψ using fun n ↦
    (Descent.existsUnique_pullback_map_eq_of_locallyDirected (𝒰.levelCover n)
      (fun i ↦ (φ i).app n) (hφ' n)).exists
  have hfaithful := jointlyFaithful_pullback_of_isOpenCover_opensRange 𝒰.f
    fun n ↦ (𝒰.levelCover n).isOpenCover_opensRange
  refine ⟨⟨ψ, fun n ↦ ?_⟩, fun i ↦ hom_ext fun n ↦ hψ n i, fun ψ' hψ' ↦
    hfaithful.map_injective fun i ↦ (hψ' i).trans (hom_ext fun n ↦ (hψ n i).symm)⟩
  -- The naturality of the glued morphism is checked on the cover, where it is that of `φ i`.
  refine (Scheme.Modules.jointlyFaithful_pullback_of_isOpenCover_opensRange
    (fun i : 𝒰.I₀ ↦ (𝒰.f i).app n)
    (𝒰.levelCover n).isOpenCover_opensRange).map_injective fun i ↦ ?_
  rw [← cancel_epi ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨(𝒰.f i).naturality n⟩).hom.app
    (M.obj (n + 1))), Functor.map_comp, Functor.map_comp]
  have key := (Scheme.Modules.pullbackCompIsoOfCommSq ⟨(𝒰.f i).naturality n⟩).hom.naturality
    (ψ (n + 1))
  simp only [Functor.comp_map] at key
  -- `(𝒰.levelCover n).f i` is `(𝒰.f i).app n` (`DirectedOpenCover.levelCover_f`, `rfl`), which
  -- cannot be rewritten in `hψ` as it occurs in the types of both sides.
  have hψ₀ : (Scheme.Modules.pullback ((𝒰.f i).app n)).map (ψ n) = (φ i).app n := hψ n i
  have hψ₁ : (Scheme.Modules.pullback ((𝒰.f i).app (n + 1))).map (ψ (n + 1)) =
      (φ i).app (n + 1) := hψ (n + 1) i
  rw [← reassoc_of% key, hψ₁, hψ₀, ← pullback_obj_transitionIso_hom]
  -- The goal is the naturality of `φ i`, with the reduction isomorphism of the restriction of `M`
  -- unfolded by `pullback_obj_transitionIso_hom`, which `rw` cannot fold back because the levels
  -- of the restriction of `M` are only definitionally the pullbacks of the levels of `M`.
  exact ((φ i).naturality n).trans (Category.assoc _ _ _)

end Hom

end CoherentFormalModule

end TauCeti.AlgebraicGeometry.AdicThickeningSystem
