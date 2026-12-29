/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels

/-!
# Global presentations of quasicoherent sheaves on affine schemes

A quasicoherent module on an affine scheme admits a global presentation by free sheaves,
with arbitrary sets of generators and relations. This permits colimit arguments with
quasicoherent modules on an affine scheme, even when no finite generation is assumed.
Finite presentations on an open subscheme also transport to its slice site via Mathlib's
`Scheme.Modules.overEquiv`.

A module on an arbitrary scheme that is quasicoherent over an affine open `V` is, up to morphisms
that are isomorphisms over `V`, a quotient of a free module by a submodule that is quasicoherent
over `V` (`Scheme.Modules.exists_epi_free_of_isQuasicoherent_restrict`).

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

/-- A finite presentation on an open subscheme gives a finite presentation on its slice site. -/
theorem exists_isFinite_presentation_over_of_restrict
    {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (P : (M.restrict U.ι).Presentation) [P.IsFinite] :
    ∃ Q : (M.over U).Presentation, Q.IsFinite := by
  -- Use the sheaf-category instance so presentation transport finds colimit preservation
  -- and the isomorphism instance without crossing the scheme-module category wrapper.
  let G : SheafOfModules U.toScheme.ringCatSheaf ⥤
      SheafOfModules (X.ringCatSheaf.over U) := (Scheme.Modules.overEquiv U).inverse
  have : PreservesColimitsOfSize.{u, u} G :=
    (Scheme.Modules.overEquiv U).symm.toAdjunction.leftAdjoint_preservesColimits
  let e : G.obj (M.restrict U.ι) ≅ M.over U :=
    (Scheme.Modules.overEquiv U).inverse.mapIso ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
      (Scheme.Modules.overEquiv U).unitIso.symm.app (M.over U)
  let Q := P.map G (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
  have : Q.IsFinite := SheafOfModules.Presentation.isFinite_map _ _ _
  exact ⟨Q.ofIsIso e.hom, inferInstance⟩

/-- A presentation on the canonical spectrum of an affine scheme transports back to a
presentation on the affine scheme. -/
def presentationOfIsoSpec
    {X : Scheme.{u}} [IsAffine X] (M : X.Modules)
    (P : ((Scheme.Modules.pullback X.isoSpec.inv).obj M).Presentation) : M.Presentation := by
  let F : SheafOfModules (Spec Γ(X, ⊤)).ringCatSheaf ⥤
      SheafOfModules X.ringCatSheaf := Scheme.Modules.pullback X.isoSpec.hom
  have : PreservesColimitsOfSize.{u, u} F :=
    (Scheme.Modules.pullbackPushforwardAdjunction X.isoSpec.hom).leftAdjoint_preservesColimits
  let h : F.obj ((Scheme.Modules.pullback X.isoSpec.inv).obj M) ≅ M :=
    (Scheme.Modules.pullbackComp X.isoSpec.hom X.isoSpec.inv).app M ≪≫
      (Scheme.Modules.pullbackCongr X.isoSpec.hom_inv_id).app M ≪≫
      (Scheme.Modules.pullbackId X).app M
  exact @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ h.hom (Iso.isIso_hom h)
    (P.map F (Scheme.Modules.pullbackObjUnitIso X.isoSpec.hom).symm)

/-- Transporting a presentation from the canonical spectrum preserves finite generators and
finite relations. -/
instance isFinite_presentationOfIsoSpec
    {X : Scheme.{u}} [IsAffine X] (M : X.Modules)
    (P : ((Scheme.Modules.pullback X.isoSpec.inv).obj M).Presentation) [P.IsFinite] :
    (M.presentationOfIsoSpec P).IsFinite := by
  let F : SheafOfModules (Spec Γ(X, ⊤)).ringCatSheaf ⥤
      SheafOfModules X.ringCatSheaf := Scheme.Modules.pullback X.isoSpec.hom
  have : PreservesColimitsOfSize.{u, u} F :=
    (Scheme.Modules.pullbackPushforwardAdjunction X.isoSpec.hom).leftAdjoint_preservesColimits
  unfold Scheme.Modules.presentationOfIsoSpec
  exact @SheafOfModules.instIsFiniteOfIsIso _ _ _ _ _ _ _ _ _ (Iso.isIso_hom _) _
    (SheafOfModules.Presentation.isFinite_map _ _ _)

/-- A quasicoherent module on an affine scheme admits a global presentation by free sheaves.
The generating and relation families need not be finite. -/
theorem nonempty_presentation_of_isAffine
    {X : Scheme.{u}} [IsAffine X] (M : X.Modules) [M.IsQuasicoherent] :
    Nonempty M.Presentation := by
  let e := X.isoSpec
  let N := (Scheme.Modules.pullback e.inv).obj M
  have : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback e.inv M
  let A := moduleSpecΓFunctor.obj N
  let P := presentationTilde A Set.univ (by simp) _ (Submodule.span_eq _)
  -- Supply the isomorphism instance explicitly: the presentation API uses sheaves of modules,
  -- while `fromTildeΓ` is stated with the category instance on scheme modules.
  let Q := @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _
    (Scheme.Modules.fromTildeΓ N)
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N) P
  exact ⟨M.presentationOfIsoSpec Q⟩

/-- **Presentations over an affine open.** If `N` is quasicoherent over an affine open `V` of `X`,
then up to morphisms `N ⟶ N'` and `N'' ⟶ N'` that are isomorphisms over `V` it is the quotient `N''`
of a free module on `X`, and the kernel of `𝒪_X^(I) ⟶ N''` is quasicoherent over `V`. -/
theorem exists_epi_free_of_isQuasicoherent_restrict {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (N : X.Modules) (hN : (N.restrict V.ι).IsQuasicoherent) :
    ∃ (I : Type u) (N' N'' : X.Modules) (a : N ⟶ N') (b : N'' ⟶ N')
      (p : Quiver.Hom (V := X.Modules) (SheafOfModules.free I) N''),
      IsIso ((restrictFunctor V.ι).map a) ∧ IsIso ((restrictFunctor V.ι).map b) ∧ Epi p ∧
        ((kernel p).restrict V.ι).IsQuasicoherent := by
  have : IsAffine V := hV
  obtain ⟨P⟩ := nonempty_presentation_of_isAffine (N.restrict V.ι)
  let j := restrictFunctor V.ι
  let adj := restrictAdjunction V.ι
  -- The free modules on `X` and on `V`, as objects of the categories of modules on schemes.
  let F : X.Modules := SheafOfModules.free P.generators.I
  let F' : V.toScheme.Modules := SheafOfModules.free P.generators.I
  let π : F' ⟶ N.restrict V.ι := P.generators.π
  have hπ : Epi π := P.generators.epi
  let e : j.obj F ≅ F' :=
    (restrictFunctorIsoPullback V.ι).app _ ≪≫ SheafOfModules.pullbackObjFreeIso _ _
  -- `N'` is `j_* (N|_V)`, and `N''` is the image of the transpose of the generators of `N|_V`.
  let p := adj.homEquiv _ _ (e.hom ≫ π)
  have hp : Epi (j.map p) := by
    have h : j.map p ≫ adj.counit.app (N.restrict V.ι) = e.hom ≫ π :=
      (adj.homEquiv_counit (g := p)).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
    exact (epi_comp_iff_of_isIso _ (adj.counit.app (N.restrict V.ι))).1 (h ▸ epi_comp _ _)
  have ha : IsIso (j.map (adj.unit.app N)) :=
    IsIso.of_isIso_fac_right (adj.left_triangle_components N)
  have hb : IsIso (j.map (image.ι p)) := by
    rw [← image.fac p, Functor.map_comp] at hp
    have : Epi (j.map (image.ι p)) := epi_of_epi (j.map (factorThruImage p)) _
    exact isIso_of_mono_of_epi _
  have hq : Epi (factorThruImage p) := inferInstance
  refine ⟨_, _, _, adj.unit.app N, image.ι p, factorThruImage p, ha, hb, hq, ?_⟩
  let e' := asIso (j.map (adj.unit.app N)) ≪≫ (asIso (j.map (image.ι p))).symm
  have : ((image p).restrict V.ι).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso e' hN
  have : (F.restrict V.ι).IsQuasicoherent := inferInstance
  exact (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso
    (PreservesKernel.iso j (factorThruImage p)).symm
    (inferInstanceAs (kernel (j.map (factorThruImage p))).IsQuasicoherent)

end

end AlgebraicGeometry.Scheme.Modules
