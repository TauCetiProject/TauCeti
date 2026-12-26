/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BigSheaf
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology

import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.AlgebraicGeometry.Sites.Fppf.Effacement
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Reindex
import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.Detection

/-!
# Fppf cohomology of quasi-coherent modules on affine schemes

Let `F` be a quasi-coherent `𝒪_S`-module and
`AlgebraicGeometry.Scheme.Modules.fppfSheaf F : T ↦ Γ(T, T.hom^* F)` the big fpqc sheaf `F^a`,
regarded as an abelian sheaf on the big fppf site of `S` with the coefficients
`AddCommGrpCat.{u + 1}` of fppf cohomology. This file proves that it has no fppf cohomology in
positive degrees on affine `S`-schemes
(`AlgebraicGeometry.Scheme.Modules.subsingleton_fppfCohomology_fppfSheaf_succ_of_isAffine`); in
particular, for an affine scheme `S`, `Hⁿ(S_fppf, F^a) = 0` for all `n > 0`
(`AlgebraicGeometry.Scheme.Modules.subsingleton_H_fppfSheaf_succ_of_isAffine`). This is the
input from affine schemes to the comparison `Hⁿ(S_ét, F^a) = Hⁿ(S_fppf, F^a)` of the cohomology
of a quasi-coherent module for the étale and fppf topologies.

The restriction of `F^a` to the big fppf site of an `S`-scheme `g : S' ⟶ S` is the fppf sheaf of
`g^* F` (`AlgebraicGeometry.Scheme.Modules.fppfSheafPullbackIso`), and fppf cohomology does not
depend on the base, so it suffices to treat the terminal object of the big fppf site of an affine
scheme `Spec R`, by induction on the degree. A positive-degree class is killed by a single flat,
surjective, locally finitely presented map `Spec B ⟶ Spec R`
(`AlgebraicGeometry.Scheme.fppfCohomology.exists_isAffine_restrict_eq_zero`), so `B` is a
faithfully flat `R`-algebra, and the singleton Čech complex of `F^a` for `Spec B` is the Amitsur
complex of `B`, exact in positive degrees
(`AlgebraicGeometry.singletonBigPresheafCech_exactAt_succ`). The terms of the Čech nerve of
`Spec B` are affine, so by induction they carry no cohomology in lower positive degrees, and Čech
exactness detects that the class is zero
(`TauCeti.CategoryTheory.ext_uliftFreeYonedaSheaf_eq_zero_of_cechExactAt`). The argument is the
one for the small étale site in
`AlgebraicGeometry.Scheme.Modules.subsingleton_H'_etaleSheaf_succ_of_isAffine`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.fppfSheaf`: the fppf sheaf `F^a` of a quasi-coherent module.
* `AlgebraicGeometry.Scheme.Modules.fppfSheafPullbackIso`: its restriction along `g : S' ⟶ S` is
  the fppf sheaf of `g^* F`.
* `AlgebraicGeometry.Scheme.Modules.subsingleton_fppfCohomology_fppfSheaf_succ_of_isAffine`:
  `Hⁿ⁺¹_fppf(T, F^a) = 0` for every `S`-scheme `T` with `T.left` affine.
* `AlgebraicGeometry.Scheme.Modules.subsingleton_H_fppfSheaf_succ_of_isAffine`:
  `Hⁿ⁺¹(S_fppf, F^a) = 0` for an affine scheme `S`.

## References

* The Stacks Project, Proposition 35.9.3 (tag 03DW), *Quasi-coherent sheaves and topologies*,
  whose proof reduces to this vanishing on affine schemes.
* The Stacks Project, Section 21.10 (tag 03AV), *Čech cohomology and cohomology*, for the
  induction over a family of objects and coverings with vanishing higher Čech cohomology.
-/

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

namespace Modules

variable {S : Scheme.{u}}

/-- The abelian sheaf `F^a : T ↦ Γ(T, T.hom^* F)` on the big fppf site of `S` attached to a
quasi-coherent `𝒪_S`-module `F`, with the coefficients `AddCommGrpCat.{u + 1}` of fppf
cohomology: the lift `fppfSheafLift S` of the big fpqc sheaf `bigSheaf F`. -/
abbrev fppfSheaf (F : S.Modules) [F.IsQuasicoherent] :
    Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1} :=
  (fppfSheafLift S).obj ((SheafOfModules.toSheaf _).obj (bigSheaf F))

/-- The underlying presheaf of `fppfSheaf F` is `bigPresheaf F` followed by the universe lift. -/
lemma fppfSheaf_obj (F : S.Modules) [F.IsQuasicoherent] :
    (fppfSheaf F).obj = F.bigPresheaf.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1} :=
  rfl

/-- **Restriction of `F^a` along a morphism of schemes.** For `g : S' ⟶ S`, the restriction of the
fppf sheaf `F^a` to the big fppf site of `S'` is the fppf sheaf of `g^* F`. -/
def fppfSheafPullbackIso {S' : Scheme.{u}} (g : S' ⟶ S) (F : S.Modules) [F.IsQuasicoherent] :
    (fppfTopology.overMapPullback AddCommGrpCat.{u + 1} g).obj (fppfSheaf F) ≅
      fppfSheaf ((pullback g).obj F) :=
  -- Both underlying presheaves are, by definition, `F.bigPresheaf.presheaf` precomposed with
  -- `(Over.map g).op` and followed by `AddCommGrpCat.uliftFunctor`: `overMapPullback` is
  -- `sheafPushforwardContinuous` along `Over.map g`, which precomposes; `fppfSheafLift` composes
  -- with the universe lift (`fppfSheaf_obj`); and `PresheafOfModules.pushforward` precomposes the
  -- underlying presheaf and only restricts scalars, as in Mathlib's `Iso.refl`
  -- `PresheafOfModules.pushforward₀CompToPresheaf`. So the first step is `Iso.refl`.
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    ((Iso.refl _ : ((fppfTopology.overMapPullback AddCommGrpCat.{u + 1} g).obj
        (fppfSheaf F)).obj ≅
        ((PresheafOfModules.pushforward (bigRingCatSheafPullback g).hom).obj
          F.bigPresheaf).presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1}) ≪≫
      Functor.isoWhiskerRight ((PresheafOfModules.toPresheaf _).mapIso
        (bigPresheafPullbackIso g F)) AddCommGrpCat.uliftFunctor.{u + 1})

/-- Over an `S'`-scheme `T`, the restriction isomorphism is the composition isomorphism
`(T.hom ≫ g)^* F ≅ T.hom^* g^* F` on global sections, lifted to `ULift`. -/
@[simp]
lemma fppfSheafPullbackIso_hom_hom_app_apply {S' : Scheme.{u}} (g : S' ⟶ S) (F : S.Modules)
    [F.IsQuasicoherent] (T : Over S')
    (s : ((fppfTopology.overMapPullback AddCommGrpCat.{u + 1} g).obj (fppfSheaf F)).obj.obj
      (op T)) :
    dsimp% (fppfSheafPullbackIso g F).hom.hom.app (op T) s =
      ULift.up (((pullbackComp T.hom g).inv.app F).app ⊤ s.down) :=
  -- By the identification in `fppfSheafPullbackIso`, sections over `T` are lifts of sections of
  -- `bigPresheaf F` over `(Over.map g).obj T`, so this is the component of
  -- `bigPresheafPullbackIso` there.
  congrArg ULift.up (bigPresheafPullbackIso_hom_app_apply g F T s.down)

/-- Over an `S'`-scheme `T`, the inverse restriction isomorphism is the composition isomorphism
`T.hom^* g^* F ≅ (T.hom ≫ g)^* F` on global sections, lifted to `ULift`. -/
@[simp]
lemma fppfSheafPullbackIso_inv_hom_app_apply {S' : Scheme.{u}} (g : S' ⟶ S) (F : S.Modules)
    [F.IsQuasicoherent] (T : Over S') (s : (fppfSheaf ((pullback g).obj F)).obj.obj (op T)) :
    dsimp% (fppfSheafPullbackIso g F).inv.hom.app (op T) s =
      ULift.up (((pullbackComp T.hom g).hom.app F).app ⊤ s.down) :=
  congrArg ULift.up (bigPresheafPullbackIso_inv_app_apply g F T s.down)

/-! ### Vanishing on affine schemes -/

/-- **Faithfully flat descent for the Čech complex of the fppf sheaf `F^a`.** For a quasi-coherent
module `F` on `Spec R` and a faithfully flat `R`-algebra `B`, the singleton Čech complex of
`fppfSheaf F` for `Spec B ⟶ Spec R` is exact in every positive degree. The family is indexed by
`PUnit.{u + 2}`, a type of the universe `u + 1` of the coefficients, as Čech detection of
cohomology classes on the big fppf site requires. -/
theorem singletonFppfSheafCech_exactAt_succ {R : CommRingCat.{u}} (F : (Spec R).Modules)
    [F.IsQuasicoherent] (B : CommAlgCat.{u} R) [Module.FaithfullyFlat R B] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 2} ↦ (algSpec R).obj (op B))).obj
      (fppfSheaf F).obj).ExactAt (n + 1) := by
  let U := (algSpec R).obj (op B)
  -- Lift the exactness of the Amitsur complex to the coefficients `AddCommGrpCat.{u + 1}`, and
  -- then reindex the family by `PUnit.{u + 2}`.
  have hC : ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ U)).obj
      F.bigPresheaf.presheaf).ExactAt (n + 1) := singletonBigPresheafCech_exactAt_succ R F B n
  have hC₁ : ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ U)).obj
      (F.bigPresheaf.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1})).ExactAt (n + 1) :=
    (exactAt_iff_of_quasiIsoAt ((cechComplexFunctorMapIso (fun _ : PUnit.{u + 1} ↦ U)
      AddCommGrpCat.uliftFunctor.{u + 1}).app F.bigPresheaf.presheaf).hom (n + 1)).1
      ((ShortComplex.exact_map_iff_of_faithful _ AddCommGrpCat.uliftFunctor.{u + 1}).2 hC)
  exact (exactAt_iff_of_quasiIsoAt
    ((Equiv.punitEquivPUnit.{u + 2, u + 1}.cechComplexReindexIso
      (fun _ : PUnit.{u + 1} ↦ U)).app _).hom (n + 1)).2 hC₁

/-- Reduction to spectra: if the fppf sheaves of quasi-coherent modules on spectra have no
cohomology of degree `n` at the terminal object, then the fppf sheaf of a quasi-coherent module
on any scheme has no cohomology of degree `n` at an affine object `T`. Writing `T` as
`Spec Γ(T.left, ⊤)` over `S` through `g`, its cohomology is the cohomology of the terminal object
of the big fppf site of `Spec Γ(T.left, ⊤)` with coefficients in the restriction of `F^a`, which is
the fppf sheaf of `g^* F`. -/
private theorem subsingleton_fppfCohomology_of_forall_spec (n : ℕ)
    (h : ∀ (R : CommRingCat.{u}) (F : (Spec R).Modules) [F.IsQuasicoherent],
      Subsingleton (fppfCohomology (fppfSheaf F) (Over.mk (𝟙 (Spec R))) n))
    (F : S.Modules) [F.IsQuasicoherent] (T : Over S) [IsAffine T.left] :
    Subsingleton (fppfCohomology (fppfSheaf F) T n) := by
  let g : Spec Γ(T.left, ⊤) ⟶ S := T.left.isoSpec.inv ≫ T.hom
  let e : (Over.map g).obj (Over.mk (𝟙 (Spec Γ(T.left, ⊤)))) ≅ T :=
    Over.isoMk T.left.isoSpec.symm (by simp [g])
  have := h Γ(T.left, ⊤) ((pullback g).obj F)
  let φ : fppfCohomology (fppfSheaf F) T n ≃+
      fppfCohomology (fppfSheaf ((pullback g).obj F)) (Over.mk (𝟙 _)) n :=
    (TauCeti.extAddEquivOfIso ((uliftFreeYonedaSheafFunctor.{u + 1} _).mapIso e.symm)
      (Iso.refl _) n).trans ((fppfCohomology.baseEquiv (fppfSheaf F) g _ n).trans
        (TauCeti.extAddEquivOfIso (Iso.refl _) (fppfSheafPullbackIso g F) n))
  exact φ.injective.subsingleton

/-- **Fppf cohomology of a quasi-coherent module vanishes on affine objects.** For a
quasi-coherent `𝒪_S`-module `F` and an `S`-scheme `T` with `T.left` affine, the fppf cohomology
`Hⁿ⁺¹_fppf(T, F^a)` of the sheaf `F^a : W ↦ Γ(W, W.hom^* F)` vanishes. -/
theorem subsingleton_fppfCohomology_fppfSheaf_succ_of_isAffine (n : ℕ) (F : S.Modules)
    [F.IsQuasicoherent] (T : Over S) [IsAffine T.left] :
    Subsingleton (fppfCohomology (fppfSheaf F) T (n + 1)) := by
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  refine subsingleton_fppfCohomology_of_forall_spec (n + 1) (fun R F _ ↦ ?_) F T
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  let T₀ : Over (Spec R) := Over.mk (𝟙 (Spec R))
  let hT : IsTerminal T₀ := Over.mkIdTerminal
  have : CompactSpace T₀.left := inferInstanceAs (CompactSpace (Spec R))
  -- A single flat, surjective, locally finitely presented map `W ⟶ Spec R` with `W` affine kills
  -- `x`; write `W` as the spectrum of an `R`-algebra `B`, necessarily faithfully flat.
  obtain ⟨W, f, hWa, hWf, hWs, hWl, hx⟩ := fppfCohomology.exists_isAffine_restrict_eq_zero _ x
  obtain ⟨B, ⟨eB⟩⟩ := (essImage_algSpec (R := R) (G := W)).mpr hWa
  let U := (algSpec R).obj B
  have hU : U.hom = eB.hom.left ≫ f.left := by
    rw [← Over.w eB.hom, ← Over.w f]
    simp
  have : Flat U.hom := by rw [hU]; infer_instance
  have : Surjective U.hom := by rw [hU]; infer_instance
  have : LocallyOfFinitePresentation U.hom := by rw [hU]; infer_instance
  have : Module.FaithfullyFlat R B.unop :=
    RingHom.faithfullyFlat_algebraMap_iff.mp ((flat_and_surjective_SpecMap_iff _).mp
      ⟨(algSpec_obj_hom B) ▸ ‹Flat U.hom›, (algSpec_obj_hom B) ▸ ‹Surjective U.hom›⟩)
  -- The singleton Čech complex of `F^a` for `Spec B` is the Amitsur complex of `B`.
  have hC₂ := singletonFppfSheafCech_exactAt_succ F B.unop n
  refine ext_uliftFreeYonedaSheaf_eq_zero_of_cechExactAt (fun _ : PUnit.{u + 2} ↦ U) hT ?_ n ?_
    hC₂ x fun _ ↦ ?_
  · have hTU : (hT.from U).left = U.hom := Over.mkIdTerminal_from_left U
    have : Flat (hT.from U).left := by rw [hTU]; infer_instance
    have : Surjective (hT.from U).left := by rw [hTU]; infer_instance
    have : LocallyOfFinitePresentation (hT.from U).left := by rw [hTU]; infer_instance
    refine (GrothendieckTopology.coversTop_iff_of_isTerminal _ T₀ hT _).2
      ((fppfTopology.over (Spec R)).superset_covering ?_
        (generate_singleton_mem_fppfTopology_over (hT.from U)))
    rintro Y g ⟨Z, a, b, hb, -⟩
    cases hb
    exact ⟨PUnit.unit, ⟨a⟩⟩
  · -- The terms of the Čech nerve of `Spec B` are affine, so the induction hypothesis applies.
    intro m _ k hk
    have : IsAffine (∏ᶜ fun _ : Fin (m + 1) ↦ U).left :=
      essImage_algSpec.mp ⟨_, ⟨PreservesProduct.iso (algSpec R) fun _ : Fin (m + 1) ↦ B⟩⟩
    exact ih k hk F _
  · rw [hT.hom_ext (hT.from U) (eB.hom ≫ f), ← fppfCohomology.restrict_apply,
      fppfCohomology.restrict_comp, hx, map_zero]

/-- **Fppf cohomology of a quasi-coherent module on an affine scheme.** For an affine scheme `S`
and a quasi-coherent `𝒪_S`-module `F`, the fppf cohomology `Hⁿ⁺¹(S_fppf, F^a)` vanishes. -/
theorem subsingleton_H_fppfSheaf_succ_of_isAffine [IsAffine S] (n : ℕ) (F : S.Modules)
    [F.IsQuasicoherent] :
    Subsingleton (Sheaf.H.{u + 1} (fppfSheaf F) (n + 1)) := by
  have : IsAffine (Over.mk (𝟙 S)).left := ‹IsAffine S›
  have h := subsingleton_fppfCohomology_fppfSheaf_succ_of_isAffine n F (Over.mk (𝟙 S))
  exact ⟨fun a b ↦ (fppfCohomology.equivH (fppfSheaf F) (n + 1)).symm.injective (h.elim _ _)⟩

end Modules

end AlgebraicGeometry.Scheme
