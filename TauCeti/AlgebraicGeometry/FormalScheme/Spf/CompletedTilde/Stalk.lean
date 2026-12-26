/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Stalk
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent

import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.Flat.Annihilator
import TauCeti.RingTheory.FormalGlueing.Torsion
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# The stalks of the module `M^Δ` on a formal spectrum

Let `A` be an adic ring with ideal of definition `I`, let `i : Spf A ⟶ Spec A` be the canonical
morphism, and let `M` be an `A`-module. The stalk of `i^* M~`
(`TauCeti.FormalScheme.Spf.pullbackTilde`) at an open prime `𝔭` is `𝒪_{Spf A, 𝔭} ⊗_A M`, naturally
in `M`. This file deduces:

* if `A` is noetherian and `M` is finite, an element of the stalk is zero as soon as its images in
  the stalks of `i^* (M ⧸ Iⁿ M)~` are zero for all `n`, by Krull's intersection theorem;
* if `M` is `I`-power torsion, that is, every element of `M` is killed by a power of `I`, then
  `(M~)_𝔭 → (i^* M~)_𝔭` is bijective, because `A_𝔭 → 𝒪_{Spf A, 𝔭}` is bijective modulo every
  power of `I`.

## Main definitions and results

* `TauCeti.FormalScheme.Spf.pullbackTilde.stalkEquiv p M`: the isomorphism
  `𝒪_{Spf A, 𝔭} ⊗_A M ≃ (i^* M~)_𝔭`.
* `TauCeti.FormalScheme.Spf.pullbackTilde.eq_zero_of_forall_stalkFunctor_map_eq_zero`: the
  stalks of `M^Δ` are separated by the reductions modulo `Iⁿ`.
* `TauCeti.FormalScheme.Spf.pullbackTilde.toPullbackStalk_bijective_of_primaryComponent_eq_top`:
  the comparison of the stalks of `M~` and `i^* M~` for an `I`-power torsion module.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.8.8–10.8.9 and
  10.10.1–10.10.2.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry TensorProduct

namespace TauCeti.FormalScheme.Spf.pullbackTilde

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  (p : carrier A)

variable (M : ModuleCat.{u} A)

/-! ### The stalk of `M~` at the image of `𝔭`

The local ring `A_𝔭` and its module `M_𝔭` appear as the stalks of `𝒪_{Spec A}` and `M~` at the point
`i(𝔭)`. Instance search does not find their module structures at a point written in this form, so
they are recorded here. -/

/-- The stalk of `𝒪_{Spec A}` at the image of `𝔭`. -/
private abbrev specStalk : Type u := (Spec (.of A)).presheaf.stalk ((ofSpfToSpec A).hom.base p)

/-- The stalk of `M~` at the image of `𝔭`. -/
private abbrev tildeStalk : Type u :=
  (tilde (R := .of A) M).presheaf.stalk ((ofSpfToSpec A).hom.base p)

private noncomputable instance algebraSpecStalk : Algebra A (specStalk p) :=
  StructureSheaf.stalkAlgebra (CommRingCat.of A) ((ofSpfToSpec A).hom.base p)

private noncomputable instance moduleTildeStalk : Module A (tildeStalk p M) :=
  let h (B : CommRingCat.{u}) (N : ModuleCat.{u} B) (x : PrimeSpectrum.Top B) :
    Module B ((tilde N).presheaf.stalk x) := inferInstance
  h (.of A) M ((ofSpfToSpec A).hom.base p)

private noncomputable instance moduleSpecStalkTildeStalk : Module (specStalk p) (tildeStalk p M) :=
  Scheme.Modules.stalkModule (X := Spec (.of A)) (tilde (R := .of A) M)
    ((ofSpfToSpec A).hom.base p)

private instance isScalarTower_tildeStalk : IsScalarTower A (specStalk p) (tildeStalk p M) :=
  tilde.isScalarTower_stalk (R := .of A) M ((ofSpfToSpec A).hom.base p)

/-- The sheaf `M~`, as a module on the formal scheme `Spec A`. The equivalence of modules on the
scheme `Spec A` with modules on it as a formal scheme is the identity by definition, so the germs
and stalks of this module are those of `M~`; the declarations below use this. -/
private noncomputable abbrev tildeFormal : (Spec (.of A)).toFormalScheme.Modules :=
  (Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M)

/-- The canonical map `M → (M~)_{i(𝔭)}`. -/
private noncomputable def toTildeStalk : M →ₗ[A] tildeStalk p M :=
  (tilde.toStalk (R := .of A) M ((ofSpfToSpec A).hom.base p)).hom

private theorem isBaseChange_toTildeStalk : IsBaseChange (specStalk p) (toTildeStalk p M) :=
  tilde.isBaseChange_toStalk (R := .of A) M ((ofSpfToSpec A).hom.base p)

/-! ### The stalks of `i^* M~` -/

/-- The stalk of `𝒪_{Spf A}` at `𝔭`. -/
private abbrev spfStalk : Type u := (ofSpf A).presheaf.stalk p

/-- The stalk of `i^* M~` at `𝔭`. -/
private abbrev pullbackTildeStalk : Type u :=
  (Modules.stalkFunctor (ofSpf A) p).obj ((pullbackTilde A).obj M)

private noncomputable instance algebraSpecStalkSpfStalk : Algebra (specStalk p) (spfStalk p) :=
  TauCeti.SheafOfModules.stalkAlgebra (toRingCatSheafHom (ofSpfToSpec A)) p

/-- The structure map `A → 𝒪_{Spec A, i(𝔭)}` is the canonical map into the stalk. -/
private theorem algebraMap_specStalk : algebraMap A (specStalk p) =
    (StructureSheaf.toStalk A ((ofSpfToSpec A).hom.base p)).hom :=
  RingHom.ext (StructureSheaf.stalkAlgebra_map (R := A) _)

/-- The structure map `𝒪_{Spec A, i(𝔭)} → 𝒪_{Spf A, 𝔭}` is the stalk map of `i`. -/
private theorem algebraMap_specStalk_spfStalk : algebraMap (specStalk p) (spfStalk p) =
    ((ofSpfToSpec A).hom.stalkMap p).hom :=
  -- `stalkAlgebra` is by definition the algebra structure given by `ringStalkMap`
  congrArg (·.hom) (ringStalkMap_toRingCatSheafHom (ofSpfToSpec A) p)

private instance isScalarTower_spfStalk : IsScalarTower A (specStalk p) (spfStalk p) :=
  .of_algebraMap_eq fun a ↦ by
    rw [algebraMap_stalk_ofSpf, algebraMap_specStalk_spfStalk, algebraMap_specStalk]
    exact (stalkMap_ofSpfToSpec_toStalk p a).symm

private noncomputable instance moduleSpecStalkPullbackTildeStalk :
    Module (specStalk p) (pullbackTildeStalk p M) :=
  TauCeti.SheafOfModules.pullbackStalkModule (toRingCatSheafHom (ofSpfToSpec A)) (tildeFormal M) p

private instance isScalarTower_specStalk_pullbackTildeStalk :
    IsScalarTower (specStalk p) (spfStalk p) (pullbackTildeStalk p M) :=
  TauCeti.SheafOfModules.pullbackStalk_isScalarTower (toRingCatSheafHom (ofSpfToSpec A))
    (tildeFormal M) p

private noncomputable instance modulePullbackTildeStalk : Module A (pullbackTildeStalk p M) :=
  Module.compHom _ (algebraMap A (spfStalk p))

private instance isScalarTower_pullbackTildeStalk :
    IsScalarTower A (spfStalk p) (pullbackTildeStalk p M) :=
  .of_algebraMap_smul fun _ _ ↦ rfl

private instance isScalarTower_specStalk_pullbackTildeStalk' :
    IsScalarTower A (specStalk p) (pullbackTildeStalk p M) :=
  .to₁₂₄ A (specStalk p) (spfStalk p) (pullbackTildeStalk p M)

/-- The map `(M~)_{i(𝔭)} → (i^* M~)_𝔭` of stalks given by inverse image of sections. -/
private noncomputable def tildeStalkToPullbackTildeStalk :
    tildeStalk p M →ₗ[specStalk p] pullbackTildeStalk p M :=
  TauCeti.SheafOfModules.toPullbackStalk (toRingCatSheafHom (ofSpfToSpec A)) (tildeFormal M) p

/-- The canonical map `M → (i^* M~)_𝔭`. -/
private noncomputable def toPullbackTildeStalk : M →ₗ[A] pullbackTildeStalk p M :=
  (tildeStalkToPullbackTildeStalk p M).restrictScalars A ∘ₗ toTildeStalk p M

/-- The canonical map `M → (i^* M~)_𝔭` takes the germ of the global section given by `m`. -/
private theorem toPullbackTildeStalk_apply (m : M) : toPullbackTildeStalk p M m =
    SheafOfModules.germ ((pullbackTilde A).obj M) (U := ⊤) trivial (toGlobalSections M m) := by
  refine (congrArg (tildeStalkToPullbackTildeStalk p M)
    (tilde.toStalk_apply (R := .of A) M _ m)).trans
      ((TauCeti.SheafOfModules.toPullbackStalk_germ (toRingCatSheafHom (ofSpfToSpec A))
        (tildeFormal M) p ⊤ trivial _).trans ?_)
  rw [toGlobalSections_apply, unitApp_apply]
  -- the germ on the left is taken over the preimage of `⊤` under `i`, which is `⊤` by definition
  exact (SheafOfModules.germ_apply _ _ _).symm

/-- The stalk of `i^* M~` is the base change of the stalk `M_𝔭` of `M~` along the stalk map of `i`,
and `M_𝔭` is the base change of `M` along `A → A_𝔭`. -/
private theorem isBaseChange_toPullbackTildeStalk :
    IsBaseChange (spfStalk p) (toPullbackTildeStalk p M) :=
  (isBaseChange_toTildeStalk p M).comp (TauCeti.SheafOfModules.pullbackStalk_isBaseChange
    (toRingCatSheafHom (ofSpfToSpec A)) (tildeFormal M) p)

/-- **The stalks of `M^Δ`.** The stalk of `i^* M~` at an open prime `𝔭` is `𝒪_{Spf A, 𝔭} ⊗_A M`; the
isomorphism sends `r ⊗ m` to `r` times the germ of the global section given by `m`. -/
noncomputable def stalkEquiv :
    (ofSpf A).presheaf.stalk p ⊗[A] M ≃ₗ[(ofSpf A).presheaf.stalk p]
      (Modules.stalkFunctor (ofSpf A) p).obj ((pullbackTilde A).obj M) :=
  (isBaseChange_toPullbackTildeStalk p M).equiv

/-- The isomorphism `𝒪_{Spf A, 𝔭} ⊗_A M ≃ (i^* M~)_𝔭` sends `r ⊗ m` to `r` times the germ of the
global section given by `m`. -/
@[simp]
theorem stalkEquiv_tmul (r : (ofSpf A).presheaf.stalk p) (m : M) :
    stalkEquiv p M (r ⊗ₜ m) =
      r • SheafOfModules.germ ((pullbackTilde A).obj M) (U := ⊤) trivial
        (toGlobalSections M m) :=
  ((isBaseChange_toPullbackTildeStalk p M).equiv_tmul r m).trans
    (congrArg (r • ·) (toPullbackTildeStalk_apply p M m))

/-- The inverse of `𝒪_{Spf A, 𝔭} ⊗_A M ≃ (i^* M~)_𝔭` sends the germ of the global section given by
`m` to `1 ⊗ m`. -/
@[simp]
theorem stalkEquiv_symm_germ_toGlobalSections (m : M) :
    (stalkEquiv p M).symm (SheafOfModules.germ ((pullbackTilde A).obj M) (U := ⊤) trivial
      (toGlobalSections M m)) = 1 ⊗ₜ m :=
  (LinearEquiv.symm_apply_eq _).mpr ((stalkEquiv_tmul p M 1 m).trans (one_smul _ _)).symm

/-- The isomorphism `𝒪_{Spf A, 𝔭} ⊗_A M ≃ (i^* M~)_𝔭` is natural in `M`. -/
@[simp]
theorem stalkEquiv_naturality {M N : ModuleCat.{u} A} (g : M ⟶ N)
    (t : (ofSpf A).presheaf.stalk p ⊗[A] M) :
    (Modules.stalkFunctor (ofSpf A) p).map ((pullbackTilde A).map g) (stalkEquiv p M t) =
      stalkEquiv p N (g.hom.lTensor _ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul r m =>
    rw [LinearMap.lTensor_tmul, stalkEquiv_tmul, stalkEquiv_tmul, map_smul]
    exact congrArg (r • ·) ((SheafOfModules.stalkFunctor_map_germ _ _ _).trans
      (congrArg (SheafOfModules.germ _ _) (sectionsFunctor_map_toGlobalSections g m)))
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The stalks of `i^* M~` are finite over the local rings of `Spf A` when `M` is finite. -/
instance finite_stalk [Module.Finite A M] : Module.Finite ((ofSpf A).presheaf.stalk p)
    ((Modules.stalkFunctor (ofSpf A) p).obj ((pullbackTilde A).obj M)) :=
  .equiv (stalkEquiv p M)

/-- The annihilator of the stalk of `M^Δ` at an open prime is generated by `Ann M`. -/
@[simp]
theorem annihilator_stalk [IsNoetherianRing A] [Module.Finite A M] :
    Module.annihilator ((ofSpf A).presheaf.stalk p)
        ((Modules.stalkFunctor (ofSpf A) p).obj ((pullbackTilde A).obj M)) =
      (Module.annihilator A M).map (algebraMap A ((ofSpf A).presheaf.stalk p)) := by
  have := flat_stalk_ofSpf p
  exact (stalkEquiv p M).annihilator_eq.symm.trans TauCeti.annihilator_flat_baseChange

/-- If every element of `M` is killed by a power of the ideal of definition, then the canonical map
`(M~)_𝔭 → (i^* M~)_𝔭` of stalks at an open prime `𝔭` is bijective. -/
theorem toPullbackStalk_bijective_of_primaryComponent_eq_top
    (hM : (IsAdicRing.ideal A).primaryComponent M = ⊤) :
    Function.Bijective (TauCeti.SheafOfModules.toPullbackStalk
      (toRingCatSheafHom (ofSpfToSpec A))
      ((Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M)) p) := by
  let φ := toRingCatSheafHom (ofSpfToSpec A)
  let O := (Spf A).presheaf.stalk p
  let : Algebra (specStalk p) O := TauCeti.SheafOfModules.stalkAlgebra φ p
  let J : Ideal (specStalk p) := (IsAdicRing.ideal A).map (algebraMap A (specStalk p))
  let ψ : specStalk p →+* O := ((ofSpfToSpec A).hom.stalkMap p).hom
  have hψ : ψ = algebraMap (specStalk p) O := (algebraMap_specStalk_spfStalk p).symm
  have hJ (n : ℕ) : Function.Bijective
      (Ideal.quotientMap ((J ^ n).map ψ) ψ Ideal.le_comap_map) :=
    quotientMap_stalkMap_ofSpfToSpec_bijective p
      (congrArg (fun g ↦ (IsAdicRing.ideal A).map g ^ n) (algebraMap_specStalk p)).ge
  have hb := tensorProduct_mk_bijective_of_forall_quotientMap_pow_bijective
    (fun n ↦ Ideal.quotientMap_bijective_congr hψ (hJ n))
    ((isBaseChange_toTildeStalk p M).primaryComponent_map_eq_top hM)
  have h : ⇑(TauCeti.SheafOfModules.toPullbackStalk φ (tildeFormal M) p) =
      TauCeti.SheafOfModules.pullbackStalkEquiv φ (tildeFormal M) p ∘
        TensorProduct.mk (specStalk p) O (tildeStalk p M) 1 :=
    funext fun x ↦ TauCeti.SheafOfModules.toPullbackStalk_apply φ (tildeFormal M) p x
  exact (congrArg Function.Bijective h).mpr
    ((TauCeti.SheafOfModules.pullbackStalkEquiv φ (tildeFormal M) p).bijective.comp hb)

/-- For a finite module `M` over a noetherian adic ring with ideal of definition `I`, an element of
the stalk `(M^Δ)_𝔭` is zero if its image in the stalk of `(M ⧸ Iⁿ M)^Δ` is zero for every `n`. -/
theorem eq_zero_of_forall_stalkFunctor_map_eq_zero [IsNoetherianRing A] [Module.Finite A M]
    (t : (Modules.stalkFunctor (ofSpf A) p).obj ((pullbackTilde A).obj M))
    (ht : ∀ n : ℕ, (Modules.stalkFunctor (ofSpf A) p).map ((pullbackTilde A).map
      (ModuleCat.ofHom (IsAdicRing.ideal A ^ n • ⊤ : Submodule A M).mkQ)) t = 0) : t = 0 := by
  let O := (ofSpf A).presheaf.stalk p
  let J := (IsAdicRing.ideal A).map (algebraMap A O)
  -- `I` lies in the open prime `𝔭`, so it generates an ideal inside the maximal ideal of `𝒪_𝔭`
  have hJ : J ≤ Ring.jacobson O := by
    have : IsLocalRing O := isLocalRing_stalk p
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    refine (congrArg (Ideal.map · _) (algebraMap_stalk_ofSpf_eq_comp p)).trans_le ?_
    exact ((Ideal.map_map _ _).symm.trans_le (Ideal.map_mono (map_ideal_le_maximalIdeal p))).trans
      (map_maximalIdeal_localizationToStalk p).le
  have : IsNoetherianRing O := isNoetherianRing_stalk p
  have : IsHausdorff J (O ⊗[A] M) := .of_le_jacobson J _ hJ
  obtain ⟨t, rfl⟩ := (stalkEquiv p M).surjective t
  suffices t = 0 by rw [this, map_zero]
  refine IsHausdorff.haus this t fun n ↦ SModEq.zero.mpr ?_
  rw [← Ideal.map_pow]
  exact (Submodule.lTensor_mkQ_smul_top_eq_zero_iff _ t).mp
    ((LinearEquiv.map_eq_zero_iff _).mp ((stalkEquiv_naturality p _ t).symm.trans (ht n)))

end TauCeti.FormalScheme.Spf.pullbackTilde
