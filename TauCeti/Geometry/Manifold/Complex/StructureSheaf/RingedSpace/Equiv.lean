/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.AlgHom
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.RingedSpace.Basic
import Mathlib.Tactic.TFAE
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GammaSpecAdjunction
import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic

/-!
# Equivalence between holomorphic maps and locally `ℂ`-ringed morphisms

This file characterizes which morphisms between `locallyRingedSpace I X` and
`locallyRingedSpace J Y` (`StructureSheaf.RingedSpace.Defs`, `StructureSheaf.RingedSpace.Basic`)
come from complex analytic maps:
* On arbitrary complex charted spaces `X` and `Y` (no manifold, boundaryless, or finite-dimension
  hypotheses), `c_app_algebraMap_tfae` proves that for any morphism
  `φ : (locallyRingedSpace I X).toPresheafedSpace ⟶ (locallyRingedSpace J Y).toPresheafedSpace`
  the following are equivalent: (1) `(φ.c.app (op U)).hom` preserves `algebraMap ℂ _ c` on every
  open `U`; (2) `(φ.c.app (op ⊤)).hom` preserves `algebraMap ℂ _ c` on global sections;
  (3) `(φ.stalkMap x).hom` preserves `algebraMap ℂ _ c` at every `x : X`; and
  (4) `φ.stalkMap x ≫ evalHom I X x = evalHom J Y (φ.base x)` at every `x : X`.
* Under these conditions, `φ` induces local stalk homomorphisms
  (`isLocalHom_stalkMap_of_c_app_top_algebraMap`), acts by pointwise precomposition
  (`c_app_apply_of_c_app_top_algebraMap`), and is determined by `φ.base`
  (`toPresheafedSpace_hom_ext_of_c_app_top_algebraMap`,
  `locallyRingedSpace_hom_ext_of_c_app_top_algebraMap`). When `φ.base` is globally analytic, `φ`
  agrees with `(locallyRingedSpaceMap φ.base hf).toHom`, i.e., with `locallyRingedSpaceMap` after
  forgetting stalk locality (`locallyRingedSpaceMap_toHom_eq_of_c_app_top_algebraMap`, and
  `locallyRingedSpaceMap_eq_of_c_app_top_algebraMap` for locally ringed-space morphisms); when
  `φ.base` is analytic near `x`, its stalk map agrees with `stalkPullbackAlgHom`
  (`stalkAlgHomOfCAppTopAlgebraMap_eq_stalkPullbackAlgHom`). Complex linearity is essential:
  conjugation along an antiholomorphic map fixes only real constants.
* Via `toSpecComplex I X` to `(Spec (CommRingCat.of (ULift.{0} ℂ))).toLocallyRingedSpace`,
  `comp_toSpecComplex_eq_iff` shows fixing complex constants is equivalent to commuting in
  `Over (Spec (CommRingCat.of (ULift.{0} ℂ))).toLocallyRingedSpace`, without manifold hypotheses,
  inducing `sectionAlgHom` on sections and `stalkAlgHom` on stalks.
* For `Y` modelled over a finite-dimensional space `E'` via `(J, H')`, pulling back extended-chart
  linear coordinate sections expresses `φ.base` on `φ.base ⁻¹' e.source` in every holomorphic chart
  `e ∈ maximalAtlas J ω Y`, finitely indexed basis `b` of `E'`, and `z : E'` as
  `w ↦ (e.extend J).symm (z + ∑ i, tᵢ w • b i)`
  (`OpenPartialHomeomorph.base_eq_symm_sum_of_c_app_top_algebraMap`). When `J` is boundaryless
  and `Y` is a complex manifold, `contMDiff_base_of_c_app_top_algebraMap` proves
  `ContMDiff I J ω φ.base`.
* `holomorphicMapLocalRingedEquivalence` gives the equivalence
  `C^ω⟮I, X; J, Y⟯ ≃ (Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))`, compatible
  with identity, composition, open restriction, and (for `IsHausdorff` source stalks)
  `analyticMapGermEquivStalkAlgHom`.

## References
* H. Grauert and R. Remmert, *Coherent Analytic Sheaves*, Springer, 1984, Chapter 1, §1.
* R. C. Gunning and H. Rossi, *Analytic Functions of Several Complex Variables*, Chapter V, §A.
* O. Forster, *Lectures on Riemann Surfaces*, §§1 and 6.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Filter IsManifold Opposite TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

section CLinearity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℂ E' H'} {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- If the stalk map of a presheafed-space morphism `φ` at `x.val` commutes with evaluation, then
`φ.c.app (op U)` acts at `x` by pointwise precomposition with `φ.base`. -/
theorem c_app_apply_of_stalkMap_evalHom
    (φ : (locallyRingedSpace I X).toPresheafedSpace ⟶
      (locallyRingedSpace J Y).toPresheafedSpace)
    (U : Opens Y) (g : (holomorphicStructureSheaf J Y).obj.obj (op U))
    (x : ↥((Opens.map φ.base).obj U))
    (h : φ.stalkMap x.val ≫ evalHom I X x.val = evalHom J Y (φ.base x.val)) :
    toFun I X (op ((Opens.map φ.base).obj U)) ((φ.c.app (op U)).hom g) x =
      toFun J Y (op U) g ⟨φ.base x.val, x.property⟩ := by
  have hev := congrArg (fun k ↦ k.hom
      (((holomorphicStructureSheaf J Y).presheaf.germ U (φ.base x.val) x.property).hom g)) h
  rw [CommRingCat.hom_comp, RingHom.comp_apply, evalHom_hom_apply, evalHom_hom_apply,
    PresheafedSpace.stalkMap_germ_apply φ U x.val x.property g] at hev
  exact (eval_germ I X _ x.val x.property _).symm.trans
    (hev.trans (eval_germ J Y U (φ.base x.val) x.property g))

/-- Four equivalent formulations of `ℂ`-linearity for a presheafed-space morphism between
holomorphic ringed spaces: preserving constants on all opens, preserving constants on global
sections, preserving constants on all stalks, and commuting with evaluation on all stalks. Neither
locality on stalks nor any manifold hypothesis on `X` or `Y` is required. -/
theorem c_app_algebraMap_tfae
    (φ : (locallyRingedSpace I X).toPresheafedSpace ⟶
      (locallyRingedSpace J Y).toPresheafedSpace) :
    List.TFAE
      [∀ (U : Opens Y) (c : ℂ), (φ.c.app (op U)).hom (algebraMap ℂ _ c) =
          algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.base).obj U))) c,
        ∀ c : ℂ, (φ.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
          algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.base).obj ⊤))) c,
        ∀ (x : X) (c : ℂ), (φ.stalkMap x).hom (algebraMap ℂ _ c) =
          algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.stalk x) c,
        ∀ x : X, φ.stalkMap x ≫ evalHom I X x = evalHom J Y (φ.base x)] := by
  tfae_have 1 → 2 := fun h c ↦ h ⊤ c
  tfae_have 2 → 1 := fun h U c ↦ by
    have hnat := congrArg (fun k : (holomorphicStructureSheaf J Y).presheaf.obj (op ⊤) ⟶
        (holomorphicStructureSheaf I X).presheaf.obj (op ((Opens.map φ.base).obj U)) ↦
      k.hom (algebraMap ℂ _ c)) (φ.c.naturality (homOfLE (le_top : U ≤ ⊤)).op)
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply,
      TopCat.Presheaf.pushforward_obj_map, presheaf_map_algebraMap] at hnat
    exact hnat.trans ((congrArg _ (h c)).trans (presheaf_map_algebraMap _ c))
  tfae_have 1 → 3 := fun h x c ↦ by
    have hxY : φ.base x ∈ (⊤ : Opens Y) := trivial; have hxX : x ∈ (Opens.map φ.base).obj ⊤ := hxY
    rw [← germ_algebraMap J Y ⊤ (φ.base x) hxY c, PresheafedSpace.stalkMap_germ_apply φ ⊤ x hxY,
      h ⊤ c, germ_algebraMap I X ((Opens.map φ.base).obj ⊤) x hxX c]
  tfae_have 3 → 4 := fun h x ↦ CommRingCat.hom_ext <| RingHom.ext fun s ↦ by
    let ψ : (holomorphicStructureSheaf J Y).presheaf.stalk (φ.base x) →ₐ[ℂ]
        (holomorphicStructureSheaf I X).presheaf.stalk x :=
      { __ := (φ.stalkMap x).hom, commutes' := h x }
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
    exact (evalHom_hom_apply x (ψ s)).trans
      ((eval_algHom_apply ψ s).trans (evalHom_hom_apply (φ.base x) s).symm)
  tfae_have 4 → 2 := fun h c ↦ ext fun x ↦
    (c_app_apply_of_stalkMap_evalHom φ ⊤ (algebraMap ℂ _ c) x (h x.val)).trans <|
      (algebraMap_apply (op ⊤) c ⟨φ.base x.val, x.property⟩).trans
        (algebraMap_apply (op ((Opens.map φ.base).obj ⊤)) c x).symm
  tfae_finish

section TopAlgebraMap

variable
  (φ : (locallyRingedSpace I X).toPresheafedSpace ⟶ (locallyRingedSpace J Y).toPresheafedSpace)
  (hφ : ∀ c : ℂ, (φ.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
    algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.base).obj ⊤))) c)
include hφ

/-- Bundle the stalk map of a `ℂ`-linear presheafed-space morphism at `x` as a `ℂ`-algebra
homomorphism `𝒪_{Y, φ.base x} →ₐ[ℂ] 𝒪_{X, x}`. -/
def stalkAlgHomOfCAppTopAlgebraMap (x : X) :
    (holomorphicStructureSheaf J Y).presheaf.stalk (φ.base x) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).presheaf.stalk x where
  __ := (φ.stalkMap x).hom
  commutes' := ((c_app_algebraMap_tfae φ).out 2 3 rfl rfl).1 hφ x

/-- Coercing `stalkAlgHomOfCAppTopAlgebraMap φ hφ x` to a ring homomorphism recovers
`(φ.stalkMap x).hom`. -/
@[simp]
theorem toRingHom_stalkAlgHomOfCAppTopAlgebraMap (x : X) :
    (stalkAlgHomOfCAppTopAlgebraMap φ hφ x :
      (holomorphicStructureSheaf J Y).presheaf.stalk (φ.base x) →+*
        (holomorphicStructureSheaf I X).presheaf.stalk x) = (φ.stalkMap x).hom := (rfl)

/-- `stalkAlgHomOfCAppTopAlgebraMap` acts on germs by `(φ.stalkMap x).hom`. -/
@[simp]
theorem stalkAlgHomOfCAppTopAlgebraMap_apply (x : X)
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (φ.base x)) :
    stalkAlgHomOfCAppTopAlgebraMap φ hφ x s = (φ.stalkMap x).hom s := (rfl)

/-- Every presheafed-space morphism between holomorphic ringed spaces that preserves `ℂ`-constants
on global sections automatically induces local ring homomorphisms on all stalks. -/
theorem isLocalHom_stalkMap_of_c_app_top_algebraMap (x : X) : IsLocalHom (φ.stalkMap x).hom :=
  ⟨fun s hs ↦ isUnit_of_map_unit (stalkAlgHomOfCAppTopAlgebraMap φ hφ x) s hs⟩

/-- **Section pullback formula.** Any `ℂ`-linear morphism of holomorphic presheafed spaces acts on
sections over every open `U : Opens Y` by pointwise precomposition with `φ.base`. -/
theorem c_app_apply_of_c_app_top_algebraMap (U : Opens Y)
    (g : (holomorphicStructureSheaf J Y).obj.obj (op U)) (x : ↥((Opens.map φ.base).obj U)) :
    toFun I X (op ((Opens.map φ.base).obj U)) ((φ.c.app (op U)).hom g) x =
      toFun J Y (op U) g ⟨φ.base x.val, x.property⟩ :=
  c_app_apply_of_stalkMap_evalHom φ U g x (((c_app_algebraMap_tfae φ).out 2 4 rfl rfl).1 hφ x.val)

/-- If the base map of a `ℂ`-linear presheafed-space morphism `φ` is complex analytic, then `φ`
equals `(locallyRingedSpaceMap φ.base hf).toHom` on both points and sections. -/
theorem locallyRingedSpaceMap_toHom_eq_of_c_app_top_algebraMap (hf : ContMDiff I J ω φ.base) :
    (locallyRingedSpaceMap (X := X) (Y := Y) φ.base hf).toHom = φ :=
  toPresheafedSpace_hom_ext rfl fun U g x ↦
    (locallyRingedSpaceMap_c_app_apply (X := X) (Y := Y) φ.base hf U g ⟨x.val, x.property⟩).trans
      (c_app_apply_of_c_app_top_algebraMap φ hφ U g x).symm

/-- If the base map of a `ℂ`-linear presheafed-space morphism `φ` is complex analytic near `x : X`,
then its `ℂ`-algebra stalk map at `x` coincides with `stalkPullbackAlgHom hf`. -/
theorem stalkAlgHomOfCAppTopAlgebraMap_eq_stalkPullbackAlgHom (x : X)
    (hf : ∀ᶠ w in 𝓝 x, ContMDiffAt I J ω φ.base w) :
    stalkAlgHomOfCAppTopAlgebraMap φ hφ x = stalkPullbackAlgHom (X := X) (Y := Y) hf := by
  ext s
  apply toFilterGerm_nhds_injective x
  obtain ⟨U, hxU, g, rfl⟩ := (holomorphicStructureSheaf J Y).presheaf.exists_germ_eq s
  let gExt : Y → ℂ := Function.extend Subtype.val (toFun J Y (op U) g) 0
  have hgExt (z : U) : toFun J Y (op U) g z = gExt z :=
    (Subtype.val_injective.extend_apply _ (0 : Y → ℂ) z).symm
  rw [stalkAlgHomOfCAppTopAlgebraMap_apply, stalkPullbackAlgHom_apply,
    PresheafedSpace.stalkMap_germ_apply φ U x hxU g, toFilterGerm_stalkPullback,
    toFilterGerm_germ le_rfl hxU g gExt hgExt, Germ.coe_compTendsto]
  exact toFilterGerm_germ le_rfl (show x ∈ (Opens.map φ.base).obj U from hxU)
    ((φ.c.app (op U)).hom g) (gExt ∘ φ.base) fun w ↦
    (c_app_apply_of_c_app_top_algebraMap φ hφ U g w).trans (hgExt ⟨φ.base w.val, w.property⟩)

end TopAlgebraMap

/-- **Base-map extensionality for `ℂ`-linear presheafed-space morphisms.** Two morphisms of
holomorphic presheafed spaces whose global section maps fix the complex constants are equal if
their underlying continuous maps are equal. -/
theorem toPresheafedSpace_hom_ext_of_c_app_top_algebraMap
    {α β : (locallyRingedSpace I X).toPresheafedSpace ⟶
      (locallyRingedSpace J Y).toPresheafedSpace} (w : α.base = β.base)
    (hα : ∀ c : ℂ, (α.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map α.base).obj ⊤))) c)
    (hβ : ∀ c : ℂ, (β.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map β.base).obj ⊤))) c) :
    α = β :=
  toPresheafedSpace_hom_ext w fun U g x ↦
    (c_app_apply_of_c_app_top_algebraMap α hα U g
      ⟨x.val, Eq.mpr congr(x.val ∈ (Opens.map $w).obj U) x.property⟩).trans <|
      (congrArg (fun z : U ↦ toFun J Y (op U) g z)
        (Subtype.ext (ConcreteCategory.congr_hom w x.val))).trans
        (c_app_apply_of_c_app_top_algebraMap β hβ U g x).symm

/-- **Base-map extensionality for `ℂ`-linear locally ringed-space morphisms.** Two morphisms of
holomorphic locally ringed spaces whose global section maps fix the complex constants are equal if
their underlying continuous maps are equal. -/
theorem locallyRingedSpace_hom_ext_of_c_app_top_algebraMap
    {α β : locallyRingedSpace I X ⟶ locallyRingedSpace J Y} (w : α.base = β.base)
    (hα : ∀ c : ℂ, (α.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map α.base).obj ⊤))) c)
    (hβ : ∀ c : ℂ, (β.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map β.base).obj ⊤))) c) :
    α = β :=
  LocallyRingedSpace.Hom.ext' (toPresheafedSpace_hom_ext_of_c_app_top_algebraMap w hα hβ)

/-- If the base map of a `ℂ`-linear morphism `φ : locallyRingedSpace I X ⟶ locallyRingedSpace J Y`
is complex analytic, then `φ` equals `locallyRingedSpaceMap φ.base hf` on both points and
sections. -/
theorem locallyRingedSpaceMap_eq_of_c_app_top_algebraMap
    (φ : locallyRingedSpace I X ⟶ locallyRingedSpace J Y)
    (hφ : ∀ c : ℂ, (φ.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.base).obj ⊤))) c)
    (hf : ContMDiff I J ω φ.base) :
    locallyRingedSpaceMap (X := X) (Y := Y) φ.base hf = φ :=
  LocallyRingedSpace.Hom.ext'
    (locallyRingedSpaceMap_toHom_eq_of_c_app_top_algebraMap φ.toHom hφ hf)

variable (I X) in
/-- The identity morphism on `(locallyRingedSpace I X).toPresheafedSpace` preserves complex scalar
sections. -/
theorem id_c_app_algebraMap (U : Opens X) (c : ℂ) :
    (((𝟙 (locallyRingedSpace I X).toPresheafedSpace :
        (locallyRingedSpace I X).toPresheafedSpace ⟶
          (locallyRingedSpace I X).toPresheafedSpace).c.app (op U)).hom (algebraMap ℂ _ c)) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj
        (op ((Opens.map (𝟙 (locallyRingedSpace I X).toPresheafedSpace :
          (locallyRingedSpace I X).toPresheafedSpace ⟶
            (locallyRingedSpace I X).toPresheafedSpace).base).obj U))) c := by
  rw [← LocallyRingedSpace.id_toHom (locallyRingedSpace I X), ← locallyRingedSpaceMap_id I X]
  exact locallyRingedSpaceMap_c_app_algebraMap id contMDiff_id U c

/-- Composition of `ℂ`-linear morphisms of holomorphic presheafed spaces preserves complex scalar
sections. -/
theorem comp_c_app_algebraMap {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
    {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z]
    {φ : (locallyRingedSpace I X).toPresheafedSpace ⟶ (locallyRingedSpace J Y).toPresheafedSpace}
    (hφ : ∀ (U : Opens Y) (c : ℂ), (φ.c.app (op U)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.base).obj U))) c)
    {ψ : (locallyRingedSpace J Y).toPresheafedSpace ⟶ (locallyRingedSpace K Z).toPresheafedSpace}
    (hψ : ∀ (U : Opens Z) (c : ℂ), (ψ.c.app (op U)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf J Y).obj.obj (op ((Opens.map ψ.base).obj U))) c)
    (U : Opens Z) (c : ℂ) :
    ((φ ≫ ψ).c.app (op U)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj
        (op ((Opens.map (φ ≫ ψ).base).obj U))) c :=
  (PresheafedSpace.comp_c_app_apply φ ψ (op U) (algebraMap ℂ _ c)).trans <|
    (congrArg _ (hψ U c)).trans (hφ ((Opens.map ψ.base).obj U) c)

/-- **Constant-section structure morphism to `Spec (ULift ℂ)`.** Maps `locallyRingedSpace I X`
to `(Spec (CommRingCat.of (ULift.{0} ℂ))).toLocallyRingedSpace` via the constant global sections
`ULift.{0} ℂ →+* Γ(X, 𝒪_X)`. -/
def toSpecComplex
    (I : ModelWithCorners ℂ E H) (X : Type) [TopologicalSpace X] [ChartedSpace H X] :
    locallyRingedSpace I X ⟶ (Spec (CommRingCat.of (ULift.{0} ℂ))).toLocallyRingedSpace :=
  (locallyRingedSpace I X).toΓSpec ≫
    Spec.locallyRingedSpaceMap (CommRingCat.ofHom
      ((algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ⊤))).comp
        ULift.ringEquiv.toRingHom))

/-- Pulling back global sections along `toSpecComplex I X` recovers the constant-section
homomorphism from `ULift.{0} ℂ`. -/
theorem toSpecΓ_comp_Γ_map_toSpecComplex :
    toSpecΓ (CommRingCat.of (ULift.{0} ℂ)) ≫
      LocallyRingedSpace.Γ.map (toSpecComplex I X).op =
      CommRingCat.ofHom ((algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ⊤))).comp
        ULift.ringEquiv.toRingHom) :=
  (locallyRingedSpace I X).Γ_map_toΓSpec_comp _

/-- A locally ringed-space morphism `φ : locallyRingedSpace I X ⟶ locallyRingedSpace J Y`
commutes with the constant-section structure maps to `Spec (ULift ℂ)` if and only if its section
maps fix complex constants on every open subset. -/
theorem comp_toSpecComplex_eq_iff (φ : locallyRingedSpace I X ⟶ locallyRingedSpace J Y) :
    φ ≫ toSpecComplex J Y = toSpecComplex I X ↔
      ∀ (U : Opens Y) (c : ℂ), (φ.c.app (op U)).hom (algebraMap ℂ _ c) =
        algebraMap ℂ
          ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.base).obj U))) c := by
  let cX : CommRingCat.of (ULift.{0} ℂ) ⟶
      LocallyRingedSpace.Γ.obj (op (locallyRingedSpace I X)) :=
    CommRingCat.ofHom
      ((algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ⊤))).comp
        ULift.ringEquiv.toRingHom)
  let cY : CommRingCat.of (ULift.{0} ℂ) ⟶
      LocallyRingedSpace.Γ.obj (op (locallyRingedSpace J Y)) :=
    CommRingCat.ofHom
      ((algebraMap ℂ ((holomorphicStructureSheaf J Y).obj.obj (op ⊤))).comp
        ULift.ringEquiv.toRingHom)
  have hsq : φ ≫ toSpecComplex J Y = toSpecComplex I X ↔
      cY ≫ LocallyRingedSpace.Γ.map φ.op = cX := by
    have hadj := (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_left_square_iff
      φ cY.op cX.op (𝟙 (op (CommRingCat.of (ULift.{0} ℂ))))).symm
    rw [Spec.toLocallyRingedSpace.map_id, Category.comp_id, Category.comp_id] at hadj
    change LocallyRingedSpace.Γ.rightOp.map φ ≫ cY.op = cX.op ↔
      φ ≫ toSpecComplex J Y = toSpecComplex I X at hadj
    rw [show LocallyRingedSpace.Γ.rightOp.map φ ≫ cY.op =
      (cY ≫ LocallyRingedSpace.Γ.map φ.op).op from
        (op_comp (f := cY) (g := LocallyRingedSpace.Γ.map φ.op)).symm] at hadj
    exact hadj.symm.trans Quiver.Hom.op_inj.eq_iff
  refine hsq.trans (Iff.trans ?_ ((c_app_algebraMap_tfae φ.toHom).out 2 1 rfl rfl))
  exact ⟨fun h c ↦ congrArg (fun k ↦ k.hom (ULift.up c)) h,
    fun h ↦ CommRingCat.hom_ext <| RingHom.ext fun c ↦ h c.down⟩

/-- Every complex-analytic map induces a morphism over `Spec (ULift ℂ)`. -/
@[reassoc (attr := simp)]
theorem locallyRingedSpaceMap_comp_toSpecComplex (f : X → Y) (hf : ContMDiff I J ω f) :
    locallyRingedSpaceMap f hf ≫ toSpecComplex J Y = toSpecComplex I X :=
  (comp_toSpecComplex_eq_iff _).2 (locallyRingedSpaceMap_c_app_algebraMap f hf)

/-- Promote a presheafed-space morphism preserving `ℂ`-constants on global sections to a morphism
in `Over (Spec (CommRingCat.of (ULift.{0} ℂ))).toLocallyRingedSpace`. -/
def ofPresheafedSpaceHom
    (φ : (locallyRingedSpace I X).toPresheafedSpace ⟶ (locallyRingedSpace J Y).toPresheafedSpace)
    (hφ : ∀ c : ℂ, (φ.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.base).obj ⊤))) c) :
    Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y) :=
  Over.homMk ⟨φ, isLocalHom_stalkMap_of_c_app_top_algebraMap φ hφ⟩
    ((comp_toSpecComplex_eq_iff _).2 (((c_app_algebraMap_tfae φ).out 2 1 rfl rfl).1 hφ))

/-- Forgetting stalk locality on `(ofPresheafedSpaceHom φ hφ).left` recovers `φ`. -/
@[simp] theorem left_toHom_ofPresheafedSpaceHom
    (φ : (locallyRingedSpace I X).toPresheafedSpace ⟶ (locallyRingedSpace J Y).toPresheafedSpace)
    (hφ : ∀ c : ℂ, (φ.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.base).obj ⊤))) c) :
    (ofPresheafedSpaceHom φ hφ).left.toHom = φ := (rfl)

/-- The `ℂ`-algebra homomorphism induced on holomorphic sections over `U : Opens Y` by a morphism
`φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y)`. -/
def sectionAlgHom (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))
    (U : Opens Y) :
    (holomorphicStructureSheaf J Y).obj.obj (op U) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.left.base).obj U)) where
  __ := (φ.left.c.app (op U)).hom
  commutes' := (comp_toSpecComplex_eq_iff φ.left).1 φ.w U

/-- Coercing `sectionAlgHom φ U` to a ring homomorphism recovers `(φ.left.c.app (op U)).hom`. -/
@[simp]
theorem toRingHom_sectionAlgHom
    (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y)) (U : Opens Y) :
    (sectionAlgHom φ U :
      (holomorphicStructureSheaf J Y).obj.obj (op U) →+*
        (holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.left.base).obj U))) =
      (φ.left.c.app (op U)).hom := (rfl)

/-- `sectionAlgHom φ U` acts on sections by `(φ.left.c.app (op U)).hom`. -/
@[simp]
theorem sectionAlgHom_apply (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))
    (U : Opens Y) (s : (holomorphicStructureSheaf J Y).obj.obj (op U)) :
    sectionAlgHom φ U s = (φ.left.c.app (op U)).hom s := (rfl)

/-- Evaluating `sectionAlgHom φ U s` at `x` gives `s` evaluated at `φ.left.base x`. -/
@[simp↓]
theorem toFun_sectionAlgHom (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))
    (U : Opens Y) (s : (holomorphicStructureSheaf J Y).obj.obj (op U))
    (x : ↥((Opens.map φ.left.base).obj U)) :
    toFun I X (op ((Opens.map φ.left.base).obj U)) (sectionAlgHom φ U s) x =
      toFun J Y (op U) s ⟨φ.left.base x.val, x.property⟩ :=
  c_app_apply_of_c_app_top_algebraMap φ.left.toHom
    ((comp_toSpecComplex_eq_iff φ.left).1 φ.w ⊤) U s x

/-- `sectionAlgHom` commutes with `restrictAlgHom` on open subsets. -/
theorem sectionAlgHom_comp_restrictAlgHom
    (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))
    {U V : Opens Y} (h : V ≤ U) :
    (sectionAlgHom φ V).comp (restrictAlgHom J h) =
      (restrictAlgHom I (X := X) ((Opens.map φ.left.base).monotone h)).comp
        (sectionAlgHom φ U) := by
  refine AlgHom.ext fun s ↦ holomorphicStructureSheaf.ext fun x ↦ ?_
  change toFun I X _ (sectionAlgHom φ V (restrictAlgHom J h s)) x =
    (restrictAlgHom I _ (sectionAlgHom φ U s)) x
  rw [toFun_sectionAlgHom, restrictAlgHom_apply, restrictAlgHom_apply, toFun_sectionAlgHom]

/-- `sectionAlgHom` applied to a restricted section agrees with restricting the pulled-back
section. -/
@[simp↓]
theorem sectionAlgHom_restrictAlgHom
    (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))
    {U V : Opens Y} (h : V ≤ U) (s : (holomorphicStructureSheaf J Y).obj.obj (op U)) :
    sectionAlgHom φ V (restrictAlgHom J h s) =
      restrictAlgHom I (X := X) ((Opens.map φ.left.base).monotone h) (sectionAlgHom φ U s) :=
  AlgHom.congr_fun (sectionAlgHom_comp_restrictAlgHom φ h) s

/-- The `ℂ`-algebra section map of `𝟙 (Over.mk (toSpecComplex I X))` is `AlgHom.id`. -/
@[simp]
theorem sectionAlgHom_id (U : Opens X) :
    sectionAlgHom (𝟙 (Over.mk (toSpecComplex I X))) U =
      AlgHom.id ℂ ((holomorphicStructureSheaf I X).obj.obj (op U)) :=
  AlgHom.ext fun s ↦ holomorphicStructureSheaf.ext fun x ↦
    toFun_sectionAlgHom (𝟙 (Over.mk (toSpecComplex I X))) U s x

/-- The `ℂ`-algebra section map of a composite `φ ≫ ψ` is the contravariant composite of the
`ℂ`-algebra section maps of `ψ` and `φ`. -/
@[simp]
theorem sectionAlgHom_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
    {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z]
    (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))
    (ψ : Over.mk (toSpecComplex J Y) ⟶ Over.mk (toSpecComplex K Z))
    (U : Opens Z) :
    sectionAlgHom (φ ≫ ψ) U =
      (sectionAlgHom φ ((Opens.map ψ.left.base).obj U)).comp (sectionAlgHom ψ U) :=
  AlgHom.ext fun s ↦ (sectionAlgHom_apply _ U s).trans <|
    PresheafedSpace.comp_c_app_apply φ.left.toHom ψ.left.toHom (op U) s

/-- On sections over `U`, `sectionAlgHom (Over.homMk (locallyRingedSpaceMap f hf) h) U` acts by
`precomp I X f hf (op U)`. -/
theorem sectionAlgHom_homMk_locallyRingedSpaceMap (f : X → Y) (hf : ContMDiff I J ω f)
    (h : locallyRingedSpaceMap f hf ≫ toSpecComplex J Y = toSpecComplex I X)
    (U : Opens Y) (s : (holomorphicStructureSheaf J Y).obj.obj (op U)) :
    sectionAlgHom (Over.homMk (locallyRingedSpaceMap f hf) h) U s =
      precomp I X f hf (op U) s :=
  holomorphicStructureSheaf.ext fun x ↦
    (toFun_sectionAlgHom (Over.homMk (locallyRingedSpaceMap f hf) h) U s x).trans
      (precomp_apply I X f hf (op U) s x).symm

/-- The `ℂ`-algebra homomorphism induced on holomorphic stalks at `x : X` by a morphism
`φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y)`. -/
def stalkAlgHom (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y)) (x : X) :
    (holomorphicStructureSheaf J Y).presheaf.stalk (φ.left.base x) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).presheaf.stalk x :=
  stalkAlgHomOfCAppTopAlgebraMap φ.left.toHom ((comp_toSpecComplex_eq_iff φ.left).1 φ.w ⊤) x

/-- Coercing `stalkAlgHom φ x` to a ring homomorphism recovers `(φ.left.stalkMap x).hom`. -/
@[simp]
theorem toRingHom_stalkAlgHom (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))
    (x : X) :
    (stalkAlgHom φ x :
      (holomorphicStructureSheaf J Y).presheaf.stalk (φ.left.base x) →+*
        (holomorphicStructureSheaf I X).presheaf.stalk x) = (φ.left.stalkMap x).hom := (rfl)

/-- `stalkAlgHom φ x` acts on germs by `(φ.left.stalkMap x).hom`. -/
theorem stalkAlgHom_apply (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))
    (x : X) (s : (holomorphicStructureSheaf J Y).presheaf.stalk (φ.left.base x)) :
    stalkAlgHom φ x s = (φ.left.stalkMap x).hom s := (rfl)

/-- `stalkAlgHom φ x` sends the germ of a section `s` on `U` to the germ of
`sectionAlgHom φ U s`. -/
@[simp↓]
theorem stalkAlgHom_germ (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))
    (x : X) (U : Opens Y) (hx : φ.left.base x ∈ U)
    (s : (holomorphicStructureSheaf J Y).obj.obj (op U)) :
    stalkAlgHom φ x ((holomorphicStructureSheaf J Y).presheaf.germ U (φ.left.base x) hx s) =
      (holomorphicStructureSheaf I X).presheaf.germ
        ((Opens.map φ.left.base).obj U) x hx (sectionAlgHom φ U s) :=
  LocallyRingedSpace.stalkMap_germ_apply φ.left U x hx s

/-- The `ℂ`-algebra stalk map of `𝟙 (Over.mk (toSpecComplex I X))` is `AlgHom.id`. -/
@[simp]
theorem stalkAlgHom_id (x : X) :
    stalkAlgHom (𝟙 (Over.mk (toSpecComplex I X))) x =
      AlgHom.id ℂ ((holomorphicStructureSheaf I X).presheaf.stalk x) :=
  AlgHom.ext fun s ↦ (stalkAlgHom_apply _ x s).trans <|
    (congrArg (fun k ↦ CommRingCat.Hom.hom k s)
      (LocallyRingedSpace.stalkMap_id (locallyRingedSpace I X) x)).trans
      (CommRingCat.id_apply _ s)

/-- The `ℂ`-algebra stalk map of a composite `φ ≫ ψ` is the contravariant composite of the
`ℂ`-algebra stalk maps of `ψ` and `φ`. -/
@[simp]
theorem stalkAlgHom_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
    {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z]
    (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))
    (ψ : Over.mk (toSpecComplex J Y) ⟶ Over.mk (toSpecComplex K Z)) (x : X) :
    stalkAlgHom (φ ≫ ψ) x = (stalkAlgHom φ x).comp (stalkAlgHom ψ (φ.left.base x)) :=
  AlgHom.ext fun s ↦ (stalkAlgHom_apply _ x s).trans <|
    (congrArg (fun k ↦ CommRingCat.Hom.hom k s)
      (LocallyRingedSpace.stalkMap_comp (f := φ.left) (g := ψ.left) x)).trans
      (CommRingCat.comp_apply _ _ s)

/-- The `ℂ`-algebra stalk map of `Over.homMk (locallyRingedSpaceMap f hf) h` at `x` is
`stalkPullbackAlgHom`. -/
@[simp]
theorem stalkAlgHom_homMk_locallyRingedSpaceMap (f : X → Y) (hf : ContMDiff I J ω f)
    (h : locallyRingedSpaceMap f hf ≫ toSpecComplex J Y = toSpecComplex I X) (x : X) :
    stalkAlgHom (Over.homMk (locallyRingedSpaceMap f hf) h) x =
      stalkPullbackAlgHom (Eventually.of_forall fun _ ↦ hf.contMDiffAt) := by
  apply AlgHom.toRingHom_injective
  change ((locallyRingedSpaceMap f hf).stalkMap x).hom =
    (stalkPullbackAlgHom (a := x) (Eventually.of_forall fun _ ↦ hf.contMDiffAt) :
      (holomorphicStructureSheaf J Y).presheaf.stalk (f x) →+*
        (holomorphicStructureSheaf I X).presheaf.stalk x)
  rw [locallyRingedSpaceMap_stalkMap, toRingHom_stalkPullbackAlgHom, stalkPullback_eq_stalkPrecomp]

end CLinearity

end TauCeti.holomorphicStructureSheaf

namespace OpenPartialHomeomorph

open TauCeti TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
  (e : OpenPartialHomeomorph Y H') (he : e ∈ maximalAtlas J ω Y)

private theorem extend_base_sub_eq_sum_of_c_app_top_algebraMap
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E')
    (φ : (locallyRingedSpace I X).toPresheafedSpace ⟶
      (locallyRingedSpace J Y).toPresheafedSpace)
    (hφ : ∀ c : ℂ, (φ.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.base).obj ⊤))) c)
    (z : E') (w : ↥((Opens.map φ.base).obj ⟨e.source, e.open_source⟩)) :
    ∑ i : ι, toFun I X (op ((Opens.map φ.base).obj ⟨e.source, e.open_source⟩))
        ((φ.c.app (op ⟨e.source, e.open_source⟩)).hom
          (e.holomorphicLinearCoordinateSection he (LinearMap.toContinuousLinearMap (b.coord i)) z))
        w • b i = e.extend J (φ.base w.val) - z :=
  (Finset.sum_congr rfl fun i _ ↦ congrArg (· • b i)
    ((c_app_apply_of_c_app_top_algebraMap φ hφ ⟨e.source, e.open_source⟩ _ w).trans
      (e.holomorphicLinearCoordinateSection_apply he
        (LinearMap.toContinuousLinearMap (b.coord i)) z ⟨φ.base w.val, w.property⟩))).trans
    (b.sum_repr (e.extend J (φ.base w.val) - z))

include he in
/-- **Chart-independent local coordinate recovery.** For a finite-dimensional model space `E'`
over `ℂ`, in *any* holomorphic chart `e` for `(J, H')`, *any* finitely indexed basis `b` of `E'`,
and *any* translation vector `z : E'`, the base map `φ.base` of a `ℂ`-linear morphism is given on
`φ.base ⁻¹' e.source` by `w ↦ (e.extend J).symm (z + ∑ i, tᵢ w • b i)` where `tᵢ` is the
pulled-back extended-chart linear coordinate section centered at `z`. -/
theorem base_eq_symm_sum_of_c_app_top_algebraMap
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E')
    (φ : (locallyRingedSpace I X).toPresheafedSpace ⟶
      (locallyRingedSpace J Y).toPresheafedSpace)
    (hφ : ∀ c : ℂ, (φ.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.base).obj ⊤))) c)
    (z : E') (w : ↥((Opens.map φ.base).obj ⟨e.source, e.open_source⟩)) :
    φ.base w.val = (e.extend J).symm (z +
      ∑ i : ι, toFun I X (op ((Opens.map φ.base).obj ⟨e.source, e.open_source⟩))
        ((φ.c.app (op ⟨e.source, e.open_source⟩)).hom
          (e.holomorphicLinearCoordinateSection he (LinearMap.toContinuousLinearMap (b.coord i)) z))
        w • b i) := by
  rw [extend_base_sub_eq_sum_of_c_app_top_algebraMap e he b φ hφ z w, add_sub_cancel,
    (e.extend J).left_inv (by rw [e.extend_source]; exact w.property)]

end OpenPartialHomeomorph

namespace TauCeti.holomorphicStructureSheaf

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'} [J.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]

section PresheafedRecovery

variable
  (φ : (locallyRingedSpace I X).toPresheafedSpace ⟶ (locallyRingedSpace J Y).toPresheafedSpace)
  (hφ : ∀ c : ℂ, (φ.c.app (op ⊤)).hom (algebraMap ℂ _ c) =
    algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ((Opens.map φ.base).obj ⊤))) c)
include hφ

/-- **Holomorphic recovery of the base map.** For any finite-dimensional boundaryless complex
manifold `Y` and any complex charted space `X`, every `ℂ`-linear morphism of holomorphic
presheafed spaces `(X, 𝒪_X) ⟶ (Y, 𝒪_Y)` has complex-analytic underlying map
`ContMDiff I J ω φ.base`. No manifold, boundaryless, or Hausdorffness assumption on `X` is
needed. -/
theorem contMDiff_base_of_c_app_top_algebraMap : ContMDiff I J ω φ.base := by
  have : IsManifold J ω Y := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  intro x₀
  let y₀ : Y := φ.base x₀; let e := chartAt H' y₀
  have he : e ∈ maximalAtlas J ω Y := IsManifold.chart_mem_maximalAtlas y₀
  let U : Opens Y := ⟨e.source, e.open_source⟩
  have hy₀ : y₀ ∈ U := mem_chart_source H' y₀
  let V : Opens X := (Opens.map φ.base).obj U
  have hx₀ : x₀ ∈ V := hy₀
  rw [← contMDiffAt_subtype_iff (U := V) (x := ⟨x₀, hx₀⟩)]
  let b := Module.finBasis ℂ E'
  let t : Fin (Module.finrank ℂ E') → (holomorphicStructureSheaf I X).obj.obj (op V) := fun i ↦
    (φ.c.app (op U)).hom
      (e.holomorphicLinearCoordinateSection he (LinearMap.toContinuousLinearMap (b.coord i)) 0)
  let G : V → E' := fun w ↦ ∑ i, t i w • b i
  have hG_cm : ContMDiff I 𝓘(ℂ, E') ω G := fun w ↦ ContMDiffAt.sum fun i _ ↦
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (b i)).contDiff
      (n := ω)).contMDiff.contMDiffAt.comp w (contMDiff (t i) w)
  have hGx₀ : G ⟨x₀, hx₀⟩ = extChartAt J y₀ y₀ := by
    dsimp only [G, t, e, y₀]; rw [extChartAt_coe, Function.comp_apply]
    exact (e.extend_base_sub_eq_sum_of_c_app_top_algebraMap he b φ hφ 0 ⟨x₀, hx₀⟩).trans
      (sub_zero _)
  have hx₀_tgt : G ⟨x₀, hx₀⟩ ∈ (extChartAt J y₀).target := hGx₀ ▸ mem_extChartAt_target y₀
  refine (((contMDiffOn_extChartAt_symm (n := ω) y₀).contMDiffAt
    (extChartAt_target_mem_nhds' hx₀_tgt)).comp (⟨x₀, hx₀⟩ : V)
      (hG_cm ⟨x₀, hx₀⟩)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  exact (e.base_eq_symm_sum_of_c_app_top_algebraMap he b φ hφ 0 w).trans
    (congrArg (extChartAt J y₀).symm (zero_add (G w)))

/-- When `𝒪_{X, x}` is maximal-ideal separated (`IsHausdorff`), the inverse
`(analyticMapGermEquivStalkAlgHom x (φ.base x)).symm` applied to
`stalkAlgHomOfCAppTopAlgebraMap φ hφ x` recovers the germ of `φ.base` at `x`. -/
theorem analyticMapGermEquivStalkAlgHom_symm_stalkAlgHomOfCAppTopAlgebraMap (x : X)
    [IsHausdorff (IsLocalRing.maximalIdeal ((holomorphicStructureSheaf I X).presheaf.stalk x))
      ((holomorphicStructureSheaf I X).presheaf.stalk x)] :
    (analyticMapGermEquivStalkAlgHom (I := I) (J := J) x (φ.base x)).symm
        (stalkAlgHomOfCAppTopAlgebraMap φ hφ x) =
      AnalyticMapGerm.mk (X := X) (Y := Y) φ.base
        (Eventually.of_forall fun _ ↦ (contMDiff_base_of_c_app_top_algebraMap φ hφ).contMDiffAt)
        rfl := by
  rw [stalkAlgHomOfCAppTopAlgebraMap_eq_stalkPullbackAlgHom φ hφ x
      (Eventually.of_forall fun _ ↦ (contMDiff_base_of_c_app_top_algebraMap φ hφ).contMDiffAt),
    analyticMapGermEquivStalkAlgHom_symm_stalkPullbackAlgHom]

end PresheafedRecovery

-- Exposed so `(holomorphicMapLocalRingedEquivalence ... f).left.base` and `(.symm φ : X → Y)`
-- reduce definitionally in dependent stalk types.
variable (I X J Y) in
/-- **Equivalence between holomorphic maps and locally ringed morphisms over `Spec (ULift ℂ)`.**
For any complex charted space `(X, I)` and any finite-dimensional boundaryless complex manifold
`(Y, J)`, bundled complex-analytic maps `C^ω⟮I, X; J, Y⟯` correspond bijectively via
`locallyRingedSpaceMap` to morphisms `Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y)`. -/
@[expose]
def holomorphicMapLocalRingedEquivalence :
    C^ω⟮I, X; J, Y⟯ ≃ (Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y)) where
  toFun f := Over.homMk (locallyRingedSpaceMap f f.contMDiff)
    (locallyRingedSpaceMap_comp_toSpecComplex f f.contMDiff)
  invFun φ := ⟨φ.left.base, contMDiff_base_of_c_app_top_algebraMap
    φ.left.toHom ((comp_toSpecComplex_eq_iff φ.left).1 φ.w ⊤)⟩
  left_inv _ := ContMDiffMap.ext fun _ ↦ rfl
  right_inv φ := Over.OverMorphism.ext <| locallyRingedSpaceMap_eq_of_c_app_top_algebraMap φ.left
    ((comp_toSpecComplex_eq_iff φ.left).1 φ.w ⊤) (contMDiff_base_of_c_app_top_algebraMap
      φ.left.toHom ((comp_toSpecComplex_eq_iff φ.left).1 φ.w ⊤))

/-- A morphism `φ : locallyRingedSpace I X ⟶ locallyRingedSpace J Y` into a finite-dimensional
boundaryless complex manifold `Y` is induced by a unique complex-analytic map `f : C^ω⟮I, X; J, Y⟯`
if and only if its section maps fix the complex constants. -/
theorem existsUnique_contMDiffMap_locallyRingedSpaceMap_eq_iff
    (φ : locallyRingedSpace I X ⟶ locallyRingedSpace J Y) :
    (∃! f : C^ω⟮I, X; J, Y⟯, locallyRingedSpaceMap f f.contMDiff = φ) ↔
      ∀ (U : Opens Y) (c : ℂ), (φ.c.app (op U)).hom (algebraMap ℂ _ c) =
        algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj
          (op ((Opens.map φ.base).obj U))) c := by
  refine ⟨fun ⟨f, h, _⟩ U c ↦ h ▸ locallyRingedSpaceMap_c_app_algebraMap f f.contMDiff U c,
    fun hφ ↦ ?_⟩
  obtain ⟨f, hf, huniq⟩ := (holomorphicMapLocalRingedEquivalence I X J Y).bijective.existsUnique
    (Over.homMk φ ((comp_toSpecComplex_eq_iff φ).2 hφ))
  exact ⟨f, congrArg CommaMorphism.left hf, fun g hg ↦ huniq g (Over.OverMorphism.ext hg)⟩

/-- In the forward direction, `holomorphicMapLocalRingedEquivalence` sends `f` to
`Over.homMk (locallyRingedSpaceMap f f.contMDiff) _`. -/
theorem holomorphicMapLocalRingedEquivalence_apply (f : C^ω⟮I, X; J, Y⟯) :
    holomorphicMapLocalRingedEquivalence I X J Y f =
      Over.homMk (locallyRingedSpaceMap f f.contMDiff)
        (locallyRingedSpaceMap_comp_toSpecComplex f f.contMDiff) := (rfl)

/-- In the forward direction, `holomorphicMapLocalRingedEquivalence` sends `⟨f, hf⟩` to
`Over.homMk (locallyRingedSpaceMap f hf) _`. -/
@[simp] theorem holomorphicMapLocalRingedEquivalence_mk (f : X → Y) (hf : ContMDiff I J ω f) :
    holomorphicMapLocalRingedEquivalence I X J Y ⟨f, hf⟩ =
      Over.homMk (locallyRingedSpaceMap f hf)
        (locallyRingedSpaceMap_comp_toSpecComplex f hf) := (rfl)

/-- In the forward direction, the underlying locally ringed-space morphism of
`holomorphicMapLocalRingedEquivalence` is `locallyRingedSpaceMap f f.contMDiff`. -/
@[simp] theorem holomorphicMapLocalRingedEquivalence_apply_left (f : C^ω⟮I, X; J, Y⟯) :
    (holomorphicMapLocalRingedEquivalence I X J Y f).left =
      locallyRingedSpaceMap f f.contMDiff :=
  rfl

/-- The `ℂ`-algebra stalk map of `holomorphicMapLocalRingedEquivalence I X J Y f` at `x` is
`stalkPullbackAlgHom`. -/
@[simp] theorem stalkAlgHom_holomorphicMapLocalRingedEquivalence (f : C^ω⟮I, X; J, Y⟯) (x : X) :
    stalkAlgHom (holomorphicMapLocalRingedEquivalence I X J Y f) x =
      stalkPullbackAlgHom (Eventually.of_forall fun _ ↦ f.contMDiff.contMDiffAt) :=
  stalkAlgHom_homMk_locallyRingedSpaceMap f f.contMDiff
    (locallyRingedSpaceMap_comp_toSpecComplex f f.contMDiff) x

/-- `holomorphicMapLocalRingedEquivalence` sends `ContMDiffMap.id` to
`𝟙 (Over.mk (toSpecComplex I X))`. -/
@[simp] theorem holomorphicMapLocalRingedEquivalence_id [FiniteDimensional ℂ E] [I.Boundaryless]
    [IsManifold I 1 X] :
    holomorphicMapLocalRingedEquivalence I X I X ContMDiffMap.id =
      𝟙 (Over.mk (toSpecComplex I X)) :=
  Over.OverMorphism.ext (locallyRingedSpaceMap_id I X)

/-- `holomorphicMapLocalRingedEquivalence.symm` sends `𝟙 (Over.mk (toSpecComplex I X))` to
`ContMDiffMap.id`. -/
@[simp] theorem holomorphicMapLocalRingedEquivalence_symm_id [FiniteDimensional ℂ E]
    [I.Boundaryless] [IsManifold I 1 X] :
    (holomorphicMapLocalRingedEquivalence I X I X).symm (𝟙 (Over.mk (toSpecComplex I X))) =
      ContMDiffMap.id :=
  (holomorphicMapLocalRingedEquivalence I X I X).symm_apply_eq.2
    (holomorphicMapLocalRingedEquivalence_id (I := I) (X := X)).symm

/-- `holomorphicMapLocalRingedEquivalence.symm` sends
`Over.homMk (locallyRingedSpaceMap f hf) h` to `⟨f, hf⟩`. -/
@[simp] theorem holomorphicMapLocalRingedEquivalence_symm_homMk_locallyRingedSpaceMap
    (f : X → Y) (hf : ContMDiff I J ω f)
    (h : locallyRingedSpaceMap f hf ≫ toSpecComplex J Y = toSpecComplex I X) :
    (holomorphicMapLocalRingedEquivalence I X J Y).symm
        (Over.homMk (locallyRingedSpaceMap f hf) h) = ⟨f, hf⟩ :=
  (holomorphicMapLocalRingedEquivalence I X J Y).symm_apply_eq.2
    (holomorphicMapLocalRingedEquivalence_mk f hf).symm

section SymmAndComp

variable (φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y))

/-- Coercing `(holomorphicMapLocalRingedEquivalence I X J Y).symm φ` to a function gives
`φ.left.base`. -/
@[simp] theorem holomorphicMapLocalRingedEquivalence_symm_apply_coe :
    ((holomorphicMapLocalRingedEquivalence I X J Y).symm φ : X → Y) = φ.left.base := (rfl)

/-- Evaluating `(holomorphicMapLocalRingedEquivalence I X J Y).symm φ` at `x` gives
`φ.left.base x`. -/
@[simp] theorem holomorphicMapLocalRingedEquivalence_symm_apply (x : X) :
    (holomorphicMapLocalRingedEquivalence I X J Y).symm φ x = φ.left.base x := (rfl)

/-- When `𝒪_{X, x}` is maximal-ideal separated (`IsHausdorff`), the inverse germ equivalence
`(analyticMapGermEquivStalkAlgHom x (φ.left.base x)).symm` applied to `stalkAlgHom φ x` recovers
the germ at `x` of `(holomorphicMapLocalRingedEquivalence I X J Y).symm φ`. -/
theorem analyticMapGermEquivStalkAlgHom_symm_stalkAlgHom (x : X)
    [IsHausdorff (IsLocalRing.maximalIdeal ((holomorphicStructureSheaf I X).presheaf.stalk x))
      ((holomorphicStructureSheaf I X).presheaf.stalk x)] :
    (analyticMapGermEquivStalkAlgHom (I := I) (J := J) (X := X) (Y := Y) x (φ.left.base x)).symm
        (stalkAlgHom φ x) =
      AnalyticMapGerm.mk (X := X) (Y := Y) ((holomorphicMapLocalRingedEquivalence I X J Y).symm φ)
        (Eventually.of_forall fun _ ↦
          ((holomorphicMapLocalRingedEquivalence I X J Y).symm φ).contMDiff.contMDiffAt) rfl :=
  analyticMapGermEquivStalkAlgHom_symm_stalkAlgHomOfCAppTopAlgebraMap φ.left.toHom
    ((comp_toSpecComplex_eq_iff φ.left).1 φ.w ⊤) x

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E''] [FiniteDimensional ℂ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''} [K.Boundaryless]
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z] [IsManifold K 1 Z]

/-- `holomorphicMapLocalRingedEquivalence` sends composition of analytic maps to composition over
`Spec (ULift ℂ)`. -/
@[simp] theorem holomorphicMapLocalRingedEquivalence_comp (g : C^ω⟮J, Y; K, Z⟯)
    (f : C^ω⟮I, X; J, Y⟯) :
    holomorphicMapLocalRingedEquivalence I X K Z (g.comp f) =
      holomorphicMapLocalRingedEquivalence I X J Y f ≫
        holomorphicMapLocalRingedEquivalence J Y K Z g :=
  Over.OverMorphism.ext (locallyRingedSpaceMap_comp f.contMDiff g.contMDiff)

/-- `holomorphicMapLocalRingedEquivalence.symm` sends composition over `Spec (ULift ℂ)` to
composition of analytic maps. -/
@[simp] theorem holomorphicMapLocalRingedEquivalence_symm_comp
    (ψ : Over.mk (toSpecComplex J Y) ⟶ Over.mk (toSpecComplex K Z)) :
    (holomorphicMapLocalRingedEquivalence I X K Z).symm (φ ≫ ψ) =
      ((holomorphicMapLocalRingedEquivalence J Y K Z).symm ψ).comp
        ((holomorphicMapLocalRingedEquivalence I X J Y).symm φ) :=
  (holomorphicMapLocalRingedEquivalence I X K Z).injective (by simp)

/-- Restricting a holomorphic map `f : C^ω⟮I, X; J, Y⟯` to an open subset `U : Opens X` corresponds
under `holomorphicMapLocalRingedEquivalence` to precomposing over `Spec (ULift ℂ)` with
`Over.homMk (locallyRingedSpaceMap Subtype.val contMDiff_subtypeVal) _`. -/
@[simp] theorem holomorphicMapLocalRingedEquivalence_restrict (f : C^ω⟮I, X; J, Y⟯)
    (U : Opens X) :
    holomorphicMapLocalRingedEquivalence I U J Y
        (f.comp (⟨Subtype.val, contMDiff_subtypeVal⟩ : C^ω⟮I, U; I, X⟯)) =
      Over.homMk (locallyRingedSpaceMap (I := I) (J := I) (X := U) (Y := X)
          Subtype.val contMDiff_subtypeVal)
          (locallyRingedSpaceMap_comp_toSpecComplex Subtype.val contMDiff_subtypeVal) ≫
        holomorphicMapLocalRingedEquivalence I X J Y f :=
  Over.OverMorphism.ext (locallyRingedSpaceMap_comp contMDiff_subtypeVal f.contMDiff)

/-- Restricting a morphism `φ : Over.mk (toSpecComplex I X) ⟶ Over.mk (toSpecComplex J Y)` to an
open subset `U : Opens X` corresponds under `(holomorphicMapLocalRingedEquivalence _ _ _ _).symm`
to restricting `(holomorphicMapLocalRingedEquivalence I X J Y).symm φ` to `U`. No manifold,
boundaryless, or finite-dimensionality hypotheses on `X` are required. -/
@[simp] theorem holomorphicMapLocalRingedEquivalence_symm_restrict (U : Opens X) :
    (holomorphicMapLocalRingedEquivalence I U J Y).symm
        (Over.homMk (V := Over.mk (toSpecComplex I X))
            (locallyRingedSpaceMap (I := I) (J := I) (X := U) (Y := X)
              Subtype.val contMDiff_subtypeVal)
            (locallyRingedSpaceMap_comp_toSpecComplex Subtype.val contMDiff_subtypeVal) ≫ φ) =
      ((holomorphicMapLocalRingedEquivalence I X J Y).symm φ).comp
        (⟨Subtype.val, contMDiff_subtypeVal⟩ : C^ω⟮I, U; I, X⟯) :=
  (holomorphicMapLocalRingedEquivalence I U J Y).injective (by simp)

/-- Restricting a holomorphic map `f : C^ω⟮I, X; J, Y⟯` to an open subset `U : Opens X` corresponds
on underlying locally ringed-space morphisms to precomposing with the open immersion
`(restrictLocallyRingedSpaceIso I X U).inv ≫ (locallyRingedSpace I X).ofRestrict _`. -/
theorem holomorphicMapLocalRingedEquivalence_restrict_left (f : C^ω⟮I, X; J, Y⟯) (U : Opens X) :
    (holomorphicMapLocalRingedEquivalence I U J Y
      (f.comp (⟨Subtype.val, contMDiff_subtypeVal⟩ : C^ω⟮I, U; I, X⟯))).left =
      (restrictLocallyRingedSpaceIso I X U).inv ≫
        (locallyRingedSpace I X).ofRestrict (Opens.isOpenEmbedding (X := TopCat.of X) U) ≫
        (holomorphicMapLocalRingedEquivalence I X J Y f).left := by
  rw [restrictLocallyRingedSpaceIso_inv_comp_ofRestrict_assoc,
    holomorphicMapLocalRingedEquivalence_restrict, Over.comp_left,
    holomorphicMapLocalRingedEquivalence_apply_left]
  rfl

end SymmAndComp

end Equivalence

end TauCeti.holomorphicStructureSheaf
