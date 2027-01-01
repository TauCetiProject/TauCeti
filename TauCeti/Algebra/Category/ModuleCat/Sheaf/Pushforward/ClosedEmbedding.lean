/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Annihilator
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Surjective
import Mathlib.Topology.Sheaves.LocallySurjective
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import TauCeti.LinearAlgebra.Finsupp.LinearCombination.Ker
import TauCeti.LinearAlgebra.Span.Pi
import TauCeti.Topology.Sheaves.ClosedEmbedding
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies

/-!
# Direct images of sheaves of modules along closed embeddings

Let `(f, φ) : (Y, 𝒪_Y) → (X, 𝒪_X)` be a morphism of ringed spaces and `M` an `𝒪_Y`-module. There is
a map `(f_* M)_{f(y)} → M_y`, semilinear along `𝒪_{X,f(y)} → 𝒪_{Y,y}`, which is bijective if `f`
induces the topology of `Y`. This file uses it to study direct images when moreover the maps
`𝒪_{X,f(y)} → 𝒪_{Y,y}` are surjective. The main case is that of a closed embedding `f`, so that `Y`
is the closed subspace of `X` defined by the kernel `N` of `𝒪_X → f_* 𝒪_Y`. Closed immersions of
schemes and of formal schemes are of this form.

In the statements the ideal sheaf `N` is any ideal sheaf whose sections over `U` are the sections of
`𝒪_X` killed by `φ`, so that they apply to every description of the kernel.

## Main results

* `TauCeti.SheafOfModules.fullyFaithfulPushforward`: direct image is fully faithful.
* `TauCeti.SheafOfModules.preservesFiniteColimits_pushforward_of_isClosedEmbedding`: direct image
  along a closed embedding is exact.
* `TauCeti.SheafOfModules.ker_stalkMapCommRing_unit_app`: the unit `G ⟶ f_* f^* G` is surjective on
  stalks, with kernel `N_x G_x`.
* `TauCeti.SheafOfModules.stalkPushforwardUnitEquiv`: the stalk of `f_* 𝒪_Y` at any point `x` of `X`
  is `𝒪_{X,x} ⧸ N_x`.
* `TauCeti.SheafOfModules.essImage_pushforward_iff`: the direct images are the `𝒪_X`-modules killed
  by `N`.
* `TauCeti.SheafOfModules.isFinitePresentation_pushforward_of_isClosedEmbedding`: if `N` is of
  finite type, direct image preserves finite presentation.
* `TauCeti.SheafOfModules.isFiniteType_of_stalkIdeal_eq_comap`: if `N` is of finite type, so is the
  preimage in `𝒪_X` of an ideal sheaf of finite type on `Y`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, 5.3.
* [The Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf
open PresheafOfModules (stalkMapCommRing coe_stalkMapCommRing)
open SheafOfModules (pushforward pullbackPushforwardAdjunction toSheaf)

universe u

namespace TauCeti.SheafOfModules

noncomputable section

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))

/-- If `f` induces the topology of `Y` and `𝒪_{X,f(y)} → 𝒪_{Y,y}` is surjective with kernel `I`, the
kernel of the unit `G ⟶ f_* f^* G` on the stalks at `f y` is `I G_{f(y)}`. -/
theorem ker_stalkMapCommRing_unit_app_of_isInducing (hf : Topology.IsInducing f) {y : Y}
    (hy : Function.Surjective (ringStalkMap φ y)) (G : SheafOfModules.{u} (ringCatSheaf 𝒪X)) :
    LinearMap.ker (stalkMapCommRing (S := 𝒪X.obj) (f y)
        ((pullbackPushforwardAdjunction φ).unit.app G).val) =
      RingHom.ker (ringStalkMap φ y).hom • ⊤ := by
  ext m
  refine Iff.trans ?_ (toPullbackStalk_eq_zero_iff φ G y hy m)
  rw [← stalkPushforwardₛₗ_stalkMapCommRing_unit_app, LinearMap.mem_ker,
    map_eq_zero_iff _ (stalkPushforwardₛₗ_bijective φ _ y hf).1]

/-! ### Full faithfulness -/

section Inducing

variable (hf : Topology.IsInducing f) (hφ : ∀ y, Function.Surjective (ringStalkMap φ y))
include hf hφ

/-- If `f` induces the topology of `Y` and the maps `𝒪_{X,f(y)} → 𝒪_{Y,y}` are surjective, the
counit `f^* f_* M ⟶ M` is an isomorphism. -/
theorem isIso_pullbackPushforwardAdjunction_counit_app
    (M : SheafOfModules.{u} (ringCatSheaf 𝒪Y)) :
    IsIso ((pullbackPushforwardAdjunction φ).counit.app M) := by
  refine (SheafOfModules.isIso_iff_forall_bijective_stalkMapCommRing _).mpr fun y ↦ ?_
  have h : Function.Bijective (stalkMapCommRing (S := 𝒪Y.obj) y
      ((pullbackPushforwardAdjunction φ).counit.app M).val ∘ toPullbackStalk φ _ y) :=
    (congrArg Function.Bijective
      (funext (stalkMapCommRing_counit_app_toPullbackStalk φ y M))).mpr
        (stalkPushforwardₛₗ_bijective φ M y hf)
  exact ⟨h.1.of_comp_right (toPullbackStalk_surjective φ _ y (hφ y)), h.2.of_comp⟩

/-- If `f` induces the topology of `Y` and the maps `𝒪_{X,f(y)} → 𝒪_{Y,y}` are surjective, direct
image along `(f, φ)` is fully faithful. -/
def fullyFaithfulPushforward : (pushforward.{u} φ).FullyFaithful :=
  have := isIso_pullbackPushforwardAdjunction_counit_app φ hf hφ
  have : IsIso (pullbackPushforwardAdjunction.{u} φ).counit := NatIso.isIso_of_isIso_app _
  (pullbackPushforwardAdjunction φ).fullyFaithfulROfIsIsoCounit

end Inducing

/-- Direct image of sheaves of modules along a closed embedding is exact: it preserves finite
colimits, and all limits because it is a right adjoint. -/
theorem preservesFiniteColimits_pushforward_of_isClosedEmbedding
    (hf : Topology.IsClosedEmbedding f) : PreservesFiniteColimits (pushforward.{u} φ) :=
  have := TauCeti.Topology.preservesFiniteColimits_pushforward_of_isClosedEmbedding f hf
  -- on underlying sheaves of groups `f_*` is by definition the direct image of sheaves of groups
  have : PreservesFiniteColimits (pushforward.{u} φ ⋙ toSheaf.{u} (ringCatSheaf 𝒪X)) :=
    comp_preservesFiniteColimits (toSheaf.{u} (ringCatSheaf 𝒪Y))
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f)
  have := reflectsFiniteColimits_of_reflectsIsomorphisms (toSheaf.{u} (ringCatSheaf 𝒪X))
  preservesFiniteColimits_of_reflects_of_preserves _ (toSheaf.{u} (ringCatSheaf 𝒪X))

/-! ### The unit and the ideal sheaf of a closed subspace -/

section Kernel

/-- The morphism `𝒪_X ⟶ f_* 𝒪_Y` of presheaves of commutative rings underlying `φ`. -/
private abbrev structureHom : 𝒪X.obj ⟶ (TopCat.Presheaf.pushforward CommRingCat f).obj 𝒪Y.obj :=
  (commRingCatHom φ :)

/-- On sections `structureHom φ` is `φ`. -/
private theorem structureHom_app_apply (U : Opens X) (s : 𝒪X.obj.obj (op U)) :
    (structureHom φ).app (op U) s = φ.hom.app (op U) s :=
  congr($(commRingCatHom_app φ (op U)) s)

variable {φ} {N : (SheafOfModules.unit (ringCatSheaf 𝒪X)).Submodule}
  (hN : ∀ (U : Opens X) (s : 𝒪X.obj.obj (op U)), s ∈ N.sections (op U) ↔ φ.hom.app (op U) s = 0)
  (hf : Topology.IsClosedEmbedding f) (hφ : ∀ y, Function.Surjective (ringStalkMap φ y))
  (G : SheafOfModules.{u} (ringCatSheaf 𝒪X))

include hN in
/-- The kernel hypothesis on `N`, for the underlying morphism of presheaves of commutative rings. -/
private theorem mem_sections_iff_structureHom_app (U : Opens X) (s : 𝒪X.obj.obj (op U)) :
    s ∈ N.sections (op U) ↔ (structureHom φ).app (op U) s = 0 :=
  (hN U s).trans (Eq.congr_left (structureHom_app_apply φ U s)).symm

include hf hφ in
/-- For a closed embedding `f` with surjective maps `𝒪_{X,f(y)} → 𝒪_{Y,y}`, the unit `G ⟶ f_* f^* G`
is surjective on stalks. -/
theorem stalkMapCommRing_unit_app_surjective (x : X) :
    Function.Surjective (stalkMapCommRing (S := 𝒪X.obj) x
      ((pullbackPushforwardAdjunction φ).unit.app G).val) := by
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx
    refine .of_comp_left (f := stalkPushforwardₛₗ φ _ y) ?_
      (stalkPushforwardₛₗ_bijective φ _ y hf.isInducing).1
    exact (congrArg Function.Surjective
      (funext (stalkPushforwardₛₗ_stalkMapCommRing_unit_app φ G y))).mpr
        (toPullbackStalk_surjective φ G y (hφ y))
  · have := subsingleton_stalk_pushforward φ ((SheafOfModules.pullback φ).obj G)
      (hf.isClosed_range.closure_eq.symm ▸ hx)
    exact fun t ↦ ⟨0, this.elim _ _⟩

include hf hφ in
/-- For a closed embedding `f` with surjective maps `𝒪_{X,f(y)} → 𝒪_{Y,y}`, the unit `G ⟶ f_* f^* G`
is an epimorphism. -/
theorem epi_pullbackPushforwardAdjunction_unit_app :
    Epi ((pullbackPushforwardAdjunction φ).unit.app G) := by
  have h := stalkMapCommRing_unit_app_surjective hf hφ G
  simp only [coe_stalkMapCommRing] at h
  exact (SheafOfModules.epi_iff_isLocallySurjective _).mpr
    ((TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr h)

include hN in
/-- If `f` induces the topology of `Y`, the stalk at `f y` of the kernel `N` of `𝒪_X → f_* 𝒪_Y` is
the kernel of `𝒪_{X,f(y)} → 𝒪_{Y,y}`. -/
theorem stalkIdeal_eq_ker_ringStalkMap (hf : Topology.IsInducing f) (y : Y) :
    N.stalkIdeal (f y) = RingHom.ker (ringStalkMap φ y).hom :=
  SheafOfModules.Submodule.stalkIdeal_eq_ker_of_isInducing (structureHom φ)
    (mem_sections_iff_structureHom_app hN) hf _ fun U hy s ↦
      (ringStalkMap_germ φ y U hy s).trans (congrArg _ (structureHom_app_apply φ U s).symm)

include hN hf hφ

/-- For a closed embedding `f` with surjective maps `𝒪_{X,f(y)} → 𝒪_{Y,y}` and kernel `N`, the
kernel of `G ⟶ f_* f^* G` on the stalks at `x` is `N_x G_x`. -/
theorem ker_stalkMapCommRing_unit_app (x : X) :
    LinearMap.ker (stalkMapCommRing (S := 𝒪X.obj) x
        ((pullbackPushforwardAdjunction φ).unit.app G).val) = N.stalkIdeal x • ⊤ := by
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx
    rw [stalkIdeal_eq_ker_ringStalkMap hN hf.isInducing,
      ker_stalkMapCommRing_unit_app_of_isInducing φ hf.isInducing (hφ y)]
  · have hx' : x ∉ closure (Set.range f) := hf.isClosed_range.closure_eq.symm ▸ hx
    have := subsingleton_stalk_pushforward φ ((SheafOfModules.pullback φ).obj G) hx'
    rw [SheafOfModules.Submodule.stalkIdeal_eq_top_of_notMem_closure_range (structureHom φ)
      (mem_sections_iff_structureHom_app hN) hx', Submodule.top_smul]
    exact eq_top_iff.mpr fun m _ ↦ this.elim _ _

/-- For a closed embedding with surjective maps of stalk rings and kernel `N`, the unit
`G ⟶ f_* f^* G` is an isomorphism exactly when `N` kills `G`. -/
theorem isIso_pullbackPushforwardAdjunction_unit_app_iff :
    IsIso ((pullbackPushforwardAdjunction φ).unit.app G) ↔
      N ≤ SheafOfModules.annihilator (R := 𝒪X) G := by
  rw [SheafOfModules.isIso_iff_forall_bijective_stalkMapCommRing,
    SheafOfModules.le_annihilator_iff_forall_stalkIdeal_le]
  refine forall_congr' fun x ↦ ?_
  have h : N.stalkIdeal x ≤ Module.annihilator _ ↑(stalk G.val.presheaf x) ↔
      LinearMap.ker (stalkMapCommRing (S := 𝒪X.obj) x
        ((pullbackPushforwardAdjunction φ).unit.app G).val) = ⊥ := by
    rw [ker_stalkMapCommRing_unit_app hN hf hφ G x, ← Submodule.annihilator_top]
    exact Submodule.le_annihilator_iff
  rw [h, LinearMap.ker_eq_bot]
  exact and_iff_left (stalkMapCommRing_unit_app_surjective hf hφ G x)

variable {G} in
/-- **Direct images from a closed subspace.** For a closed embedding with surjective maps of stalk
rings and kernel `N`, an `𝒪_X`-module is a direct image exactly when `N` kills it. -/
theorem essImage_pushforward_iff :
    (pushforward φ).essImage G ↔ N ≤ SheafOfModules.annihilator (R := 𝒪X) G := by
  have := (fullyFaithfulPushforward φ hf.isInducing hφ).full
  have := (fullyFaithfulPushforward φ hf.isInducing hφ).faithful
  rw [← isIso_pullbackPushforwardAdjunction_unit_app_iff hN hf hφ]
  exact ((pullbackPushforwardAdjunction φ).isIso_unit_app_iff_mem_essImage).symm

variable {G} in
/-- If `I N` kills `G`, then `I` kills the kernel `N G` of `G ⟶ f_* f^* G`. -/
theorem le_annihilator_kernel_unit_app {I : (SheafOfModules.unit (ringCatSheaf 𝒪X)).Submodule}
    (h : I * N ≤ SheafOfModules.annihilator (R := 𝒪X) G) :
    I ≤ SheafOfModules.annihilator (R := 𝒪X)
      (kernel ((pullbackPushforwardAdjunction φ).unit.app G)) := by
  rw [SheafOfModules.le_annihilator_iff_forall_stalkIdeal_le] at h ⊢
  refine fun x a ha ↦ Module.mem_annihilator.mpr fun t ↦ ?_
  let η := (pullbackPushforwardAdjunction φ).unit.app G
  apply (SheafOfModules.mono_iff_forall_injective_stalkMapCommRing (kernel.ι η)).mp inferInstance x
  have ht : stalkMapCommRing (S := 𝒪X.obj) x (kernel.ι η).val t ∈
      N.stalkIdeal x • (⊤ : Submodule ↑(stalk 𝒪X.obj x) ↑(stalk G.val.presheaf x)) :=
    (ker_stalkMapCommRing_unit_app hN hf hφ G x).le
      ((SheafOfModules.exact_stalkMapCommRing_of_exact
        (ShortComplex.exact_kernel η) x).apply_apply_eq_zero t)
  have hx : N.stalkIdeal x * I.stalkIdeal x ≤
      (⊤ : Submodule ↑(stalk 𝒪X.obj x) ↑(stalk G.val.presheaf x)).annihilator := by
    rw [mul_comm, ← SheafOfModules.Submodule.stalkIdeal_mul, Submodule.annihilator_top]
    exact h x
  rw [mul_comm, Submodule.le_annihilator_iff, Submodule.mul_smul] at hx
  rw [map_smul, map_zero]
  exact (Submodule.mem_bot _).mp (hx ▸ Submodule.smul_mem_smul ha ht)

end Kernel

/-! ### The stalks of the direct image of the structure sheaf -/

section StalkUnit

/-- The map `𝒪_{X,x} → (f_* 𝒪_Y)_x` induced on stalks by `φ : 𝒪_X ⟶ f_* 𝒪_Y`, as an
`𝒪_{X,x}`-linear map. -/
def toStalkPushforwardUnit (x : X) :
    ↑(stalk 𝒪X.obj x) →ₗ[↑(stalk 𝒪X.obj x)]
      ↑(stalk ((pushforward φ).obj (SheafOfModules.unit (ringCatSheaf 𝒪Y))).val.presheaf x) :=
  stalkMapCommRing (S := 𝒪X.obj) x (SheafOfModules.unitToPushforwardObjUnit φ).val ∘ₗ
    (PresheafOfModules.unitStalkLinearEquivCommRing x 𝒪X.obj).toLinearMap

/-- On germs, `𝒪_{X,x} → (f_* 𝒪_Y)_x` is given by `φ`. -/
@[simp]
theorem toStalkPushforwardUnit_germ (x : X) (U : Opens X) (hx : x ∈ U) (s : 𝒪X.obj.obj (op U)) :
    toStalkPushforwardUnit φ x (germ 𝒪X.obj U x hx s) =
      germ ((pushforward φ).obj (SheafOfModules.unit (ringCatSheaf 𝒪Y))).val.presheaf U x hx
        (φ.hom.app (op U) s) := by
  rw [← SheafOfModules.unitToPushforwardObjUnit_val_app_apply φ s]
  -- `toStalkPushforwardUnit` is by definition the composite of these two maps
  exact (congrArg _ (PresheafOfModules.unitStalkLinearEquivCommRing_germ x 𝒪X.obj U hx s)).trans
    (PresheafOfModules.stalkMapCommRing_germ (S := 𝒪X.obj) x
      (SheafOfModules.unitToPushforwardObjUnit φ).val U hx s)

/-- The map `𝒪_{X,x} → (f_* 𝒪_Y)_x` is, up to the isomorphism `f^* 𝒪_X ≅ 𝒪_Y`, the unit
`𝒪_X ⟶ f_* f^* 𝒪_X` on stalks. -/
private theorem exists_toStalkPushforwardUnit_eq (x : X) :
    ∃ e : ↑(stalk ((pushforward φ).obj ((SheafOfModules.pullback φ).obj
        (SheafOfModules.unit (ringCatSheaf 𝒪X)))).val.presheaf x) ≃ₗ[↑(stalk 𝒪X.obj x)]
      ↑(stalk ((pushforward φ).obj (SheafOfModules.unit (ringCatSheaf 𝒪Y))).val.presheaf x),
      toStalkPushforwardUnit φ x = e.toLinearMap ∘ₗ stalkMapCommRing (S := 𝒪X.obj) x
        ((pullbackPushforwardAdjunction φ).unit.app _).val ∘ₗ
          (PresheafOfModules.unitStalkLinearEquivCommRing x 𝒪X.obj).toLinearMap := by
  have h : SheafOfModules.unitToPushforwardObjUnit φ =
      (pullbackPushforwardAdjunction φ).unit.app _ ≫
        (pushforward φ).map (pullbackObjUnitIso φ).hom := by
    rw [pullbackObjUnitIso_hom]
    have h' := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_symm_unitToPushforwardObjUnit φ
    rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit] at h'
    exact h'
  refine ⟨((SheafOfModules.stalkFunctor 𝒪X x).mapIso
    ((pushforward φ).mapIso (pullbackObjUnitIso φ))).toLinearEquiv, ?_⟩
  rw [toStalkPushforwardUnit, h, Iso.toLinearMap_toLinearEquiv, Functor.mapIso_hom,
    Functor.mapIso_hom]
  -- by definition `stalkFunctor` maps a morphism to `stalkMapCommRing` of the underlying morphism of
  -- presheaves, and the morphism of presheaves underlying a composite is the composite
  exact congrArg (· ∘ₗ _) (PresheafOfModules.stalkMapCommRing_comp (S := 𝒪X.obj) x _ _)

variable {φ} {N : (SheafOfModules.unit (ringCatSheaf 𝒪X)).Submodule}
  (hN : ∀ (U : Opens X) (s : 𝒪X.obj.obj (op U)), s ∈ N.sections (op U) ↔ φ.hom.app (op U) s = 0)
  (hf : Topology.IsClosedEmbedding f) (hφ : ∀ y, Function.Surjective (ringStalkMap φ y))

include hf hφ in
/-- For a closed embedding `f` with surjective maps `𝒪_{X,f(y)} → 𝒪_{Y,y}`, the map
`𝒪_{X,x} → (f_* 𝒪_Y)_x` is surjective at every point `x` of `X`. -/
theorem toStalkPushforwardUnit_surjective (x : X) :
    Function.Surjective (toStalkPushforwardUnit φ x) := by
  obtain ⟨e, he⟩ := exists_toStalkPushforwardUnit_eq φ x
  rw [he]
  exact e.surjective.comp ((stalkMapCommRing_unit_app_surjective hf hφ _ x).comp
    (LinearEquiv.surjective _))

include hN hf hφ in
/-- For a closed embedding `f` with surjective maps `𝒪_{X,f(y)} → 𝒪_{Y,y}` and kernel `N`, the
kernel of `𝒪_{X,x} → (f_* 𝒪_Y)_x` is `N_x` at every point `x` of `X`. -/
theorem ker_toStalkPushforwardUnit (x : X) :
    LinearMap.ker (toStalkPushforwardUnit φ x) = N.stalkIdeal x := by
  obtain ⟨e, he⟩ := exists_toStalkPushforwardUnit_eq φ x
  rw [he, LinearEquiv.ker_comp]
  -- the unit is a morphism from `𝟭.obj 𝒪_X`, which is `𝒪_X` by definition but not syntactically
  refine (LinearMap.ker_comp _ _).trans ?_
  refine (congrArg _ (ker_stalkMapCommRing_unit_app hN hf hφ (SheafOfModules.unit _) x)).trans ?_
  refine (Submodule.comap_equiv_eq_map_symm _ _).trans ?_
  rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, smul_eq_mul, Ideal.mul_top]

/-- **The stalks of the structure sheaf of a closed subspace.** For a closed embedding `f` with
surjective maps `𝒪_{X,f(y)} → 𝒪_{Y,y}` and kernel `N`, the stalk of `f_* 𝒪_Y` at any point `x` of
`X` is `𝒪_{X,x} ⧸ N_x`. At the points outside `Y` both sides are zero. -/
def stalkPushforwardUnitEquiv (x : X) :
    (↑(stalk 𝒪X.obj x) ⧸ N.stalkIdeal x) ≃ₗ[↑(stalk 𝒪X.obj x)]
      ↑(stalk ((pushforward φ).obj (SheafOfModules.unit (ringCatSheaf 𝒪Y))).val.presheaf x) :=
  (Submodule.quotEquivOfEq _ _ (ker_toStalkPushforwardUnit hN hf hφ x).symm).trans
    ((toStalkPushforwardUnit φ x).quotKerEquivOfSurjective
      (toStalkPushforwardUnit_surjective hf hφ x))

@[simp]
theorem stalkPushforwardUnitEquiv_mk (x : X) (a : ↑(stalk 𝒪X.obj x)) :
    stalkPushforwardUnitEquiv hN hf hφ x (Ideal.Quotient.mk _ a) = toStalkPushforwardUnit φ x a :=
  (rfl)

end StalkUnit

/-! ### Finiteness -/

section Finiteness

variable (hf : Topology.IsClosedEmbedding f) (hφ : ∀ y, Function.Surjective (ringStalkMap φ y))

include hφ in
/-- Finitely many sections of `𝒪_Y` over `f⁻¹ U` are, on germs, near a given point `f z` the images
of sections of `𝒪_X`. -/
private theorem exists_forall_ringStalkMap_germ_eq (hf : Topology.IsInducing f) {U : Opens X}
    {z : Y} (hz : f z ∈ U) {K : Type*} [Finite K]
    (r : K → 𝒪Y.obj.obj (op ((Opens.map f).obj U))) :
    ∃ (V : Opens X) (hVU : V ≤ U) (_ : f z ∈ V) (c : K → 𝒪X.obj.obj (op V)),
      ∀ (w : Y) (hw : f w ∈ V) (k : K), ringStalkMap φ w (germ 𝒪X.obj V (f w) hw (c k)) =
        germ 𝒪Y.obj ((Opens.map f).obj U) w (hVU hw) (r k) := by
  choose c₀ hc₀ using fun k ↦ hφ z (germ 𝒪Y.obj ((Opens.map f).obj U) z hz (r k))
  obtain ⟨V, hVU, hzV, c, hc⟩ := exists_le_germ_eq_family 𝒪X.obj c₀ hz
  obtain ⟨W, _, _, hzW, hW⟩ := exists_forall_germ_eq_family 𝒪Y.obj
    (show z ∈ (Opens.map f).obj V from hzV) hz (fun k ↦ φ.hom.app (op V) (c k)) r fun k ↦ by
      rw [← hc₀ k, ← hc k]
      exact (ringStalkMap_germ φ z V hzV (c k)).symm
  -- the neighbourhood `W` of `z` on which the germs agree is the preimage of some `V'`
  obtain ⟨V', hV', hW'⟩ := hf.isOpen_iff.mp W.isOpen
  refine ⟨V ⊓ ⟨V', hV'⟩, inf_le_left.trans hVU, ⟨hzV, hW'.symm.subset hzW⟩,
    fun k ↦ 𝒪X.obj.map (Opens.infLELeft V ⟨V', hV'⟩).op (c k), fun w hw k ↦ ?_⟩
  rw [germ_res_apply]
  exact (ringStalkMap_germ φ w V hw.1 (c k)).trans (hW w (hW'.subset hw.2) k)

/-- Suppose that the germs at `w` of sections `s i` of `M` over `f⁻¹ U` span `M_w`, and that the
relations between them are spanned by the images of elements `c j` of `𝒪_{X,f(w)}ᴵ`. Then the germs
at `f w` of the `s i`, as sections of `f_* M`, span the stalk of `f_* M`, and the relations between
them are spanned by the `c j` and the vectors with coordinates in the kernel of
`𝒪_{X,f(w)} → 𝒪_{Y,w}`. -/
private theorem span_germ_pushforward_eq_top_and_germRelations_eq (hf : Topology.IsInducing f)
    {w : Y} (hw : Function.Surjective (ringStalkMap φ w)) (M : SheafOfModules.{u} (ringCatSheaf 𝒪Y))
    {U : Opens X} (hwU : f w ∈ U) {I J : Type*} [Fintype I]
    (s : I → ((pushforward φ).obj M).val.obj (op U))
    (hs : Submodule.span ↑(stalk 𝒪Y.obj w)
      (Set.range fun i ↦ germ M.val.presheaf ((Opens.map f).obj U) w hwU (s i)) = ⊤)
    (c : J → I → ↑(stalk 𝒪X.obj (f w)))
    (hc : Submodule.span ↑(stalk 𝒪Y.obj w) (Set.range fun j i ↦ ringStalkMap φ w (c j i)) =
      germRelations (M := M) (U := (Opens.map f).obj U) s w hwU) :
    Submodule.span ↑(stalk 𝒪X.obj (f w))
        (Set.range fun i ↦ germ ((pushforward φ).obj M).val.presheaf U (f w) hwU (s i)) = ⊤ ∧
      germRelations s (f w) hwU = Submodule.span _ (Set.range c) ⊔
        Submodule.pi Set.univ fun _ ↦ RingHom.ker (ringStalkMap φ w).hom := by
  have hσ := stalkPushforwardₛₗ_bijective φ M w hf
  have hs' : stalkPushforwardₛₗ φ M w ∘
      (fun i ↦ germ ((pushforward φ).obj M).val.presheaf U (f w) hwU (s i)) =
      fun i ↦ germ M.val.presheaf ((Opens.map f).obj U) w hwU (s i) :=
    funext fun i ↦ stalkPushforwardₛₗ_germ φ M w U hwU (s i)
  have : RingHomSurjective (ringStalkMap φ w).hom := ⟨hw⟩
  constructor
  · refine Submodule.map_injective_of_injective hσ.1 ?_
    refine (Submodule.map_span (stalkPushforwardₛₗ φ M w) _).trans ?_
    rw [← Set.range_comp, hs']
    exact hs.trans ((Submodule.map_top _).trans (LinearMap.range_eq_top.mpr hσ.2)).symm
  · rw [germRelations_def]
    refine Fintype.ker_linearCombination_eq_sup_of_surjective hw hσ.1 _ _ ?_
    rw [hs']
    exact hc.trans (germRelations_def _ _)

variable {φ} {N : (SheafOfModules.unit (ringCatSheaf 𝒪X)).Submodule}
  (hN : ∀ (U : Opens X) (s : 𝒪X.obj.obj (op U)), s ∈ N.sections (op U) ↔ φ.hom.app (op U) s = 0)

include hN hf hφ in
/-- The statement of `span_germ_pushforward_eq_top_and_germRelations_eq` at every point `y` of `X`,
for a closed embedding: outside the image of `f` the stalk of `f_* M` is zero and that of `N` is the
unit ideal. -/
private theorem span_germ_pushforward_eq_top_and_germRelations_eq_of_closed
    (M : SheafOfModules.{u} (ringCatSheaf 𝒪Y)) {U : Opens X} {y : X} (hy : y ∈ U) {I J : Type*}
    [Fintype I] (s : I → ((pushforward φ).obj M).val.obj (op U))
    (hs : ∀ (w : Y) (hw : f w ∈ U), Submodule.span ↑(stalk 𝒪Y.obj w)
      (Set.range fun i ↦ germ M.val.presheaf ((Opens.map f).obj U) w hw (s i)) = ⊤)
    (c : J → I → ↑(stalk 𝒪X.obj y))
    (hc : ∀ (w : Y) (hw : f w = y), Submodule.span ↑(stalk 𝒪Y.obj w)
        (Set.range fun j i ↦ ringStalkMap φ w (hw ▸ c j i)) =
      germRelations (M := M) (U := (Opens.map f).obj U) s w (show f w ∈ U from hw ▸ hy)) :
    Submodule.span ↑(stalk 𝒪X.obj y)
        (Set.range fun i ↦ germ ((pushforward φ).obj M).val.presheaf U y hy (s i)) = ⊤ ∧
      germRelations s y hy = Submodule.span _ (Set.range c) ⊔
        Submodule.pi Set.univ fun _ ↦ N.stalkIdeal y := by
  by_cases hyf : y ∈ Set.range f
  · obtain ⟨w, rfl⟩ := hyf
    rw [stalkIdeal_eq_ker_ringStalkMap hN hf.isInducing]
    exact span_germ_pushforward_eq_top_and_germRelations_eq φ hf.isInducing (hφ w) M hy s
      (hs w hy) c (hc w rfl)
  · have hy' : y ∉ closure (Set.range f) := hf.isClosed_range.closure_eq.symm ▸ hyf
    have := subsingleton_stalk_pushforward φ M hy'
    refine ⟨Subsingleton.elim _ _, ?_⟩
    rw [SheafOfModules.Submodule.stalkIdeal_eq_top_of_notMem_closure_range (structureHom φ)
      (mem_sections_iff_structureHom_app hN) hy', Submodule.pi_top, sup_top_eq, eq_top_iff]
    exact fun _ _ ↦ mem_germRelations_iff.mpr (Subsingleton.elim _ _)

omit hN in
/-- Suppose that the germs at `y` of sections `t i` of `F` over `V₀` span `F_y`, and that the
relations between them are spanned by the germs of the `c j` and the vectors with coordinates in
`N_y`, where `N_y` is spanned by the germs of the sections in `S`. After restriction to a common
open `V₁ ⊓ V₂`, the `t i` still span, and the `c j` together with the vectors with one nonzero
coordinate in `S` span the relations. -/
private theorem span_germ_map_eq_top_and_span_eq_germRelations
    {F : SheafOfModules.{u} (ringCatSheaf 𝒪X)} {V₀ V₁ V₂ : Opens X} (hV : V₁ ⊓ V₂ ≤ V₀)
    {I J : Type*} [Fintype I] [DecidableEq I] (t : I → F.val.obj (op V₀))
    (c : J × I → 𝒪X.obj.obj (op V₂)) {S : Set (𝒪X.obj.obj (op V₁))} {y : X} (hy : y ∈ V₁ ⊓ V₂)
    (hS : N.stalkIdeal y = Ideal.span (germ 𝒪X.obj V₁ y hy.1 '' S))
    (h : Submodule.span ↑(stalk 𝒪X.obj y)
        (Set.range fun i ↦ germ F.val.presheaf V₀ y (hV hy) (t i)) = ⊤ ∧
      germRelations t y (hV hy) =
        Submodule.span _ (Set.range fun j i ↦ germ 𝒪X.obj V₂ y hy.2 (c (j, i))) ⊔
          Submodule.pi Set.univ fun _ ↦ N.stalkIdeal y) :
    Submodule.span ↑(stalk 𝒪X.obj y) (Set.range fun i ↦
        germ F.val.presheaf (V₁ ⊓ V₂) y hy (F.val.map (homOfLE hV).op (t i))) = ⊤ ∧
      Submodule.span ↑(stalk 𝒪X.obj y) (Set.range fun (k : J ⊕ (S × I)) i ↦
          germ 𝒪X.obj (V₁ ⊓ V₂) y hy (Sum.elim
            (fun j i ↦ 𝒪X.obj.map (Opens.infLERight V₁ V₂).op (c (j, i)))
            (fun p ↦ Pi.single p.2 (𝒪X.obj.map (Opens.infLELeft V₁ V₂).op p.1.val)) k i)) =
        germRelations (fun i ↦ F.val.map (homOfLE hV).op (t i)) y hy := by
  have hN : Submodule.span _ (Set.range fun g : S ↦ germ 𝒪X.obj V₁ y hy.1 g.val) =
      N.stalkIdeal y := hS.symm ▸ congrArg _ (Set.image_eq_range _ _).symm
  have hq : Submodule.span ↑(stalk 𝒪X.obj y) (Set.range (Sum.elim
        (fun j i ↦ germ 𝒪X.obj V₂ y hy.2 (c (j, i)))
        fun p : S × I ↦ Pi.single p.2 (germ 𝒪X.obj V₁ y hy.1 p.1.val))) =
      Submodule.span _ (Set.range fun j i ↦ germ 𝒪X.obj V₂ y hy.2 (c (j, i))) ⊔
        Submodule.pi Set.univ fun _ ↦ N.stalkIdeal y := by
    rw [Set.Sum.elim_range, Submodule.span_union, Submodule.span_range_single_eq_pi
      fun _ (g : S) ↦ germ 𝒪X.obj V₁ y hy.1 g.val, hN]
  have ht : (fun i ↦ germ F.val.presheaf (V₁ ⊓ V₂) y hy (F.val.map (homOfLE hV).op (t i))) =
      fun i ↦ germ F.val.presheaf V₀ y (hV hy) (t i) :=
    funext fun i ↦ germ_res_apply F.val.presheaf (homOfLE hV) y hy (t i)
  have hrel := germRelations_map (homOfLE hV) t hy
  refine ⟨(congrArg (fun v ↦ Submodule.span _ (Set.range v)) ht).trans h.1,
    Eq.trans (congrArg (fun v ↦ Submodule.span _ (Set.range v)) ?_)
      (hq.trans (h.2.symm.trans hrel.symm))⟩
  funext k i
  obtain j | p := k
  · exact germ_res_apply 𝒪X.obj _ y hy _
  · refine (Pi.apply_single (fun _ ↦ germ 𝒪X.obj (V₁ ⊓ V₂) y hy) (fun _ ↦ map_zero _) _ _ _).trans
      (congrFun (congrArg _ (germ_res_apply 𝒪X.obj _ y hy _)) i)

include hN hf hφ in
/-- **Direct image along a closed embedding preserves finite presentation.** Let `f` be a closed
embedding with surjective maps `𝒪_{X,f(y)} → 𝒪_{Y,y}` such that the kernel `N` of `𝒪_X → f_* 𝒪_Y` is
of finite type. If `M` is of finite presentation, so is `f_* M`: near a point of `Y`, generators of
`M` generate `f_* M`, and the relations between them are generated by lifts of those over `𝒪_Y` and
by the generators of `N` in each coordinate. -/
theorem isFinitePresentation_pushforward_of_isClosedEmbedding [N.toSheafOfModules.IsFiniteType]
    (M : SheafOfModules.{u} (ringCatSheaf 𝒪Y)) [hM : M.IsFinitePresentation] :
    ((pushforward φ).obj M).IsFinitePresentation := by
  classical
  refine SheafOfModules.isFinitePresentation_iff_exists_span_eq_germRelations.mpr fun x ↦ ?_
  by_cases hx : x ∈ Set.range f
  swap
  · refine ⟨⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl⟩, hx, PEmpty, PEmpty, inferInstance,
      inferInstance, PEmpty.elim, PEmpty.elim, fun y hy ↦ ⟨?_, Subsingleton.elim _ _⟩⟩
    have := subsingleton_stalk_pushforward φ M
      (show y ∉ closure (Set.range f) from hf.isClosed_range.closure_eq.symm ▸ hy)
    exact Subsingleton.elim _ _
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨U, hzU, I, J, _, _, s, r, h⟩ :=
    SheafOfModules.isFinitePresentation_iff_exists_span_eq_germRelations.mp hM z
  obtain ⟨V₀, hV₀, hU⟩ := hf.isInducing.isOpen_iff.mp U.isOpen
  obtain rfl : (Opens.map f).obj ⟨V₀, hV₀⟩ = U := Opens.ext hU
  obtain ⟨V₁, hzV₁, S, hS, hNS⟩ :=
    SheafOfModules.Submodule.isFiniteType_iff_exists_finite_stalkIdeal_eq_span.mp ‹_› (f z)
  have := hS.to_subtype
  obtain ⟨V₂, hV₂, hzV₂, c, hc⟩ := exists_forall_ringStalkMap_germ_eq φ hφ hf.isInducing hzU
    fun p : J × I ↦ r p.1 p.2
  -- the sections `s i` of `M` over `f⁻¹ V₀` are by definition sections of `f_* M` over `V₀`
  let t : I → ((pushforward φ).obj M).val.obj (op ⟨V₀, hV₀⟩) := s
  refine ⟨V₁ ⊓ V₂, ⟨hzV₁, hzV₂⟩, I, J ⊕ (S × I), inferInstance, inferInstance, _, _,
    fun y hy ↦ span_germ_map_eq_top_and_span_eq_germRelations (F := (pushforward φ).obj M)
      (inf_le_right.trans hV₂) t c hy (hNS y hy.1) ?_⟩
  refine span_germ_pushforward_eq_top_and_germRelations_eq_of_closed hf hφ hN M (hV₂ hy.2) t
    (fun w hw ↦ (h w hw).1) _ fun w hw ↦ ?_
  subst hw
  refine (congrArg (fun v ↦ Submodule.span _ (Set.range v)) ?_).trans (h w (hV₂ hy.2)).2
  exact funext₂ fun j i ↦ hc w hy.2 (j, i)

omit hN in
/-- If the germs of the sections in `S` span `N_y`, then the germs of the restrictions of the
sections in `S` and of the `c t` to a common open `V₁ ⊓ V₂` span the sum of `N_y` and of the ideal
spanned by the germs of the `c t`. -/
private theorem span_germ_union_eq_sup {V₁ V₂ : Opens X} {T : Type*}
    {S : Set (𝒪X.obj.obj (op V₁))} (c : T → 𝒪X.obj.obj (op V₂)) {y : X} (hy : y ∈ V₁ ⊓ V₂)
    (hS : N.stalkIdeal y = Ideal.span (germ 𝒪X.obj V₁ y hy.1 '' S)) :
    Ideal.span (germ 𝒪X.obj (V₁ ⊓ V₂) y hy '' (𝒪X.obj.map (Opens.infLELeft V₁ V₂).op '' S ∪
        Set.range fun t ↦ 𝒪X.obj.map (Opens.infLERight V₁ V₂).op (c t))) =
      N.stalkIdeal y ⊔ Ideal.span (Set.range fun t ↦ germ 𝒪X.obj V₂ y hy.2 (c t)) := by
  rw [Set.image_union, Set.image_image, ← Set.range_comp, Ideal.span_union, hS]
  congr 2
  · exact Set.image_congr fun s _ ↦ germ_res_apply 𝒪X.obj (Opens.infLELeft V₁ V₂) y hy s
  · exact congrArg _ (funext fun t ↦ germ_res_apply 𝒪X.obj (Opens.infLERight V₁ V₂) y hy (c t))

include hN hf hφ in
/-- **Preimages of ideal sheaves of finite type.** Let `f` be a closed embedding with surjective
maps `𝒪_{X,f(y)} → 𝒪_{Y,y}` such that the kernel `N` of `𝒪_X → f_* 𝒪_Y` is of finite type, and let
`K` be an ideal sheaf of finite type on `Y`. Then the preimage `L` of `K` in `𝒪_X` is of finite
type: near a point of `Y`, it is generated by the generators of `N` and lifts of those of `K`. -/
theorem isFiniteType_of_stalkIdeal_eq_comap [N.toSheafOfModules.IsFiniteType]
    {K : (SheafOfModules.unit (ringCatSheaf 𝒪Y)).Submodule} [K.toSheafOfModules.IsFiniteType]
    {L : (SheafOfModules.unit (ringCatSheaf 𝒪X)).Submodule} (hNL : N ≤ L)
    (hL : ∀ y, L.stalkIdeal (f y) = (K.stalkIdeal y).comap (ringStalkMap φ y).hom) :
    L.toSheafOfModules.IsFiniteType := by
  refine SheafOfModules.Submodule.isFiniteType_iff_exists_finite_stalkIdeal_eq_span.mpr fun x ↦ ?_
  have htop {x : X} (hx : x ∉ Set.range f) : L.stalkIdeal x = ⊤ :=
    top_le_iff.mp <| (SheafOfModules.Submodule.stalkIdeal_eq_top_of_notMem_closure_range
      (structureHom φ) (mem_sections_iff_structureHom_app hN)
        (hf.isClosed_range.closure_eq.symm ▸ hx)).ge.trans
        (SheafOfModules.Submodule.stalkIdeal_mono hNL x)
  by_cases hx : x ∈ Set.range f
  swap
  · exact ⟨⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl⟩, hx, {1}, Set.finite_singleton 1,
      fun y hy ↦ by rw [htop hy, Set.image_singleton, map_one, Ideal.span_singleton_one]⟩
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨U, hzU, T, hT, hKT⟩ :=
    SheafOfModules.Submodule.isFiniteType_iff_exists_finite_stalkIdeal_eq_span.mp ‹_› z
  obtain ⟨V₀, hV₀, hU⟩ := hf.isInducing.isOpen_iff.mp U.isOpen
  obtain rfl : (Opens.map f).obj ⟨V₀, hV₀⟩ = U := Opens.ext hU
  obtain ⟨V₁, hzV₁, S, hS, hNS⟩ :=
    SheafOfModules.Submodule.isFiniteType_iff_exists_finite_stalkIdeal_eq_span.mp ‹_› (f z)
  have := hT.to_subtype
  obtain ⟨V₂, hV₂, hzV₂, c, hc⟩ := exists_forall_ringStalkMap_germ_eq φ hφ hf.isInducing hzU
    fun t : T ↦ t.val
  refine ⟨V₁ ⊓ V₂, ⟨hzV₁, hzV₂⟩, 𝒪X.obj.map (Opens.infLELeft V₁ V₂).op '' S ∪
    Set.range fun t ↦ 𝒪X.obj.map (Opens.infLERight V₁ V₂).op (c t),
    (hS.image _).union (Set.finite_range _), fun y hy ↦ ?_⟩
  rw [span_germ_union_eq_sup c hy (hNS y hy.1)]
  by_cases hy' : y ∈ Set.range f
  · obtain ⟨w, rfl⟩ := hy'
    have hc' : (ringStalkMap φ w).hom '' (Set.range fun t ↦ germ 𝒪X.obj V₂ (f w) hy.2 (c t)) =
        germ 𝒪Y.obj _ w (hV₂ hy.2) '' T := by
      rw [← Set.range_comp, Set.image_eq_range]
      exact congrArg _ (funext fun t ↦ hc w hy.2 t)
    rw [hL, hKT w (hV₂ hy.2), ← hc', ← Ideal.map_span,
      Ideal.comap_map_of_surjective' _ (hφ w), stalkIdeal_eq_ker_ringStalkMap hN hf.isInducing,
      sup_comm]
  · rw [htop hy', SheafOfModules.Submodule.stalkIdeal_eq_top_of_notMem_closure_range
      (structureHom φ) (mem_sections_iff_structureHom_app hN)
      (hf.isClosed_range.closure_eq.symm ▸ hy'), top_sup_eq]

end Finiteness

end

end TauCeti.SheafOfModules
