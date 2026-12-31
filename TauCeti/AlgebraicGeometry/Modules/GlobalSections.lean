/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Global-functions actions on sheaves of modules

This file constructs the canonical action of the ring of global functions on a sheaf of modules
on a scheme, shows that multiplication by a global unit is an isomorphism, and records how the
action is carried along a morphism of schemes `f : X ⟶ Y`: pushing forward multiplication by
`f^♯ r` is multiplication by `r`, and pulling back multiplication by `r` is multiplication by
`f^♯ r` (`Scheme.Modules.pushforward_map_globalSectionsSmul` and
`Scheme.Modules.pullback_map_globalSectionsSmul`). The elements of a ring acting through global
functions which annihilate the sheaf form an ideal, the kernel of the action
(`Scheme.Modules.mem_ker_globalSectionsAction_comp_iff`). It also records the restriction of this
action to the base ring for a scheme over a commutative ring
(`Scheme.Modules.baseRingToGlobalSections`, and as a `CommRingCat` morphism
`Scheme.Modules.ofHom_baseRingToGlobalSections`), and the morphism
`Scheme.baseRingToStructurePresheaf` from the constant presheaf of the base ring to the structure
presheaf, which on the whole scheme is the base-ring map to global functions
(`AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_app_top`). When that map is bijective, every
morphism to an affine spectrum factors uniquely through the structure morphism
(`AlgebraicGeometry.Scheme.existsUnique_over_comp_specMap_eq`). The sections of the structure
sheaf over the whole scheme are identified base-linearly with global functions by
`Scheme.Modules.structureSheafSectionsBaseLinearEquiv`. In a commuting square over affine bases,
pullback respects the base-ring maps on global functions
(`Scheme.Modules.ofHom_baseRingToGlobalSections_comp_appTop` and
`Scheme.Hom.appTop_baseRingToGlobalSections_of_comp_eq`) and on local functions
(`AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_app_comp_appLE`, with elementwise form
`AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_app_comp_appLE_apply`), and in particular
along a morphism over a fixed base
(`AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_app_comp_appLE_of_isOver`,
`AlgebraicGeometry.Scheme.Modules.app_baseRingToStructurePresheaf`, and
`AlgebraicGeometry.Scheme.Hom.appTop_baseRingToGlobalSections`).
The structure morphism factors through the spectrum of the global functions
(`AlgebraicGeometry.Scheme.toSpecΓ_SpecMap_baseRingToGlobalSections`). If `X` surjects onto
`Spec R`, an element of `R` whose image is invertible on all of `X` is a unit
(`Scheme.Modules.isUnit_of_basicOpen_baseRingToGlobalSections_eq_top`).

For a scheme `X` over `Spec k`, `Scheme.algebraOfOver` makes the sections of the structure
sheaf over each open a `k`-algebra through `Scheme.baseRingToStructurePresheaf`, compatibly with
restriction (`Scheme.presheaf_map_algebraMap`). This `k`-algebra structure is
a definition rather than a global instance: for an affine scheme over `Spec k`, or for `Spec k`
over itself, Mathlib already provides other `k`-algebra structures on (global) sections, which
are only propositionally equal to it.

In a commuting square over `Spec S ⟶ Spec R`,
`Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app` gives the compatible base-ring
actions on coordinate rings; over a fixed base `Spec R`,
`Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE` gives the scalar tower
`R → Γ(Y, V) → Γ(X, U)` for opens `U ≤ f⁻¹ V`. For a cartesian square and an affine open,
`Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen` and
`Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen` identify those rings as the
pushout over the original base rings.
`CategoryTheory.IsPullback.isPushout_baseRingToStructurePresheaf_appLE` identifies the coordinate
ring of the intersection of two inverse images of affine opens in a fibre product.

These constructions are independent of sheaf cohomology. They supply the scalar actions used by
`TauCeti.AlgebraicGeometry.Cohomology.Module.Basic`.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Scheme.Modules Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Multiplication by a global function, as a morphism of sheaves of modules. -/
def globalSectionsSmul
    (M : X.Modules) (r : Γ(X, ⊤)) : M ⟶ M where
  val := PresheafOfModules.homMk
    { app U := (M.smul (X.presheaf.map U.unop.leTop.op r)).asHom
      naturality {U V} i := by
        have hres : X.presheaf.map i (X.presheaf.map U.unop.leTop.op r) =
            X.presheaf.map V.unop.leTop.op r := by
          rw [← X.presheaf.map_comp_apply]
          rfl
        rw [← hres]
        exact (M.map_comp_smul i.unop (X.presheaf.map U.unop.leTop.op r)).symm }
    fun U (s : Γ(X, U.unop)) (m : Γ(M, U.unop)) ↦ by
      let a := X.presheaf.map U.unop.leTop.op r
      -- At U the component passed to `homMk` is `(M.smul a).asHom`. Write its underlying
      -- additive map explicitly so that `smul_apply` matches both evaluations on sections.
      change (M.smul a).asHom.hom (s • m) = s • (M.smul a).asHom.hom m
      rw [smul_apply, smul_apply, smul_comm]

@[simp]
lemma globalSectionsSmul_app
    (M : X.Modules) (r : Γ(X, ⊤)) (U : X.Opens) :
    (globalSectionsSmul M r).app U = (M.smul (X.presheaf.map U.leTop.op r)).asHom :=
  (rfl)

/-- On sections over an open `U`, multiplication by a global function `r` is the scalar action of
the restriction of `r` to `U`. -/
lemma globalSectionsSmul_app_apply (M : X.Modules) (r : Γ(X, ⊤)) (U : X.Opens) (s : Γ(M, U)) :
    (M.globalSectionsSmul r).app U s = X.presheaf.map U.leTop.op r • s := by
  rw [globalSectionsSmul_app, Scheme.Modules.smul_apply]

/-- On global sections, multiplication by a global function `r` is the scalar action of `r`. -/
lemma globalSectionsSmul_app_top_apply (M : X.Modules) (r : Γ(X, ⊤)) (s : Γ(M, ⊤)) :
    (M.globalSectionsSmul r).app ⊤ s = r • s := by
  rw [globalSectionsSmul_app_apply,
    Subsingleton.elim (⊤ : X.Opens).leTop.op (𝟙 _), X.presheaf.map_id, CommRingCat.id_apply]

@[simp]
lemma globalSectionsSmul_zero
    (M : X.Modules) : globalSectionsSmul M 0 = 0 :=
  hom_ext _ _ fun U ↦ by simp

@[simp]
lemma globalSectionsSmul_add
    (M : X.Modules) (r s : Γ(X, ⊤)) :
    globalSectionsSmul M (r + s) = globalSectionsSmul M r + globalSectionsSmul M s :=
  hom_ext _ _ fun U ↦ by ext x; simp

@[simp]
lemma globalSectionsSmul_one
    (M : X.Modules) : globalSectionsSmul M 1 = 𝟙 M :=
  hom_ext _ _ fun U ↦ by simp

@[simp]
lemma globalSectionsSmul_mul
    (M : X.Modules) (r s : Γ(X, ⊤)) :
    globalSectionsSmul M (r * s) = globalSectionsSmul M s ≫ globalSectionsSmul M r :=
  hom_ext _ _ fun U ↦ by ext x; simp

/-- The action of global functions on a sheaf of modules, bundled as a ring homomorphism into
the endomorphism ring of the sheaf. -/
def globalSectionsAction
    (M : X.Modules) : Γ(X, ⊤) →+* End M where
  toFun r := .of (globalSectionsSmul M r)
  map_one' := End.ext (globalSectionsSmul_one M)
  map_mul' r s := End.ext (globalSectionsSmul_mul M r s)
  map_zero' := End.ext (globalSectionsSmul_zero M)
  map_add' r s := End.ext (globalSectionsSmul_add M r s)

@[simp]
lemma globalSectionsAction_apply
    (M : X.Modules) (r : Γ(X, ⊤)) :
    globalSectionsAction M r = End.of (globalSectionsSmul M r) :=
  (rfl)

/-- For a ring homomorphism `ψ : R →+* Γ(X, ⊤)`, an element `r` lies in the kernel of the action of
`R` on `M` through `ψ` exactly when multiplication by `ψ r` is zero on `M`. -/
theorem mem_ker_globalSectionsAction_comp_iff {R : Type*} [Semiring R]
    (M : X.Modules) (ψ : R →+* Γ(X, ⊤)) (r : R) :
    r ∈ RingHom.ker (M.globalSectionsAction.comp ψ) ↔ M.globalSectionsSmul (ψ r) = 0 := by
  rw [RingHom.mem_ker, RingHom.comp_apply, globalSectionsAction_apply]
  exact ⟨fun h ↦ congrArg End.asHom h, fun h ↦ End.ext h⟩

/-- If multiplication by a global function is injective, so is multiplication by each of its
powers. -/
instance mono_globalSectionsSmul_pow (M : X.Modules) (r : Γ(X, ⊤))
    [Mono (M.globalSectionsSmul r)] (n : ℕ) : Mono (M.globalSectionsSmul (r ^ n)) := by
  induction n with
  | zero => simpa using (inferInstance : Mono (𝟙 M))
  | succ n ih =>
    rw [pow_succ, globalSectionsSmul_mul]
    infer_instance

/-- Multiplication by the inverse of a global unit, followed by multiplication by the unit, is
the identity. -/
@[reassoc (attr := simp)]
lemma globalSectionsSmul_units_inv_comp
    (M : X.Modules) (u : Γ(X, ⊤)ˣ) :
    globalSectionsSmul M ↑u⁻¹ ≫ globalSectionsSmul M u = 𝟙 M := by
  rw [← globalSectionsSmul_mul, Units.mul_inv, globalSectionsSmul_one]

/-- Multiplication by a global unit, followed by multiplication by its inverse, is the
identity. -/
@[reassoc (attr := simp)]
lemma globalSectionsSmul_units_comp_inv
    (M : X.Modules) (u : Γ(X, ⊤)ˣ) :
    globalSectionsSmul M u ≫ globalSectionsSmul M ↑u⁻¹ = 𝟙 M := by
  rw [← globalSectionsSmul_mul, Units.inv_mul, globalSectionsSmul_one]

/-- Multiplication by a global unit is an isomorphism. -/
lemma isIso_globalSectionsSmul_of_isUnit
    (M : X.Modules) {r : Γ(X, ⊤)} (hr : IsUnit r) : IsIso (globalSectionsSmul M r) := by
  -- The underlying morphism of `globalSectionsAction M r` is `globalSectionsSmul M r`.
  exact (isUnit_iff_isIso (globalSectionsAction M r)).mp (hr.map (globalSectionsAction M))

/-- Multiplication by a global unit is an isomorphism, with inverse multiplication by the inverse
unit. -/
instance isIso_globalSectionsSmul_units
    (M : X.Modules) (u : Γ(X, ⊤)ˣ) : IsIso (globalSectionsSmul M u) :=
  isIso_globalSectionsSmul_of_isUnit M u.isUnit

/-- Multiplication by a global function is natural in the sheaf of modules. -/
@[reassoc]
lemma globalSectionsSmul_naturality
    (f : M ⟶ N) (r : Γ(X, ⊤)) :
    globalSectionsSmul M r ≫ f = f ≫ globalSectionsSmul N r :=
  hom_ext _ _ fun U ↦ by ext x; simp

section Functoriality

variable {Y : Scheme.{u}} (f : X ⟶ Y)

/-- Pushing forward multiplication by the pullback `f^♯ r` of a global function `r` on `Y` gives
multiplication by `r` on the pushforward. -/
@[simp]
lemma pushforward_map_globalSectionsSmul
    (N : X.Modules) (r : Γ(Y, ⊤)) :
    (pushforward f).map (globalSectionsSmul N (f.appTop r)) =
      globalSectionsSmul ((pushforward f).obj N) r := by
  refine hom_ext _ _ fun U ↦ ?_
  rw [pushforward_map_app, globalSectionsSmul_app, globalSectionsSmul_app]
  ext x
  -- Sections of the pushforward over `U` are definitionally sections over `f ⁻¹ᵁ U`.
  erw [smul_apply, smul_apply, TauCeti.AlgebraicGeometry.pushforward_obj_smul]
  congr 1
  exact (ConcreteCategory.comp_apply _ _ r).symm.trans
    (congrArg (· r) (f.naturality U.leTop.op)).symm

/-- Pulling back multiplication by a global function `r` on `Y` gives multiplication by the
pullback `f^♯ r` of `r` on the pullback. -/
@[simp]
lemma pullback_map_globalSectionsSmul
    (M : Y.Modules) (r : Γ(Y, ⊤)) :
    (pullback f).map (globalSectionsSmul M r) =
      globalSectionsSmul ((pullback f).obj M) (f.appTop r) := by
  -- Both sides are determined by their adjuncts `M ⟶ f_* f^* M`, which agree by naturality of
  -- the unit and of the global-functions action.
  apply ((pullbackPushforwardAdjunction f).homEquiv M
    ((pullback f).obj M)).injective
  simp only [Adjunction.homEquiv_apply, pushforward_map_globalSectionsSmul]
  exact ((pullbackPushforwardAdjunction f).unit.naturality (globalSectionsSmul M r)).symm.trans
    (globalSectionsSmul_naturality ((pullbackPushforwardAdjunction f).unit.app M) r)

end Functoriality

end AlgebraicGeometry.Scheme.Modules

section Base

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

namespace AlgebraicGeometry.Scheme.Modules

/-- The homomorphism from the base ring to global functions on a scheme over that ring. -/
def baseRingToGlobalSections : R →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appTop).hom

/-- The base ring acts through the pullback along the structure morphism: `r` is sent to the
global function obtained by pulling back the function on `Spec R` corresponding to `r`. -/
@[simp]
lemma baseRingToGlobalSections_apply (r : R) :
    baseRingToGlobalSections R X r =
      (X ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r) :=
  (rfl)

/-- As a morphism in `CommRingCat`, `baseRingToGlobalSections` is the inverse of `ΓSpecIso`
followed by pullback of global sections along the structure morphism. -/
lemma ofHom_baseRingToGlobalSections :
    CommRingCat.ofHom (baseRingToGlobalSections R X) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appTop :=
  (rfl)

/-- The structure morphism to an affine base factors through the spectrum of global
functions. -/
theorem _root_.AlgebraicGeometry.Scheme.toSpecΓ_SpecMap_baseRingToGlobalSections
    (X : Scheme.{u}) (R : Type u) [CommRing R] [X.Over (Spec (.of R))] :
    X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (baseRingToGlobalSections R X)) =
      X ↘ Spec (.of R) :=
  Scheme.toSpecΓ_SpecMap_eq_iff.mpr (ofHom_baseRingToGlobalSections R X)

/-- Through `f ≫ Y.toSpecΓ`, a global function `r` on `Y` acts on `X` as `f^* r`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.baseRingToGlobalSections_eq_appTop
    {X Y : Scheme.{u}} (f : X ⟶ Y) (r : Γ(Y, ⊤)) :
    letI : X.Over (Spec (.of Γ(Y, ⊤))) := ⟨f ≫ Y.toSpecΓ⟩
    baseRingToGlobalSections Γ(Y, ⊤) X r = f.appTop r := by
  rw [baseRingToGlobalSections_apply]
  -- The structure morphism of the local `Over` instance is `f ≫ Y.toSpecΓ` by definition.
  change (f ≫ Y.toSpecΓ).appTop ((Scheme.ΓSpecIso _).inv r) = _
  simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ConcreteCategory.comp_apply,
    Iso.inv_hom_id_apply]

/-- If the global functions of a scheme `X` act on `X` through the canonical map to their spectrum,
then the global function by which `z` acts is `z` itself. -/
@[simp high]
lemma _root_.AlgebraicGeometry.Scheme.baseRingToGlobalSections_toSpecΓ
    (X : Scheme.{u}) (z : Γ(X, ⊤)) :
    letI : X.Over (Spec (.of Γ(X, ⊤))) := ⟨X.toSpecΓ⟩
    baseRingToGlobalSections Γ(X, ⊤) X z = z := by
  simpa only [Category.id_comp, Scheme.Hom.id_appTop, CommRingCat.id_apply] using!
    Scheme.Hom.baseRingToGlobalSections_eq_appTop (𝟙 X) z

section Naturality

variable {R X} {S : Type u} [CommRing S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
  {g : Y ⟶ X} {φ : R →+* S}

/-- In a commuting square over `Spec S ⟶ Spec R`, the pullback of global functions
intertwines the two base-ring maps. -/
@[reassoc]
theorem ofHom_baseRingToGlobalSections_comp_appTop
    (h : g ≫ (X ↘ Spec (.of R)) = (Y ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom φ)) :
    CommRingCat.ofHom (baseRingToGlobalSections R X) ≫ g.appTop =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom (baseRingToGlobalSections S Y) := by
  rw [ofHom_baseRingToGlobalSections, ofHom_baseRingToGlobalSections,
    Category.assoc, ← Scheme.Hom.comp_appTop, h, Scheme.Hom.comp_appTop,
    Scheme.ΓSpecIso_inv_naturality_assoc]

/-- If `g` lies over the map induced by `φ`, pullback of global functions along `g` sends
the image of `r` to the image of `φ r` under the corresponding base-ring maps. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.appTop_baseRingToGlobalSections_of_comp_eq
    (h : g ≫ (X ↘ Spec (.of R)) = (Y ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom φ))
    (r : R) :
    g.appTop (baseRingToGlobalSections R X r) = baseRingToGlobalSections S Y (φ r) := by
  rw [← CommRingCat.ofHom_apply (baseRingToGlobalSections R X), ← CommRingCat.comp_apply,
    ofHom_baseRingToGlobalSections_comp_appTop h, CommRingCat.comp_apply,
    CommRingCat.ofHom_apply, CommRingCat.ofHom_apply]

end Naturality

variable {R X} in
/-- A morphism `f : X ⟶ Y` over `Spec R` carries the image of the base ring in the global
functions of `Y` to that in the global functions of `X`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.appTop_baseRingToGlobalSections {Y : Scheme.{u}}
    [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (r : R) :
    f.appTop (baseRingToGlobalSections R Y r) = baseRingToGlobalSections R X r := by
  simpa only [RingHom.id_apply] using
    Scheme.Hom.appTop_baseRingToGlobalSections_of_comp_eq (g := f) (φ := RingHom.id R)
      (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, HomIsOver.comp_over]) r

variable {R X} in
/-- If a scheme `X` surjects onto `Spec R`, an element of `R` whose image in the global functions
is invertible on all of `X` is a unit: every prime of `R` is the image of a point of `X`, where
the image of `r` does not vanish. -/
theorem isUnit_of_basicOpen_baseRingToGlobalSections_eq_top [Surjective (X ↘ Spec (.of R))]
    (r : R) (h : X.basicOpen (baseRingToGlobalSections R X r) = ⊤) : IsUnit r := by
  rw [← PrimeSpectrum.basicOpen_eq_top_iff, eq_top_iff]
  intro p _
  obtain ⟨x, hx⟩ := (X ↘ Spec (.of R)).surjective p
  have hxU : x ∈ X.basicOpen (baseRingToGlobalSections R X r) := by
    rw [h]; trivial
  rw [baseRingToGlobalSections_apply, ← Scheme.Hom.preimage_basicOpen_top,
    Scheme.Hom.mem_preimage, hx, basicOpen_eq_of_affine] at hxU
  exact hxU

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme

/-- The morphism from the constant presheaf of rings `R` to the structure presheaf of a scheme
over `R`: on an open `U` it is the base ring map to global functions followed by restriction
to `U`. -/
def baseRingToStructurePresheaf :
    (Functor.const X.Opensᵒᵖ).obj (CommRingCat.of R) ⟶ X.presheaf where
  app U := CommRingCat.ofHom (Modules.baseRingToGlobalSections R X) ≫
    X.presheaf.map U.unop.leTop.op
  naturality U V i := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
      ← Functor.map_comp]
    rfl

/-- On an open `U`, the base ring maps to sections over `U` through global functions followed by
restriction to `U`. -/
@[simp]
lemma baseRingToStructurePresheaf_app (U : X.Opensᵒᵖ) :
    (X.baseRingToStructurePresheaf R).app U =
      CommRingCat.ofHom (Modules.baseRingToGlobalSections R X) ≫
        X.presheaf.map U.unop.leTop.op :=
  (rfl)

/-- On an open `U`, the base-ring map `R → Γ(X, U)` is the composite of `R ≅ Γ(Spec R, ⊤)` with
the map on functions induced by the structure morphism. -/
lemma baseRingToStructurePresheaf_app_eq_appLE (U : X.Opens) :
    (X.baseRingToStructurePresheaf R).app (op U) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U le_top := by
  ext r
  rw [baseRingToStructurePresheaf_app, CommRingCat.comp_apply, CommRingCat.comp_apply,
    CommRingCat.ofHom_apply, Modules.baseRingToGlobalSections_apply]
  -- Both sides restrict the pullback of `r` from `⊤` to `U`; `appLE ⊤ U` is by definition
  -- `app ⊤` followed by that restriction.
  rfl

/-- On the whole scheme, the base-ring map to sections is `baseRingToGlobalSections`. -/
lemma baseRingToStructurePresheaf_app_top :
    (X.baseRingToStructurePresheaf R).app (op ⊤) =
      CommRingCat.ofHom (Modules.baseRingToGlobalSections R X) := by
  rw [baseRingToStructurePresheaf_app, Subsingleton.elim (unop (op (⊤ : X.Opens))).leTop.op (𝟙 _),
    X.presheaf.map_id]
  exact Category.comp_id _

variable {R X} in
/-- Pullback of sections is compatible with base-ring maps in a commuting square over
affine bases. -/
@[reassoc]
theorem baseRingToStructurePresheaf_app_comp_appLE
    {S : Type u} [CommRing S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {g : Y ⟶ X} {φ : R →+* S}
    (h : g ≫ (X ↘ Spec (.of R)) = (Y ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom φ))
    {W : X.Opens} {W' : Y.Opens} (hW : W' ≤ g ⁻¹ᵁ W) :
    (X.baseRingToStructurePresheaf R).app (op W) ≫ g.appLE W W' hW =
      CommRingCat.ofHom φ ≫ (Y.baseRingToStructurePresheaf S).app (op W') := by
  rw [baseRingToStructurePresheaf_app, baseRingToStructurePresheaf_app, Category.assoc,
    Scheme.Hom.map_appLE, Scheme.Hom.appLE]
  -- Here `g.app ⊤` is `g.appTop` and `g ⁻¹ᵁ ⊤ = ⊤` definitionally, so the two restrictions
  -- to `W'` are the same map.
  exact Modules.ofHom_baseRingToGlobalSections_comp_appTop_assoc h (Y.presheaf.map W'.leTop.op)

variable {R X} in
/-- If `g` lies over the map induced by `φ`, pulling back the section defined by `r` from
`W` to `W'` gives the section defined by `φ r`. -/
theorem baseRingToStructurePresheaf_app_comp_appLE_apply
    {S : Type u} [CommRing S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {g : Y ⟶ X} {φ : R →+* S}
    (h : g ≫ (X ↘ Spec (.of R)) = (Y ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom φ))
    {W : X.Opens} {W' : Y.Opens} (hW : W' ≤ g ⁻¹ᵁ W) (r : R) :
    g.appLE W W' hW ((X.baseRingToStructurePresheaf R).app (op W) r) =
      (Y.baseRingToStructurePresheaf S).app (op W') (φ r) := by
  rw [← CommRingCat.comp_apply, baseRingToStructurePresheaf_app_comp_appLE h hW,
    CommRingCat.comp_apply, CommRingCat.ofHom_apply]

variable {X} in
/-- Pullback of sections along a morphism over `Spec R` is compatible with the base-ring maps. -/
@[reassoc]
theorem baseRingToStructurePresheaf_app_comp_appLE_of_isOver
    {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {V : Y.Opens} {U : X.Opens} (hUV : U ≤ f ⁻¹ᵁ V) :
    (Y.baseRingToStructurePresheaf R).app (op V) ≫ f.appLE V U hUV =
      (X.baseRingToStructurePresheaf R).app (op U) := by
  simpa only [CommRingCat.ofHom_id, Category.id_comp] using
    baseRingToStructurePresheaf_app_comp_appLE (φ := RingHom.id R)
      (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, HomIsOver.comp_over]) hUV

variable {X} in
/-- Pullback along `f` over `Spec R` preserves the local section defined by `r : R`. -/
theorem baseRingToStructurePresheaf_app_comp_appLE_of_isOver_apply
    {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {V : Y.Opens} {U : X.Opens} (hUV : U ≤ f ⁻¹ᵁ V)
    (r : R) :
    f.appLE V U hUV ((Y.baseRingToStructurePresheaf R).app (op V) r) =
      (X.baseRingToStructurePresheaf R).app (op U) r := by
  rw [← CommRingCat.comp_apply, baseRingToStructurePresheaf_app_comp_appLE_of_isOver R f hUV]

variable {R X} in
/-- **Morphisms to `Spec S` from a scheme whose global functions are constants.** If the global
functions on a scheme `X` over `R` are exactly the constants, that is, the map
`R → Γ(X, 𝒪_X)` is bijective, then every morphism `f : X ⟶ Spec S` is uniquely the structure
morphism `X ⟶ Spec R` followed by `Spec` of a ring map `S → R`. -/
theorem existsUnique_over_comp_specMap_eq {S : Type u} [CommRing S]
    (hX : Function.Bijective (Modules.baseRingToGlobalSections R X)) (f : X ⟶ Spec (.of S)) :
    ∃! φ : S →+* R, (X ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom φ) = f := by
  have : IsIso (CommRingCat.ofHom (Modules.baseRingToGlobalSections R X)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hX
  have : IsIso (X ↘ Spec (.of R)).appTop :=
    IsIso.of_isIso_fac_left (Modules.ofHom_baseRingToGlobalSections R X).symm
  let e : (S →+* R) ≃ (X ⟶ Spec (.of S)) :=
    Spec.homEquivRingHom.symm.trans
      (Scheme.Hom.precompEquivOfIsIsoAppTop (X ↘ Spec (.of R)) (Spec (.of S)))
  -- On commutative rings, `ConcreteCategory.homEquiv.symm` is `CommRingCat.ofHom` by definition.
  simpa only [e, Equiv.trans_apply, Spec.homEquivRingHom_symm_apply,
    Scheme.Hom.precompEquivOfIsIsoAppTop_apply] using! e.bijective.existsUnique f

variable {R} in
/-- Compatible structure morphisms make the actions of the two base rings on sections
into a scalar tower. -/
theorem baseRingToStructurePresheaf_app_algebraMap
    {S : Type u} [CommRing S] [Algebra R S] [X.Over (Spec (.of S))]
    (h : (X ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      (X ↘ Spec (.of R))) (U : X.Opens) (r : R) :
    (X.baseRingToStructurePresheaf S).app (op U) (algebraMap R S r) =
      (X.baseRingToStructurePresheaf R).app (op U) r := by
  simpa only [Scheme.Hom.appLE_eq_id_of_eq_id rfl U le_rfl, ConcreteCategory.id_apply] using
    (baseRingToStructurePresheaf_app_comp_appLE_apply (g := 𝟙 X) (φ := algebraMap R S)
      (by rw [Category.id_comp, h]) (W := U) (W' := U) le_rfl r).symm

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

section SectionsAlgebra

variable {R X}
variable (X : Scheme.{u}) (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- The `k`-algebra structure on the sections of a scheme `X` over `Spec k`, through the base
ring map `X.baseRingToStructurePresheaf k`. -/
@[expose, instance_reducible]
def algebraOfOver (U : X.Opens) : Algebra k Γ(X, U) :=
  ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra

attribute [local instance] algebraOfOver

variable {X k}

theorem algebraMap_eq_baseRingToStructurePresheaf_app (U : X.Opens) :
    algebraMap k Γ(X, U) = ((X.baseRingToStructurePresheaf k).app (op U)).hom :=
  (rfl)

/-- Restriction of sections is `k`-linear. -/
@[simp]
theorem presheaf_map_algebraMap {U V : X.Opens} (i : V ⟶ U) (c : k) :
    X.presheaf.map i.op (algebraMap k Γ(X, U) c) = algebraMap k Γ(X, V) c :=
  (ConcreteCategory.congr_hom ((X.baseRingToStructurePresheaf k).naturality i.op) c).symm

/-- The section isomorphism of an open immersion over the base ring preserves scalars. -/
@[simp]
theorem Hom.appIso_hom_algebraMap {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (f : X ⟶ Y) [IsOpenImmersion f] [f.IsOver (Spec (.of k))]
    (U : X.Opens) (c : k) :
    (f.appIso U).hom (algebraMap k Γ(Y, f ''ᵁ U) c) = algebraMap k Γ(X, U) c := by
  rw [Hom.appIso_hom', algebraMap_eq_baseRingToStructurePresheaf_app,
    algebraMap_eq_baseRingToStructurePresheaf_app]
  exact baseRingToStructurePresheaf_app_comp_appLE_of_isOver_apply k f (f.preimage_image_eq U).ge c

/-- The inverse of the section isomorphism of an open immersion over the base ring preserves
scalars. -/
@[simp]
theorem Hom.appIso_inv_algebraMap {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (f : X ⟶ Y) [IsOpenImmersion f] [f.IsOver (Spec (.of k))]
    (U : X.Opens) (c : k) :
    (f.appIso U).inv (algebraMap k Γ(X, U) c) = algebraMap k Γ(Y, f ''ᵁ U) c := by
  rw [← Hom.appIso_hom_algebraMap f U c, Iso.hom_inv_id_apply]

end SectionsAlgebra

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Modules

variable {X} in
/-- Pullback of local functions along a morphism over `Spec R` preserves the image of the
base ring. -/
lemma app_baseRingToStructurePresheaf {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (U : Y.Opens) (r : R) :
    f.app U ((Y.baseRingToStructurePresheaf R).app (op U) r) =
      (X.baseRingToStructurePresheaf R).app (op (f ⁻¹ᵁ U)) r := by
  simpa only [Scheme.Hom.appLE_eq_app] using
    Scheme.baseRingToStructurePresheaf_app_comp_appLE_of_isOver_apply R f (V := U) le_rfl r

/-- Global sections of a sheaf of modules on a scheme over a commutative ring form a module over
the base ring. The priority is below the default so that the canonical action of
`Γ(X, ⊤)` is still the one found when the base ring is the ring of global functions itself. -/
instance (priority := 900) globalSectionsBaseModule
    (M : X.Modules) : Module R Γ(M, ⊤) :=
  Module.compHom Γ(M, ⊤) (baseRingToGlobalSections R X)

/-- The global sections of the structure sheaf as a module are its ring of global functions, as
modules over the base ring. -/
def structureSheafSectionsBaseLinearEquiv :
    let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
    letI : Module R Γ(M, ⊤) := Module.compHom _ (baseRingToGlobalSections R X)
    letI : Algebra R Γ(X, ⊤) := X.algebraOfOver R ⊤
    Γ(M, ⊤) ≃ₗ[R] Γ(X, ⊤) := by
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  letI : Module R Γ(M, ⊤) := Module.compHom _ (baseRingToGlobalSections R X)
  letI : Algebra R Γ(X, ⊤) := X.algebraOfOver R ⊤
  exact
    { toFun s := s
      invFun s := s
      map_add' _ _ := rfl
      map_smul' r s := by
        rw [RingHom.id_apply]
        -- Both actions are multiplication in `Γ(X, ⊤)`: on `Γ(M, ⊤)` by the image of `r` under
        -- `baseRingToGlobalSections` (from `Module.compHom`), on `Γ(X, ⊤)` by its image under
        -- `baseRingToStructurePresheaf` (from `RingHom.toAlgebra`). Unfolding both actions
        -- reduces the goal to `baseRingToStructurePresheaf_app_top`.
        change baseRingToGlobalSections R X r * (show Γ(X, ⊤) from s) =
          (X.baseRingToStructurePresheaf R).app (op ⊤) r * (show Γ(X, ⊤) from s)
        exact (congrArg (· * (show Γ(X, ⊤) from s))
          (ConcreteCategory.congr_hom (Scheme.baseRingToStructurePresheaf_app_top R X) r)).symm
      left_inv _ := rfl
      right_inv _ := rfl }

@[simp]
lemma structureSheafSectionsBaseLinearEquiv_apply :
    let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
    letI : Module R Γ(M, ⊤) := Module.compHom _ (baseRingToGlobalSections R X)
    letI : Algebra R Γ(X, ⊤) := X.algebraOfOver R ⊤
    ∀ s : Γ(M, ⊤), structureSheafSectionsBaseLinearEquiv R X s = s := by
  intros
  rfl

@[simp]
lemma structureSheafSectionsBaseLinearEquiv_symm_apply :
    let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
    letI : Module R Γ(M, ⊤) := Module.compHom _ (baseRingToGlobalSections R X)
    letI : Algebra R Γ(X, ⊤) := X.algebraOfOver R ⊤
    ∀ s : Γ(X, ⊤), (structureSheafSectionsBaseLinearEquiv R X).symm s = s := by
  intros
  rfl

@[simp]
lemma base_smul_globalSections
    (M : X.Modules) (r : R) (x : Γ(M, ⊤)) :
    r • x = baseRingToGlobalSections R X r • x :=
  rfl

/-- The base ring acts on global sections through the structure presheaf at the top open. -/
lemma base_smul_globalSections_eq_baseRingToStructurePresheaf_smul
    (M : X.Modules) (r : R) (x : Γ(M, ⊤)) :
    r • x = (X.baseRingToStructurePresheaf R).app (op ⊤) r • x := by
  rw [Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.ofHom_apply,
    base_smul_globalSections]

end AlgebraicGeometry.Scheme.Modules

end Base

namespace AlgebraicGeometry.Scheme.Modules

section BaseScalars

/-- In a commuting square over `Spec S ⟶ Spec R`, the action of `R` on sections over
`g ⁻¹ᵁ U` through `g.app U` is compatible with the action of `S` from the structure morphism.
This supplies the scalar tower for comparing base-ring actions on these coordinate rings. -/
lemma isScalarTower_baseRingToStructurePresheaf_app
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    (g : Y ⟶ X) (U : X.Opens)
    (C : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U
    letI : Algebra S Γ(Y, g ⁻¹ᵁ U) := Y.algebraOfOver S (g ⁻¹ᵁ U)
    letI : Algebra R Γ(Y, g ⁻¹ᵁ U) :=
      ((g.app U).hom.comp (algebraMap R Γ(X, U))).toAlgebra
    IsScalarTower R S Γ(Y, g ⁻¹ᵁ U) := by
  let : Algebra R Γ(X, U) := X.algebraOfOver R U
  let : Algebra S Γ(Y, g ⁻¹ᵁ U) := Y.algebraOfOver S (g ⁻¹ᵁ U)
  let : Algebra R Γ(Y, g ⁻¹ᵁ U) :=
    ((g.app U).hom.comp (algebraMap R Γ(X, U))).toAlgebra
  refine IsScalarTower.of_algebraMap_eq' ?_
  simpa only [RingHom.algebraMap_toAlgebra, Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
    Scheme.Hom.appLE_eq_app, CommRingCat.hom_comp, CommRingCat.hom_ofHom] using
    congrArg CommRingCat.Hom.hom
      (Scheme.baseRingToStructurePresheaf_app_comp_appLE C.w (W := U) le_rfl)

/-- For a morphism `f : X ⟶ Y` over `Spec R` and opens `V` of `Y` and `U ≤ f⁻¹ V` of `X`,
`f.appLE V U hUV` makes `R → Γ(Y, V) → Γ(X, U)` a scalar tower. -/
lemma isScalarTower_baseRingToStructurePresheaf_appLE (R : Type u) [CommRing R]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    (V : Y.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) :
    letI : Algebra R Γ(Y, V) := Y.algebraOfOver R V
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U
    letI : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
    IsScalarTower R Γ(Y, V) Γ(X, U) := by
  let : Algebra R Γ(Y, V) := Y.algebraOfOver R V
  let : Algebra R Γ(X, U) := X.algebraOfOver R U
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  refine IsScalarTower.of_algebraMap_eq' ?_
  simpa only [RingHom.algebraMap_toAlgebra, Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
    CommRingCat.hom_comp] using
    congrArg CommRingCat.Hom.hom
      (Scheme.baseRingToStructurePresheaf_app_comp_appLE_of_isOver R f hUV).symm

end BaseScalars

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme

/-- In a fibre product over `Spec R`, the coordinate ring of `p⁻¹ U ∩ q⁻¹ V`, for affine opens `U`
and `V` of the factors, is the pushout over `R` of the coordinate rings of `U` and `V`. -/
theorem _root_.CategoryTheory.IsPullback.isPushout_baseRingToStructurePresheaf_appLE
    {X Y P : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y} {R : Type u} [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    (H : IsPullback p q (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)))
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsPushout ((X.baseRingToStructurePresheaf R).app (op U))
      ((Y.baseRingToStructurePresheaf R).app (op V))
      (p.appLE U (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) inf_le_left) (q.appLE V (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) inf_le_right) := by
  have := (isIso_pushoutSection_iff ..).mp (isIso_pushoutSection_of_isAffineOpen H (US := ⊤)
    le_top le_top rfl (isAffineOpen_top _) hV hU)
  refine this.of_iso (Scheme.ΓSpecIso (.of R)) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals simp only [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Iso.hom_inv_id_assoc,
    Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- In a cartesian square over affine bases, the coordinate rings of an affine open and
its inverse image form a pushout over the original base rings.
`CategoryTheory.IsPullback.isPushout_baseRingToStructurePresheaf_appLE` identifies the coordinate
ring of the intersection of two inverse images of affine opens in a fibre product. -/
theorem isPushout_baseRingToStructurePresheaf_of_isAffineOpen
    {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom φ)))
    {U : X.Opens} (hU : IsAffineOpen U) :
    IsPushout (CommRingCat.ofHom φ)
      ((X.baseRingToStructurePresheaf R).app (op U))
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))) (g.app U) := by
  have := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤) (UX := U)
    (UY := g ⁻¹ᵁ U) le_top le_top (by simp) (isAffineOpen_top _) (isAffineOpen_top _) hU
  refine ((isIso_pushoutSection_iff ..).mp this).flip.of_iso (Scheme.ΓSpecIso (.of R))
    (Scheme.ΓSpecIso (.of S)) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← Scheme.ΓSpecIso_naturality]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_eq_app _)
  · simp only [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Iso.hom_inv_id_assoc,
      Iso.refl_hom, Category.comp_id]
  · simp only [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Iso.hom_inv_id_assoc,
      Iso.refl_hom, Category.comp_id]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, Scheme.Hom.appLE_eq_app]

/-- In a cartesian square over affine bases, the coordinate rings of an affine open `U` and its
inverse image `g⁻¹ U` form an algebra pushout `Algebra.IsPushout R S Γ(X, U) Γ(Y, g ⁻¹ᵁ U)`. -/
theorem algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U
    letI : Algebra S Γ(Y, g ⁻¹ᵁ U) := Y.algebraOfOver S (g ⁻¹ᵁ U)
    letI : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    letI : Algebra R Γ(Y, g ⁻¹ᵁ U) :=
      ((g.app U).hom.comp (algebraMap R Γ(X, U))).toAlgebra
    haveI : IsScalarTower R Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
    haveI : IsScalarTower R S Γ(Y, g ⁻¹ᵁ U) :=
      Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U H.toCommSq
    Algebra.IsPushout R S Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := by
  let : Algebra R Γ(X, U) := X.algebraOfOver R U
  let : Algebra S Γ(Y, g ⁻¹ᵁ U) := Y.algebraOfOver S (g ⁻¹ᵁ U)
  let : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra R Γ(Y, g ⁻¹ᵁ U) :=
    ((g.app U).hom.comp (algebraMap R Γ(X, U))).toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower R S Γ(Y, g ⁻¹ᵁ U) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U H.toCommSq
  exact CommRingCat.isPushout_iff_isPushout.mp
    (isPushout_baseRingToStructurePresheaf_of_isAffineOpen H hU)

end AlgebraicGeometry.Scheme

end
