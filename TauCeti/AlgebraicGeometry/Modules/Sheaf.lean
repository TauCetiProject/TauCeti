/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import TauCeti.Topology.Sheaves.Exact

/-!
# The underlying abelian sheaf of a sheaf of modules on a scheme

Mathlib packages the forgetful functors out of the category `X.Modules` of `𝒪_X`-modules on a
scheme that land in presheaves: `AlgebraicGeometry.Scheme.Modules.toPresheafOfModules` and
`AlgebraicGeometry.Scheme.Modules.toPresheaf`. This file adds the one that lands in abelian
sheaves, and records that it is exact.
It also gives an epimorphism criterion using surjectivity on sections over affine opens, and an
isomorphism criterion using sections over the members of a basis.

## Main declarations

* `TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf`, the functor sending an `𝒪_X`-module to its
  underlying sheaf of abelian groups, with instances saying that it is additive and preserves
  finite limits and finite colimits;
* `AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv`, the `Γ(X, U)`-linear equivalence of
  sections over `U` induced by an isomorphism of `𝒪_X`-modules;
* `TauCeti.AlgebraicGeometry.Scheme.Modules.shortExact_map_toSheaf`: a short exact sequence of
  `𝒪_X`-modules stays short exact after forgetting the module structures;
* `AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_isBasis`: a morphism of `𝒪_X`-modules that is an
  isomorphism on the sections over the members of a basis is an isomorphism.

`TauCeti/AlgebraicGeometry/Cohomology/Basic.lean` defines the cohomology of an `𝒪_X`-module as
the sheaf cohomology of its underlying abelian sheaf, so this exactness is what puts that
cohomology into a long exact sequence. No formalization is vendored: the functor is
Mathlib's `SheafOfModules.toSheaf` for the sheaf of rings `X.ringCatSheaf`, and its exactness is
`TauCeti/Algebra/Category/ModuleCat/Sheaf/Exactness.lean`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

/-- Composition of scheme-module morphisms acts sectionwise by composition. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.comp_val_app_apply
    {X : Scheme.{u}} {M N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (U : X.Opens) (m : M.val.obj (.op U)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((f ≫ g).val.app (.op U) m = g.val.app (.op U) (f.val.app (.op U) m)) := rfl

namespace Scheme.Modules

variable (X : Scheme.{u})

variable {X} in
/-- An isomorphism of `𝒪_X`-modules induces a `Γ(X, U)`-linear equivalence between the modules
of sections over `U`, given by the components of the isomorphism and of its inverse at `U`. -/
def _root_.AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U) where
  toFun := e.hom.app U
  invFun := e.inv.app U
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul e.hom
  left_inv x := by simp [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
  right_inv x := by simp [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]

variable {X} in
/-- The linear equivalence induced by `e` on sections over `U` is the component of `e.hom`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv_apply {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (x : Γ(M, U)) :
    Scheme.Modules.sectionsLinearEquiv e U x = e.hom.app U x := by
  rw [Scheme.Modules.sectionsLinearEquiv]
  rfl

variable {X} in
/-- The inverse of the linear equivalence induced by `e` on sections over `U` is the component
of `e.inv`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv_symm_apply {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (x : Γ(N, U)) :
    (Scheme.Modules.sectionsLinearEquiv e U).symm x = e.inv.app U x := by
  rw [Scheme.Modules.sectionsLinearEquiv]
  rfl

variable {X} in
/-- A morphism of `𝒪_X`-modules acts on sections over `U` as its underlying morphism of presheaves
of modules does. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.Hom.app_apply {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (x : Γ(M, U)) :
    φ.app U x = φ.val.app (Opposite.op U) x :=
  (rfl)

/-- The forgetful functor from `𝒪_X`-modules to sheaves of abelian groups on `X`.

This is `SheafOfModules.toSheaf` for the sheaf of rings `X.ringCatSheaf`, packaged so that the
source is the category `X.Modules`; compare `AlgebraicGeometry.Scheme.Modules.toPresheaf`. -/
@[expose]
def toSheaf : X.Modules ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  _root_.SheafOfModules.toSheaf X.ringCatSheaf

instance : (toSheaf X).Additive :=
  inferInstanceAs (_root_.SheafOfModules.toSheaf X.ringCatSheaf).Additive

instance : (toSheaf X).Faithful :=
  inferInstanceAs (_root_.SheafOfModules.toSheaf X.ringCatSheaf).Faithful

instance : PreservesFiniteLimits (toSheaf X) :=
  inferInstanceAs (PreservesFiniteLimits (_root_.SheafOfModules.toSheaf X.ringCatSheaf))

instance : PreservesFiniteColimits (toSheaf X) :=
  inferInstanceAs (PreservesFiniteColimits (_root_.SheafOfModules.toSheaf X.ringCatSheaf))

variable {X}

/-- Forgetting the module structures of a short exact sequence of `𝒪_X`-modules leaves a short
exact sequence of sheaves of abelian groups. -/
theorem shortExact_map_toSheaf {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (toSheaf X)).ShortExact :=
  hS.map_of_exact _

/-- Surjectivity on sections over affine opens implies that a module-sheaf morphism is an
epimorphism. No quasicoherence hypothesis is required. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
    {M N : X.Modules} (f : M ⟶ N)
    (hf : ∀ U : X.Opens, IsAffineOpen U → Function.Surjective (f.app U)) : Epi f := by
  have : Sheaf.IsLocallySurjective ((toSheaf X).map f) := by
    constructor
    intro U s x hx
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    have hVU' : V ≤ U := hVU
    exact ⟨V, homOfLE hVU', hf V hV (N.presheaf.map (homOfLE hVU').op s), hxV⟩
  exact (toSheaf X).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- A morphism of `𝒪_X`-modules is an isomorphism as soon as it is one on the sections over the
members of a basis of the topology of `X`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_isBasis {M N : X.Modules}
    (φ : M ⟶ N) {ι : Type*} {B : ι → X.Opens} (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (h : ∀ i, IsIso (φ.app (B i))) : IsIso φ := by
  let ψ : (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X) ⟶ ⟨N.presheaf, N.isSheaf⟩ :=
    ObjectProperty.homMk φ.mapPresheaf
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB h
  have : IsIso ((TopCat.Sheaf.forget _ _).map ψ) := Functor.map_isIso _ _
  exact Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U ↦
    NatIso.isIso_app_of_isIso ((TopCat.Sheaf.forget _ _).map ψ) (Opposite.op U)

/-- On an empty scheme, every `𝒪_X`-module is a zero object. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isZero_of_isEmpty {X : Scheme.{u}} [IsEmpty X]
    (M : X.Modules) : IsZero M := by
  refine TauCeti.SheafOfModules.isZero_of_forall_subsingleton (S := X.ringCatSheaf) ?_ M
  intro U
  have hU : U.unop = ⊥ := eq_bot_iff.mpr fun x _ ↦ isEmptyElim x
  have : Subsingleton Γ(X, U.unop) := by
    rw [hU]
    exact CommRingCat.subsingleton_of_isTerminal X.sheaf.isTerminalOfEmpty
  exact this

/-- Along an epimorphism `p : M ⟶ N` of `𝒪_X`-modules, every section of `N` over an open `V`
lifts to a section of `M` over an open neighbourhood `W ≤ V` of any given point `x ∈ V`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_restrict_section_of_epi
    {M N : X.Modules} (p : M ⟶ N) [Epi p] {V : X.Opens} (s : Γ(N, V)) (x : X) (hx : x ∈ V) :
    ∃ (W : X.Opens), x ∈ W ∧ ∃ hWV : W ≤ V, ∃ t : Γ(M, W),
      p.app W t = N.presheaf.map (homOfLE hWV).op s := by
  have : Epi ((toSheaf X).map p) := (toSheaf X).map_epi p
  obtain ⟨W, -, hxW, hWV, t, ht⟩ := TopCat.Sheaf.exists_mem_lift_of_epi (B := Set.univ)
    (fun _ _ U _ y hy ↦ ⟨U, trivial, hy, le_rfl⟩)
    ((toSheaf X).map p) (Set.mem_univ V) s x hx
  exact ⟨W, hxW, hWV, t, ht⟩

end Scheme.Modules

end

end AlgebraicGeometry

end TauCeti
