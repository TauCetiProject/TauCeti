/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.CategoryTheory.Skeletal
public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Isomorphism of representations and of the modules they carry

Mathlib's `Representation.IntertwiningMap.equivLinearMapAsModule` identifies the intertwining maps
`ρ → σ` with the `k[G]`-linear maps `ρ.asModule → σ.asModule`. This file extends that dictionary
to equivalences, transporting both the forward maps and their inverses. It also gives the induced
equivalence of `Nonempty`s for isomorphism classification.

The point of the dictionary is that classification statements are naturally proved on one side and
used on the other. The isomorphism classes of simple `k[G]`-modules are what the semisimple-algebra
theory counts, while the objects being classified are representations. In the same way, a section
of a free cover of a projective `k[G]`-module transports to the representation side. Choosing a
generating family `f : ι → V` gives a retract of `Representation.free k G ι`, so a finite family
suffices to exhibit a summand of a finite free `k[G]`-module even when `V` is infinite.

## Main results

* `Representation.asModuleEquiv_apply`, `Representation.asModuleEquiv_symm_apply`, and
  `Representation.IntertwiningMap.equivLinearMapAsModule_symm_apply`: evaluation of the two
  identifications Mathlib leaves definitional, of `ρ.asModule` with `V` and of the intertwining
  map attached to a `k[G]`-linear map.
* An instance `Module.Free k ρ.asModule` for a representation on a free `k`-module, next to
  Mathlib's `Module.Finite` one.
* `Representation.isNoetherian_asModule`, `Representation.isArtinian_asModule`: the
  `k[G]`-module of a representation on a Noetherian (Artinian) `k`-module is Noetherian (Artinian),
  so the `k[G]`-module of a finite-dimensional representation over a field has finite length.
* `Representation.finite_asModule`: the `k[G]`-module of a representation on a finite `k`-module
  is finitely generated.
* `Representation.finite_asModule_lift`: the module of a representation of a free monoid is finitely
  generated if a finite set lies in no proper submodule stable under the generators.
* `Representation.IntertwiningMap.equivLinearMapAsModule_surjective_iff`: an intertwining map
  is surjective exactly when its attached `k[G]`-linear map is.
* `Representation.IntertwiningMap.surjective_of_span_eq_top`: an intertwiner is surjective
  if its range contains a generating family of the target.
* `Representation.IntertwiningMap.mem_ker_equivLinearMapAsModule_iff`: the kernel of the attached
  `k[G]`-linear map consists of the vectors that the intertwining map kills.
* `Representation.IntertwiningMap.equivLinearMapAsModule_comp`: the `k[G]`-linear map attached to a
  composite is the composite of the attached maps.
* `Representation.exists_end_asModule_apply_eq`: if the intertwining endomorphisms are scalars, then
  every linear endomorphism of `V` is linear over `End_{k[G]}(V)`.
* `Representation.finrank_moduleCat_asModule`: bundling the attached module and restricting
  scalars preserves the dimension of the representation.
* `Representation.asModuleFG`: a representation whose attached group-algebra module is
  finitely generated over the group algebra, bundled directly as a finitely generated
  group-algebra module; `Representation.asModuleFG_def` and `Representation.asModuleFG_obj`
  characterise the bundling.
* `FDRep.finrank_end_eq_finrank_moduleEnd`: the categorical endomorphism space has
  the same dimension as the endomorphism algebra of the attached group-algebra module.
* `FDRep.finrank_end_eq_one_of_finrank_eq_one`: a one-dimensional representation has a
  one-dimensional endomorphism space.
* `TauCeti.Representation.equivOfAsModuleLinearEquiv`: a `k[G]`-linear isomorphism
  `ρ.asModule ≃ₗ σ.asModule` is an equivalence of representations.
* `TauCeti.Representation.asModuleLinearEquivOfEquiv`: the converse.
* `TauCeti.Representation.nonempty_equiv_iff`: the two notions of isomorphism agree.
* `TauCeti.Representation.isEmpty_equiv_iff`: so do the two notions of non-isomorphism.
* `Representation.IntertwiningMap.exists_rightInverse_of_projective`: a surjective intertwiner
  onto a representation with projective `k[G]`-module has an intertwining section.
* `Representation.exists_rightInverse_freeLift_of_projective`: if `f` generates the projective
  `k[G]`-module `ρ.asModule`, then `Representation.freeLift ρ f` has an intertwining section.
* `Representation.prodAsModuleEquiv`: the module of a product of representations is the
  product of their modules.
* `Representation.linearEquivAsModuleComp`: an isomorphism onto `ρ.asModule` restricts
  along `f : H →* G` to an isomorphism onto `(ρ.comp f).asModule`.
* `TauCeti.fdRepIsoOfAsModuleLinearEquiv`: over a commutative ring, and for module-finite carriers,
  such an isomorphism of modules is an isomorphism of the objects of `FDRep k G` that the
  representations name.
* `TauCeti.nonempty_fdRepIso_iff`: the two notions of isomorphism agree on `FDRep k G`, so a
  classification proved for representations reads off as a classification of objects.
* `TauCeti.toSkeleton_fdRepOf_toRepresentation_eq_iff`: two subrepresentations determine the same
  module-finite representation class exactly when their associated submodules are linearly
  equivalent.

## Attribution

`Representation.asModuleFG` and its characterisation lemmas are ported from PaperLib:
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Lattice.lean` in
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`),
licensed under the Apache License 2.0.
-/

public section

namespace FDRep

open CategoryTheory
open scoped MonoidAlgebra

/-- Passing from a finite-dimensional representation to its group-algebra module
preserves the dimension of its endomorphism space. -/
theorem finrank_end_eq_finrank_moduleEnd {k G : Type*} [CommRing k] [Monoid G]
    (V : FDRep k G) :
    Module.finrank k (V ⟶ V) =
      Module.finrank k (Module.End k[G] (Representation.asModule V.ρ)) := by
  rw [← (Representation.IntertwiningMap.equivAlgEnd V.ρ).toLinearEquiv.finrank_eq]
  have h := ((forget₂HomLinearEquiv V V).symm.trans
    (Rep.homLinearEquiv _ _)).finrank_eq
  -- The carrier instances of the forgotten object reduce to those of `V`; the named
  -- action comparison then identifies the two intertwining spaces.
  simpa only [forget₂_ρ] using! h

/-- A one-dimensional finite-dimensional representation over a field has a one-dimensional
endomorphism space. -/
theorem finrank_end_eq_one_of_finrank_eq_one {k G : Type*} [Field k] [Monoid G] (V : FDRep k G)
    (h : Module.finrank k V = 1) : Module.finrank k (V ⟶ V) = 1 := by
  let M := Representation.asModule V.ρ
  have hM1 : Module.finrank k M = 1 := (Representation.asModuleEquiv V.ρ).finrank_eq.trans h
  have : Nontrivial M := Module.nontrivial_of_finrank_eq_succ hM1
  have : FiniteDimensional k M := Module.finite_of_finrank_eq_succ hM1
  let f : Module.End k[G] M →ₗ[k] Module.End k M := LinearMap.restrictScalarsₗ k k[G] M M k
  have hf : Function.Injective f := LinearMap.restrictScalars_injective k
  have : FiniteDimensional k (Module.End k[G] M) := .of_injective f hf
  rw [finrank_end_eq_finrank_moduleEnd]
  refine le_antisymm ?_ Module.finrank_pos
  calc Module.finrank k (Module.End k[G] M) ≤ Module.finrank k (Module.End k M) :=
        LinearMap.finrank_le_finrank_of_injective hf
    _ = 1 := by rw [Module.finrank_linearMap, hM1]

end FDRep

namespace TauCeti

open CategoryTheory
open scoped MonoidAlgebra

/-- Bundling the group-algebra module of a representation and restricting scalars to the
coefficient ring preserves its finrank. The scalar action is restriction along `algebraMap`,
rather than the original structure on `ρ.asModule`. -/
@[simp]
theorem _root_.Representation.finrank_moduleCat_asModule
    {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) :
    letI := Module.restrictScalars k k[G] (ModuleCat.of k[G] ρ.asModule)
    Module.finrank k (ModuleCat.of k[G] ρ.asModule) = Module.finrank k V := by
  let := Module.restrictScalars k k[G] (ModuleCat.of k[G] ρ.asModule)
  let e : (ModuleCat.of k[G] ρ.asModule) ≃ₗ[k] V :=
    { toFun := fun x ↦ ρ.asModuleEquiv x
      invFun := fun x ↦ ρ.asModuleEquiv.symm x
      left_inv := fun x ↦ by exact ρ.asModuleEquiv.toEquiv.left_inv x
      right_inv := fun x ↦ by exact ρ.asModuleEquiv.toEquiv.right_inv x
      map_add' := fun x y ↦ by exact ρ.asModuleEquiv.map_add x y
      map_smul' := fun r x ↦ by
        -- The bundled scalar action is definitionally the action of `algebraMap r`.
        change ρ.asModuleEquiv (algebraMap k k[G] r • x) = r • ρ.asModuleEquiv x
        rw [Representation.asModuleEquiv_map_smul, ρ.asAlgebraHom.commutes]
        rfl }
  exact e.finrank_eq

/-- A representation of `M` on an `F`-module, whose attached group-algebra module
`ρ.asModule` is finitely generated over `F[M]` (the instance hypothesis
`Module.Finite F[M] ρ.asModule`), bundled directly in `FGModuleCat F[M]` via
`Representation.asModule`.

Ported from PaperLib:
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Lattice.lean` in
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`),
licensed under the Apache License 2.0. -/
noncomputable abbrev _root_.Representation.asModuleFG {F M W : Type*} [CommRing F] [Monoid M]
    [AddCommGroup W] [Module F W] (ρ : Representation F M W)
    [Module.Finite F[M] ρ.asModule] :
    FGModuleCat F[M] :=
  FGModuleCat.of F[M] ρ.asModule

/-- The bundled module `Representation.asModuleFG ρ` is the finitely generated module
bundling of `ρ.asModule`. -/
theorem _root_.Representation.asModuleFG_def {F M W : Type*} [CommRing F] [Monoid M]
    [AddCommGroup W] [Module F W] (ρ : Representation F M W)
    [Module.Finite F[M] ρ.asModule] :
    Representation.asModuleFG ρ = FGModuleCat.of F[M] ρ.asModule :=
  rfl

/-- The bundled module underlying `Representation.asModuleFG ρ` is the `ModuleCat` bundling
of `ρ.asModule`. -/
@[simp]
theorem _root_.Representation.asModuleFG_obj {F M W : Type*} [CommRing F] [Monoid M]
    [AddCommGroup W] [Module F W] (ρ : Representation F M W)
    [Module.Finite F[M] ρ.asModule] :
    (Representation.asModuleFG ρ).obj = ModuleCat.of F[M] ρ.asModule :=
  rfl

namespace Representation

section Semiring

variable {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
variable {ρ : _root_.Representation k G V}

/-- **Evaluation of the identification of `ρ.asModule` with `V`.** `Representation.asModuleEquiv`
is the identity map of the underlying type, so it may be erased from an application; naming that
fact keeps proofs that cross the type synonym from unfolding it. -/
@[simp]
theorem _root_.Representation.asModuleEquiv_apply (x : ρ.asModule) :
    ρ.asModuleEquiv x = (x : V) :=
  (rfl)

/-- **Evaluation of the inverse identification of `ρ.asModule` with `V`.** -/
@[simp]
theorem _root_.Representation.asModuleEquiv_symm_apply (x : V) :
    ρ.asModuleEquiv.symm x = x :=
  (rfl)

/-- The `k[G]`-module of a representation on a free `k`-module is free over `k`, being `V` itself
(`Representation.asModuleEquiv`). This complements Mathlib's instance for `Module.Finite`. -/
instance [Module.Free k V] : Module.Free k ρ.asModule :=
  .of_equiv ρ.asModuleEquiv.symm

end Semiring

variable {k G V W : Type*} [CommSemiring k] [Monoid G]
variable [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
variable {ρ : _root_.Representation k G V} {σ : _root_.Representation k G W}

/-- The `k[G]`-module of a representation on a Noetherian `k`-module is Noetherian. -/
instance _root_.Representation.isNoetherian_asModule [IsNoetherian k V] :
    IsNoetherian k[G] ρ.asModule :=
  isNoetherian_of_tower k (isNoetherian_of_linearEquiv ρ.asModuleEquiv.symm)

/-- The `k[G]`-module of a representation on an Artinian `k`-module is Artinian. -/
instance _root_.Representation.isArtinian_asModule [IsArtinian k V] :
    IsArtinian k[G] ρ.asModule :=
  isArtinian_of_tower k (isArtinian_of_linearEquiv ρ.asModuleEquiv.symm)

/-- The `k[G]`-module of a representation on a finite `k`-module is finite. -/
instance _root_.Representation.finite_asModule [Module.Finite k V] :
    Module.Finite k[G] ρ.asModule :=
  .of_restrictScalars_finite k k[G] ρ.asModule

/-- **Finite generation over a free monoid.** Let the endomorphisms `f i` act on `V`. If a finite
subset of `V` lies in no proper submodule that is stable under each `f i`, then `V` is finitely
generated over the monoid algebra of the free monoid on the index type. -/
theorem _root_.Representation.finite_asModule_lift {ι : Type*} (f : ι → Module.End k V) {s : Set V}
    (hs : s.Finite)
    (h : ∀ P : Submodule k V, s ⊆ P → (∀ i, ∀ x ∈ P, f i x ∈ P) → P = ⊤) :
    Module.Finite k[FreeMonoid ι] (_root_.Representation.asModule (FreeMonoid.lift f)) := by
  let ρ : _root_.Representation k (FreeMonoid ι) V := FreeMonoid.lift f
  let N := Submodule.span k[FreeMonoid ι] (ρ.asModuleEquiv.symm '' s)
  let P : Subrepresentation ρ := Subrepresentation.ofSubmodule' N
  have hf (i : ι) : ρ (.of i) = f i := FreeMonoid.lift_eval_of f i
  have hN : P.toSubmodule = ⊤ := h P.toSubmodule
    (fun v hv ↦ Subrepresentation.mem_ofSubmodule'_iff.2 (Submodule.subset_span
      ⟨v, hv, _root_.Representation.asModuleEquiv_symm_apply v⟩))
    fun i x hx ↦ hf i ▸ P.apply_mem_toSubmodule (.of i) hx
  refine ⟨Submodule.fg_def.2 ⟨ρ.asModuleEquiv.symm '' s, hs.image _,
    Submodule.eq_top_iff'.2 fun (x : ρ.asModule) ↦ ?_⟩⟩
  have hx : ρ.asModuleEquiv x ∈ P.toSubmodule := hN.symm ▸ Submodule.mem_top
  -- `ρ.asModule` is a type synonym of `V`, and `ρ.asModuleEquiv` is the identity. After a rewrite
  -- with `asModuleEquiv_apply`, the membership has the element type `V`, not `ρ.asModule`. The two
  -- agree by definition.
  exact (Subrepresentation.mem_ofSubmodule'_iff (ρ := ρ) (N := N)).1 hx

/-- If the intertwining endomorphisms of `ρ` are scalars, then every linear endomorphism of the
space `V` of the representation is an endomorphism of `V` as a module over `End_{k[G]}(V)`. -/
theorem _root_.Representation.exists_end_asModule_apply_eq
    (hEnd : Function.Surjective (algebraMap k (_root_.Representation.IntertwiningMap ρ ρ)))
    (f : V →ₗ[k] V) :
    ∃ F : Module.End (Module.End k[G] ρ.asModule) ρ.asModule,
      ∀ v, F (ρ.asModuleEquiv.symm v) = ρ.asModuleEquiv.symm (f v) := by
  let e := _root_.Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)
  have h : Function.Surjective (algebraMap k (Module.End k[G] ρ.asModule)) := by
    rw [← e.toAlgHom.comp_algebraMap, RingHom.coe_comp]
    exact e.surjective.comp hEnd
  exact ⟨(ρ.asModuleEquiv.symm.conj f).extendScalarsOfSurjective h, fun v ↦ by
    simp only [LinearMap.extendScalarsOfSurjective_apply, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]⟩

/-- **The action of `k[G]` on `V` is its action on `ρ.asModule`**, transported along
`Representation.asModuleEquiv`. -/
theorem _root_.Representation.asAlgebraHom_eq_conj_lsmul (ρ : _root_.Representation k G V)
    (x : k[G]) :
    ρ.asAlgebraHom x = ρ.asModuleEquiv.conj (Algebra.lsmul k k ρ.asModule x) := by
  ext v
  obtain ⟨y, rfl⟩ := ρ.asModuleEquiv.surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Algebra.lsmul_coe,
    _root_.Representation.asModuleEquiv_map_smul]

/-- **Evaluation of the intertwining map attached to a `k[G]`-linear map.** This is the inverse
direction of `Representation.IntertwiningMap.equivLinearMapAsModule_apply`, with the changes of
underlying type made explicit by `Representation.asModuleEquiv`. -/
@[simp]
theorem _root_.Representation.IntertwiningMap.equivLinearMapAsModule_symm_apply
    (f : ρ.asModule →ₗ[k[G]] σ.asModule) (v : V) :
    ((_root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm f) v =
      σ.asModuleEquiv (f (ρ.asModuleEquiv.symm v)) :=
  (rfl)

/-- **Surjectivity transfers across the module dictionary.** The `k[G]`-linear map that
`Representation.IntertwiningMap.equivLinearMapAsModule` attaches to an intertwining map is
surjective exactly when the intertwining map is. -/
theorem _root_.Representation.IntertwiningMap.equivLinearMapAsModule_surjective_iff
    (f : _root_.Representation.IntertwiningMap ρ σ) :
    Function.Surjective (_root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f) ↔
      Function.Surjective f := by
  have h : ⇑(_root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f) =
      σ.asModuleEquiv.symm ∘ f ∘ ρ.asModuleEquiv := by
    ext x
    rw [Function.comp_apply, Function.comp_apply, _root_.Representation.asModuleEquiv_apply,
      _root_.Representation.asModuleEquiv_symm_apply,
      _root_.Representation.IntertwiningMap.equivLinearMapAsModule_apply]
  rw [h, EquivLike.comp_surjective, EquivLike.surjective_comp]

open _root_.Representation _root_.Representation.IntertwiningMap in
/-- An intertwiner is surjective if its range contains a set of monoid algebra generators. -/
theorem _root_.Representation.IntertwiningMap.surjective_of_span_eq_top {ι : Type*}
    (f : IntertwiningMap σ ρ) {s : ι → ρ.asModule} (hs : Submodule.span k[G] (Set.range s) = ⊤)
    (hf : ∀ i, ρ.asModuleEquiv (s i) ∈ Set.range f) : Function.Surjective f := by
  refine (equivLinearMapAsModule_surjective_iff f).1 <|
    LinearMap.surjective_of_span_range_eq_top (equivLinearMapAsModule σ ρ f) hs ?_
  intro i
  obtain ⟨v, hv⟩ := hf i
  refine ⟨σ.asModuleEquiv.symm v, ρ.asModuleEquiv.injective ?_⟩
  rw [asModuleEquiv_apply, equivLinearMapAsModule_apply, asModuleEquiv_symm_apply]
  exact hv

/-- **Kernels transfer across the module dictionary.** A vector lies in the kernel of the
`k[G]`-linear map that `Representation.IntertwiningMap.equivLinearMapAsModule` attaches to an
intertwining map exactly when the intertwining map kills it. -/
theorem _root_.Representation.IntertwiningMap.mem_ker_equivLinearMapAsModule_iff
    (f : _root_.Representation.IntertwiningMap ρ σ) {v : ρ.asModule} :
    v ∈ LinearMap.ker (_root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f) ↔
      f (ρ.asModuleEquiv v) = 0 := by
  rw [LinearMap.mem_ker, _root_.Representation.IntertwiningMap.equivLinearMapAsModule_apply,
    _root_.Representation.asModuleEquiv_apply]
  -- Both sides are now `f v = 0`, on the left in the type synonym `σ.asModule` of `W`.
  exact Iff.rfl

/-- **Composition transfers across the module dictionary.** The `k[G]`-linear map that
`Representation.IntertwiningMap.equivLinearMapAsModule` attaches to a composite of intertwining maps
is the composite of the attached maps. -/
theorem _root_.Representation.IntertwiningMap.equivLinearMapAsModule_comp {U : Type*}
    [AddCommMonoid U] [Module k U] {τ : _root_.Representation k G U}
    (g : _root_.Representation.IntertwiningMap σ τ)
    (f : _root_.Representation.IntertwiningMap ρ σ) :
    _root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ τ (g.comp f) =
      _root_.Representation.IntertwiningMap.equivLinearMapAsModule σ τ g ∘ₗ
        _root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f := by
  ext x
  rw [LinearMap.comp_apply, _root_.Representation.IntertwiningMap.equivLinearMapAsModule_apply,
    _root_.Representation.IntertwiningMap.equivLinearMapAsModule_apply,
    _root_.Representation.IntertwiningMap.equivLinearMapAsModule_apply]
  -- `ρ.asModule` is a type synonym for `V`, on which the lemma is stated.
  exact g.comp_apply _ _ _ f x

/-- **A `k[G]`-linear isomorphism of the attached modules is an equivalence of representations.**
The underlying intertwining map is the one attached by
`Representation.IntertwiningMap.equivLinearMapAsModule`; the inverse is transported from
`f.symm`. -/
noncomputable def equivOfAsModuleLinearEquiv (f : ρ.asModule ≃ₗ[k[G]] σ.asModule) : ρ.Equiv σ where
  toLinearEquiv := ρ.asModuleEquiv.symm ≪≫ₗ f.restrictScalars k ≪≫ₗ σ.asModuleEquiv
  isIntertwining' :=
    ((_root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm
      f.toLinearMap).isIntertwining'

@[simp]
theorem equivOfAsModuleLinearEquiv_apply (f : ρ.asModule ≃ₗ[k[G]] σ.asModule) (v : V) :
    equivOfAsModuleLinearEquiv f v = σ.asModuleEquiv (f (ρ.asModuleEquiv.symm v)) :=
  (rfl)

/-- The inverse representation equivalence evaluates as `f.symm` through the carrier
identifications. This simp rule removes the representation/module conversion from applications. -/
@[simp]
theorem equivOfAsModuleLinearEquiv_symm_apply (f : ρ.asModule ≃ₗ[k[G]] σ.asModule) (w : W) :
    (equivOfAsModuleLinearEquiv f).symm w =
      ρ.asModuleEquiv (f.symm (σ.asModuleEquiv.symm w)) :=
  (rfl)

/-- **An equivalence of representations is a `k[G]`-linear isomorphism of the attached modules.**
The inverse of `TauCeti.Representation.equivOfAsModuleLinearEquiv`; the underlying map is the one
`Representation.IntertwiningMap.equivLinearMapAsModule` attaches to the intertwining map. -/
noncomputable def asModuleLinearEquivOfEquiv (φ : ρ.Equiv σ) : ρ.asModule ≃ₗ[k[G]] σ.asModule where
  toAddEquiv := (ρ.asModuleEquiv ≪≫ₗ φ.toLinearEquiv ≪≫ₗ σ.asModuleEquiv.symm).toAddEquiv
  map_smul' :=
    (_root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ σ
      φ.toIntertwiningMap).map_smul

@[simp]
theorem asModuleLinearEquivOfEquiv_apply (φ : ρ.Equiv σ) (x : ρ.asModule) :
    asModuleLinearEquivOfEquiv φ x = σ.asModuleEquiv.symm (φ (ρ.asModuleEquiv x)) :=
  (rfl)

/-- The inverse module equivalence evaluates as `φ.symm` through the carrier identifications.
This simp rule removes the representation/module conversion from applications. -/
@[simp]
theorem asModuleLinearEquivOfEquiv_symm_apply (φ : ρ.Equiv σ) (y : σ.asModule) :
    (asModuleLinearEquivOfEquiv φ).symm y =
      ρ.asModuleEquiv.symm (φ.symm (σ.asModuleEquiv y)) :=
  (rfl)

@[simp]
theorem equivOfAsModuleLinearEquiv_asModuleLinearEquivOfEquiv (φ : ρ.Equiv σ) :
    equivOfAsModuleLinearEquiv (asModuleLinearEquivOfEquiv φ) = φ := by
  ext v
  rw [equivOfAsModuleLinearEquiv_apply, asModuleLinearEquivOfEquiv_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

@[simp]
theorem asModuleLinearEquivOfEquiv_equivOfAsModuleLinearEquiv
    (f : ρ.asModule ≃ₗ[k[G]] σ.asModule) :
    asModuleLinearEquivOfEquiv (equivOfAsModuleLinearEquiv f) = f := by
  ext x
  rfl

/-- **The two notions of isomorphism agree.** Two representations are equivalent exactly when the
`k[G]`-modules they carry are isomorphic. -/
theorem nonempty_equiv_iff :
    Nonempty (ρ.Equiv σ) ↔ Nonempty (ρ.asModule ≃ₗ[k[G]] σ.asModule) :=
  ⟨fun ⟨φ⟩ ↦ ⟨asModuleLinearEquivOfEquiv φ⟩, fun ⟨f⟩ ↦ ⟨equivOfAsModuleLinearEquiv f⟩⟩

/-- Two representations are inequivalent exactly when the `k[G]`-modules they carry are not
isomorphic. -/
theorem isEmpty_equiv_iff :
    IsEmpty (ρ.Equiv σ) ↔ IsEmpty (ρ.asModule ≃ₗ[k[G]] σ.asModule) := by
  simp only [← not_nonempty_iff, nonempty_equiv_iff]

open _root_.Representation _root_.Representation.IntertwiningMap in
/-- A surjective intertwiner onto `ρ` has an intertwining section if `ρ.asModule` is projective
over `k[G]`. This is the representation form of `LinearMap.exists_rightInverse_of_surjective`. -/
theorem _root_.Representation.IntertwiningMap.exists_rightInverse_of_projective
    [Module.Projective k[G] ρ.asModule] (f : σ.IntertwiningMap ρ) (hf : Function.Surjective f) :
    ∃ s : ρ.IntertwiningMap σ, Function.RightInverse s f := by
  let p := equivLinearMapAsModule σ ρ f
  have hp_apply (x : σ.asModule) : p x = ρ.asModuleEquiv.symm (f (σ.asModuleEquiv x)) := by
    dsimp only [p]
    rw [equivLinearMapAsModule_apply, asModuleEquiv_symm_apply, asModuleEquiv_apply]
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (f.equivLinearMapAsModule_surjective_iff.2 hf))
  refine ⟨(equivLinearMapAsModule ρ σ).symm s, fun v ↦ ?_⟩
  simpa only [LinearMap.comp_apply, hp_apply, LinearMap.id_apply, LinearEquiv.apply_symm_apply,
    equivLinearMapAsModule_symm_apply] using
    congrArg ρ.asModuleEquiv (LinearMap.congr_fun hs (ρ.asModuleEquiv.symm v))

variable (ρ) in
/-- **A projective representation is a retract of the free representation on any generating
family.** If `f : ι → V` generates `ρ.asModule` over `k[G]`, the map `Representation.freeLift ρ f`
sending the `i`-th free generator to `f i` has an intertwining section. -/
theorem _root_.Representation.exists_rightInverse_freeLift_of_projective
    [Module.Projective k[G] ρ.asModule] {ι : Type*} (f : ι → V)
    (hf : Submodule.span k[G] (Set.range (ρ.asModuleEquiv.symm ∘ f)) = ⊤) :
    ∃ s : ρ.IntertwiningMap (_root_.Representation.free k G ι),
      Function.RightInverse s (ρ.freeLift f) := by
  refine (ρ.freeLift f).exists_rightInverse_of_projective <|
    (ρ.freeLift f).surjective_of_span_eq_top hf fun i ↦
      ⟨Finsupp.single i (MonoidAlgebra.single 1 1), ?_⟩
  rw [Function.comp_apply, LinearEquiv.apply_symm_apply,
    _root_.Representation.freeLift_single_single, one_smul, map_one, one_apply_eq_self]

variable (ρ σ) in
/-- **The module of a product representation is equivalent to the product of the modules.** -/
noncomputable def _root_.Representation.prodAsModuleEquiv :
    (ρ.prod σ).asModule ≃ₗ[k[G]] ρ.asModule × σ.asModule where
  toAddEquiv := ((ρ.prod σ).asModuleEquiv ≪≫ₗ
    ρ.asModuleEquiv.symm.prodCongr σ.asModuleEquiv.symm).toAddEquiv
  map_smul' :=
    ((_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (_root_.Representation.IntertwiningMap.fst k ρ σ)).prod
      (_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (_root_.Representation.IntertwiningMap.snd k ρ σ))).map_smul

@[simp]
theorem _root_.Representation.prodAsModuleEquiv_apply (x : (ρ.prod σ).asModule) :
    ρ.prodAsModuleEquiv σ x =
      (ρ.asModuleEquiv.symm (x : V × W).1, σ.asModuleEquiv.symm (x : V × W).2) :=
  (rfl)

/-- The inverse product-module equivalence pairs the underlying vectors in the product
representation. This simp rule removes the product-module conversion from applications. -/
@[simp]
theorem _root_.Representation.prodAsModuleEquiv_symm_apply (x : ρ.asModule × σ.asModule) :
    (ρ.prodAsModuleEquiv σ).symm x =
      (ρ.prod σ).asModuleEquiv.symm (ρ.asModuleEquiv x.1, σ.asModuleEquiv x.2) :=
  (rfl)

variable {H Q : Type*} [Monoid H] [AddCommMonoid Q] [Module k[G] Q] [Module k[H] Q]

variable (ρ) in
/-- **Restricting an isomorphism onto `ρ.asModule` along a monoid homomorphism.** If
`f : H →* G` and `k[H]` acts on `Q` through `f`, then a `k[G]`-linear isomorphism
`Q ≃ ρ.asModule` is also a `k[H]`-linear isomorphism `Q ≃ (ρ.comp f).asModule`. -/
noncomputable def _root_.Representation.linearEquivAsModuleComp (f : H →* G)
    (hQ : ∀ (a : k[H]) (q : Q), a • q = MonoidAlgebra.mapDomainRingHom k f a • q)
    (e : Q ≃ₗ[k[G]] ρ.asModule) :
    Q ≃ₗ[k[H]] _root_.Representation.asModule (ρ.comp f) where
  toFun := e
  invFun := e.symm
  map_add' := e.map_add
  map_smul' a x := by
    -- The two semireducible `asModule` carriers are `V`; read their actions through
    -- `asAlgebraHom` before rewriting across the carrier change.
    change e (a • x) = _root_.Representation.asAlgebraHom (ρ.comp f) a (e x)
    rw [hQ, e.map_smul]
    exact congrArg (fun T : Module.End k V ↦ T (e x))
      (MonoidAlgebra.lift_mapDomain ρ f a)
  left_inv := e.left_inv
  right_inv := e.right_inv

@[simp]
theorem _root_.Representation.linearEquivAsModuleComp_apply (f : H →* G)
    (hQ : ∀ (a : k[H]) (q : Q), a • q = MonoidAlgebra.mapDomainRingHom k f a • q)
    (e : Q ≃ₗ[k[G]] ρ.asModule) (q : Q) :
    (_root_.Representation.linearEquivAsModuleComp ρ f hQ e q : V) = (e q : V) :=
  (rfl)

@[simp]
theorem _root_.Representation.linearEquivAsModuleComp_symm_apply (f : H →* G)
    (hQ : ∀ (a : k[H]) (q : Q), a • q = MonoidAlgebra.mapDomainRingHom k f a • q)
    (e : Q ≃ₗ[k[G]] ρ.asModule) (v : V) :
    (_root_.Representation.linearEquivAsModuleComp ρ f hQ e).symm v = e.symm v :=
  (rfl)

end Representation

universe u v

variable {k V W : Type u} {G : Type v} [CommRing k] [Monoid G]
variable [AddCommGroup V] [Module k V] [Module.Finite k V]
variable [AddCommGroup W] [Module k W] [Module.Finite k W]
variable {ρ : Representation k G V} {σ : Representation k G W}

/-- **A `k[G]`-linear isomorphism of the attached modules is an isomorphism in `FDRep k G`.** The
finitely generated representations are a full subcategory of `Rep k G`, where an equivalence of
representations is already an isomorphism. -/
noncomputable def fdRepIsoOfAsModuleLinearEquiv (f : ρ.asModule ≃ₗ[k[G]] σ.asModule) :
    FDRep.of ρ ≅ FDRep.of σ :=
  (CategoryTheory.forget₂ (FDRep k G) (Rep k G)).preimageIso
    (Rep.mkIso (Representation.equivOfAsModuleLinearEquiv f))

/-- **The two notions of isomorphism agree on `FDRep k G`.** Two objects are isomorphic exactly when
the representations they carry are equivalent, so a classification of representations up to
equivalence is a classification of the objects of `FDRep k G` up to isomorphism. -/
theorem nonempty_fdRepIso_iff {X Y : FDRep k G} :
    Nonempty (X ≅ Y) ↔ Nonempty (_root_.Representation.Equiv X.ρ Y.ρ) :=
  by
    constructor
    · rintro ⟨i⟩
      have e := _root_.Representation.equivOfIso
        ((CategoryTheory.forget₂ (FDRep k G) (Rep k G)).mapIso i)
      -- Transport the equivalence along the forgetful functor's representation comparison.
      rw [FDRep.forget₂_ρ, FDRep.forget₂_ρ] at e
      exact ⟨e⟩
    · rintro ⟨φ⟩
      have i := fdRepIsoOfAsModuleLinearEquiv
        (Representation.asModuleLinearEquivOfEquiv φ)
      -- `FDRep.of_ρ_eq_self` records the definitional object identifications here.
      rw [FDRep.of_ρ_eq_self, FDRep.of_ρ_eq_self] at i
      exact ⟨i⟩

/-- **The module-finite representation classes carried by two subrepresentations agree
exactly when their associated group-algebra submodules are linearly equivalent.** -/
theorem toSkeleton_fdRepOf_toRepresentation_eq_iff
    {K X : Type u} [CommRing K] [AddCommGroup X] [Module K X]
    {π : _root_.Representation K G X} (S T : Subrepresentation π)
    [Module.Finite K S.toSubmodule] [Module.Finite K T.toSubmodule] :
    toSkeleton (FDRep.of S.toRepresentation) = toSkeleton (FDRep.of T.toRepresentation) ↔
      Nonempty (S.asSubmodule ≃ₗ[K[G]] T.asSubmodule) := by
  rw [toSkeleton_eq_toSkeleton_iff, nonempty_fdRepIso_iff,
    Representation.nonempty_equiv_iff]
  exact Nonempty.congr
    (fun e => (S.asModuleEquivAsSubmodule).symm.trans e |>.trans
      T.asModuleEquivAsSubmodule)
    (fun e => S.asModuleEquivAsSubmodule.trans e |>.trans
      T.asModuleEquivAsSubmodule.symm)

end TauCeti
