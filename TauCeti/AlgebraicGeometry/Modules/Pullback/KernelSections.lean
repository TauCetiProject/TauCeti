/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Kernels of global sections of a flat pullback on affine schemes

Let `φ : A ⟶ B` be a flat ring map and `f : M ⟶ N` a morphism of quasi-coherent modules on
`Spec A`. The global sections of the pullbacks along `Spec φ` are the base changes
`B ⊗_A Γ(M)` and `B ⊗_A Γ(N)` (`CommRingCat.Hom.moduleSpecΓPullbackIso`), and base change along a
flat map is exact. Hence every global section of `(Spec φ)^* M` killed by `(Spec φ)^* f` is a
`B`-linear combination of pullbacks of global sections of `M` killed by `f`
(`CommRingCat.Hom.mem_span_pullbackSections_of_flat`). Without flatness this fails: for
`φ : k[t] → k`, `t ↦ 0`, and `f` multiplication by `t` on the structure sheaf, the pullback of
`f` is zero while `f` is injective on global sections.

## Main results

* `CommRingCat.Hom.mem_span_pullbackSections_of_flat`: the kernel of the global sections of a
  flat pullback is spanned by pullbacks of the kernel of the global sections.
* `CommRingCat.Hom.mem_span_pullbackSections_of_flat_of_eq`: the same result for a scheme
  morphism identified with `Spec.map φ` by an equality.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped ChangeOfRings TensorProduct

universe u

namespace CommRingCat.Hom

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

/-- **Kernels of global sections commute with flat pullback on affine schemes.** For a flat ring
map `φ : A ⟶ B` and a morphism `f : M ⟶ N` of quasi-coherent modules on `Spec A`, every global
section of `(Spec φ)^* M` killed by `(Spec φ)^* f` is a `B`-linear combination of pullbacks of
global sections of `M` killed by `f`. -/
theorem mem_span_pullbackSections_of_flat (hφ : φ.hom.Flat) {M N : (Spec A).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N)
    (y : moduleSpecΓFunctor.obj ((pullback (Spec.map φ)).obj M))
    (hy : moduleSpecΓFunctor.map ((pullback (Spec.map φ)).map f) y = 0) :
    y ∈ Submodule.span B (Set.range (α := moduleSpecΓFunctor.obj ((pullback (Spec.map φ)).obj M))
      fun x : LinearMap.ker (moduleSpecΓFunctor.map f).hom ↦
        (Spec.map φ).pullbackSections M ⊤ x.val) := by
  obtain ⟨w, rfl⟩ : ∃ w, (moduleSpecΓPullback φ).app M w = y :=
    ⟨(φ.moduleSpecΓPullbackIso M).inv y, by
      rw [← moduleSpecΓPullbackIso_hom, ← ModuleCat.comp_apply, Iso.inv_hom_id,
        ModuleCat.id_apply]⟩
  have hw : (ModuleCat.extendScalars φ.hom).map (moduleSpecΓFunctor.map f) w = 0 := by
    have : IsIso ((moduleSpecΓPullback φ).app N) := isIso_moduleSpecΓPullback_app φ N
    apply (ConcreteCategory.bijective_of_isIso ((moduleSpecΓPullback φ).app N)).1
    have h := congr($((moduleSpecΓPullback φ).naturality f) w)
    simp only [Functor.comp_map, ModuleCat.comp_apply] at h
    rw [map_zero]
    exact h.trans hy
  -- Base change along the flat map `φ` keeps `ker Γ(f) → Γ(M) → Γ(N)` exact. `φ.hom.Flat` is by
  -- definition `Module.Flat A B` for the `A`-module structure on `B` given by `φ.hom`, which is the
  -- module structure of `B` with scalars restricted along `φ.hom`.
  have : Module.Flat A ((ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B)) := hφ
  have hex := Module.Flat.lTensor_exact ((ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B))
    (LinearMap.exact_subtype_ker_map (moduleSpecΓFunctor.map f).hom)
  obtain ⟨v, rfl⟩ := (hex w).1 hw
  clear hy hw hex this
  -- Equip pullback sections with the restricted action to use the base-change range formula.
  let := φ.hom.toAlgebra
  let : Module A ((pullback (Spec.map φ) ⋙ moduleSpecΓFunctor).obj M) :=
    Module.compHom _ φ.hom
  let : IsScalarTower A B ((pullback (Spec.map φ) ⋙ moduleSpecΓFunctor).obj M) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let l := (LinearMap.liftBaseChangeEquiv B).symm
    (((moduleSpecΓPullback φ).app M).hom.comp
      ((LinearMap.ker (moduleSpecΓFunctor.map f).hom).subtype.baseChange B))
  have hl : ((moduleSpecΓPullback φ).app M).hom.comp
      ((LinearMap.ker (moduleSpecΓFunctor.map f).hom).subtype.baseChange B) =
      l.liftBaseChange B := ((LinearMap.liftBaseChangeEquiv B).apply_symm_apply _).symm
  have hv : ((moduleSpecΓPullback φ).app M)
      (LinearMap.lTensor _ (LinearMap.ker (moduleSpecΓFunctor.map f).hom).subtype v) ∈
      LinearMap.range (l.liftBaseChange B) := by
    rw [← hl]
    -- The underlying linear map of the base-changed inclusion is `lTensor`.
    exact ⟨v, rfl⟩
  rw [LinearMap.range_liftBaseChange] at hv
  refine (Submodule.span_mono ?_) hv
  rintro z ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  exact (Scheme.Hom.pullbackSections_apply _ _ _ _).trans
    ((moduleSpecΓFunctor_map_apply _ _).symm.trans
      ((moduleSpecΓPullback_app_one_tmul φ M k.val).symm.trans (by
        -- The inverse scalar-extension equivalence evaluates at `1 ⊗ k`, and base change
        -- of the kernel inclusion sends this to `1 ⊗ k.val` by definition.
        rfl)))

/-- **Kernels of global sections commute with a flat pullback identified with `Spec φ`.**
This form of `mem_span_pullbackSections_of_flat` transports the pullback modules and their sections
along an equality `Spec.map φ = g`, so the section and its kernel condition can be stated
over `g`. -/
theorem mem_span_pullbackSections_of_flat_of_eq (hφ : φ.hom.Flat) {g : Spec B ⟶ Spec A}
    (hg : Spec.map φ = g) {M N : (Spec A).Modules}
    [hM : M.IsQuasicoherent] [hN : N.IsQuasicoherent] (f : M ⟶ N)
    (y : moduleSpecΓFunctor.obj ((pullback g).obj M))
    (hy : moduleSpecΓFunctor.map ((pullback g).map f) y = 0) :
    y ∈ Submodule.span B
      (Set.range (α := moduleSpecΓFunctor.obj ((pullback g).obj M))
        fun x : LinearMap.ker (moduleSpecΓFunctor.map f).hom ↦ g.pullbackSections M ⊤ x.val) := by
  subst hg
  exact φ.mem_span_pullbackSections_of_flat hφ f y hy

end CommRingCat.Hom
