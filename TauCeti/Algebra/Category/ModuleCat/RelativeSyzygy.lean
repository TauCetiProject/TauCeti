/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.RingTheory.RelativeSyzygy
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The functor of relative syzygies

Let `B` be a commutative algebra over a commutative ring `A`. For a `B`-module `N`, the kernel
`Z(N)` of the action map `B ⊗[A] N → N` is the relative syzygy `TauCeti.relativeSyzygy A B N`. This
file makes `N ↦ Z(N)` a right exact endofunctor of the category of `B`-modules, exact when `B` is
flat over `A`, and places it in the functorial short exact sequence

`0 → Z(N) → B ⊗[A] N → N → 0`.

The connecting class of the sequence, in `Ext¹(N, Z(N))`, shifts degrees in `Ext` functorially in
`N`. When `Z` is exact, the connecting classes commute up to sign with arbitrary `Ext` classes.

Modules in `ModuleCat B` are viewed as `A`-modules through `A → B`, by the local instance
`ModuleCat.moduleOfAlgebra`.

## Main definitions

* `TauCeti.relativeTensorFunctor A B`: the functor `N ↦ B ⊗[A] N`.
* `TauCeti.relativeSyzygyFunctor A B`: the functor `N ↦ Z(N)`.
* `TauCeti.relativeSyzygyShortComplex A B`: the sequence above, as a short complex of functors.
* `TauCeti.relativeSyzygyExtClass A B N`: its connecting class in `Ext¹(N, Z(N))`.

## Main results

* `TauCeti.relativeSyzygyShortComplex_shortExact`: the sequence is short exact.
* `TauCeti.mk₀_comp_relativeSyzygyExtClass`: the connecting class is natural in `N`.
-/

public section

universe w u v

open CategoryTheory Limits Abelian TensorProduct Function

namespace TauCeti

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-- The functor `N ↦ B ⊗[A] N` on `B`-modules. It is isomorphic to restriction followed by extension
of scalars along `A → B`; here `A` acts on `B` by the given algebra structure, whereas in
`ModuleCat.extendScalars` it acts by multiplication through the ring homomorphism `A → B`. -/
@[expose, simps]
noncomputable def relativeTensorFunctor : ModuleCat.{v} B ⥤ ModuleCat.{v} B where
  obj N := .of B (B ⊗[A] N)
  map f := ModuleCat.ofHom ((f.hom.restrictScalars A).baseChange B)

/-- The functor sending a `B`-module `N` to its relative syzygy over `A`, the kernel of
`B ⊗[A] N → N`. -/
@[expose, simps]
noncomputable def relativeSyzygyFunctor : ModuleCat.{v} B ⥤ ModuleCat.{v} B where
  obj N := .of B (relativeSyzygy A B N)
  map f := ModuleCat.ofHom (relativeSyzygyMap A f.hom)
  map_id _ := by rw [ModuleCat.hom_id, relativeSyzygyMap_id, ModuleCat.ofHom_id]
  map_comp f g := by
    ext1
    simp [relativeSyzygyMap_comp]

instance : (relativeSyzygyFunctor A B).Additive where
  map_add {_ _ f g} := by
    rw [relativeSyzygyFunctor_map, relativeSyzygyFunctor_map, relativeSyzygyFunctor_map,
      ModuleCat.hom_add, relativeSyzygyMap_add]
    exact ModuleCat.ofHom_add _ _

/-- Relative syzygies preserve short exact sequences on the right. -/
private theorem exact_map_relativeSyzygyFunctor {S : ShortComplex (ModuleCat.{v} B)}
    (hS : S.ShortExact) : (S.map (relativeSyzygyFunctor A B)).Exact :=
  -- The maps of this complex are by definition `relativeSyzygyMap A` of the maps of `S`; the two
  -- instances below use the same identification.
  ModuleCat.shortComplex_exact _ <| relativeSyzygyMap_exact
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)
    hS.moduleCat_surjective_g

/-- The functor of relative syzygies is right exact. -/
instance : PreservesFiniteColimits (relativeSyzygyFunctor A B) := by
  refine ((relativeSyzygyFunctor A B).preservesFiniteColimits_tfae.out 1 4).1 fun S hS ↦ ?_
  exact ⟨exact_map_relativeSyzygyFunctor A B hS,
    (ModuleCat.epi_iff_surjective _).2 (relativeSyzygyMap_surjective hS.moduleCat_surjective_g)⟩

/-- For `B` flat over `A`, the functor of relative syzygies is left exact. -/
instance [Module.Flat A B] : PreservesFiniteLimits (relativeSyzygyFunctor A B) := by
  refine ((relativeSyzygyFunctor A B).preservesFiniteLimits_tfae.out 1 4).1 fun S hS ↦ ?_
  exact ⟨exact_map_relativeSyzygyFunctor A B hS,
    (ModuleCat.mono_iff_injective _).2 (relativeSyzygyMap_injective hS.moduleCat_injective_f)⟩

/-- The sequence `0 → Z(N) → B ⊗[A] N → N → 0`, functorially in the `B`-module `N`. -/
@[expose, simps]
noncomputable def relativeSyzygyShortComplex :
    ShortComplex (ModuleCat.{v} B ⥤ ModuleCat.{v} B) where
  -- A composite in `ModuleCat B` is by definition given by the composite of the linear maps, so the
  -- naturality squares and `zero` are the identities of linear maps proved for `relativeSyzygy`.
  X₁ := relativeSyzygyFunctor A B
  X₂ := relativeTensorFunctor A B
  X₃ := 𝟭 _
  f :=
    { app N := ModuleCat.ofHom (relativeSyzygy A B N).subtype
      naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext <| coe_relativeSyzygyMap f.hom }
  g :=
    { app N := ModuleCat.ofHom ((LinearMap.id : N →ₗ[A] N).liftBaseChange B)
      naturality _ _ f := by
        ext1
        exact LinearMap.liftBaseChange_comp_baseChange B (f' := f.hom)
          (by rw [LinearMap.id_comp, LinearMap.comp_id]) }
  zero := NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    mem_relativeSyzygy.1 x.property

/-- The sequence `0 → Z(N) → B ⊗[A] N → N → 0` is exact. -/
theorem relativeSyzygyShortComplex_shortExact (N : ModuleCat.{v} B) :
    ((relativeSyzygyShortComplex A B).map ((evaluation _ _).obj N)).ShortExact :=
  -- The maps of this complex are by definition the inclusion of `Z(N)` and the action map.
  ModuleCat.shortComplex_shortExact _ (exact_subtype_relativeSyzygy A B N)
    Subtype.val_injective
    (LinearMap.liftBaseChange_surjective B (l := (LinearMap.id : N →ₗ[A] N)) surjective_id)

variable [HasExt.{w} (ModuleCat.{v} B)]

/-- The connecting class in `Ext¹(N, Z(N))` of the sequence `0 → Z(N) → B ⊗[A] N → N → 0`. -/
noncomputable def relativeSyzygyExtClass (N : ModuleCat.{v} B) :
    Ext.{w} N ((relativeSyzygyFunctor A B).obj N) 1 :=
  (relativeSyzygyShortComplex_shortExact A B N).extClass

/-- The class in `Ext¹(N, Z(N))` is the connecting class of `relativeSyzygyShortComplex A B` at
`N`. -/
theorem relativeSyzygyExtClass_def (N : ModuleCat.{v} B) :
    relativeSyzygyExtClass.{w} A B N = (relativeSyzygyShortComplex_shortExact A B N).extClass :=
  (rfl)

/-- The class in `Ext¹(N, Z(N))` is natural in `N`. -/
theorem mk₀_comp_relativeSyzygyExtClass {N N' : ModuleCat.{v} B} (f : N ⟶ N') :
    (Ext.mk₀ f).comp (relativeSyzygyExtClass.{w} A B N') (zero_add 1) =
      (relativeSyzygyExtClass A B N).comp (Ext.mk₀ ((relativeSyzygyFunctor A B).map f))
        (add_zero 1) := by
  rw [relativeSyzygyExtClass_def, relativeSyzygyExtClass_def]
  have h := (relativeSyzygyShortComplex_shortExact A B N).extClass_naturality
    (relativeSyzygyShortComplex_shortExact A B N')
    ((relativeSyzygyShortComplex A B).mapNatTrans ((evaluation _ _).map f))
  rw [ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₃, evaluation_map_app,
    evaluation_map_app] at h
  -- `X₁` and `X₃` of `relativeSyzygyShortComplex A B` are by definition `relativeSyzygyFunctor A B`
  -- and `𝟭 _`.
  exact h.symm

end TauCeti
