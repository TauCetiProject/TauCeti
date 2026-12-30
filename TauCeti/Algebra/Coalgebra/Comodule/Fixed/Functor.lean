/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
import TauCeti.Algebra.Coalgebra.Comodule.Inverse
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The functor of comodule invariants

The fixed submodule of a right comodule is functorial in comodule morphisms.
`TauCeti.ComoduleCat.fixedFunctor` bundles this construction as an additive functor to
`R`-modules; its action on vectors is restriction of the original comodule morphism.
Over a flat coalgebra, invariants are left exact: the functor preserves finite limits. In
particular the restriction of a bijective comodule morphism to invariants is bijective; this needs
no flatness (`TauCeti.Comodule.Hom.fixedMap_bijective`).
-/

public section

open CategoryTheory
open scoped TensorProduct

/-- A bijective comodule morphism induces a bijective map on invariants. -/
theorem TauCeti.Comodule.Hom.fixedMap_bijective {R C M N : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [One C] [AddCommMonoid M] [Module R M]
    [Comodule R C M] [AddCommMonoid N] [Module R N] [Comodule R C N] (f : Hom R C M N)
    (hf : Function.Bijective f) : Function.Bijective f.fixedMap :=
  Function.bijective_iff_has_inverse.mpr ⟨(f.inverse hf).fixedMap,
    fun m ↦ Subtype.ext (by simp), fun n ↦ Subtype.ext (by simp)⟩

namespace TauCeti.ComoduleCat

universe u v w

variable (R : Type u) [CommRing R] (H : Type v)
  [AddCommMonoid H] [Module R H] [Coalgebra R H] [One H]

/-- The invariants `M ↦ Mᴴ = {m | ρ m = m ⊗ 1}` of right `H`-comodules, as a functor to
`R`-modules. A comodule morphism acts by restriction. -/
-- Exposed so that its value on a comodule unfolds to the module of invariants in the statements of
-- downstream files.
@[expose, simps obj]
noncomputable def fixedFunctor : ComoduleCat.{u, v, w} R H ⥤ ModuleCat.{w} R where
  obj M := ModuleCat.of R (Comodule.fixedSubcomodule R H M)
  map f := ModuleCat.ofHom (Comodule.Hom.fixedMap f)
  map_id _ := ModuleCat.hom_ext (Comodule.Hom.fixedMap_id)
  map_comp f g := ModuleCat.hom_ext (Comodule.Hom.fixedMap_comp g f)

/-- The functor of invariants acts on a comodule morphism by its restriction to invariant
vectors, `TauCeti.Comodule.Hom.fixedMap`. -/
theorem fixedFunctor_map_hom_apply {M N : ComoduleCat.{u, v, w} R H} (f : M ⟶ N)
    (m : (fixedFunctor R H).obj M) :
    ((fixedFunctor R H).map f).hom m = Comodule.Hom.fixedMap f m :=
  -- `(fixedFunctor R H).map f` is `ModuleCat.ofHom f.fixedMap` by definition.
  rfl

/-- On invariant vectors, the functor of invariants acts by the original morphism. -/
@[simp]
theorem coe_fixedFunctor_map_hom_apply {M N : ComoduleCat.{u, v, w} R H} (f : M ⟶ N)
    (m : (fixedFunctor R H).obj M) :
    Subtype.val (((fixedFunctor R H).map f).hom m) = f (Subtype.val m) :=
  -- `(fixedFunctor R H).map f` is `ModuleCat.ofHom f.fixedMap` by definition.
  Comodule.Hom.fixedMap_apply f m

/-- The functor of invariants is additive. -/
instance : (fixedFunctor.{u, v, w} R H).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (by
    rw [coe_fixedFunctor_map_hom_apply, ModuleCat.hom_add, LinearMap.add_apply]
    -- Addition of invariant vectors is addition in the comodule.
    exact (ComoduleCat.add_apply R H f g x.val).trans (congrArg₂ (· + ·)
      (coe_fixedFunctor_map_hom_apply R H f x).symm (coe_fixedFunctor_map_hom_apply R H g x).symm)))

/-- Over a flat coalgebra, invariants preserve finite limits. Invariants in the kernel of a
morphism lift through a preceding monomorphism because tensoring with the coalgebra preserves
injectivity. No multiplicative compatibility of the distinguished element is required. -/
instance [Module.Flat R H] : Limits.PreservesFiniteLimits (fixedFunctor.{u, v, w} R H) := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2
  intro S hS
  have hf := hS.comoduleCat_injective_f
  have hm : Mono ((S.map (fixedFunctor R H)).f) :=
    (ModuleCat.mono_iff_injective _).2 (Comodule.Hom.fixedMap_injective S.f hf)
  refine ⟨?_, hm⟩
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
  -- An invariant of `M₂` in the kernel of `g` comes from `M₁`, and its preimage is invariant
  -- because `f` is injective and `H` is flat.
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hy' := congrArg Subtype.val hy
    rw [ShortComplex.map_g, ComoduleCat.coe_fixedFunctor_map_hom_apply] at hy'
    obtain ⟨x, hx⟩ := ((S.comoduleCat_exact_iff_function_exact).1 hS.exact y.val).1 hy'
    have hxfix : x ∈ Comodule.fixedSubcomodule R H S.X₁ :=
      (Comodule.Hom.mem_fixedSubcomodule_iff_of_injective S.f hf x).1 (hx ▸ y.property)
    exact ⟨⟨x, hxfix⟩, Subtype.ext
      ((ComoduleCat.coe_fixedFunctor_map_hom_apply R H S.f ⟨x, hxfix⟩).trans hx)⟩
  · rintro ⟨x, rfl⟩
    refine Subtype.ext ?_
    rw [ShortComplex.map_g, ShortComplex.map_f, ComoduleCat.coe_fixedFunctor_map_hom_apply,
      ComoduleCat.coe_fixedFunctor_map_hom_apply, ← ComoduleCat.comp_apply, S.zero]
    exact ComoduleCat.zero_apply R H _

end TauCeti.ComoduleCat
