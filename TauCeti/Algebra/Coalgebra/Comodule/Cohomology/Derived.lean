/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Resolution
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.CategoryTheory.Abelian.AcyclicResolution

/-!
# Hochschild cohomology computes the right derived functors of the invariants

Let `H` be a bialgebra over a commutative ring `R`, flat as an `R`-module. The category of right
`H`-comodules is abelian with enough injectives, and the invariants `M ↦ Mᴴ = {m | ρ m = m ⊗ 1}`
form an additive functor `ComoduleCat.fixedFunctor` to `R`-modules. This file proves that its
right derived functors are the Hochschild cohomology of comodules:

`Rⁿ(-)ᴴ ≅ Hⁿ(H, -)` (`rightDerivedFixedFunctorIso`),

naturally in the comodule. When `H = O(G)` is the coordinate algebra of a flat affine group scheme
`G`, these are the rational cohomology groups `Hⁿ(G, M)` (Jantzen, I.4.14–4.16).

The proof computes the derived functors with the cobar resolution `M → M ⊗ H → M ⊗ H^⊗2 → ⋯`,
using `CategoryTheory.Functor.rightDerivedIsoOfResolution`. The class of comodules with vanishing
positive Hochschild cohomology is adapted to the invariants: it contains the injective and the
cofree comodules, it is closed under cokernels of monomorphisms by the long exact sequence, and
the invariants are exact on its short exact sequences, since `H⁰ = (-)ᴴ` and `H¹` of the kernel
vanishes. The invariants of the cobar resolution are the Hochschild complex
(`cochainComplexIsoFixedCobarResolution`): the invariants of a cofree comodule `N ⊗ H` are the
tensors `n ⊗ 1`, on which the differential of the resolution is the Hochschild differential.

The comodules live in the universe of the bialgebra, as in the Hochschild complex. For the derived
functors this universe contains that of the ring, so that the category of comodules has enough
injectives.

## Main declarations

* `TauCeti.ComoduleCat.fixedFunctor`: the invariants functor `M ↦ Mᴴ`.
* `TauCeti.Comodule.Cohomology.cochainComplexFunctorIsoFixedCobarResolution`: the invariants of the
  cobar resolution are the Hochschild complex.
* `TauCeti.Comodule.Cohomology.rightDerivedFixedFunctorIso`: `Rⁿ(-)ᴴ ≅ Hⁿ(H, -)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§2.10, 4.2, 4.14–4.16.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

/-! ### The invariants functor -/

namespace TauCeti.ComoduleCat

universe u v w

variable (R : Type u) [CommRing R] (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [One C]

/-- The invariants `M ↦ Mᴴ = {m | ρ m = m ⊗ 1}` of comodules, as a functor to modules. A comodule
morphism acts on invariants by restriction. -/
-- Exposed so that the value on a comodule `M` is, by definition, the module of invariants of `M`.
@[expose, simps obj]
noncomputable def fixedFunctor : ComoduleCat.{u, v, w} R C ⥤ ModuleCat.{w} R where
  obj M := ModuleCat.of R (Comodule.fixedSubcomodule R C M)
  map f := ModuleCat.ofHom (Comodule.Hom.fixedMap f)
  map_id M := ModuleCat.hom_ext (Comodule.Hom.fixedMap_id (R := R) (C := C) (M := M))
  map_comp f g := ModuleCat.hom_ext (Comodule.Hom.fixedMap_comp g f)

/-- The invariants functor acts on morphisms by restriction to invariants. -/
@[simp]
theorem fixedFunctor_map_hom {M N : ComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    ((fixedFunctor R C).map f).hom = Comodule.Hom.fixedMap f :=
  (rfl)

/-- The invariants functor is additive. -/
instance : (fixedFunctor.{u, v, w} R C).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (Comodule.Hom.fixedMap_add f g)

end TauCeti.ComoduleCat

namespace TauCeti.Comodule.Cohomology

universe u v

variable (R : Type u) [CommRing R]

attribute [local instance] cofree

/-! ### The invariants of the cobar resolution -/

section Invariants

variable (H : Type v) [Ring H] [Bialgebra R H] (M : ComoduleCat.{u, v, v} R H)

/-- The invariants of the cofree term `Cⁿ(H, M) ⊗ H` of the cobar resolution are the tensors
`x ⊗ 1`. The additive group structure of the invariants is that of the bundled comodule. -/
private noncomputable def cobarResolutionFixedEquiv (n : ℕ) :
    ((cochainComplexFunctor R H).obj M).X n ≃ₗ[R]
      (((ComoduleCat.fixedFunctor R H).mapHomologicalComplex _).obj
        ((cobarResolution R H).obj M)).X n :=
  cofreeFixedEquiv R H (cochains R H M n)

/-- The invariants of the cobar resolution of `M` are the Hochschild complex of `M`: the
invariants of the cofree term `Cⁿ(H, M) ⊗ H` are the tensors `x ⊗ 1`, on which the differential
of the resolution is the Hochschild differential. -/
noncomputable def cochainComplexIsoFixedCobarResolution :
    (cochainComplexFunctor R H).obj M ≅
      ((ComoduleCat.fixedFunctor R H).mapHomologicalComplex _).obj ((cobarResolution R H).obj M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (cobarResolutionFixedEquiv R H M n).toModuleIso) <| by
      rintro n _ rfl
      refine ModuleCat.hom_ext (Hom.fixedMap_comp_cofreeFixedEquiv
        (((cobarResolution R H).obj M).d n (n + 1))
        (((cochainComplexFunctor R H).obj M).d n (n + 1)).hom fun x ↦ ?_)
      rw [hom_cochainComplexFunctor_obj_d]
      -- Both sides are `d x ⊗ 1`, by `cobarResolutionD_tmul_one`.
      exact (cobarResolutionObj_d_apply R H M n (x ⊗ₜ 1)).trans
        (cobarResolutionD_tmul_one R H M n x)

/-- The identification of the Hochschild complex with the invariants of the cobar resolution is
natural in the comodule. -/
noncomputable def cochainComplexFunctorIsoFixedCobarResolution :
    cochainComplexFunctor R H ≅
      cobarResolution R H ⋙ (ComoduleCat.fixedFunctor R H).mapHomologicalComplex _ :=
  NatIso.ofComponents (cochainComplexIsoFixedCobarResolution R H) fun {M N} f ↦ by
    ext n : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    refine ModuleCat.hom_ext ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, hom_cochainComplexFunctor_map_f]
    -- A comodule morphism acts on `x ⊗ 1` through its action on the coefficient `x`.
    refine (Hom.fixedMap_comp_cofreeFixedEquiv ((cobarResolutionMap f).f n) (cochainsMap f n)
      fun x ↦ ?_).symm
    rw [cobarResolutionMap_f]
    exact (Hom.cofreeMap_apply (cochainsMap f n) (x ⊗ₜ 1)).trans
      (LinearMap.rTensor_tmul H (cochainsMap f n) 1 x)

end Invariants

/-! ### The derived functors of the invariants -/

section Derived

variable (H : Type (max u v)) [Ring H] [Bialgebra R H]

/-- The comodules with vanishing Hochschild cohomology in positive degrees. -/
private def IsAcyclic : ObjectProperty (ComoduleCat.{u, max u v, max u v} R H) :=
  fun M ↦ ∀ n, IsZero (cohomology R H M (n + 1))

private instance : (IsAcyclic R H).IsClosedUnderIsomorphisms where
  of_iso e h n := (h n).of_iso ((cohomologyFunctor R H (n + 1)).mapIso e).symm

/-- A bundled cofree comodule is acyclic. -/
private theorem isAcyclic_cofree (N : Type (max u v)) [AddCommGroup N] [Module R N] :
    IsAcyclic R H (ComoduleCat.of R H (N ⊗[R] H)) := fun n ↦ by
  -- The bundled comodule carries the additive group structure obtained from its module
  -- structure; it is that of the tensor product, as both have the same addition.
  convert isZero_cohomology_succ_cofree R H N n using 2
  exact AddCommGroup.ext rfl

variable [Module.Flat R H]

/-- The cokernel of a monomorphism between acyclic comodules is acyclic, by the long exact
sequence. -/
private theorem isAcyclic_X₃ (S : ShortComplex (ComoduleCat.{u, max u v, max u v} R H))
    (hS : S.ShortExact) (h₁ : IsAcyclic R H S.X₁) (h₂ : IsAcyclic R H S.X₂) :
    IsAcyclic R H S.X₃ := fun n ↦
  (mapShortComplex₃_exact hS (i := n + 1) (j := n + 2) rfl).isZero_X₂
    ((h₂ n).eq_of_src _ _) ((h₁ (n + 1)).eq_of_tgt _ _)

/-- The invariants are exact on a short exact sequence whose kernel has vanishing first Hochschild
cohomology: an invariant of the quotient lifts, since its connecting image vanishes. -/
private theorem shortExact_map_fixedFunctor
    (S : ShortComplex (ComoduleCat.{u, max u v, max u v} R H)) (hS : S.ShortExact)
    (h₁ : IsZero (cohomology R H S.X₁ 1)) :
    (S.map (ComoduleCat.fixedFunctor R H)).ShortExact := by
  have hfg : Function.Exact S.f S.g := S.comoduleCat_exact_iff_function_exact.1 hS.exact
  have hf : Function.Injective S.f := hS.comoduleCat_injective_f
  refine ModuleCat.shortComplex_shortExact _ (fun y ↦ ⟨fun hy ↦ ?_, ?_⟩)
    (Hom.fixedMap_injective _ hf) fun z ↦ ?_
  · have hy' : S.g y.val = 0 :=
      (Hom.fixedMap_apply S.g y).symm.trans (congrArg Subtype.val hy)
    obtain ⟨x, hx⟩ := (hfg y.val).1 hy'
    have hxf : x ∈ fixedSubcomodule R H S.X₁ :=
      (Hom.mem_fixedSubcomodule_iff_of_injective S.f hf x).1 (hx ▸ y.property)
    exact ⟨⟨x, hxf⟩, Subtype.ext ((Hom.fixedMap_apply S.f ⟨x, hxf⟩).trans hx)⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (((Hom.fixedMap_apply S.g _).trans
      (congrArg S.g (Hom.fixedMap_apply S.f x))).trans ((hfg _).2 ⟨x.val, rfl⟩))
  · exact (δ_zero_eq_zero_iff hS z).1 ((ModuleCat.subsingleton_of_isZero h₁).elim _ _)

/-- **Hochschild cohomology computes the derived functors of the invariants.** For a flat
bialgebra `H`, the right derived functors of the invariants `M ↦ Mᴴ` on `H`-comodules are the
Hochschild cohomology `Hⁿ(H, -)`, naturally in the comodule. For the coordinate algebra of a flat
affine group scheme these are its rational cohomology groups. -/
noncomputable def rightDerivedFixedFunctorIso (n : ℕ) :
    (ComoduleCat.fixedFunctor R H).rightDerived n ≅ cohomologyFunctor R H n :=
  (ComoduleCat.fixedFunctor R H).rightDerivedIsoOfResolution (IsAcyclic R H)
      (fun Y _ k ↦ isZero_cohomology_succ_of_injective R H Y k)
      (isAcyclic_X₃ R H) (fun S hS h₁ _ ↦ shortExact_map_fixedFunctor R H S hS (h₁ 0))
      (cobarResolution R H) (toCobarResolution R H)
      (fun M n ↦ isAcyclic_cofree R H (cochains R H M n)) n ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (cochainComplexFunctorIsoFixedCobarResolution R H).symm
      (HomologicalComplex.homologyFunctor _ _ n)

end Derived

end TauCeti.Comodule.Cohomology
