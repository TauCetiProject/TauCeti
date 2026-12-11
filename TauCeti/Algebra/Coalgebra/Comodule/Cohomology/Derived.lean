/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Cofree
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Resolution
public import TauCeti.CategoryTheory.Abelian.AcyclicResolution
import Mathlib.Algebra.Group.Ext

/-!
# Hochschild cohomology computes the derived functors of invariants

Let `H` be a bialgebra over a commutative ring `R`, flat as an `R`-module. The invariants
`M ↦ Mᴴ = {m | ρ m = m ⊗ 1}` form a left exact functor from right `H`-comodules to `R`-modules
(`TauCeti.ComoduleCat.fixedFunctor`). Comodules over a flat coalgebra form an abelian category
with enough injectives, so this functor has right derived functors `Rⁿ(-)ᴴ`. For the coordinate
algebra `H = O(G)` of a flat affine group scheme these are the rational cohomology groups
`Hⁿ(G, M)`. This file identifies them with the cohomology of the Hochschild complex
`M → M ⊗ H → M ⊗ H ⊗ H → ⋯`:

`Rⁿ(-)ᴴ (M) ≅ Hⁿ(H, M)` (`TauCeti.Comodule.Cohomology.rightDerivedFixedFunctorIso`).

The proof follows Jantzen. The comodules with vanishing positive-degree Hochschild cohomology form
a class adapted to the invariants functor in the sense of
`TauCeti/CategoryTheory/Abelian/AcyclicResolution.lean`: it contains the cofree comodules, hence
the injective comodules, which are direct summands of cofree ones; the long exact sequence keeps it
closed under cokernels of monomorphisms; and it makes the invariants exact, the connecting map to
`H¹` being zero. The cobar resolution `M → M ⊗ H → M ⊗ H ⊗ H → ⋯` is a resolution of `M` by cofree
comodules, and its invariants are the Hochschild complex of `M`
(`TauCeti.Comodule.Cohomology.hochschildComplexIsoFixedCobarResolution`).

No flatness or finiteness is imposed on the coefficient comodule. The comodules, the coalgebra and
the base ring share one universe: this is where the category of comodules has enough injectives
and where the Hochschild cohomology functors are defined.

## Main definitions and results

* `TauCeti.ComoduleCat.fixedFunctor`: the invariants `M ↦ Mᴴ`, as an additive functor.
* `TauCeti.Comodule.Cohomology.hochschildComplexIsoFixedCobarResolution`: the invariants of the
  cobar resolution are the Hochschild complex.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_of_injective`: injective comodules have no
  positive-degree Hochschild cohomology.
* `TauCeti.Comodule.Cohomology.rightDerivedFixedFunctorIso`: `Rⁿ(-)ᴴ (M) ≅ Hⁿ(H, M)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§3.9, 4.2, 4.14–4.16.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti.ComoduleCat

universe u v w

variable (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]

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

/-- The invariants of the cofree comodule `N ⊗ H` are `N`, embedded as `n ↦ n ⊗ 1`
(`TauCeti.Comodule.cofreeFixedEquiv`). -/
noncomputable def fixedFunctorObjCofreeIso (N : Type (max v w)) [AddCommGroup N] [Module R N] :
    ModuleCat.of R N ≅ (fixedFunctor R H).obj (cofree R H N) :=
  LinearEquiv.toModuleIso
    (Comodule.cofreeFixedEquiv R H N : N ≃ₗ[R] (fixedFunctor R H).obj (cofree R H N))

/-- The identification of the invariants of a cofree comodule sends `n` to `n ⊗ 1`. -/
theorem coe_fixedFunctorObjCofreeIso_hom_apply (N : Type (max v w)) [AddCommGroup N]
    [Module R N] (n : N) :
    Subtype.val ((fixedFunctorObjCofreeIso R H N).hom.hom n) = n ⊗ₜ[R] (1 : H) :=
  -- The isomorphism is `ModuleCat.ofHom` of `cofreeFixedEquiv` by definition.
  Comodule.cofreeFixedEquiv_apply n

end TauCeti.ComoduleCat

namespace TauCeti.Comodule.Cohomology

universe u v w

section General

variable (R : Type u) [CommRing R] (H : Type v) [Ring H] [Bialgebra R H]

/-! ### The invariants of the cobar resolution -/

section CobarResolution

variable (M : Type (max v w)) [AddCommGroup M] [Module R M] [Comodule R H M]

/-- The invariants of the cobar resolution of `M` are the Hochschild complex of `M`: in degree
`n`, a Hochschild cochain `x` corresponds to the invariant `x ⊗ 1` of the cofree comodule on
the cochains (`TauCeti.Comodule.cofreeFixedEquiv`). -/
noncomputable def hochschildComplexIsoFixedCobarResolution :
    hochschildComplex.{u, v, w} R H M ≅
      ((ComoduleCat.fixedFunctor R H).mapHomologicalComplex _).obj
        (cobarResolution.{u, v, w} R H M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ComoduleCat.fixedFunctorObjCofreeIso R H (hochschildCochains.{u, v, w} R H M n))
    (by
      rintro n _ rfl
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : hochschildCochains.{u, v, w} R H M n) ↦
        Subtype.ext ?_)
      -- The cobar differential of `x ⊗ 1` is `d' x ⊗ 1 + (-1)ⁿ⁺¹ (x ⊗ 1 ⊗ 1)`, and the
      -- Hochschild differential of `x` is `d' x + (-1)ⁿ⁺¹ (x ⊗ 1)`.
      refine (ComoduleCat.coe_fixedFunctor_map_hom_apply R H _ _).trans ?_
      refine (congrArg _ (ComoduleCat.coe_fixedFunctorObjCofreeIso_hom_apply R H _ x)).trans
        (Eq.trans ?_ (ComoduleCat.coe_fixedFunctorObjCofreeIso_hom_apply R H _ _).symm)
      rw [cobarResolution_d, hochschildComplex_d]
      erw [ComoduleCat.hom_ofHom, cobarHom_apply]
      change cobarDifferential R H M (n + 1) (x ⊗ₜ[R] (1 : H)) =
        (hochschildDifferential R H M n x ⊗ₜ[R] (1 : H) : hochschildCochains R H M (n + 2))
      rw [cobarDifferential_succ_tmul, hochschildDifferential_apply_eq_cobarDifferential_add,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.assoc_symm_tmul,
        TensorProduct.add_tmul, TensorProduct.smul_tmul'])

end CobarResolution

/-! ### Comodules without positive-degree cohomology -/

attribute [local instance] cofree

/-- The Hochschild cohomology of a cofree comodule vanishes in positive degrees. -/
theorem isZero_cohomology_succ_cofree (N : Type v) [AddCommGroup N] [Module R N] (n : ℕ) :
    IsZero ((cohomologyFunctor R H (n + 1)).obj (ComoduleCat.cofree R H N)) := by
  -- The bundled cofree comodule carries the additive group structure of a comodule over a ring,
  -- which agrees with that of the tensor product `N ⊗ H` as both have the same addition.
  rw [cohomologyFunctor_obj]
  convert isZero_homology_hochschildComplex_cofree R H N n using 3
  exact AddCommGroup.ext rfl

variable [Module.Flat R H]

/-- An injective comodule over a flat bialgebra has no positive-degree Hochschild cohomology:
its coaction embeds it as a direct summand of the cofree comodule on its underlying module. -/
theorem isZero_cohomology_succ_of_injective (X : ComoduleCat.{u, v, v} R H) [Injective X]
    (n : ℕ) : IsZero (cohomology R H X (n + 1)) := by
  let η : X ⟶ ComoduleCat.cofree R H X :=
    ComoduleCat.ofHom (R := R) (C := H) (Hom.cofreeUnit (R := R) (C := H) X)
  have : Mono η := (forget₂ _ (ModuleCat.{v} R)).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2 (by exact coact_injective (R := R) (C := H) (M := X)))
  -- `η` is split by injectivity of `X`, so `Hⁿ⁺¹(X)` is a retract of `Hⁿ⁺¹(X ⊗ H) = 0`.
  have hsplit : η ≫ Injective.factorThru (𝟙 X) η = 𝟙 X := Injective.comp_factorThru _ _
  let F := cohomologyFunctor R H (n + 1)
  have h₀ : IsZero (F.obj (ComoduleCat.cofree R H X)) := isZero_cohomology_succ_cofree R H X n
  have h : 𝟙 (F.obj X) = 0 := by
    rw [← F.map_id, ← hsplit, F.map_comp, h₀.eq_of_tgt (F.map η) 0, zero_comp]
  exact (IsZero.iff_id_eq_zero _).2 h

/-- The class of comodules with vanishing positive-degree Hochschild cohomology. It is adapted to
the invariants functor, and contains the cofree and the injective comodules. -/
private def hochschildAcyclic : ObjectProperty (ComoduleCat.{u, v, v} R H) :=
  fun X ↦ ∀ n, IsZero (cohomology R H X (n + 1))

private instance : (hochschildAcyclic R H).IsClosedUnderIsomorphisms where
  of_iso e hX n := (hX n).of_iso ((cohomologyFunctor R H (n + 1)).mapIso e).symm

/-- In a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of comodules, if `M₁` and `M₂` have no
positive-degree Hochschild cohomology, neither has `M₃`. -/
private theorem hochschildAcyclic_X₃ (S : ShortComplex (ComoduleCat.{u, v, v} R H))
    (hS : S.ShortExact) (h₁ : hochschildAcyclic R H S.X₁) (h₂ : hochschildAcyclic R H S.X₂) :
    hochschildAcyclic R H S.X₃ := fun n ↦
  -- `Hⁿ⁺¹(M₂) ⟶ Hⁿ⁺¹(M₃) ⟶ Hⁿ⁺²(M₁)` is exact with zero ends.
  (mapShortComplex₃_exact hS (i := n + 1) rfl).isZero_X₂ ((h₂ n).eq_of_src _ _)
    ((h₁ (n + 1)).eq_of_tgt _ _)

/-- The invariants functor is exact on a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of
comodules over a flat bialgebra when `H¹(H, M₁) = 0`. -/
theorem shortExact_map_fixedFunctor (S : ShortComplex (ComoduleCat.{u, v, v} R H))
    (hS : S.ShortExact) (h₁ : IsZero (cohomology R H S.X₁ 1)) :
    (S.map (ComoduleCat.fixedFunctor R H)).ShortExact := by
  have hf := hS.comoduleCat_injective_f
  refine ModuleCat.shortComplex_shortExact _ ?_ (Hom.fixedMap_injective S.f hf) ?_
  · -- An invariant of `M₂` in the kernel of `g` comes from `M₁`, and its preimage is invariant
    -- because `f` is injective and `H` is flat.
    intro y
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hy' := congrArg Subtype.val hy
      rw [ShortComplex.map_g, ComoduleCat.coe_fixedFunctor_map_hom_apply] at hy'
      obtain ⟨x, hx⟩ := ((S.comoduleCat_exact_iff_function_exact).1 hS.exact y.val).1 hy'
      have hxfix : x ∈ fixedSubcomodule R H S.X₁ :=
        (Hom.mem_fixedSubcomodule_iff_of_injective S.f hf x).1 (hx ▸ y.property)
      exact ⟨⟨x, hxfix⟩, Subtype.ext
        ((ComoduleCat.coe_fixedFunctor_map_hom_apply R H S.f ⟨x, hxfix⟩).trans hx)⟩
    · rintro ⟨x, rfl⟩
      refine Subtype.ext ?_
      rw [ShortComplex.map_g, ShortComplex.map_f, ComoduleCat.coe_fixedFunctor_map_hom_apply,
        ComoduleCat.coe_fixedFunctor_map_hom_apply, ← ComoduleCat.comp_apply, S.zero]
      rfl
  · -- The obstruction to lifting an invariant of `M₃` lies in `H¹(H, M₁) = 0`.
    intro z
    have : Subsingleton (cohomology R H S.X₁ 1) := ModuleCat.isZero_iff_subsingleton.1 h₁
    exact (δ_zero_eq_zero_iff hS z).1 (Subsingleton.elim _ _)

end General

/-! ### The comparison -/

section Comparison

variable (R : Type u) [CommRing R] (H : Type u) [Ring H] [Bialgebra R H] [Module.Flat R H]
variable (M : Type u) [AddCommGroup M] [Module R M] [Comodule R H M]

/-- **Hochschild cohomology computes the derived functors of invariants.** For a comodule `M`
over a flat bialgebra `H`, the `n`-th right derived functor of the invariants `M ↦ Mᴴ` is the
Hochschild cohomology `Hⁿ(H, M)`. For the coordinate algebra of a flat affine group scheme `G`
this identifies the rational cohomology `Hⁿ(G, M)` with the cohomology of the complex of regular
cochains. The isomorphism is induced by the cobar resolution of `M`. -/
noncomputable def rightDerivedFixedFunctorIso (n : ℕ) :
    ((ComoduleCat.fixedFunctor R H).rightDerived n).obj (ComoduleCat.of R H M) ≅
      cohomology R H M n :=
  (ComoduleCat.fixedFunctor R H).rightDerivedObjIsoOfResolution (hochschildAcyclic R H)
      (fun X _ ↦ isZero_cohomology_succ_of_injective R H X)
      (hochschildAcyclic_X₃ R H)
      (fun S hS h₁ _ ↦ shortExact_map_fixedFunctor R H S hS (h₁ 0))
      (toCobarResolution.{u, u, u} R H M)
      (fun k n ↦ isZero_cohomology_succ_cofree R H (hochschildCochains.{u, u, u} R H M k) n) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (hochschildComplexIsoFixedCobarResolution R H M).symm

end Comparison

end TauCeti.Comodule.Cohomology
