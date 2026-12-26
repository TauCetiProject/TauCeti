/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Biduality
import TauCeti.Algebra.Coalgebra.Comodule.Finite.RightRigid
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.LinearAlgebra.Exact

/-!
# Filtrations of comodules with projective factors: duals and tensor products

Let `R` be a commutative Noetherian ring and let `H` be a Hopf algebra over `R` which is flat as a
module. Then the finitely generated `H`-comodules form an abelian category. This file treats finite
filtrations in this category whose factors are projective as modules over `R`. If `R` is a field,
every factor is projective.

An object with such a filtration is projective over `R`. Its dual has the filtration by the duals of
the factors, in the opposite order. If `H` is commutative, tensor products of two such objects are
filtered by the tensor products of the factors.

## Main results

* `TauCeti.FGComoduleCat.shortExact_dual`: the dual of a short exact sequence of comodules which are
  projective over `R` is short exact.
* `TauCeti.FGComoduleCat.projective_of_hasFiniteFlag`: a comodule filtered by projective modules is
  projective.
* `TauCeti.FGComoduleCat.hasFiniteFlag_dual`: if `M` is filtered by the `Θ i`, then `M*` is filtered
  by the `(Θ i)*`.
* `TauCeti.FGComoduleCat.hasFiniteFlag_dual_iff`: if `H` is commutative, then `M*` is filtered by
  the `Θ i` exactly when `M` is filtered by the `(Θ i)*`.
* `TauCeti.FGComoduleCat.hasFiniteFlag_dual_dual_iff`: if `H` is commutative, then `M*` is filtered
  by the `(Θ i)*` exactly when `M` is filtered by the `Θ i`.
* `TauCeti.FGComoduleCat.hasFiniteFlag_tensor`: filtrations of tensor products.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.2.7 and II.4.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TauCeti.FGComoduleCat

universe u v w

attribute [local instance] Comodule.dual

variable {R : Type u} {H : Type v} [CommRing R] [IsNoetherianRing R]

/-- The linear maps of a short exact sequence of comodules form a short exact sequence. -/
private theorem function_exact [AddCommGroup H] [Module R H] [Coalgebra R H] [Module.Flat R H]
    {S : ShortComplex (FGComoduleCat.{u, v, w} R H)} (hS : S.ShortExact) :
    Function.Injective S.f.hom.toLinearMap ∧
      Function.Exact S.f.hom.toLinearMap S.g.hom.toLinearMap ∧
      Function.Surjective S.g.hom.toLinearMap := by
  have := hS.mono_f
  have := hS.epi_g
  refine ⟨injective_of_mono S.f, ?_, surjective_of_epi S.g⟩
  -- The forgetful functor to modules sends a morphism to its underlying linear map, by definition.
  exact ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _ |>.mp
    (hS.map_of_exact (forget₂ (FGComoduleCat.{u, v, w} R H) (ModuleCat.{w} R))).exact

/-- An extension of comodules which are projective over `R` is projective over `R`. -/
private theorem projective_X₂ [AddCommGroup H] [Module R H] [Coalgebra R H] [Module.Flat R H]
    {S : ShortComplex (FGComoduleCat.{u, v, w} R H)} (hS : S.ShortExact)
    [Module.Projective R S.X₁] [Module.Projective R S.X₃] : Module.Projective R S.X₂ := by
  obtain ⟨hf, hfg, hg⟩ := function_exact hS
  obtain ⟨s, hs⟩ := Module.projective_lifting_property S.g.hom.toLinearMap LinearMap.id hg
  exact .of_equiv (((Function.Exact.splitSurjectiveEquiv hfg hf) ⟨s, hs⟩).val).symm

omit [IsNoetherianRing R] in
/-- A zero object is a trivial module. -/
private theorem subsingleton_of_isZero [AddCommGroup H] [Module R H] [Coalgebra R H]
    {Z : FGComoduleCat.{u, v, w} R H} (hZ : IsZero Z) : Subsingleton Z :=
  subsingleton_of_forall_eq 0 fun z ↦ by
    simpa using ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero Z).mp hZ) z

omit [IsNoetherianRing R] in
/-- A comodule isomorphic to one which is projective over `R` is projective over `R`. -/
private theorem projective_of_iso [AddCommGroup H] [Module R H] [Coalgebra R H]
    {X Y : FGComoduleCat.{u, v, w} R H} (e : X ≅ Y) [Module.Projective R Y] :
    Module.Projective R X :=
  have : Module.Projective R ((incl (R := R) (C := H)).obj Y) := ‹Module.Projective R Y›
  .of_equiv (ComoduleCat.isoToLinearEquiv (R := R) (C := H)
    ((incl (R := R) (C := H)).mapIso e)).symm

/-- A comodule with a finite filtration whose factors are among comodules `Θ i`, all projective over
`R`, is projective over `R`. -/
theorem projective_of_hasFiniteFlag [AddCommGroup H] [Module R H] [Coalgebra R H] [Module.Flat R H]
    {ι : Type*} {Θ : ι → FGComoduleCat.{u, v, w} R H} [∀ i, Module.Projective R (Θ i)]
    {M : FGComoduleCat.{u, v, w} R H}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure M) :
    Module.Projective R M := by
  refine hM.induction_on
    (motive := fun X : FGComoduleCat.{u, v, w} R H ↦ Module.Projective R X)
    (fun {Z} hZ ↦ ?_) fun {S} hS h₁ h₃ ↦ ?_
  · have := subsingleton_of_isZero hZ
    infer_instance
  · obtain ⟨_, ⟨i⟩, ⟨e⟩⟩ := h₃
    have := projective_of_iso e
    exact projective_X₂ ((ExactStructure.abelian_conflation S).mp hS)

section Dual

variable [Ring H] [HopfAlgebra R H] [Module.Flat R H]

/-- **The dual of a short exact sequence** `0 → X₁ → X₂ → X₃ → 0` of finitely generated comodules
which are projective over `R` is the short exact sequence `0 → X₃* → X₂* → X₁* → 0` of the
transposes. -/
theorem shortExact_dual {S : ShortComplex (FGComoduleCat.{u, v, w} R H)} (hS : S.ShortExact)
    [Module.Projective R S.X₁] [Module.Projective R S.X₂] [Module.Projective R S.X₃] :
    ∃ w : (ofHom S.g.hom.dualMap : dual R H S.X₃ ⟶ dual R H S.X₂) ≫
        (ofHom S.f.hom.dualMap : dual R H S.X₂ ⟶ dual R H S.X₁) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  obtain ⟨hg, hgf, hf⟩ := LinearMap.shortExact_dualMap_iff.mpr (function_exact hS)
  rw [← ofHom_dualMap_toLinearMap, ← ofHom_dualMap_toLinearMap] at hgf
  rw [← ofHom_dualMap_toLinearMap] at hg hf
  refine ⟨hom_ext_toLinearMap hgf.linearMap_comp_eq_zero, .mk' ?_
    (ConcreteCategory.mono_of_injective _ hg) (ConcreteCategory.epi_of_surjective _ hf)⟩
  rw [← ShortComplex.exact_map_iff_of_faithful _
    (forget₂ (FGComoduleCat.{u, v, max u w} R H) (ModuleCat.{max u w} R)),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  -- The forgetful functor to modules sends a morphism to its underlying linear map, by definition.
  exact hgf

variable {ι : Type*} {Θ : ι → FGComoduleCat.{u, v, w} R H} [∀ i, Module.Projective R (Θ i)]

/-- **The filtration of a dual.** If a comodule `M` has a finite filtration whose factors are among
the comodules `Θ i`, all projective over `R`, then the dual of `M` has a finite filtration whose
factors are among the duals of the `Θ i`. Here `M` is projective by
`TauCeti.FGComoduleCat.projective_of_hasFiniteFlag`. -/
theorem hasFiniteFlag_dual {M : FGComoduleCat.{u, v, w} R H} [Module.Projective R M]
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure M) :
    (ExactStructure.abelian _).hasFiniteFlag
      (ObjectProperty.ofObj fun i ↦ dual R H (Θ i)).isoClosure (dual R H M) := by
  suffices h : ∃ _ : Module.Projective R M, (ExactStructure.abelian _).hasFiniteFlag
      (ObjectProperty.ofObj fun i ↦ dual R H (Θ i)).isoClosure (dual R H M) from h.2
  refine hM.induction_on (motive := fun X : FGComoduleCat.{u, v, w} R H ↦
    ∃ _ : Module.Projective R X, (ExactStructure.abelian _).hasFiniteFlag
      (ObjectProperty.ofObj fun i ↦ dual R H (Θ i)).isoClosure (dual R H X))
    (fun {Z} hZ ↦ ?_) fun {S} hS ⟨_, h₁⟩ h₃ ↦ ?_
  · have := subsingleton_of_isZero hZ
    have : Subsingleton (Module.Dual R Z) := inferInstance
    exact ⟨inferInstance, ObjectProperty.prop_of_isZero _ ((IsZero.iff_id_eq_zero _).mpr
      (ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim (α := Module.Dual R Z) _ _))⟩
  · obtain ⟨_, ⟨i⟩, ⟨e⟩⟩ := h₃
    have := projective_of_iso e
    have hS' := (ExactStructure.abelian_conflation S).mp hS
    have := projective_X₂ hS'
    obtain ⟨w, hw⟩ := shortExact_dual hS'
    exact ⟨inferInstance, (ExactStructure.isExtensionClosed_hasFiniteFlag _ _).prop_X₂
      ((ExactStructure.abelian_conflation _).mpr hw)
      (ExactStructure.le_hasFiniteFlag _ _ _ ⟨_, ⟨i⟩, ⟨(dualMapIso e).symm⟩⟩) h₁⟩

end Dual

section Biduality

variable [CommRing H] [HopfAlgebra R H] [Module.Flat R H] {ι : Type*}
  {Θ : ι → FGComoduleCat.{u, v, max u w} R H} [∀ i, Module.Projective R (Θ i)]
  {M : FGComoduleCat.{u, v, max u w} R H} [Module.Projective R M]

/-- Factors may be replaced by their double duals. -/
private theorem hasFiniteFlag_dual_dual {X : FGComoduleCat.{u, v, max u w} R H}
    (hX : (ExactStructure.abelian _).hasFiniteFlag
      (ObjectProperty.ofObj fun i ↦ dual R H (dual R H (Θ i))).isoClosure X) :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X :=
  hX.of_factors fun i ↦ ExactStructure.le_hasFiniteFlag _ _ _
    ⟨_, ⟨i⟩, ⟨(dualDualIso.{u, v, w} (Θ i)).symm⟩⟩

/-- **Filtrations by duals.** Over a commutative Hopf algebra, a projective comodule `M` has a
finite filtration by the duals of the comodules `Θ i`, all projective over `R`, exactly when the
dual of `M` has one by the `Θ i`. -/
theorem hasFiniteFlag_dual_iff :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure (dual R H M) ↔
      (ExactStructure.abelian _).hasFiniteFlag
        (ObjectProperty.ofObj fun i ↦ dual R H (Θ i)).isoClosure M :=
  ⟨fun h ↦ ObjectProperty.prop_of_iso _ (dualDualIso.{u, v, w} M).symm (hasFiniteFlag_dual h),
    fun h ↦ hasFiniteFlag_dual_dual.{u, v, w} (hasFiniteFlag_dual h)⟩

/-- **Filtrations of a dual by duals.** Over a commutative Hopf algebra, the dual of a projective
comodule `M` has a finite filtration by the duals of the comodules `Θ i`, all projective over `R`,
exactly when `M` has one by the `Θ i`. -/
theorem hasFiniteFlag_dual_dual_iff :
    (ExactStructure.abelian _).hasFiniteFlag
        (ObjectProperty.ofObj fun i ↦ dual R H (Θ i)).isoClosure (dual R H M) ↔
      (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure M :=
  ⟨fun h ↦ hasFiniteFlag_dual_dual.{u, v, w} (hasFiniteFlag_dual_iff.{u, v, w}.mp h),
    hasFiniteFlag_dual⟩

end Biduality

section Tensor

variable [CommRing H] [HopfAlgebra R H] [Module.Flat R H]

omit [IsNoetherianRing R] [Module.Flat R H] in
/-- Tensoring on the left with a comodule which is projective over `R` is exact, because the
comodule has duals on both sides. -/
private theorem preserves_tensorLeft (X : FGComoduleCat.{u, v, u} R H) [Module.Projective R X] :
    PreservesFiniteLimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorLeft X) :=
  have : HasLeftDual X := BraidedCategory.hasLeftDualOfHasRightDual
  ⟨inferInstance, inferInstance⟩

omit [IsNoetherianRing R] [Module.Flat R H] in
/-- Tensoring on the right with a comodule which is projective over `R` is exact, because the
comodule has duals on both sides. -/
private theorem preserves_tensorRight (X : FGComoduleCat.{u, v, u} R H) [Module.Projective R X] :
    PreservesFiniteLimits (tensorRight X) ∧ PreservesFiniteColimits (tensorRight X) :=
  have : HasLeftDual X := BraidedCategory.hasLeftDualOfHasRightDual
  ⟨inferInstance, inferInstance⟩

/-- **The filtration of a tensor product.** Let `M` have a finite filtration by comodules `Θ i` and
let `N` have one by comodules `Ψ j`, all projective over `R`. If each `Θ i ⊗ Ψ j` has a finite
filtration with factors in `P`, then so does `M ⊗ N`. -/
theorem hasFiniteFlag_tensor {ι κ : Type*} {Θ : ι → FGComoduleCat.{u, v, u} R H}
    {Ψ : κ → FGComoduleCat.{u, v, u} R H} [∀ i, Module.Projective R (Θ i)]
    [∀ j, Module.Projective R (Ψ j)] {P : ObjectProperty (FGComoduleCat.{u, v, u} R H)}
    {M N : FGComoduleCat.{u, v, u} R H}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure N)
    (h : ∀ i j, (ExactStructure.abelian _).hasFiniteFlag P (Θ i ⊗ Ψ j)) :
    (ExactStructure.abelian _).hasFiniteFlag P (M ⊗ N) := by
  have := projective_of_hasFiniteFlag hN
  obtain ⟨_, _⟩ := preserves_tensorRight N
  -- Filter first `Θ i ⊗ N`, then `M ⊗ N`.
  rw [← ExactStructure.hasFiniteFlag_hasFiniteFlag]
  refine hM.map_abelian (tensorRight N) ?_
  rintro X ⟨_, ⟨i⟩, ⟨e⟩⟩
  change (ExactStructure.abelian _).hasFiniteFlag P (X ⊗ N)
  refine ObjectProperty.prop_of_iso _ (whiskerRightIso e.symm N) ?_
  obtain ⟨_, _⟩ := preserves_tensorLeft (Θ i)
  rw [← ExactStructure.hasFiniteFlag_hasFiniteFlag]
  refine hN.map_abelian (tensorLeft (Θ i)) ?_
  rintro Y ⟨_, ⟨j⟩, ⟨f⟩⟩
  change (ExactStructure.abelian _).hasFiniteFlag P (Θ i ⊗ Y)
  exact ObjectProperty.prop_of_iso _ (whiskerLeftIso (Θ i) f.symm) (h i j)

end Tensor

end TauCeti.FGComoduleCat
