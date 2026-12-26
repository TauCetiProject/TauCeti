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
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Biduality
import TauCeti.Algebra.Coalgebra.Comodule.Finite.ExactDual
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Extension
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Tensor.Exact
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor

/-!
# Filtrations of comodules with projective factors: duals and tensor products

Let `R` be a commutative Noetherian ring and let `H` be a coalgebra over `R` which is flat as a
module. Then the finitely generated `H`-comodules form an abelian category. This file treats finite
filtrations in this category whose factors are projective as modules over `R`. If `R` is a field,
every factor is projective.

An object with such a filtration is projective over `R`. If `H` is a Hopf algebra, its dual has the
filtration by the duals of the factors, in the opposite order. If `H` is a bialgebra, tensor
products of two such objects are filtered by the tensor products of the factors.

## Main results

* `TauCeti.FGComoduleCat.projective_of_hasFiniteFlag`: a comodule filtered by projective modules is
  projective.
* `TauCeti.FGComoduleCat.hasFiniteFlag_dual`: if `M` is filtered by the `Θ i`, then `M*` is filtered
  by the `(Θ i)*`.
* `TauCeti.FGComoduleCat.hasFiniteFlag_dual_iff`: if `H` is commutative, then `M*` is filtered by
  the `Θ i` exactly when `M` is filtered by the `(Θ i)*`.
* `TauCeti.FGComoduleCat.hasFiniteFlag_dual_dual_iff`: if `H` is commutative, then `M*` is filtered
  by the `(Θ i)*` exactly when `M` is filtered by the `Θ i`.
* `TauCeti.FGComoduleCat.hasFiniteFlag_tensor`: filtrations of tensor products, over a
  bialgebra.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.2.7 and II.4.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.FGComoduleCat

universe u v w

attribute [local instance] Comodule.dual

variable {R : Type u} {H : Type v} [CommRing R] [IsNoetherianRing R]

/-- A comodule with a finite filtration whose factors are among comodules `Θ i`, all projective over
`R`, is projective over `R`. -/
theorem projective_of_hasFiniteFlag [AddCommMonoid H] [Module R H] [Coalgebra R H] [Module.Flat R H]
    {ι : Type*} {Θ : ι → FGComoduleCat.{u, v, w} R H} [∀ i, Module.Projective R (Θ i)]
    {M : FGComoduleCat.{u, v, w} R H}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure M) :
    Module.Projective R M := by
  rw [← isProjective_iff]
  refine hM.induction_on (motive := isProjective R H) (fun {Z} hZ ↦ ?_) fun {S} hS h₁ h₃ ↦ ?_
  · have := isZero_iff_subsingleton.mp hZ
    exact (isProjective_iff _).mpr inferInstance
  · obtain ⟨_, ⟨i⟩, ⟨e⟩⟩ := h₃
    exact (isProjective R H).prop_X₂_of_shortExact ((ExactStructure.abelian_conflation S).mp hS) h₁
      ((isProjective R H).prop_of_iso e.symm ((isProjective_iff _).mpr inferInstance))

section Dual

variable [Semiring H] [HopfAlgebra R H] [Module.Flat R H] {ι : Type*}
  {Θ : ι → FGComoduleCat.{u, v, w} R H} [∀ i, Module.Projective R (Θ i)]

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
  · have := isZero_iff_subsingleton.mp hZ
    have : Subsingleton (dual R H Z) := by rw [dual_coe]; infer_instance
    exact ⟨inferInstance, ObjectProperty.prop_of_isZero _ (isZero_iff_subsingleton.mpr this)⟩
  · obtain ⟨_, ⟨i⟩, ⟨e⟩⟩ := h₃
    have hS' := (ExactStructure.abelian_conflation S).mp hS
    have : Module.Projective R S.X₃ := (isProjective_iff _).mp
      ((isProjective R H).prop_of_iso e.symm ((isProjective_iff _).mpr inferInstance))
    have : Module.Projective R S.X₂ := (isProjective_iff _).mp
      ((isProjective R H).prop_X₂_of_shortExact hS' ((isProjective_iff _).mpr inferInstance)
        ((isProjective_iff _).mpr inferInstance))
    obtain ⟨w, hw⟩ := shortExact_dual hS'
    exact ⟨inferInstance, (ExactStructure.isExtensionClosed_hasFiniteFlag _ _).prop_X₂
      ((ExactStructure.abelian_conflation _).mpr hw)
      (ExactStructure.le_hasFiniteFlag _ _ _ ⟨_, ⟨i⟩, ⟨(dualMapIso e).symm⟩⟩) h₁⟩

end Dual

section Biduality

variable [CommSemiring H] [HopfAlgebra R H] [Module.Flat R H] {ι : Type*}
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

variable [Semiring H] [Bialgebra R H] [Module.Flat R H]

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
  -- Filter first `Θ i ⊗ N`, then `M ⊗ N`.
  rw [← ExactStructure.hasFiniteFlag_hasFiniteFlag]
  refine hM.map_abelian (tensorRight N) ?_
  rintro X ⟨_, ⟨i⟩, ⟨e⟩⟩
  rw [ObjectProperty.prop_inverseImage_iff]
  refine ObjectProperty.prop_of_iso _ ((tensorRight N).mapIso e.symm) ?_
  rw [Functor.flip_obj_obj, curriedTensor_obj_obj, ← ExactStructure.hasFiniteFlag_hasFiniteFlag]
  refine hN.map_abelian (tensorLeft (Θ i)) ?_
  rintro Y ⟨_, ⟨j⟩, ⟨f⟩⟩
  rw [ObjectProperty.prop_inverseImage_iff]
  refine ObjectProperty.prop_of_iso _ ((tensorLeft (Θ i)).mapIso f.symm) ?_
  rw [curriedTensor_obj_obj]
  exact h i j

end Tensor

end TauCeti.FGComoduleCat
