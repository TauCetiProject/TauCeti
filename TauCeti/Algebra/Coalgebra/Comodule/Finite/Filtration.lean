/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Biduality
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact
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
products of two filtered objects are filtered by the tensor products of the factors, if the factors
of one of the two are projective over `R`.

## Main results

* `TauCeti.FGComoduleCat.projective_of_hasFiniteFlag`: a comodule filtered by projective modules is
  projective.
* `TauCeti.FGComoduleCat.hasFiniteFlag_dual`: if `M` is filtered by the `Θ i`, then `M*` is filtered
  by the `(Θ i)*`.
* `TauCeti.FGComoduleCat.hasFiniteFlag_dual_iff`: if the antipode of `H` is an involution, for
  example if `H` is commutative, then `M*` is filtered by the `Θ i` exactly when `M` is filtered by
  the `(Θ i)*`.
* `TauCeti.FGComoduleCat.hasFiniteFlag_dual_dual_iff`: if the antipode of `H` is bijective, then
  `M*` is filtered by the `(Θ i)*` exactly when `M` is filtered by the `Θ i`.
* `TauCeti.FGComoduleCat.hasFiniteFlag_tensor` and
  `TauCeti.FGComoduleCat.hasFiniteFlag_tensor_of_projective_right`: filtrations of tensor products,
  over a bialgebra, if the factors of the first or of the second comodule are projective.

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
    Module.Projective R M :=
  (isProjective_iff _).mp (ExactStructure.hasFiniteFlag_le_of_isClosedUnderExtensions
    isoClosure_ofObj_le_isProjective M hM)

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
  · have hS' := (ExactStructure.abelian_conflation S).mp hS
    have : Module.Projective R S.X₃ :=
      (isProjective_iff _).mp (isoClosure_ofObj_le_isProjective _ h₃)
    obtain ⟨_, ⟨i⟩, ⟨e⟩⟩ := h₃
    have : Module.Projective R S.X₂ := (isProjective_iff _).mp
      ((isProjective R H).prop_X₂_of_shortExact hS' ((isProjective_iff _).mpr inferInstance)
        ((isProjective_iff _).mpr inferInstance))
    obtain ⟨w, hw⟩ := shortExact_dual hS'
    exact ⟨inferInstance, (ExactStructure.isExtensionClosed_hasFiniteFlag _ _).prop_X₂
      ((ExactStructure.abelian_conflation _).mpr hw)
      (ExactStructure.le_hasFiniteFlag _ _ _ ⟨_, ⟨i⟩, ⟨(dualMapIso e).symm⟩⟩) h₁⟩

end Dual

section Biduality

variable [Semiring H] [HopfAlgebra R H] [Module.Flat R H] {ι : Type*}
  {Θ : ι → FGComoduleCat.{u, v, max u w} R H} [∀ i, Module.Projective R (Θ i)]
  {M : FGComoduleCat.{u, v, max u w} R H} [Module.Projective R M]

/-- **Filtrations of a dual by duals.** Over a Hopf algebra whose antipode is bijective, the dual of
a projective comodule `M` has a finite filtration by the duals of the comodules `Θ i`, all
projective over `R`, exactly when `M` has one by the `Θ i`. -/
theorem hasFiniteFlag_dual_dual_iff
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    (ExactStructure.abelian _).hasFiniteFlag
        (ObjectProperty.ofObj fun i ↦ dual R H (Θ i)).isoClosure (dual R H M) ↔
      (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure M := by
  refine ⟨fun h ↦ ?_, hasFiniteFlag_dual⟩
  -- The double dual twists the coactions of `M` and of the factors by the square of the antipode,
  -- and corestriction along the inverse of that square removes the twist from all of them.
  have hΘ (i : ι) : (ObjectProperty.ofObj Θ).isoClosure
      ((corestrict (HopfAlgebra.inverseAntipodeSq hS)).obj (dual R H (dual R H (Θ i)))) :=
    ⟨_, ⟨i⟩, ⟨(corestrictDualDualIso.{u, v, w} hS (Θ i)).symm⟩⟩
  refine ObjectProperty.prop_of_iso _ (corestrictDualDualIso.{u, v, w} hS M).symm
    ((hasFiniteFlag_dual h).map_abelian (corestrict (HopfAlgebra.inverseAntipodeSq hS)) ?_)
  rw [ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
  exact hΘ

/-- **Filtrations by duals.** Over a Hopf algebra whose antipode is an involution, for example a
commutative one, a projective comodule `M` has a finite filtration by the duals of the comodules
`Θ i`, all projective over `R`, exactly when the dual of `M` has one by the `Θ i`. -/
theorem hasFiniteFlag_dual_iff
    (hS : Function.Involutive (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure (dual R H M) ↔
      (ExactStructure.abelian _).hasFiniteFlag
        (ObjectProperty.ofObj fun i ↦ dual R H (Θ i)).isoClosure M :=
  ⟨fun h ↦ ObjectProperty.prop_of_iso _ (dualDualIso.{u, v, w} hS M).symm (hasFiniteFlag_dual h),
    fun h ↦ (hasFiniteFlag_dual h).of_factors fun i ↦ ExactStructure.le_hasFiniteFlag _ _ _
      ⟨_, ⟨i⟩, ⟨(dualDualIso.{u, v, w} hS (Θ i)).symm⟩⟩⟩

end Biduality

section Tensor

variable [Semiring H] [Bialgebra R H] [Module.Flat R H]

/-- Let `F` be a functor which keeps a short exact sequence exact if its last term is projective
over `R`. If `M` has a finite filtration by comodules `Θ i` which are projective over `R`, and each
`F (Θ i)` has a finite filtration with factors in `P`, then so does `F M`. -/
private theorem hasFiniteFlag_obj {ι : Type*} {Θ : ι → FGComoduleCat.{u, v, u} R H}
    [∀ i, Module.Projective R (Θ i)] {P : ObjectProperty (FGComoduleCat.{u, v, u} R H)}
    {M : FGComoduleCat.{u, v, u} R H}
    (F : FGComoduleCat.{u, v, u} R H ⥤ FGComoduleCat.{u, v, u} R H) [F.PreservesZeroMorphisms]
    (hF : ∀ S : ShortComplex (FGComoduleCat.{u, v, u} R H), S.ShortExact →
      Module.Projective R S.X₃ → (S.map F).ShortExact)
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure M)
    (h : ∀ i, (ExactStructure.abelian _).hasFiniteFlag P (F.obj (Θ i))) :
    (ExactStructure.abelian _).hasFiniteFlag P (F.obj M) := by
  have hle : (ObjectProperty.ofObj Θ).isoClosure ≤
      ((ExactStructure.abelian _).hasFiniteFlag P).inverseImage F := by
    rw [ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
    exact h
  refine hM.induction_on (motive := fun X ↦ (ExactStructure.abelian _).hasFiniteFlag P (F.obj X))
    (fun {Z} hZ ↦ ObjectProperty.prop_of_isZero _ (F.map_isZero hZ)) fun {S} hS h₁ h₃ ↦ ?_
  exact (ExactStructure.isExtensionClosed_hasFiniteFlag _ _).prop_X₂
    ((ExactStructure.abelian_conflation _).mpr (hF S ((ExactStructure.abelian_conflation S).mp hS)
      ((isProjective_iff _).mp (isoClosure_ofObj_le_isProjective _ h₃)))) h₁ (hle _ h₃)

/-- **The filtration of a tensor product.** Let `M` have a finite filtration by comodules `Θ i`
which are projective over `R`, and let `N` have one by arbitrary comodules `Ψ j`. If each
`Θ i ⊗ Ψ j` has a finite filtration with factors in `P`, then so does `M ⊗ N`. -/
theorem hasFiniteFlag_tensor {ι κ : Type*} {Θ : ι → FGComoduleCat.{u, v, u} R H}
    {Ψ : κ → FGComoduleCat.{u, v, u} R H} [∀ i, Module.Projective R (Θ i)]
    {P : ObjectProperty (FGComoduleCat.{u, v, u} R H)} {M N : FGComoduleCat.{u, v, u} R H}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure N)
    (h : ∀ i j, (ExactStructure.abelian _).hasFiniteFlag P (Θ i ⊗ Ψ j)) :
    (ExactStructure.abelian _).hasFiniteFlag P (M ⊗ N) := by
  -- Filter first `Θ i ⊗ N`, by the exactness of `Θ i ⊗ -`.
  refine hasFiniteFlag_obj (tensorRight N) (fun S hS _ ↦ shortExact_map_tensorRight N hS) hM
    fun i ↦ ?_
  rw [← ExactStructure.hasFiniteFlag_hasFiniteFlag]
  refine hN.map_abelian (tensorLeft (Θ i)) ?_
  rw [ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
  exact h i

/-- **The filtration of a tensor product**, with projective factors on the right. Let `M` have a
finite filtration by arbitrary comodules `Θ i`, and let `N` have one by comodules `Ψ j` which are
projective over `R`. If each `Θ i ⊗ Ψ j` has a finite filtration with factors in `P`, then so does
`M ⊗ N`. -/
theorem hasFiniteFlag_tensor_of_projective_right {ι κ : Type*}
    {Θ : ι → FGComoduleCat.{u, v, u} R H} {Ψ : κ → FGComoduleCat.{u, v, u} R H}
    [∀ j, Module.Projective R (Ψ j)]
    {P : ObjectProperty (FGComoduleCat.{u, v, u} R H)} {M N : FGComoduleCat.{u, v, u} R H}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure N)
    (h : ∀ i j, (ExactStructure.abelian _).hasFiniteFlag P (Θ i ⊗ Ψ j)) :
    (ExactStructure.abelian _).hasFiniteFlag P (M ⊗ N) := by
  -- Filter first `M ⊗ Ψ j`, by the exactness of `- ⊗ Ψ j`.
  refine hasFiniteFlag_obj (tensorLeft M) (fun S hS _ ↦ shortExact_map_tensorLeft M hS) hN
    fun j ↦ ?_
  rw [← ExactStructure.hasFiniteFlag_hasFiniteFlag]
  refine hM.map_abelian (tensorRight (Ψ j)) ?_
  rw [ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
  exact fun i ↦ h i j

end Tensor

end TauCeti.FGComoduleCat
