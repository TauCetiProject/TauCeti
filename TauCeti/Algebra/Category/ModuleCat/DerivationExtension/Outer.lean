/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Linear

/-!
# The extension class map of continuous outer derivations

Let `A` be a topological `R`-algebra and `M` a discrete `A`-module. Every continuous derivation
`δ` of `A` gives the self-extension `0 → M → E_δ(M) → M → 0` and hence a class in `Ext¹(M, M)`,
computed in the abelian category of discrete `A`-modules
(`TauCeti.DerivationExtension.extClass`). This file assembles these classes into a center-linear
map out of the continuous outer derivations,

`OutDer_cont(A) →ₗ[Z(A)] Ext¹(M, M)`, `[δ] ↦ [E_δ(M)]`.

The center-linear class map on continuous derivations is `TauCeti.DerivationExtension.extClassHom`
in `DerivationExtension.Linear`. Invariance under an inner change
(`TauCeti.DerivationExtension.extClass_eq_of_inner`) makes it descend to the quotient
`TauCeti.ContinuousOuterDerivation R A` by the inner derivations.
The descended map is natural in `M`: pushforward of the class along a module map equals
pullback of the class of the target.

These classes are the first-order deformations of `M` in the directions of the outer derivations
of `A`. For the completed enveloping algebra at the critical level, they are the infinitesimal
deformations of modules in Frenkel's local categories.

## Main definitions

* `TauCeti.DerivationExtension.outerExtClass R M`: the induced center-linear map from the continuous
  outer derivations to `Ext¹(M, M)`.

## Main results

* `TauCeti.DerivationExtension.outerExtClass_mk`: the class map sends the outer class of `δ` to
  the class of `E_δ(M)`.
* `TauCeti.DerivationExtension.outerExtClass_naturality`: naturality of the class map in `M`.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, for first-order deformations of modules
  over the completed enveloping algebra at the critical level.
-/

public section

namespace TauCeti.DerivationExtension

open CategoryTheory CategoryTheory.Abelian

attribute [local instance 100] LieRing.ofAssociativeRing

-- Only the scalar-linear structures of `ModuleCat A` are needed: opening `ModuleCat.Algebra`
-- would also install restricted scalar module structures on every `A`-module, including `A`.
attribute [local instance] ModuleCat.Algebra.instLinear

universe u w

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [TopologicalSpace A]

attribute [local instance] instLinearCenterDiscreteModules

section Outer

variable [IsTopologicalAddGroup A] [SeparatelyContinuousMul A] [ContinuousConstSMul R A]

open continuousDerivationLieAlgebra (continuous)

/-- The `R`-linear structure of the category of discrete modules, fixed once for this section so
that every `R`-module structure on `Ext` below is elaborated through the same term. -/
noncomputable local instance : Linear R (discreteModules.{max u w} A).FullSubcategory :=
  Linear.fullSubcategory _

-- The existing Lie-ideal quotient is over R, so its liftQ needs the base-ring linear map.
private noncomputable def extClassHomBase (M : (discreteModules.{max u w} A).FullSubcategory) :
    continuousDerivationLieAlgebra R A →ₗ[R] Ext.{max u w} M M 1 :=
  { (extClassHom R M).toAddMonoidHom with
    map_smul' := fun r D => by
      -- Remove the additive-map coercions so `extClassHom_apply` matches both sides.
      change extClassHom R M (r • D) = r • extClassHom R M D
      rw [extClassHom_apply, extClassHom_apply]
      exact extClass_smul r (continuous D) M }

/-- The inner derivations lie in the kernel of the base-ring class map. -/
private theorem idealRange_le_ker_extClassHom
    (M : (discreteModules.{max u w} A).FullSubcategory) :
    (continuousInnerDerivation R :
      A →ₗ⁅R⁆ continuousDerivationLieAlgebra R A).idealRange.toSubmodule ≤
        LinearMap.ker (extClassHomBase M) :=
  IsMemLE.le_iff_mem_imp_mem.mpr fun D hD => by
    obtain ⟨b, rfl⟩ := mem_continuousInnerDerivation_idealRange_iff.mp hD
    simp [extClassHomBase]

private noncomputable def outerExtClassBase
    (M : (discreteModules.{max u w} A).FullSubcategory) :
    ContinuousOuterDerivation R A →ₗ[R] Ext.{max u w} M M 1 :=
  (continuousInnerDerivation R :
    A →ₗ⁅R⁆ continuousDerivationLieAlgebra R A).idealRange.toSubmodule.liftQ
      (extClassHomBase M) (idealRange_le_ker_extClassHom M)

private theorem outerExtClassBase_apply
    (M : (discreteModules.{max u w} A).FullSubcategory)
    (D : continuousDerivationLieAlgebra R A) :
    outerExtClassBase M (Submodule.Quotient.mk D) = extClassHom R M D :=
  Submodule.liftQ_apply
    (continuousInnerDerivation R :
      A →ₗ⁅R⁆ continuousDerivationLieAlgebra R A).idealRange.toSubmodule
    (extClassHomBase M) D

private theorem outerExtClassBase_center_smul
    (M : (discreteModules.{max u w} A).FullSubcategory)
    (z : Subalgebra.center R A) (x : ContinuousOuterDerivation R A) :
    outerExtClassBase M (z • x) = z • outerExtClassBase M x := by
  obtain ⟨D, rfl⟩ := LieIdeal.surjective_mkQ
    (continuousInnerDerivation R :
      A →ₗ⁅R⁆ continuousDerivationLieAlgebra R A).idealRange x
  rw [← ContinuousOuterDerivation.mkQ_center_smul]
  -- Present the Lie quotient map as the submodule constructor used by liftQ_apply.
  change outerExtClassBase M (Submodule.Quotient.mk (z • D)) =
    z • outerExtClassBase M (Submodule.Quotient.mk D)
  rw [outerExtClassBase_apply, outerExtClassBase_apply]
  exact (extClassHom R M).map_smul z D

variable (R) in
/-- **The extension class map of continuous outer derivations**: the center-linear map
`OutDer_cont(A) → Ext¹(M, M)` sending the outer class of a continuous derivation `δ` to the class
of the self-extension `E_δ(M)` in the category of discrete modules. It is well defined because an
inner change `δ ↦ δ + ad b` does not change the class. The center acts on Ext through its
canonical scalar action on the category of discrete modules. -/
noncomputable def outerExtClass (M : (discreteModules.{max u w} A).FullSubcategory) :
    ContinuousOuterDerivation R A →ₗ[Subalgebra.center R A] Ext.{max u w} M M 1 :=
  { (outerExtClassBase M).toAddMonoidHom with
    map_smul' := outerExtClassBase_center_smul M }

/-- The class map sends the outer class of a continuous derivation `δ` to the class of the
self-extension `E_δ(M)`. -/
@[simp]
theorem outerExtClass_mk (M : (discreteModules.{max u w} A).FullSubcategory)
    (D : continuousDerivationLieAlgebra R A) :
    outerExtClass R M (Submodule.Quotient.mk D) = extClass (continuous D) M :=
  -- Bundling the center action leaves the underlying map `outerExtClassBase` unchanged.
  (outerExtClassBase_apply M D).trans (extClassHom_apply M D)

/-- **Naturality of the outer class map**: for a map `f : M ⟶ N` of discrete modules and a
continuous outer derivation `x`, pushforward along `f` of the class of `x` for `M` equals pullback
along `f` of the class of `x` for `N`, in `Ext¹(M, N)`. -/
theorem outerExtClass_naturality {M N : (discreteModules.{max u w} A).FullSubcategory}
    (f : M ⟶ N) (x : ContinuousOuterDerivation R A) :
    (outerExtClass R M x).comp (Ext.mk₀ f) (add_zero 1) =
      (Ext.mk₀ f).comp (outerExtClass R N x) (zero_add 1) := by
  obtain ⟨D, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simpa only [outerExtClass_mk] using extClass_naturality (continuous D) f

end Outer

end TauCeti.DerivationExtension
