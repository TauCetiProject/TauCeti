/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Distribution.Separation
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic

/-!
# Comodules as modules over the algebra of distributions

Let `A` be a commutative bialgebra over `R`, the coordinate ring of an affine monoid scheme `G`
over `R`. A right `A`-comodule `M`, that is, a rational representation of `G`, is a module over
the convolution dual of `A`, and so over its subalgebra `Dist(G)` of distributions supported at
the identity: a distribution `μ` acts by `m ↦ (id ⊗ μ) (ρ m)`, where `ρ` is the coaction. On the
tangent vectors at the identity, which are distributions of order at most one, this is the
action of the Lie algebra of `G`.

In general this module structure remembers little of the representation: for a finite constant
group, whose only distributions are the multiples of the counit, it is the scalar action. It
determines the morphisms, the subobjects and the invariants when the distributions separate the
functions on `G`, that is, when the powers of the augmentation ideal `I` have zero intersection
and the jet algebras `A ⧸ I ^ (n + 1)` are projective modules; see
`TauCeti.Algebra.AlgebraicGroup.Distribution.Separation`. This is the case of an integral group
scheme of finite type over a field. Under these hypotheses:

* the comodule morphisms `M → N` are exactly the `Dist(G)`-linear maps, for `N` projective
  over `R`;
* a submodule of `M` with projective quotient is a subcomodule exactly when it is stable under
  `Dist(G)`; over a field, subcomodules and `Dist(G)`-submodules are the same, so a comodule is
  simple exactly when it is a simple `Dist(G)`-module;
* a vector of a projective `M` is invariant exactly when every distribution `μ` acts on it by
  the scalar `μ 1`.

The module structure over the convolution dual is `TauCeti.Comodule.convolutionModule`, which is
not a global instance. Install it locally to use the declarations of this file; the algebra of
distributions then acts as a subalgebra.

## Main declarations

* `TauCeti.Comodule.Hom.toDistributionLinearMap`: a comodule morphism as a linear map over the
  algebra of distributions.
* `TauCeti.Comodule.Hom.distributionLinearEquiv`: comodule morphisms are the linear maps over
  the algebra of distributions.
* `TauCeti.Subcomodule.toDistributionSubmodule`: a subcomodule as a submodule over the algebra
  of distributions.
* `TauCeti.Comodule.coact_mem_range_map_subtype_of_forall_distributionAlgebra_smul_mem`: a
  submodule with projective quotient that is stable under the distributions is stable under the
  coaction.
* `TauCeti.Subcomodule.distributionSubmoduleOrderIso`: over a field, subcomodules are the
  submodules over the algebra of distributions.
* `TauCeti.Comodule.isSimpleModule_distributionAlgebra_iff`: over a field, simple comodules are
  the simple modules over the algebra of distributions.
* `TauCeti.Comodule.mem_fixedSubcomodule_iff_forall_distributionAlgebra_smul`: the invariant
  vectors are those on which the distributions act through their value at `1`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part I, §§7.11 and
  7.14–7.17.
-/

public noncomputable section

open scoped TensorProduct
open TauCeti TauCeti.Bialgebra WithConv

attribute [local instance] Comodule.convolutionModule

variable {R A M N : Type*} [CommRing R] [CommRing A] [Bialgebra R A]
  [AddCommGroup M] [Module R M] [Comodule R A M]
  [AddCommGroup N] [Module R N] [Comodule R A N]

namespace TauCeti.Comodule

/-- A morphism of comodules is linear over the algebra of distributions. -/
def Hom.toDistributionLinearMap (f : Hom R A M N) : M →ₗ[distributionAlgebra R A] N :=
  f.toConvolutionLinearMap.restrictScalars (distributionAlgebra R A)

/-- Passing a comodule morphism to the algebra of distributions leaves its values unchanged. -/
@[simp]
theorem Hom.toDistributionLinearMap_apply (f : Hom R A M N) (m : M) :
    f.toDistributionLinearMap m = f m := by
  simp [toDistributionLinearMap]

/-- **Comodule morphisms are the linear maps over the algebra of distributions**, when the
powers of the augmentation ideal have zero intersection, the algebras of jets are projective
modules and the target is a projective module. -/
def Hom.distributionLinearEquiv
    [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] [Module.Projective R N]
    (h : ⨅ n, AugmentationIdeal R A ^ n = ⊥) :
    Hom R A M N ≃ₗ[R] (M →ₗ[distributionAlgebra R A] N) where
  toFun := Hom.toDistributionLinearMap
  invFun g :=
    { toLinearMap := g.restrictScalars R
      map_coact := by
        ext m
        refine tensor_eq_of_forall_mem_distributionAlgebra_tensorComponent_eq h fun μ hμ ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.tensorComponent_map, LinearMap.comp_id]
        simpa only [LinearMap.restrictScalars_apply, Subalgebra.smul_def,
          convolutionModule_smul] using g.map_smul ⟨μ, hμ⟩ m }
  left_inv f := by ext; simp
  right_inv g := by ext; simp
  map_add' f g := by ext; simp
  map_smul' r f := by ext; simp

section

variable [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] [Module.Projective R N]
  (h : ⨅ n, AugmentationIdeal R A ^ n = ⊥)

/-- The comparison of morphisms sends a comodule morphism to itself, regarded as a linear map
over the algebra of distributions. -/
@[simp]
theorem Hom.distributionLinearEquiv_apply (f : Hom R A M N) :
    Hom.distributionLinearEquiv h f = f.toDistributionLinearMap := (rfl)

/-- The comodule morphism attached to a linear map over the algebra of distributions has the
same values. -/
@[simp]
theorem Hom.distributionLinearEquiv_symm_apply (g : M →ₗ[distributionAlgebra R A] N) (m : M) :
    (Hom.distributionLinearEquiv h).symm g m = g m := (rfl)

end

/-- **A vector is invariant exactly when every distribution `μ` acts on it by the scalar
`μ 1`**, when the powers of the augmentation ideal have zero intersection, the algebras of jets
are projective modules and the comodule is a projective module. -/
theorem mem_fixedSubcomodule_iff_forall_distributionAlgebra_smul
    [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] [Module.Projective R M]
    (h : ⨅ n, AugmentationIdeal R A ^ n = ⊥) {m : M} :
    m ∈ fixedSubcomodule R A M ↔
      ∀ μ : distributionAlgebra R A, μ • m = (μ : ConvolutionDual R A).ofConv 1 • m := by
  rw [mem_fixedSubcomodule]
  refine ⟨fun hm μ ↦ ?_, fun hm ↦ ?_⟩
  · rw [Subalgebra.smul_def, convolutionModule_smul, hm, LinearMap.tensorComponent_tmul]
  · refine tensor_eq_of_forall_mem_distributionAlgebra_tensorComponent_eq h fun μ hμ ↦ ?_
    rw [LinearMap.tensorComponent_tmul, ← hm ⟨μ, hμ⟩, Subalgebra.smul_def, convolutionModule_smul]

/-- **A submodule stable under the distributions is stable under the coaction**, when the
powers of the augmentation ideal have zero intersection, the algebras of jets are projective
modules and the quotient by the submodule is a projective module. -/
theorem coact_mem_range_map_subtype_of_forall_distributionAlgebra_smul_mem
    [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    (h : ⨅ n, AugmentationIdeal R A ^ n = ⊥) {S : Submodule R M} [Module.Projective R (M ⧸ S)]
    (hS : ∀ μ : distributionAlgebra R A, ∀ m ∈ S, μ • m ∈ S) {m : M} (hm : m ∈ S) :
    coact (R := R) (C := A) m ∈
      LinearMap.range (TensorProduct.map S.subtype (LinearMap.id : A →ₗ[R] A)) := by
  refine (tensor_mem_range_iff_forall_mem_distributionAlgebra_tensorComponent_mem h S _).2
    fun μ hμ ↦ ?_
  simpa only [Subalgebra.smul_def, convolutionModule_smul] using hS ⟨μ, hμ⟩ m hm

end TauCeti.Comodule

namespace TauCeti.Subcomodule

/-- A subcomodule, regarded as a submodule over the algebra of distributions. -/
def toDistributionSubmodule (S : Subcomodule R A M) : Submodule (distributionAlgebra R A) M :=
  S.toConvolutionSubmodule.restrictScalars (distributionAlgebra R A)

/-- Regarding a subcomodule as a submodule over the algebra of distributions does not change
membership. -/
@[simp]
theorem mem_toDistributionSubmodule (S : Subcomodule R A M) (m : M) :
    m ∈ S.toDistributionSubmodule ↔ m ∈ S := by
  simp [toDistributionSubmodule]

end TauCeti.Subcomodule

section Field

variable {K : Type*} [Field K] [Bialgebra K A] [Module K M] [Comodule K A M]

namespace TauCeti.Subcomodule

/-- **Over a field, subcomodules are the submodules over the algebra of distributions**, when
the powers of the augmentation ideal have zero intersection. -/
def distributionSubmoduleOrderIso (h : ⨅ n, AugmentationIdeal K A ^ n = ⊥) :
    Subcomodule K A M ≃o Submodule (distributionAlgebra K A) M where
  toFun := toDistributionSubmodule
  invFun S := Subcomodule.ofSubmodule (S.restrictScalars K) fun _ hm ↦
    Comodule.coact_mem_range_map_subtype_of_forall_distributionAlgebra_smul_mem h
      (fun μ _ hm ↦ S.smul_mem μ hm) hm
  left_inv S := by ext; simp
  right_inv S := by ext; simp
  map_rel_iff' := by simp [IsMemLE.le_iff_mem_imp_mem]

variable (h : ⨅ n, AugmentationIdeal K A ^ n = ⊥)

/-- The comparison of subobjects sends a subcomodule to itself, regarded as a submodule over the
algebra of distributions. -/
@[simp]
theorem distributionSubmoduleOrderIso_apply (S : Subcomodule K A M) :
    distributionSubmoduleOrderIso h S = S.toDistributionSubmodule := (rfl)

/-- The subcomodule attached to a submodule over the algebra of distributions has the same
elements. -/
@[simp]
theorem mem_distributionSubmoduleOrderIso_symm_apply (S : Submodule (distributionAlgebra K A) M)
    (m : M) : m ∈ (distributionSubmoduleOrderIso h).symm S ↔ m ∈ S := Iff.rfl

end TauCeti.Subcomodule

/-- **Over a field, a comodule is simple exactly when it is a simple module over the algebra of
distributions**, when the powers of the augmentation ideal have zero intersection. -/
theorem TauCeti.Comodule.isSimpleModule_distributionAlgebra_iff
    (h : ⨅ n, AugmentationIdeal K A ^ n = ⊥) :
    IsSimpleModule (distributionAlgebra K A) M ↔ IsSimpleOrder (Subcomodule K A M) := by
  rw [isSimpleModule_iff]
  exact (Subcomodule.distributionSubmoduleOrderIso h).symm.isSimpleOrder_iff

end Field
