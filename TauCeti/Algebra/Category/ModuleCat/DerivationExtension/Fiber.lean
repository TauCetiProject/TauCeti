/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Basic
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Outer

/-!
# Derivation extensions on the fiber of a parameter module

Let `Z` be the center of a topological algebra `A`, and `D` a continuous `Z`-linear family of
continuous derivations parametrized by a `Z`-module `Ω`. For a discrete module `M` with strict
central character `χ`, the operator `D ξ a` on `M` depends only on the class of `ξ` modulo the
closure of `(ker χ) • Ω`. Indeed, evaluation at `a` is continuous for the pointwise topology
on derivations, and the annihilator of `M` is closed. In particular, when `Ω` is a module of
continuous differentials, extending a cotangent vector to a global differential does not affect
the off-diagonal action in the corresponding first-order deformation.

`DerivationExtension.congr` compares the actual extensions by the identity on both coordinates.
`DerivationExtension.fiberExtClass` descends the center-linear class map `extClassHom` to the
parameter fiber, naturally in `M`. The classes still live in the category of all discrete modules:
the extension need not have strict character `χ`. No topology on `Ext` is used.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, for the map from differentials to self-extensions.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A]

namespace DerivationExtension

section Congr

variable {δ η θ : derivationLieAlgebra R A}
  {M : Type*} [AddCommGroup M] [Module A M]
  (h : ∀ (a : A) (m : M), (δ : Module.End R A) a • m = (η : Module.End R A) a • m)

/-- When the two derivations act identically on `M`, the coordinate identification of their
self-extensions is `A`-linear. The derivations themselves need not agree. -/
def congr : DerivationExtension δ M ≃ₗ[A] DerivationExtension η M where
  toEquiv := (equivProd δ M).trans (equivProd η M).symm
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp [h]

@[simp]
theorem congr_apply (x : DerivationExtension δ M) : congr h x = ⟨x.fst, x.snd⟩ := by
  simp [congr]

@[simp]
theorem congr_symm : (congr h).symm = congr (fun a m => (h a m).symm) := by
  simp [congr]

@[simp]
theorem congr_refl (δ : derivationLieAlgebra R A) :
    congr (δ := δ) (η := δ) (fun _ (_ : M) => rfl) = LinearEquiv.refl A _ := by
  ext <;> simp

/-- Passing between three representatives is independent of the intermediate one. -/
@[simp]
theorem congr_trans
    (h' : ∀ (a : A) (m : M), (η : Module.End R A) a • m = (θ : Module.End R A) a • m) :
    (congr h).trans (congr h') = congr (fun a m => (h a m).trans (h' a m)) := by
  ext <;> simp

/-- Coordinate identification fixes the included submodule. -/
@[simp]
theorem congr_comp_inlHom : (congr h).toLinearMap ∘ₗ inlHom δ M = inlHom η M := by
  ext <;> simp

/-- Coordinate identification induces the identity on the quotient. -/
@[simp]
theorem sndHom_comp_congr : sndHom η M ∘ₗ (congr h).toLinearMap = sndHom δ M := by
  ext
  simp

/-- Coordinate identification is natural in the module. -/
theorem map_comp_congr {N : Type*} [AddCommGroup N] [Module A N]
    (h' : ∀ (a : A) (n : N), (δ : Module.End R A) a • n = (η : Module.End R A) a • n)
    (f : M →ₗ[A] N) : map f ∘ₗ (congr h).toLinearMap = (congr h').toLinearMap ∘ₗ map f := by
  ext <;> simp

end Congr

/-- Derivations agreeing as operators on a discrete module give the same ambient extension
class, via the coordinate identification of the middle terms. -/
theorem extClass_eq_of_smul_eq [TopologicalSpace A] [SeparatelyContinuousAdd A]
    {δ η : derivationLieAlgebra R A} (hδ : Continuous (δ : Module.End R A))
    (hη : Continuous (η : Module.End R A)) (M : (discreteModules.{max u w} A).FullSubcategory)
    (h : ∀ (a : A) (m : M.obj), (δ : Module.End R A) a • m = (η : Module.End R A) a • m) :
    extClass hδ M = extClass hη M := by
  let φ : discreteShortComplex hδ M ⟶ discreteShortComplex hη M :=
    { τ₁ := 𝟙 M
      τ₂ := ObjectProperty.homMk (ModuleCat.ofHom (congr h).toLinearMap)
      τ₃ := 𝟙 M
      comm₁₂ := InducedCategory.hom_ext (ModuleCat.hom_ext (congr_comp_inlHom h).symm)
      comm₂₃ := InducedCategory.hom_ext (ModuleCat.hom_ext (sndHom_comp_congr h)) }
  have hn := (shortExact_discreteShortComplex hδ M).extClass_naturality
    (shortExact_discreteShortComplex hη M) φ
  simpa only [φ, discreteShortComplex, Ext.comp_mk₀_id, Ext.mk₀_id_comp, extClass_def] using! hn

end DerivationExtension

variable [TopologicalSpace A] [IsTopologicalAddGroup A] [SeparatelyContinuousMul A]
  [ContinuousConstSMul R A] {Ω : Type*} [AddCommGroup Ω] [Module (Subalgebra.center R A) Ω]
  [TopologicalSpace Ω] {χ : Subalgebra.center R A →ₐ[R] R}

namespace discreteCentralCharacterModules

variable {M : ModuleCat.{v} A} (hM : discreteCentralCharacterModules χ M)
  (D : Ω →L[Subalgebra.center R A] continuousDerivationLieAlgebra R A)

include hM

/-- Parameters in the closed span of multiples by the character kernel give operators
annihilating the module, even when the algebraic span is not closed. -/
theorem derivation_smul_eq_zero_of_mem_closure {ξ : Ω}
    (hξ : ξ ∈ closure ↑(RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)))
    (a : A) (m : M) : ((D ξ : derivationLieAlgebra R A) : Module.End R A) a • m = 0 := by
  obtain ⟨hd, hc⟩ := (discreteCentralCharacterModules_iff χ M).mp hM
  have hz := (centralCharacterModules_iff_ker_smul_eq_zero χ M).mp hc
  have hclosed := (M.isClosed_annihilator_of_discreteModules hd).preimage
    (continuousDerivationLieAlgebra.continuous_iff.mp D.continuous a)
  apply Module.mem_annihilator.mp _ m
  refine closure_minimal ?_ hclosed hξ
  intro x hx
  simp only [Set.mem_preimage, SetLike.mem_coe]
  refine Submodule.smul_induction_on hx (fun z hz' y _ => ?_) (fun y w hy hw => ?_)
  · apply Module.mem_annihilator.mpr
    intro n
    rw [map_smul, continuousDerivationLieAlgebra.coe_center_smul,
      derivationLieAlgebra.center_smul_apply, mul_smul, hz z hz']
  · simpa only [map_add, AddMemClass.coe_add, LinearMap.add_apply] using add_mem hy hw

/-- Two global parameters with the same value in the fiber at `χ` give exactly the same
off-diagonal action on every discrete module of strict character `χ`. -/
theorem derivation_smul_eq_of_sub_mem_closure {ξ η : Ω}
    (hξη : ξ - η ∈ closure ↑(RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)))
    (a : A) (m : M) :
    ((D ξ : derivationLieAlgebra R A) : Module.End R A) a • m =
      ((D η : derivationLieAlgebra R A) : Module.End R A) a • m := by
  simpa only [map_sub, AddSubgroupClass.coe_sub, LinearMap.sub_apply, sub_smul, sub_eq_zero] using
    derivation_smul_eq_zero_of_mem_closure hM D hξη a m

end discreteCentralCharacterModules

namespace DerivationExtension

attribute [local instance] ModuleCat.Algebra.instLinear

open continuousDerivationLieAlgebra (continuous)

variable [ContinuousAdd Ω] [ContinuousConstSMul (Subalgebra.center R A) Ω]
  {M N : (discreteModules.{max u w} A).FullSubcategory} (hM : centralCharacterModules χ M.obj)
  (D : Ω →L[Subalgebra.center R A] continuousDerivationLieAlgebra R A)

/-- The extension class map on the parameter fiber at the central character of `M`. -/
noncomputable def fiberExtClass :
    (Ω ⧸ (RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)).topologicalClosure) →ₗ[Subalgebra.center R A]
      Ext.{max u w} M M 1 :=
  (RingHom.ker (χ : Subalgebra.center R A →+* R) •
    (⊤ : Submodule (Subalgebra.center R A) Ω)).topologicalClosure.liftQ
    (extClassHom R M ∘ₗ D.toLinearMap) (by
      intro ξ hξ
      have h := discreteCentralCharacterModules.derivation_smul_eq_zero_of_mem_closure
        ((discreteCentralCharacterModules_iff χ M.obj).mpr ⟨M.property, hM⟩) D hξ
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, extClassHom_apply]
      rw [extClass_eq_of_smul_eq (continuous (D ξ)) (η := 0) continuous_zero M
        (by simpa using h), extClass_zero])

/-- On a representative the fiber class is the class of its derivation extension. -/
@[simp]
theorem fiberExtClass_mk (ξ : Ω) :
    fiberExtClass hM D (Submodule.Quotient.mk ξ) = extClass (continuous (D ξ)) M := by
  rw [fiberExtClass, Submodule.liftQ_apply, LinearMap.comp_apply, extClassHom_apply]

/-- Pushforward and pullback of the fiber class agree for any homomorphism between
modules of the same strict character. -/
theorem fiberExtClass_naturality (hN : centralCharacterModules χ N.obj) (f : M ⟶ N)
    (x : Ω ⧸ (RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)).topologicalClosure) :
    (fiberExtClass hM D x).comp (Ext.mk₀ f) (add_zero 1) =
      (Ext.mk₀ f).comp (fiberExtClass hN D x) (zero_add 1) := by
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simpa only [fiberExtClass_mk] using extClass_naturality (continuous (D ξ)) f

end DerivationExtension

end TauCeti
