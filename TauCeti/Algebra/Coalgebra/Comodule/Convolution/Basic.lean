/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Basic
public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# The convolution algebra acts on a comodule

Contracting a right coaction against a linear functional gives an endomorphism of the
comodule. Coassociativity makes this an algebra homomorphism from the convolution algebra
of the coalgebra's dual. Comodule morphisms intertwine these actions. Restricting this
homomorphism to counit-valued derivations gives the differentiated action of an affine group.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.
-/

public section

open WithConv TensorProduct

namespace TauCeti.Comodule

variable {R C M N : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- Contracting a coaction against the counit is the identity. -/
@[simp]
theorem coactComponent_counit :
    coactComponent (M := M) (Coalgebra.counit (R := R) (A := C)) = LinearMap.id := by
  ext m
  rw [coactComponent_apply, LinearMap.tensorComponent_def, LinearMap.comp_apply,
    lTensor_counit_coact]
  simp

/-- The convolution algebra on the linear dual of the coalgebra acts by contraction of
the coaction. -/
noncomputable def convolutionAction : WithConv (C →ₗ[R] R) →ₐ[R] Module.End R M where
  toFun f := coactComponent f.ofConv
  map_zero' := by ext m; simp [coactComponent_apply]
  map_add' f g := by
    ext m
    simp [coactComponent_apply]
  map_one' := by
    ext m
    rw [LinearMap.ofConv_one_eq_counit, coactComponent_counit]
    rfl
  map_mul' f g := by
    ext m
    rw [_root_.mul_apply_eq_comp, coactComponent_coactComponent]
    rw [LinearMap.convMul_eq_comp_tensorComponent]
  commutes' r := by
    ext m
    have h : (algebraMap R (WithConv (C →ₗ[R] R)) r).ofConv =
        r • Coalgebra.counit (R := R) := by
      ext c
      simp
    rw [coactComponent_apply, h, map_smul, LinearMap.smul_apply,
      ← coactComponent_apply, coactComponent_counit]
    rfl

/-- Evaluating the convolution action contracts the coaction against the underlying functional. -/
@[simp]
theorem convolutionAction_apply (f : WithConv (C →ₗ[R] R)) (m : M) :
    convolutionAction (R := R) (C := C) (M := M) f m =
      LinearMap.tensorComponent f.ofConv (coact (R := R) (C := C) m) :=
  coactComponent_apply f.ofConv m

/-- Comodule morphisms intertwine the convolution actions. -/
@[simp↓]
theorem Hom.map_convolutionAction (f : Hom R C M N) (g : WithConv (C →ₗ[R] R)) (m : M) :
    f (convolutionAction (R := R) (C := C) (M := M) g m) =
      convolutionAction (R := R) (C := C) (M := N) g (f m) := by
  rw [convolutionAction_apply, convolutionAction_apply, ← f.map_coact_apply]
  simpa using (LinearMap.tensorComponent_map g.ofConv f.toLinearMap LinearMap.id
    (coact (R := R) (C := C) m)).symm

namespace Hom

/-- A linear map commuting with a jointly separating family of coaction components is a comodule
morphism. -/
noncomputable def ofCoactComponent [Module.Projective R N] {ι : Type*}
    (φ : ι → C →ₗ[R] R) (hφ : ∀ {x y : C}, (∀ i, φ i x = φ i y) → x = y)
    (g : M →ₗ[R] N) (hg : ∀ i m, g (coactComponent (φ i) m) = coactComponent (φ i) (g m)) :
    Hom R C M N where
  toLinearMap := g
  map_coact := LinearMap.ext fun m =>
    TensorProduct.tensor_eq_of_forall_tensorComponent_family_eq φ hφ fun i => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.tensorComponent_map,
        LinearMap.comp_id, ← coactComponent_apply, ← coactComponent_apply, hg]

@[simp]
theorem ofCoactComponent_toLinearMap [Module.Projective R N] {ι : Type*}
    (φ : ι → C →ₗ[R] R) (hφ : ∀ {x y : C}, (∀ i, φ i x = φ i y) → x = y)
    (g : M →ₗ[R] N) (hg : ∀ i m, g (coactComponent (φ i) m) = coactComponent (φ i) (g m)) :
    (ofCoactComponent φ hφ g hg).toLinearMap = g := (rfl)

/-- Evaluating the comodule morphism constructed from coaction components gives the supplied map. -/
@[simp]
theorem ofCoactComponent_apply [Module.Projective R N] {ι : Type*}
    (φ : ι → C →ₗ[R] R) (hφ : ∀ {x y : C}, (∀ i, φ i x = φ i y) → x = y)
    (g : M →ₗ[R] N) (hg : ∀ i m, g (coactComponent (φ i) m) = coactComponent (φ i) (g m))
    (m : M) : ofCoactComponent φ hφ g hg m = g m := by
  rw [← coe_toLinearMap, ofCoactComponent_toLinearMap]

end Hom

end TauCeti.Comodule
