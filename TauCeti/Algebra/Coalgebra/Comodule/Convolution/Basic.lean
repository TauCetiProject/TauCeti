/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Convolution

/-!
# The convolution algebra acts on a comodule

Contracting a right coaction against a linear functional `f` gives an endomorphism `m ↦ f ⇀ m` of
the underlying module of the comodule. Coassociativity makes this an algebra homomorphism from the
convolution algebra of the coalgebra's dual. Comodule morphisms intertwine these actions.
Restricting this homomorphism to counit-valued derivations gives the differentiated action of an
affine group.

In general `m ↦ f ⇀ m` is not an endomorphism of the comodule.

## Main results

* `WithConv.coact_convolutionAction`: the coaction of `f ⇀ m` is that of `m`, with `f` acting on the
  coalgebra.
* `TauCeti.Comodule.convolutionAction_eq_self_iff`: the vectors fixed by `f` in terms of the
  coaction.
* `CoalgHom.corestrictCoact_convolutionAction_convPrecomp`: functionals pulled back along a
  coalgebra map `C → D` to a cocommutative coalgebra act by endomorphisms of the `D`-comodule.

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

/-- The coaction of `f ⇀ m` is obtained from the coaction of `m` by letting `f` act on `C`, which
is a comodule over itself. -/
theorem _root_.WithConv.coact_convolutionAction (f : WithConv (C →ₗ[R] R)) (m : M) :
    coact (R := R) (C := C) (convolutionAction f m) =
      (convolutionAction (M := C) f).lTensor M (coact (R := R) (C := C) m) := by
  have hf : convolutionAction (M := C) f =
      LinearMap.tensorComponent f.ofConv ∘ₗ Coalgebra.comul :=
    LinearMap.ext fun c ↦ by rw [convolutionAction_apply, instSelf_coact, LinearMap.comp_apply]
  rw [convolutionAction_apply, ← coactComponent_apply, coact_coactComponent, hf]

/-- The vectors fixed by a functional `f` are those whose coaction is fixed by the action of `f` on
the coalgebra. -/
theorem convolutionAction_eq_self_iff {f : WithConv (C →ₗ[R] R)} {m : M} :
    convolutionAction f m = m ↔
      (convolutionAction (M := C) f).lTensor M (coact (R := R) (C := C) m) = coact m := by
  rw [← f.coact_convolutionAction, coact_inj]

/-- Let `π : C → D` be a coalgebra map to a cocommutative coalgebra. The action of a functional
pulled back along `π` commutes with the coaction of `D`. For a homomorphism from a commutative
group, this says that distributions on it act by endomorphisms of its representations. -/
theorem _root_.CoalgHom.corestrictCoact_convolutionAction_convPrecomp {D : Type*} [AddCommMonoid D]
    [Module R D] [Coalgebra R D] [Coalgebra.IsCocomm R D] (π : C →ₗc[R] D)
    (ψ : WithConv (D →ₗ[R] R)) (m : M) :
    corestrictCoact π (convolutionAction (π.convPrecomp ψ) m) =
      (convolutionAction (M := M) (π.convPrecomp ψ)).rTensor D (corestrictCoact π m) := by
  let : Comodule R D M := Corestrict (M := M) π
  have h : convolutionAction (M := M) (π.convPrecomp ψ) =
      coactComponent (R := R) (C := D) ψ.ofConv := LinearMap.ext fun m ↦ by
    rw [convolutionAction_apply, coactComponent_apply, corestrict_coact_apply,
      LinearMap.tensorComponent_map, CoalgHom.convPrecomp_apply_ofConv, LinearMap.id_apply,
      CoalgHom.toLinearMap_eq_ofClass]
  have hψ : (TensorProduct.lid R D).toLinearMap ∘ₗ ψ.ofConv.rTensor D ∘ₗ Coalgebra.comul =
      LinearMap.tensorComponent ψ.ofConv ∘ₗ Coalgebra.comul := LinearMap.ext fun d ↦ by
    rw [LinearMap.comp_apply (LinearMap.tensorComponent _), ← Coalgebra.comm_comul R d,
      LinearMap.tensorComponent_def, LinearMap.comp_apply (TensorProduct.rid R D).toLinearMap,
      LinearMap.lTensor_comm]
    exact (TensorProduct.rid_comm _).symm
  rw [h, ← corestrict_coact]
  exact (ψ.ofConv.coactComponentEndOfCentral (M := M) hψ).coact_apply_of_toLinearMap_eq
    (LinearMap.coactComponentEndOfCentral_toLinearMap _ hψ) m

end TauCeti.Comodule
