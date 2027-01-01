/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Dual
import TauCeti.LinearAlgebra.Exact

/-!
# Kernels of maps of projective modules after base change

Let `d : M → N` be a linear map of projective `R`-modules, with `M` finite, and let
`Q = M^* ⧸ d^*(N^*)` be the cokernel of its dual. For every `R`-algebra `A`, the kernel of the base
change `A ⊗ M → A ⊗ N` is the `A`-module of `R`-linear maps `Q → A`
(`LinearMap.kerBaseChangeEquivHomDualCokernel`): an element `x` of the kernel corresponds to the
map sending the class of `φ` to the value at `x` of the base change of `φ`
(`LinearMap.kerBaseChangeEquivHomDualCokernel_apply_mk`). So although the formation of kernels does
not commute with base change, the functor `A ↦ ker (A ⊗ d)` is corepresented by one finite module,
naturally in `A` (`LinearMap.kerBaseChangeEquivHomDualCokernel_rTensor`).

For maps between finite projective modules, exactness after extension of scalars to a field passes
to the dual maps (`Function.Exact.lTensor_dualMap`).

The underlying `R`-linear statement, for an arbitrary coefficient module in place of `A`, is
`TauCeti.kerRTensorEquivHomDualCokernel`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique* III, 7.7.6.
-/

public section

open Module TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Projective R M] [AddCommGroup N] [Module R N] [Projective R N]

/-- The `R`-linear equivalence underlying `LinearMap.kerBaseChangeEquivHomDualCokernel`. -/
private noncomputable def kerBaseChangeEquivHomDualCokernelAux (d : M →ₗ[R] N) (A : Type*)
    [CommRing A] [Algebra R A] :
    ker (d.baseChange A) ≃ₗ[R] (Dual R M ⧸ range d.dualMap →ₗ[R] A) :=
  ((TensorProduct.comm R A M).ofSubmodules ((ker (d.baseChange A)).restrictScalars R)
    (ker (d.rTensor A)) (by
      ext x
      obtain ⟨y, rfl⟩ := (TensorProduct.comm R A M).surjective x
      simp [LinearMap.rTensor_comm, LinearMap.baseChange_eq_lTensor])) ≪≫ₗ
    TauCeti.kerRTensorEquivHomDualCokernel A d

private theorem kerBaseChangeEquivHomDualCokernelAux_apply_mk (d : M →ₗ[R] N) (A : Type*)
    [CommRing A] [Algebra R A] (x : ker (d.baseChange A)) (φ : Dual R M) :
    kerBaseChangeEquivHomDualCokernelAux d A x (Submodule.Quotient.mk φ) =
      φ.baseChange A (x : A ⊗[R] M) := by
  have h (y : A ⊗[R] M) : TauCeti.tensorEquivDualHom R M A (TensorProduct.comm R A M y) φ =
      φ.baseChange A y := by
    rw [TauCeti.tensorEquivDualHom_comm, LinearMap.tensorComponentEquiv_eq_flip_baseChange,
      LinearMap.flip_apply]
  exact (TauCeti.kerRTensorEquivHomDualCokernel_apply_mk A d _ φ).trans (h x)

/-- **Kernels after base change are corepresentable.** For a linear map `d : M → N` of projective
modules, with `M` finite, and an `R`-algebra `A`, the kernel of `A ⊗ M → A ⊗ N` is the `A`-module
of `R`-linear maps to `A` from the cokernel of the dual of `d`. The map attached to `x` sends the
class of `φ` to the value of the base change of `φ` at `x`. -/
noncomputable def kerBaseChangeEquivHomDualCokernel (d : M →ₗ[R] N) (A : Type*) [CommRing A]
    [Algebra R A] :
    ker (d.baseChange A) ≃ₗ[A] (Dual R M ⧸ range d.dualMap →ₗ[R] A) :=
  { kerBaseChangeEquivHomDualCokernelAux d A with
    map_smul' a x := by
      ext φ
      simp [kerBaseChangeEquivHomDualCokernelAux_apply_mk] }

/-- The linear map attached to an element `x` of the kernel sends the class of `φ` to the value at
`x` of the base change of `φ`. -/
@[simp]
theorem kerBaseChangeEquivHomDualCokernel_apply_mk (d : M →ₗ[R] N) (A : Type*) [CommRing A]
    [Algebra R A] (x : ker (d.baseChange A)) (φ : Dual R M) :
    d.kerBaseChangeEquivHomDualCokernel A x (Submodule.Quotient.mk φ) =
      φ.baseChange A (x : A ⊗[R] M) :=
  kerBaseChangeEquivHomDualCokernelAux_apply_mk d A x φ

/-- The equivalences `LinearMap.kerBaseChangeEquivHomDualCokernel` are natural in the algebra: for
an algebra map `f : A → B`, composition with `f` corresponds to the map `A ⊗ M → B ⊗ M`. -/
theorem kerBaseChangeEquivHomDualCokernel_rTensor (d : M →ₗ[R] N) {A B : Type*} [CommRing A]
    [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (x : ker (d.baseChange A))
    (y : ker (d.baseChange B)) (h : (y : B ⊗[R] M) = f.toLinearMap.rTensor M x) :
    d.kerBaseChangeEquivHomDualCokernel B y =
      f.toLinearMap ∘ₗ d.kerBaseChangeEquivHomDualCokernel A x := by
  let := f.toAlgebra
  have : IsScalarTower R A B := .of_algHom f
  ext φ
  simp only [Submodule.mkQ_apply, LinearMap.comp_apply, kerBaseChangeEquivHomDualCokernel_apply_mk]
  -- For the algebra structure of `f` on `B`, the maps `Algebra.linearMap A B` and `f` agree.
  exact h ▸ Module.Dual.baseChange_rTensor φ (x : A ⊗[R] M)

end LinearMap

/-- **Exactness of the dual complex on a fibre.** Let `M --f--> N --g--> P` be maps of finite
projective `R`-modules which become exact after extension of scalars to a field `K`. Then so do the
dual maps `P^* → N^* → M^*`. -/
theorem Function.Exact.lTensor_dualMap {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} {K : Type*} [Field K] [Algebra R K]
    (h : Function.Exact (f.lTensor K) (g.lTensor K)) :
    Function.Exact (g.dualMap.lTensor K) (f.dualMap.lTensor K) := by
  have h' : Function.Exact (f.baseChange K) (g.baseChange K) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using h
  exact (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := K) (M := P))
    (e₂ := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := K) (M := N))
    (e₃ := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := K) (M := M))
    (f₁₂ := g.dualMap.baseChange K) (f₂₃ := f.dualMap.baseChange K)
    (by simpa using (g.baseChangeEvaluation_comp_baseChange_dualMap (A := K)).symm)
    (by simpa using (f.baseChangeEvaluation_comp_baseChange_dualMap (A := K)).symm)).1 h'.dualMap
