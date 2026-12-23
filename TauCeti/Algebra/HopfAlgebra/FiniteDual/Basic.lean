/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# The finite dual of a Hopf algebra

For a finite projective bialgebra `H` over a commutative semiring `k`, the linear dual carries the
transposed bialgebra structure. Its multiplication is convolution, while its comultiplication and
counit are characterized by

```text
Delta(phi)(x tensor y) = phi (x * y),        epsilon(phi) = phi(1).
```

If `H` is a Hopf algebra, precomposition with its antipode is the antipode of the dual. This is
the algebraic construction underlying Cartier duality for finite locally free commutative group
schemes. The present file builds the finite locally free Hopf dual over a general affine base; the
scheme-level duality remains a separate step.

## Main declarations

* `TauCeti.ConvolutionDual`: the convolution algebra on the linear dual.
* `TauCeti.ConvolutionDual.contractionEquiv`: tensors in `M ⊗[k] H` as linear maps from the
  convolution dual of a finite projective module `H` to `M`.
* `TauCeti.ConvolutionDual.evalAlgEquiv`: evaluation identifies a finite projective algebra with
  the convolution algebra of its dual coalgebra.
* `TauCeti.ConvolutionDual.submodule_eq_top_of_forall_ofConv_eq_zero`: a submodule of a space
  covered by finite duals is everything once it separates the points of the predual spaces.
* `TauCeti.ConvolutionDual.instBialgebra`: the bialgebra obtained by transposing multiplication and
  unit.
* `TauCeti.ConvolutionDual.instHopfAlgebra`: the Hopf structure obtained by transposing the
  antipode.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), Section 11.c, with Aside 11.17 for a base ring.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v

/-- The linear dual, wrapped to select convolution multiplication when a coalgebra structure is
available.

The `WithConv` wrapper selects Mathlib's convolution multiplication on linear maps. -/
abbrev ConvolutionDual (k : Type u) (H : Type v) [CommSemiring k] [AddCommMonoid H]
    [Module k H] : Type _ :=
  WithConv (Module.Dual k H)

namespace ConvolutionDual

section Evaluation

variable {k : Type u} {H : Type v} [CommSemiring k] [AddCommMonoid H] [Module k H]
  [Coalgebra k H]

open scoped _root_.Coalgebra

/-- Evaluate convolution by contracting the first coproduct factor before applying the second
functional. -/
theorem mul_apply_eq_rTensor (φ ψ : ConvolutionDual k H) (h : H) :
    (φ * ψ) h = ψ.ofConv (TensorProduct.lid k H (φ.ofConv.rTensor H (Coalgebra.comul h))) := by
  simp [← (ℛ k h).eq, (ℛ k h).convMul_apply]

/-- Evaluate convolution by contracting the second coproduct factor before applying the first
functional. -/
theorem mul_apply_eq_lTensor (φ ψ : ConvolutionDual k H) (h : H) :
    (φ * ψ) h = φ.ofConv (TensorProduct.rid k H (ψ.ofConv.lTensor H (Coalgebra.comul h))) := by
  simp [← (ℛ k h).eq, (ℛ k h).convMul_apply, mul_comm]

end Evaluation

/-- The convolution dual of a finite projective module is finite. -/
noncomputable instance instFinite (k : Type u) (H : Type v) [CommSemiring k]
    [AddCommMonoid H] [Module k H] [Module.Finite k H] [Module.Projective k H] :
    Module.Finite k (ConvolutionDual k H) := by
  exact Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm

/-- The convolution dual of a finite projective module is projective. -/
noncomputable instance instProjective (k : Type u) (H : Type v) [CommSemiring k]
    [AddCommMonoid H] [Module k H] [Module.Finite k H] [Module.Projective k H] :
    Module.Projective k (ConvolutionDual k H) := by
  exact Module.Projective.of_equiv (WithConv.linearEquiv k (Module.Dual k H)).symm

section LinearAlgebra

variable (k : Type u) (H : Type v) [CommSemiring k] [AddCommMonoid H] [Module k H]
  [Module.Finite k H] [Module.Projective k H]

/-- Forget the convolution wrappers on both factors of a tensor of finite-dual elements. -/
private noncomputable def tensorUnwrap :
    ConvolutionDual k H ⊗[k] ConvolutionDual k H ≃ₗ[k]
      Module.Dual k H ⊗[k] Module.Dual k H :=
  TensorProduct.congr (WithConv.linearEquiv k _) (WithConv.linearEquiv k _)

/-- A tensor of finite-dual functionals is equivalently a functional on the tensor square.

This transports Mathlib's `TensorProduct.dualDistribEquiv` across the convolution wrappers. -/
noncomputable def dualDistribEquiv :
    ConvolutionDual k H ⊗[k] ConvolutionDual k H ≃ₗ[k] Module.Dual k (H ⊗[k] H) :=
  (tensorUnwrap k H).trans (TensorProduct.dualDistribEquiv k H H)

private theorem dualDistribEquiv_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (z : H ⊗[k] H) :
    dualDistribEquiv k H w z =
      TensorProduct.dualDistrib k H H ((tensorUnwrap k H) w) z := by
  simp only [dualDistribEquiv, LinearEquiv.trans_apply,
    ← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_dualDistribEquiv]

/-- A pure tensor of finite-dual functionals evaluates componentwise. -/
@[simp, grind =]
theorem dualDistribEquiv_tmul_apply (phi psi : ConvolutionDual k H) (x y : H) :
    dualDistribEquiv k H (phi ⊗ₜ[k] psi) (x ⊗ₜ[k] y) =
      phi.ofConv x * psi.ofConv y := by
  simp [dualDistribEquiv_apply, tensorUnwrap]

/-- Evaluate three finite-dual functionals on a right-associated triple tensor. -/
private noncomputable def evalTripleEquiv :
    ConvolutionDual k H ⊗[k] (ConvolutionDual k H ⊗[k] ConvolutionDual k H) ≃ₗ[k]
      Module.Dual k (H ⊗[k] (H ⊗[k] H)) :=
  (TensorProduct.congr (WithConv.linearEquiv k _) (dualDistribEquiv k H)).trans
    (TensorProduct.dualDistribEquiv k H (H ⊗[k] H))

private theorem evalTripleEquiv_tmul_tmul_apply
    (phi psi chi : ConvolutionDual k H) (x y z : H) :
    evalTripleEquiv k H (phi ⊗ₜ[k] (psi ⊗ₜ[k] chi)) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      phi.ofConv x * (psi.ofConv y * chi.ofConv z) := by
  simp [evalTripleEquiv, mul_comm]

private theorem evalTripleEquiv_tmul_apply
    (phi : ConvolutionDual k H) (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x y z : H) :
    evalTripleEquiv k H (phi ⊗ₜ[k] w) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      phi.ofConv x * dualDistribEquiv k H w (y ⊗ₜ[k] z) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, mul_add]
        using congrArg₂ (· + ·) hw₁ hw₂
  | tmul psi chi => rw [evalTripleEquiv_tmul_tmul_apply, dualDistribEquiv_tmul_apply]

private theorem evalTripleEquiv_assoc_tmul_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (chi : ConvolutionDual k H) (x y z : H) :
    evalTripleEquiv k H ((TensorProduct.assoc k _ _ _).toLinearMap (w ⊗ₜ[k] chi))
        (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      dualDistribEquiv k H w (x ⊗ₜ[k] y) * chi.ofConv z := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, add_mul]
        using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      rw [LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
        evalTripleEquiv_tmul_tmul_apply, dualDistribEquiv_tmul_apply, mul_assoc]

/-- `dualDistribEquiv` packaged in the convolution algebra on functionals on the tensor square. -/
private noncomputable def evalTensorConv :
    ConvolutionDual k H ⊗[k] ConvolutionDual k H →ₗ[k]
      WithConv (Module.Dual k (H ⊗[k] H)) :=
  (WithConv.linearEquiv k _).symm.toLinearMap ∘ₗ (dualDistribEquiv k H).toLinearMap

private theorem evalTensorConv_tmul (phi psi : ConvolutionDual k H) :
    evalTensorConv k H (phi ⊗ₜ[k] psi) = WithConv.mulTensor phi psi := by
  apply WithConv.ofConv_injective
  apply TensorProduct.ext'
  intro x y
  simp [evalTensorConv]

@[simp]
private theorem evalTensorConv_ofConv (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) :
    (evalTensorConv k H w).ofConv = dualDistribEquiv k H w :=
  rfl

private theorem dualDistribEquiv_comm_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x y : H) :
    dualDistribEquiv k H (TensorProduct.comm k _ _ w) (x ⊗ₜ[k] y) =
      dualDistribEquiv k H w (y ⊗ₜ[k] x) := by
  have hcomm :
      (tensorUnwrap k H) (TensorProduct.comm k _ _ w) =
        TensorProduct.comm k _ _ ((tensorUnwrap k H) w) :=
    TensorProduct.map_comm _ _ w
  rw [dualDistribEquiv_apply, dualDistribEquiv_apply, hcomm]
  exact (TensorProduct.dualDistrib_apply_comm ((tensorUnwrap k H) w) (x ⊗ₜ[k] y)).symm

end LinearAlgebra

section Contraction

variable {k M A : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M] [AddCommMonoid A]
  [Module k A] [Module.Finite k A] [Module.Projective k A]

/-- For a finite projective module `A`, tensors in `M ⊗[k] A` are the linear maps from the
convolution dual of `A` to `M`, by contraction of the second factor. This is
`LinearMap.tensorComponentEquiv` across the convolution wrapper. -/
noncomputable def contractionEquiv : M ⊗[k] A ≃ₗ[k] (ConvolutionDual k A →ₗ[k] M) :=
  LinearMap.tensorComponentEquiv ≪≫ₗ
    LinearEquiv.arrowCongr (WithConv.linearEquiv k (Module.Dual k A)).symm (.refl k M)

/-- The linear map of a tensor contracts its second factor. -/
@[simp]
theorem contractionEquiv_apply (θ : M ⊗[k] A) (φ : ConvolutionDual k A) :
    contractionEquiv θ φ = LinearMap.tensorComponent φ.ofConv θ := by
  simp [contractionEquiv, LinearEquiv.arrowCongr_apply]

/-- Contracting the tensor of a linear map evaluates the map. -/
@[simp]
theorem tensorComponent_contractionEquiv_symm (f : ConvolutionDual k A →ₗ[k] M)
    (φ : ConvolutionDual k A) :
    LinearMap.tensorComponent φ.ofConv (contractionEquiv.symm f) = f φ := by
  rw [← contractionEquiv_apply, LinearEquiv.apply_symm_apply]

end Contraction

section Coalgebra

variable (k : Type u) (H : Type v) [CommSemiring k] [Semiring H] [Algebra k H]
  [Module.Finite k H] [Module.Projective k H]

/-- The comultiplication and counit on the finite dual, obtained by transposing multiplication
and unit on the original algebra. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct k (ConvolutionDual k H) where
  comul := (dualDistribEquiv k H).symm.toLinearMap ∘ₗ
    (LinearMap.mul' k H).dualMap ∘ₗ (WithConv.linearEquiv k _).toLinearMap
  counit := LinearMap.applyₗ (1 : H) ∘ₗ (WithConv.linearEquiv k _).toLinearMap

/-- Evaluating the finite-dual comultiplication gives the transpose of multiplication on `H`. -/
@[simp, grind =]
theorem dualDistribEquiv_comul (phi : ConvolutionDual k H) :
    dualDistribEquiv k H (Coalgebra.comul phi) =
      phi.ofConv.comp (LinearMap.mul' k H) := by
  simp [CoalgebraStruct.comul, LinearMap.dualMap_apply']

/-- Pointwise form of the characteristic equation for the finite-dual comultiplication. -/
@[grind =]
theorem dualDistribEquiv_comul_apply (phi : ConvolutionDual k H) (x y : H) :
    dualDistribEquiv k H (Coalgebra.comul phi) (x ⊗ₜ[k] y) =
      phi.ofConv (x * y) := by
  rw [dualDistribEquiv_comul]
  simp only [LinearMap.comp_apply, LinearMap.mul'_apply]

/-- The finite-dual counit is evaluation at one. -/
@[simp, grind =]
theorem counit_apply (phi : ConvolutionDual k H) :
    Coalgebra.counit (R := k) phi = phi.ofConv 1 := by
  simp [CoalgebraStruct.counit]

private theorem evalTripleEquiv_assoc_comul_rTensor_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x y z : H) :
    evalTripleEquiv k H
        ((TensorProduct.assoc k _ _ _).toLinearMap
          ((Coalgebra.comul (R := k) (A := ConvolutionDual k H)).rTensor _ w))
        (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      dualDistribEquiv k H w ((x * y) ⊗ₜ[k] z) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      rw [LinearMap.rTensor_tmul, evalTripleEquiv_assoc_tmul_apply,
        dualDistribEquiv_comul_apply, dualDistribEquiv_tmul_apply]

private theorem evalTripleEquiv_comul_lTensor_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x y z : H) :
    evalTripleEquiv k H
        ((Coalgebra.comul (R := k) (A := ConvolutionDual k H)).lTensor _ w)
        (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      dualDistribEquiv k H w (x ⊗ₜ[k] (y * z)) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      rw [LinearMap.lTensor_tmul, evalTripleEquiv_tmul_apply,
        dualDistribEquiv_comul_apply, dualDistribEquiv_tmul_apply]

private theorem lid_counit_rTensor_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x : H) :
    ((TensorProduct.lid k (ConvolutionDual k H))
        ((Coalgebra.counit (R := k) (A := ConvolutionDual k H)).rTensor _ w)).ofConv x =
      dualDistribEquiv k H w ((1 : H) ⊗ₜ[k] x) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, WithConv.ofConv_add, LinearMap.add_apply]
        using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, dualDistribEquiv_tmul_apply,
        WithConv.ofConv_smul, LinearMap.smul_apply, counit_apply]
      simp only [smul_eq_mul]

private theorem rid_counit_lTensor_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x : H) :
    ((TensorProduct.rid k (ConvolutionDual k H))
        ((Coalgebra.counit (R := k) (A := ConvolutionDual k H)).lTensor _ w)).ofConv x =
      dualDistribEquiv k H w (x ⊗ₜ[k] (1 : H)) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, WithConv.ofConv_add, LinearMap.add_apply]
        using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, dualDistribEquiv_tmul_apply,
        WithConv.ofConv_smul, LinearMap.smul_apply, counit_apply]
      simp only [smul_eq_mul, mul_comm]

/-- The coalgebra structure on the finite dual, obtained by transposing multiplication and unit
on the original algebra. -/
noncomputable instance instCoalgebra : Coalgebra k (ConvolutionDual k H) where
  coassoc := by
    ext phi
    apply (evalTripleEquiv k H).injective
    apply TensorProduct.ext_threefold'
    intro x y z
    simp only [LinearMap.comp_apply]
    rw [evalTripleEquiv_assoc_comul_rTensor_apply, evalTripleEquiv_comul_lTensor_apply]
    simp [mul_assoc]
  rTensor_counit_comp_comul := by
    ext phi
    apply (TensorProduct.lid k (ConvolutionDual k H)).injective
    apply WithConv.ofConv_injective
    ext x
    rw [LinearMap.comp_apply, lid_counit_rTensor_apply, dualDistribEquiv_comul_apply]
    simp only [one_mul, TensorProduct.lid_tmul, TensorProduct.mk_apply, one_smul]
  lTensor_counit_comp_comul := by
    ext phi
    apply (TensorProduct.rid k (ConvolutionDual k H)).injective
    apply WithConv.ofConv_injective
    ext x
    rw [LinearMap.comp_apply, rid_counit_lTensor_apply, dualDistribEquiv_comul_apply]
    simp only [mul_one, TensorProduct.rid_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply, one_smul]

private theorem evalTensorConv_comul (phi : ConvolutionDual k H) :
    evalTensorConv k H (Coalgebra.comul phi) =
      WithConv.toConv (phi.ofConv.comp (LinearMap.mul' k H)) := by
  apply WithConv.ofConv_injective
  exact dualDistribEquiv_comul k H phi

end Coalgebra

section AlgebraEvaluation

variable (k : Type u) (H : Type v) [CommSemiring k] [Semiring H] [Algebra k H]
  [Module.Finite k H] [Module.Projective k H]

/-- Evaluation into the double convolution dual as a linear equivalence. -/
private noncomputable def evalLinearEquiv :
    H ≃ₗ[k] ConvolutionDual k (ConvolutionDual k H) :=
  (Module.evalEquiv k H).trans
    ((WithConv.linearEquiv k (Module.Dual k H)).dualMap.trans
      (WithConv.linearEquiv k (Module.Dual k (ConvolutionDual k H))).symm)

private theorem evalLinearEquiv_apply_apply (x : H) (phi : ConvolutionDual k H) :
    (evalLinearEquiv k H x).ofConv phi = phi.ofConv x :=
  (rfl)

/-- **A finite projective algebra is canonically isomorphic to the convolution algebra of its
dual coalgebra.**

The dual `ConvolutionDual k H` of a finite projective algebra `H` is a coalgebra, and the
equivalence sends `x` to evaluation at `x`. Only the algebra structure of `H` is used. -/
noncomputable def evalAlgEquiv : H ≃ₐ[k] ConvolutionDual k (ConvolutionDual k H) :=
  AlgEquiv.ofLinearEquiv (evalLinearEquiv k H)
    (fun x y ↦ by
      apply WithConv.ofConv_injective
      ext phi
      rw [evalLinearEquiv_apply_apply]
      symm
      calc
        ((evalLinearEquiv k H x) * (evalLinearEquiv k H y)).ofConv phi =
            dualDistribEquiv k H (Coalgebra.comul phi) (x ⊗ₜ[k] y) := by
          rw [LinearMap.convMul_apply]
          generalize Coalgebra.comul (R := k) phi = z
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ hz₁ hz₂ =>
              simpa only [map_add, LinearMap.add_apply] using
                congrArg₂ (fun a b => a + b) hz₁ hz₂
          | tmul a b => simp [evalLinearEquiv_apply_apply]
        _ = phi.ofConv (x * y) := dualDistribEquiv_comul_apply k H phi x y)

/-- The double-dual algebra equivalence evaluates a functional at the original element. -/
@[simp, grind =]
theorem evalAlgEquiv_apply_apply (x : H) (phi : ConvolutionDual k H) :
    (evalAlgEquiv k H x).ofConv phi = phi.ofConv x :=
  (rfl)

/-- The inverse double-dual algebra equivalence is characterized by evaluation. -/
@[simp, grind =]
theorem evalAlgEquiv_symm_apply_apply
    (Phi : ConvolutionDual k (ConvolutionDual k H)) (phi : ConvolutionDual k H) :
    phi.ofConv ((evalAlgEquiv k H).symm Phi) = Phi.ofConv phi := by
  rw [← evalAlgEquiv_apply_apply]
  simp

end AlgebraEvaluation

section Spanning

/-- **Separating submodules of a union of finite duals are everything.** Let
`t i : ConvolutionDual K (A i) → C` be linear maps from the duals of finite-dimensional spaces
`A i` that together cover `C`, and let `P` be a submodule of `C`. If for every `i` the only
`a ∈ A i` killed by all functionals `x` with `t i x ∈ P` is `a = 0`, then `P = ⊤`. -/
theorem submodule_eq_top_of_forall_ofConv_eq_zero {K : Type*} [Field K] {ι : Type*}
    {A : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ i, FiniteDimensional K (A i)] {C : Type*} [AddCommGroup C] [Module K C]
    (t : ∀ i, ConvolutionDual K (A i) →ₗ[K] C) (ht : ∀ c, ∃ i x, t i x = c)
    {P : Submodule K C} (hP : ∀ i (a : A i), (∀ x, t i x ∈ P → x.ofConv a = 0) → a = 0) :
    P = ⊤ := by
  by_contra hn
  obtain ⟨f, hf, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  apply hf
  ext c
  obtain ⟨i, x, rfl⟩ := ht c
  -- The functional `f` restricted to the stage `i` is evaluation at some `a ∈ A i`, and `a`
  -- is killed by every functional mapping into `P`.
  obtain ⟨a, ha⟩ := (Module.evalEquiv K (A i)).surjective
    (f ∘ₗ t i ∘ₗ (WithConv.linearEquiv K _).symm.toLinearMap)
  have heval (z : ConvolutionDual K (A i)) : z.ofConv a = f (t i z) :=
    LinearMap.congr_fun ha z.ofConv
  rw [LinearMap.zero_apply, ← heval, hP i a fun z hz ↦ (heval z).trans
    ((Submodule.mem_bot K).1 (hzero ▸ Submodule.mem_map_of_mem hz)), map_zero]

end Spanning

section Convolution

variable (k : Type u) (H : Type v) [CommSemiring k] [AddCommMonoid H] [Module k H]
  [Coalgebra k H] [Module.Finite k H] [Module.Projective k H]

private theorem evalTensorConv_mul
    (w z : ConvolutionDual k H ⊗[k] ConvolutionDual k H) :
    evalTensorConv k H (w * z) = evalTensorConv k H w * evalTensorConv k H z := by
  apply LinearMap.map_mul_of_map_mul_tmul
  intro phi chi psi omega
  rw [evalTensorConv_tmul, evalTensorConv_tmul, evalTensorConv_tmul,
    WithConv.mulTensor_convMul]

private theorem ofConv_mul_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x : H) :
    (LinearMap.mul' k (ConvolutionDual k H) w).ofConv x =
      dualDistribEquiv k H w (Coalgebra.comul x) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, WithConv.ofConv_add, LinearMap.add_apply]
        using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      rw [LinearMap.mul'_apply]
      rw [LinearMap.convMul_apply]
      generalize Coalgebra.comul (R := k) (A := H) x = z
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
          simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hz₁ hz₂
      | tmul y z =>
          rw [TensorProduct.map_tmul, LinearMap.mul'_apply, dualDistribEquiv_tmul_apply]

end Convolution

section Bialgebra

variable (k : Type u) (H : Type v) [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Module.Finite k H] [Module.Projective k H]

/-- The bialgebra structure on the finite dual. Multiplication is convolution and the coalgebra
operations are transposes of multiplication and unit on the original bialgebra. -/
noncomputable instance instBialgebra : Bialgebra k (ConvolutionDual k H) :=
  Bialgebra.mk' k (ConvolutionDual k H)
    (by
      rw [counit_apply]
      rw [LinearMap.convOne_apply, Bialgebra.counit_one, map_one])
    (fun {phi psi} ↦ by
      rw [counit_apply, counit_apply, counit_apply, LinearMap.convMul_apply,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
        LinearMap.mul'_apply])
    (by
      apply (dualDistribEquiv k H).injective
      apply TensorProduct.ext'
      intro x y
      simp [Algebra.TensorProduct.one_def])
    (fun {phi psi} ↦ by
      apply (dualDistribEquiv k H).injective
      rw [← evalTensorConv_ofConv, ← evalTensorConv_ofConv, evalTensorConv_mul,
        evalTensorConv_comul, evalTensorConv_comul, evalTensorConv_comul]
      have h := LinearMap.convMul_comp_coalgHom_distrib phi psi (Bialgebra.mulCoalgHom k H)
      have hmul : (Bialgebra.mulCoalgHom k H).toLinearMap = LinearMap.mul' k H :=
        Bialgebra.toLinearMap_mulCoalgHom
      rw [hmul] at h
      simpa only [WithConv.toConv_ofConv] using h)

end Bialgebra

end ConvolutionDual

namespace ConvolutionDual

variable (k : Type u) (H : Type v) [CommSemiring k] [CommSemiring H] [Algebra k H]
  [Module.Finite k H] [Module.Projective k H]

/-- The coalgebra underlying the finite dual is cocommutative. -/
noncomputable instance instIsCocomm : Coalgebra.IsCocomm k (ConvolutionDual k H) where
  comm_comp_comul := by
    ext phi
    apply (dualDistribEquiv k H).injective
    apply TensorProduct.ext'
    intro x y
    simp [dualDistribEquiv_comm_apply, mul_comm]

end ConvolutionDual

namespace ConvolutionDual

section HopfAlgebraStruct

variable (k : Type u) (H : Type v) [CommSemiring k] [Semiring H] [HopfAlgebraStruct k H]
  [Module.Finite k H] [Module.Projective k H]

/-- The antipode operation on the finite dual, obtained by transposing the antipode of the
original Hopf algebra. -/
noncomputable instance instHopfAlgebraStruct :
    HopfAlgebraStruct k (ConvolutionDual k H) where
  antipode := (WithConv.linearEquiv k _).symm.toLinearMap ∘ₗ
      (HopfAlgebra.antipode k (A := H)).dualMap ∘ₗ
        (WithConv.linearEquiv k _).toLinearMap

/-- The finite-dual antipode acts by precomposition with the original antipode. -/
@[simp, grind =]
theorem antipode_apply (phi : ConvolutionDual k H) (x : H) :
    (HopfAlgebra.antipode k (A := ConvolutionDual k H) phi).ofConv x =
      phi.ofConv (HopfAlgebra.antipode k x) := by
  simp [HopfAlgebraStruct.antipode]

private theorem dualDistribEquiv_map_antipode_left_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (z : H ⊗[k] H) :
    dualDistribEquiv k H
        (TensorProduct.map (HopfAlgebra.antipode k (A := ConvolutionDual k H))
          LinearMap.id w) z =
      dualDistribEquiv k H w
        (TensorProduct.map (HopfAlgebra.antipode k (A := H)) LinearMap.id z) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
          simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hz₁ hz₂
      | tmul x y =>
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul, dualDistribEquiv_tmul_apply,
            dualDistribEquiv_tmul_apply, antipode_apply]
          rfl

private theorem dualDistribEquiv_map_antipode_right_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (z : H ⊗[k] H) :
    dualDistribEquiv k H
        (TensorProduct.map LinearMap.id
          (HopfAlgebra.antipode k (A := ConvolutionDual k H)) w) z =
      dualDistribEquiv k H w
        (TensorProduct.map LinearMap.id (HopfAlgebra.antipode k (A := H)) z) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
          simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hz₁ hz₂
      | tmul x y =>
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul, dualDistribEquiv_tmul_apply,
            dualDistribEquiv_tmul_apply, antipode_apply]
          rfl

end HopfAlgebraStruct

section HopfAlgebra

variable (k : Type u) (H : Type v) [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  [Module.Finite k H] [Module.Projective k H]

/-- The Hopf algebra structure on the finite dual. Its antipode is precomposition with the
antipode of the original finite projective Hopf algebra. -/
noncomputable instance instHopfAlgebra : HopfAlgebra k (ConvolutionDual k H) :=
  HopfAlgebra.ofConvInverse
    (HopfAlgebra.antipode k (A := ConvolutionDual k H))
    (by
      apply WithConv.ofConv_injective
      ext phi x
      rw [LinearMap.convMul_apply, ofConv_mul_apply, dualDistribEquiv_map_antipode_left_apply]
      rw [dualDistribEquiv_comul]
      simp only [LinearMap.comp_apply]
      rw [← LinearMap.rTensor_def, HopfAlgebra.mul_antipode_rTensor_comul_apply]
      rw [LinearMap.convOne_apply, counit_apply, LinearMap.convAlgebraMap_apply,
        Algebra.algebraMap_eq_smul_one, map_smul]
      simp only [smul_eq_mul, Algebra.algebraMap_self_apply]
      rw [mul_comm])
    (by
      apply WithConv.ofConv_injective
      ext phi x
      rw [LinearMap.convMul_apply, ofConv_mul_apply, dualDistribEquiv_map_antipode_right_apply]
      rw [dualDistribEquiv_comul]
      simp only [LinearMap.comp_apply]
      rw [← LinearMap.lTensor_def, HopfAlgebra.mul_antipode_lTensor_comul_apply]
      rw [LinearMap.convOne_apply, counit_apply, LinearMap.convAlgebraMap_apply,
        Algebra.algebraMap_eq_smul_one, map_smul]
      simp only [smul_eq_mul, Algebra.algebraMap_self_apply]
      rw [mul_comm])

end HopfAlgebra

end ConvolutionDual

end TauCeti
