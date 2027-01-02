/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing.CanonicalElement
public import TauCeti.LinearAlgebra.Coevaluation

/-!
# The evaluation pairing of a finite bialgebra with its dual

Evaluation `(h, f) ↦ f(h)` is a skew-Hopf pairing of a finite projective bialgebra `H` with the
co-opposite `H*ᶜᵒᵖ` of its dual, and it is perfect: its canonical element is the coevaluation
tensor, which is `Σ eᵢ ⊗ eⁱ` for any basis `eᵢ` of `H` if there is one.

## Main definitions

* `TauCeti.SkewHopfPairing.eval`: evaluation, as a skew-Hopf pairing of `H` with `H*ᶜᵒᵖ`.
* `TauCeti.SkewHopfPairing.evalTensor`: the canonical element of that pairing.

## Main results

* `TauCeti.SkewHopfPairing.isCanonicalElement_eval`: `evalTensor` is the canonical element of
  `eval`.
* `Coalgebra.Repr.sum_skewHopfPairing_eval_smul`: the functional `x ↦ f(v x u)` in terms of the
  iterated coproduct of `f`.
* `Module.Basis.evalTensor_eq_sum`: `evalTensor` is `Σ eᵢ ⊗ eⁱ` in any finite basis `eᵢ` of `H`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter IX.
-/

public noncomputable section

open scoped TensorProduct Coalgebra
open Coalgebra WithConv

namespace TauCeti.SkewHopfPairing

section EvalTensor

variable (k H : Type*) [CommSemiring k] [AddCommMonoid H] [Module k H] [Module.Finite k H]
  [Module.Projective k H]

/-- The canonical element of the evaluation pairing of `H` with `H*ᶜᵒᵖ`: the coevaluation tensor
`Σ eᵢ ⊗ eⁱ`, for any basis `eᵢ` of `H` if there is one. -/
def evalTensor : H ⊗[k] Coop (ConvolutionDual k H) :=
  ((Coop.linearEquiv k (ConvolutionDual k H)).symm.toLinearMap ∘ₗ
    (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap).lTensor H
      (coevaluationTensor k H)

/-- `evalTensor k H` is the coevaluation tensor, with its second leg regarded as an element of
`H*ᶜᵒᵖ`. -/
theorem evalTensor_def :
    evalTensor k H = ((Coop.linearEquiv k (ConvolutionDual k H)).symm.toLinearMap ∘ₗ
      (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap).lTensor H
        (coevaluationTensor k H) :=
  (rfl)

variable {k H} in
/-- In a finite basis `eᵢ` of `H`, the canonical element of the evaluation pairing is
`Σ eᵢ ⊗ eⁱ`. -/
theorem _root_.Module.Basis.evalTensor_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    evalTensor k H = ∑ i, b i ⊗ₜ[k] Coop.mk (toConv (b.coord i)) := by
  simp [evalTensor_def, b.coevaluationTensor_eq_sum, map_sum]

end EvalTensor

section Eval

variable (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H] [Module.Finite k H]
  [Module.Projective k H]

/-- Evaluation `(h, f) ↦ f(h)`, as a skew-Hopf pairing of a finite projective bialgebra `H` with the
co-opposite `H*ᶜᵒᵖ` of its dual. -/
def eval : SkewHopfPairing k H (Coop (ConvolutionDual k H)) where
  toLinearMap := ((WithConv.linearEquiv k (Module.Dual k H)).toLinearMap ∘ₗ
    (Coop.linearEquiv k (ConvolutionDual k H)).toLinearMap).flip
  one_left f := by simp [Coop.counit_apply]
  one_right h := by simp
  mul_left h h' f := by
    induction f with | mk f =>
    have h := (ConvolutionDual.dualDistribEquiv_comul_apply k H f h h').symm
    rw [← (ℛ k f).eq] at h
    simpa [Coop.comul_mk, ← (ℛ k f).eq, map_sum, mul_comm] using h
  mul_right h f g := by
    simp [← (ℛ k h).eq, (ℛ k h).convMul_apply]

variable {k H} in
@[simp]
theorem eval_apply (h : H) (f : Coop (ConvolutionDual k H)) :
    eval k H h f = f.val.ofConv h := by
  simp [eval, ← toLinearMap_apply]

variable {k H} in
/-- The functional `x ↦ f(v x u)` is `Σ f₁(u) f₃(v) f₂`, in terms of the coproduct of `f` in
`H*ᶜᵒᵖ`. -/
theorem _root_.Coalgebra.Repr.sum_skewHopfPairing_eval_smul {f : ConvolutionDual k H} {ι : Type*}
    (r : Repr k (Coop.mk f) ι) {κ : ι → Type*} (s : ∀ i, Repr k (r.left i) (κ i)) (u v : H) :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      (eval k H u ((s i).left j) * eval k H v (r.right i)) • (s i).right j =
        Coop.mk (toConv (f.ofConv ∘ₗ LinearMap.mulLeft k v ∘ₗ LinearMap.mulRight k u)) := by
  have h (x : H) : eval k H (v * (x * u)) (Coop.mk f) = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      eval k H u ((s i).left j) * eval k H v (r.right i) * eval k H x ((s i).right j) := by
    rw [apply_mul_left _ r]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [apply_mul_left _ (s i), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- Elements of `H*ᶜᵒᵖ` are determined by their values at the elements of `H`.
  refine Coop.val_injective <| WithConv.ofConv_injective <| LinearMap.ext fun x ↦ ?_
  rw [← eval_apply, ← eval_apply]
  simpa [map_sum] using (h x).symm

/-- The coevaluation tensor is the canonical element of the evaluation pairing. -/
theorem isCanonicalElement_eval : (eval k H).IsCanonicalElement (evalTensor k H) where
  tensorComponent_apply h := by
    have he : eval k H h ∘ₗ (Coop.linearEquiv k (ConvolutionDual k H)).symm.toLinearMap ∘ₗ
        (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap = Module.Dual.eval k H h := by
      ext f
      simp
    rw [evalTensor_def, LinearMap.tensorComponent_lTensor, he, TensorProduct.tensorComponent_eval]
    simp
  tensorComponent_comm f := by
    have hf : (eval k H).toLinearMap.flip f = f.val.ofConv := by
      ext h
      simp
    rw [evalTensor_def, ← LinearMap.rTensor_comm, LinearMap.tensorComponent_rTensor, hf]
    ext h
    simp [LinearMap.tensorComponent_apply_eq_dualTensorHom]

end Eval

end TauCeti.SkewHopfPairing
