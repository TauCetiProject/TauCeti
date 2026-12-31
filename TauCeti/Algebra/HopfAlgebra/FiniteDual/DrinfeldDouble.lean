/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import TauCeti.Algebra.HopfAlgebra.Frobenius
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing.Double.RMatrix
public import TauCeti.LinearAlgebra.Coevaluation

/-!
# The Drinfeld double of a finite-dimensional Hopf algebra

Evaluation is a skew-Hopf pairing of a finite projective bialgebra `H` with the co-opposite `H*ᶜᵒᵖ`
of its dual, and it is perfect: its canonical element is the coevaluation tensor `Σ eᵢ ⊗ eⁱ`. For a
finite-dimensional Hopf algebra `H` over a field, the double of this pairing is the Drinfeld double
`D(H)`. It is a Hopf algebra on the coalgebra `H ⊗ H*ᶜᵒᵖ`, it contains `H` and `H*ᶜᵒᵖ` as Hopf
subalgebras, and it is quasitriangular with R-matrix `Σ eᵢ ⊗ eⁱ`.

The Hopf structure, the inclusions `includeA` of `H` and `includeB` of `H*ᶜᵒᵖ`, and the universal
property `liftEquiv` are those of `TauCeti.SkewHopfPairing.Double`. This file computes the exchange
rule between the two factors.

## Main definitions

* `TauCeti.SkewHopfPairing.eval`: evaluation, as a skew-Hopf pairing of `H` with `H*ᶜᵒᵖ`.
* `TauCeti.SkewHopfPairing.evalTensor`: the canonical element of that pairing.
* `TauCeti.DrinfeldDouble`: the Drinfeld double `D(H)`.
* `TauCeti.DrinfeldDouble.rMatrix`: the canonical R-matrix of `D(H)`.

## Main results

* `TauCeti.DrinfeldDouble.includeB_mul_includeA`: the exchange rule
  `f h = Σ h₂ f(h₃ · S⁻¹(h₁))` in `D(H)`.
* `TauCeti.DrinfeldDouble.isCompatible_eval_iff`: a pair of algebra maps out of `H` and `H*ᶜᵒᵖ`
  extends to `D(H)` exactly when it satisfies this rule.
* `TauCeti.DrinfeldDouble.finrank_eq`: `dim D(H) = (dim H)²`.
* `TauCeti.DrinfeldDouble.coe_rMatrix_R`: the R-matrix is the image of the canonical element.
* `TauCeti.DrinfeldDouble.coe_rMatrix_R_eq_sum`: the R-matrix is `Σ eᵢ ⊗ eⁱ` in any basis.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, §7.14.
* C. Kassel, *Quantum Groups*, Chapter IX.
-/

public noncomputable section

open scoped TensorProduct Coalgebra
open Coalgebra WithConv

namespace TauCeti

/-! ### The evaluation pairing -/

namespace SkewHopfPairing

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
theorem evalTensor_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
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

/-- The coevaluation tensor is the canonical element of the evaluation pairing. -/
theorem isCanonicalElement_eval : (eval k H).IsCanonicalElement (evalTensor k H) where
  tensorComponent_apply h := by
    have key (z : H ⊗[k] Module.Dual k H) :
        LinearMap.tensorComponent (Module.Dual.eval k H h) z =
          dualTensorHom k H H (TensorProduct.comm k _ _ z) h := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | tmul x y => simp
    have he : eval k H h ∘ₗ (Coop.linearEquiv k (ConvolutionDual k H)).symm.toLinearMap ∘ₗ
        (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap = Module.Dual.eval k H h := by
      ext f
      simp
    rw [evalTensor_def, LinearMap.tensorComponent_lTensor, he, key]
    simp
  tensorComponent_comm f := by
    have hf : (eval k H).toLinearMap.flip f = f.val.ofConv := by
      ext h
      simp
    rw [evalTensor_def, ← LinearMap.rTensor_comm, LinearMap.tensorComponent_rTensor, hf]
    ext h
    simp [LinearMap.tensorComponent_apply_eq_dualTensorHom]

variable {k H} in
/-- The functional `x ↦ f(v x u)` is `Σ f₁(u) f₃(v) f₂`, in terms of the coproduct of `f` in
`H*ᶜᵒᵖ`. -/
private theorem sum_eval_smul {f : ConvolutionDual k H} {ι : Type*} (r : Repr k (Coop.mk f) ι)
    {κ : ι → Type*} (s : ∀ i, Repr k (r.left i) (κ i)) (u v : H) :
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

end Eval

end SkewHopfPairing

/-! ### The double -/

open SkewHopfPairing SkewHopfPairing.Double

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- The Drinfeld double `D(H)` of a finite-dimensional Hopf algebra `H` over a field: the double of
the evaluation pairing of `H` with `H*ᶜᵒᵖ`. It is a Hopf algebra with underlying coalgebra
`H ⊗ H*ᶜᵒᵖ`, in which `f h = Σ h₂ f(h₃ · S⁻¹(h₁))` for `h` in `H` and `f` in `H*`
(`TauCeti.DrinfeldDouble.includeB_mul_includeA`). -/
abbrev DrinfeldDouble : Type _ :=
  Double (R := k) (A := H) (B := Coop (ConvolutionDual k H)) (eval k H)

namespace DrinfeldDouble

variable {k H}

variable {C : Type*} [Semiring C] [Algebra k C]

/-- The right side of the exchange rule of the double of the evaluation pairing, for maps `f` out of
`H` and `g` out of `H*ᶜᵒᵖ`, in terms of the coproducts of `h` in `H` rather than those of `p`. -/
private theorem sum_contractBoth_eq (f : H →ₗ[k] C) (g : Coop (ConvolutionDual k H) →ₗ[k] C)
    {p : ConvolutionDual k H} {ι' : Type*} (r' : Repr k (Coop.mk p) ι') {κ' : ι' → Type*}
    (s' : ∀ i, Repr k (r'.left i) (κ' i)) {h : H} {ι : Type*} (r : Repr k h ι) {κ : ι → Type*}
    (s : ∀ i, Repr k (r.right i) (κ i)) :
    ∑ i ∈ r'.index, ∑ j ∈ (s' i).index,
      f ((contractBoth (R := k) (A := H) (B := Coop (ConvolutionDual k H)) (eval k H)).action
        ((s' i).left j ⊗ₜ[k] Coop.mk (r'.right i)) h) * g ((s' i).right j) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index, f ((s i).left j) *
        g (Coop.mk (toConv (p.ofConv ∘ₗ LinearMap.mulLeft k ((s i).right j) ∘ₗ
          LinearMap.mulRight k
            (HopfAlgebra.inverseAntipode (antipode_bijective k H) (r.left i))))) := by
  simp only [contractBoth_action_tmul_mk _ r s, ← sum_eval_smul r' s',
    apply_antipode_right (B := Coop (ConvolutionDual k H)) _ (antipode_bijective k H), map_sum,
    map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  -- It remains to exchange the sum over the coproducts of `p` with that over those of `h`.
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <| Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- Algebra maps `f : H → C` and `g : H*ᶜᵒᵖ → C` satisfy the exchange rule of the Drinfeld double
exactly when `g(p) f(h) = Σ f(h₂) g(p(h₃ · S⁻¹(h₁)))` for all `h` in `H` and `p` in `H*`. Such pairs
correspond to algebra maps `D(H) → C` by `TauCeti.SkewHopfPairing.Double.liftEquiv`. -/
theorem isCompatible_eval_iff {f : H →ₐ[k] C} {g : Coop (ConvolutionDual k H) →ₐ[k] C}
    {ι : H → Type*} (r : ∀ h, Repr k h (ι h)) {κ : ∀ h, ι h → Type*}
    (s : ∀ h i, Repr k ((r h).right i) (κ h i)) :
    IsCompatible (B := Coop (ConvolutionDual k H)) (eval k H) f g ↔ ∀ h p, g (Coop.mk p) * f h =
      ∑ i ∈ (r h).index, ∑ j ∈ (s h i).index, f ((s h i).left j) *
        g (Coop.mk (toConv (p.ofConv ∘ₗ LinearMap.mulLeft k ((s h i).right j) ∘ₗ
          LinearMap.mulRight k
            (HopfAlgebra.inverseAntipode (antipode_bijective k H) ((r h).left i))))) := by
  rw [isCompatible_iff (fun b ↦ ℛ k b) fun b i ↦ ℛ k ((ℛ k b).left i)]
  refine forall_congr' fun h ↦ Coop.mk_surjective.forall.trans <| forall_congr' fun p ↦ ?_
  exact Eq.congr_right (sum_contractBoth_eq f.toLinearMap g.toLinearMap (ℛ k (Coop.mk p))
    (fun i ↦ ℛ k ((ℛ k (Coop.mk p)).left i)) (r h) (s h))

/-- The exchange rule for a compatible pair of algebra maps, in any representations of the
coproducts of `h`. -/
private theorem mul_eq_sum_of_isCompatible {f : H →ₐ[k] C}
    {g : Coop (ConvolutionDual k H) →ₐ[k] C}
    (hc : IsCompatible (B := Coop (ConvolutionDual k H)) (eval k H) f g) {h : H} {ι : Type*}
    (r : Repr k h ι) {κ : ι → Type*} (s : ∀ i, Repr k (r.right i) (κ i))
    (p : ConvolutionDual k H) :
    g (Coop.mk p) * f h = ∑ i ∈ r.index, ∑ j ∈ (s i).index, f ((s i).left j) *
      g (Coop.mk (toConv (p.ofConv ∘ₗ LinearMap.mulLeft k ((s i).right j) ∘ₗ
        LinearMap.mulRight k
          (HopfAlgebra.inverseAntipode (antipode_bijective k H) (r.left i))))) :=
  (hc.mul_eq_sum (ℛ k (Coop.mk p)) (fun i ↦ ℛ k ((ℛ k (Coop.mk p)).left i)) h).trans <|
    sum_contractBoth_eq f.toLinearMap g.toLinearMap (ℛ k (Coop.mk p))
      (fun i ↦ ℛ k ((ℛ k (Coop.mk p)).left i)) r s

/-- The exchange rule of the Drinfeld double: `f h = Σ h₂ f(h₃ · S⁻¹(h₁))` for `h` in `H` and `f` in
`H*`. -/
theorem includeB_mul_includeA {h : H} {ι : Type*} (r : Repr k h ι) {κ : ι → Type*}
    (s : ∀ i, Repr k (r.right i) (κ i)) (f : ConvolutionDual k H) :
    (includeB (Coop.mk f) * includeA h : DrinfeldDouble k H) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        (includeA ((s i).left j) : DrinfeldDouble k H) *
          (includeB (Coop.mk (toConv (f.ofConv ∘ₗ LinearMap.mulLeft k ((s i).right j) ∘ₗ
            LinearMap.mulRight k (HopfAlgebra.inverseAntipode (antipode_bijective k H)
              (r.left i))))) : DrinfeldDouble k H) := by
  exact mul_eq_sum_of_isCompatible isCompatible_includeA_includeB r s f

variable (k H) in
/-- The dimension of the Drinfeld double of `H` is `(dim H)²`. -/
theorem finrank_eq : Module.finrank k (DrinfeldDouble k H) = Module.finrank k H ^ 2 := by
  have h : Module.finrank k (Coop (ConvolutionDual k H)) = Module.finrank k H :=
    ((Coop.linearEquiv k _).trans (WithConv.linearEquiv k _)).finrank_eq.trans
      Subspace.dual_finrank_eq
  rw [Double.finrank_eq, h, sq]

variable (k H) in
/-- The canonical R-matrix `Σ eᵢ ⊗ eⁱ` of the Drinfeld double, for any basis `eᵢ` of `H`. -/
def rMatrix : RMatrix k (DrinfeldDouble k H) :=
  IsCanonicalElement.rMatrix (R := k) (A := H) (B := Coop (ConvolutionDual k H))
    (isCanonicalElement_eval k H)

/-- The canonical R-matrix of the Drinfeld double is the image of the canonical element of the
evaluation pairing. -/
@[simp]
theorem coe_rMatrix_R : ((rMatrix k H).R : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H) =
    Algebra.TensorProduct.map includeA includeB (evalTensor k H) :=
  IsCanonicalElement.coe_rMatrix_R _

/-- The inverse of the canonical R-matrix of the Drinfeld double is the image of `(S ⊗ id) c`, for
`c` the canonical element of the evaluation pairing. -/
@[simp]
theorem coe_rMatrix_R_inv : (↑(rMatrix k H).R⁻¹ : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H) =
    Algebra.TensorProduct.map includeA includeB
      (TensorProduct.map (HopfAlgebra.antipode k) .id (evalTensor k H)) :=
  IsCanonicalElement.coe_rMatrix_R_inv _

/-- In a basis `eᵢ` of `H`, the canonical R-matrix of the Drinfeld double is `Σ eᵢ ⊗ eⁱ`. -/
theorem coe_rMatrix_R_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    ((rMatrix k H).R : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H) =
      ∑ i, includeA (b i) ⊗ₜ[k] includeB (Coop.mk (toConv (b.coord i))) := by
  simp [evalTensor_eq_sum b, map_sum]

/-- In a basis `eᵢ` of `H`, the inverse of the canonical R-matrix of the Drinfeld double is
`Σ S(eᵢ) ⊗ eⁱ`. -/
theorem coe_rMatrix_R_inv_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    (↑(rMatrix k H).R⁻¹ : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H) =
      ∑ i, includeA (HopfAlgebra.antipode k (b i)) ⊗ₜ[k]
        includeB (Coop.mk (toConv (b.coord i))) := by
  simp [evalTensor_eq_sum b, map_sum]

end DrinfeldDouble

end TauCeti
