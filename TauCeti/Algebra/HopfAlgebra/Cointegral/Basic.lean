/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import TauCeti.Algebra.HopfAlgebra.Integral.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cointegrals

A right cointegral is a functional `φ` satisfying `∑ φ(h₁) • h₂ = φ(h) • 1`.
Left cointegrals satisfy the reflected equation. The predicates include the zero functional;
the corresponding submodules are the spaces whose nonzero elements are usually called
cointegrals. Only a coalgebra with a distinguished element `1` is needed for these
definitions; no compatibility between a multiplication and the coproduct is assumed.

The defining equations use contraction of the coproduct, not a chosen representation.
We also give their Sweedler-sum forms for any `Coalgebra.Repr`. On a projective module,
the equations are equivalent to the right and left integral equations for convolution.
For finite projective bialgebras the scalar in these equations is precisely the counit
of `TauCeti.ConvolutionDual`, so `rightCointegralsConvEquiv` and `leftCointegralsConvEquiv`
identify right and left cointegrals with right and left integrals in `ConvolutionDual`.

Right and left cointegrals are preserved under equivalences of coalgebras that fix `1`
(`isRightCointegral_comp_coalgEquiv_iff`, `isLeftCointegral_comp_coalgEquiv_iff`) and under `ᵐᵒᵖ`
(`isRightCointegral_comp_opLinearEquiv_symm_iff`, `isLeftCointegral_comp_opLinearEquiv_symm_iff`)
and swapped under `TauCeti.Coop` and `(TauCeti.Coop ·)ᵐᵒᵖ`
(`isLeftCointegral_comp_coopLinearEquiv_iff`, `isRightCointegral_comp_coopLinearEquiv_iff`,
`isRightCointegral_comp_coopUnopLinearEquiv_iff`, `isLeftCointegral_comp_coopUnopLinearEquiv_iff`,
together with their one-directional variants), which are used to derive the dual-basis partner
reconstruction formulas.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, Chapter 2.
-/

public section

open scoped TensorProduct Coalgebra

namespace TauCeti

variable {k H : Type*} [CommSemiring k] [AddCommMonoid H] [One H] [Module k H]
  [Coalgebra k H]

/-- A right cointegral, allowing zero: contraction of the first coproduct factor is
scalar multiplication of the unit. -/
def IsRightCointegral (φ : Module.Dual k H) : Prop :=
  ∀ h, TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul h)) = φ h • (1 : H)

/-- A left cointegral, allowing zero: contraction of the second coproduct factor is
scalar multiplication of the unit. -/
def IsLeftCointegral (φ : Module.Dual k H) : Prop :=
  ∀ h, TensorProduct.rid k H (φ.lTensor H (Coalgebra.comul h)) = φ h • (1 : H)

/-- The characteristic contraction equation for a right cointegral. -/
theorem isRightCointegral_def (φ : Module.Dual k H) :
    IsRightCointegral φ ↔ ∀ h,
      TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul h)) = φ h • (1 : H) := Iff.rfl

/-- The characteristic contraction equation for a left cointegral. -/
theorem isLeftCointegral_def (φ : Module.Dual k H) :
    IsLeftCointegral φ ↔ ∀ h,
      TensorProduct.rid k H (φ.lTensor H (Coalgebra.comul h)) = φ h • (1 : H) := Iff.rfl

/-- Contracting the second factor of the coproduct against a left cointegral gives a scalar
multiple of the unit. -/
@[simp]
theorem IsLeftCointegral.tensorComponent_comul {φ : Module.Dual k H} (hφ : IsLeftCointegral φ)
    (h : H) : LinearMap.tensorComponent φ (Coalgebra.comul h) = φ h • (1 : H) := by
  simpa only [LinearMap.tensorComponent_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    using (isLeftCointegral_def φ).mp hφ h

/-- The right-cointegral equation in any finite representation of the coproduct. -/
theorem IsRightCointegral.sum {φ : Module.Dual k H} (hφ : IsRightCointegral φ)
    {h : H} {ι : Type*} (r : Coalgebra.Repr k h ι) :
    ∑ i ∈ r.index, φ (r.left i) • r.right i = φ h • (1 : H) := by
  simpa [← r.eq] using hφ h

/-- The left-cointegral equation in any finite representation of the coproduct. -/
theorem IsLeftCointegral.sum {φ : Module.Dual k H} (hφ : IsLeftCointegral φ)
    {h : H} {ι : Type*} (r : Coalgebra.Repr k h ι) :
    ∑ i ∈ r.index, φ (r.right i) • r.left i = φ h • (1 : H) := by
  simpa [← r.eq] using hφ h

/-- Right cointegrals can be checked using any chosen family of coproduct representations. -/
theorem isRightCointegral_iff_sum (φ : Module.Dual k H) {ι : Type*}
    (r : ∀ h : H, Coalgebra.Repr k h ι) :
    IsRightCointegral φ ↔ ∀ h, ∑ i ∈ (r h).index, φ ((r h).left i) • (r h).right i =
      φ h • (1 : H) := by
  refine ⟨fun hφ h => hφ.sum (r h), fun hφ h => ?_⟩
  simpa [← (r h).eq] using hφ h

/-- Left cointegrals can be checked using any chosen family of coproduct representations. -/
theorem isLeftCointegral_iff_sum (φ : Module.Dual k H) {ι : Type*}
    (r : ∀ h : H, Coalgebra.Repr k h ι) :
    IsLeftCointegral φ ↔ ∀ h, ∑ i ∈ (r h).index, φ ((r h).right i) • (r h).left i =
      φ h • (1 : H) := by
  refine ⟨fun hφ h => hφ.sum (r h), fun hφ h => ?_⟩
  simpa [← (r h).eq] using hφ h

/-- The submodule of right cointegrals. No normalization or nonvanishing is imposed. -/
def rightCointegrals (k H : Type*) [CommSemiring k] [AddCommMonoid H] [One H] [Module k H]
    [Coalgebra k H] : Submodule k (Module.Dual k H) where
  carrier := {φ | IsRightCointegral φ}
  zero_mem' := by simp [IsRightCointegral]
  add_mem' := by
    intro φ ψ hφ hψ h
    simpa [LinearMap.rTensor_add, add_smul] using congrArg₂ (· + ·) (hφ h) (hψ h)
  smul_mem' := by
    intro c φ hφ h
    simpa [LinearMap.rTensor_smul, smul_smul] using congrArg (c • ·) (hφ h)

/-- The submodule of left cointegrals. No normalization or nonvanishing is imposed. -/
def leftCointegrals (k H : Type*) [CommSemiring k] [AddCommMonoid H] [One H] [Module k H]
    [Coalgebra k H] : Submodule k (Module.Dual k H) where
  carrier := {φ | IsLeftCointegral φ}
  zero_mem' := by simp [IsLeftCointegral]
  add_mem' := by
    intro φ ψ hφ hψ h
    simpa [LinearMap.lTensor_add, add_smul] using congrArg₂ (· + ·) (hφ h) (hψ h)
  smul_mem' := by
    intro c φ hφ h
    simpa [LinearMap.lTensor_smul, smul_smul] using congrArg (c • ·) (hφ h)

/-- Membership in the right-cointegral submodule is the right-cointegral predicate. -/
@[simp]
theorem mem_rightCointegrals (φ : Module.Dual k H) :
    φ ∈ rightCointegrals k H ↔ IsRightCointegral φ := Iff.rfl

/-- Membership in the left-cointegral submodule is the left-cointegral predicate. -/
@[simp]
theorem mem_leftCointegrals (φ : Module.Dual k H) :
    φ ∈ leftCointegrals k H ↔ IsLeftCointegral φ := Iff.rfl

/-- The zero functional is a right cointegral. -/
@[simp]
theorem isRightCointegral_zero : IsRightCointegral (0 : Module.Dual k H) :=
  (rightCointegrals k H).zero_mem

/-- The zero functional is a left cointegral. -/
@[simp]
theorem isLeftCointegral_zero : IsLeftCointegral (0 : Module.Dual k H) :=
  (leftCointegrals k H).zero_mem

/-- Left and right cointegrals coincide for a cocommutative coproduct. -/
theorem isLeftCointegral_iff_isRightCointegral [Coalgebra.IsCocomm k H] (φ : Module.Dual k H) :
    IsLeftCointegral φ ↔ IsRightCointegral φ := by
  have hswap (h : H) :
      TensorProduct.rid k H (φ.lTensor H (Coalgebra.comul h)) =
        TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul h)) := by
    rw [← Coalgebra.comm_comul k h, LinearMap.lTensor_comm, TensorProduct.rid_comm,
      Coalgebra.comm_comul]
  simp only [isLeftCointegral_def, isRightCointegral_def, hswap]

/-- A right cointegral satisfies the right integral equation in the convolution algebra. -/
theorem IsRightCointegral.convMul {φ : Module.Dual k H} (hφ : IsRightCointegral φ)
    (ψ : ConvolutionDual k H) :
    WithConv.toConv φ * ψ = ψ.ofConv 1 • WithConv.toConv φ := by
  ext h
  rw [ConvolutionDual.mul_apply_eq_rTensor, WithConv.ofConv_toConv, hφ h]
  simp [mul_comm]

/-- A left cointegral satisfies the left integral equation in the convolution algebra. -/
theorem IsLeftCointegral.convMul {φ : Module.Dual k H} (hφ : IsLeftCointegral φ)
    (ψ : ConvolutionDual k H) :
    ψ * WithConv.toConv φ = ψ.ofConv 1 • WithConv.toConv φ := by
  ext h
  rw [ConvolutionDual.mul_apply_eq_lTensor, WithConv.ofConv_toConv, hφ h]
  simp [mul_comm]

/-- For a projective underlying module, the right convolution integral equation
characterizes right cointegrals. Finite generation is not needed. -/
theorem isRightCointegral_iff_convMul [Module.Projective k H] (φ : Module.Dual k H) :
    IsRightCointegral φ ↔ ∀ ψ : ConvolutionDual k H,
      WithConv.toConv φ * ψ = ψ.ofConv 1 • WithConv.toConv φ := by
  refine ⟨fun hφ => hφ.convMul, fun hφ h => ?_⟩
  apply Module.eval_apply_injective k
  ext ψ
  have heq := congrArg (fun f : ConvolutionDual k H => f h) (hφ (WithConv.toConv ψ))
  rw [ConvolutionDual.mul_apply_eq_rTensor] at heq
  simpa [mul_comm] using heq

/-- For a projective underlying module, the left convolution integral equation
characterizes left cointegrals. Finite generation is not needed. -/
theorem isLeftCointegral_iff_convMul [Module.Projective k H] (φ : Module.Dual k H) :
    IsLeftCointegral φ ↔ ∀ ψ : ConvolutionDual k H,
      ψ * WithConv.toConv φ = ψ.ofConv 1 • WithConv.toConv φ := by
  refine ⟨fun hφ => hφ.convMul, fun hφ h => ?_⟩
  apply Module.eval_apply_injective k
  ext ψ
  have heq := congrArg (fun f : ConvolutionDual k H => f h) (hφ (WithConv.toConv ψ))
  rw [ConvolutionDual.mul_apply_eq_lTensor] at heq
  simpa [mul_comm] using heq

section ConvolutionDual

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Module.Finite R H] [Module.Projective R H]

/-- Under `WithConv.toConv`, right integrals in `ConvolutionDual R H` are precisely right
cointegrals on `H`. -/
@[simp]
theorem toConv_mem_rightIntegral_iff (φ : Module.Dual R H) :
    WithConv.toConv φ ∈ rightIntegral R (ConvolutionDual R H) ↔ IsRightCointegral φ := by
  rw [mem_rightIntegral_iff, isRightCointegral_iff_convMul]
  simp only [ConvolutionDual.counit_apply]

/-- Under `WithConv.toConv`, left integrals in `ConvolutionDual R H` are precisely left
cointegrals on `H`. -/
@[simp]
theorem toConv_mem_leftIntegral_iff (φ : Module.Dual R H) :
    WithConv.toConv φ ∈ leftIntegral R (ConvolutionDual R H) ↔ IsLeftCointegral φ := by
  rw [mem_leftIntegral_iff, isLeftCointegral_iff_convMul]
  simp only [ConvolutionDual.counit_apply]

variable (R H) in
/-- `WithConv.toConv` restricts to an `R`-linear equivalence between right cointegrals on `H` and
right integrals in `ConvolutionDual R H`. -/
noncomputable def rightCointegralsConvEquiv :
    rightCointegrals R H ≃ₗ[R] rightIntegral R (ConvolutionDual R H) :=
  (WithConv.linearEquiv R (Module.Dual R H)).symm.ofSubmodules _ _ <| by
    ext ψ
    rw [Submodule.mem_map_equiv]
    exact (toConv_mem_rightIntegral_iff ψ.ofConv).symm

variable (R H) in
/-- `WithConv.toConv` restricts to an `R`-linear equivalence between left cointegrals on `H` and
left integrals in `ConvolutionDual R H`. -/
noncomputable def leftCointegralsConvEquiv :
    leftCointegrals R H ≃ₗ[R] leftIntegral R (ConvolutionDual R H) :=
  (WithConv.linearEquiv R (Module.Dual R H)).symm.ofSubmodules _ _ <| by
    ext ψ
    rw [Submodule.mem_map_equiv]
    exact (toConv_mem_leftIntegral_iff ψ.ofConv).symm

@[simp]
theorem rightCointegralsConvEquiv_apply (φ : rightCointegrals R H) :
    (rightCointegralsConvEquiv R H φ : ConvolutionDual R H) = WithConv.toConv φ.val := by
  simp [rightCointegralsConvEquiv]

@[simp]
theorem rightCointegralsConvEquiv_symm_apply (ψ : rightIntegral R (ConvolutionDual R H)) :
    ((rightCointegralsConvEquiv R H).symm ψ : Module.Dual R H) = ψ.val.ofConv := by
  simp [rightCointegralsConvEquiv]

@[simp]
theorem leftCointegralsConvEquiv_apply (φ : leftCointegrals R H) :
    (leftCointegralsConvEquiv R H φ : ConvolutionDual R H) = WithConv.toConv φ.val := by
  simp [leftCointegralsConvEquiv]

@[simp]
theorem leftCointegralsConvEquiv_symm_apply (ψ : leftIntegral R (ConvolutionDual R H)) :
    ((leftCointegralsConvEquiv R H).symm ψ : Module.Dual R H) = ψ.val.ofConv := by
  simp [leftCointegralsConvEquiv]

end ConvolutionDual

section Opposite

variable {k H : Type*} [CommSemiring k] [AddCommMonoid H] [One H] [Module k H] [Coalgebra k H]

private theorem isLeftCointegral_iff_lid_comm (ψ : Module.Dual k H) :
    IsLeftCointegral ψ ↔
      ∀ h : H, TensorProduct.lid k H (ψ.rTensor H (TensorProduct.comm k H H (Coalgebra.comul h))) =
        ψ h • (1 : H) := by
  have hcomm (w : H ⊗[k] H) :
      TensorProduct.lid k H (ψ.rTensor H (TensorProduct.comm k H H w)) =
        TensorProduct.rid k H (ψ.lTensor H w) := by
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => simp
  simp only [isLeftCointegral_def, hcomm]

private theorem cointegral_comp_iff {K H : Type*} [AddCommMonoid K] [One K] [Module k K]
    [Coalgebra k K] [AddCommMonoid H] [One H] [Module k H] [Coalgebra k H]
    (e : K ≃ₗ[k] H) (he1 : e 1 = 1)
    (fK : K ⊗[k] K →ₗ[k] K ⊗[k] K) (fH : H ⊗[k] H →ₗ[k] H ⊗[k] H)
    (hcomul : ∀ x : K, fH (Coalgebra.comul (R := k) (e x)) =
      TensorProduct.map e.toLinearMap e.toLinearMap (fK (Coalgebra.comul (R := k) x)))
    (φ : Module.Dual k H) :
    (∀ x : K, TensorProduct.lid k K ((φ ∘ₗ e.toLinearMap).rTensor K (fK (Coalgebra.comul x))) =
        (φ ∘ₗ e.toLinearMap) x • (1 : K)) ↔
      (∀ y : H, TensorProduct.lid k H (φ.rTensor H (fH (Coalgebra.comul y))) =
        φ y • (1 : H)) := by
  have hlid (w : K ⊗[k] K) :
      e (TensorProduct.lid k K ((φ ∘ₗ e.toLinearMap).rTensor K w)) =
        TensorProduct.lid k H (φ.rTensor H (TensorProduct.map e.toLinearMap e.toLinearMap w)) := by
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => simp
  rw [e.surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [← e.injective.eq_iff, hlid, ← hcomul x]
  simp [he1]

/-- Precomposing with an equivalence of coalgebras that fixes `1` preserves and reflects right
cointegrals. -/
theorem isRightCointegral_comp_coalgEquiv_iff {K : Type*} [AddCommMonoid K] [One K] [Module k K]
    [Coalgebra k K] (e : K ≃ₗc[k] H) (he : e 1 = 1) (φ : Module.Dual k H) :
    IsRightCointegral (φ ∘ₗ e.toLinearMap) ↔ IsRightCointegral φ :=
  cointegral_comp_iff e.toLinearEquiv he LinearMap.id LinearMap.id
    (fun x ↦ (CoalgHomClass.map_comp_comul_apply e x).symm) φ

/-- Precomposing with an equivalence of coalgebras that fixes `1` preserves and reflects left
cointegrals. -/
theorem isLeftCointegral_comp_coalgEquiv_iff {K : Type*} [AddCommMonoid K] [One K] [Module k K]
    [Coalgebra k K] (e : K ≃ₗc[k] H) (he : e 1 = 1) (φ : Module.Dual k H) :
    IsLeftCointegral (φ ∘ₗ e.toLinearMap) ↔ IsLeftCointegral φ := by
  rw [isLeftCointegral_iff_lid_comm, isLeftCointegral_iff_lid_comm]
  exact cointegral_comp_iff e.toLinearEquiv he (TensorProduct.comm k K K).toLinearMap
    (TensorProduct.comm k H H).toLinearMap
    (fun x ↦ (congrArg (TensorProduct.comm k H H)
      (CoalgHomClass.map_comp_comul_apply e x).symm).trans (TensorProduct.map_comm _ _ _).symm) φ

/-- A left cointegral with value `1` at `1` passes along an equivalence of coalgebras that fixes
`1`. -/
theorem exists_isLeftCointegral_apply_one_eq_one_of_coalgEquiv {K : Type*} [AddCommMonoid K] [One K]
    [Module k K] [Coalgebra k K] (e : K ≃ₗc[k] H) (he : e 1 = 1)
    (h : ∃ φ : Module.Dual k H, IsLeftCointegral φ ∧ φ 1 = 1) :
    ∃ φ : Module.Dual k K, IsLeftCointegral φ ∧ φ 1 = 1 := by
  obtain ⟨φ, hφ, h1⟩ := h
  exact ⟨_, (isLeftCointegral_comp_coalgEquiv_iff e he φ).mpr hφ, (congrArg φ he).trans h1⟩

/-- Precomposing with `MulOpposite.opLinearEquiv.symm` preserves and reflects right
cointegrals: a functional on `H` is a right cointegral iff its pushforward to `Hᵐᵒᵖ` is. -/
@[simp]
theorem isRightCointegral_comp_opLinearEquiv_symm_iff (φ : Module.Dual k H) :
    IsRightCointegral (φ ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap) ↔
      IsRightCointegral φ :=
  cointegral_comp_iff (MulOpposite.opLinearEquiv k).symm
    (by simp only [MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_one])
    LinearMap.id LinearMap.id MulOpposite.comul_opLinearEquiv_symm φ

/-- Pushing a right cointegral on `H` forward to `Hᵐᵒᵖ` yields a right cointegral. -/
theorem IsRightCointegral.op {φ : Module.Dual k H} (hφ : IsRightCointegral φ) :
    IsRightCointegral (φ ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap) :=
  (isRightCointegral_comp_opLinearEquiv_symm_iff φ).mpr hφ

/-- Precomposing with `MulOpposite.opLinearEquiv.symm` preserves and reflects left
cointegrals: a functional on `H` is a left cointegral iff its pushforward to `Hᵐᵒᵖ` is. -/
@[simp]
theorem isLeftCointegral_comp_opLinearEquiv_symm_iff (φ : Module.Dual k H) :
    IsLeftCointegral (φ ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap) ↔
      IsLeftCointegral φ := by
  rw [isLeftCointegral_iff_lid_comm, isLeftCointegral_iff_lid_comm]
  exact cointegral_comp_iff (MulOpposite.opLinearEquiv k).symm
    (by simp only [MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_one])
    (TensorProduct.comm k Hᵐᵒᵖ Hᵐᵒᵖ).toLinearMap (TensorProduct.comm k H H).toLinearMap
    (fun x ↦ by
      simp only [LinearEquiv.coe_toLinearMap]
      rw [MulOpposite.comul_opLinearEquiv_symm, TensorProduct.map_comm])
    φ

/-- Pushing a left cointegral on `H` forward to `Hᵐᵒᵖ` yields a left cointegral. -/
theorem IsLeftCointegral.op {φ : Module.Dual k H} (hφ : IsLeftCointegral φ) :
    IsLeftCointegral (φ ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap) :=
  (isLeftCointegral_comp_opLinearEquiv_symm_iff φ).mpr hφ

/-- A functional on `H` is a right cointegral iff its pullback to `Coop H` is a left
cointegral. -/
@[simp]
theorem isLeftCointegral_comp_coopLinearEquiv_iff (φ : Module.Dual k H) :
    IsLeftCointegral (φ ∘ₗ (Coop.linearEquiv k H).toLinearMap) ↔ IsRightCointegral φ := by
  rw [isLeftCointegral_iff_lid_comm, isRightCointegral_def]
  exact cointegral_comp_iff (Coop.linearEquiv k H)
    ((Coop.linearEquiv_apply (R := k) (1 : Coop H)).trans Coop.val_one)
    (TensorProduct.comm k (Coop H) (Coop H)).toLinearMap LinearMap.id
    Coop.comul_linearEquiv φ

/-- Pulling a right cointegral on `H` back to `Coop H` yields a left cointegral. -/
theorem IsRightCointegral.coop {φ : Module.Dual k H} (hφ : IsRightCointegral φ) :
    IsLeftCointegral (φ ∘ₗ (Coop.linearEquiv k H).toLinearMap) :=
  (isLeftCointegral_comp_coopLinearEquiv_iff φ).mpr hφ

/-- A functional on `H` is a left cointegral iff its pullback to `Coop H` is a right
cointegral. -/
@[simp]
theorem isRightCointegral_comp_coopLinearEquiv_iff (φ : Module.Dual k H) :
    IsRightCointegral (φ ∘ₗ (Coop.linearEquiv k H).toLinearMap) ↔ IsLeftCointegral φ := by
  rw [isRightCointegral_def, isLeftCointegral_iff_lid_comm]
  exact cointegral_comp_iff (Coop.linearEquiv k H)
    ((Coop.linearEquiv_apply (R := k) (1 : Coop H)).trans Coop.val_one)
    LinearMap.id (TensorProduct.comm k H H).toLinearMap
    (fun x ↦ by
      simp only [LinearMap.id_apply, LinearEquiv.coe_toLinearMap, Coop.comul_linearEquiv,
        ← TensorProduct.map_comm]
      simp)
    φ

/-- Pulling a left cointegral on `H` back to `Coop H` yields a right cointegral. -/
theorem IsLeftCointegral.coop {φ : Module.Dual k H} (hφ : IsLeftCointegral φ) :
    IsRightCointegral (φ ∘ₗ (Coop.linearEquiv k H).toLinearMap) :=
  (isRightCointegral_comp_coopLinearEquiv_iff φ).mpr hφ

/-- A functional on `H` is a left cointegral iff its transfer to `(Coop H)ᵐᵒᵖ` is a right
cointegral. -/
@[simp]
theorem isRightCointegral_comp_coopUnopLinearEquiv_iff (φ : Module.Dual k H) :
    IsRightCointegral (φ ∘ₗ (Coop.unopLinearEquiv k H).toLinearMap) ↔ IsLeftCointegral φ := by
  rw [Coop.unopLinearEquiv_toLinearMap, ← LinearMap.comp_assoc]
  exact (isRightCointegral_comp_opLinearEquiv_symm_iff
    (φ ∘ₗ (Coop.linearEquiv k H).toLinearMap)).trans
    (isRightCointegral_comp_coopLinearEquiv_iff φ)

/-- Transferring a left cointegral on `H` to `(Coop H)ᵐᵒᵖ` yields a right cointegral. -/
theorem IsLeftCointegral.opCoop {φ : Module.Dual k H} (hφ : IsLeftCointegral φ) :
    IsRightCointegral (φ ∘ₗ (Coop.unopLinearEquiv k H).toLinearMap) :=
  (isRightCointegral_comp_coopUnopLinearEquiv_iff φ).mpr hφ

/-- A functional on `H` is a right cointegral iff its transfer to `(Coop H)ᵐᵒᵖ` is a left
cointegral. -/
@[simp]
theorem isLeftCointegral_comp_coopUnopLinearEquiv_iff (φ : Module.Dual k H) :
    IsLeftCointegral (φ ∘ₗ (Coop.unopLinearEquiv k H).toLinearMap) ↔ IsRightCointegral φ := by
  rw [Coop.unopLinearEquiv_toLinearMap, ← LinearMap.comp_assoc]
  exact (isLeftCointegral_comp_opLinearEquiv_symm_iff
    (φ ∘ₗ (Coop.linearEquiv k H).toLinearMap)).trans
    (isLeftCointegral_comp_coopLinearEquiv_iff φ)

/-- Transferring a right cointegral on `H` to `(Coop H)ᵐᵒᵖ` yields a left cointegral. -/
theorem IsRightCointegral.opCoop {φ : Module.Dual k H} (hφ : IsRightCointegral φ) :
    IsLeftCointegral (φ ∘ₗ (Coop.unopLinearEquiv k H).toLinearMap) :=
  (isLeftCointegral_comp_coopUnopLinearEquiv_iff φ).mpr hφ

end Opposite

end TauCeti
