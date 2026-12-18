/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Normed.Lp.PiLp.Expansion

/-!
# Coordinate pullback of metric coefficients

`TauCeti.coordinatePullback` contracts a coefficient field with two copies of the derivative.
It respects composition at points of differentiability (`TauCeti.coordinatePullback_comp`).
-/

public noncomputable section

namespace TauCeti

variable {n : ℕ}

/-- **Coordinate pullback of metric coefficients.** Pulling back coordinate metric coefficients
`g` along a map `ψ : ℝⁿ → ℝⁿ` produces
`(ψ^* g)_ij(x) = Σ_{k, l} g_{kl}(ψ x) (Dψ(x) eᵢ)_k (Dψ(x) eⱼ)_l`. -/
def coordinatePullback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → ι → ι → ℝ)
    (x : EuclideanSpace ℝ ι) (i j : ι) : ℝ :=
  ∑ k, ∑ l, g (ψ x) k l *
    fderiv ℝ ψ x (EuclideanSpace.single i 1) k *
    fderiv ℝ ψ x (EuclideanSpace.single j 1) l

/-- Unfolding lemma for `TauCeti.coordinatePullback`. -/
theorem coordinatePullback_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → ι → ι → ℝ)
    (x : EuclideanSpace ℝ ι) (i j : ι) :
    coordinatePullback ψ g x i j =
      ∑ k, ∑ l, g (ψ x) k l *
        fderiv ℝ ψ x (EuclideanSpace.single i 1) k *
        fderiv ℝ ψ x (EuclideanSpace.single j 1) l :=
  (rfl)

/-- Pulling back metric coefficients along the identity map leaves them unchanged. -/
@[simp]
theorem coordinatePullback_id (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ) :
    coordinatePullback id g = g := by
  ext x i j
  simp [coordinatePullback_apply, fderiv_id, PiLp.single_apply, eq_comm]

/-- Pulling back metric coefficients along a translation `y ↦ y + c` translates their argument. -/
@[simp]
theorem _root_.EuclideanSpace.coordinatePullback_add_right (c : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coordinatePullback (fun y ↦ y + c) g x = g (x + c) := by
  ext i j
  have hd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y + c) x =
      ContinuousLinearMap.id ℝ _ := ((hasFDerivAt_id x).add_const c).fderiv
  simp [coordinatePullback_apply, hd, PiLp.single_apply, eq_comm]

/-- Pulling back metric coefficients along a continuous linear map `L` evaluates `g` at `L x`
and contracts with `L (eᵢ)` and `L (eⱼ)`. -/
theorem _root_.ContinuousLinearMap.coordinatePullback_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → ι → ι → ℝ)
    (x : EuclideanSpace ℝ ι) (i j : ι) :
    coordinatePullback L g x i j =
      ∑ k, ∑ l, g (L x) k l * L (EuclideanSpace.single i 1) k *
        L (EuclideanSpace.single j 1) l := by
  simp [TauCeti.coordinatePullback_apply, ContinuousLinearMap.fderiv]

/-- Pulling back metric coefficients along a linear isometric equivalence `A` evaluates `g` at
`A x` and contracts with `A (eᵢ)` and `A (eⱼ)`. -/
theorem _root_.LinearIsometryEquiv.coordinatePullback_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → ι → ι → ℝ)
    (x : EuclideanSpace ℝ ι) (i j : ι) :
    coordinatePullback A g x i j =
      ∑ k, ∑ l, g (A x) k l * A (EuclideanSpace.single i 1) k *
        A (EuclideanSpace.single j 1) l :=
  A.toContinuousLinearMap.coordinatePullback_apply g x i j

/-- **Functoriality of coordinate pullback.** At any point `x` where `ψ₁` is differentiable and
`ψ₂` is differentiable at `ψ₁ x`, pulling back along `ψ₂ ∘ ψ₁` equals pulling back first along
`ψ₂` and then along `ψ₁`. -/
theorem coordinatePullback_comp
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hψ₁ : DifferentiableAt ℝ ψ₁ x) (hψ₂ : DifferentiableAt ℝ ψ₂ (ψ₁ x)) :
    coordinatePullback (ψ₂ ∘ ψ₁) g x = coordinatePullback ψ₁ (coordinatePullback ψ₂ g) x := by
  ext i j
  simp only [coordinatePullback_apply, Function.comp_apply, fderiv_comp x hψ₂ hψ₁,
    ContinuousLinearMap.comp_apply]
  exact (fderiv ℝ ψ₂ (ψ₁ x)).toLinearMap.sum_mul_apply_mul_apply (g (ψ₂ (ψ₁ x)))
    (fderiv ℝ ψ₁ x (EuclideanSpace.single i 1)) (fderiv ℝ ψ₁ x (EuclideanSpace.single j 1))

section

variable (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (g h : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)

/-- Pullback preserves the zero field. -/
@[simp] theorem coordinatePullback_zero : coordinatePullback ψ 0 = 0 := by
  ext x i j
  simp [coordinatePullback_apply]

/-- Pullback distributes over addition of coefficient fields. -/
theorem coordinatePullback_add :
    coordinatePullback ψ (g + h) = coordinatePullback ψ g + coordinatePullback ψ h := by
  ext x i j
  simp [coordinatePullback_apply, add_mul, Finset.sum_add_distrib]

/-- Pullback commutes with constant scalar multiplication. -/
theorem coordinatePullback_smul (a : ℝ) :
    coordinatePullback ψ (a • g) = a • coordinatePullback ψ g := by
  ext x i j
  simp [coordinatePullback_apply, mul_assoc, Finset.mul_sum]

end

/-- A C² coordinate map pulls C¹ coefficients back to C¹ coefficients. -/
theorem contDiffAt_coordinatePullback
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hψ : ContDiffAt ℝ 2 ψ x) (hg : ∀ k l, ContDiffAt ℝ 1 (fun y ↦ g y k l) (ψ x))
    (i j : Fin n) : ContDiffAt ℝ 1 (fun y ↦ coordinatePullback ψ g y i j) x := by
  have hdψ (p q : Fin n) : ContDiffAt ℝ 1
      (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single p 1) q) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.contDiffAt.comp x
      ((hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  simp_rw [coordinatePullback_apply]
  refine ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦ ?_
  exact (((hg k l).comp x (hψ.of_le one_le_two)).mul (hdψ i k)).mul (hdψ j l)

/-- Partial derivative of linearly pulled-back metric coefficients. -/
theorem _root_.ContinuousLinearMap.fderiv_coordinatePullback
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ k l, DifferentiableAt ℝ (fun y ↦ g y k l) (A x)) (i j p : Fin n) :
    fderiv ℝ (fun y ↦ coordinatePullback A g y i j) x (EuclideanSpace.single p 1) =
      ∑ k, ∑ l, ∑ q, fderiv ℝ (fun z ↦ g z k l) (A x) (EuclideanSpace.single q 1) *
        A (EuclideanSpace.single p 1) q * A (EuclideanSpace.single i 1) k *
        A (EuclideanSpace.single j 1) l := by
  simp_rw [ContinuousLinearMap.coordinatePullback_apply]
  have hterm (k l : Fin n) : DifferentiableAt ℝ (fun y ↦ g (A y) k l *
      A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l) x :=
    (((hg k l).comp x A.differentiableAt).mul_const _).mul_const _
  rw [fderiv_fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ hterm k l,
    sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_fun_sum fun l _ ↦ hterm k l,
    sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h0 : HasFDerivAt (fun y ↦ g (A y) k l)
      ((fderiv ℝ (fun z ↦ g z k l) (A x)).comp A) x :=
    (hg k l).hasFDerivAt.comp x A.hasFDerivAt
  have hf1 : fderiv ℝ (fun y ↦ g (A y) k l * A (EuclideanSpace.single i 1) k *
      A (EuclideanSpace.single j 1) l) x (EuclideanSpace.single p 1) =
      fderiv ℝ (fun z ↦ g z k l) (A x) (A (EuclideanSpace.single p 1)) *
        A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l := by
    rw [((h0.mul_const _).mul_const _).fderiv]
    simp [mul_comm, mul_left_comm]
  have hexp := (fderiv ℝ (fun z ↦ g z k l) (A x)).toLinearMap.apply_eq_sum_smul_apply_single
    (A (EuclideanSpace.single p 1))
  rw [hf1, ← ContinuousLinearMap.coe_coe, hexp, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul]; ring

/-- Factoring the coordinate pullback of `g₂` along `ψ` through the rigid motion `y ↦ A y + c` and
the perturbation `id + e₀` where `e₀ x = A.symm (ψ x - A x - c)`. -/
theorem _root_.LinearIsometryEquiv.pullback_eq_pullback_id_add_of_rigid
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n))
    {g₂ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hψx : DifferentiableAt ℝ ψ x) :
    coordinatePullback ψ g₂ x =
      coordinatePullback (fun z ↦ z + A.symm (ψ z - A z - c))
        (coordinatePullback A (fun y ↦ g₂ (y + c))) x := by
  let e₀ := fun z ↦ A.symm.toContinuousLinearMap (ψ z - A z - c)
  change coordinatePullback ψ g₂ x = coordinatePullback (fun z ↦ z + e₀ z) _ x
  have hψeq : (fun z ↦ z + c) ∘ (A : _ → _) ∘ (fun z ↦ z + e₀ z) = ψ := funext fun z ↦ by
    simp [e₀]
    abel
  have he₀d : DifferentiableAt ℝ (fun z ↦ z + e₀ z) x :=
    differentiableAt_id.fun_add (A.symm.toContinuousLinearMap.differentiableAt.comp x
      ((hψx.fun_sub A.toContinuousLinearMap.differentiableAt).fun_sub (differentiableAt_const c)))
  have hAd : DifferentiableAt ℝ (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (x + e₀ x) := A.toContinuousLinearMap.differentiableAt
  have hcd : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z + c) (A (x + e₀ x)) :=
    differentiableAt_id.fun_add (differentiableAt_const c)
  rw [← hψeq, coordinatePullback_comp g₂ (hAd.comp x he₀d) hcd,
    coordinatePullback_comp (coordinatePullback (fun z ↦ z + c) g₂) he₀d hAd]
  congr 2
  funext y
  exact c.coordinatePullback_add_right g₂ y

/-- Conjugating a matrix-valued symbol `g - 1 = O_k(‖x‖ ^ ℓ)` at infinity by a linear isometric
equivalence `A` preserves `IsSymbolAtInfinity k ℓ`. -/
theorem _root_.LinearIsometryEquiv.isSymbolAtInfinity_coordinatePullback_sub_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {ℓ : ℝ}
    (A : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    {g : EuclideanSpace ℝ ι → ι → ι → ℝ}
    (hg : ∀ i j, IsSymbolAtInfinity k ℓ fun x ↦ g x i j - (1 : Matrix ι ι ℝ) i j)
    (i j : ι) :
    IsSymbolAtInfinity k ℓ fun x ↦
      coordinatePullback A g x i j - (1 : Matrix ι ι ℝ) i j := by
  have hcol : ∑ p, A (EuclideanSpace.single i 1) p * A (EuclideanSpace.single j 1) p =
      (1 : Matrix ι ι ℝ) i j := by
    have h := (EuclideanSpace.basisFun ι ℝ).sum_inner_mul_inner
      (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single j 1))
    simpa [A.inner_map_map, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, Matrix.one_apply, eq_comm] using h
  have hsum : IsSymbolAtInfinity k ℓ fun x ↦
      ∑ p, ∑ q, (g (A x) p q - (1 : Matrix ι ι ℝ) p q) *
        A (EuclideanSpace.single i 1) p * A (EuclideanSpace.single j 1) q :=
    IsSymbolAlong.sum fun p _ ↦ IsSymbolAlong.sum fun q _ ↦ by
      have hterm := ((hg p q).comp_linearIsometryEquiv A).continuousLinearMap_comp
        ((A (EuclideanSpace.single i 1) p * A (EuclideanSpace.single j 1) q) •
          ContinuousLinearMap.id ℝ ℝ)
      exact IsSymbolAtInfinity.congr hterm
        (.of_forall fun x ↦ by simp [mul_assoc, mul_comm, mul_left_comm])
  refine IsSymbolAtInfinity.congr hsum (.of_forall fun x ↦ ?_)
  simp only [A.coordinatePullback_apply]
  simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hcol]

end TauCeti
