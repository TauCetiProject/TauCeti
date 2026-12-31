/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Normed.Operator.Prod
public import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
public import TauCeti.Topology.Algebra.Module.Equiv.Pi

import Mathlib.Data.Fintype.Option
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Tensor products of Schwartz functions

For a Schwartz function `ψ` on `D` with values in a field `𝕜` (for instance `ℝ` or `ℂ`) and a
Schwartz function `u` on `E` with values in a `𝕜`-vector space, the function `(t, x) ↦ ψ t • u x`
on `D × E` is again a Schwartz function, `SchwartzMap.prodSMul ψ u`. Its directional derivative
in the direction `(s, a)` is the sum of the tensor products of the derivative of one factor with
the other factor (`SchwartzMap.lineDerivOp_prodSMul`).

Iterating, for a finite type `ι` and `𝕜`-valued Schwartz functions `φ i` on `E`, the function
`u ↦ ∏ᵢ φ i (u i)` on `ι → E` is a Schwartz function, `SchwartzMap.piProd φ`.

Such tensor products separate the variables of a product space. A typical use is to transfer an
estimate from `D × E` to `E` by testing it against `ψ ⊗ u` with `ψ` a fixed profile.

## Main declarations

* `SchwartzMap.prodSMul`: the Schwartz function `(t, x) ↦ ψ t • u x`.
* `SchwartzMap.prodSMulCLM`: `u ↦ ψ ⊗ u` for a fixed `ψ`, as a continuous linear map.
* `SchwartzMap.prodSMulRightCLM`: `ψ ↦ ψ ⊗ u` for a fixed `u`, as a continuous linear map.
* `SchwartzMap.continuous_prodSMul`: `(ψ, u) ↦ ψ ⊗ u` is jointly continuous.
* `SchwartzMap.prodSMul_eq_compCLMOfContinuousLinearEquiv_prodComm`: `ψ ⊗ u` is `u ⊗ ψ` composed
  with the swap `D × E ≃ E × D`.
* `SchwartzMap.lineDerivOp_prodSMul`: `∂_{(s, a)} (ψ ⊗ u) = (∂_s ψ) ⊗ u + ψ ⊗ ∂_a u`.
* `SchwartzMap.piProd`: the Schwartz function `u ↦ ∏ᵢ φ i (u i)` on `ι → E`.
-/

public section

noncomputable section

open LineDeriv
open scoped ContDiff SchwartzMap

namespace SchwartzMap

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F]

/-- The Leibniz bound for the tensor product `(t, x) ↦ ψ t • u x`, in terms of the Schwartz
seminorms of the factors. -/
private theorem norm_pow_mul_norm_iteratedFDeriv_smul_le (ψ : 𝓢(D, 𝕜)) (u : 𝓢(E, F)) (k m : ℕ)
    (z : D × E) :
    ‖z‖ ^ k * ‖iteratedFDeriv ℝ m (fun z : D × E => ψ z.1 • u z.2) z‖ ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        (SchwartzMap.seminorm 𝕜 k i ψ * SchwartzMap.seminorm 𝕜 0 (m - i) u +
          SchwartzMap.seminorm 𝕜 0 i ψ * SchwartzMap.seminorm 𝕜 k (m - i) u) := by
  have hψ := (ψ.smooth ⊤).comp (ContinuousLinearMap.fst ℝ D E).contDiff
  have hu := (u.smooth ⊤).comp (ContinuousLinearMap.snd ℝ D E).contDiff
  -- The Leibniz rule, and `‖(t, x)‖ ^ k ≤ ‖t‖ ^ k + ‖x‖ ^ k` for the sup norm.
  have hz : ‖z‖ ^ k ≤ ‖z.1‖ ^ k + ‖z.2‖ ^ k := by
    rw [Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  calc ‖z‖ ^ k * ‖iteratedFDeriv ℝ m (fun z : D × E => ψ z.1 • u z.2) z‖
      ≤ ‖z‖ ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (ψ ∘ ContinuousLinearMap.fst ℝ D E) z‖ *
          ‖iteratedFDeriv ℝ (m - i) (u ∘ ContinuousLinearMap.snd ℝ D E) z‖ :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hψ hu z
          (by exact_mod_cast le_top)) (by positivity)
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (SchwartzMap.seminorm 𝕜 k i ψ * SchwartzMap.seminorm 𝕜 0 (m - i) u +
            SchwartzMap.seminorm 𝕜 0 i ψ * SchwartzMap.seminorm 𝕜 k (m - i) u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      -- The projections have norm at most one.
      have h₁ := ((ContinuousLinearMap.fst ℝ D E).norm_iteratedFDeriv_comp_right_le (ψ.smooth ⊤) z
        (i := i) (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ D E)))
      have h₂ := ((ContinuousLinearMap.snd ℝ D E).norm_iteratedFDeriv_comp_right_le (u.smooth ⊤) z
        (i := m - i) (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ D E)))
      have a₁ := ψ.le_seminorm 𝕜 k i z.1
      have a₂ := ψ.le_seminorm 𝕜 0 i z.1
      have b₁ := u.le_seminorm 𝕜 0 (m - i) z.2
      have b₂ := u.le_seminorm 𝕜 k (m - i) z.2
      simp only [pow_zero, one_mul] at a₂ b₁
      calc ‖z‖ ^ k * ((m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (ψ ∘ ContinuousLinearMap.fst ℝ D E) z‖ *
            ‖iteratedFDeriv ℝ (m - i) (u ∘ ContinuousLinearMap.snd ℝ D E) z‖)
          ≤ (‖z.1‖ ^ k + ‖z.2‖ ^ k) * ((m.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i ψ z.1‖ * ‖iteratedFDeriv ℝ (m - i) u z.2‖) := by
            gcongr ?_ * (_ * ?_ * ?_)
            exacts [h₁, h₂]
        _ = (m.choose i : ℝ) *
              ((‖z.1‖ ^ k * ‖iteratedFDeriv ℝ i ψ z.1‖) * ‖iteratedFDeriv ℝ (m - i) u z.2‖ +
                ‖iteratedFDeriv ℝ i ψ z.1‖ * (‖z.2‖ ^ k * ‖iteratedFDeriv ℝ (m - i) u z.2‖)) := by
            ring
        _ ≤ _ := by gcongr

/-- The tensor product `(t, x) ↦ ψ t • u x` of a `𝕜`-valued Schwartz function `ψ` on `D` and a
Schwartz function `u` on `E`, a Schwartz function on `D × E`. -/
def prodSMul (ψ : 𝓢(D, 𝕜)) (u : 𝓢(E, F)) : 𝓢(D × E, F) where
  toFun z := ψ z.1 • u z.2
  smooth' := ((ψ.smooth ⊤).comp contDiff_fst).smul ((u.smooth ⊤).comp contDiff_snd)
  decay' k m := ⟨_, norm_pow_mul_norm_iteratedFDeriv_smul_le ψ u k m⟩

@[simp]
theorem prodSMul_apply (ψ : 𝓢(D, 𝕜)) (u : 𝓢(E, F)) (z : D × E) :
    prodSMul ψ u z = ψ z.1 • u z.2 :=
  (rfl)

theorem coe_prodSMul (ψ : 𝓢(D, 𝕜)) (u : 𝓢(E, F)) :
    ⇑(prodSMul ψ u) = fun z : D × E => ψ z.1 • u z.2 :=
  funext (prodSMul_apply ψ u)

@[simp]
theorem zero_prodSMul (u : 𝓢(E, F)) : prodSMul (0 : 𝓢(D, 𝕜)) u = 0 := by
  ext z
  simp

@[simp]
theorem prodSMul_zero (ψ : 𝓢(D, 𝕜)) : prodSMul ψ (0 : 𝓢(E, F)) = 0 := by
  ext z
  simp

@[simp]
theorem add_prodSMul (ψ φ : 𝓢(D, 𝕜)) (u : 𝓢(E, F)) :
    prodSMul (ψ + φ) u = prodSMul ψ u + prodSMul φ u := by
  ext z
  simp [add_smul]

@[simp]
theorem prodSMul_add (ψ : 𝓢(D, 𝕜)) (u v : 𝓢(E, F)) :
    prodSMul ψ (u + v) = prodSMul ψ u + prodSMul ψ v := by
  ext z
  simp [smul_add]

@[simp]
theorem smul_prodSMul (c : 𝕜) (ψ : 𝓢(D, 𝕜)) (u : 𝓢(E, F)) :
    prodSMul (c • ψ) u = c • prodSMul ψ u := by
  ext z
  simp [mul_smul]

@[simp]
theorem prodSMul_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F]
    [SMulCommClass 𝕜 𝕜' F] (ψ : 𝓢(D, 𝕜)) (c : 𝕜') (u : 𝓢(E, F)) :
    prodSMul ψ (c • u) = c • prodSMul ψ u := by
  ext z
  simp [smul_comm (ψ z.1) c]

/-- The Leibniz bound for the tensor product `(t, x) ↦ ψ t • u x`, in terms of the supremum of
finitely many Schwartz seminorms of each factor. -/
private theorem norm_pow_mul_norm_iteratedFDeriv_smul_le_sup (ψ : 𝓢(D, 𝕜)) (u : 𝓢(E, F))
    (n : ℕ × ℕ) (z : D × E) :
    ‖z‖ ^ n.1 * ‖iteratedFDeriv ℝ n.2 (fun z : D × E => ψ z.1 • u z.2) z‖ ≤
      2 ^ (n.2 + 1) * ((Finset.Iic n).sup (schwartzSeminormFamily 𝕜 D 𝕜) ψ *
        (Finset.Iic n).sup (schwartzSeminormFamily 𝕜 E F) u) := by
  set Sψ := (Finset.Iic n).sup (schwartzSeminormFamily 𝕜 D 𝕜) ψ
  set Su := (Finset.Iic n).sup (schwartzSeminormFamily 𝕜 E F) u
  have hψ (j l : ℕ) (hj : j ≤ n.1) (hl : l ≤ n.2) : SchwartzMap.seminorm 𝕜 j l ψ ≤ Sψ :=
    Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily 𝕜 D 𝕜) (i := (j, l))
      (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨hj, hl⟩))
  have hu (j l : ℕ) (hj : j ≤ n.1) (hl : l ≤ n.2) : SchwartzMap.seminorm 𝕜 j l u ≤ Su :=
    Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily 𝕜 E F) (i := (j, l))
      (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨hj, hl⟩))
  refine (norm_pow_mul_norm_iteratedFDeriv_smul_le ψ u n.1 n.2 z).trans ?_
  calc ∑ i ∈ Finset.range (n.2 + 1), (n.2.choose i : ℝ) *
        (SchwartzMap.seminorm 𝕜 n.1 i ψ * SchwartzMap.seminorm 𝕜 0 (n.2 - i) u +
          SchwartzMap.seminorm 𝕜 0 i ψ * SchwartzMap.seminorm 𝕜 n.1 (n.2 - i) u)
      ≤ ∑ i ∈ Finset.range (n.2 + 1), (n.2.choose i : ℝ) * (Sψ * Su + Sψ * Su) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi : i ≤ n.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        exacts [hψ _ _ le_rfl hi, hu _ _ (Nat.zero_le _) (Nat.sub_le _ _),
          hψ _ _ (Nat.zero_le _) hi, hu _ _ le_rfl (Nat.sub_le _ _)]
    _ = 2 ^ (n.2 + 1) * (Sψ * Su) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, pow_succ]
        push_cast
        ring

/-- The tensor product `u ↦ ψ ⊗ u` with a fixed `𝕜`-valued Schwartz function `ψ` on `D`, as a
continuous linear map `𝓢(E, F) → 𝓢(D × E, F)`. -/
def prodSMulCLM (ψ : 𝓢(D, 𝕜)) : 𝓢(E, F) →L[𝕜] 𝓢(D × E, F) :=
  mkCLM (fun u z ↦ ψ z.1 • u z.2) (fun u v z ↦ by simp [smul_add])
    (fun a u z ↦ by simp [smul_smul, mul_comm]) (fun u ↦ (prodSMul ψ u).smooth ⊤) fun n ↦
    ⟨Finset.Iic n, 2 ^ (n.2 + 1) * (Finset.Iic n).sup (schwartzSeminormFamily 𝕜 D 𝕜) ψ,
      mul_nonneg (by positivity) (apply_nonneg _ _),
      fun u z ↦ (norm_pow_mul_norm_iteratedFDeriv_smul_le_sup ψ u n z).trans_eq (by ring)⟩

@[simp]
theorem prodSMulCLM_apply (ψ : 𝓢(D, 𝕜)) (u : 𝓢(E, F)) : prodSMulCLM ψ u = prodSMul ψ u :=
  (rfl)

/-- The tensor product `ψ ↦ ψ ⊗ u` with a fixed Schwartz function `u` on `E`, as a continuous
linear map `𝓢(D, 𝕜) → 𝓢(D × E, F)`. -/
def prodSMulRightCLM (u : 𝓢(E, F)) : 𝓢(D, 𝕜) →L[𝕜] 𝓢(D × E, F) :=
  mkCLM (fun ψ z ↦ ψ z.1 • u z.2) (fun ψ φ z ↦ by simp [add_smul])
    (fun a ψ z ↦ by simp [mul_smul]) (fun ψ ↦ (prodSMul ψ u).smooth ⊤) fun n ↦
    ⟨Finset.Iic n, 2 ^ (n.2 + 1) * (Finset.Iic n).sup (schwartzSeminormFamily 𝕜 E F) u,
      mul_nonneg (by positivity) (apply_nonneg _ _),
      fun ψ z ↦ (norm_pow_mul_norm_iteratedFDeriv_smul_le_sup ψ u n z).trans_eq (by ring)⟩

@[simp]
theorem prodSMulRightCLM_apply (u : 𝓢(E, F)) (ψ : 𝓢(D, 𝕜)) :
    prodSMulRightCLM u ψ = prodSMul ψ u :=
  (rfl)

/-- **Joint continuity of the tensor product** of Schwartz functions: `(ψ, u) ↦ ψ ⊗ u` is
continuous on `𝓢(D, 𝕜) × 𝓢(E, F)`, since each seminorm of `ψ ⊗ u` is bounded by a product of
finitely many seminorms of `ψ` and of `u`. -/
theorem continuous_prodSMul : Continuous fun p : 𝓢(D, 𝕜) × 𝓢(E, F) ↦ prodSMul p.1 p.2 := by
  refine (schwartz_withSeminorms 𝕜 D 𝕜).continuous_bilinear_of_seminorm_le
    (schwartz_withSeminorms 𝕜 E F) (schwartz_withSeminorms 𝕜 (D × E) F)
    (LinearMap.mk₂ 𝕜 prodSMul add_prodSMul smul_prodSMul prodSMul_add
      fun c ψ u ↦ prodSMul_smul ψ c u) fun n ↦
    ⟨Finset.Iic n, Finset.Iic n, 2 ^ (n.2 + 1), fun ψ u ↦ ?_⟩
  refine seminorm_le_bound 𝕜 n.1 n.2 _ (mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)) (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _))
    fun z ↦ (norm_pow_mul_norm_iteratedFDeriv_smul_le_sup ψ u n z).trans ?_
  rw [mul_assoc]
  gcongr
  -- A finite supremum of seminorms is at most their sum.
  all_goals
    refine Seminorm.finset_sup_apply_le ?_ fun _ hi ↦
      Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _) hi
    exact Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _

section RCLike

variable {𝕂 : Type*} [RCLike 𝕂]

/-- **Swapping the factors of a tensor product.** For `𝕂`-valued Schwartz functions, `ψ ⊗ u` is
`u ⊗ ψ` read through the swap `D × E ≃ E × D`. -/
theorem prodSMul_eq_compCLMOfContinuousLinearEquiv_prodComm (ψ : 𝓢(D, 𝕂)) (u : 𝓢(E, 𝕂)) :
    prodSMul ψ u = compCLMOfContinuousLinearEquiv 𝕂 (ContinuousLinearEquiv.prodComm ℝ D E)
      (prodSMul u ψ) := by
  ext z
  simp [mul_comm]

end RCLike

/-- **Derivatives of a tensor product.** The directional derivative of `ψ ⊗ u` in the direction
`(s, a)` is `(∂_s ψ) ⊗ u + ψ ⊗ ∂_a u`. -/
@[simp]
theorem lineDerivOp_prodSMul (ψ : 𝓢(D, 𝕜)) (u : 𝓢(E, F)) (s : D) (a : E) :
    ∂_{(s, a)} (prodSMul ψ u) = prodSMul (∂_{s} ψ) u + prodSMul ψ (∂_{a} u) := by
  ext z
  have h : HasFDerivAt (fun z : D × E => ψ z.1 • u z.2)
      (ψ z.1 • (fderiv ℝ u z.2).comp (ContinuousLinearMap.snd ℝ D E) +
        ((fderiv ℝ ψ z.1).comp (ContinuousLinearMap.fst ℝ D E)).smulRight (u z.2)) z :=
    (ψ.differentiableAt.hasFDerivAt.comp z hasFDerivAt_fst).smul
      (u.differentiableAt.hasFDerivAt.comp z hasFDerivAt_snd)
  rw [lineDerivOp_apply_eq_fderiv, coe_prodSMul]
  simp [h.fderiv, lineDerivOp_apply_eq_fderiv, add_comm]

/-! ### Products over a finite type -/

/-- For a finite type `ι`, `u ↦ ∏ᵢ φ i (u i)` is a Schwartz function on `ι → E`: induction on `ι`,
splitting off one coordinate with `prodSMul`. -/
private theorem exists_apply_eq_prod (ι : Type*) [Fintype ι] (φ : ι → 𝓢(E, 𝕜)) :
    ∃ ψ : 𝓢(ι → E, 𝕜), ∀ u, ψ u = ∏ i, φ i (u i) := by
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ φ : ι → 𝓢(E, 𝕜),
    ∃ ψ : 𝓢(ι → E, 𝕜), ∀ u, ψ u = ∏ i, φ i (u i)) ?_ ?_ ?_ ι φ
  · intro α β _ e h φ
    let : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨ψ, hψ⟩ := h (φ ∘ e)
    refine ⟨compCLMOfContinuousLinearEquiv ℝ
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ E) e).symm ψ, fun u ↦ ?_⟩
    simp only [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, hψ,
      ContinuousLinearEquiv.piCongrLeft_symm_apply]
    exact e.prod_comp fun i ↦ φ i (u i)
  · intro φ
    refine ⟨HasCompactSupport.toSchwartzMap (f := fun _ ↦ (1 : 𝕜))
      Set.subsingleton_of_subsingleton.isCompact contDiff_const, fun u ↦ ?_⟩
    rw [Fintype.prod_empty]
    rfl
  · intro α _ h φ
    obtain ⟨ψ, hψ⟩ := h fun i ↦ φ (some i)
    refine ⟨compCLMOfContinuousLinearEquiv ℝ
      (ContinuousLinearEquiv.piOptionEquivProd ℝ (M := fun _ : Option α ↦ E))
      (prodSMul (φ none) ψ), fun u ↦ ?_⟩
    rw [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.piOptionEquivProd_apply, prodSMul_apply, Fintype.prod_option,
      smul_eq_mul]
    exact congrArg (φ none (u none) * ·) (hψ _)

variable {ι : Type*} [Fintype ι]

/-- The tensor product `u ↦ ∏ᵢ φ i (u i)` of `𝕜`-valued Schwartz functions `φ i` on `E`, indexed
by a finite type `ι`, a Schwartz function on `ι → E`. For `ι` empty it is the constant `1`. -/
def piProd (φ : ι → 𝓢(E, 𝕜)) : 𝓢(ι → E, 𝕜) where
  toFun u := ∏ i, φ i (u i)
  smooth' := by
    obtain ⟨ψ, hψ⟩ := exists_apply_eq_prod ι φ
    exact funext hψ ▸ ψ.smooth ⊤
  decay' := by
    obtain ⟨ψ, hψ⟩ := exists_apply_eq_prod ι φ
    exact funext hψ ▸ ψ.decay'

@[simp]
theorem piProd_apply (φ : ι → 𝓢(E, 𝕜)) (u : ι → E) : piProd φ u = ∏ i, φ i (u i) :=
  (rfl)

end SchwartzMap
