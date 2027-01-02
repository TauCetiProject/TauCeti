/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Amplification
public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Multiplier.Basic
public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Vector
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete

/-!
# Matrix coefficients on `L²_Λ(ℝᴺ)`

A matrix field `M` on Euclidean space whose entries are multipliers of `L²_Λ`, that is, measurable,
bounded and periodic, acts on the space `L²_Λ(ℝᴺ)` of square integrable periodic fields by
`w ↦ M w`. This file defines the operator `mulVecL M` and transfers to it the facts about scalar
multipliers: dependence on a parameter and integration by parts.

## Main definition

* `TauCeti.PartiallyPeriodicSobolev.mulVecL M`: multiplication by the matrix field `M`.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.toField_mulVecL_ae_eq`: the values of `mulVecL M w` are `M w`.
* `TauCeti.PartiallyPeriodicSobolev.inner_mulVecL_left_eq_right_transpose`: the adjoint of
  `mulVecL M` is `mulVecL Mᵀ`.
* `TauCeti.PartiallyPeriodicSobolev.norm_mulVecL_apply_le`,
  `TauCeti.PartiallyPeriodicSobolev.norm_mulVecL_apply_le_of_forall_abs_le`: a bound for `‖M w‖`
  from a pointwise bound of `|M ξ|`, or from one for the entries of `M`.
* `TauCeti.PartiallyPeriodicSobolev.inner_mulVecL_self_le`,
  `TauCeti.PartiallyPeriodicSobolev.le_inner_mulVecL_self`,
  `TauCeti.PartiallyPeriodicSobolev.abs_inner_mulVecL_self_le`: a pointwise bound of the quadratic
  form of `M` bounds the quadratic form of `mulVecL M`.
* `TauCeti.PartiallyPeriodicSobolev.tendsto_mulVecL`,
  `TauCeti.PartiallyPeriodicSobolev.continuousOn_mulVecL`,
  `TauCeti.PartiallyPeriodicSobolev.hasDerivAt_mulVecL`: strong convergence, continuity and the
  product rule for coefficients depending on a parameter.
* `TauCeti.PartiallyPeriodicSobolev.inner_mulVecL_weakDerivVec_add`: integration by parts with a
  `C¹` matrix coefficient.
-/

public section

open Filter MeasureTheory Matrix
open scoped InnerProductSpace Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n N : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
  {F : Set (EuclideanSpace ℝ (Fin n))} {M M' : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}

/-- **Multiplication by a matrix field** on `L²_Λ(ℝᴺ)`. Its entries are the multiplication operators
by the entries of `M`; an entry of `M` that is not a multiplier counts as zero by convention. -/
noncomputable def mulVecL (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ) :
    sobolevSpaceVec Λ 0 N →L[ℝ] sobolevSpaceVec Λ 0 N :=
  .ofPiLpEntries fun i j ↦ mulL fun x ↦ M x i j

/-- The components of `mulVecL M w`. -/
theorem mulVecL_apply (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (w : sobolevSpaceVec Λ 0 N) (i : Fin N) :
    mulVecL M w i = ∑ j, mulL (fun x ↦ M x i j) (w j) :=
  ContinuousLinearMap.ofPiLpEntries_apply _ _ _

/-- The values of `mulVecL M w` are the products `M x *ᵥ w x`. -/
theorem toField_mulVecL_ae_eq (hM : ∀ i j, IsMultiplier Λ fun x ↦ M x i j)
    (w : sobolevSpaceVec Λ 0 N) :
    toField (mulVecL M w) =ᵐ[volume] fun x ↦ M x *ᵥ toField w x := by
  have h (i : Fin N) : (mulVecL M w i : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      fun x ↦ ∑ j, (mulL (fun x ↦ M x i j) (w j) : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) x := by
    rw [mulVecL_apply, AddSubmonoidClass.coe_finsetSum]
    exact AEEqFun.coeFn_fun_finsetSum _ _
  filter_upwards [ae_all_iff.2 h, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
    mulL_ae_eq (hM i j) (w j)] with x h₁ h₂
  ext i
  simp only [toField_apply, h₁, h₂, mulVec, dotProduct]

/-- The bilinear form of `mulVecL M` as an integral over any fundamental domain. -/
theorem inner_mulVecL_eq_setIntegral (hF : IsAddFundamentalDomain Λ F volume)
    (hM : ∀ i j, IsMultiplier Λ fun x ↦ M x i j) (v w : sobolevSpaceVec Λ 0 N) :
    ⟪v, mulVecL M w⟫_ℝ = ∫ x in F, toField v x ⬝ᵥ (M x *ᵥ toField w x) := by
  rw [inner_eq_setIntegral_dotProduct hF]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [toField_mulVecL_ae_eq hM w] with x hx
  rw [hx]

/-- The density `⟪v, M w⟫` is integrable over a fundamental domain. -/
theorem integrableOn_dotProduct_mulVec (hF : IsAddFundamentalDomain Λ F volume)
    (hM : ∀ i j, IsMultiplier Λ fun x ↦ M x i j) (v w : sobolevSpaceVec Λ 0 N) :
    IntegrableOn (fun x ↦ toField v x ⬝ᵥ (M x *ᵥ toField w x)) F := by
  refine (integrableOn_toField_dotProduct hF v (mulVecL M w)).congr (ae_restrict_of_ae ?_)
  filter_upwards [toField_mulVecL_ae_eq hM w] with x hx
  rw [hx]

/-- **The adjoint of multiplication by `M`** is multiplication by the transpose of `M`. -/
theorem inner_mulVecL_left_eq_right_transpose
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ) (v w : sobolevSpaceVec Λ 0 N) :
    ⟪mulVecL M v, w⟫_ℝ = ⟪v, mulVecL (fun x ↦ (M x)ᵀ) w⟫_ℝ := by
  simp only [PiLp.inner_apply, mulVecL_apply, sum_inner, inner_sum, transpose_apply,
    inner_mulL_left_eq_right]
  exact Finset.sum_comm

/-- Matrix fields that agree almost everywhere have the same multiplication operator. -/
theorem mulVecL_congr_ae (h : M =ᵐ[volume] M') :
    (mulVecL M : sobolevSpaceVec Λ 0 N →L[ℝ] sobolevSpaceVec Λ 0 N) = mulVecL M' := by
  have hij (i j : Fin N) : (fun x ↦ M x i j) =ᵐ[volume] fun x ↦ M' x i j :=
    h.mono fun x hx ↦ congr($hx i j)
  refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun i ↦ ?_
  simp only [mulVecL_apply, fun j ↦ mulL_congr_ae (Λ := Λ) (hij i j)]

/-- Multiplication by a product of matrix fields is the composition of the operators. -/
theorem mulVecL_mul (hM : ∀ i j, IsMultiplier Λ fun x ↦ M x i j)
    (hM' : ∀ i j, IsMultiplier Λ fun x ↦ M' x i j) :
    (mulVecL (fun x ↦ M x * M' x) : sobolevSpaceVec Λ 0 N →L[ℝ] sobolevSpaceVec Λ 0 N) =
      mulVecL M ∘L mulVecL M' := by
  have hMM' (i j : Fin N) : IsMultiplier Λ fun x ↦ (M x * M' x) i j := by
    simpa only [Matrix.mul_apply] using .sum fun r _ ↦ (hM i r).mul (hM' r j)
  refine ContinuousLinearMap.ext fun w ↦ toField_ae_eq_iff.1 ?_
  filter_upwards [toField_mulVecL_ae_eq hMM' w, toField_mulVecL_ae_eq hM (mulVecL M' w),
    toField_mulVecL_ae_eq hM' w] with x h₁ h₂ h₃
  rw [h₁, ContinuousLinearMap.comp_apply, h₂, h₃, mulVec_mulVec]

/-- Multiplication by a sum of matrix fields. -/
theorem mulVecL_add (hM : ∀ i j, IsMultiplier Λ fun x ↦ M x i j)
    (hM' : ∀ i j, IsMultiplier Λ fun x ↦ M' x i j) :
    (mulVecL (fun x ↦ M x + M' x) : sobolevSpaceVec Λ 0 N →L[ℝ] sobolevSpaceVec Λ 0 N) =
      mulVecL M + mulVecL M' := by
  refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun i ↦ ?_
  simp only [_root_.add_apply, PiLp.add_apply, mulVecL_apply, Matrix.add_apply,
    mulL_add (hM _ _) (hM' _ _), Finset.sum_add_distrib]

/-- Multiplication by a constant multiple of a matrix field. -/
@[simp]
theorem mulVecL_const_smul (c : ℝ) (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ) :
    (mulVecL (fun x ↦ c • M x) : sobolevSpaceVec Λ 0 N →L[ℝ] sobolevSpaceVec Λ 0 N) =
      c • mulVecL M := by
  refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun i ↦ ?_
  simp only [_root_.smul_apply, PiLp.smul_apply, mulVecL_apply, Matrix.smul_apply, smul_eq_mul,
    mulL_const_mul, Finset.smul_sum]

/-- Multiplication by the negative of a matrix field. -/
@[simp]
theorem mulVecL_neg (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ) :
    (mulVecL (fun x ↦ -M x) : sobolevSpaceVec Λ 0 N →L[ℝ] sobolevSpaceVec Λ 0 N) =
      -mulVecL M := by
  refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun i ↦ ?_
  simp only [_root_.neg_apply, PiLp.neg_apply, mulVecL_apply, Matrix.neg_apply, mulL_neg,
    Finset.sum_neg_distrib]

/-- Multiplication by a difference of matrix fields. -/
theorem mulVecL_sub (hM : ∀ i j, IsMultiplier Λ fun x ↦ M x i j)
    (hM' : ∀ i j, IsMultiplier Λ fun x ↦ M' x i j) :
    (mulVecL (fun x ↦ M x - M' x) : sobolevSpaceVec Λ 0 N →L[ℝ] sobolevSpaceVec Λ 0 N) =
      mulVecL M - mulVecL M' := by
  have h := mulVecL_add (M' := fun x ↦ -M' x) hM fun i j ↦ (hM' i j).neg
  simpa only [sub_eq_add_neg, mulVecL_neg] using h

/-- Multiplication by a finite sum of matrix fields. -/
theorem mulVecL_sum {ι : Type*} {s : Finset ι}
    {Q : ι → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hQ : ∀ r ∈ s, ∀ i j, IsMultiplier Λ fun x ↦ Q r x i j) :
    (mulVecL (fun x ↦ ∑ r ∈ s, Q r x) : sobolevSpaceVec Λ 0 N →L[ℝ] sobolevSpaceVec Λ 0 N) =
      ∑ r ∈ s, mulVecL (Q r) := by
  refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun i ↦ ?_
  simp only [_root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, mulVecL_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mulL_sum fun r hr ↦ hQ r hr i j, _root_.sum_apply]

/-- Multiplication by the zero matrix is zero. -/
@[simp]
theorem mulVecL_zero :
    (mulVecL (fun _ ↦ 0) : sobolevSpaceVec Λ 0 N →L[ℝ] sobolevSpaceVec Λ 0 N) = 0 := by
  refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun i ↦ ?_
  simp only [mulVecL_apply, Matrix.zero_apply, mulL_zero, _root_.zero_apply, PiLp.zero_apply,
    Finset.sum_const_zero]

/-- Multiplication by the identity matrix is the identity. -/
@[simp]
theorem mulVecL_one :
    (mulVecL (fun _ ↦ 1) : sobolevSpaceVec Λ 0 N →L[ℝ] sobolevSpaceVec Λ 0 N) = .id ℝ _ := by
  refine ContinuousLinearMap.ext fun w ↦ toField_ae_eq_iff.1 ?_
  filter_upwards [toField_mulVecL_ae_eq (M := fun _ ↦ 1) (fun i j ↦ .const _) w] with x hx
  rw [hx, one_mulVec, ContinuousLinearMap.id_apply]

/-- **A bound for the norm** of `mulVecL M w` from a pointwise one: if `|M ξ| ≤ κ |ξ|` almost
everywhere, then `‖M w‖ ≤ κ ‖w‖` in `L²_Λ(ℝᴺ)`. -/
theorem norm_mulVecL_apply_le (hM : ∀ i j, IsMultiplier Λ fun x ↦ M x i j) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ᵐ x, ∀ ξ : Fin N → ℝ, (M x *ᵥ ξ) ⬝ᵥ (M x *ᵥ ξ) ≤ κ ^ 2 * (ξ ⬝ᵥ ξ))
    (w : sobolevSpaceVec Λ 0 N) : ‖mulVecL M w‖ ≤ κ * ‖w‖ := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_eq_setIntegral_dotProduct hF, norm_sq_eq_setIntegral_dotProduct hF,
    ← integral_const_mul]
  refine integral_mono_ae (integrableOn_toField_dotProduct hF _ _)
    ((integrableOn_toField_dotProduct hF w w).const_mul _) (ae_restrict_of_ae ?_)
  filter_upwards [toField_mulVecL_ae_eq hM w, hκ] with x h₁ h₂
  rw [h₁]
  exact h₂ _

/-- **A bound for the norm** of `mulVecL M w` from one for the entries of `M`: if `|M i j| ≤ C`
almost everywhere, then `‖M w‖ ≤ N C ‖w‖` in `L²_Λ(ℝᴺ)`. -/
theorem norm_mulVecL_apply_le_of_forall_abs_le {C : ℝ} (hC : ∀ i j, ∀ᵐ x, |M x i j| ≤ C)
    (w : sobolevSpaceVec Λ 0 N) : ‖mulVecL M w‖ ≤ N * C * ‖w‖ := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [Subsingleton.elim w 0]
  have hC0 : 0 ≤ C := have ⟨_, hx⟩ := (hC ⟨0, hN⟩ ⟨0, hN⟩).exists; (abs_nonneg _).trans hx
  have hi (i : Fin N) : ‖mulVecL M w i‖ ^ 2 ≤ N * C ^ 2 * ‖w‖ ^ 2 := by
    have h : ‖mulVecL M w i‖ ≤ C * ∑ j, ‖w j‖ := by
      rw [mulVecL_apply, Finset.mul_sum]
      exact norm_sum_le_of_le _ fun j _ ↦ norm_mulL_apply_le (hC i j) (w j)
    have h' : (∑ j, ‖w j‖) ^ 2 ≤ N * ‖w‖ ^ 2 := by
      simpa only [PiLp.norm_sq_eq_of_L2, Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ ‖w j‖)
    calc _ ≤ (C * ∑ j, ‖w j‖) ^ 2 := by gcongr
      _ = C ^ 2 * (∑ j, ‖w j‖) ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * (N * ‖w‖ ^ 2) := by gcongr
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum fun i _ ↦ hi i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **An upper bound for the quadratic form** of `mulVecL M` from a pointwise one: if
`⟪ξ, M ξ⟫ ≤ κ |ξ|²` almost everywhere, then `⟪w, M w⟫ ≤ κ ‖w‖²` in `L²_Λ(ℝᴺ)`. -/
theorem inner_mulVecL_self_le (hM : ∀ i j, IsMultiplier Λ fun x ↦ M x i j) {κ : ℝ}
    (hκ : ∀ᵐ x, ∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (M x *ᵥ ξ) ≤ κ * (ξ ⬝ᵥ ξ)) (w : sobolevSpaceVec Λ 0 N) :
    ⟪w, mulVecL M w⟫_ℝ ≤ κ * ‖w‖ ^ 2 := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  rw [inner_mulVecL_eq_setIntegral hF hM, norm_sq_eq_setIntegral_dotProduct hF,
    ← integral_const_mul]
  exact integral_mono_ae (integrableOn_dotProduct_mulVec hF hM w w)
    ((integrableOn_toField_dotProduct hF w w).const_mul κ)
    (ae_restrict_of_ae (hκ.mono fun x hx ↦ hx _))

/-- **A lower bound for the quadratic form** of `mulVecL M` from a pointwise one: if
`κ |ξ|² ≤ ⟪ξ, M ξ⟫` almost everywhere, then `κ ‖w‖² ≤ ⟪w, M w⟫` in `L²_Λ(ℝᴺ)`. -/
theorem le_inner_mulVecL_self (hM : ∀ i j, IsMultiplier Λ fun x ↦ M x i j) {κ : ℝ}
    (hκ : ∀ᵐ x, ∀ ξ : Fin N → ℝ, κ * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (M x *ᵥ ξ)) (w : sobolevSpaceVec Λ 0 N) :
    κ * ‖w‖ ^ 2 ≤ ⟪w, mulVecL M w⟫_ℝ := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  rw [inner_mulVecL_eq_setIntegral hF hM, norm_sq_eq_setIntegral_dotProduct hF,
    ← integral_const_mul]
  exact integral_mono_ae ((integrableOn_toField_dotProduct hF w w).const_mul κ)
    (integrableOn_dotProduct_mulVec hF hM w w) (ae_restrict_of_ae (hκ.mono fun x hx ↦ hx _))

/-- **A two-sided bound for the quadratic form** of `mulVecL M` from a pointwise one: if
`|⟪ξ, M ξ⟫| ≤ κ |ξ|²` almost everywhere, then `|⟪w, M w⟫| ≤ κ ‖w‖²` in `L²_Λ(ℝᴺ)`. -/
theorem abs_inner_mulVecL_self_le (hM : ∀ i j, IsMultiplier Λ fun x ↦ M x i j) {κ : ℝ}
    (hκ : ∀ᵐ x, ∀ ξ : Fin N → ℝ, |ξ ⬝ᵥ (M x *ᵥ ξ)| ≤ κ * (ξ ⬝ᵥ ξ)) (w : sobolevSpaceVec Λ 0 N) :
    |⟪w, mulVecL M w⟫_ℝ| ≤ κ * ‖w‖ ^ 2 := by
  refine abs_le.2 ⟨?_, inner_mulVecL_self_le hM
    (hκ.mono fun x hx ξ ↦ (le_abs_self _).trans (hx ξ)) w⟩
  rw [← neg_mul]
  exact le_inner_mulVecL_self hM (hκ.mono fun x hx ξ ↦ by
    rw [neg_mul]
    exact (abs_le.1 (hx ξ)).1) w

/-! ### Dependence on a parameter -/

/-- **Strong convergence of matrix multiplication operators**: if the matrix fields `Q s` have
uniformly bounded entries and converge almost everywhere to `M`, and `w s → w₀`, then
`Q s (w s) → M w₀` in `L²_Λ(ℝᴺ)`. -/
theorem tendsto_mulVecL {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Q : ι → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ} {w : ι → sobolevSpaceVec Λ 0 N}
    {w₀ : sobolevSpaceVec Λ 0 N} {C : ℝ} (hQ : ∀ i j, ∀ᶠ s in l, IsMultiplier Λ fun x ↦ Q s x i j)
    (hC : ∀ i j, ∀ᶠ s in l, ∀ᵐ x, |Q s x i j| ≤ C)
    (hlim : ∀ i j, ∀ᵐ x, Tendsto (fun s ↦ Q s x i j) l (𝓝 (M x i j))) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun s ↦ mulVecL (Q s) (w s)) l (𝓝 (mulVecL M w₀)) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ _).toHomeomorph.isInducing.tendsto_nhds_iff.2
    (tendsto_pi_nhds.2 fun i ↦ ?_)
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_toHomeomorph,
    PiLp.coe_continuousLinearEquiv, mulVecL_apply]
  exact tendsto_finsetSum _ fun j _ ↦ tendsto_mulL (hQ i j) (hC i j) (hlim i j)
    (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin N ↦ sobolevSpace Λ 0) j).continuous.tendsto _).comp hw)

/-- **Continuity of matrix multiplication in a parameter**: if the entries of `Q s`, for `s ∈ T`,
are uniformly bounded multipliers and are continuous in `s` at almost every point of space, and `w`
is continuous on `T` in `L²_Λ(ℝᴺ)`, then so is `s ↦ Q s (w s)`. -/
theorem continuousOn_mulVecL {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {T : Set X}
    {Q : X → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ} {w : X → sobolevSpaceVec Λ 0 N}
    {C : ℝ} (hQ : ∀ s ∈ T, ∀ i j, IsMultiplier Λ fun x ↦ Q s x i j)
    (hC : ∀ s ∈ T, ∀ i j, ∀ᵐ x, |Q s x i j| ≤ C)
    (hcont : ∀ i j, ∀ᵐ x, ContinuousOn (fun s ↦ Q s x i j) T)
    (hw : ContinuousOn w T) : ContinuousOn (fun s ↦ mulVecL (Q s) (w s)) T := fun s hs ↦
  tendsto_mulVecL
    (fun i j ↦ eventually_of_mem self_mem_nhdsWithin fun r hr ↦ hQ r hr i j)
    (fun i j ↦ eventually_of_mem self_mem_nhdsWithin fun r hr ↦ hC r hr i j)
    (fun i j ↦ (hcont i j).mono fun _ hx ↦ hx s hs) (hw s hs)

/-- **The product rule for matrix multiplication operators**: if the entries of `Q s` are
multipliers for `s` near `t` and have, at almost every point of space, a uniformly bounded
derivative `Q' s` in `s` on a fixed neighbourhood `U` of `t`, and `w` is a curve in `L²_Λ(ℝᴺ)`
differentiable at `t`, then `(Q w)' = Q w' + Q' w` at `t`. -/
theorem hasDerivAt_mulVecL {Q Q' : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    {w : ℝ → sobolevSpaceVec Λ 0 N} {w' : sobolevSpaceVec Λ 0 N} {t D : ℝ}
    {U : Set ℝ} (hU : U ∈ 𝓝 t) (hQ : ∀ i j, ∀ᶠ s in 𝓝 t, IsMultiplier Λ fun x ↦ Q s x i j)
    (hderiv : ∀ i j, ∀ᵐ x, ∀ s ∈ U, HasDerivAt (fun r ↦ Q r x i j) (Q' s x i j) s)
    (hD : ∀ i j, ∀ᵐ x, ∀ s ∈ U, |Q' s x i j| ≤ D) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ mulVecL (Q s) (w s)) (mulVecL (Q t) w' + mulVecL (Q' t) (w t)) t := by
  suffices h : HasDerivAt (fun s i ↦ mulVecL (Q s) (w s) i)
      (fun i ↦ (mulVecL (Q t) w' + mulVecL (Q' t) (w t)) i) t from
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N ↦
      sobolevSpace Λ 0).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  refine hasDerivAt_pi.2 fun i ↦ ?_
  simp only [PiLp.add_apply, mulVecL_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_mulL hU (hQ i j) (hderiv i j) (hD i j)
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin N ↦ sobolevSpace Λ 0) j).hasFDerivAt.comp_hasDerivAt t hw)

/-! ### Integration by parts -/

/-- **Integration by parts with a matrix coefficient**: if `M` has `C¹` entries which are
multipliers together with their `i`-th partial derivatives, then
`⟪M ∂ᵢv, w⟫ + ⟪M v, ∂ᵢw⟫ = -⟪(∂ᵢM) v, w⟫` for `v w : H¹_Λ(ℝᴺ)`. -/
theorem inner_mulVecL_weakDerivVec_add (i : Fin n) (hM : ∀ a b, IsMultiplier Λ fun x ↦ M x a b)
    (hM1 : ∀ a b, ContDiff ℝ 1 fun x ↦ M x a b)
    (hM' : ∀ a b, IsMultiplier Λ fun x ↦
      fderiv ℝ (fun y ↦ M y a b) x (EuclideanSpace.single i 1))
    (v w : sobolevSpaceVec Λ 1 N) :
    ⟪mulVecL M (weakDerivVec N i v), inclusionVec N zero_le_one w⟫_ℝ +
        ⟪mulVecL M (inclusionVec N zero_le_one v), weakDerivVec N i w⟫_ℝ =
      -⟪mulVecL (fun x ↦ of fun a b ↦ fderiv ℝ (fun y ↦ M y a b) x (EuclideanSpace.single i 1))
        (inclusionVec N zero_le_one v), inclusionVec N zero_le_one w⟫_ℝ := by
  simp only [PiLp.inner_apply, mulVecL_apply, sum_inner, inclusionVec_apply,
    weakDerivVec_apply, of_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
    inner_mulL_weakDeriv_add i (hM _ _) (hM1 _ _) (hM' _ _)]

end TauCeti.PartiallyPeriodicSobolev
