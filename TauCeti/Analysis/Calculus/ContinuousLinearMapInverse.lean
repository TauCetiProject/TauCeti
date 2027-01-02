/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Normed.Operator.ApproximateInverse
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Inverting and differentiating continuous linear maps

This file collects facts about inverting and differentiating continuous linear maps, and about ring
inverses in a general normed algebra. The first is a perturbation criterion: a map differing from a
continuous linear equivalence `L` by less than `‖L⁻¹‖⁻¹` in operator norm is again invertible, by a
Neumann series. The second packages the derivative of a differentiable inverse family of continuous
linear maps at an invertible base point, including its action on a varying vector; that is the
analytic input for differentiating a vector-field pullback along a parametric family. For families
on a general domain, with values in the `𝕜'`-linear maps and differentiated over a subfield `𝕜`, it
gives the smoothness of the inverse family and the derivative formula `∂ᵥ(f⁻¹) = -f⁻¹ (∂ᵥ f) f⁻¹`.
The last part works in an arbitrary normed algebra. It shows that the ring inverse of a `C^n`
family of units is `C^n` and computes the iterated derivatives of the inverse of an affine pencil.

## Main results

* `ContinuousLinearMap.isInvertible_of_norm_sub_lt` and
  `ContinuousLinearMap.isInvertible_of_norm_sub_le_half`: a continuous linear map closer to an
  invertible one than the reciprocal norm of its inverse — or than half of it — is itself
  invertible.
* `ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt`: the perturbation criterion phrased through
  an a priori estimate `‖x‖ ≤ C * ‖L x‖`, `C * ‖M - L‖ < 1`, as used in the method of
  continuity.
  `ContinuousLinearMap.bijective_add_smul_of_mul_norm_lt` is its scalar case: `L + c` is bijective
  when `C * ‖c‖ < 1`.
* `ContinuousLinearMap.IsInvertible.of_mul_norm_sub_lt` and
  `ContinuousLinearMap.IsInvertible.norm_inverse_le_of_mul_norm_sub_lt`: if `‖A⁻¹‖ ≤ M` and
  `M * ‖B - A‖ < 1`, then `B` is invertible with `‖B⁻¹‖ ≤ M / (1 - M * ‖B - A‖)`.
* `HasStrictFDerivAt.exists_continuousLinearEquiv_id_add`: `y ↦ y + f y` has an invertible strict
  derivative where `f` has a strict derivative of norm less than one.
* `ContinuousLinearMap.continuousOn_inverse`,
  `ContinuousLinearMap.IsInvertible.hasFDerivWithinAt_inverse`,
  `ContinuousLinearMap.contDiffOn_inverse`: within the set of invertible operators, inversion is
  continuous, has the derivative `H ↦ -A⁻¹ H A⁻¹` at `A`, and is `C^n`, `n ≤ ∞`. No completeness is
  assumed, so this set need not be open.
* `HasDerivAt.clm_inverse`: differentiates `(A t)⁻¹`.
* `HasDerivAt.clm_inverse_apply`: differentiates `(A t)⁻¹ (w t)`.
* `ContDiffWithinAt.clm_inverse`, `ContDiffAt.clm_inverse`, `ContDiffOn.clm_inverse`,
  `ContDiff.clm_inverse`: the inverse of a `C^n` family of maps between Banach spaces, on any
  domain, is `C^n` where the family is invertible.
* `DifferentiableAt.clm_inverse_of_completeSpace`: the inverse of a differentiable family between
  Banach spaces, on any domain, is differentiable at an invertible base point.
* `HasFDerivAt.clm_inverse`, `HasFDerivAt.clm_inverse_of_completeSpace`,
  `DifferentiableAt.fderiv_clm_inverse`: the derivative `∂ᵥ(f⁻¹) = -f⁻¹ (∂ᵥ f) f⁻¹` of an inverse
  family along a direction.
* `DifferentiableAt.norm_fderiv_clm_inverse_le`: the resulting bound
  `‖d(f⁻¹)‖ ≤ ‖f⁻¹‖ ‖df‖ ‖f⁻¹‖` at an invertible base point.
* `HasFDerivWithinAt.clm_inverse`, `DifferentiableWithinAt.fderivWithin_clm_inverse`: the same
  formula within a set with unique derivatives, with no completeness assumption.
* `TauCeti.norm_fderiv_le_of_comp_eq_id`: the bound `‖dg‖ ≤ D B' D` on the derivative of a
  pointwise two-sided inverse `g` of `f`, from `‖g‖ ≤ D` and `‖df‖ ≤ B'`.
* `TauCeti.contDiffOn_of_comp_eq_id`: a pointwise two-sided inverse of a `C^n` family on a set is
  `C^n` on that set.
* `HasDerivAt.clm_inverse_of_completeSpace`: the Banach-space specialization for a one-variable
  inverse family.
* `TauCeti.hasDerivAt_of_comp_eq_id`: the derivative `g' = -g A' g` of a pointwise two-sided
  inverse `g` of a one-variable family `A` near the base point.
* `HasDerivAt.clm_inverse_apply_of_completeSpace`: the Banach-space specialization acting on a
  vector curve.
* `DifferentiableAt.of_clm_apply_of_isInvertible`: recover a differentiable vector curve from its
  image under a differentiable family of operators invertible at the evaluation point.
* `ContDiffAt.inverse` and `ContDiff.inverse`: the ring inverse of a `C^n` family of units
  is `C^n`; `ContinuousAt.ringInverse` in `TauCeti.Topology.Algebra.IsOpenUnits` is the
  continuous version, on any topological domain.
* `TauCeti.iteratedDeriv_ringInverse_add_smul`: all derivatives of the ring inverse of an
  affine pencil, at any parameter where the pencil is a unit;
  `TauCeti.iteratedDeriv_ringInverse_one_sub_smul` is the commutative form for `1 - r • P`, and
  `TauCeti.iteratedDeriv_succ_smul_ringInverse_one_sub_smul` gives those of `r • (1 - r • P)⁻¹`.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

section Perturbation

/-- A continuous linear map that differs from a continuous linear equivalence `L` by less than
`‖L⁻¹‖⁻¹` in operator norm is itself invertible: `L⁻¹A` is close enough to `1` to be a unit of the
Banach algebra of endomorphisms of `E`. -/
theorem ContinuousLinearMap.isInvertible_of_norm_sub_lt [CompleteSpace E]
    (L : E ≃L[𝕜] F) {A : E →L[𝕜] F}
    (h : ‖A - (L : E →L[𝕜] F)‖₊ < ‖(L.symm : F →L[𝕜] E)‖₊⁻¹) : A.IsInvertible := by
  have hsymm : ‖(L.symm : F →L[𝕜] E)‖₊ ≠ 0 := by
    rintro h0
    rw [h0, inv_zero] at h
    simp at h
  have hpos : 0 < ‖(L.symm : F →L[𝕜] E)‖ := by
    simpa using pos_iff_ne_zero.2 hsymm
  have hreal : ‖A - (L : E →L[𝕜] F)‖ < ‖(L.symm : F →L[𝕜] E)‖⁻¹ := by
    rw [← NNReal.coe_lt_coe] at h
    simpa using h
  apply isInvertible_of_norm_symm_comp_sub_id_lt_one (A := L)
  rw [← L.coe_symm_comp_coe, ← comp_sub]
  refine (opNorm_comp_le _ _).trans_lt ?_
  rwa [← lt_inv_mul_iff₀ hpos, mul_one]

/-- A continuous linear map within `‖L⁻¹‖⁻¹ / 2` of a continuous linear equivalence `L` is
invertible. This is the shape in which Mathlib's inverse function theorem supplies the estimate. -/
theorem ContinuousLinearMap.isInvertible_of_norm_sub_le_half [CompleteSpace E]
    (L : E ≃L[𝕜] F) {A : E →L[𝕜] F}
    (h : ‖A - (L : E →L[𝕜] F)‖₊ ≤ ‖(L.symm : F →L[𝕜] E)‖₊⁻¹ / 2) : A.IsInvertible := by
  rcases eq_or_ne (‖(L.symm : F →L[𝕜] E)‖₊)⁻¹ 0 with h0 | h0
  · rw [h0, zero_div, nonpos_iff_eq_zero, nnNorm_eq_zero, sub_eq_zero] at h
    exact h ▸ ContinuousLinearMap.isInvertible_equiv
  · exact ContinuousLinearMap.isInvertible_of_norm_sub_lt L (h.trans_lt (NNReal.half_lt_self h0))

/-- **Invertibility is stable under perturbations small against an a priori estimate.** Let `E`
be a Banach space and `L : E →L[𝕜] F` surjective with `‖x‖ ≤ C * ‖L x‖`. Then every
`M : E →L[𝕜] F` with `C * ‖M - L‖ < 1` is invertible. -/
theorem ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt [CompleteSpace E]
    {L M : E →L[𝕜] F} {C : ℝ} (hL : Function.Surjective L) (hC : ∀ x, ‖x‖ ≤ C * ‖L x‖)
    (hM : C * ‖M - L‖ < 1) : M.IsInvertible := by
  obtain ⟨e, rfl⟩ := isInvertible_of_surjective_of_forall_norm_le hL hC
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the zero space every continuous linear map agrees with `e`.
    have hMe : M = e := ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]
    exact hMe ▸ isInvertible_equiv
  -- On a nontrivial space the estimate forces `0 < C`, and `‖e⁻¹‖ ≤ C`.
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hC0 : 0 < C := pos_of_mul_pos_left ((norm_pos_iff.2 hx).trans_le (hC x)) (norm_nonneg _)
  have hsymm : ‖(e.symm : F →L[𝕜] E)‖ ≤ C := opNorm_le_bound _ hC0.le fun y ↦ by
    simpa using norm_inverse_apply_le_of_forall_norm_le e.surjective hC y
  have hsymm0 : 0 < ‖(e.symm : F →L[𝕜] E)‖ :=
    norm_pos_iff.2 fun h ↦ hx (by simpa using congr($h (e x)))
  refine isInvertible_of_norm_sub_lt e ?_
  rw [← NNReal.coe_lt_coe]
  push_cast
  calc ‖M - e‖ < C⁻¹ := by simpa using (lt_inv_mul_iff₀ hC0).2 hM
    _ ≤ ‖(e.symm : F →L[𝕜] E)‖⁻¹ := inv_anti₀ hsymm0 hsymm

/-- **Scalar perturbations under an a priori estimate.** Let `E` be a Banach space and
`L : E →L[𝕜] E` surjective with `‖x‖ ≤ C * ‖L x‖`. Then `x ↦ L x + c • x` is bijective for every
scalar `c` with `C * ‖c‖ < 1`. -/
theorem ContinuousLinearMap.bijective_add_smul_of_mul_norm_lt [CompleteSpace E] {L : E →L[𝕜] E}
    {C : ℝ} (hL : Function.Surjective L) (hC : ∀ x, ‖x‖ ≤ C * ‖L x‖) {c : 𝕜}
    (hc : C * ‖c‖ < 1) : Function.Bijective fun x ↦ L x + c • x := by
  have hcid : ‖c • ContinuousLinearMap.id 𝕜 E‖ ≤ ‖c‖ :=
    (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) norm_id_le)
  obtain ⟨e, he⟩ := isInvertible_of_mul_norm_sub_lt (M := L + c • ContinuousLinearMap.id 𝕜 E) hL
    hC (by
      rw [add_sub_cancel_left]
      rcases le_or_gt 0 C with hC0 | hC0
      · exact (mul_le_mul_of_nonneg_left hcid hC0).trans_lt hc
      · nlinarith [norm_nonneg (c • ContinuousLinearMap.id 𝕜 E)])
  have hfun : (fun x ↦ L x + c • x) = ⇑e := by
    rw [← ContinuousLinearEquiv.coe_coe, he]
    funext x
    rw [add_apply, smul_apply, id_apply]
  exact hfun ▸ e.bijective

/-- A continuous linear map `B` with `M * ‖B - A‖ < 1`, where `M` bounds the inverse of an
invertible `A`, is invertible. -/
theorem ContinuousLinearMap.IsInvertible.of_mul_norm_sub_lt [CompleteSpace E] {A B : E →L[𝕜] F}
    (hA : A.IsInvertible) {M : ℝ} (hM : ‖A.inverse‖ ≤ M) (h : M * ‖B - A‖ < 1) :
    B.IsInvertible := by
  obtain ⟨e, rfl⟩ := hA
  refine isInvertible_of_mul_norm_sub_lt e.surjective (fun x ↦ ?_) h
  rw [inverse_equiv] at hM
  calc ‖x‖ = ‖(e.symm : F →L[𝕜] E) (e x)‖ := by simp
    _ ≤ ‖(e.symm : F →L[𝕜] E)‖ * ‖e x‖ := le_opNorm _ _
    _ ≤ M * ‖e x‖ := by gcongr

/-- **The Neumann bound for the inverse of a perturbation.** If `‖A⁻¹‖ ≤ M` for an invertible
`A` and `M * ‖B - A‖ < 1`, then `B` is invertible
(`ContinuousLinearMap.IsInvertible.of_mul_norm_sub_lt`) and
`‖B⁻¹‖ ≤ M / (1 - M * ‖B - A‖)`. -/
theorem ContinuousLinearMap.IsInvertible.norm_inverse_le_of_mul_norm_sub_lt [CompleteSpace E]
    {A B : E →L[𝕜] F} (hA : A.IsInvertible) {M : ℝ} (hM : ‖A.inverse‖ ≤ M)
    (h : M * ‖B - A‖ < 1) : ‖B.inverse‖ ≤ M / (1 - M * ‖B - A‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hδ : 0 < 1 - M * ‖B - A‖ := sub_pos.2 h
  obtain ⟨f, rfl⟩ := hA.of_mul_norm_sub_lt hM h
  rw [inverse_equiv]
  refine opNorm_le_bound _ (div_nonneg hM0 hδ.le) fun y ↦ ?_
  -- With `x = B⁻¹ y`, `‖x‖ ≤ M ‖A x‖ ≤ M ‖y‖ + M ‖B - A‖ ‖x‖`.
  set x := (f.symm : F →L[𝕜] E) y
  have hy : (f : E →L[𝕜] F) x = y := by simp [x]
  have hAx : ‖A x‖ ≤ ‖y‖ + ‖(f : E →L[𝕜] F) - A‖ * ‖x‖ := by
    calc ‖A x‖ = ‖y - ((f : E →L[𝕜] F) - A) x‖ := by simp [hy]
      _ ≤ ‖y‖ + ‖((f : E →L[𝕜] F) - A) x‖ := norm_sub_le _ _
      _ ≤ ‖y‖ + ‖(f : E →L[𝕜] F) - A‖ * ‖x‖ := by gcongr; exact le_opNorm _ _
  have hx : ‖x‖ ≤ M * ‖A x‖ := by
    calc ‖x‖ ≤ ‖A.inverse‖ * ‖A x‖ := hA.norm_le_norm_inverse_mul_norm x
      _ ≤ M * ‖A x‖ := by gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  nlinarith [mul_le_mul_of_nonneg_left hAx hM0]

/-- A strict derivative of norm less than one is a small perturbation of the identity: if `f` has
strict derivative `f'` at `x` with `‖f'‖ < 1`, then `y ↦ y + f y` has an invertible strict
derivative at `x`, namely `1 + f'`. -/
theorem HasStrictFDerivAt.exists_continuousLinearEquiv_id_add [CompleteSpace E] {f : E → E}
    {f' : E →L[𝕜] E} {x : E} (hf : HasStrictFDerivAt f f' x) (hf' : ‖f'‖ < 1) :
    ∃ L : E ≃L[𝕜] E, HasStrictFDerivAt (fun y ↦ y + f y) (L : E →L[𝕜] E) x := by
  set L := ContinuousLinearEquiv.unitsEquiv 𝕜 E (Units.oneSub (-f') (by rwa [norm_neg]))
  have hL : (L : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E + f' := by
    ext v
    simp [L, ContinuousLinearEquiv.unitsEquiv_apply]
  exact ⟨L, hL ▸ (hasStrictFDerivAt_id x).add hf⟩

end Perturbation

section InvertibleOperators

open Asymptotics Filter Set

namespace ContinuousLinearMap

/-- Inversion is continuous on the set of invertible operators, also between incomplete spaces. -/
theorem continuousOn_inverse :
    ContinuousOn (inverse : (E →L[𝕜] F) → F →L[𝕜] E) {A | A.IsInvertible} :=
  fun _ hB ↦ continuousWithinAt_id.clm_inverse_of_eventually_isInvertible hB self_mem_nhdsWithin

/-- Within the set of invertible operators, inversion has the derivative `H ↦ -B⁻¹ H B⁻¹` at `B`,
also between incomplete spaces. -/
theorem IsInvertible.hasFDerivWithinAt_inverse {B : E →L[𝕜] F} (hB : B.IsInvertible) :
    HasFDerivWithinAt (inverse : (E →L[𝕜] F) → F →L[𝕜] E)
      (-(compL 𝕜 F F E B.inverse ∘L (compL 𝕜 F E F).flip B.inverse)) {A | A.IsInvertible} B := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)
  have hlim : Tendsto (fun A : E →L[𝕜] F ↦ ‖A.inverse - B.inverse‖ * ‖B.inverse‖)
      (𝓝[{A | A.IsInvertible}] B) (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (continuousOn_inverse B hB)).mul_const
      ‖B.inverse‖)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with A hA hAε
  have heq : A.inverse - B.inverse -
      (-(compL 𝕜 F F E B.inverse ∘L (compL 𝕜 F E F).flip B.inverse)) (A - B) =
      -((A.inverse - B.inverse) ∘L (A - B) ∘L B.inverse) := by
    ext x
    have hx := DFunLike.congr_fun (hA.inverse_sub_inverse hB) x
    simp only [sub_apply, neg_apply, comp_apply, compL_apply, flip_apply, map_sub] at hx ⊢
    rw [hx]
    abel
  rw [heq, norm_neg]
  calc ‖(A.inverse - B.inverse) ∘L (A - B) ∘L B.inverse‖
      ≤ ‖A.inverse - B.inverse‖ * (‖A - B‖ * ‖B.inverse‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ = ‖A.inverse - B.inverse‖ * ‖B.inverse‖ * ‖A - B‖ := by ring
    _ ≤ ε * ‖A - B‖ := by gcongr

/-- **Inversion is smooth on the set of invertible operators**, also between incomplete spaces,
where this set need not be open. -/
theorem contDiffOn_inverse {n : ℕ∞} :
    ContDiffOn 𝕜 n (inverse : (E →L[𝕜] F) → F →L[𝕜] E) {A | A.IsInvertible} := by
  suffices h : ∀ m : ℕ, ContDiffOn 𝕜 m (inverse : (E →L[𝕜] F) → F →L[𝕜] E) {A | A.IsInvertible} from
    contDiffOn_iff_forall_nat_le.2 fun m _ ↦ h m
  intro m
  induction m with
  | zero => exact contDiffOn_zero.2 continuousOn_inverse
  | succ m ih =>
    -- The normed spaces are given explicitly: unification does not find them.
    have h₁ : ContDiffOn 𝕜 m (fun A : E →L[𝕜] F ↦ compL 𝕜 F F E A.inverse) {A | A.IsInvertible} :=
      ContDiff.comp_contDiffOn (g := fun B ↦ compL 𝕜 F F E B) (ContinuousLinearMap.contDiff (𝕜 := 𝕜)
        (E := F →L[𝕜] E) (F := (F →L[𝕜] F) →L[𝕜] F →L[𝕜] E) (compL 𝕜 F F E)) ih
    have h₂ : ContDiffOn 𝕜 m (fun A : E →L[𝕜] F ↦ (compL 𝕜 F E F).flip A.inverse)
        {A | A.IsInvertible} :=
      ContDiff.comp_contDiffOn (g := fun B ↦ (compL 𝕜 F E F).flip B) (ContinuousLinearMap.contDiff
        (𝕜 := 𝕜) (E := F →L[𝕜] E) (F := (E →L[𝕜] F) →L[𝕜] F →L[𝕜] F) (compL 𝕜 F E F).flip) ih
    push_cast
    refine (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).2 fun B hB ↦
      ⟨{A | A.IsInvertible}, by rw [insert_eq_of_mem hB]; exact self_mem_nhdsWithin, by simp,
        fun A ↦ -(compL 𝕜 F F E A.inverse ∘L (compL 𝕜 F E F).flip A.inverse),
        fun A hA ↦ IsInvertible.hasFDerivWithinAt_inverse hA, (h₁.clm_comp h₂).neg⟩

end ContinuousLinearMap

end InvertibleOperators

section ScalarTower

/-! ### Inverse families on a general domain

Here the family takes values in the `𝕜'`-linear maps `G →L[𝕜'] H` and is differentiated over a
subfield `𝕜`, for instance the complex-linear maps between complex Banach spaces differentiated
over `ℝ`. -/

variable {𝕜' G H : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedAddCommGroup G] [NormedSpace 𝕜' G] [NormedSpace 𝕜 G] [IsScalarTower 𝕜 𝕜' G]
  [NormedAddCommGroup H] [NormedSpace 𝕜' H] [NormedSpace 𝕜 H] [IsScalarTower 𝕜 𝕜' H]
  {f : E → G →L[𝕜'] H} {s : Set E} {x : E} {n : WithTop ℕ∞}

/-- The inverse of a `C^n` family of continuous linear maps between Banach spaces is `C^n` within
any set at an invertible base point. -/
theorem ContDiffWithinAt.clm_inverse [CompleteSpace G] (hf : ContDiffWithinAt 𝕜 n f s x)
    (hx : (f x).IsInvertible) : ContDiffWithinAt 𝕜 n (fun y => (f y).inverse) s x :=
  ((hx.contDiffAt_map_inverse (𝕜 := 𝕜')).restrict_scalars 𝕜).comp_contDiffWithinAt x hf

/-- The inverse of a `C^n` family of continuous linear maps between Banach spaces is `C^n` at an
invertible base point. -/
theorem ContDiffAt.clm_inverse [CompleteSpace G] (hf : ContDiffAt 𝕜 n f x)
    (hx : (f x).IsInvertible) :
    ContDiffAt 𝕜 n (fun y => (f y).inverse) x :=
  ((hx.contDiffAt_map_inverse (𝕜 := 𝕜')).restrict_scalars 𝕜).comp x hf

/-- The inverse of a family of continuous linear maps between Banach spaces is `C^n` on every
set on which the family is `C^n` and invertible. -/
theorem ContDiffOn.clm_inverse [CompleteSpace G] (hf : ContDiffOn 𝕜 n f s)
    (hinv : ∀ y ∈ s, (f y).IsInvertible) :
    ContDiffOn 𝕜 n (fun y => (f y).inverse) s :=
  fun y hy => (hf y hy).clm_inverse (hinv y hy)

/-- The inverse of a `C^n` family of continuous linear maps between Banach spaces that is invertible
everywhere is `C^n`. -/
theorem ContDiff.clm_inverse [CompleteSpace G] (hf : ContDiff 𝕜 n f)
    (hinv : ∀ y, (f y).IsInvertible) :
    ContDiff 𝕜 n (fun y => (f y).inverse) :=
  contDiff_iff_contDiffAt.2 fun y => hf.contDiffAt.clm_inverse (hinv y)

/-- The derivative within a set with unique derivatives of an inverse family of continuous linear
maps, assuming the family is invertible at the base point and the inverse family is differentiable
within the set there: `D(f⁻¹)(v) = -f⁻¹ (f' v) f⁻¹`. -/
theorem HasFDerivWithinAt.clm_inverse {f' : E →L[𝕜] G →L[𝕜'] H}
    (hf : HasFDerivWithinAt f f' s x) (hs : UniqueDiffWithinAt 𝕜 s x) (hx : (f x).IsInvertible)
    (hinvx : DifferentiableWithinAt 𝕜 (fun y => (f y).inverse) s x) :
    HasFDerivWithinAt (fun y => (f y).inverse)
      (-(((ContinuousLinearMap.compL 𝕜' H H G).bilinearRestrictScalars 𝕜 𝕜 (f x).inverse).comp
        ((((ContinuousLinearMap.compL 𝕜' H G H).bilinearRestrictScalars 𝕜 𝕜).flip
          (f x).inverse).comp f'))) s x := by
  let B : (G →L[𝕜'] H) →L[𝕜] (H →L[𝕜'] G) →L[𝕜] (H →L[𝕜'] H) :=
    (ContinuousLinearMap.compL 𝕜' H G H).bilinearRestrictScalars 𝕜 𝕜
  have hev : (fun y => B (f y) (f y).inverse) =ᶠ[𝓝[s] x]
      fun _ => ContinuousLinearMap.id 𝕜' H := by
    filter_upwards [hx.eventually_of_tendsto_inverse hinvx.continuousWithinAt] with y hy
    exact hy.self_comp_inverse
  convert hinvx.hasFDerivWithinAt using 1
  ext1 v
  have h0 := congrArg (fun L => L v)
    (hev.fderivWithin_eq (𝕜 := 𝕜) (by simpa [B] using hx.self_comp_inverse))
  rw [B.fderivWithin_of_bilinear hf.differentiableWithinAt hinvx hs, hf.fderivWithin hs] at h0
  have h1 : (f x).comp (fderivWithin 𝕜 (fun y => (f y).inverse) s x v) =
      -((f' v).comp (f x).inverse) :=
    eq_neg_of_add_eq_zero_left (by simpa [B] using h0)
  calc _ = -((f x).inverse.comp ((f' v).comp (f x).inverse)) := by simp
    _ = ((f x).inverse.comp (f x)).comp (fderivWithin 𝕜 (fun y => (f y).inverse) s x v) := by
        rw [ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_neg]
    _ = _ := by rw [hx.inverse_comp_self, ContinuousLinearMap.id_comp]

/-- The derivative of an inverse family of continuous linear maps, assuming the family is
invertible at the base point and the inverse family is differentiable there:
`D(f⁻¹)(v) = -f⁻¹ (f' v) f⁻¹`. -/
theorem HasFDerivAt.clm_inverse {f' : E →L[𝕜] G →L[𝕜'] H} (hf : HasFDerivAt f f' x)
    (hx : (f x).IsInvertible) (hinvx : DifferentiableAt 𝕜 (fun y => (f y).inverse) x) :
    HasFDerivAt (fun y => (f y).inverse)
      (-(((ContinuousLinearMap.compL 𝕜' H H G).bilinearRestrictScalars 𝕜 𝕜 (f x).inverse).comp
        ((((ContinuousLinearMap.compL 𝕜' H G H).bilinearRestrictScalars 𝕜 𝕜).flip
          (f x).inverse).comp f'))) x :=
  hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_univ.2 hf).clm_inverse uniqueDiffWithinAt_univ hx
    hinvx.differentiableWithinAt)

/-- The derivative within a set with unique derivatives of an inverse family of continuous linear
maps along a direction `v`, where the family is invertible at the base point and the inverse family
is differentiable within the set there: `∂ᵥ(f⁻¹) = -f⁻¹ (∂ᵥ f) f⁻¹`. No completeness is needed. -/
theorem DifferentiableWithinAt.fderivWithin_clm_inverse (hf : DifferentiableWithinAt 𝕜 f s x)
    (hs : UniqueDiffWithinAt 𝕜 s x) (hx : (f x).IsInvertible)
    (hinvx : DifferentiableWithinAt 𝕜 (fun y => (f y).inverse) s x) (v : E) :
    fderivWithin 𝕜 (fun y => (f y).inverse) s x v =
      -((f x).inverse.comp ((fderivWithin 𝕜 f s x v).comp (f x).inverse)) := by
  simp [((hf.hasFDerivWithinAt.clm_inverse hs hx hinvx).fderivWithin hs)]

/-- The inverse of a differentiable family of continuous linear maps between Banach spaces is
differentiable at an invertible base point. -/
theorem DifferentiableAt.clm_inverse_of_completeSpace [CompleteSpace G]
    (hf : DifferentiableAt 𝕜 f x) (hx : (f x).IsInvertible) :
    DifferentiableAt 𝕜 (fun y => (f y).inverse) x :=
  ((hx.contDiffAt_map_inverse (𝕜 := 𝕜') (n := 1)).differentiableAt one_ne_zero).restrictScalars 𝕜
    |>.comp x hf

/-- The derivative of the inverse of a differentiable family of continuous linear maps between
Banach spaces at an invertible base point: `D(f⁻¹)(v) = -f⁻¹ (f' v) f⁻¹`. -/
theorem HasFDerivAt.clm_inverse_of_completeSpace [CompleteSpace G] {f' : E →L[𝕜] G →L[𝕜'] H}
    (hf : HasFDerivAt f f' x) (hx : (f x).IsInvertible) :
    HasFDerivAt (fun y => (f y).inverse)
      (-(((ContinuousLinearMap.compL 𝕜' H H G).bilinearRestrictScalars 𝕜 𝕜 (f x).inverse).comp
        ((((ContinuousLinearMap.compL 𝕜' H G H).bilinearRestrictScalars 𝕜 𝕜).flip
          (f x).inverse).comp f'))) x :=
  hf.clm_inverse hx (hf.differentiableAt.clm_inverse_of_completeSpace hx)

/-- The derivative of the inverse of a family of continuous linear maps between Banach spaces at
an invertible base point, along a direction `v`: `∂ᵥ(f⁻¹) = -f⁻¹ (∂ᵥ f) f⁻¹`. -/
theorem DifferentiableAt.fderiv_clm_inverse [CompleteSpace G] (hf : DifferentiableAt 𝕜 f x)
    (hx : (f x).IsInvertible) (v : E) :
    fderiv 𝕜 (fun y => (f y).inverse) x v =
      -((f x).inverse.comp ((fderiv 𝕜 f x v).comp (f x).inverse)) := by
  simp [(hf.hasFDerivAt.clm_inverse_of_completeSpace hx).fderiv]

/-- The derivative of the pointwise inverse of a differentiable family `f` of continuous linear maps
is `d(f⁻¹) = -f⁻¹ (df) f⁻¹` at a point where `f` is invertible, so its norm there is at most
`‖f⁻¹‖ ‖df‖ ‖f⁻¹‖`. -/
theorem DifferentiableAt.norm_fderiv_clm_inverse_le [CompleteSpace G]
    (hf : DifferentiableAt 𝕜 f x) (hx : (f x).IsInvertible) :
    ‖fderiv 𝕜 (fun y ↦ (f y).inverse) x‖ ≤
      ‖(f x).inverse‖ * ‖fderiv 𝕜 f x‖ * ‖(f x).inverse‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [hf.fderiv_clm_inverse hx v, norm_neg]
  calc ‖(f x).inverse.comp ((fderiv 𝕜 f x v).comp (f x).inverse)‖
      ≤ ‖(f x).inverse‖ * (‖fderiv 𝕜 f x v‖ * ‖(f x).inverse‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖(f x).inverse‖ * (‖fderiv 𝕜 f x‖ * ‖v‖ * ‖(f x).inverse‖) := by
        gcongr
        exact (fderiv 𝕜 f x).le_opNorm v
    _ = ‖(f x).inverse‖ * ‖fderiv 𝕜 f x‖ * ‖(f x).inverse‖ * ‖v‖ := by ring

/-- The derivative of a pointwise two-sided inverse `g` of a family `f` of continuous linear maps
is `dg = -g (df) g`, so it is bounded by `D B' D` at a point where `‖g‖ ≤ D` and `‖df‖ ≤ B'`. -/
theorem TauCeti.norm_fderiv_le_of_comp_eq_id {g : E → H →L[𝕜'] G} {D B' : ℝ}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) (hgB : ‖g x‖ ≤ D)
    (hf'B : ‖fderiv 𝕜 f x‖ ≤ B') (hgf : ∀ y, (g y).comp (f y) = ContinuousLinearMap.id 𝕜' G)
    (hfg : ∀ y, (f y).comp (g y) = ContinuousLinearMap.id 𝕜' H) :
    ‖fderiv 𝕜 g x‖ ≤ D * B' * D := by
  have hD : 0 ≤ D := (norm_nonneg _).trans hgB
  have hB' : 0 ≤ B' := (norm_nonneg (fderiv 𝕜 f x)).trans hf'B
  obtain rfl : g = fun y ↦ (f y).inverse :=
    funext fun y ↦ (ContinuousLinearMap.inverse_eq (hfg y) (hgf y)).symm
  have hd := (hf.hasFDerivAt.clm_inverse
    (ContinuousLinearMap.IsInvertible.of_inverse (hfg x) (hgf x)) hg).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_
  simp only [hd, neg_apply, ContinuousLinearMap.comp_apply, norm_neg]
  calc ‖(f x).inverse.comp ((fderiv 𝕜 f x e).comp (f x).inverse)‖
      ≤ D * ((B' * ‖e‖) * D) := by
        refine ((f x).inverse.opNorm_comp_le _).trans (mul_le_mul hgB ?_ (by positivity) hD)
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ?_ hgB (norm_nonneg _) (by positivity))
        exact ((fderiv 𝕜 f x).le_opNorm e).trans (by gcongr)
    _ = D * B' * D * ‖e‖ := by ring

/-- A pointwise two-sided inverse `g` of a `C^n` family `f` of continuous linear maps between
Banach spaces is `C^n` on every set on which it inverts `f`. -/
theorem TauCeti.contDiffOn_of_comp_eq_id [CompleteSpace G] {g : E → H →L[𝕜'] G}
    (hf : ContDiffOn 𝕜 n f s) (hgf : ∀ y ∈ s, (g y).comp (f y) = ContinuousLinearMap.id 𝕜' G)
    (hfg : ∀ y ∈ s, (f y).comp (g y) = ContinuousLinearMap.id 𝕜' H) : ContDiffOn 𝕜 n g s :=
  (hf.clm_inverse fun y hy ↦ .of_inverse (hfg y hy) (hgf y hy)).congr
    fun y hy ↦ (ContinuousLinearMap.inverse_eq (hfg y hy) (hgf y hy)).symm

end ScalarTower

variable {t₀ : 𝕜} {A : 𝕜 → E →L[𝕜] F} {A' : E →L[𝕜] F} {w : 𝕜 → F} {w' : F}

/-- A vector curve is differentiable if its image under a differentiable operator family is
differentiable and the operator at the evaluation point is invertible. -/
theorem DifferentiableAt.of_clm_apply_of_isInvertible [CompleteSpace E] {u : 𝕜 → E}
    (hA : DifferentiableAt 𝕜 A t₀) (hAu : DifferentiableAt 𝕜 (fun s ↦ A s (u s)) t₀)
    (hInv : (A t₀).IsInvertible) : DifferentiableAt 𝕜 u t₀ := by
  have hInverse := hA.clm_inverse_of_completeSpace hInv
  exact (hInverse.clm_apply hAu).congr_of_eventuallyEq
    ((hInv.eventually_of_tendsto_inverse hInverse.continuousAt).mono fun s hs ↦
      (hs.inverse_apply_self (u s)).symm)

/-- The derivative of an inverse family of continuous linear maps, assuming the family is
invertible at the base point and the inverse family is differentiable there. -/
theorem HasDerivAt.clm_inverse (hA : HasDerivAt A A' t₀)
    (hA0Inv : (A t₀).IsInvertible)
    (hInvDiff : DifferentiableAt 𝕜 (fun t => (A t).inverse) t₀) :
    HasDerivAt (fun t => (A t).inverse)
      (-((A t₀).inverse.comp (A'.comp (A t₀).inverse))) t₀ := by
  simpa using (hA.hasFDerivAt.clm_inverse hA0Inv hInvDiff).hasDerivAt

/-- The derivative of an inverse family of continuous linear maps acting on a differentiable
vector curve, assuming the family is invertible at the base point and the inverse family is
differentiable there. -/
theorem HasDerivAt.clm_inverse_apply (hA : HasDerivAt A A' t₀)
    (hA0Inv : (A t₀).IsInvertible)
    (hInvDiff : DifferentiableAt 𝕜 (fun t => (A t).inverse) t₀)
    (hw : HasDerivAt w w' t₀) :
    HasDerivAt (fun t => (A t).inverse (w t))
      ((A t₀).inverse w' - (A t₀).inverse (A' ((A t₀).inverse (w t₀)))) t₀ := by
  simpa only [neg_apply, ContinuousLinearMap.comp_apply, sub_eq_neg_add] using
    (hA.clm_inverse hA0Inv hInvDiff).clm_apply hw

/-- The derivative of an inverse family of continuous linear maps between Banach spaces. -/
theorem HasDerivAt.clm_inverse_of_completeSpace [CompleteSpace E]
    (hA : HasDerivAt A A' t₀) (hA0Inv : (A t₀).IsInvertible) :
    HasDerivAt (fun t => (A t).inverse)
      (-((A t₀).inverse.comp (A'.comp (A t₀).inverse))) t₀ := by
  simpa using (hA.hasFDerivAt.clm_inverse_of_completeSpace hA0Inv).hasDerivAt

/-- The derivative of a pointwise two-sided inverse `g` of a family `A` of continuous linear maps
between Banach spaces, where `g` inverts `A` near `t₀`: `g' = -g A' g`. -/
theorem TauCeti.hasDerivAt_of_comp_eq_id [CompleteSpace E] {g : 𝕜 → F →L[𝕜] E}
    (hA : HasDerivAt A A' t₀)
    (hgA : ∀ᶠ t in 𝓝 t₀, (g t).comp (A t) = ContinuousLinearMap.id 𝕜 E)
    (hAg : ∀ᶠ t in 𝓝 t₀, (A t).comp (g t) = ContinuousLinearMap.id 𝕜 F) :
    HasDerivAt g (-((g t₀).comp (A'.comp (g t₀)))) t₀ := by
  have hg : (fun t ↦ (A t).inverse) =ᶠ[𝓝 t₀] g := by
    filter_upwards [hgA, hAg] with t h₁ h₂
    exact ContinuousLinearMap.inverse_eq h₂ h₁
  rw [← hg.eq_of_nhds]
  exact (hA.clm_inverse_of_completeSpace
    (.of_inverse hAg.self_of_nhds hgA.self_of_nhds)).congr_of_eventuallyEq hg.symm

/-- The derivative of an inverse family of continuous linear maps between Banach spaces, acting
on a differentiable vector curve. -/
theorem HasDerivAt.clm_inverse_apply_of_completeSpace [CompleteSpace E]
    (hA : HasDerivAt A A' t₀) (hA0Inv : (A t₀).IsInvertible) (hw : HasDerivAt w w' t₀) :
    HasDerivAt (fun t => (A t).inverse (w t))
      ((A t₀).inverse w' - (A t₀).inverse (A' ((A t₀).inverse (w t₀)))) t₀ := by
  exact hA.clm_inverse_apply hA0Inv
    (DifferentiableAt.clm_inverse_of_completeSpace hA.differentiableAt hA0Inv) hw

section RingInverse

variable {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : WithTop ℕ∞}

/-- The ring inverse of a `C^n` family is `C^n` at a point where the family takes a unit value. -/
theorem ContDiffAt.inverse {f : X → R} {x : X} (hf : ContDiffAt 𝕜 n f x)
    (hfx : IsUnit (f x)) : ContDiffAt 𝕜 n (fun y => Ring.inverse (f y)) x := by
  obtain ⟨u, hu⟩ := hfx
  have hi := contDiffAt_ringInverse (n := n) 𝕜 u
  rw [hu] at hi
  exact hi.comp x hf

/-- The ring inverse of a `C^n` family of units is `C^n`. -/
theorem ContDiff.inverse {f : X → R} (hf : ContDiff 𝕜 n f) (hfu : ∀ x, IsUnit (f x)) :
    ContDiff 𝕜 n (fun y => Ring.inverse (f y)) :=
  contDiff_iff_contDiffAt.2 fun x => hf.contDiffAt.inverse (hfu x)

/-- The ring inverse is `C^n` on a set where the family is `C^n` and takes unit values. -/
theorem ContDiffOn.inverse {f : X → R} {s : Set X} (hf : ContDiffOn 𝕜 n f s)
    (hfu : ∀ x ∈ s, IsUnit (f x)) : ContDiffOn 𝕜 n (fun x ↦ Ring.inverse (f x)) s := by
  intro x hx
  have hinv : ContDiffAt 𝕜 n Ring.inverse (f x) :=
    (hfu x hx).unit_spec ▸ contDiffAt_ringInverse 𝕜 (hfu x hx).unit
  exact hinv.comp_contDiffWithinAt x (hf x hx)

/-- All derivatives of the ring inverse of an affine pencil at a unit value, with the
noncommutative product order preserved. No invertibility away from the evaluation point is
required. -/
theorem TauCeti.iteratedDeriv_ringInverse_add_smul (a b : R) (k : ℕ) {t : 𝕜}
    (ht : IsUnit (a + t • b)) :
    iteratedDeriv k (fun s : 𝕜 ↦ Ring.inverse (a + s • b)) t =
      ((-1 : 𝕜) ^ k * (Nat.factorial k : 𝕜)) •
        (Ring.inverse (a + t • b) * (b * Ring.inverse (a + t • b)) ^ k) := by
  have hR (t : 𝕜) (ht : IsUnit (a + t • b)) :
      HasDerivAt (fun s : 𝕜 ↦ Ring.inverse (a + s • b))
      (-(Ring.inverse (a + t • b) * b * Ring.inverse (a + t • b))) t := by
    obtain ⟨u, hu⟩ := ht
    have hd : HasDerivAt (fun s : 𝕜 ↦ a + s • b) b t := by
      simpa only [one_smul, id_eq] using! ((hasDerivAt_id t).smul_const b).const_add a
    simpa only [Function.comp_def, ← hu, Ring.inverse_unit,
      neg_apply, ContinuousLinearMap.mulLeftRight_apply] using!
      (hasFDerivAt_ringInverse (𝕜 := 𝕜) u).comp_hasDerivAt_of_eq t hd hu
  have hword (t : 𝕜) (ht : IsUnit (a + t • b)) (j : ℕ) : HasDerivAt
      (fun s : 𝕜 ↦ Ring.inverse (a + s • b) * (b * Ring.inverse (a + s • b)) ^ j)
      (-((j + 1 : ℕ) : 𝕜) •
        (Ring.inverse (a + t • b) * (b * Ring.inverse (a + t • b)) ^ (j + 1))) t := by
    have hR := hR t ht
    induction j with
    | zero => simpa [pow_one, mul_assoc] using hR
    | succ j ih =>
      have hd := ih.fun_mul (hR.const_mul b)
      simp only [pow_succ, ← mul_assoc] at hd ⊢
      refine hd.congr_deriv ?_
      simp only [smul_mul_assoc, mul_neg, mul_assoc, Nat.cast_add, Nat.cast_one,
        neg_add, add_smul, neg_one_smul, add_mul, neg_mul]
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hu : ∀ᶠ s in 𝓝 t, IsUnit (a + s • b) :=
      (Units.isOpen.preimage (by fun_prop : Continuous (fun s : 𝕜 ↦ a + s • b))).mem_nhds ht
    have heq : iteratedDeriv k (fun s : 𝕜 ↦ Ring.inverse (a + s • b)) =ᶠ[𝓝 t]
        fun s ↦ ((-1 : 𝕜) ^ k * (Nat.factorial k : 𝕜)) •
          (Ring.inverse (a + s • b) * (b * Ring.inverse (a + s • b)) ^ k) :=
      hu.mono fun s hs ↦ ih hs
    rw [iteratedDeriv_succ, heq.deriv_eq,
      ((hword t ht k).fun_const_smul ((-1 : 𝕜) ^ k * (Nat.factorial k : 𝕜))).deriv, smul_smul]
    congr 1
    simp only [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- `∂_r^j (1 - r P)⁻¹ = j! P ^ j ((1 - r P)⁻¹) ^ (j + 1)` where `1 - r P` is a unit: the
commutative form of `TauCeti.iteratedDeriv_ringInverse_add_smul`, as `P` commutes with
`(1 - r P)⁻¹`. -/
theorem TauCeti.iteratedDeriv_ringInverse_one_sub_smul (P : R) (j : ℕ) {r : 𝕜}
    (hr : IsUnit (1 - r • P)) :
    iteratedDeriv j (fun s : 𝕜 => Ring.inverse (1 - s • P)) r =
      (Nat.factorial j : 𝕜) • (P ^ j * Ring.inverse (1 - r • P) ^ (j + 1)) := by
  have h1 (s : 𝕜) : 1 - s • P = 1 + s • -P := by rw [smul_neg, sub_eq_add_neg]
  have hc := ((Commute.one_right P).sub_right ((Commute.refl P).smul_right r)).ringInverse_right
  simp only [h1] at hr hc ⊢
  have hI : Ring.inverse (1 + r • -P) * (P * Ring.inverse (1 + r • -P)) ^ j =
      P ^ j * Ring.inverse (1 + r • -P) ^ (j + 1) := by
    rw [hc.mul_pow, ← mul_assoc, ← (hc.pow_left j).eq, mul_assoc, ← pow_succ']
  rw [iteratedDeriv_ringInverse_add_smul 1 (-P) j hr, neg_mul, ← hI]
  rcases Nat.even_or_odd j with h | h <;> simp [h.neg_one_pow, h.neg_pow]

/-- `∂_r^(j + 1) (r (1 - r P)⁻¹) = (j + 1)! P ^ j ((1 - r P)⁻¹) ^ (j + 2)` where `1 - r P` is a
unit. By Leibniz's rule it is `r ∂_r^(j + 1) (1 - r P)⁻¹ + (j + 1) ∂_r^j (1 - r P)⁻¹`, and
`1 + r P (1 - r P)⁻¹ = (1 - r P)⁻¹`; for `j = 0` the derivative is `((1 - r P)⁻¹) ^ 2`. -/
theorem TauCeti.iteratedDeriv_succ_smul_ringInverse_one_sub_smul (P : R) (j : ℕ) {r : 𝕜}
    (hr : IsUnit (1 - r • P)) :
    iteratedDeriv (j + 1) (fun s : 𝕜 => s • Ring.inverse (1 - s • P)) r =
      (Nat.factorial (j + 1) : 𝕜) • (P ^ j * Ring.inverse (1 - r • P) ^ (j + 2)) := by
  set I := Ring.inverse (1 - r • P)
  have hI : ContDiffAt 𝕜 (j + 1) (fun s : 𝕜 => Ring.inverse (1 - s • P)) r :=
    ContDiffAt.inverse (by fun_prop) hr
  have hid (i : ℕ) : iteratedDeriv i (fun s : 𝕜 => s • (1 : R)) r =
      iteratedDeriv i (fun s : 𝕜 => s) r • (1 : R) :=
    iteratedDeriv_smul_const (f := fun s : 𝕜 => s) (by fun_prop) 1
  -- Leibniz's rule for `r • (1 - r P)⁻¹ = (r • 1) (1 - r P)⁻¹`: only two terms survive.
  have hsum : iteratedDeriv (j + 1) (fun s : 𝕜 => s • Ring.inverse (1 - s • P)) r =
      (Nat.factorial j : 𝕜) • (((j : R) + 1) * (P ^ j * I ^ (j + 1))) +
        (Nat.factorial (j + 1) : 𝕜) • r • (P ^ (j + 1) * I ^ (j + 1 + 1)) := by
    have hmul : (fun s : 𝕜 => s • Ring.inverse (1 - s • P)) =
        fun s => (s • (1 : R)) * Ring.inverse (1 - s • P) := by
      funext s
      rw [smul_one_mul]
    rw [hmul, iteratedDeriv_fun_mul (by fun_prop) hI, Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp [hid, iteratedDeriv_fun_id, iteratedDeriv_ringInverse_one_sub_smul P _ hr, I]
  have hcomm : Commute P I :=
    ((Commute.one_right P).sub_right ((Commute.refl P).smul_right r)).ringInverse_right
  have hI1 : I = 1 + r • (P * I) := by
    have h := Ring.mul_inverse_cancel _ hr
    rw [sub_mul, one_mul, smul_mul_assoc] at h
    rw [← h, sub_add_cancel]
  have hPI : P ^ j * I ^ (j + 1) * (P * I) = P ^ (j + 1) * I ^ (j + 2) := by
    calc P ^ j * I ^ (j + 1) * (P * I) = P ^ j * (I ^ (j + 1) * P) * I := by
          simp only [mul_assoc]
      _ = P ^ j * P * (I ^ (j + 1) * I) := by
          rw [← (hcomm.pow_right _).eq]
          simp only [mul_assoc]
      _ = P ^ (j + 1) * I ^ (j + 2) := by rw [← pow_succ, ← pow_succ]
  -- since `(1 - r P)⁻¹ = 1 + r P (1 - r P)⁻¹`
  have key : P ^ j * I ^ (j + 2) = P ^ j * I ^ (j + 1) + r • (P ^ (j + 1) * I ^ (j + 2)) := by
    calc P ^ j * I ^ (j + 2) = P ^ j * I ^ (j + 1) * (1 + r • (P * I)) := by
          rw [← hI1, pow_succ I (j + 1), mul_assoc]
      _ = _ := by rw [mul_add, mul_one, mul_smul_comm, hPI]
  have hcast : ((j : R) + 1) * (P ^ j * I ^ (j + 1)) = ((j : 𝕜) + 1) • (P ^ j * I ^ (j + 1)) := by
    rw [Algebra.smul_def]
    simp
  rw [hsum, hcast, key, Nat.factorial_succ]
  push_cast
  module

end RingInverse
