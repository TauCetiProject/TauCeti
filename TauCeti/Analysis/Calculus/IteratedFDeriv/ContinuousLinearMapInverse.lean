/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Derivative bounds for inverse families of continuous linear maps

Let `H` be a family of maps linear over a normed extension of `ℝ`. If `H` is `C^k` at a point `x`
where `H x` is invertible, and the derivatives of
`H` of order at most `k`
are of size `s` and the inverse `(H x)⁻¹` is of size `1 / s`, then the derivatives of `y ↦ (H y)⁻¹`
of order at most `k` at `x` are of size `1 / s`, with a constant independent of `H`, `x` and `s`
(`TauCeti.exists_norm_iteratedFDeriv_clm_inverse_le`). The proof is an induction on `k` from
`∂ᵤ(H⁻¹) = -H⁻¹ (∂ᵤ H) H⁻¹` and the uniform Leibniz bound
`ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_forall_le`.

For the first derivative the same identity gives the explicit bound
`‖d(f⁻¹)‖ ≤ ‖f⁻¹‖ ‖df‖ ‖f⁻¹‖`, over any nontrivially normed field
(`DifferentiableAt.norm_fderiv_clm_inverse_le`).
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Topology

section FDeriv

variable {𝕜 𝕜' E G H : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace 𝕜' G] [IsScalarTower 𝕜 𝕜' G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [NormedSpace 𝕜' H] [IsScalarTower 𝕜 𝕜' H]

/-- The derivative of the pointwise inverse of a differentiable family `f` of continuous linear maps
is `d(f⁻¹) = -f⁻¹ (df) f⁻¹` at a point where `f` is invertible, so its norm there is at most
`‖f⁻¹‖ ‖df‖ ‖f⁻¹‖`. -/
theorem DifferentiableAt.norm_fderiv_clm_inverse_le [CompleteSpace G] {f : E → G →L[𝕜'] H} {x : E}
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

end FDeriv

namespace TauCeti

variable {𝕜 E V W : Type*}
  [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace ℝ W]
  [IsScalarTower ℝ 𝕜 W]

/-- The directional derivative of the inverse family satisfies the differentiated inverse
identity throughout a neighbourhood of the base point. -/
private theorem eventuallyEq_fderiv_clm_inverse_apply {H : E → V →L[𝕜] W} {x : E}
    (hH : ContDiffAt ℝ 1 H x) (hinv : (H x).IsInvertible) (u : E) :
    (fun y ↦ fderiv ℝ (fun z ↦ (H z).inverse) y u) =ᶠ[𝓝 x]
      fun y ↦ -((H y).inverse.comp ((fderiv ℝ H y u).comp (H y).inverse)) := by
  obtain ⟨U, hU, hHU⟩ := hH.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨D, hDU, hD, hxD⟩ := mem_nhds_iff.mp hU
  have hnear := hH.continuousAt.eventually
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hinv)
  filter_upwards [hD.mem_nhds hxD, hnear] with y hy hyinv
  exact ((hHU.mono hDU).contDiffAt (hD.mem_nhds hy)).differentiableAt one_ne_zero
    |>.fderiv_clm_inverse hyinv u

/-- The two compositions in the differentiated inverse identity cost one derivative
of the original family and two factors of the inverse family. -/
private theorem norm_iteratedFDeriv_inverse_derivative_le {H : E → V →L[𝕜] W} {x : E}
    {k : ℕ} (hH : ContDiffAt ℝ (k + 1) H x) (hinv : (H x).IsInvertible)
    {M N : ℝ} (hM : ∀ i ≤ k, ‖iteratedFDeriv ℝ (i + 1) H x‖ ≤ M)
    (hN : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun y ↦ (H y).inverse) x‖ ≤ N) (u : E) :
    ‖iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ (fun z ↦ (H z).inverse) y u) x‖ ≤
      2 ^ k * N * (2 ^ k * (‖u‖ * M) * N) := by
  let F := fun y ↦ (H y).inverse
  let D := fun y ↦ fderiv ℝ H y u
  let B₁ := (ContinuousLinearMap.compL 𝕜 W V W).bilinearRestrictScalars ℝ ℝ
  let B₂ := (ContinuousLinearMap.compL 𝕜 W W V).bilinearRestrictScalars ℝ ℝ
  have hB₁ := (ContinuousLinearMap.norm_bilinearRestrictScalars
    (𝕝 := ℝ) (𝕝' := ℝ) (ContinuousLinearMap.compL 𝕜 W V W)).le.trans
      (ContinuousLinearMap.norm_compL_le 𝕜 W V W)
  have hB₂ := (ContinuousLinearMap.norm_bilinearRestrictScalars
    (𝕝 := ℝ) (𝕝' := ℝ) (ContinuousLinearMap.compL 𝕜 W W V)).le.trans
      (ContinuousLinearMap.norm_compL_le 𝕜 W W V)
  have hk : (k : ℕ∞ω) ≤ (k : ℕ∞ω) + 1 := le_self_add
  have hF : ContDiffAt ℝ k F x := (hH.clm_inverse hinv).of_le hk
  have hD : ContDiffAt ℝ k D x := hH.fderiv_right_succ.clm_apply contDiffAt_const
  have hbD (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i D x‖ ≤ ‖u‖ * M := by
    have hi' : (i : ℕ∞ω) ≤ k := by exact_mod_cast hi
    refine (norm_iteratedFDeriv_clm_apply_const hH.fderiv_right_succ hi').trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hM i hi) (norm_nonneg u)
  have hcomp (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDeriv ℝ i (fun y ↦ (D y).comp (F y)) x‖ ≤
        2 ^ k * (‖u‖ * M) * N := by
    have hi' : (i : ℕ∞ω) ≤ k := by exact_mod_cast hi
    refine (B₁.norm_iteratedFDeriv_le_of_bilinear_of_forall_le (hD.of_le hi') (hF.of_le hi')
        (fun j hj ↦ hbD j (hj.trans hi)) (fun j hj ↦ hN j (hj.trans hi))).trans ?_
    have hM₀ := (norm_nonneg _).trans (hbD 0 (Nat.zero_le k))
    have hN₀ := (norm_nonneg _).trans (hN 0 (Nat.zero_le k))
    calc
      _ ≤ 1 * 2 ^ k * (‖u‖ * M) * N := by
        gcongr
        norm_num
      _ = _ := by rw [one_mul]
  have hDF := B₁.isBoundedBilinearMap.contDiff.contDiffAt.comp x (hD.prodMk hF)
  have h := B₂.norm_iteratedFDeriv_le_of_bilinear_of_forall_le hF hDF hN hcomp
  have heq := eventuallyEq_fderiv_clm_inverse_apply (hH.of_le (by exact le_add_self)) hinv u
  have hneg :
      iteratedFDeriv ℝ k (fun y ↦ -((F y).comp ((D y).comp (F y)))) x =
        -iteratedFDeriv ℝ k (fun y ↦ (F y).comp ((D y).comp (F y))) x :=
    iteratedFDeriv_neg_apply
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  -- Express the differentiated inverse identity using the local names for its factors.
  change ‖iteratedFDeriv ℝ k (fun y ↦ -((F y).comp ((D y).comp (F y)))) x‖ ≤ _
  rw [hneg, norm_neg]
  have hN₀ := (norm_nonneg _).trans (hN 0 (Nat.zero_le k))
  have hcomp₀ := (norm_nonneg _).trans (hcomp 0 (Nat.zero_le k))
  refine h.trans ?_
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB₂ (by positivity : (0 : ℝ) ≤ 2 ^ k)) hN₀) hcomp₀

/-- Bounds on the derivatives of an inverse family at one point, from bounds on the derivatives
of the family at that point and on its inverse there. The bounds are homogeneous in the scale `s`:
the derivatives of the family are of size `s` and its inverse of size `1 / s`. -/
theorem exists_norm_iteratedFDeriv_clm_inverse_le (k : ℕ) (A B : ℝ) :
    ∃ c, ∀ (H : E → V →L[𝕜] W) (x : E) (s : ℝ), 0 < s →
      ContDiffAt ℝ k H x → (H x).IsInvertible →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j H x‖ ≤ A * s) → ‖(H x).inverse‖ ≤ B / s →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => (H y).inverse) x‖ ≤ c / s := by
  induction k with
  | zero =>
    refine ⟨B, fun H x s _ _ _ _ hB j hj => ?_⟩
    obtain rfl := Nat.le_zero.1 hj
    simpa using hB
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    let C := (2 : ℝ) ^ k * c * (2 ^ k * A * c)
    refine ⟨max c C, ?_⟩
    intro H x s hs hH hinv hA hB j hj
    have hc' := hc H x s hs (hH.of_le (by exact_mod_cast k.le_succ)) hinv
      (fun i hi => hA i (hi.trans k.le_succ)) hB
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact (hc' j (Nat.lt_succ_iff.1 hj)).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hs.le)
    have hH' : ContDiffAt ℝ (k + 1) H x := by exact_mod_cast hH
    have hdir (u : E) :
        ‖iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ (fun z ↦ (H z).inverse) y u) x‖ ≤
          C / s * ‖u‖ := by
      refine (norm_iteratedFDeriv_inverse_derivative_le hH' hinv
        (fun i hi ↦ hA (i + 1) (Nat.succ_le_succ hi)) hc' u).trans_eq ?_
      dsimp only [C]
      field_simp
    have hc₀ : 0 ≤ c / s := (norm_nonneg _).trans (hc' 0 (Nat.zero_le _))
    have hA₀ : 0 ≤ A * s := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
    have hc'₀ : 0 ≤ c := by simpa [div_mul_cancel₀ _ hs.ne'] using mul_nonneg hc₀ hs.le
    have hA'₀ : 0 ≤ A := nonneg_of_mul_nonneg_left hA₀ hs
    have hK : 0 ≤ C / s := by dsimp only [C]; positivity
    refine (ContinuousMultilinearMap.opNorm_le_bound hK fun m => ?_).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hs.le)
    have heq := (hH'.clm_inverse hinv).iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc
      (m (Fin.last k)) (Fin.init m)
    rw [Fin.snoc_init_self] at heq
    rw [← heq, Fin.prod_univ_castSucc]
    calc ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ (fun z ↦ (H z).inverse) y (m (Fin.last k)))
            x (Fin.init m)‖
        ≤ ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ (fun z ↦ (H z).inverse) y (m (Fin.last k))) x‖ *
            ∏ i, ‖Fin.init m i‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ C / s * ‖m (Fin.last k)‖ * ∏ i, ‖Fin.init m i‖ := by
          gcongr
          exact hdir _
      _ = _ := by
          simp only [Fin.init]
          ring

end TauCeti
