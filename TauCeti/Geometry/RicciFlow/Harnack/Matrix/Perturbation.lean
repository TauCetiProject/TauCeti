/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.TwoFormIdentity
public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Reaction
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Perturbation
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Data.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Order.Ring.Abs

/-!
# Perturbations of Hamilton's matrix Harnack reaction

Perturbing curvature and the vector block by multiples of their identities changes
the native Hamilton reaction by explicit quadratic errors. This
provides a lower bound when the perturbed block is positive semidefinite and the
original curvature satisfies first Bianchi.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, Lemma 15.24.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open scoped BigOperators
open TauCeti.FourTensor

namespace TauCeti.RicciFlow.Harnack

variable {I : Type*} [DecidableEq I]

variable [Fintype I]

/-- Replacing the curvature and two-tensor in the `RM` reaction gives an
error linear in the two perturbation parameters. -/
private lemma abs_curvature_twoTensor_add_identity_sub_le
    (R : I → I → I → I → ℝ) (M : I → I → ℝ) (W : I → ℝ)
    (α ψ KR KM : ℝ) (hα : 0 ≤ α) (hψ : 0 ≤ ψ) (hψone : ψ ≤ 1)
    (hR : ∀ a b c d, |R a b c d| ≤ KR) (hM : ∀ a b, |M a b| ≤ KM) :
    |(∑ a, ∑ c, ∑ b, ∑ d,
        (R a c b d + ψ * twoFormIdentity a c b d) *
          (M c d + α * (if c = d then 1 else 0)) * W a * W b) -
      (∑ a, ∑ c, ∑ b, ∑ d, R a c b d * M c d * W a * W b)| ≤
      (Fintype.card I : ℝ) ^ 3 * ((KR + 1) * α + KM * ψ) * ∑ a, (W a) ^ 2 := by
  let C := (KR + 1) * α + KM * ψ
  let E := fun a c b d ↦ (R a c b d + ψ * twoFormIdentity a c b d) *
    (M c d + α * (if c = d then 1 else 0)) - R a c b d * M c d
  have hentry (a c b d : I) : |E a c b d| ≤ C := by
    have hd : |(if c = d then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have h := abs_add_mul_add_sub_mul_le_of_abs_le (hR a c b d) (hM c d)
      (abs_mul_le_of_abs_le_one (abs_twoFormIdentity_le_one a c b d) (abs_of_nonneg hψ).le)
      (abs_mul_le_of_abs_le_one hd (abs_of_nonneg hα).le)
    rw [mul_comm (twoFormIdentity a c b d) ψ, mul_comm (if c = d then (1 : ℝ) else 0) α] at h
    dsimp only [C, E]
    linarith only [h, mul_le_mul_of_nonneg_right hψone hα]
  have h := Finset.univ.abs_sum_sum_mul_mul_le_card_mul_sum_sq
    (fun (x y : I × I) ↦ E x.1 x.2 y.1 y.2) (fun x ↦ W x.1) (C := C)
    (fun x _ y _ ↦ hentry x.1 x.2 y.1 y.2)
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h
  calc
    _ = |∑ a, ∑ c, ∑ b, ∑ d,
      ((R a c b d + ψ * twoFormIdentity a c b d) *
        (M c d + α * (if c = d then 1 else 0)) - R a c b d * M c d) * W a * W b| := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ ≤ C * ((Fintype.card I : ℝ) * Fintype.card I) *
        ((Fintype.card I : ℝ) * ∑ a, (W a) ^ 2) := h
    _ = _ := by
      dsimp only [C]
      ring

/-- Putting the coefficient bound into the last squared factor gives the mixed reaction bound. -/
private lemma abs_mul_mul_mul_mul_le_half_mul_add_sq_of_abs_le
    (i p u w s K : ℝ) (hs : 0 ≤ s) (hi : |i| ≤ 1) (hp : |p| ≤ K) :
    |s * i * p * u * w| ≤ s / 2 * (u ^ 2 + K ^ 2 * w ^ 2) := by
  have h := abs_mul_mul_le_half_mul_add_sq_of_abs_le u (p * w) hi
  have hp₂ : p ^ 2 ≤ K ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hp)).2 hp
  have hpw := mul_le_mul_of_nonneg_right hp₂ (sq_nonneg w)
  rw [mul_pow] at h
  have hbound : |i * u * (p * w)| ≤ (u ^ 2 + K ^ 2 * w ^ 2) / 2 := by
    linarith only [h, hpw]
  calc
    _ = s * |i * u * (p * w)| := by
      simp only [abs_mul, abs_of_nonneg hs]
      ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hbound hs]

/-- The mixed reaction replacement is controlled by Young's inequality with
the three-tensor bound placed entirely in the vector coefficient. -/
private lemma abs_curvature_threeTensor_add_identity_sub_le
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (U : I → I → ℝ) (W : I → ℝ) (ψ K : ℝ)
    (hψ : 0 ≤ ψ) (hP : ∀ a b c, |P a b c| ≤ K) :
    |(∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        ((R a d b e + ψ * twoFormIdentity a d b e) * P d e c +
         (R a d c e + ψ * twoFormIdentity a d c e) * P d b e +
         (R b d c e + ψ * twoFormIdentity b d c e) * P a d e) * U a b * W c) -
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e) * U a b * W c)| ≤
      3 / 2 * (Fintype.card I : ℝ) ^ 3 * ψ * (∑ a, ∑ b, (U a b) ^ 2) +
      3 / 2 * (Fintype.card I : ℝ) ^ 4 * ψ * K ^ 2 * ∑ a, (W a) ^ 2 := by
  let E := fun a b c d e ↦
    (R a d b e + ψ * twoFormIdentity a d b e) * P d e c +
    (R a d c e + ψ * twoFormIdentity a d c e) * P d b e +
    (R b d c e + ψ * twoFormIdentity b d c e) * P a d e -
    (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e)
  have he (a b c d e : I) :
      |E a b c d e * U a b * W c| ≤ 3 * ψ / 2 * ((U a b) ^ 2 + K ^ 2 * (W c) ^ 2) := by
    have h₁ := abs_mul_mul_mul_mul_le_half_mul_add_sq_of_abs_le _ _ (U a b) (W c) ψ K hψ
      (abs_twoFormIdentity_le_one a d b e) (hP d e c)
    have h₂ := abs_mul_mul_mul_mul_le_half_mul_add_sq_of_abs_le _ _ (U a b) (W c) ψ K hψ
      (abs_twoFormIdentity_le_one a d c e) (hP d b e)
    have h₃ := abs_mul_mul_mul_mul_le_half_mul_add_sq_of_abs_le _ _ (U a b) (W c) ψ K hψ
      (abs_twoFormIdentity_le_one b d c e) (hP a d e)
    have hEq : E a b c d e * U a b * W c =
      ψ * twoFormIdentity a d b e * P d e c * U a b * W c +
      ψ * twoFormIdentity a d c e * P d b e * U a b * W c +
      ψ * twoFormIdentity b d c e * P a d e * U a b * W c := by dsimp [E]; ring
    rw [hEq]
    exact (abs_add_le _ _).trans (by
      have hh := abs_add_le
        (ψ * twoFormIdentity a d b e * P d e c * U a b * W c)
        (ψ * twoFormIdentity a d c e * P d b e * U a b * W c)
      linarith only [hh, h₁, h₂, h₃])
  calc
    _ = |∑ a, ∑ b, ∑ c, ∑ d, ∑ e, E a b c d e * U a b * W c| := by
      simp only [E, sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, ∑ e : I,
        3 * ψ / 2 * ((U a b) ^ 2 + K ^ 2 * (W c) ^ 2) := by
          refine Finset.abs_sum_le_sum_of_abs_le fun a _ ↦
            Finset.abs_sum_le_sum_of_abs_le fun b _ ↦
              Finset.abs_sum_le_sum_of_abs_le fun c _ ↦
                Finset.abs_sum_le_sum_of_abs_le fun d _ ↦
                  Finset.abs_sum_le_sum_of_abs_le fun e _ ↦ he a b c d e
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-- The error in the Hamilton reaction from replacing `R` by `R + ψ * twoFormIdentity`
and `M` by `M + α * δ`, where `δ` is the Kronecker delta. It is controlled by the entrywise
bounds `KR`, `KP`, `KM` when `0 ≤ α` and `0 ≤ ψ ≤ 1`. Neither block has to be positive
semidefinite. -/
lemma abs_hamiltonReaction_add_identity_sub_le
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (α ψ KR KP KM : ℝ) (hα : 0 ≤ α) (hψ : 0 ≤ ψ) (hψone : ψ ≤ 1)
    (hR : ∀ a b c d, |R a b c d| ≤ KR)
    (hP : ∀ a b c, |P a b c| ≤ KP) (hM : ∀ a b, |M a b| ≤ KM) :
    |hamiltonReaction
        (fun a b c d ↦ R a b c d + ψ * twoFormIdentity a b c d) P
        (fun a b ↦ M a b + α * (if a = b then 1 else 0)) U W -
      hamiltonReaction R P M U W| ≤
      2 * (Fintype.card I : ℝ) ^ 3 * (KR + 1) * α * (∑ a, (W a) ^ 2) +
      (2 * (Fintype.card I : ℝ) ^ 3 * KM + 6 * (Fintype.card I : ℝ) ^ 4 * KP ^ 2) *
        ψ * (∑ a, (W a) ^ 2) +
      (6 * (Fintype.card I : ℝ) ^ 3 + 5 * (Fintype.card I : ℝ) ^ 4 * (2 * KR + 1)) *
        ψ * (∑ a, ∑ b, (U a b) ^ 2) := by
  have h₁ := abs_le.mp (abs_curvature_twoTensor_add_identity_sub_le R M W α ψ KR KM
    hα hψ hψone hR hM)
  have h₂ := abs_le.mp (abs_curvature_threeTensor_add_identity_sub_le R P U W ψ KP hψ hP)
  have h₃ := abs_le.mp (abs_sum_reactionComponentOfArray_mul_mul_add_twoFormIdentity_sub_le
    R U ψ KR hψ hψone hR)
  rw [hamiltonReaction_def, hamiltonReaction_def]
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

/-- Positivity of the perturbed Hamilton block bounds the original reaction
from below by the explicit perturbation errors. -/
lemma neg_le_hamiltonReaction_of_add_identity_posSemidef
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (α ψ KR KP KM : ℝ) (hα : 0 ≤ α) (hψ : 0 ≤ ψ) (hψone : ψ ≤ 1)
    (hR : ∀ a b c d, |R a b c d| ≤ KR)
    (hPb : ∀ a b c, |P a b c| ≤ KP) (hM : ∀ a b, |M a b| ≤ KM)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hQ : (hamiltonBlock (fun a b c d ↦ R a b c d + ψ * twoFormIdentity a b c d) P
      (fun a b ↦ M a b + α * (if a = b then 1 else 0))).PosSemidef) :
    -(2 * (Fintype.card I : ℝ) ^ 3 * (KR + 1) * α * (∑ a, (W a) ^ 2) +
      (2 * (Fintype.card I : ℝ) ^ 3 * KM + 6 * (Fintype.card I : ℝ) ^ 4 * KP ^ 2) *
        ψ * (∑ a, (W a) ^ 2) +
      (6 * (Fintype.card I : ℝ) ^ 3 + 5 * (Fintype.card I : ℝ) ^ 4 * (2 * KR + 1)) *
        ψ * (∑ a, ∑ b, (U a b) ^ 2)) ≤ hamiltonReaction R P M U W := by
  have hnonneg : 0 ≤ hamiltonReaction
      (fun a b c d ↦ R a b c d + ψ * twoFormIdentity a b c d) P
      (fun a b ↦ M a b + α * (if a = b then 1 else 0)) U W := by
    apply hamiltonReaction_nonneg_of_posSemidef _ _ _ _ _ _ hQ
    intro a b c d
    have h₁ := hbianchi a b c d
    have h₂ := twoFormIdentity_cyclic_eq_zero a b c d
    have h₃ := congrArg (fun z : ℝ ↦ ψ * z) h₂
    linear_combination h₁ + h₃
  have he := abs_le.mp (abs_hamiltonReaction_add_identity_sub_le
    R P M U W α ψ KR KP KM hα hψ hψone hR hPb hM)
  linarith only [hnonneg, he.2]

/-- Adding the ordered-pair identity and the vector identity to Hamilton's matrix
adds exactly their squared-norm penalties on a skew test. -/
theorem hamiltonBlockQuadratic_add_identity
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) (α ψ : ℝ)
    (hU : ∀ a b, U a b = -U b a) :
    hamiltonBlockQuadratic (fun a b c d ↦ R a b c d + ψ * twoFormIdentity a b c d) P
        (fun a b ↦ M a b + α * (if a = b then 1 else 0)) U W =
      hamiltonBlockQuadratic R P M U W + α * (∑ a, W a ^ 2) +
        ψ * (∑ a, ∑ b, U a b ^ 2) := by
  have hR : (∑ a, ∑ b, ∑ c, ∑ d,
      (R a b c d + ψ * twoFormIdentity a b c d) * U a b * U c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d) +
        ψ * (∑ a, ∑ b, U a b ^ 2) := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 1
    exact congrArg (fun z : ℝ ↦ ψ * z)
      (by simpa only [mul_assoc] using sum_twoFormIdentity_mul_mul_eq_sum_sq U hU)
  rw [hamiltonBlockQuadratic_def, hamiltonBlockQuadratic_def,
    Matrix.sum_sum_add_scalar_identity_mul_mul_eq M W α, hR]
  ring

/-- At a null direction of the positive semidefinite vector-shifted block, the contraction equals
the negative of its vector penalty. The curvature slot is arbitrary. -/
theorem hamiltonBlock_vector_contraction_eq_neg_of_vector_shift_quadratic_eq_zero
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) (α : ℝ)
    (hQ : (hamiltonBlock R P
      (fun a b ↦ M a b + α * (if a = b then 1 else 0))).PosSemidef)
    (hnull : hamiltonBlockQuadratic R P
      (fun a b ↦ M a b + α * (if a = b then 1 else 0)) U W = 0) :
    (∑ a, ∑ b, M a b * W a * W b) + (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) =
      -α * ∑ a, W a ^ 2 := by
  have hz := hamiltonBlock_vector_contraction_eq_zero_of_quadratic_eq_zero
    R P
    (fun a b ↦ M a b + α * (if a = b then 1 else 0)) U W hQ hnull
  rw [Matrix.sum_sum_add_scalar_identity_mul_mul_eq M W α] at hz
  linarith only [hz]

/-- At a null direction of the positive semidefinite perturbed block, the reaction minus
`4 * k` times the vector contraction is bounded below by `4 * k * α` times the squared
vector norm minus the perturbation error, for every real `k`. -/
theorem le_hamiltonReaction_sub_vector_contraction_of_add_identity_quadratic_eq_zero
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (α ψ KR KP KM k : ℝ) (hα : 0 ≤ α) (hψ : 0 ≤ ψ) (hψone : ψ ≤ 1)
    (hR : ∀ a b c d, |R a b c d| ≤ KR)
    (hP : ∀ a b c, |P a b c| ≤ KP) (hM : ∀ a b, |M a b| ≤ KM)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hQ : (hamiltonBlock (fun a b c d ↦ R a b c d + ψ * twoFormIdentity a b c d) P
      (fun a b ↦ M a b + α * (if a = b then 1 else 0))).PosSemidef)
    (hnull : hamiltonBlockQuadratic (fun a b c d ↦ R a b c d + ψ * twoFormIdentity a b c d) P
      (fun a b ↦ M a b + α * (if a = b then 1 else 0)) U W = 0) :
    -(2 * (Fintype.card I : ℝ) ^ 3 * (KR + 1) * α * (∑ a, W a ^ 2) +
      (2 * (Fintype.card I : ℝ) ^ 3 * KM + 6 * (Fintype.card I : ℝ) ^ 4 * KP ^ 2) *
        ψ * (∑ a, W a ^ 2) +
      (6 * (Fintype.card I : ℝ) ^ 3 + 5 * (Fintype.card I : ℝ) ^ 4 * (2 * KR + 1)) *
        ψ * (∑ a, ∑ b, U a b ^ 2)) + 4 * k * α * (∑ a, W a ^ 2) ≤
      hamiltonReaction R P M U W - 4 * k *
        ((∑ a, ∑ b, M a b * W a * W b) + (∑ a, ∑ b, ∑ c, P a b c * U a b * W c)) := by
  rw [hamiltonBlock_vector_contraction_eq_neg_of_vector_shift_quadratic_eq_zero
    (fun a b c d ↦ R a b c d + ψ * twoFormIdentity a b c d) P M U W α hQ hnull]
  have hr := neg_le_hamiltonReaction_of_add_identity_posSemidef R P M U W α ψ KR KP KM
    hα hψ hψone hR hP hM hbianchi hQ
  linarith only [hr]

end TauCeti.RicciFlow.Harnack
