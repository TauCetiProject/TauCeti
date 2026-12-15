/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Dual.Family
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Dual pairing for binary ℓᵖ products

The coordinate evaluation pairing embeds a binary ℓᵖ product of continuous duals
isometrically into the dual of the binary `ℓ^q` product, for conjugate exponents.
Both endpoints are included. This permits transposition of operators on iterated
binary mixed norms without choosing norming vectors.

The norm calculation uses Mathlib's `lp.dualPairing` and Tau Ceti's estimates for
coordinate restrictions of functionals on dependent sequence spaces.
-/

public section

noncomputable section

open WithLp
open scoped ENNReal NNReal

namespace lp

/-- The sequence norm on two coordinates agrees with the binary product norm. -/
theorem norm_finTwo {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (x : lp (fun _ : Fin 2 ↦ E) p) :
    ‖x‖ = ‖toLp p (x 0, x 1)‖ := by
  rcases p.dichotomy with rfl | hp
  · rw [lp.norm_eq_ciSup, WithLp.prod_norm_eq_sup]
    apply le_antisymm
    · exact ciSup_le fun i ↦ by fin_cases i <;> simp
    · exact max_le (le_ciSup (Set.finite_range (fun i : Fin 2 ↦ ‖x i‖)).bddAbove (0 : Fin 2))
        (le_ciSup (Set.finite_range (fun i : Fin 2 ↦ ‖x i‖)).bddAbove (1 : Fin 2))
  · simp [lp.norm_eq_tsum_rpow (zero_lt_one.trans_le hp),
      WithLp.prod_norm_eq_add (zero_lt_one.trans_le hp), tsum_fintype, Fin.sum_univ_two]

end lp

namespace WithLp

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- Evaluation on the two coordinates is an isometry from the ℓᵖ product of duals
into the dual of the `ℓ^q` product, including `p = 1` or `q = 1`. -/
def prodDualPairing :
    WithLp p (StrongDual 𝕜 E × StrongDual 𝕜 E) →ₗᵢ[𝕜]
      StrongDual 𝕜 (WithLp q (E × E)) where
  toFun a := (a.fst.coprod a.snd).comp (prodContinuousLinearEquiv q 𝕜 E E).toContinuousLinearMap
  map_add' a b := by ext x; simp
  map_smul' c a := by ext x; simp [mul_add]
  norm_map' a := by
    let b : lp (fun _ : Fin 2 ↦ StrongDual 𝕜 E) p :=
      (lpPiLpₗᵢ (fun _ : Fin 2 ↦ StrongDual 𝕜 E) 𝕜).symm (toLp p ![a.fst, a.snd])
    have hb : ‖b‖ = ‖a‖ := by
      exact (lp.norm_finTwo b).trans (congrArg norm (by
        simp [WithLp.ext_iff, Prod.ext_iff, b, coe_lpPiLpₗᵢ_symm]))
    have hid (_ : Fin 2) : ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E)‖ ≤ (1 : ℝ≥0) :=
      by simpa using ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := StrongDual 𝕜 E)
    let P := lp.dualPairing p q (fun _ : Fin 2 ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E)) hid
    have hP (x : lp (fun _ : Fin 2 ↦ E) q) :
        P b x = a.fst (x 0) + a.snd (x 1) := by
      simp [P, lp.dualPairing_apply, tsum_fintype, Fin.sum_univ_two, b, coe_lpPiLpₗᵢ_symm]
    have hnormP : ‖P b‖ = ‖a‖ := by
      rw [← hb]
      apply le_antisymm
      · exact (P.le_opNorm b).trans (mul_le_of_le_one_left (norm_nonneg b)
          (lp.norm_dualPairing _ hid))
      · apply (P b).norm_le_opNorm_of_forall_eq_comp_lp_single
        intro i
        ext v
        fin_cases i <;> simp [hP, lp.single_apply, b, coe_lpPiLpₗᵢ_symm]
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
      intro x
      let y : lp (fun _ : Fin 2 ↦ E) q :=
        (lpPiLpₗᵢ (fun _ : Fin 2 ↦ E) 𝕜).symm (toLp q ![x.fst, x.snd])
      have hy : ‖y‖ = ‖x‖ := by
        exact (lp.norm_finTwo y).trans (congrArg norm (by
          simp [WithLp.ext_iff, Prod.ext_iff, y, coe_lpPiLpₗᵢ_symm]))
      simpa [hP, hnormP, hy, y, coe_lpPiLpₗᵢ_symm] using (P b).le_opNorm y
    · rw [← hnormP]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      simpa [hP, lp.norm_finTwo x] using
        ((a.fst.coprod a.snd).comp
          (prodContinuousLinearEquiv q 𝕜 E E).toContinuousLinearMap).le_opNorm
          (toLp q (x 0, x 1))

/-- The product dual pairing is the sum of its coordinate evaluations. -/
@[simp]
theorem prodDualPairing_apply (a : WithLp p (StrongDual 𝕜 E × StrongDual 𝕜 E))
    (x : WithLp q (E × E)) :
    prodDualPairing 𝕜 E p q a x = a.fst x.fst + a.snd x.snd := (rfl)

end WithLp
