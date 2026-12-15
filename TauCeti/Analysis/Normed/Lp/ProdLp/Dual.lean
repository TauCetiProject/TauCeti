/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Dual.Family
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Dual pairing for binary ℓᵖ products

The coordinate evaluation pairing embeds a binary ℓᵖ product of continuous duals
isometrically into the dual of the binary `ℓ^q` product, for conjugate exponents.
Both endpoints are included. This permits transposition of operators on iterated
binary mixed norms without choosing norming vectors.

The norm calculation uses `lp.strongDualPairing`, the isometric sequence dual pairing
built from Mathlib's `lp.dualPairing` and coordinate-restriction estimates.
-/

public section

noncomputable section

open WithLp
open scoped ENNReal NNReal

namespace lp

/-- The sequence norm on two coordinates agrees with the binary product norm. -/
theorem norm_finTwo {E : Fin 2 → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}
    (x : lp E p) :
    ‖x‖ = ‖toLp p (x 0, x 1)‖ := by
  classical
  rcases p.trichotomy with rfl | rfl | hp
  · have hs : (lp.memℓp x).finite_dsupport.toFinset =
        Finset.univ.filter (fun i ↦ x i ≠ 0) := by
      ext i
      simp
    rw [lp.norm_eq_card_dsupport, hs, Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp
  · rw [lp.norm_eq_ciSup, WithLp.prod_norm_eq_sup]
    apply le_antisymm
    · exact ciSup_le fun i ↦ by fin_cases i <;> simp
    · exact max_le (le_ciSup (Set.finite_range (fun i : Fin 2 ↦ ‖x i‖)).bddAbove (0 : Fin 2))
        (le_ciSup (Set.finite_range (fun i : Fin 2 ↦ ‖x i‖)).bddAbove (1 : Fin 2))
  · simp [lp.norm_eq_tsum_rpow hp,
      WithLp.prod_norm_eq_add hp, tsum_fintype, Fin.sum_univ_two]

end lp

namespace WithLp

universe u

variable (𝕜 : Type*) (E F : Type u) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- Evaluation on the two coordinates is an isometry from the ℓᵖ product of duals
into the dual of the `ℓ^q` product, including `p = 1` or `q = 1`. -/
def prodDualPairing :
    WithLp p (StrongDual 𝕜 E × StrongDual 𝕜 F) →ₗᵢ[𝕜]
      StrongDual 𝕜 (WithLp q (E × F)) where
  toFun a := (a.fst.coprod a.snd).comp (prodContinuousLinearEquiv q 𝕜 E F).toContinuousLinearMap
  map_add' a b := by ext x; simp
  map_smul' c a := by ext x; simp [mul_add]
  norm_map' a := by
    let V : Fin 2 → Type u := fun i ↦ match i with
      | ⟨0, _⟩ => E
      | ⟨_ + 1, _⟩ => F
    let : ∀ i, NormedAddCommGroup (V i) := fun i ↦ match i with
      | ⟨0, _⟩ => inferInstance
      | ⟨_ + 1, _⟩ => inferInstance
    let : ∀ i, NormedSpace 𝕜 (V i) := fun i ↦ match i with
      | ⟨0, _⟩ => inferInstance
      | ⟨_ + 1, _⟩ => inferInstance
    let b : lp (fun i ↦ StrongDual 𝕜 (V i)) p :=
      (lpPiLpₗᵢ (fun i ↦ StrongDual 𝕜 (V i)) 𝕜).symm
        (toLp p (Fin.cons a.fst (fun _ ↦ a.snd)))
    have hb : ‖b‖ = ‖a‖ := by
      exact (lp.norm_finTwo b).trans (congrArg norm (by
        simp [WithLp.ext_iff, Prod.ext_iff, b, coe_lpPiLpₗᵢ_symm]))
    let P := lp.strongDualPairing 𝕜 V p q
    have hP (x : lp V q) : P b x = a.fst (x 0) + a.snd (x 1) := by
      simp [P, lp.strongDualPairing_apply, tsum_fintype, Fin.sum_univ_two, b,
        coe_lpPiLpₗᵢ_symm]
    have hnormP : ‖P b‖ = ‖a‖ := (P.norm_map b).trans hb
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
      intro x
      let y : lp V q :=
        (lpPiLpₗᵢ V 𝕜).symm (toLp q (Fin.cons x.fst (fun _ ↦ x.snd)))
      have hy : ‖y‖ = ‖x‖ := by
        exact (lp.norm_finTwo y).trans (congrArg norm (by
          simp [WithLp.ext_iff, Prod.ext_iff, y, coe_lpPiLpₗᵢ_symm]))
      simpa [hP, hnormP, hy, y, coe_lpPiLpₗᵢ_symm] using (P b).le_opNorm y
    · rw [← hnormP]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      simpa [hP, lp.norm_finTwo x] using
        ((a.fst.coprod a.snd).comp
          (prodContinuousLinearEquiv q 𝕜 E F).toContinuousLinearMap).le_opNorm
          (toLp q (x 0, x 1))

/-- The product dual pairing is the sum of its coordinate evaluations. -/
@[simp]
theorem prodDualPairing_apply (a : WithLp p (StrongDual 𝕜 E × StrongDual 𝕜 F))
    (x : WithLp q (E × F)) :
    prodDualPairing 𝕜 E F p q a x = a.fst x.fst + a.snd x.snd := (rfl)

end WithLp
