/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
import TauCeti.Probability.Martingale.TreeAverage.SeparatedHulls

/-!
# Reflexivity from cotype on sign cubes

In a nonreflexive Banach space, the binary averages of a sequence with separated
convex hulls yield Paley–Walsh paths of arbitrary depth inside the closed unit ball.
Every amplitude has norm bounded below by the same positive constant, independently
of the depth and the preceding signs.

Consequently even a cotype estimate restricted to zero-start paths on uniform sign
cubes forces reflexivity. Subtracting the root leaves all increments unchanged and
bounds the terminal norm by two. The argument follows the jump obstruction of
`TauCeti.MartingaleCotypeBound.surjective_inclusionInDoubleDual`, with the binary
splits realized by predictable amplitudes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, especially Theorem 4.3.5.
-/

public section

open MeasureTheory ProbabilityTheory NormedSpace Set
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A nonreflexive real or complex Banach space admits Paley–Walsh paths of every
finite depth staying in the closed unit ball, with a uniform positive lower bound on
the norm of every predictable amplitude. -/
theorem exists_bounded_paleyWalshCube_of_not_surjective_inclusionInDoubleDual
    [CompleteSpace E] (hE : ¬ Function.Surjective (inclusionInDoubleDual 𝕜 E)) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ n : ℕ, ∃ (x : E) (v : (j : ℕ) → (Fin j → Bool) → E),
      (∀ j ≤ n, ∀ e, ‖paleyWalshCube x v j e‖ ≤ 1) ∧
      ∀ j < n, ∀ e, θ ≤ ‖v j e‖ := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨δ, a, hδ, ha, hsep⟩ :=
    exists_seq_separated_convexHulls_of_not_surjective_inclusionInDoubleDual hE
  refine ⟨δ / 2, half_pos hδ, fun n ↦ ?_⟩
  let A := treeAverage a 2 n
  choose sibling hsib using fun j (hj : j < n) (ω : Fin (2 ^ n)) ↦
    exists_treeAverage_eq_midpoint_of_separated_convexHulls hsep hj ω
  -- Keep a representative leaf for each prefix. A positive sign follows that leaf,
  -- and a negative sign selects the other child of the same parent.
  let leaf : (j : ℕ) → (Fin j → Bool) → Fin (2 ^ n) :=
    Nat.rec (motive := fun j ↦ (Fin j → Bool) → Fin (2 ^ n)) (fun _ ↦ 0)
      fun j prev e ↦
        let ω := prev (Fin.init e)
        if hj : j < n then if e (Fin.last j) then ω else sibling j hj ω else ω
  let v (j : ℕ) (e : Fin j → Bool) := A (j + 1) (leaf j e) - A j (leaf j e)
  have heq (j : ℕ) (hj : j ≤ n) (e : Fin j → Bool) :
      paleyWalshCube (A 0 0) v j e = A j (leaf j e) := by
    induction j with
    | zero => simp [leaf]
    | succ j ih =>
      have hj' : j < n := hj
      rw [paleyWalshCube_succ, ih hj'.le]
      have hleaf : leaf (j + 1) e = if e (Fin.last j) then leaf j (Fin.init e)
          else sibling j hj' (leaf j (Fin.init e)) := by
        simp only [leaf, dite_eq_left hj']
      rw [hleaf]
      dsimp only [v]
      split
      · abel
      · have hm : A j (leaf j (Fin.init e)) = midpoint ℝ (A (j + 1) (leaf j (Fin.init e)))
            (A (j + 1) (sibling j hj' (leaf j (Fin.init e)))) := (hsib j hj' _).1
        rw [hm, neg_sub, ← add_sub_assoc, midpoint_add_self, add_sub_cancel_left]
  refine ⟨A 0 0, v, fun j hj e ↦ ?_, fun j hj e ↦ ?_⟩
  · rw [heq j hj]
    exact norm_treeAverage_le a 2 n j _ (fun i _ ↦ ha i)
  · exact le_norm_treeAverage_succ_sub_of_separated_convexHulls hsep hj (leaf j e)

/-- Cotype on zero-start Paley–Walsh paths alone implies reflexivity. It suffices to
control the ℓᵠ sum of the Lʳ norms of the increments by the Lʳ norm of the terminal
sum, uniformly in the depth. The positive finite exponents `q` and `r` may differ. -/
theorem surjective_inclusionInDoubleDual_of_paleyWalsh_cotype [CompleteSpace E]
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) {C : ℝ≥0}
    (h : ∀ (n : ℕ) (v : (j : ℕ) → (Fin j → Bool) → E),
      (∑ i : Fin n, eLpNorm (paleyWalshIncrement (finiteWordBits n) v i)
        (.ofReal r) (uniformOn univ) ^ q) ^ (1 / q) ≤
          C * eLpNorm (paleyWalshCube 0 v n) (.ofReal r) (uniformOn univ)) :
    Function.Surjective (inclusionInDoubleDual 𝕜 E) := by
  by_contra hE
  obtain ⟨θ, hθ, hpaths⟩ :=
    exists_bounded_paleyWalshCube_of_not_surjective_inclusionInDoubleDual hE
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := ENNReal.ofReal θ ^ q)
    (by positivity) (by finiteness : ((C : ℝ≥0∞) * 2) ^ q ≠ ∞)
  obtain ⟨x, v, hv, hj⟩ := hpaths n
  let μ : Measure (Fin n → Bool) := uniformOn univ
  have hx : ‖x‖ ≤ 1 := by simpa using hv 0 n.zero_le Fin.elim0
  have ht : eLpNorm (paleyWalshCube 0 v n) (.ofReal r) μ ≤ 2 := by
    have hsub (e) : paleyWalshCube 0 v n e = paleyWalshCube x v n e - x := by
      simp only [paleyWalshCube_apply, zero_add, add_sub_cancel_left]
    simpa [one_add_one_eq_two] using eLpNorm_le_of_ae_bound (p := .ofReal r) (μ := μ)
      (f := paleyWalshCube 0 v n) .of_discrete (C := 1 + 1)
      (ae_of_all μ fun e ↦ by
        rw [hsub]
        exact (norm_sub_le _ _).trans (add_le_add (hv n le_rfl e) hx))
  have hl (i : Fin n) : ENNReal.ofReal θ ≤
      eLpNorm (paleyWalshIncrement (finiteWordBits n) v i) (.ofReal r) μ := by
    simpa using le_eLpNorm_of_bddBelow' (μ := μ) (p := .ofReal r) (by simpa using hr)
      ENNReal.ofReal_ne_top (f := paleyWalshIncrement (finiteWordBits n) v i)
      (.ofReal θ) (s := univ) (ae_of_all μ fun e _ ↦ by
        rw [← ofReal_norm, paleyWalshIncrement_apply]
        apply ENNReal.ofReal_le_ofReal
        split
        · exact hj i i.isLt _
        · rw [norm_neg]
          exact hj i i.isLt _)
  apply hn.not_ge
  have hsum := ENNReal.rpow_le_rpow ((h n v).trans (mul_le_mul_right ht C)) hq.le
  rw [one_div, ENNReal.rpow_inv_rpow hq.ne'] at hsum
  refine le_trans ?_ hsum
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ ENNReal.rpow_le_rpow (hl i) hq.le)

end TauCeti
