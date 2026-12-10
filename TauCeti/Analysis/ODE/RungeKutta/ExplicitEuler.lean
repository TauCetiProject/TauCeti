/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.OneStep.EulerPolygon
public import TauCeti.Analysis.ODE.RungeKutta.Basic
import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Analysis.ODE.Gronwall.IntegralCurve

/-!
# The explicit Euler method

The explicit Euler tableau evaluates the field at the start of the step. Its increment is
`f t u`, independent of the step size. If the exact velocity is `M`-Lipschitz, the step
defect is bounded by `M h² / 2` by `TauCeti.norm_sub_sub_smul_le_of_lipschitzOnWith`.

The discrete one-step stability estimate propagates the defect on a variable mesh. The same
bound applies between nodes by shortening the final step to reach the evaluation time.

The Lipschitz constant of the exact velocity can be read off the field. If the field is
`L`-Lipschitz in space, Lipschitz in time with linear growth,
`‖f r x - f s x‖ ≤ Λ (1 + ‖x‖) |r - s|`, and `‖f t 0‖ ≤ B₀`, then Grönwall's inequality bounds the
solution by `P = exp (L (b - a)) ‖y a‖ + B₀ gronwallBound 0 L 1 (b - a)`, its speed by
`B₀ + L P`, and the exact velocity is Lipschitz with constant
`(Λ + L²) P + Λ + L B₀`. This form fits fields that are linear in the state, whose time-Lipschitz
constant cannot be uniform in the state.

## Main results

* `TauCeti.explicitEuler_increment` identifies the increment with the initial field value.
* `TauCeti.explicitEuler_defect_le` gives the quadratic defect bound.
* `TauCeti.explicitEuler_error_le` and `TauCeti.explicitEuler_polygon_error_le` bound the
  nodal and piecewise affine errors, including an initial error.
* `TauCeti.exists_forall_explicitEuler_error_le` gives convergence for continuous exact velocity
  with the field still Lipschitz in state.
* `LipschitzOnWith.timeDependent_comp` bounds the Lipschitz constant of a field evaluated along a
  bounded Lipschitz curve.
* `TauCeti.explicitEuler_error_le_of_norm_sub_le` gives the nodal error bound for a field Lipschitz
  in time with linear growth.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 2.2, equations (19) and (20) for the scalar defect and global error.
-/

public section

open Set
open scoped NNReal

section TimeDependent

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A field that is `K`-Lipschitz in space and Lipschitz in time with linear growth,
`‖f r x - f r' x‖ ≤ Λ (1 + ‖x‖) |r - r'|`, evaluated along a curve that is `Ly`-Lipschitz and
bounded by `P` on `s`, is `(Λ (1 + P) + K Ly)`-Lipschitz on `s`. -/
theorem LipschitzOnWith.timeDependent_comp {f : ℝ → E → E} {y : ℝ → E} {s : Set ℝ}
    {Ly K Λ P : ℝ≥0} (hy : LipschitzOnWith Ly y s) (hP : ∀ r ∈ s, ‖y r‖ ≤ P)
    (hΛ : ∀ r ∈ s, ∀ r' ∈ s, ∀ x, ‖f r x - f r' x‖ ≤ Λ * (1 + ‖x‖) * |r - r'|)
    (hK : ∀ r ∈ s, LipschitzWith K (f r)) :
    LipschitzOnWith (Λ * (1 + P) + K * Ly) (fun r ↦ f r (y r)) s := by
  refine LipschitzOnWith.of_dist_le_mul fun r hr r' hr' ↦ ?_
  rw [dist_eq_norm, Real.dist_eq]
  have hy' : ‖y r - y r'‖ ≤ Ly * |r - r'| := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hy.dist_le_mul r hr r' hr'
  have htime : ‖f r (y r) - f r' (y r)‖ ≤ Λ * (1 + P) * |r - r'| :=
    (hΛ r hr r' hr' (y r)).trans (by gcongr; exact hP r hr)
  have hspace : ‖f r' (y r) - f r' (y r')‖ ≤ K * (Ly * |r - r'|) :=
    ((hK r' hr').norm_sub_le _ _).trans (by gcongr)
  calc ‖f r (y r) - f r' (y r')‖
      ≤ ‖f r (y r) - f r' (y r)‖ + ‖f r' (y r) - f r' (y r')‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ Λ * (1 + P) * |r - r'| + K * (Ly * |r - r'|) := add_le_add htime hspace
    _ = ↑(Λ * (1 + P) + K * Ly) * |r - r'| := by push_cast; ring

end TimeDependent

namespace TauCeti

/-- The explicit Euler tableau with zero matrix, unit weight and zero node. -/
def explicitEuler : ButcherTableau 1 where
  A := 0
  b := 1
  c := 0

/-- The explicit Euler tableau has a zero stage matrix. -/
@[simp]
theorem explicitEuler_A : explicitEuler.A = 0 := (rfl)

/-- The unique weight of the explicit Euler tableau is one. -/
@[simp]
theorem explicitEuler_b : explicitEuler.b = 1 := (rfl)

/-- The unique node of the explicit Euler tableau is zero. -/
@[simp]
theorem explicitEuler_c : explicitEuler.c = 0 := (rfl)

/-- The explicit Euler tableau is strictly lower triangular. -/
@[simp]
theorem explicitEuler_isExplicit : explicitEuler.IsExplicit := by
  simp [ButcherTableau.isExplicit_iff]

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The stage vector of the explicit Euler tableau evaluates the field at the start of the
step. -/
@[simp]
theorem explicitEuler_stages_apply (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) (i : Fin 1) :
    explicitEuler.stages f t u h i = f t u := by
  have hs := explicitEuler_isExplicit.isStage_stages (f := f) (t := t) (y := u) (h := h)
  simpa using ButcherTableau.isStage_iff.mp hs i

/-- The explicit Euler increment is the field evaluated at the initial time and state. -/
@[simp]
theorem explicitEuler_increment (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    explicitEuler.increment f t u h = f t u := by
  simp [ButcherTableau.increment_def]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sequence for the explicit Euler tableau is the Euler sequence used by
`eulerPolygon`. -/
theorem oneStepSeq_explicitEuler_increment (f : ℝ → E → E) (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) :
    oneStepSeq (explicitEuler.increment f) t₀ h y₀ = oneStepSeq (fun r u _ ↦ f r u) t₀ h y₀ := by
  exact congrArg (fun Φ ↦ oneStepSeq Φ t₀ h y₀)
    (funext fun t ↦ funext fun u ↦ funext fun s ↦ explicitEuler_increment f t u s)

variable {f : ℝ → E → E} {y : ℝ → E} {a b : ℝ} {L M : ℝ≥0}

/-- With an `M`-Lipschitz exact velocity, the Euler defect for a step inside `[a, b]` is at most
`M h² / 2`. The two endpoints may lie in either order. -/
theorem explicitEuler_defect_le (hy : IsIntegralCurveOn y f (Icc a b))
    (hM : LipschitzOnWith M (fun r ↦ f r (y r)) (Icc a b)) {t h : ℝ}
    (ht : t ∈ Icc a b) (hth : t + h ∈ Icc a b) :
    ‖oneStepDefect (explicitEuler.increment f) y t h‖ ≤ M / 2 * h ^ 2 := by
  simpa [oneStepDefect_def, div_mul_eq_mul_div] using
    (norm_sub_sub_smul_le_of_lipschitzOnWith (fun r hr ↦ hy r hr) hM ht hth)

/-- The explicit Euler nodal error on a variable mesh is bounded by the Grönwall envelope
with rate `M hmax / 2` and the actual initial error. -/
theorem explicitEuler_error_le (hy : IsIntegralCurveOn y f (Icc a b))
    (hM : LipschitzOnWith M (fun r ↦ f r (y r)) (Icc a b))
    (hL : ∀ t ∈ Icc a b, LipschitzWith L (f t)) (y₀ : E)
    {h : ℕ → ℝ} {hmax : ℝ} {N n : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax)
    (hb : meshNode a h N ≤ b) (hn : n ≤ N) :
    ‖y (meshNode a h n) - oneStepSeq (explicitEuler.increment f) a h y₀ n‖ ≤
      gronwallBound ‖y a - y₀‖ L (M * hmax / 2) (meshNode a h n - a) := by
  have hlip (k : ℕ) (hk : k < N) :
      LipschitzWith L (fun u ↦ explicitEuler.increment f (meshNode a h k) u (h k)) := by
    have hh₀ : ∀ j < N, 0 ≤ h j := fun j hj ↦ (hh j hj).1
    simpa only [explicitEuler_increment] using hL _ (meshNode_mem_Icc hh₀ hb hk.le)
  simpa [div_mul_eq_mul_div] using
    (norm_sub_oneStepSeq_le (p := 1) (C := (M : ℝ) / 2) y₀ hh hb hlip
      (fun t s ht hs _ hts ↦ explicitEuler_defect_le hy hM
        ⟨ht, (le_add_of_nonneg_right hs).trans hts⟩ ⟨ht.trans (le_add_of_nonneg_right hs), hts⟩)
      hn)

/-- The Euler polygon on a mesh interval has the same error bound at each interior point as a
node reached by a shortened final Euler step. -/
theorem explicitEuler_polygon_error_le (hy : IsIntegralCurveOn y f (Icc a b))
    (hM : LipschitzOnWith M (fun r ↦ f r (y r)) (Icc a b))
    (hL : ∀ t ∈ Icc a b, LipschitzWith L (f t)) (y₀ : E)
    {h : ℕ → ℝ} {hmax t : ℝ} {n : ℕ} (hh : ∀ k ≤ n, 0 ≤ h k ∧ h k ≤ hmax)
    (ht : t ∈ Icc (meshNode a h n) (meshNode a h (n + 1))) (htb : t ≤ b) :
    ‖y t - eulerPolygon f a h y₀ (n + 1) t‖ ≤
      gronwallBound ‖y a - y₀‖ L (M * hmax / 2) (t - a) := by
  rw [eulerPolygon_of_mem_Icc (fun k hk ↦ (hh k (Nat.le_of_lt_succ hk)).1)
    n.lt_succ_self ht, ← oneStepSeq_explicitEuler_increment]
  let steps := Function.update h n (t - meshNode a h n)
  have hprefix (k : ℕ) (hk : k < n) : steps k = h k := Function.update_of_ne hk.ne ..
  have hmesh := meshNode_congr (t₀ := a) hprefix
  have hseq := oneStepSeq_congr (Φ := explicitEuler.increment f) (t₀ := a) (y₀ := y₀) hprefix
  have hsteps (k : ℕ) (hk : k < n + 1) : 0 ≤ steps k ∧ steps k ≤ hmax := by
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hkn
    · have ht' := ht.2
      rw [meshNode_succ] at ht'
      simpa [steps] using And.intro (sub_nonneg.mpr ht.1)
        ((sub_le_iff_le_add.mpr (by simpa [add_comm] using ht')).trans (hh k le_rfl).2)
    · rw [hprefix k hkn]
      exact hh k hkn.le
  have hlast : meshNode a steps (n + 1) = t := by
    rw [meshNode_succ, hmesh]
    simp [steps]
  have hb : meshNode a steps (n + 1) ≤ b := hlast.le.trans htb
  have herr := explicitEuler_error_le hy hM hL y₀ hsteps hb (n := n + 1) le_rfl
  simpa [hlast, oneStepSeq_succ, hseq, hmesh, steps] using herr

/-- For exact initial data, Euler converges as the largest step tends to zero if the exact
velocity is continuous and the field is uniformly Lipschitz in the state on the time interval. -/
theorem exists_forall_explicitEuler_error_le (hy : IsIntegralCurveOn y f (Icc a b))
    (hvel : ContinuousOn (fun r ↦ f r (y r)) (Icc a b))
    (hL : ∀ t ∈ Icc a b, LipschitzWith L (f t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (h : ℕ → ℝ) (N : ℕ), (∀ k < N, 0 ≤ h k ∧ h k ≤ δ) → meshNode a h N ≤ b →
      ∀ n ≤ N, ‖y (meshNode a h n) - oneStepSeq (explicitEuler.increment f) a h (y a) n‖ ≤ ε := by
  refine exists_forall_norm_sub_oneStepSeq_le_of_forall_norm_oneStepDefect_le (h₀ := 1) (L := L)
    zero_lt_one (fun t s ht hs _ hts ↦ ?_) (fun τ hτ ↦ ?_) hε
  · simpa only [explicitEuler_increment] using hL t ⟨ht, (le_add_of_nonneg_right hs).trans hts⟩
  · apply exists_forall_norm_oneStepDefect_le_of_consistent (h₀ := 1) zero_lt_one hy _ _ hτ
    · simpa only [explicitEuler_increment, Function.comp_def] using
        hvel.comp continuousOn_fst mapsTo_fst_prod
    · simp

/-- **Explicit Euler error from the regularity of the field.** Let `f` be `L`-Lipschitz in space
on `[a, b]`, Lipschitz in time with linear growth, `‖f r x - f s x‖ ≤ Λ (1 + ‖x‖) |r - s|`, and
let `‖f t 0‖ ≤ B₀` there. Along a solution `y`, the bound
`P = exp (L (b - a)) ‖y a‖ + B₀ gronwallBound 0 L 1 (b - a)` makes the exact velocity Lipschitz
with constant `M = (Λ + L²) P + Λ + L B₀`, and the nodal error of the explicit Euler method is at
most `gronwallBound ‖y a - y₀‖ L (M hmax / 2) (t_n - a)`. -/
theorem explicitEuler_error_le_of_norm_sub_le (hy : IsIntegralCurveOn y f (Icc a b))
    (hL : ∀ t ∈ Icc a b, LipschitzWith L (f t)) {Λ : ℝ≥0}
    (hΛ : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x, ‖f r x - f s x‖ ≤ Λ * (1 + ‖x‖) * |r - s|)
    {B₀ : ℝ} (hB : ∀ t ∈ Icc a b, ‖f t 0‖ ≤ B₀) (y₀ : E)
    {h : ℕ → ℝ} {hmax : ℝ} {N n : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax)
    (hb : meshNode a h N ≤ b) (hn : n ≤ N) :
    ‖y (meshNode a h n) - oneStepSeq (explicitEuler.increment f) a h y₀ n‖ ≤
      gronwallBound ‖y a - y₀‖ L
        (((Λ + L ^ 2) * (Real.exp (L * (b - a)) * ‖y a‖ + B₀ * gronwallBound 0 L 1 (b - a)) +
          Λ + L * B₀) * hmax / 2) (meshNode a h n - a) := by
  have ha : a ∈ Icc a b := by
    simpa using meshNode_mem_Icc (fun k hk ↦ (hh k hk).1) hb (Nat.zero_le N)
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans (hB a ha)
  set P := Real.exp (L * (b - a)) * ‖y a‖ + B₀ * gronwallBound 0 L 1 (b - a) with hP_def
  -- The solution stays below `P`, and its speed below `B₀ + L P`.
  have hP (t : ℝ) (ht : t ∈ Icc a b) : ‖y t‖ ≤ P := by
    have hδ := gronwallBound_add_δ 0 ‖y a‖ L B₀ (b - a)
    rw [zero_add, gronwallBound_zero_eq_mul] at hδ
    calc ‖y t‖ ≤ gronwallBound ‖y a‖ L B₀ (t - a) := hy.norm_le_gronwallBound hL hB ht
      _ ≤ gronwallBound ‖y a‖ L B₀ (b - a) :=
        gronwallBound_mono (norm_nonneg _) hB₀ L.coe_nonneg (sub_le_sub_right ht.2 a)
      _ = P := by rw [hδ, hP_def]; ring
  have hP₀ : 0 ≤ P := (norm_nonneg _).trans (hP a ha)
  have hspeed (t : ℝ) (ht : t ∈ Icc a b) : ‖f t (y t)‖ ≤ B₀ + L * P := by
    have hv := (hL t ht).norm_sub_le (y t) 0
    rw [sub_zero] at hv
    have hLP : (L : ℝ) * ‖y t‖ ≤ L * P := mul_le_mul_of_nonneg_left (hP t ht) L.coe_nonneg
    linarith [norm_le_norm_add_norm_sub' (f t (y t)) (f t 0), hB t ht]
  -- Hence the solution is Lipschitz, and so is the exact velocity.
  have hyLip : LipschitzOnWith (B₀ + L * P).toNNReal y (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun t ↦ f t (y t)) hy
      fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
        exact hspeed t ht
  have hvel := hyLip.timeDependent_comp (P := P.toNNReal) (by simpa [hP₀] using hP) hΛ hL
  have hM : ((Λ * (1 + P.toNNReal) + L * (B₀ + L * P).toNNReal : ℝ≥0) : ℝ) =
      (Λ + L ^ 2) * P + Λ + L * B₀ := by
    push_cast [Real.coe_toNNReal _ hP₀, Real.coe_toNNReal _ (by positivity : 0 ≤ B₀ + L * P)]
    ring
  have herr := explicitEuler_error_le hy hvel hL y₀ hh hb hn
  rwa [hM] at herr

end TauCeti
