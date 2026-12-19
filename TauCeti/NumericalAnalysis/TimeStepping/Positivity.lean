/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positivity of backward Euler and of Shu–Osher forms

Let `F : ℝ → (ι → ℝ) → ι → ℝ` be a time-dependent vector field on `ι → ℝ` whose forward Euler
steps preserve nonnegativity under a step restriction:
`0 ≤ v + τ • F t v` whenever `0 ≤ t`, `0 ≤ v`, `0 ≤ τ` and `α * τ ≤ 1`. No sign is imposed on `α`;
for `α ≤ 0` the restriction is void and the hypothesis forces `0 ≤ F t v` for `0 ≤ v`.

* **Backward Euler** (`TauCeti.backwardEuler_nonneg`): if `G t τ v` solves the implicit equation
  `u = v + τ • F t u` for `0 ≤ v` and depends continuously on `(τ, v)`, then `0 ≤ G t τ v` for
  every step `τ ≥ 0`, without any step restriction and without uniqueness of the solution. The
  proof is a continuation argument in `τ`: at a step where the solution is nonnegative, a vanishing
  component `i` would give `0 = v i + τ * F t u i ≥ v i`, since a forward Euler step from `u` keeps
  that component nonnegative; so for `v` with positive components the solution stays positive,
  and the general case follows by continuity in `v`. The number of components must be finite:
  the argument needs a uniform positive lower bound on the components near a positive solution.
* **Explicit Shu–Osher forms** (`TauCeti.shuOsher_explicit_nonneg`): if every stage is a
  combination `v i = ∑ j < i, (p i j • v j + (τ * q i j) • F (t + c j * τ) (v j))` with
  nonnegative coefficients and `α * τ * q i j ≤ p i j`, every stage is nonnegative: each term is a
  nonnegative multiple of a forward Euler step with admissible step `τ * q i j / p i j`. The
  consistency condition `∑ j < i, p i j = 1` is not needed.
* **Diagonally implicit Shu–Osher forms** (`TauCeti.shuOsher_nonneg`): with an additional
  implicit term `(τ * qd i) • F (t + c i * τ) (v i)`, `qd i ≥ 0`, and a uniquely and continuously
  solvable backward Euler equation, every stage is again nonnegative: the stage is the backward
  Euler step with step `τ * qd i` from its explicit part.

## Main results

* `TauCeti.apply_nonneg_of_forwardEuler_of_eq_zero`: under the forward Euler hypothesis, the
  field is nonnegative in every vanishing component of a nonnegative state.
* `TauCeti.nonneg_of_forwardEuler_of_nonpos`: for `α ≤ 0`, the field is nonnegative at every
  nonnegative state.
* `TauCeti.backwardEuler_nonneg`: unconditional positivity of backward Euler.
* `TauCeti.shuOsher_explicit_nonneg`: positivity of explicit Shu–Osher forms.
* `TauCeti.shuOsher_nonneg`: positivity of diagonally implicit Shu–Osher forms.

## References

* W. Hundsdorfer and J. G. Verwer, *Numerical Solution of Time-Dependent Advection-Diffusion-
  Reaction Equations*, Springer, 2003: Section I.7.2, (7.14)–(7.15) and Lemma I.7.4, p. 123;
  Section II.4.2, (4.9)–(4.11) and Theorem II.4.6, pp. 189–190.
* The explicit case is adapted from the lean-NASC project
  (<https://github.com/bjbraams/lean-NASC>), file `NASC/FiniteDifferences/Stability.lean`,
  theorem `NASC.shuOsher_nonneg`.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {ι : Type*}

/-- Under the forward Euler hypothesis, a nonnegative state `w` with a vanishing component `i`
has `0 ≤ F t w i`: a forward Euler step from `w` keeps that component nonnegative. -/
theorem apply_nonneg_of_forwardEuler_of_eq_zero (F : ℝ → (ι → ℝ) → ι → ℝ) {α : ℝ}
    (hF : ∀ t v τ, 0 ≤ t → 0 ≤ v → 0 ≤ τ → α * τ ≤ 1 → 0 ≤ v + τ • F t v)
    {t : ℝ} (ht : 0 ≤ t) {w : ι → ℝ} (hw : 0 ≤ w) {i : ι} (hi : w i = 0) : 0 ≤ F t w i := by
  have hε : 0 < (|α| + 1)⁻¹ := by positivity
  have hαε : α * (|α| + 1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith [le_abs_self α]
  have h := hF t w _ ht hw hε.le hαε i
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, zero_add] at h
  exact nonneg_of_mul_nonneg_right h hε

/-- Under the forward Euler hypothesis with `α ≤ 0`, the field is nonnegative at every
nonnegative state: the steps `v + τ • F t v` stay nonnegative for every `τ ≥ 0`. -/
theorem nonneg_of_forwardEuler_of_nonpos (F : ℝ → (ι → ℝ) → ι → ℝ) {α : ℝ} (hα : α ≤ 0)
    (hF : ∀ t v τ, 0 ≤ t → 0 ≤ v → 0 ≤ τ → α * τ ≤ 1 → 0 ≤ v + τ • F t v)
    {t : ℝ} (ht : 0 ≤ t) {w : ι → ℝ} (hw : 0 ≤ w) : 0 ≤ F t w := by
  intro i
  have hwi : 0 ≤ w i := hw i
  by_contra hneg
  rw [Pi.zero_apply, not_le] at hneg
  have hne : F t w i ≠ 0 := hneg.ne
  have hτ : 0 ≤ (w i + 1) / -F t w i := div_nonneg (by linarith [hw i]) (by linarith)
  have h := hF t w _ ht hw hτ (by nlinarith) i
  have hcancel : (w i + 1) / -F t w i * F t w i = -(w i + 1) := by
    field_simp
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcancel] at h
  linarith

/-- Backward Euler from a state with positive components gives a nonnegative solution. -/
private theorem backwardEuler_nonneg_of_pos [Finite ι] (F : ℝ → (ι → ℝ) → ι → ℝ) {α : ℝ}
    (hF : ∀ t v τ, 0 ≤ t → 0 ≤ v → 0 ≤ τ → α * τ ≤ 1 → 0 ≤ v + τ • F t v)
    (G : ℝ → ℝ → (ι → ℝ) → ι → ℝ)
    (hG : ∀ t τ v, 0 ≤ t → 0 ≤ τ → 0 ≤ v → G t τ v = v + τ • F t (G t τ v))
    (hGc : ∀ t, 0 ≤ t → ContinuousOn (fun p : ℝ × (ι → ℝ) => G t p.1 p.2)
      (Ici 0 ×ˢ {v | 0 ≤ v}))
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    0 ≤ G t τ v := by
  have hv0 : 0 ≤ v := fun i ↦ (hv i).le
  have hu : ContinuousOn (fun σ ↦ G t σ v) (Icc 0 τ) :=
    (hGc t ht).comp (Continuous.prodMk_left v).continuousOn fun σ hσ ↦ ⟨hσ.1, hv0⟩
  -- a nonnegative solution has positive components
  have hpos (σ : ℝ) (hσ : 0 ≤ σ) (h0 : 0 ≤ G t σ v) (i : ι) : 0 < G t σ v i := by
    refine (h0 i).lt_of_ne' fun hi ↦ ?_
    have h := congrFun (hG t σ v ht hσ hv0) i
    have hF0 := apply_nonneg_of_forwardEuler_of_eq_zero F hF ht h0 hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    have hi' : G t σ v i = 0 := hi
    linarith [hv i, mul_nonneg hσ hF0]
  refine (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {σ | 0 ≤ G t σ v}) ?_ ?_ ?_)
    ⟨hτ, le_rfl⟩
  · rw [inter_comm]
    exact hu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  · have h := hG t 0 v ht le_rfl hv0
    rw [zero_smul, add_zero] at h
    rw [mem_ofPred_eq, h]
    exact hv0
  · rintro σ ⟨hσ, hσ0, hστ⟩
    have hev : ∀ᶠ σ' in 𝓝[Icc 0 τ] σ, ∀ i, 0 < G t σ' v i := eventually_all.2 fun i ↦
      ((continuous_apply i).continuousAt.comp_continuousWithinAt
        (hu σ ⟨hσ0, hστ.le⟩)).eventually (lt_mem_nhds (hpos σ hσ0 hσ i))
    rw [← nhdsWithin_Ioo_eq_nhdsGT hστ]
    exact (hev.filter_mono (nhdsWithin_mono _
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hσ0)))).mono fun σ' h i ↦ (h i).le

/-- **Unconditional positivity of backward Euler.** If forward Euler steps `v + τ • F t v`
preserve nonnegativity for `0 ≤ t` and `α * τ ≤ 1`, and `G t τ v` is a solution of the implicit
equation `u = v + τ • F t u` for `0 ≤ v`, depending continuously on `(τ, v)`, then `0 ≤ G t τ v`
for all `τ ≥ 0` and `v ≥ 0`. -/
theorem backwardEuler_nonneg [Finite ι] (F : ℝ → (ι → ℝ) → ι → ℝ) {α : ℝ}
    (hF : ∀ t v τ, 0 ≤ t → 0 ≤ v → 0 ≤ τ → α * τ ≤ 1 → 0 ≤ v + τ • F t v)
    (G : ℝ → ℝ → (ι → ℝ) → ι → ℝ)
    (hG : ∀ t τ v, 0 ≤ t → 0 ≤ τ → 0 ≤ v → G t τ v = v + τ • F t (G t τ v))
    (hGc : ∀ t, 0 ≤ t → ContinuousOn (fun p : ℝ × (ι → ℝ) => G t p.1 p.2)
      (Ici 0 ×ˢ {v | 0 ≤ v}))
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) {v : ι → ℝ} (hv : 0 ≤ v) :
    0 ≤ G t τ v := by
  -- approximate `v` by `v + δ` with `δ > 0`
  have hlim : Tendsto (fun δ : ℝ ↦ (τ, v + fun _ ↦ δ)) (𝓝[>] 0)
      (𝓝[Ici 0 ×ˢ {v | 0 ≤ v}] (τ, v)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine (Continuous.tendsto' ?_ 0 (τ, v) ?_).mono_left nhdsWithin_le_nhds
      · fun_prop
      · ext <;> simp
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact ⟨hτ, fun i ↦ add_nonneg (hv i) (le_of_lt hδ)⟩
  refine isClosed_Ici.mem_of_tendsto ((hGc t ht (τ, v) ⟨hτ, hv⟩).tendsto.comp hlim) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact backwardEuler_nonneg_of_pos F hF G hG hGc ht hτ fun i ↦
    add_pos_of_nonneg_of_pos (hv i) hδ

/-- A Shu–Osher term `a • w + b • F t w` with `0 ≤ a`, `0 ≤ b` and `α * b ≤ a` is nonnegative at a
nonnegative state `w`: it is `a` times a forward Euler step with step `b / a`, or, for `a = 0`,
either zero or (when `α ≤ 0`) a nonnegative multiple of the nonnegative field. -/
private theorem smul_add_smul_forwardEuler_nonneg (F : ℝ → (ι → ℝ) → ι → ℝ) {α : ℝ}
    (hF : ∀ t v τ, 0 ≤ t → 0 ≤ v → 0 ≤ τ → α * τ ≤ 1 → 0 ≤ v + τ • F t v)
    {t : ℝ} (ht : 0 ≤ t) {w : ι → ℝ} (hw : 0 ≤ w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : α * b ≤ a) : 0 ≤ a • w + b • F t w := by
  rcases ha.eq_or_lt with rfl | ha'
  · rcases hb.eq_or_lt with rfl | hb'
    · simp
    · have hα : α ≤ 0 := by nlinarith
      simpa using smul_nonneg hb (nonneg_of_forwardEuler_of_nonpos F hα hF ht hw)
  · have h := hF t w (b / a) ht hw (div_nonneg hb ha)
      (by rwa [mul_div_assoc', div_le_one ha'])
    have heq : a • w + b • F t w = a • (w + (b / a) • F t w) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ ha'.ne']
    rw [heq]
    exact smul_nonneg ha h

/-- The explicit part of a Shu–Osher stage is nonnegative when the earlier stages are. -/
private theorem shuOsher_sum_nonneg {s : ℕ} (F : ℝ → (ι → ℝ) → ι → ℝ) {α : ℝ}
    (hF : ∀ t v τ, 0 ≤ t → 0 ≤ v → 0 ≤ τ → α * τ ≤ 1 → 0 ≤ v + τ • F t v)
    (p q : Fin (s + 1) → Fin (s + 1) → ℝ) (c : Fin (s + 1) → ℝ) {t τ : ℝ} (ht : 0 ≤ t)
    (hτ : 0 ≤ τ) (hc : ∀ j, 0 ≤ c j)
    (hpq : ∀ i j, j < i → 0 ≤ p i j ∧ 0 ≤ q i j ∧ α * τ * q i j ≤ p i j)
    (v : Fin (s + 1) → ι → ℝ) (i : Fin (s + 1)) (hv : ∀ j < i, 0 ≤ v j) :
    0 ≤ ∑ j ∈ Finset.univ.filter (· < i), (p i j • v j + (τ * q i j) • F (t + c j * τ) (v j)) := by
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hji := (Finset.mem_filter.mp hj).2
  obtain ⟨hp, hq, hle⟩ := hpq i j hji
  exact smul_add_smul_forwardEuler_nonneg F hF (by nlinarith [hc j]) (hv j hji) hp
    (mul_nonneg hτ hq) (by rwa [← mul_assoc])

/-- **Positivity of explicit Shu–Osher forms.** If forward Euler steps preserve nonnegativity for
`0 ≤ t` and `α * τ ≤ 1`, the stages of an explicit Shu–Osher form
`v i = ∑ j < i, (p i j • v j + (τ * q i j) • F (t + c j * τ) (v j))` with nonnegative stage
offsets `c j`, nonnegative coefficients and `α * τ * q i j ≤ p i j` are all nonnegative when
`v 0` is. The consistency condition `∑ j < i, p i j = 1` is not needed. -/
theorem shuOsher_explicit_nonneg {s : ℕ} (F : ℝ → (ι → ℝ) → ι → ℝ) {α : ℝ}
    (hF : ∀ t v τ, 0 ≤ t → 0 ≤ v → 0 ≤ τ → α * τ ≤ 1 → 0 ≤ v + τ • F t v)
    (p q : Fin (s + 1) → Fin (s + 1) → ℝ) (c : Fin (s + 1) → ℝ) {t τ : ℝ} (ht : 0 ≤ t)
    (hτ : 0 ≤ τ) (hc : ∀ j, 0 ≤ c j)
    (hpq : ∀ i j, j < i → 0 ≤ p i j ∧ 0 ≤ q i j ∧ α * τ * q i j ≤ p i j)
    (v : Fin (s + 1) → ι → ℝ) (hv0 : 0 ≤ v 0)
    (hstage : ∀ i : Fin (s + 1), i ≠ 0 →
      v i = ∑ j ∈ Finset.univ.filter (· < i), (p i j • v j + (τ * q i j) • F (t + c j * τ) (v j))) :
    ∀ i, 0 ≤ v i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases eq_or_ne i 0 with rfl | hi
    · exact hv0
    · rw [hstage i hi]
      exact shuOsher_sum_nonneg F hF p q c ht hτ hc hpq v i ih

/-- **Positivity of diagonally implicit Shu–Osher forms.** Under the hypotheses of
`shuOsher_explicit_nonneg`, with an additional implicit term `(τ * qd i) • F (t + c i * τ) (v i)`,
`0 ≤ qd i`, in each stage, and a backward Euler equation `u = v + τ • F t u` that has for `0 ≤ v`
the unique solution `G t τ v`, depending continuously on `(τ, v)`, every stage is nonnegative:
the stage is the backward Euler step with step `τ * qd i` from its explicit part. -/
theorem shuOsher_nonneg [Finite ι] {s : ℕ} (F : ℝ → (ι → ℝ) → ι → ℝ) {α : ℝ}
    (hF : ∀ t v τ, 0 ≤ t → 0 ≤ v → 0 ≤ τ → α * τ ≤ 1 → 0 ≤ v + τ • F t v)
    (G : ℝ → ℝ → (ι → ℝ) → ι → ℝ)
    (hG : ∀ t τ v, 0 ≤ t → 0 ≤ τ → 0 ≤ v → G t τ v = v + τ • F t (G t τ v))
    (hGu : ∀ t τ v u, 0 ≤ t → 0 ≤ τ → 0 ≤ v → u = v + τ • F t u → u = G t τ v)
    (hGc : ∀ t, 0 ≤ t → ContinuousOn (fun p : ℝ × (ι → ℝ) => G t p.1 p.2)
      (Ici 0 ×ˢ {v | 0 ≤ v}))
    (p q : Fin (s + 1) → Fin (s + 1) → ℝ) (qd : Fin (s + 1) → ℝ) (c : Fin (s + 1) → ℝ)
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hc : ∀ j, 0 ≤ c j) (hqd : ∀ i, 0 ≤ qd i)
    (hpq : ∀ i j, j < i → 0 ≤ p i j ∧ 0 ≤ q i j ∧ α * τ * q i j ≤ p i j)
    (v : Fin (s + 1) → ι → ℝ) (hv0 : 0 ≤ v 0)
    (hstage : ∀ i : Fin (s + 1), i ≠ 0 →
      v i = ∑ j ∈ Finset.univ.filter (· < i), (p i j • v j + (τ * q i j) • F (t + c j * τ) (v j)) +
        (τ * qd i) • F (t + c i * τ) (v i)) :
    ∀ i, 0 ≤ v i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases eq_or_ne i 0 with rfl | hi
    · exact hv0
    · have he := shuOsher_sum_nonneg F hF p q c ht hτ hc hpq v i ih
      have hti : 0 ≤ t + c i * τ := by nlinarith [hc i]
      have hτi : 0 ≤ τ * qd i := mul_nonneg hτ (hqd i)
      rw [hGu _ _ _ _ hti hτi he (hstage i hi)]
      exact backwardEuler_nonneg F hF G hG hGc hti hτi he

end TauCeti
