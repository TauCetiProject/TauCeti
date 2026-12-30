/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.RCLike.Basic

/-!
# The Kahane–Khintchine contraction principle and finite truncations

For a real normed space `E`, real scalars `α : ι → ℝ` bounded in absolute value by `M`, and any
convex nondecreasing function `Φ : ℝ → ℝ` on `[0, ∞)`, the expected value of
`Φ ‖∑ i, εᵢ (αᵢ xᵢ)‖` over the sign cube is at most that of `Φ (M ‖∑ i, εᵢ xᵢ‖)`. This is a case
of a contraction principle for every convex function of the signed sum, or of the family
`(εᵢ (αᵢ xᵢ))ᵢ`, with `M = 1` and vectors in real vector spaces without a norm. The average is a
convex function of `α`, so its maximum over the cube `[-1, 1]^ι` is attained at a vertex, which is a
vector of signs and does not change the average.

Specializing `Φ` to `id` and to `t ↦ t ^ p` (`1 ≤ p`) gives the `L¹`, `K_p`, and `R₂` contraction
principles with sharp constant `1`, both for an explicit bound `∀ i, |α i| ≤ M` and in terms of
`‖WithLp.toLp ∞ α‖`. For coefficients `c : ι → 𝕜` in an `RCLike` field with `‖cᵢ‖ ≤ M`, still
with real signs, splitting each `cᵢ` into its real and imaginary parts and applying the real
`K_p` contraction principle to each part gives `K_p(cᵢ • xᵢ) ≤ 2 * M * K_p(x)` for `1 ≤ p`.
Specializing `α` to `{0, 1}` indicator functions shows that zeroing out coordinates not satisfying
a predicate can only decrease `K_p` for `1 ≤ p`; consequently, for an arbitrary index type `α` and
`1 ≤ p`, the finite truncations `s ↦ K_p(x|_s)` on `Finset α` are monotone and converge along
`Filter.atTop` whenever they are bounded above (in particular whenever `∑' i, ‖xᵢ‖ < ∞`).

## Main declarations

* `ConvexOn.expect_units_smul_smul_le`: contraction principle for a convex function of the family
  of signed vectors.
* `ConvexOn.expect_sum_units_smul_smul_le`: contraction principle for a convex function of the
  signed sum.
* `ConvexOn.expect_map_norm_sum_smul_le`: convex contraction principle on `[0, ∞)`.
* `TauCeti.expect_norm_sum_smul_le`, `TauCeti.expect_norm_sum_smul_le_norm_toLp_top`: `L¹`
  contraction principle.
* `TauCeti.rademacherMoment_smul_le`, `TauCeti.rademacherMoment_smul_le_norm_toLp_top`: `K_p`
  contraction principle for `1 ≤ p`.
* `TauCeti.rademacherMoment_smul_le_two_mul`: `K_p` contraction principle for `RCLike`
  coefficients with constant `2`, from the real/imaginary split.
* `TauCeti.rademacherSecondMoment_smul_le`, `TauCeti.rademacherSecondMoment_smul_le_norm_toLp_top`:
  `R₂` contraction principle.
* `TauCeti.rademacherMoment_ite_zero_le`: indicator-masking bound on a finite index type.
* `TauCeti.rademacherMoment_subtype_monotone`, `TauCeti.rademacherMoment_subtype_le`,
  `TauCeti.ciSup_rademacherMoment_subtype_eq`, `TauCeti.abs_rademacherMoment_subtype_sub_le`,
  `TauCeti.tendsto_rademacherMoment_subtype_atTop_ciSup`: monotonicity, finite-type supremum,
  Cauchy bound, and convergence of finite truncations.

## References

* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Theorem 4.4.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, §6.2.
* The proof for convex functions is adapted from LML (https://github.com/anhhuyalex/LML at commit
  ed57c4f68eea64493860d6f295b63e8ac1c9569e, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Analysis/Convex/SignAverage.lean`.
-/

public section

noncomputable section

open Filter Finset
open scoped BigOperators ENNReal Topology

namespace TauCeti

section Contraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Contraction principle for a convex function of the signed vectors.** Let `F` be convex on a
set `s` of families that contains `(εᵢ xᵢ)ᵢ` for every choice of signs `ε`. If `|α i| ≤ 1` for all
`i`, then the average of `F ((εᵢ αᵢ xᵢ)ᵢ)` over the signs is at most that of `F ((εᵢ xᵢ)ᵢ)`. -/
theorem _root_.ConvexOn.expect_units_smul_smul_le {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℝ (E i)] {s : Set (∀ i, E i)} {F : (∀ i, E i) → ℝ} (hF : ConvexOn ℝ s F)
    {x : ∀ i, E i} (hx : ∀ ε : ι → ℤˣ, (fun i ↦ ε i • x i) ∈ s) {α : ι → ℝ}
    (hα : ∀ i, |α i| ≤ 1) :
    𝔼 ε : ι → ℤˣ, F (fun i ↦ ε i • α i • x i) ≤ 𝔼 ε : ι → ℤˣ, F (fun i ↦ ε i • x i) := by
  -- the average is a convex function of `α`, so its maximum over a cube is attained at a vertex
  let L (ε : ι → ℤˣ) : (ι → ℝ) →ₗ[ℝ] ∀ i, E i :=
    .pi fun i ↦ (LinearMap.toSpanSingleton ℝ (E i) (ε i • x i)).comp (.proj i)
  have hL (ε : ι → ℤˣ) (u : ι → ℝ) : L ε u = fun i ↦ ε i • u i • x i := by
    ext i
    simp only [L, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      LinearMap.proj_apply, smul_comm (u i) (ε i) (x i)]
  have hvertex {u : ι → ℝ} (hu : u ∈ Set.univ.pi fun _ ↦ {-1, 1}) :
      ∃ η : ι → ℤˣ, ∀ ε, L ε u = fun i ↦ (ε * η) i • x i := by
    simp only [Set.mem_univ_pi, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    have (i : ι) : ∃ η : ℤˣ, u i • x i = η • x i := by
      rcases hu i with h | h
      · exact ⟨-1, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    choose η hη using this
    exact ⟨η, fun ε ↦ by simp only [hL, hη, Pi.mul_apply, mul_smul]⟩
  have hconv : ConvexOn ℝ (⋂ ε, L ε ⁻¹' s) fun u ↦ ∑ ε, F (L ε u) := by
    have hs : Convex ℝ (⋂ ε, L ε ⁻¹' s) := convex_iInter fun ε ↦ hF.1.linear_preimage (L ε)
    exact convexOn_sum hs fun ε _ ↦ (hF.comp_linearMap (L ε)).subset (Set.iInter_subset _ ε) hs
  have hmem : α ∈ convexHull ℝ (Set.univ.pi fun _ : ι ↦ ({-1, 1} : Set ℝ)) :=
    mem_convexHull_pi fun i _ ↦ by
      rw [convexHull_pair, segment_eq_Icc (by norm_num)]
      exact Set.mem_Icc.2 (abs_le.1 (hα i))
  obtain ⟨u, hu, hle⟩ := hconv.exists_ge_of_mem_convexHull (fun u hu ↦ Set.mem_iInter.2 fun ε ↦ by
    obtain ⟨η, hη⟩ := hvertex hu
    simpa only [Set.mem_preimage, hη] using hx (ε * η)) hmem
  obtain ⟨η, hη⟩ := hvertex hu
  simp only [hη, hL] at hle
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right
    (hle.trans_eq (Equiv.sum_comp (Equiv.mulRight η) fun ε ↦ F fun i ↦ ε i • x i))
    (Nat.cast_nonneg _)

/-- **Contraction principle for a convex function of a signed sum.** For a convex function `F` on a
real vector space and `|α i| ≤ 1`, the average of `F (∑ i, εᵢ (αᵢ xᵢ))` over the signs is at most
that of `F (∑ i, εᵢ xᵢ)`. It is enough that `F` is convex on a set that contains the signed sums
`∑ i, εᵢ xᵢ`. -/
theorem _root_.ConvexOn.expect_sum_units_smul_smul_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {F : E → ℝ} (hF : ConvexOn ℝ s F) {x : ι → E}
    (hx : ∀ ε : ι → ℤˣ, ∑ i, ε i • x i ∈ s) {α : ι → ℝ} (hα : ∀ i, |α i| ≤ 1) :
    𝔼 ε : ι → ℤˣ, F (∑ i, ε i • α i • x i) ≤ 𝔼 ε : ι → ℤˣ, F (∑ i, ε i • x i) := by
  have h := (hF.comp_linearMap (∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i))
    |>.expect_units_smul_smul_le (x := x) (by simpa using hx) hα
  simpa using h

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Convex Rademacher contraction principle.** For any convex nondecreasing function `Φ` on
`[0, ∞)` and real coefficients satisfying `∀ i, |α i| ≤ M`, the average of
`Φ ‖∑ i, εᵢ (αᵢ xᵢ)‖` is at most that of `Φ (M * ‖∑ i, εᵢ xᵢ‖)`. -/
theorem _root_.ConvexOn.expect_map_norm_sum_smul_le [NormedSpace ℝ E] {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    {α : ι → ℝ} {M : ℝ} (hα : ∀ i, |α i| ≤ M) (x : ι → E) :
    𝔼 ε : ι → ℤˣ, Φ ‖∑ i, ε i • (α i • x i)‖ ≤
      𝔼 ε : ι → ℤˣ, Φ (M * ‖∑ i, ε i • x i‖) := by
  rcases isEmpty_or_nonempty ι with hι | hne
  · simp
  obtain ⟨i₀⟩ := hne
  have hM : 0 ≤ M := (abs_nonneg (α i₀)).trans (hα i₀)
  have hα' (i : ι) : M * (α i / M) = α i :=
    mul_div_cancel_of_imp' fun h ↦ abs_nonpos_iff.1 (h ▸ hα i)
  have h0 (y : E) : M * ‖y‖ ∈ Set.Ici 0 := Set.mem_Ici.2 (mul_nonneg hM (norm_nonneg y))
  have hF : ConvexOn ℝ Set.univ fun y : E ↦ Φ (M * ‖y‖) := by
    simpa only [Function.comp_def, smul_eq_mul] using
      hΦ_conv.comp_of_mapsTo (convexOn_univ_norm.smul hM) hΦ_mono fun y _ ↦ h0 y
  have h := hF.expect_sum_units_smul_smul_le (x := x) (α := fun i ↦ α i / M)
    (fun _ ↦ Set.mem_univ _) fun i ↦ by
      rw [abs_div, abs_of_nonneg hM]
      exact div_le_one_of_le₀ (hα i) hM
  refine le_of_eq_of_le (expect_congr rfl fun ε _ ↦ ?_) h
  rw [← norm_smul_of_nonneg hM, smul_sum]
  exact congrArg (Φ ‖·‖) (sum_congr rfl fun i _ ↦ by rw [smul_comm M (ε i), smul_smul, hα' i])

/-- **Kahane–Khintchine contraction principle** in `L¹`: if `∀ i, |α i| ≤ M`, then
`𝔼_ε ‖∑ i, εᵢ (αᵢ xᵢ)‖ ≤ M * 𝔼_ε ‖∑ i, εᵢ xᵢ‖`. -/
theorem expect_norm_sum_smul_le [NormedSpace ℝ E] {α : ι → ℝ} {M : ℝ} (hα : ∀ i, |α i| ≤ M)
    (x : ι → E) :
    𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • (α i • x i)‖ ≤ M * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • x i‖ := by
  simpa [mul_expect] using
    (convexOn_id (convex_Ici 0)).expect_map_norm_sum_smul_le monotoneOn_id hα x

/-- **`L¹` contraction principle** written with the `ℓ^∞` norm `‖WithLp.toLp ∞ α‖`. -/
theorem expect_norm_sum_smul_le_norm_toLp_top [NormedSpace ℝ E] (α : ι → ℝ) (x : ι → E) :
    𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • (α i • x i)‖ ≤
      ‖WithLp.toLp ∞ α‖ * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • x i‖ :=
  expect_norm_sum_smul_le (fun i ↦ PiLp.norm_apply_le (WithLp.toLp ∞ α) i) x

/-- **Kahane–Khintchine contraction principle** for `K_p` (`1 ≤ p`): if `∀ i, |α i| ≤ M`, then
`K_p(αᵢ • xᵢ) ≤ M * K_p(x)`. -/
theorem rademacherMoment_smul_le [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) {α : ι → ℝ} {M : ℝ}
    (hα : ∀ i, |α i| ≤ M) (x : ι → E) :
    rademacherMoment p (fun i ↦ α i • x i) ≤ M * rademacherMoment p x := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  rcases isEmpty_or_nonempty ι with hι | hne
  · simp [rademacherMoment_of_isEmpty hp₀.ne']
  obtain ⟨i₀⟩ := hne
  have hM : 0 ≤ M := (abs_nonneg (α i₀)).trans (hα i₀)
  refine rademacherMoment_le_of_rpow_le hp₀ (mul_nonneg hM (rademacherMoment_nonneg p x)) ?_
  have hconv := (convexOn_rpow hp).expect_map_norm_sum_smul_le
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hp₀.le) hα x
  refine hconv.trans_eq ?_
  simp_rw [Real.mul_rpow hM (norm_nonneg _), ← mul_expect, ← rademacherMoment_rpow]
  rw [← Real.mul_rpow hM (rademacherMoment_nonneg p x)]

/-- **`K_p` contraction principle** (`1 ≤ p`) written with `‖WithLp.toLp ∞ α‖`. -/
theorem rademacherMoment_smul_le_norm_toLp_top [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    (α : ι → ℝ) (x : ι → E) :
    rademacherMoment p (fun i ↦ α i • x i) ≤ ‖WithLp.toLp ∞ α‖ * rademacherMoment p x :=
  rademacherMoment_smul_le hp (fun i ↦ PiLp.norm_apply_le (WithLp.toLp ∞ α) i) x

/-- **Contraction principle for `rademacherSecondMoment`**: if `∀ i, |α i| ≤ M`, then
`R₂(αᵢ • xᵢ) ≤ M * R₂(x)`. -/
theorem rademacherSecondMoment_smul_le [NormedSpace ℝ E] {α : ι → ℝ} {M : ℝ}
    (hα : ∀ i, |α i| ≤ M) (x : ι → E) :
    rademacherSecondMoment (fun i ↦ α i • x i) ≤ M * rademacherSecondMoment x := by
  simpa [rademacherMoment_two] using rademacherMoment_smul_le one_le_two hα x

/-- **Contraction principle for `rademacherSecondMoment`** written with `‖WithLp.toLp ∞ α‖`. -/
theorem rademacherSecondMoment_smul_le_norm_toLp_top [NormedSpace ℝ E] (α : ι → ℝ) (x : ι → E) :
    rademacherSecondMoment (fun i ↦ α i • x i) ≤
      ‖WithLp.toLp ∞ α‖ * rademacherSecondMoment x :=
  rademacherSecondMoment_smul_le (fun i ↦ PiLp.norm_apply_le (WithLp.toLp ∞ α) i) x

/-- Setting coordinates not satisfying `P` to zero does not increase `rademacherMoment p` for
`1 ≤ p` in a real normed space. -/
theorem rademacherMoment_ite_zero_le [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) (P : ι → Prop)
    [DecidablePred P] (x : ι → E) :
    rademacherMoment p (fun i ↦ if P i then x i else 0) ≤ rademacherMoment p x := by
  have h := rademacherMoment_smul_le hp (α := fun i ↦ if P i then (1 : ℝ) else 0) (M := 1)
    (fun i ↦ by split_ifs <;> norm_num) x
  simpa [ite_smul] using h

/-- **Deleting terms at a positive exponent.** For every `0 < p` in a real normed space, setting
the coordinates not satisfying `P` to zero at most doubles the `p`-th power of
`rademacherMoment p`. For `1 ≤ p` the factor `2` can be dropped
(`TauCeti.rademacherMoment_ite_zero_le`). -/
theorem rademacherMoment_ite_zero_rpow_le_two_mul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (P : ι → Prop) [DecidablePred P] (x : ι → E) :
    rademacherMoment p (fun i ↦ if P i then x i else 0) ^ p ≤ 2 * rademacherMoment p x ^ p := by
  -- Write `U` for the kept part and `V` for the deleted part of a signed sum. Since
  -- `2 U = (U + V) + (U - V)`, `‖U‖ ^ p ≤ ‖U + V‖ ^ p + ‖U - V‖ ^ p`, and flipping the deleted
  -- signs by `δ` exchanges `U + V` and `U - V`.
  let δ : ι → ℤˣ := fun i ↦ if P i then 1 else -1
  have hpt (ε : ι → ℤˣ) : ‖∑ i, ε i • (if P i then x i else 0)‖ ^ p ≤
      ‖∑ i, ε i • x i‖ ^ p + ‖∑ i, ε i • δ i • x i‖ ^ p := by
    set U := ∑ i, ε i • (if P i then x i else 0)
    set V := ∑ i, ε i • (if P i then 0 else x i)
    have hx : ∑ i, ε i • x i = U + V := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hδ : ∑ i, ε i • δ i • x i = U - V := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp [δ, *]
    -- `2 ‖U‖ ≤ ‖U + V‖ + ‖U - V‖`, so `‖U‖` is at most the larger of the two norms.
    have h2 : 2 * ‖U‖ ≤ ‖U + V‖ + ‖U - V‖ := by
      have h := norm_add_le (U + V) (U - V)
      rwa [add_add_sub_cancel, ← two_smul ℝ U, norm_smul, Real.norm_two] at h
    rw [hx, hδ]
    rcases le_total ‖U + V‖ ‖U - V‖ with h | h
    · exact (Real.rpow_le_rpow (norm_nonneg _) (by linarith) hp.le).trans
        (le_add_of_nonneg_left (by positivity))
    · exact (Real.rpow_le_rpow (norm_nonneg _) (by linarith) hp.le).trans
        (le_add_of_nonneg_right (by positivity))
  have hflip : rademacherMoment p x ^ p = 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • δ i • x i‖ ^ p := by
    rw [← rademacherMoment_units_smul δ p x, rademacherMoment_rpow]
  rw [rademacherMoment_rpow, two_mul]
  nth_rw 2 [hflip]
  rw [rademacherMoment_rpow, ← expect_add_distrib]
  exact expect_le_expect fun ε _ ↦ hpt ε

/-- **Contraction principle for `RCLike` coefficients** (`1 ≤ p`): for real signs and
coefficients `c i` in an `RCLike` field with `‖c i‖ ≤ M`, `K_p(cᵢ • xᵢ) ≤ 2 * M * K_p(x)`. -/
theorem rademacherMoment_smul_le_two_mul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {p : ℝ} (hp : 1 ≤ p) {c : ι → 𝕜} {M : ℝ}
    (hc : ∀ i, ‖c i‖ ≤ M) (x : ι → E) :
    rademacherMoment p (fun i ↦ c i • x i) ≤ 2 * M * rademacherMoment p x := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [rademacherMoment_of_isEmpty hp₀]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hc i₀)
  have hsplit : (fun i ↦ c i • x i) =
      (fun i ↦ RCLike.re (c i) • x i) + fun i ↦ RCLike.im (c i) • ((RCLike.I : 𝕜) • x i) := by
    ext i
    conv_lhs => rw [← RCLike.re_add_im (c i)]
    rw [Pi.add_apply, add_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜) (RCLike.re _),
      RCLike.real_smul_eq_coe_smul (K := 𝕜) (RCLike.im _)]
  have hI : rademacherMoment p (fun i ↦ (RCLike.I : 𝕜) • x i) ≤ rademacherMoment p x := by
    rw [rademacherMoment_smul hp₀]
    exact mul_le_of_le_one_left (rademacherMoment_nonneg p x) RCLike.norm_I_le_one
  rw [hsplit]
  calc _ ≤ rademacherMoment p (fun i ↦ RCLike.re (c i) • x i) +
        rademacherMoment p (fun i ↦ RCLike.im (c i) • ((RCLike.I : 𝕜) • x i)) :=
        rademacherMoment_add_le hp _ _
    _ ≤ M * rademacherMoment p x + M * rademacherMoment p fun i ↦ (RCLike.I : 𝕜) • x i :=
        add_le_add (rademacherMoment_smul_le hp (fun i ↦ (RCLike.abs_re_le_norm _).trans (hc i)) x)
          (rademacherMoment_smul_le hp (fun i ↦ (RCLike.abs_im_le_norm _).trans (hc i)) _)
    _ ≤ M * rademacherMoment p x + M * rademacherMoment p x := by gcongr
    _ = 2 * M * rademacherMoment p x := by ring

end Contraction

/-! ### Finite truncations of an arbitrary indexed family -/

section Truncation

variable {α E : Type*} [DecidableEq α] [SeminormedAddCommGroup E]

/-- For `1 ≤ p` in a real normed space, the Rademacher `p`-th moment of the finite truncations
`s ↦ K_p(x|_s)` is monotone with respect to inclusion `s ⊆ t`. -/
theorem rademacherMoment_subtype_monotone [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) (x : α → E) :
    Monotone (fun s : Finset α ↦ rademacherMoment p (fun i : s ↦ x i)) := fun s t hst ↦ by
  dsimp only
  rw [rademacherMoment_subtype_eq_ite hst p x]
  exact rademacherMoment_ite_zero_le hp (fun j : t ↦ (j : α) ∈ s) (fun j : t ↦ x j)

/-- For `0 < p` in a real normed space and `s ⊆ t`, restricting a family from `t` to `s` at most
doubles the `p`-th power of `rademacherMoment p`. For `1 ≤ p` the restriction does not increase
it (`TauCeti.rademacherMoment_subtype_monotone`). -/
theorem rademacherMoment_subtype_rpow_le_two_mul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    {s t : Finset α} (hst : s ⊆ t) (x : α → E) :
    rademacherMoment p (fun i : s ↦ x i) ^ p ≤ 2 * rademacherMoment p (fun i : t ↦ x i) ^ p := by
  rw [rademacherMoment_subtype_eq_ite hst p x]
  exact rademacherMoment_ite_zero_rpow_le_two_mul hp (fun j : t ↦ (j : α) ∈ s) (fun j : t ↦ x j)

/-- On a finite index type, restricting to `s : Finset α` does not increase `rademacherMoment p`
when `1 ≤ p` in a real normed space. -/
theorem rademacherMoment_subtype_le [Fintype α] [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    (s : Finset α) (x : α → E) :
    rademacherMoment p (fun i : s ↦ x i) ≤ rademacherMoment p x :=
  (rademacherMoment_subtype_monotone hp x (subset_univ s)).trans_eq
    (rademacherMoment_subtype_univ p x)

/-- On a finite index type and for `1 ≤ p` in a real normed space, the supremum of the finite
truncations `s ↦ K_p(x|_s)` equals `rademacherMoment p x`. -/
theorem ciSup_rademacherMoment_subtype_eq [Fintype α] [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    (x : α → E) :
    (⨆ s : Finset α, rademacherMoment p (fun i : s ↦ x i)) = rademacherMoment p x :=
  le_antisymm (ciSup_le fun s ↦ rademacherMoment_subtype_le hp s x)
    ((rademacherMoment_subtype_univ p x).symm.trans_le
      (le_ciSup (f := fun s : Finset α ↦ rademacherMoment p (fun i : s ↦ x i))
        (Set.toFinite _).bddAbove (univ : Finset α)))

/-- For `1 ≤ p` and `s ⊆ t`, the difference between the Rademacher `p`-th moments on `t` and `s`
is bounded by the Rademacher `p`-th moment on `t \ s`. -/
theorem abs_rademacherMoment_subtype_sub_le {p : ℝ} (hp : 1 ≤ p) {s t : Finset α} (hst : s ⊆ t)
    (x : α → E) :
    |rademacherMoment p (fun i : t ↦ x i) - rademacherMoment p (fun i : s ↦ x i)| ≤
      rademacherMoment p (fun i : (t \ s : Finset α) ↦ x i) := by
  rw [rademacherMoment_subtype_eq_ite hst p x,
    rademacherMoment_subtype_eq_ite sdiff_subset p x]
  refine (abs_rademacherMoment_sub_le hp _ _).trans_eq ?_
  congr 1; ext j
  by_cases hj : (j : α) ∈ s <;> simp [hj, j.property]

/-- If the finite truncations `s ↦ K_p(x|_s)` (`1 ≤ p`) are bounded above in a real normed space,
they converge along `Filter.atTop` to their supremum. -/
theorem tendsto_rademacherMoment_subtype_atTop_ciSup [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    (x : α → E)
    (hbdd : BddAbove (Set.range fun s : Finset α ↦ rademacherMoment p (fun i : s ↦ x i))) :
    Tendsto (fun s : Finset α ↦ rademacherMoment p (fun i : s ↦ x i)) atTop
      (𝓝 (⨆ s : Finset α, rademacherMoment p (fun i : s ↦ x i))) :=
  tendsto_atTop_ciSup (rademacherMoment_subtype_monotone hp x) hbdd

/-- If `∑' i, ‖x i‖` converges, the finite truncations `s ↦ K_p(x|_s)` (`1 ≤ p`) converge along
`Filter.atTop` to their supremum in any real normed space. -/
theorem tendsto_rademacherMoment_subtype_of_summable_norm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    {x : α → E} (hx : Summable fun i ↦ ‖x i‖) :
    Tendsto (fun s : Finset α ↦ rademacherMoment p (fun i : s ↦ x i)) atTop
      (𝓝 (⨆ s : Finset α, rademacherMoment p (fun i : s ↦ x i))) := by
  refine tendsto_rademacherMoment_subtype_atTop_ciSup hp x ⟨∑' i, ‖x i‖, ?_⟩
  rintro _ ⟨s, rfl⟩
  calc rademacherMoment p (fun i : s ↦ x i)
      ≤ ∑ i : s, ‖x i‖ := rademacherMoment_le_sum_norm (zero_lt_one.trans_le hp) _
    _ = ∑ i ∈ s, ‖x i‖ := s.sum_coe_sort (fun i ↦ ‖x i‖)
    _ ≤ ∑' i, ‖x i‖ := hx.sum_le_tsum s fun _ _ ↦ norm_nonneg _

end Truncation

end TauCeti
