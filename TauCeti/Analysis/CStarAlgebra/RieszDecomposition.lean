/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Algebra.Order.Star.Unitization
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Riesz decomposition in C⋆-algebras

If `y * star y ≤ ∑ i, star (z i) * z i` in a (possibly nonunital) C⋆-algebra, then `star y * y`
splits as a sum `∑ i, star (v i) * v i` in which each `v i` lies in the closure of the right
"ideal" `z i * A` (`TauCeti.CStarAlgebra.exists_star_mul_self_eq_sum_of_mul_star_le`). For a
positive `x ≤ ∑ i, star (z i) * z i` this says `x = ∑ i, star (v i) * v i` with `v i` in the
closure of `z i * A` (`TauCeti.CStarAlgebra.exists_eq_sum_star_mul_self_of_le`). In particular,
`v i` is fixed by every left multiplication fixing `z i`: if `e * z i = z i` then `e * v i = v i`.

This is the C⋆-algebraic Riesz decomposition, used for instance to show that the Pedersen ideal
is hereditary: an element dominated by finitely many elements with left units in an ideal is a sum
of elements `star v * v` with `v` in that ideal.

The elements `v i` are the limits, as `δ → 0`, of `z i * (δ + s) ^ (-1/2) * y`, where
`s = ∑ i, star (z i) * z i` and the inverse square root is computed in the unitization. The key
estimate is `TauCeti.CStarAlgebra.norm_star_mul_mul_le_of_mul_star_le`: if `y * star y ≤ s`, the
norm of `star y * (star E * E) * y` is at most that of `E * s * star E`.

## Main declarations

* `TauCeti.CStarAlgebra.norm_star_mul_mul_le_of_mul_star_le`: comparing
  `star y * (star E * E) * y` with `E * s * star E` when `y * star y ≤ s`.
* `TauCeti.CStarAlgebra.exists_star_mul_self_eq_sum_of_mul_star_le` and
  `TauCeti.CStarAlgebra.exists_eq_sum_star_mul_self_of_le`: the Riesz decomposition.

## References

* G. K. Pedersen, *C⋆-Algebras and their Automorphism Groups*, Section 1.4.
-/

public section

open Filter Topology
open scoped ComplexOrder

namespace TauCeti.CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If `y * star y ≤ s`, then for every `E` the norm of `star y * (star E * E) * y` is at most
the norm of `E * s * star E`. -/
theorem norm_star_mul_mul_le_of_mul_star_le {y s : A} (E : A) (h : y * star y ≤ s) :
    ‖star y * (star E * E) * y‖ ≤ ‖E * s * star E‖ := by
  have h₁ : star y * (star E * E) * y = star (E * y) * (E * y) := by
    rw [star_mul]
    noncomm_ring
  have h₂ : E * y * star (E * y) = E * (y * star y) * star E := by
    rw [star_mul]
    noncomm_ring
  rw [h₁, CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star, h₂]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (star_right_conjugate_le_conjugate h E)
    (star_right_conjugate_nonneg (mul_star_self_nonneg y) E)

section Unital

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The function `t ↦ (δ + t) ^ (-1/2)`, whose functional calculus at `s` gives the inverse
square root of `δ + s`. -/
private noncomputable def invSqrtAdd (δ : ℝ) (t : ℝ) : ℝ := (√(δ + t))⁻¹

private theorem invSqrtAdd_pos {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) : 0 < invSqrtAdd δ t :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

private theorem continuousOn_invSqrtAdd {δ : ℝ} (hδ : 0 < δ) {s : B} (hs : 0 ≤ s) :
    ContinuousOn (invSqrtAdd δ) (spectrum ℝ s) := by
  unfold invSqrtAdd
  exact ContinuousOn.inv₀ (by fun_prop)
    fun t ht => (Real.sqrt_pos.mpr (by linarith [spectrum_nonneg_of_nonneg hs ht])).ne'

/-- For `t ≥ 0`, `t * (δ + t) ^ (-1/2)` lies within `√δ` of `√t`. -/
private theorem abs_mul_invSqrtAdd_sub_sqrt_le {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    |t * invSqrtAdd δ t - √t| ≤ √δ := by
  have hr : 0 < √(δ + t) := Real.sqrt_pos.mpr (by linarith)
  have hqr : √t ≤ √(δ + t) := Real.sqrt_le_sqrt (by linarith)
  have hrqd : √(δ + t) ≤ √t + √δ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ht, Real.sq_sqrt hδ.le, Real.sqrt_nonneg t, Real.sqrt_nonneg δ]
  have ht' : t = √t * √t := (Real.mul_self_sqrt ht).symm
  have hq := Real.sqrt_nonneg t
  rw [invSqrtAdd, ← div_eq_mul_inv, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hr]
    nlinarith [Real.sqrt_nonneg δ]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hr]
    nlinarith [Real.sqrt_nonneg δ]

/-- For `t ≥ 0`, `|t * ((δ + t) ^ (-1/2) - (δ' + t) ^ (-1/2))| ≤ √δ + √δ'`. -/
private theorem abs_mul_invSqrtAdd_sub_le {δ δ' t : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (ht : 0 ≤ t) :
    |t * (invSqrtAdd δ t - invSqrtAdd δ' t)| ≤ √δ + √δ' :=
  calc |t * (invSqrtAdd δ t - invSqrtAdd δ' t)|
      = |(t * invSqrtAdd δ t - √t) - (t * invSqrtAdd δ' t - √t)| := by ring_nf
    _ ≤ |t * invSqrtAdd δ t - √t| + |t * invSqrtAdd δ' t - √t| := abs_sub _ _
    _ ≤ √δ + √δ' :=
      add_le_add (abs_mul_invSqrtAdd_sub_sqrt_le hδ ht) (abs_mul_invSqrtAdd_sub_sqrt_le hδ' ht)

/-- The functional calculus of `invSqrtAdd δ` at a positive `s` is the inverse square root of
`δ + s`: `D * s * D + δ • (D * D) = 1`. -/
private theorem cfc_invSqrtAdd_mul_add {δ : ℝ} (hδ : 0 < δ) {s : B} (hs : 0 ≤ s) :
    cfc (invSqrtAdd δ) s * s * cfc (invSqrtAdd δ) s +
      δ • (cfc (invSqrtAdd δ) s * cfc (invSqrtAdd δ) s) = 1 := by
  have hf := continuousOn_invSqrtAdd hδ hs
  have h1 : cfc (invSqrtAdd δ) s * s * cfc (invSqrtAdd δ) s =
      cfc (fun t => invSqrtAdd δ t * t * invSqrtAdd δ t) s := by
    rw [cfc_mul _ _ s (by fun_prop) hf, cfc_mul _ _ s hf (by fun_prop), cfc_id' ℝ s]
  have h2 : cfc (fun t => invSqrtAdd δ t * t * invSqrtAdd δ t +
      δ • (invSqrtAdd δ t * invSqrtAdd δ t)) s =
      cfc (fun t => invSqrtAdd δ t * t * invSqrtAdd δ t) s +
        δ • (cfc (invSqrtAdd δ) s * cfc (invSqrtAdd δ) s) := by
    rw [cfc_add s _ _ (by fun_prop) (by fun_prop), cfc_smul δ _ s (by fun_prop),
      cfc_mul _ _ s hf hf]
  rw [h1, ← h2, ← cfc_const_one ℝ s]
  refine cfc_congr fun t ht => ?_
  have ht0 := spectrum_nonneg_of_nonneg hs ht
  have hpos : 0 < δ + t := by linarith
  simp only [invSqrtAdd, smul_eq_mul]
  have h2 : (√(δ + t))⁻¹ * (√(δ + t))⁻¹ = (δ + t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  calc (√(δ + t))⁻¹ * t * (√(δ + t))⁻¹ + δ * ((√(δ + t))⁻¹ * (√(δ + t))⁻¹)
      = (t + δ) * ((√(δ + t))⁻¹ * (√(δ + t))⁻¹) := by ring
    _ = 1 := by rw [h2, add_comm t δ, mul_inv_cancel₀ hpos.ne']

/-- Writing `D = (δ + s) ^ (-1/2)`, the element `star y * (D * s * D) * y` lies within `δ` of
`star y * y` when `y * star y ≤ s`. -/
private theorem norm_star_mul_self_sub_le {δ : ℝ} (hδ : 0 < δ) {s y : B} (hs : 0 ≤ s)
    (hy : y * star y ≤ s) :
    ‖star y * y - star y * (cfc (invSqrtAdd δ) s * s * cfc (invSqrtAdd δ) s) * y‖ ≤ δ := by
  set D := cfc (invSqrtAdd δ) s
  have hD : IsSelfAdjoint D := cfc_predicate _ _
  have hf := continuousOn_invSqrtAdd hδ hs
  have hsub : star y * y - star y * (D * s * D) * y = δ • (star y * (D * D) * y) := by
    have h1 := cfc_invSqrtAdd_mul_add hδ hs
    rw [← eq_sub_iff_add_eq'] at h1
    rw [← smul_mul_assoc, ← mul_smul_comm, h1]
    noncomm_ring
  -- `‖D * s * D‖ ≤ 1`, since `D * s * D = cfc (t ↦ t / (δ + t)) s`.
  have hDsD : ‖D * s * D‖ ≤ 1 := by
    have : D * s * D = cfc (fun t => invSqrtAdd δ t * t * invSqrtAdd δ t) s := by
      rw [cfc_mul _ _ s (by fun_prop) hf, cfc_mul _ _ s hf (by fun_prop), cfc_id' ℝ s]
    rw [this]
    refine norm_cfc_le zero_le_one fun t ht => ?_
    have ht0 := spectrum_nonneg_of_nonneg hs ht
    have hpos : 0 < δ + t := by linarith
    have h2 : invSqrtAdd δ t * t * invSqrtAdd δ t = t / (δ + t) := by
      simp only [invSqrtAdd]
      rw [mul_comm _ t, mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, div_eq_mul_inv]
    rw [h2, Real.norm_of_nonneg (by positivity), div_le_one hpos]
    linarith
  rw [hsub, norm_smul, Real.norm_of_nonneg hδ.le]
  calc δ * ‖star y * (D * D) * y‖ ≤ δ * ‖D * s * D‖ :=
        mul_le_mul_of_nonneg_left (by simpa only [hD.star_eq] using
          norm_star_mul_mul_le_of_mul_star_le D hy) hδ.le
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hDsD hδ.le
    _ = δ := mul_one δ

/-- Writing `D δ = (δ + s) ^ (-1/2)`, the elements `z * D δ * y` satisfy
`‖z * D δ * y - z * D δ' * y‖ ≤ √δ + √δ'` when `star z * z ≤ s` and `y * star y ≤ s`. -/
private theorem norm_mul_sub_mul_mul_le {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') {s y z : B}
    (hs : 0 ≤ s) (hy : y * star y ≤ s) (hz : star z * z ≤ s) :
    ‖z * (cfc (invSqrtAdd δ) s - cfc (invSqrtAdd δ') s) * y‖ ≤ √δ + √δ' := by
  have hf := continuousOn_invSqrtAdd hδ hs
  have hf' := continuousOn_invSqrtAdd hδ' hs
  set g : ℝ → ℝ := fun t => invSqrtAdd δ t - invSqrtAdd δ' t
  have hg : ContinuousOn g (spectrum ℝ s) := hf.sub hf'
  set G := cfc g s
  have hG : cfc (invSqrtAdd δ) s - cfc (invSqrtAdd δ') s = G := (cfc_sub _ _ s hf hf').symm
  have hGsa : IsSelfAdjoint G := cfc_predicate _ _
  -- `G * s * G = E * E` for the self-adjoint `E = cfc (t ↦ √t * g t) s`.
  set E := cfc (fun t => √t * g t) s
  have hEsa : IsSelfAdjoint E := cfc_predicate _ _
  have hGsG : G * s * G = E * E := by
    have h1 : G * s * G = cfc (fun t => g t * t * g t) s := by
      rw [cfc_mul (fun t => g t * t) g s (by fun_prop) hg, cfc_mul g (fun t => t) s hg,
        cfc_id' ℝ s]
    rw [h1, ← cfc_mul (fun t => √t * g t) (fun t => √t * g t) s (by fun_prop) (by fun_prop)]
    refine cfc_congr fun t ht => ?_
    have := Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hs ht)
    linear_combination (g t * g t) * this.symm
  -- `‖E * s * E‖ ≤ (√δ + √δ') ^ 2`, since `E * s * E = cfc (t ↦ (t * g t) ^ 2) s`.
  have hEsE : ‖E * s * E‖ ≤ (√δ + √δ') ^ 2 := by
    have : E * s * E = cfc (fun t => (√t * g t) * t * (√t * g t)) s := by
      rw [cfc_mul (fun t => √t * g t * t) (fun t => √t * g t) s (by fun_prop) (by fun_prop),
        cfc_mul (fun t => √t * g t) (fun t => t) s (by fun_prop), cfc_id' ℝ s]
    rw [this]
    refine norm_cfc_le (by positivity) fun t ht => ?_
    have ht0 := spectrum_nonneg_of_nonneg hs ht
    have heq : (√t * g t) * t * (√t * g t) = (t * g t) ^ 2 := by
      have := Real.mul_self_sqrt ht0
      linear_combination (t * g t * g t) * this
    rw [heq, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_mul_invSqrtAdd_sub_le hδ hδ' ht0) 2
  -- Compare `‖z * G * y‖ ^ 2 = ‖star y * (G * (star z * z) * G) * y‖` with `‖E * s * E‖`.
  have hsq : ‖z * G * y‖ ^ 2 ≤ (√δ + √δ') ^ 2 := by
    have h1 : ‖z * G * y‖ ^ 2 = ‖star y * (G * (star z * z) * G) * y‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, star_mul, star_mul, hGsa.star_eq]
      noncomm_ring
    have hle : star y * (G * (star z * z) * G) * y ≤ star y * (E * E) * y := by
      rw [← hGsG]
      exact star_left_conjugate_le_conjugate (hGsa.conjugate_le_conjugate hz) y
    have hnn : 0 ≤ star y * (G * (star z * z) * G) * y :=
      star_left_conjugate_nonneg (hGsa.conjugate_nonneg (star_mul_self_nonneg z)) y
    have hE := norm_star_mul_mul_le_of_mul_star_le E hy
    rw [hEsa.star_eq] at hE
    rw [h1]
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hnn).trans (hE.trans hEsE)
  rw [hG]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end Unital

/-- The approximants of the Riesz decomposition: if `y * star y ≤ ∑ i, star (z i) * z i`, there
are `c δ` such that the `z i * c δ` are Cauchy as `δ → 0` and
`∑ i, star (z i * c δ) * (z i * c δ)` lies within `δ` of `star y * y`. Here
`z i * c δ = z i * (δ + s) ^ (-1/2) * y` with `s = ∑ i, star (z i) * z i`, computed in the
unitization. -/
private theorem exists_riesz_approximants {ι : Type*} [Fintype ι] {y : A} {z : ι → A}
    (h : y * star y ≤ ∑ i, star (z i) * z i) :
    ∃ c : ℝ → A, (∀ i δ δ', 0 < δ → 0 < δ' → dist (z i * c δ) (z i * c δ') ≤ √δ + √δ') ∧
      ∀ δ, 0 < δ → ‖star y * y - ∑ i, star (z i * c δ) * (z i * c δ)‖ ≤ δ := by
  have hinr (f : ι → A) : ((∑ i, f i : A) : Unitization ℂ A) = ∑ i, (f i : Unitization ℂ A) :=
    by simp only [← Unitization.inrNonUnitalStarAlgHom_apply ℂ, map_sum]
  set s : Unitization ℂ A := ∑ i, star (z i : Unitization ℂ A) * (z i : Unitization ℂ A)
    with hs_def
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
  have hy : (y : Unitization ℂ A) * star (y : Unitization ℂ A) ≤ s := by
    simpa only [Unitization.inr_mul, Unitization.inr_star, hinr] using
      (Unitization.inr_le_inr_iff ℂ).mpr h
  set D : ℝ → Unitization ℂ A := fun δ => cfc (invSqrtAdd δ) s
  -- `D δ * y` lies in `A`: it is `c δ`.
  set c : ℝ → A := fun δ => (D δ).fst • y + (D δ).snd * y
  have hc (δ : ℝ) : D δ * (y : Unitization ℂ A) = (c δ : Unitization ℂ A) := by
    ext <;> simp [c]
  have ha (i : ι) (δ : ℝ) : ((z i * c δ : A) : Unitization ℂ A) = z i * D δ * y := by
    rw [Unitization.inr_mul, mul_assoc, hc]
  refine ⟨c, fun i δ δ' hδ hδ' => ?_, fun δ hδ => ?_⟩
  · rw [← Unitization.dist_inr (𝕜 := ℂ), dist_eq_norm, ha, ha, ← sub_mul, ← mul_sub]
    exact norm_mul_sub_mul_mul_le hδ hδ' hs hy (Finset.single_le_sum
      (f := fun i => star (z i : Unitization ℂ A) * (z i : Unitization ℂ A))
      (fun _ _ => star_mul_self_nonneg _) (Finset.mem_univ i))
  -- `∑ i, star (z i * c δ) * (z i * c δ) = star y * (D δ * s * D δ) * y`.
  have hterm (i : ι) : ((star (z i * c δ) * (z i * c δ) : A) : Unitization ℂ A) =
      star (y : Unitization ℂ A) * (D δ * (star (z i : Unitization ℂ A) * z i) * D δ) * y := by
    rw [Unitization.inr_mul, Unitization.inr_star, ha, star_mul, star_mul,
      (cfc_predicate _ _ : IsSelfAdjoint (D δ)).star_eq]
    noncomm_ring
  have hsum : ((star y * y - ∑ i, star (z i * c δ) * (z i * c δ) : A) : Unitization ℂ A) =
      star (y : Unitization ℂ A) * y - star (y : Unitization ℂ A) * (D δ * s * D δ) * y := by
    rw [Unitization.inr_sub, hinr, Finset.sum_congr rfl fun i _ => hterm i,
      Unitization.inr_mul, Unitization.inr_star, hs_def]
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← Unitization.norm_inr (𝕜 := ℂ), hsum]
  exact norm_star_mul_self_sub_le hδ hs hy

/-- **Riesz decomposition.** If `y * star y ≤ ∑ i, star (z i) * z i` in a C⋆-algebra, then
`star y * y = ∑ i, star (v i) * v i` for elements `v i` in the closure of `z i * A`. -/
theorem exists_star_mul_self_eq_sum_of_mul_star_le {ι : Type*} [Fintype ι] {y : A} {z : ι → A}
    (h : y * star y ≤ ∑ i, star (z i) * z i) :
    ∃ v : ι → A, star y * y = ∑ i, star (v i) * v i ∧
      ∀ i, v i ∈ closure (Set.range (z i * ·)) := by
  obtain ⟨c, hdist, hnorm⟩ := exists_riesz_approximants h
  -- Take the limits of the approximants `z i * c (δ n)` along `δ n = 1 / (n + 1)`.
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by positivity
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy (i : ι) : CauchySeq fun n => z i * c (δ n) := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √(δ N)) (fun n m N hn hm => ?_) ?_
    · have hmono {k : ℕ} (hk : N ≤ k) : √(δ k) ≤ √(δ N) := by
        refine Real.sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity) ?_)
        exact_mod_cast Nat.add_le_add_right hk 1
      linarith [hdist i (δ n) (δ m) (hδ n) (hδ m), hmono hn, hmono hm]
    · simpa using ((Real.continuous_sqrt.tendsto 0).comp hδ_tendsto).const_mul 2
  choose v hv using fun i => cauchySeq_tendsto_of_complete (hcauchy i)
  refine ⟨v, ?_, fun i => mem_closure_of_tendsto (hv i)
    (Eventually.of_forall fun n => ⟨c (δ n), rfl⟩)⟩
  have h₁ : Tendsto (fun n => ∑ i, star (z i * c (δ n)) * (z i * c (δ n))) atTop
      (𝓝 (∑ i, star (v i) * v i)) :=
    tendsto_finsetSum _ fun i _ => (hv i).star.mul (hv i)
  have h₂ : Tendsto (fun n => ∑ i, star (z i * c (δ n)) * (z i * c (δ n))) atTop
      (𝓝 (star y * y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hδ_tendsto
    rw [norm_sub_rev]
    exact hnorm (δ n) (hδ n)
  exact tendsto_nhds_unique h₂ h₁

/-- **Riesz decomposition** for positive elements: if `0 ≤ x ≤ ∑ i, star (z i) * z i` in a
C⋆-algebra, then `x = ∑ i, star (v i) * v i` for elements `v i` in the closure of `z i * A`. -/
theorem exists_eq_sum_star_mul_self_of_le {ι : Type*} [Fintype ι] {x : A} {z : ι → A}
    (hx : 0 ≤ x) (h : x ≤ ∑ i, star (z i) * z i) :
    ∃ v : ι → A, x = ∑ i, star (v i) * v i ∧ ∀ i, v i ∈ closure (Set.range (z i * ·)) := by
  have hsa : IsSelfAdjoint (CFC.sqrt x) := (CFC.sqrt_nonneg x).isSelfAdjoint
  have hxx : CFC.sqrt x * CFC.sqrt x = x := CFC.sqrt_mul_sqrt_self x hx
  obtain ⟨v, hv, hvz⟩ := exists_star_mul_self_eq_sum_of_mul_star_le (y := CFC.sqrt x) (z := z)
    (by rwa [hsa.star_eq, hxx])
  exact ⟨v, by rwa [hsa.star_eq, hxx] at hv, hvz⟩

end TauCeti.CStarAlgebra
