/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Zonotope
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Cube mean width and the isotropic mean width bound

Let `E` be a finite-dimensional real inner product space of dimension `d = Module.finrank ℝ E` and
`m_d = TauCeti.Probability.sphereAbsMean d`.

For an orthonormal basis `b` of `E`, `{x | ∀ i, ⟪b i, x⟫ ∈ Icc (a i) (c i)}` (`a ≤ c`) is the
zonotope `∑ i, segment ℝ (a i • b i) (c i • b i)`
(`Set.setOf_forall_inner_mem_Icc_eq_sum_segment`). Hence `{x | ∀ i, |⟪b i, x⟫| ≤ r i}` (`0 ≤ r`)
has support function `∑ i, r i * |⟪b i, u⟫|` and mean width `2 * m_d * ∑ i, r i`, and the unit
cube `{x | ∀ i, |⟪b i, x⟫| ≤ 1}` has mean width `2 * d * m_d`
(`Set.meanWidth_setOf_forall_abs_inner_le_one`), giving `2`, `8 / π`, and `3` for `d = 1, 2, 3`.

If `v : ι → E` and `c : ι → ℝ` over `s : Finset ι` decompose the identity,
`∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x`, then `∑ i ∈ s, c i * ‖v i‖ ^ 2 = d`
(`TauCeti.sum_mul_norm_sq_eq_finrank`). When `0 ≤ c i` on `s`:

* Every bounded `S` satisfies `widthFunction S u ≤ ∑ i ∈ s, c i * widthFunction S (v i) *
  |⟪v i, u⟫|` and `meanWidth S ≤ m_d * ∑ i ∈ s, c i * widthFunction S (v i) * ‖v i‖`.
* Any `S` with `|⟪v i, x⟫| ≤ 1` and `1 ≤ ‖v i‖` on active indices (`0 < c i`) lies in
  `closedBall 0 √d` and satisfies `meanWidth S ≤ 2 * d * m_d`, without closedness, convexity, or
  nonemptiness assumptions on `S`.
* For nonempty `S` (or any `S` when `Nontrivial E`), `meanWidth S = 2 * d * m_d` iff
  `closure (convexHull ℝ S)` is the unit cube of an orthonormal basis; for closed convex nonempty
  `S`, `Set.meanWidth_le_of_isotropic` gives the Schechtman–Schmuckenschläger bound and Barthe's
  cube characterization of equality.

## Main statements

* `Set.realSupportFunction_sum`, `Set.setOf_forall_inner_mem_Icc_eq_sum_segment`,
  `Set.meanWidth_setOf_forall_inner_mem_Icc`, `Set.meanWidth_setOf_forall_abs_inner_le`,
  `Set.meanWidth_setOf_forall_abs_inner_le_one`: orthotopes, cubes, and their mean widths.
* `TauCeti.sum_mul_norm_sq_eq_finrank`, `TauCeti.sum_mul_norm_eq_finrank_iff`: trace identity.
* `Set.widthFunction_le_sum_mul_widthFunction_of_isotropic`,
  `Set.meanWidth_le_sum_mul_widthFunction_of_isotropic`,
  `Set.subset_closedBall_sqrt_finrank_of_isotropic`,
  `Set.meanWidth_le_two_mul_finrank_mul_sphereAbsMean_of_isotropic`: universal isotropic bounds.
* `Set.meanWidth_eq_cube_iff_closure_convexHull_eq_of_isotropic`, `Set.meanWidth_le_of_isotropic`:
  equality characterizations and the isotropic cube bound.

## References

* G. Schechtman and M. Schmuckenschläger, *A concentration inequality for harmonic measures on the
  sphere*, Oper. Theory Adv. Appl. 77, Birkhäuser, 1995, 255–273.
* F. Barthe, *An extremal property of the mean width of the simplex*, Math. Ann. 310 (1998),
  685–693.
* K. J. Böröczky, F. Fodor, and D. Hug, *The mean width of random polytopes circumscribed around a
  convex body*, J. Lond. Math. Soc. 81 (2010), 499–523, Theorem 1.1(ii).
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Module Set TauCeti.Probability
open scoped Pointwise RealInnerProductSpace

/-! ### Orthotopes and cubes of an orthonormal basis -/

namespace Set

section Orthotope

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem mem_segment_smul_iff {v : E} {a c : ℝ} (hac : a ≤ c) {y : E} :
    y ∈ segment ℝ (a • v) (c • v) ↔ ∃ t ∈ Icc a c, y = t • v := by
  refine ⟨fun ⟨p, q, hp, hq, hpq, hy⟩ ↦ ⟨p * a + q * c,
      ⟨by nlinarith [mul_le_mul_of_nonneg_left hac hq, show p * a + q * a = a by
            linear_combination hpq * a],
        by nlinarith [mul_le_mul_of_nonneg_left hac hp, show p * c + q * c = c by
            linear_combination hpq * c]⟩,
      by rw [← hy, smul_smul, smul_smul, ← add_smul]⟩, fun ⟨t, ⟨hat, htc⟩, hy⟩ ↦ ?_⟩
  subst hy
  rcases eq_or_lt_of_le hac with rfl | hlt
  · exact ⟨1, 0, zero_le_one, le_rfl, add_zero 1, by simp [le_antisymm htc hat]⟩
  · have hpos : 0 < c - a := sub_pos.2 hlt
    exact ⟨(c - t) / (c - a), (t - a) / (c - a), div_nonneg (sub_nonneg.2 htc) hpos.le,
      div_nonneg (sub_nonneg.2 hat) hpos.le, by field_simp; ring,
      by rw [smul_smul, smul_smul, ← add_smul]; congr 1; field_simp; ring⟩

private theorem mem_finset_sum_set_iff {α M : Type*} [AddCommMonoid M] (s : Finset α)
    (A : α → Set M) {x : M} :
    x ∈ ∑ i ∈ s, A i ↔ ∃ f : α → M, (∀ i ∈ s, f i ∈ A i) ∧ ∑ i ∈ s, f i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp [eq_comm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Set.mem_add]
    refine ⟨fun ⟨y, hy, z, hz, h⟩ ↦ ?_, fun ⟨f, hf, hfx⟩ ↦ ⟨f a, hf a (Finset.mem_insert_self a s),
      ∑ i ∈ s, f i, (ih (x := ∑ i ∈ s, f i)).mpr ⟨f, fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      rfl⟩, by rw [← hfx, Finset.sum_insert ha]⟩⟩
    obtain ⟨f, hf, rfl⟩ := (ih (x := z)).mp hz
    refine ⟨Function.update f a y, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ by simpa [h])
      fun his ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem his ha)]; exact hf i his, ?_⟩
    rw [Finset.sum_insert ha, Function.update_self, ← h]
    exact congrArg (y + ·) (Finset.sum_congr rfl fun i hi ↦
      Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _)

/-- The real support function is additive over finite Minkowski sums of nonempty bounded sets. -/
theorem realSupportFunction_sum {α : Type*} (s : Finset α) {A : α → Set E}
    (hne : ∀ i ∈ s, (A i).Nonempty) (hb : ∀ i ∈ s, IsBounded (A i)) (u : E) :
    realSupportFunction (∑ i ∈ s, A i) u = ∑ i ∈ s, realSupportFunction (A i) u := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ← singleton_zero,
      realSupportFunction_singleton, inner_zero_left]
  | cons a s ha ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hne hb
    have hsne := Finset.sum_induction _ Set.Nonempty (fun _ _ ↦ Nonempty.add)
      zero_nonempty hne.right
    have hsb := Finset.sum_induction _ IsBounded (fun _ _ ↦ IsBounded.add)
      (by rw [← singleton_zero]; exact isBounded_singleton) hb.right
    rw [Finset.sum_cons, Finset.sum_cons, realSupportFunction_add_of_bddAbove hne.left hsne u
      (hb.left.image_inner u).bddAbove (hsb.image_inner u).bddAbove, ih hne.right hb.right]

variable [Fintype ι]

/-- A closed orthotope aligned with an orthonormal basis `b` is the Minkowski sum of its coordinate
segments `segment ℝ (a i • b i) (c i • b i)`. -/
theorem setOf_forall_inner_mem_Icc_eq_sum_segment (b : OrthonormalBasis ι ℝ E)
    {a c : ι → ℝ} (hac : ∀ i, a i ≤ c i) :
    {x : E | ∀ i, ⟪b i, x⟫ ∈ Icc (a i) (c i)} = ∑ i, segment ℝ (a i • b i) (c i • b i) := by
  classical
  ext x; rw [mem_ofPred_eq, mem_finset_sum_set_iff]
  refine ⟨fun hx ↦ ⟨fun i ↦ ⟪b i, x⟫ • b i, fun i _ ↦
    (mem_segment_smul_iff (hac i)).mpr ⟨⟪b i, x⟫, hx i, rfl⟩, b.sum_repr' x⟩, ?_⟩
  rintro ⟨f, hf, rfl⟩ i
  choose t ht hft using fun j ↦ (mem_segment_smul_iff (hac j)).mp (hf j (Finset.mem_univ j))
  have hinner : ⟪b i, ∑ j, f j⟫ = t i := by
    simp_rw [hft, inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]; simp
  exact hinner ▸ ht i

/-- A symmetric closed orthotope `{x | ∀ i, |⟪b i, x⟫| ≤ r i}` (`0 ≤ r`) is the zonotope
`∑ i, segment ℝ (-(r i • b i)) (r i • b i)`. -/
theorem setOf_forall_abs_inner_le_eq_sum_segment (b : OrthonormalBasis ι ℝ E)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    {x : E | ∀ i, |⟪b i, x⟫| ≤ r i} = ∑ i, segment ℝ (-(r i • b i)) (r i • b i) := by
  rw [show {x : E | ∀ i, |⟪b i, x⟫| ≤ r i} = {x : E | ∀ i, ⟪b i, x⟫ ∈ Icc (-r i) (r i)} by
      ext x; simp [abs_le],
    setOf_forall_inner_mem_Icc_eq_sum_segment b (fun i ↦ by linarith [hr i])]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_smul]

/-- The unit cube `{x | ∀ i, |⟪b i, x⟫| ≤ 1}` is `∑ i, segment ℝ (-b i) (b i)`. -/
theorem setOf_forall_abs_inner_le_one_eq_sum_segment (b : OrthonormalBasis ι ℝ E) :
    {x : E | ∀ i, |⟪b i, x⟫| ≤ 1} = ∑ i, segment ℝ (-b i) (b i) := by
  simpa using setOf_forall_abs_inner_le_eq_sum_segment b (r := fun _ ↦ 1) (fun _ ↦ zero_le_one)

/-- A symmetric closed orthotope `{x | ∀ i, |⟪b i, x⟫| ≤ r i}` is closed. -/
theorem isClosed_setOf_forall_abs_inner_le (b : OrthonormalBasis ι ℝ E) (r : ι → ℝ) :
    IsClosed {x : E | ∀ i, |⟪b i, x⟫| ≤ r i} := by
  rw [show {x : E | ∀ i, |⟪b i, x⟫| ≤ r i} = ⋂ i, (fun x : E ↦ |⟪b i, x⟫|) ⁻¹' Iic (r i) by
    ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (by fun_prop)

/-- A symmetric closed orthotope `{x | ∀ i, |⟪b i, x⟫| ≤ r i}` is convex. -/
theorem convex_setOf_forall_abs_inner_le (b : OrthonormalBasis ι ℝ E) (r : ι → ℝ) :
    Convex ℝ {x : E | ∀ i, |⟪b i, x⟫| ≤ r i} := fun x hx y hy p q hp hq hpq i ↦ by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc |p * ⟪b i, x⟫ + q * ⟪b i, y⟫| ≤ p * |⟪b i, x⟫| + q * |⟪b i, y⟫| := by
        simpa [abs_mul, abs_of_nonneg hp, abs_of_nonneg hq] using
          abs_add_le (p * ⟪b i, x⟫) (q * ⟪b i, y⟫)
    _ ≤ p * r i + q * r i := add_le_add (mul_le_mul_of_nonneg_left (hx i) hp)
        (mul_le_mul_of_nonneg_left (hy i) hq)
    _ = r i := by linear_combination hpq * r i

/-- A symmetric closed orthotope `{x | ∀ i, |⟪b i, x⟫| ≤ r i}` is bounded. -/
theorem isBounded_setOf_forall_abs_inner_le (b : OrthonormalBasis ι ℝ E) (r : ι → ℝ) :
    IsBounded {x : E | ∀ i, |⟪b i, x⟫| ≤ r i} :=
  (isBounded_closedBall (x := (0 : E)) (r := √(∑ i, (r i) ^ 2))).subset fun x hx ↦
    mem_closedBall_zero_iff.mpr <| Real.le_sqrt_of_sq_le <| by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
      exact Finset.sum_le_sum fun i _ ↦ by
        have hsq : ⟪b i, x⟫ ^ 2 ≤ (r i) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
        simpa only [real_inner_comm (b i) x, sq] using hsq

/-- The real support function of `{x | ∀ i, |⟪b i, x⟫| ≤ r i}` (`0 ≤ r`). -/
theorem realSupportFunction_setOf_forall_abs_inner_le (b : OrthonormalBasis ι ℝ E)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (u : E) :
    realSupportFunction {x : E | ∀ i, |⟪b i, x⟫| ≤ r i} u = ∑ i, r i * |⟪b i, u⟫| := by
  rw [setOf_forall_abs_inner_le_eq_sum_segment b hr,
    realSupportFunction_sum Finset.univ (fun i _ ↦ ⟨-(r i • b i), left_mem_segment ℝ _ _⟩)
      (fun i _ ↦ isBounded_closedBall.subset (segment_subset_closedBall_left _ _))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [realSupportFunction_segment, inner_neg_left, real_inner_smul_left, ← mul_neg,
      ← mul_max_of_nonneg _ _ (hr i), max_comm, ← abs_eq_max_neg]

/-- The real support function of `{x | ∀ i, |⟪b i, x⟫| ≤ 1}` is `u ↦ ∑ i, |⟪b i, u⟫|`. -/
theorem realSupportFunction_setOf_forall_abs_inner_le_one (b : OrthonormalBasis ι ℝ E) (u : E) :
    realSupportFunction {x : E | ∀ i, |⟪b i, x⟫| ≤ 1} u = ∑ i, |⟪b i, u⟫| := by
  simpa using realSupportFunction_setOf_forall_abs_inner_le b (fun _ ↦ zero_le_one) u

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Mean width of an orthotope** `{x | ∀ i, ⟪b i, x⟫ ∈ Icc (a i) (c i)}` (`a ≤ c`). -/
theorem meanWidth_setOf_forall_inner_mem_Icc (b : OrthonormalBasis ι ℝ E)
    {a c : ι → ℝ} (hac : ∀ i, a i ≤ c i) :
    meanWidth {x : E | ∀ i, ⟪b i, x⟫ ∈ Icc (a i) (c i)} =
      sphereAbsMean (finrank ℝ E) * ∑ i, (c i - a i) := by
  rw [setOf_forall_inner_mem_Icc_eq_sum_segment b hac, meanWidth_sum_segment]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, b.norm_eq_one, mul_one,
      abs_of_nonpos (sub_nonpos.2 (hac i)), neg_sub])

/-- **Mean width of a symmetric orthotope** `{x | ∀ i, |⟪b i, x⟫| ≤ r i}` (`0 ≤ r`). -/
theorem meanWidth_setOf_forall_abs_inner_le (b : OrthonormalBasis ι ℝ E)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    meanWidth {x : E | ∀ i, |⟪b i, x⟫| ≤ r i} = 2 * sphereAbsMean (finrank ℝ E) * ∑ i, r i := by
  rw [setOf_forall_abs_inner_le_eq_sum_segment b hr, meanWidth_sum_segment_neg]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr i), b.norm_eq_one, mul_one])

/-- **Mean width of a cube of half-side `r ≥ 0`:** `2 * r * d * m_d`. -/
theorem meanWidth_setOf_forall_abs_inner_le_const (b : OrthonormalBasis ι ℝ E) {r : ℝ}
    (hr : 0 ≤ r) :
    meanWidth {x : E | ∀ i, |⟪b i, x⟫| ≤ r} = 2 * r * finrank ℝ E * sphereAbsMean (finrank ℝ E) :=
  by rw [meanWidth_setOf_forall_abs_inner_le b (fun _ ↦ hr), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← finrank_eq_card_basis b.toBasis]; ring

/-- **Mean width of the unit cube:** `2 * d * m_d`. -/
theorem meanWidth_setOf_forall_abs_inner_le_one (b : OrthonormalBasis ι ℝ E) :
    meanWidth {x : E | ∀ i, |⟪b i, x⟫| ≤ 1} = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
  simpa using meanWidth_setOf_forall_abs_inner_le_const b zero_le_one

end Orthotope

end Set

/-! ### Trace identity and norm-sum bounds for decompositions of the identity -/

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Trace identity for a decomposition of the identity.** If `∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x`
for every `x : E`, then `∑ i ∈ s, c i * ‖v i‖ ^ 2 = finrank ℝ E`. -/
theorem sum_mul_norm_sq_eq_finrank {ι : Type*} (s : Finset ι) {v : ι → E} {c : ι → ℝ}
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x) :
    ∑ i ∈ s, c i * ‖v i‖ ^ 2 = finrank ℝ E := by
  set b := stdOrthonormalBasis ℝ E
  have hterm (j : Fin (finrank ℝ E)) : ∑ i ∈ s, c i * (⟪v i, b j⟫ * ⟪b j, v i⟫) = 1 := by
    have h := congrArg (fun y ↦ ⟪b j, y⟫) (hdec (b j))
    rw [inner_sum, b.inner_eq_one] at h; simpa only [real_inner_smul_right, mul_assoc] using h
  rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (v i) (v i), Finset.mul_sum],
    Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- For a decomposition of the identity by unit vectors (on active indices), `∑ i ∈ s, c i = d`. -/
theorem sum_eq_finrank_of_sum_smul_inner_eq {ι : Type*} (s : Finset ι) {v : ι → E} {c : ι → ℝ}
    (hv : ∀ i ∈ s, c i ≠ 0 → ‖v i‖ = 1) (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x) :
    ∑ i ∈ s, c i = finrank ℝ E :=
  (Finset.sum_congr rfl fun i hi ↦ by
    rcases eq_or_ne (c i) 0 with h | h <;> simp [h, hv i hi]).trans
    (sum_mul_norm_sq_eq_finrank s hdec)

/-- Under nonnegative weights and `1 ≤ ‖v i‖` on active indices, `∑ i ∈ s, c i * ‖v i‖ ≤ d`. -/
theorem sum_mul_norm_le_finrank {ι : Type*} (s : Finset ι) {v : ι → E} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hv : ∀ i ∈ s, 0 < c i → 1 ≤ ‖v i‖)
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x) :
    ∑ i ∈ s, c i * ‖v i‖ ≤ finrank ℝ E :=
  (Finset.sum_le_sum fun i hi ↦ (eq_or_lt_of_le (hc i hi)).elim (fun h ↦ by simp [← h])
    fun h ↦ mul_le_mul_of_nonneg_left (by nlinarith [hv i hi h]) h.le).trans_eq
    (sum_mul_norm_sq_eq_finrank s hdec)

/-- Under nonnegative weights and `1 ≤ ‖v i‖` on active indices,
`∑ i ∈ s, c i * ‖v i‖ = finrank ℝ E` iff every active vector is a unit vector. -/
theorem sum_mul_norm_eq_finrank_iff {ι : Type*} (s : Finset ι) {v : ι → E} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hv : ∀ i ∈ s, 0 < c i → 1 ≤ ‖v i‖)
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x) :
    ∑ i ∈ s, c i * ‖v i‖ = finrank ℝ E ↔ ∀ i ∈ s, 0 < c i → ‖v i‖ = 1 := by
  rw [← sum_mul_norm_sq_eq_finrank s hdec, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i _ ↦ (show c i * ‖v i‖ - c i * ‖v i‖ ^ 2 =
      -(c i * ‖v i‖ * (‖v i‖ - 1)) by ring),
    Finset.sum_neg_distrib, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg]
  · refine ⟨fun h i hi hci ↦ ?_, fun h i hi ↦
      (eq_or_lt_of_le (hc i hi)).elim (fun h0 ↦ by simp [← h0]) fun h0 ↦ by simp [h i hi h0]⟩
    have hv1 := hv i hi hci
    rcases mul_eq_zero.mp (h i hi) with h1 | h2
    · nlinarith [mul_pos hci (show 0 < ‖v i‖ by linarith)]
    · linarith
  · exact fun i hi ↦ (eq_or_lt_of_le (hc i hi)).elim (fun h0 ↦ by simp [← h0]) fun h0 ↦
      mul_nonneg (mul_nonneg h0.le (norm_nonneg _)) (sub_nonneg.mpr (hv i hi h0))

end TauCeti

/-! ### Circumradius, support, width, and mean-width upper bounds -/

namespace Set

section IsotropicBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sq_le_sum_max_of_isotropic {ι : Type*} (s : Finset ι) {S : Set E} {v : ι → E}
    {c r : ι → ℝ} (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ r i) {x : E} (hx : x ∈ S) :
    ‖x‖ ^ 2 ≤ ∑ i ∈ s, max (c i) 0 * r i ^ 2 := by
  have h := congrArg (fun y ↦ ⟪y, x⟫) (hdec x)
  rw [sum_inner, real_inner_self_eq_norm_sq] at h
  rw [← h]; simp only [real_inner_smul_left, mul_assoc, ← sq]
  exact Finset.sum_le_sum fun i hi ↦ (le_or_gt (c i) 0).elim
    (fun h0 ↦ (mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg _)).trans (by simp [h0])) fun h0 ↦ by
      rw [max_eq_left h0.le]; refine mul_le_mul_of_nonneg_left ?_ h0.le
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcon i hi h0 x hx) 2

/-- Circumradius estimate: `‖x‖ ^ 2 ≤ ∑ i ∈ s, c i * r i ^ 2` whenever `|⟪v i, x⟫| ≤ r i` on
active indices of a nonnegative-weight decomposition of the identity. -/
theorem norm_sq_le_sum_of_isotropic {ι : Type*} (s : Finset ι) {S : Set E} {v : ι → E}
    {c r : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ r i) {x : E} (hx : x ∈ S) :
    ‖x‖ ^ 2 ≤ ∑ i ∈ s, c i * r i ^ 2 :=
  (norm_sq_le_sum_max_of_isotropic s hdec hcon hx).trans_eq <|
    Finset.sum_congr rfl fun i hi ↦ by rw [max_eq_left (hc i hi)]

/-- Any set constrained by `|⟪v i, x⟫| ≤ r i` on positive-weight indices of a decomposition of the
identity is automatically bounded (without assuming `0 ≤ c i`). -/
theorem isBounded_of_isotropic {ι : Type*} (s : Finset ι) {S : Set E} {v : ι → E}
    {c r : ι → ℝ} (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ r i) : IsBounded S :=
  (isBounded_closedBall (x := (0 : E)) (r := √(∑ i ∈ s, max (c i) 0 * r i ^ 2))).subset fun _ hx ↦
    mem_closedBall_zero_iff.mpr <| Real.le_sqrt_of_sq_le <|
      norm_sq_le_sum_max_of_isotropic s hdec hcon hx

/-- Pointwise upper bound on `realSupportFunction S` under a nonnegative-weight decomposition of
the identity. No closedness, convexity, or nonemptiness assumption on `S` is needed. -/
theorem realSupportFunction_le_of_isotropic {ι : Type*} (s : Finset ι) {S : Set E}
    {v : ι → E} {c r : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hr : ∀ i ∈ s, 0 < c i → 0 ≤ r i)
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ r i) (u : E) :
    realSupportFunction S u ≤ ∑ i ∈ s, c i * r i * |⟪v i, u⟫| := by
  obtain rfl | hne := S.eq_empty_or_nonempty
  · rw [realSupportFunction_empty]
    exact Finset.sum_nonneg fun i hi ↦ (eq_or_lt_of_le (hc i hi)).elim (fun h ↦ by simp [← h])
      fun h ↦ mul_nonneg (mul_nonneg h.le (hr i hi h)) (abs_nonneg _)
  have hSb := isBounded_of_isotropic s hdec hcon
  rw [realSupportFunction_le_iff hne (hSb.image_inner u).bddAbove]
  intro x hx
  have hxu : ⟪x, u⟫ = ∑ i ∈ s, c i * ⟪v i, x⟫ * ⟪v i, u⟫ := by
    have h := congrArg (fun y ↦ ⟪y, u⟫) (hdec x)
    rw [sum_inner] at h; simpa only [real_inner_smul_left] using h.symm
  rw [hxu]
  refine Finset.sum_le_sum fun i hi ↦ (eq_or_lt_of_le (hc i hi)).elim (fun h ↦ by simp [← h])
    fun hci ↦ ?_
  have h1 : ⟪v i, x⟫ * ⟪v i, u⟫ ≤ r i * |⟪v i, u⟫| :=
    (by rw [← abs_mul]; exact le_abs_self _ : ⟪v i, x⟫ * ⟪v i, u⟫ ≤ |⟪v i, x⟫| * |⟪v i, u⟫|).trans
      (mul_le_mul_of_nonneg_right (hcon i hi hci x hx) (abs_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left h1 hci.le]

/-- Pointwise upper bound on `widthFunction S` under a nonnegative-weight decomposition. -/
theorem widthFunction_le_of_isotropic {ι : Type*} (s : Finset ι) {S : Set E}
    {v : ι → E} {c r : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hr : ∀ i ∈ s, 0 < c i → 0 ≤ r i)
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ r i) (u : E) :
    widthFunction S u ≤ 2 * ∑ i ∈ s, c i * r i * |⟪v i, u⟫| := by
  have h1 := realSupportFunction_le_of_isotropic s hc hr hdec hcon u
  have h2 := realSupportFunction_le_of_isotropic s hc hr hdec hcon (-u)
  simp only [inner_neg_right, abs_neg] at h2; rw [widthFunction_def]; linarith

/-- **Universal width bound** for bounded sets under a nonnegative-weight decomposition. -/
theorem widthFunction_le_sum_mul_widthFunction_of_isotropic {ι : Type*} (s : Finset ι)
    {S : Set E} (hS : IsBounded S) {v : ι → E} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x) (u : E) :
    widthFunction S u ≤ ∑ i ∈ s, c i * widthFunction S (v i) * |⟪v i, u⟫| := by
  rw [widthFunction_eq_realSupportFunction_sub hS]
  refine realSupportFunction_le_of_isotropic s hc (fun i _ _ ↦ widthFunction_nonneg hS (v i))
    hdec (fun i _ _ z hz ↦ ?_) u
  have hle (w : E) : ⟪z, w⟫ ≤ widthFunction S w :=
    widthFunction_eq_realSupportFunction_sub hS w ▸
      le_realSupportFunction hz ((hS.sub hS).image_inner w).bddAbove
  refine abs_le.mpr ⟨?_, by rw [real_inner_comm]; exact hle (v i)⟩
  have hneg := hle (-v i); rw [inner_neg_right, widthFunction_neg, real_inner_comm] at hneg
  linarith

variable [FiniteDimensional ℝ E]

/-- Any set with `|⟪v i, x⟫| ≤ 1` and `1 ≤ ‖v i‖` on active indices lies in `closedBall 0 √d`. -/
theorem subset_closedBall_sqrt_finrank_of_isotropic {ι : Type*} (s : Finset ι) {S : Set E}
    {v : ι → E} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hv : ∀ i ∈ s, 0 < c i → 1 ≤ ‖v i‖)
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) :
    S ⊆ closedBall (0 : E) (√(finrank ℝ E)) := fun _ hx ↦ mem_closedBall_zero_iff.mpr <|
  Real.le_sqrt_of_sq_le <| (norm_sq_le_sum_of_isotropic s hc hdec hcon hx).trans <|
    (Finset.sum_le_sum fun i hi ↦ (eq_or_lt_of_le (hc i hi)).elim (fun h ↦ by simp [← h])
      fun h ↦ mul_le_mul_of_nonneg_left (by nlinarith [hv i hi h]) h.le).trans_eq
      (TauCeti.sum_mul_norm_sq_eq_finrank s hdec)

variable [MeasurableSpace E] [BorelSpace E]

private theorem integral_sum_mul_abs_inner {ι : Type*} (s : Finset ι) (v : ι → E) (a : ι → ℝ) :
    ∫ u : sphere (0 : E) 1, (∑ i ∈ s, a i * |⟪v i, (u : E)⟫|) ∂uniformSphereMeasure E =
      sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, a i * ‖v i‖ := by
  rw [integral_finsetSum s fun i _ ↦ Continuous.integrable_uniformSphereMeasure
    (g := fun u : E ↦ a i * |⟪v i, u⟫|) (by fun_prop)]
  simp_rw [integral_const_mul, integral_abs_inner_uniformSphereMeasure]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Universal mean-width bound for decompositions of the identity.** Every bounded set `S`
satisfies `meanWidth S ≤ m_d * ∑ i ∈ s, c i * widthFunction S (v i) * ‖v i‖`. -/
theorem meanWidth_le_sum_mul_widthFunction_of_isotropic {ι : Type*} (s : Finset ι)
    {S : Set E} (hS : IsBounded S) {v : ι → E} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x) :
    meanWidth S ≤ sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, c i * widthFunction S (v i) * ‖v i‖ := by
  rw [meanWidth_def, ← integral_sum_mul_abs_inner s v (fun i ↦ c i * widthFunction S (v i))]
  exact integral_mono (integrable_widthFunction_uniformSphereMeasure hS)
    (Continuous.integrable_uniformSphereMeasure
      (g := fun u : E ↦ ∑ i ∈ s, (c i * widthFunction S (v i)) * |⟪v i, u⟫|) (by fun_prop))
    fun u ↦ widthFunction_le_sum_mul_widthFunction_of_isotropic s hS hc hdec u

/-- Weighted mean-width bound under `|⟪v i, x⟫| ≤ r i` on active indices, for arbitrary `S`. -/
theorem meanWidth_le_sum_of_isotropic {ι : Type*} (s : Finset ι) {S : Set E}
    {v : ι → E} {c r : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hr : ∀ i ∈ s, 0 < c i → 0 ≤ r i)
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ r i) :
    meanWidth S ≤ 2 * sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, c i * r i * ‖v i‖ := by
  rw [meanWidth_def, mul_assoc, ← integral_sum_mul_abs_inner s v (fun i ↦ c i * r i),
    ← integral_const_mul]
  exact integral_mono (integrable_widthFunction_uniformSphereMeasure
      (isBounded_of_isotropic s hdec hcon))
    (Continuous.integrable_uniformSphereMeasure
      (g := fun u : E ↦ 2 * ∑ i ∈ s, (c i * r i) * |⟪v i, u⟫|) (by fun_prop))
    fun u ↦ widthFunction_le_of_isotropic s hc hr hdec hcon u

/-- **The cube mean-width upper bound** for arbitrary `S` (no closedness, convexity, or
nonemptiness needed): under a nonnegative-weight decomposition with `1 ≤ ‖v i‖` and `|⟪v i, x⟫| ≤ 1`
on active indices, `meanWidth S ≤ 2 * d * m_d`. -/
theorem meanWidth_le_two_mul_finrank_mul_sphereAbsMean_of_isotropic {ι : Type*} (s : Finset ι)
    {S : Set E} {v : ι → E} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hv : ∀ i ∈ s, 0 < c i → 1 ≤ ‖v i‖) (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) :
    meanWidth S ≤ 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
  have h1 : meanWidth S ≤ 2 * sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, c i * ‖v i‖ := by
    simpa only [mul_one] using
      meanWidth_le_sum_of_isotropic s hc (fun _ _ _ ↦ zero_le_one) hdec hcon
  have h2 := mul_le_mul_of_nonneg_left (TauCeti.sum_mul_norm_le_finrank s hc hv hdec)
    (mul_nonneg zero_le_two (sphereAbsMean_nonneg (finrank ℝ E)))
  linarith

end IsotropicBounds

/-! ### Equality characterization and the Schechtman–Schmuckenschläger–Barthe theorem -/

section IsotropicEquality

section OrthHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem eq_or_eq_neg_of_abs_inner_eq_one {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (h : |⟪u, w⟫| = 1) : u = w ∨ u = -w :=
  (eq_or_eq_neg_of_abs_eq h).imp
    (fun h1 ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [norm_sub_sq_real, hu, hw, h1]; ring))))
    fun hm1 ↦ eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [norm_add_sq_real, hu, hw, hm1]; ring)))

private theorem inner_zero_or_eq_pm_of_support_eq {ι : Type*} (s : Finset ι) {S : Set E}
    {v : ι → E} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hv1 : ∀ i ∈ s, 0 < c i → ‖v i‖ = 1)
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x) (hne : S.Nonempty)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ 1)
    (hZ : ∀ u : E, realSupportFunction S u = ∑ i ∈ s, c i * |⟪v i, u⟫|)
    {i j : ι} (hi : i ∈ s) (hci : 0 < c i) (hj : j ∈ s) (hcj : 0 < c j) :
    ⟪v i, v j⟫ = 0 ∨ v i = v j ∨ v i = -v j := by
  have hle1 : realSupportFunction S (v j) ≤ 1 :=
    (realSupportFunction_le_iff hne
      ((isBounded_of_isotropic s hdec hcon).image_inner (v j)).bddAbove).mpr fun x hx ↦ by
      rw [real_inner_comm]; exact (abs_le.mp (hcon j hj hcj x hx)).right
  have hsq : ∑ k ∈ s, c k * ⟪v k, v j⟫ ^ 2 = 1 := by
    have h := congrArg (fun y ↦ ⟪y, v j⟫) (hdec (v j))
    rw [sum_inner, real_inner_self_eq_norm_sq, hv1 j hj hcj, one_pow] at h
    simpa only [real_inner_smul_left, mul_assoc, sq] using h
  have hnn : ∀ k ∈ s, 0 ≤ c k * (|⟪v k, v j⟫| - ⟪v k, v j⟫ ^ 2) := fun k hk ↦
    (eq_or_lt_of_le (hc k hk)).elim (fun h ↦ by simp [← h]) fun hck ↦ by
      have habs : |⟪v k, v j⟫| ≤ 1 := by
        simpa [hv1 k hk hck, hv1 j hj hcj] using abs_real_inner_le_norm (v k) (v j)
      rw [← sq_abs ⟪v k, v j⟫]; exact mul_nonneg hck.le (by nlinarith [abs_nonneg ⟪v k, v j⟫])
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm (by simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← hZ (v j), hsq]; linarith)
      (Finset.sum_nonneg hnn)) i hi
  rcases mul_eq_zero.mp (show |⟪v i, v j⟫| * (|⟪v i, v j⟫| - 1) = 0 by
      rw [← sq_abs ⟪v i, v j⟫] at hzero; nlinarith) with h0 | h1
  · exact Or.inl (abs_eq_zero.mp h0)
  · exact Or.inr (eq_or_eq_neg_of_abs_inner_eq_one (hv1 i hi hci) (hv1 j hj hcj) (by linarith))

private theorem eq_or_eq_neg_of_span_eq {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hspan : Submodule.span ℝ {u} = Submodule.span ℝ {w}) : u = w ∨ u = -w := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ Submodule.subset_span (mem_singleton u))
  have ha1 : |a| = 1 := by
    simpa [norm_smul, Real.norm_eq_abs, hw, hu] using congrArg (‖·‖) ha
  exact (eq_or_eq_neg_of_abs_eq ha1).imp (fun h ↦ by simpa [h] using ha.symm)
    fun h ↦ by simpa [h] using ha.symm

private theorem span_singleton_neg (w : E) : Submodule.span ℝ {-w} = Submodule.span ℝ {w} := by
  ext y; simp only [Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨-a, by simpa using ha⟩, fun ⟨a, ha⟩ ↦ ⟨-a, by simpa using ha⟩⟩

private theorem sum_fiberwise_pos_span {ι M : Type*} [AddCommMonoid M] [DecidableEq (Submodule ℝ E)]
    (s : Finset ι) (v : ι → E) {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (f : ι → M)
    (hf0 : ∀ i ∈ s, c i = 0 → f i = 0) :
    let J := s.filter (fun i ↦ 0 < c i)
    let L := J.image (fun i ↦ Submodule.span ℝ {v i})
    ∑ ℓ : L, ∑ i ∈ J with Submodule.span ℝ {v i} = ℓ.val, f i = ∑ i ∈ s, f i := by
  classical
  dsimp only
  rw [Finset.univ_eq_attach, Finset.sum_attach (f := fun ℓ ↦
      ∑ i ∈ s.filter (fun i ↦ 0 < c i) with Submodule.span ℝ {v i} = ℓ, f i),
    Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
  exact Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni ↦ hf0 i hi
    (le_antisymm (not_lt.mp fun h ↦ hni (Finset.mem_filter.mpr ⟨hi, h⟩)) (hc i hi))

private theorem exists_orthonormal_rep_of_orth_or_pm {ι : Type*} (s : Finset ι) {v : ι → E}
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hv1 : ∀ i ∈ s, 0 < c i → ‖v i‖ = 1)
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (horth : ∀ i ∈ s, 0 < c i → ∀ j ∈ s, 0 < c j → ⟪v i, v j⟫ = 0 ∨ v i = v j ∨ v i = -v j) :
    ∃ (L : Finset (Submodule ℝ E)) (w : L → E), Orthonormal ℝ w ∧
      (∀ x, ∑ ℓ : L, ⟪w ℓ, x⟫ • w ℓ = x) ∧
      ∀ u, ∑ i ∈ s, c i * |⟪v i, u⟫| = ∑ ℓ : L, |⟪w ℓ, u⟫| := by
  classical
  set J : Finset ι := s.filter (fun i ↦ 0 < c i)
  set L : Finset (Submodule ℝ E) := J.image (fun i ↦ Submodule.span ℝ {v i})
  choose rep hrepJ hrepSpan using fun ℓ : L ↦ Finset.mem_image.mp ℓ.property
  set w : L → E := fun ℓ ↦ v (rep ℓ)
  set C : L → ℝ := fun ℓ ↦ ∑ i ∈ J with Submodule.span ℝ {v i} = ℓ.val, c i
  have hJ {i : ι} (hi : i ∈ J) := Finset.mem_filter.mp hi
  have hpm {i : ι} (hi : i ∈ J) {ℓ : L} (hℓ : Submodule.span ℝ {v i} = ℓ.val) :
      v i = w ℓ ∨ v i = -w ℓ :=
    eq_or_eq_neg_of_span_eq (hv1 i (hJ hi).left (hJ hi).right)
      (hv1 (rep ℓ) (hJ (hrepJ ℓ)).left (hJ (hrepJ ℓ)).right) (hℓ.trans (hrepSpan ℓ).symm)
  have hw_orth : Orthonormal ℝ w :=
    ⟨fun ℓ ↦ hv1 (rep ℓ) (hJ (hrepJ ℓ)).left (hJ (hrepJ ℓ)).right, fun ℓ₁ ℓ₂ hne ↦ by
      rcases horth (rep ℓ₁) (hJ (hrepJ ℓ₁)).left (hJ (hrepJ ℓ₁)).right
          (rep ℓ₂) (hJ (hrepJ ℓ₂)).left (hJ (hrepJ ℓ₂)).right with h0 | h1 | hm1
      · exact h0
      · exact (hne (Subtype.ext ((hrepSpan ℓ₁).symm.trans (by rw [h1, hrepSpan ℓ₂])))).elim
      · exact (hne (Subtype.ext ((hrepSpan ℓ₁).symm.trans
          (by rw [hm1, span_singleton_neg, hrepSpan ℓ₂])))).elim⟩
  have hdecL (x : E) : ∑ ℓ : L, (C ℓ * ⟪w ℓ, x⟫) • w ℓ = x := by
    conv_rhs => rw [← hdec x, ← sum_fiberwise_pos_span s v hc _ (fun i _ h ↦ by simp [h])]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by
      simp only [C, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiF := Finset.mem_filter.mp hi
      rcases hpm hiF.left hiF.right with h | h <;> simp [h, inner_neg_left, smul_neg, neg_smul]
  have hC1 (ℓ₀ : L) : C ℓ₀ = 1 := by
    simpa [inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp hw_orth, hw_orth.left ℓ₀] using
      congrArg (fun y ↦ ⟪w ℓ₀, y⟫) (hdecL (w ℓ₀))
  refine ⟨L, w, hw_orth, fun x ↦ by simpa [hC1] using hdecL x, fun u ↦ ?_⟩
  rw [← sum_fiberwise_pos_span s v hc _ (fun i _ h ↦ by simp [h])]
  refine Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [← one_mul |⟪w ℓ, u⟫|, ← hC1 ℓ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiF := Finset.mem_filter.mp hi
    rcases hpm hiF.left hiF.right with h | h <;> simp [h, inner_neg_left]

private theorem exists_orthonormalBasis_of_orth_or_pm {ι : Type*} (s : Finset ι) {v : ι → E}
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hv1 : ∀ i ∈ s, 0 < c i → ‖v i‖ = 1)
    (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (horth : ∀ i ∈ s, 0 < c i → ∀ j ∈ s, 0 < c j → ⟪v i, v j⟫ = 0 ∨ v i = v j ∨ v i = -v j) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
      ∀ u : E, ∑ i ∈ s, c i * |⟪v i, u⟫| = ∑ k, |⟪b k, u⟫| := by
  obtain ⟨L, w, hw_orth, hdecL, hZ⟩ := exists_orthonormal_rep_of_orth_or_pm s hc hv1 hdec horth
  set b₀ : OrthonormalBasis L ℝ E := OrthonormalBasis.mk hw_orth fun x _ ↦ by
    rw [← hdecL x]
    exact Submodule.sum_mem _ fun ℓ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)
  set e : L ≃ Fin (finrank ℝ E) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b₀.toBasis).symm
  exact ⟨b₀.reindex e, fun u ↦ (hZ u).trans (Fintype.sum_equiv e (fun ℓ ↦ |⟪w ℓ, u⟫|)
    (fun k ↦ |⟪b₀.reindex e k, u⟫|) (fun ℓ ↦ by simp [b₀, OrthonormalBasis.reindex_apply]))⟩

end OrthHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem closure_convexHull_eq_of_realSupportFunction_eq {S Q : Set E}
    (hSne : S.Nonempty) (hQne : Q.Nonempty) (hSb : IsBounded S) (hQb : IsBounded Q)
    (h : ∀ u : E, realSupportFunction S u = realSupportFunction Q u) :
    closure (convexHull ℝ S) = closure (convexHull ℝ Q) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine (TauCeti.supportFunction_eq_supportFunction_iff TauCeti.exists_innerₗ_eq
    TauCeti.continuous_innerₗ_apply_left).mp ?_
  funext u
  rw [← coe_realSupportFunction hSne (hSb.image_inner u).bddAbove,
    ← coe_realSupportFunction hQne (hQb.image_inner u).bddAbove, h u]

variable [MeasurableSpace E] [BorelSpace E]

private theorem isOpenPosMeasure_uniformSphereMeasure :
    (uniformSphereMeasure E).IsOpenPosMeasure :=
  (subsingleton_or_nontrivial E).elim
    (fun _ ↦ ⟨fun _ _ ⟨x, _⟩ ↦ isEmptyElim x⟩)
    fun _ ↦ by
      rw [uniformSphereMeasure_def]
      exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

private theorem widthFunction_eq_sum_on_sphere_of_meanWidth_eq [Nontrivial E] {ι : Type*}
    (s : Finset ι) {S : Set E} {v : ι → E} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hv : ∀ i ∈ s, 0 < c i → 1 ≤ ‖v i‖) (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ 1)
    (heq : meanWidth S = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E)) :
    (∀ i ∈ s, 0 < c i → ‖v i‖ = 1) ∧
      ∀ u : sphere (0 : E) 1, widthFunction S u = 2 * ∑ i ∈ s, c i * |⟪v i, (u : E)⟫| := by
  set Z : E → ℝ := fun u ↦ ∑ i ∈ s, c i * |⟪v i, u⟫|
  have hSb := isBounded_of_isotropic s hdec hcon
  have hm := sphereAbsMean_pos (Module.finrank_pos (R := ℝ) (M := E))
  have hle1 : meanWidth S ≤ 2 * sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, c i * ‖v i‖ := by
    simpa only [mul_one] using
      meanWidth_le_sum_of_isotropic s hc (fun _ _ _ ↦ zero_le_one) hdec hcon
  have hsum_eq : ∑ i ∈ s, c i * ‖v i‖ = finrank ℝ E := by
    nlinarith [TauCeti.sum_mul_norm_le_finrank s hc hv hdec]
  have hint_diff : ∫ u : sphere (0 : E) 1,
      (2 * Z u - widthFunction S u) ∂uniformSphereMeasure E = 0 := by
    rw [integral_sub (Continuous.integrable_uniformSphereMeasure (g := fun u : E ↦ 2 * Z u)
        (by fun_prop)) (integrable_widthFunction_uniformSphereMeasure hSb),
      integral_const_mul, integral_sum_mul_abs_inner, hsum_eq, ← meanWidth_def, heq]; ring
  have hnonneg : 0 ≤ fun u : sphere (0 : E) 1 ↦ 2 * Z u - widthFunction S u := fun u ↦ by
    simpa only [Pi.zero_apply, sub_nonneg, mul_one] using
      widthFunction_le_of_isotropic s hc (fun _ _ _ ↦ zero_le_one) hdec hcon u
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ 2 * Z u - widthFunction S u) :=
    ((show Continuous (fun u : E ↦ 2 * Z u) by fun_prop).sub
      (continuous_widthFunction hSb)).comp continuous_subtypeVal
  have : (uniformSphereMeasure E).IsOpenPosMeasure := isOpenPosMeasure_uniformSphereMeasure
  have hzero := (hcont.ae_eq_iff_eq (uniformSphereMeasure E) continuous_const).mp <|
    (integral_eq_zero_iff_of_nonneg hnonneg
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint_diff
  exact ⟨(TauCeti.sum_mul_norm_eq_finrank_iff s hc hv hdec).mp hsum_eq,
    fun u ↦ (sub_eq_zero.mp (congrFun hzero u)).symm⟩

private theorem realSupportFunction_eq_sum_of_meanWidth_eq [Nontrivial E] {ι : Type*}
    (s : Finset ι) {S : Set E} {v : ι → E} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hv : ∀ i ∈ s, 0 < c i → 1 ≤ ‖v i‖) (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ 1)
    (heq : meanWidth S = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E)) :
    (∀ i ∈ s, 0 < c i → ‖v i‖ = 1) ∧
      ∀ u : E, realSupportFunction S u = ∑ i ∈ s, c i * |⟪v i, u⟫| := by
  obtain ⟨hv1, hw⟩ := widthFunction_eq_sum_on_sphere_of_meanWidth_eq s hc hv hdec hcon heq
  refine ⟨hv1, fun u ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set e : sphere (0 : E) 1 := ⟨‖u‖⁻¹ • u, by simp [norm_smul, hpos.ne']⟩
  have hle (w : E) : realSupportFunction S w ≤ ∑ i ∈ s, c i * |⟪v i, w⟫| := by
    simpa only [mul_one] using
      realSupportFunction_le_of_isotropic s hc (fun _ _ _ ↦ zero_le_one) hdec hcon w
  have hse : realSupportFunction S e = ∑ i ∈ s, c i * |⟪v i, (e : E)⟫| := by
    have hwe := hw e; rw [widthFunction_def] at hwe
    linarith [hle e, show realSupportFunction S (-e) ≤ ∑ i ∈ s, c i * |⟪v i, (e : E)⟫| by
      simpa only [inner_neg_right, abs_neg] using hle (-e)]
  have hu_eq : u = ‖u‖ • (e : E) := by simp [e, smul_smul, hpos.ne']
  conv_lhs => rw [hu_eq, realSupportFunction_smul_right _ hpos.le, hse]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← mul_left_comm, ← abs_of_pos hpos, ← abs_mul, ← real_inner_smul_right, ← hu_eq]

/-- **Equality characterization via the closed convex hull.** Under a nonnegative-weight
decomposition of the identity with `1 ≤ ‖v i‖` and `|⟪v i, x⟫| ≤ 1` on active indices, a nonempty
set `S` attains `meanWidth S = 2 * d * m_d` iff `closure (convexHull ℝ S)` is the unit cube of an
orthonormal basis. Neither closedness nor convexity of `S` is assumed. -/
theorem meanWidth_eq_cube_iff_closure_convexHull_eq_of_isotropic {ι : Type*} (s : Finset ι)
    {S : Set E} (hne : S.Nonempty) {v : ι → E} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hv : ∀ i ∈ s, 0 < c i → 1 ≤ ‖v i‖) (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) :
    meanWidth S = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) ↔
      ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
        closure (convexHull ℝ S) = {x | ∀ i, |⟪b i, x⟫| ≤ 1} := by
  refine ⟨fun heq ↦ ?_, fun ⟨b, hb⟩ ↦ by
    rw [← meanWidth_convexHull, ← meanWidth_closure, hb, meanWidth_setOf_forall_abs_inner_le_one]⟩
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨stdOrthonormalBasis ℝ E, by
      ext x; obtain ⟨y, hy⟩ := hne
      simp only [mem_ofPred_eq, Subsingleton.elim x (0 : E), inner_zero_right, abs_zero,
        zero_le_one, implies_true, iff_true]
      exact subset_closure (subset_convexHull ℝ S (Subsingleton.elim (0 : E) y ▸ hy))⟩
  · obtain ⟨hv1, hZ⟩ := realSupportFunction_eq_sum_of_meanWidth_eq s hc hv hdec hcon heq
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_orth_or_pm s hc hv1 hdec (fun i hi hci j hj hcj ↦
      inner_zero_or_eq_pm_of_support_eq s hc hv1 hdec hne hcon hZ hi hci hj hcj)
    refine ⟨b, ?_⟩
    have hS_Q := closure_convexHull_eq_of_realSupportFunction_eq hne ⟨0, fun i ↦ by simp⟩
      (isBounded_of_isotropic s hdec hcon) (isBounded_setOf_forall_abs_inner_le b (fun _ ↦ 1))
      fun u ↦ by rw [hZ u, hb u, realSupportFunction_setOf_forall_abs_inner_le_one]
    rw [hS_Q, (convex_setOf_forall_abs_inner_le b (fun _ ↦ 1)).convexHull_eq,
      (isClosed_setOf_forall_abs_inner_le b (fun _ ↦ 1)).closure_eq]

/-- In positive dimension, nonemptiness is unnecessary for the closed-convex-hull equality
characterization. -/
theorem meanWidth_eq_cube_iff_closure_convexHull_eq_of_isotropic_of_nontrivial [Nontrivial E]
    {ι : Type*} (s : Finset ι) {S : Set E} {v : ι → E} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hv : ∀ i ∈ s, 0 < c i → 1 ≤ ‖v i‖) (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) :
    meanWidth S = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) ↔
      ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
        closure (convexHull ℝ S) = {x | ∀ i, |⟪b i, x⟫| ≤ 1} :=
  S.eq_empty_or_nonempty.elim (fun h ↦ by
      subst h
      have hpos : 0 < 2 * (finrank ℝ E : ℝ) * sphereAbsMean (finrank ℝ E) :=
        mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr Module.finrank_pos))
          (sphereAbsMean_pos Module.finrank_pos)
      simp only [meanWidth_empty, convexHull_empty, closure_empty, hpos.ne, false_iff, not_exists]
      exact fun b hb ↦ by
        simpa [← hb] using (show (0 : E) ∈ {x | ∀ i, |⟪b i, x⟫| ≤ 1} from fun i ↦ by simp))
    fun hne ↦ meanWidth_eq_cube_iff_closure_convexHull_eq_of_isotropic s hne hc hv hdec hcon

/-- **The isotropic mean-width bound (Schechtman–Schmuckenschläger–Barthe).** Under a
nonnegative-weight decomposition of the identity `∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x` with
`1 ≤ ‖v i‖` on active indices, any closed convex nonempty `S` with `|⟪v i, x⟫| ≤ 1` on active
indices satisfies `meanWidth S ≤ 2 * d * m_d`, with equality iff `S = {x | ∀ i, |⟪b i, x⟫| ≤ 1}`
for an orthonormal basis `b`. Compactness follows automatically from the decomposition. -/
theorem meanWidth_le_of_isotropic {ι : Type*} (s : Finset ι) {S : Set E} (hS : IsClosed S)
    (hconv : Convex ℝ S) (hne : S.Nonempty) {v : ι → E} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hv : ∀ i ∈ s, 0 < c i → 1 ≤ ‖v i‖) (hdec : ∀ x, ∑ i ∈ s, (c i * ⟪v i, x⟫) • v i = x)
    (hcon : ∀ i ∈ s, 0 < c i → ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) :
    meanWidth S ≤ 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) ∧
      (meanWidth S = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) ↔
        ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E, S = {x | ∀ i, |⟪b i, x⟫| ≤ 1}) :=
  ⟨meanWidth_le_two_mul_finrank_mul_sphereAbsMean_of_isotropic s hc hv hdec hcon, by
    simpa only [hconv.convexHull_eq, hS.closure_eq] using
      meanWidth_eq_cube_iff_closure_convexHull_eq_of_isotropic s hne hc hv hdec hcon⟩

end IsotropicEquality

/-! ### Worked examples and sharpness of hypotheses -/

section Examples

/-- Concrete cube mean widths in dimensions `1`, `2`, and `3`: `2`, `8 / π`, and `3`. -/
example :
    meanWidth (Icc (-1 : ℝ) 1) = 2 ∧
      meanWidth {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i| ≤ 1} = 8 / Real.pi ∧
      meanWidth {x : EuclideanSpace ℝ (Fin 3) | ∀ i, |x i| ≤ 1} = 3 := by
  have hc (n : ℕ) : {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} =
      {x | ∀ i, |⟪EuclideanSpace.basisFun (Fin n) ℝ i, x⟫| ≤ 1} := by ext x; simp [PiLp.inner_apply]
  exact ⟨by rw [← segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1), meanWidth_segment, finrank_self,
      sphereAbsMean_one, one_mul]; norm_num,
    by rw [hc 2, meanWidth_setOf_forall_abs_inner_le_one, finrank_euclideanSpace_fin,
      sphereAbsMean_two]; ring,
    by rw [hc 3, meanWidth_setOf_forall_abs_inner_le_one, finrank_euclideanSpace_fin,
      sphereAbsMean_three]; norm_num⟩

private def octVec (p : Bool × Bool × Bool) : EuclideanSpace ℝ (Fin 3) :=
  let s (b : Bool) : ℝ := if b then 1 else -1
  (√3)⁻¹ • WithLp.toLp 2 ![s p.fst, s p.snd.fst, s p.snd.snd]

private theorem octVec_norm (p : Bool × Bool × Bool) : ‖octVec p‖ = 1 := by
  rcases p with ⟨a, b, c⟩
  refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg (octVec (a, b, c))])
  rw [octVec, norm_smul, mul_pow, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  cases a <;> cases b <;> cases c <;> simp <;> norm_num

private theorem octVec_decomp (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ p : Bool × Bool × Bool, ((3 / 8 : ℝ) * ⟪octVec p, x⟫) • octVec p = x := by
  have hsq : (√3)⁻¹ ^ 2 = (3 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ext i; fin_cases i <;>
    simp [octVec, Fintype.sum_prod_type, Fin.sum_univ_three, PiLp.inner_apply] <;>
    ring_nf <;> rw [hsq] <;> ring

/-- Non-orthogonal octahedral isotropic frame in `ℝ³` and strict inequality on the unit ball:
`(±1, ±1, ±1) / √3` with weights `3 / 8` decompose the identity; `closedBall 0 1` has mean width
`2 < 3`, so it is not the unit cube of any orthonormal basis. -/
example :
    meanWidth (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) < 3 ∧
      ¬ ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = {x | ∀ i, |⟪b i, x⟫| ≤ 1} := by
  obtain ⟨_, hiff⟩ := meanWidth_le_of_isotropic Finset.univ isClosed_closedBall
    (convex_closedBall _ _) (nonempty_closedBall.mpr zero_le_one) (fun _ _ ↦ by norm_num)
    (fun p _ _ ↦ (octVec_norm p).ge) octVec_decomp fun p _ _ x hx ↦
      (abs_real_inner_le_norm _ _).trans
        (by rw [octVec_norm, one_mul]; exact mem_closedBall_zero_iff.mp hx)
  have hmw : meanWidth (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
    rw [meanWidth_closedBall _ zero_le_one]; norm_num
  exact ⟨by linarith, fun ⟨b, hb⟩ ↦ by
    rw [finrank_euclideanSpace_fin, sphereAbsMean_three] at hiff; linarith [hiff.mpr ⟨b, hb⟩]⟩

/-- Sharpness of `0 ≤ c i`: in `ℝ²`, `(12/13, ±5/13)`, `(1, 0)` with `(169/50, 169/50, -119/25)`
decompose the identity, and `[(0, -13/5), (0, 13/5)]` has `|⟪v i, x⟫| ≤ 1` and mean width
`(52/5)/π > 8/π`. -/
example :
    ∃ (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (c : Fin 3 → ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))),
      IsCompact S ∧ Convex ℝ S ∧ S.Nonempty ∧ (∀ i, ‖v i‖ = 1) ∧
        (∀ x, ∑ i, (c i * ⟪v i, x⟫) • v i = x) ∧ (∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) ∧
        2 * finrank ℝ (EuclideanSpace ℝ (Fin 2)) *
          sphereAbsMean (finrank ℝ (EuclideanSpace ℝ (Fin 2))) < meanWidth S := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![12 / 13, 5 / 13], WithLp.toLp 2 ![12 / 13, -5 / 13], WithLp.toLp 2 ![1, 0]]
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 13 / 5]
  refine ⟨v, ![169 / 50, 169 / 50, -119 / 25], segment ℝ (-a) a,
    by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop),
    convex_segment _ _, ⟨a, right_mem_segment ℝ _ _⟩, fun i ↦ (sq_eq_one_iff.mp (by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; fin_cases i <;> simp [v] <;> norm_num)
      ).resolve_right (by linarith [norm_nonneg (v i)]),
    fun x ↦ by ext j; fin_cases j <;>
      simp [Fin.sum_univ_three, Fin.sum_univ_two, PiLp.inner_apply, v] <;> ring,
    fun i x ⟨s, t, hs, ht, hst, hx⟩ ↦ ?_, ?_⟩
  · rw [← hx, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right]
    have hva : |⟪v i, a⟫| ≤ 1 := by fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two, v, a]
    calc |s * -⟪v i, a⟫ + t * ⟪v i, a⟫| = |t - s| * |⟪v i, a⟫| := by rw [← abs_mul]; ring_nf
      _ ≤ 1 * 1 := mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hva (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have hnorm : ‖-a - a‖ = 26 / 5 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [a]; norm_num
    rw [meanWidth_segment, hnorm, finrank_euclideanSpace_fin, sphereAbsMean_two]; push_cast
    linarith [div_lt_div_of_pos_right (show (8 : ℝ) < 52 / 5 by norm_num) Real.pi_pos,
      show 2 * 2 * (2 / Real.pi) = 8 / Real.pi by ring,
      show 2 / Real.pi * (26 / 5) = (52 / 5) / Real.pi by ring]

/-- Sharpness of `1 ≤ ‖v i‖`: in `ℝ`, `v _ = 1 / 2`, `c _ = 4`, `S = [-2, 2]` gives `4 > 2`. -/
example :
    ∃ (v c : Unit → ℝ) (S : Set ℝ), IsClosed S ∧ Convex ℝ S ∧ S.Nonempty ∧ (∀ i, 0 < c i) ∧
      (∀ x, ∑ i, (c i * ⟪v i, x⟫) • v i = x) ∧ (∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) ∧
      2 * finrank ℝ ℝ * sphereAbsMean (finrank ℝ ℝ) < meanWidth S :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ 4, Icc (-2 : ℝ) 2, isClosed_Icc, convex_Icc _ _, ⟨0, by norm_num⟩,
    fun _ ↦ by norm_num, fun x ↦ by simp [RCLike.inner_apply]; ring, fun _ x hx ↦ by
      rw [mem_Icc] at hx; simp only [RCLike.inner_apply, conj_trivial]
      exact abs_le.mpr ⟨by linarith, by linarith⟩,
    by rw [← segment_eq_Icc (by norm_num : (-2 : ℝ) ≤ 2), meanWidth_segment, finrank_self,
      sphereAbsMean_one]; norm_num⟩

/-- Sharpness of `IsClosed S`, `Convex ℝ S`, and `S.Nonempty` (in dimension `0`) for equality. -/
example :
    (meanWidth (Ioo (-1 : ℝ) 1) = 2 * finrank ℝ ℝ * sphereAbsMean (finrank ℝ ℝ) ∧
      ¬ ∃ b : OrthonormalBasis (Fin (finrank ℝ ℝ)) ℝ ℝ, Ioo (-1 : ℝ) 1 = {x | ∀ i, |⟪b i, x⟫| ≤ 1})
    ∧ (meanWidth ({-1, 1} : Set ℝ) = 2 * finrank ℝ ℝ * sphereAbsMean (finrank ℝ ℝ) ∧
      ¬ ∃ b : OrthonormalBasis (Fin (finrank ℝ ℝ)) ℝ ℝ,
        ({-1, 1} : Set ℝ) = {x | ∀ i, |⟪b i, x⟫| ≤ 1})
    ∧ (meanWidth (∅ : Set (EuclideanSpace ℝ (Fin 0))) = 2 * finrank ℝ (EuclideanSpace ℝ (Fin 0)) *
        sphereAbsMean (finrank ℝ (EuclideanSpace ℝ (Fin 0))) ∧
      ¬ ∃ b : OrthonormalBasis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ
          (EuclideanSpace ℝ (Fin 0)),
        (∅ : Set (EuclideanSpace ℝ (Fin 0))) = {x | ∀ i, |⟪b i, x⟫| ≤ 1}) :=
  ⟨⟨by rw [← meanWidth_closure, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1),
      ← segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1), meanWidth_segment, finrank_self,
      sphereAbsMean_one]; norm_num, fun ⟨b, hb⟩ ↦ by
      have h1 : (1 : ℝ) ∈ {x : ℝ | ∀ i, |⟪b i, x⟫| ≤ 1} := fun i ↦ by
        have hbi : |b i| = 1 := Real.norm_eq_abs (b i) ▸ b.norm_eq_one i
        simp [RCLike.inner_apply, hbi]
      rw [← hb] at h1; linarith [h1.right]⟩,
    ⟨by rw [← meanWidth_convexHull, convexHull_pair, meanWidth_segment, finrank_self,
      sphereAbsMean_one]; norm_num, fun ⟨b, hb⟩ ↦ by
      have h0 : (0 : ℝ) ∈ {x : ℝ | ∀ i, |⟪b i, x⟫| ≤ 1} := fun i ↦ by simp
      rw [← hb] at h0; simp at h0⟩,
    ⟨by simp, fun ⟨b, hb⟩ ↦ by
      have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ {x | ∀ i, |⟪b i, x⟫| ≤ 1} := fun i ↦ by simp
      rw [← hb] at h0; exact h0⟩⟩

/-- Sharpness of `IsBounded S` in `widthFunction_le_sum_mul_widthFunction_of_isotropic` and of
`0 ≤ r` in `meanWidth_setOf_forall_abs_inner_le`. -/
example :
    (∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)),
      (∑ i : Fin 2, widthFunction S (EuclideanSpace.basisFun (Fin 2) ℝ i) *
        |⟪EuclideanSpace.basisFun (Fin 2) ℝ i, u⟫|) < widthFunction S u) ∧
    meanWidth {x : EuclideanSpace ℝ (Fin 1) |
        ∀ i, |⟪EuclideanSpace.basisFun (Fin 1) ℝ i, x⟫| ≤ -1} ≠
      2 * sphereAbsMean (finrank ℝ (EuclideanSpace ℝ (Fin 1))) * ∑ _i : Fin 1, (-1 : ℝ) := by
  refine ⟨?_, by
    rw [show {x : EuclideanSpace ℝ (Fin 1) | ∀ i, |⟪EuclideanSpace.basisFun (Fin 1) ℝ i, x⟫| ≤ -1}
        = ∅ from eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          linarith [abs_nonneg ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0, x⟫, hx 0],
      meanWidth_empty, finrank_euclideanSpace_fin, sphereAbsMean_one]; norm_num⟩
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = x 1} ∪ {WithLp.toLp 2 ![0, 1]}
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hw0 (i : Fin 2) : widthFunction S (b i) = 0 := by
    have hnb (s : ℝ) (hs : s = 1 ∨ s = -1) :
        ¬ BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, s • b i⟫) '' S) := fun ⟨M, hM⟩ ↦ by
      have hle := hM ⟨WithLp.toLp 2 ![s * (|M| + 1), s * (|M| + 1)], Or.inl rfl, rfl⟩
      have hval : ⟪WithLp.toLp 2 ![s * (|M| + 1), s * (|M| + 1)], s • b i⟫ = |M| + 1 := by
        rw [real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
        fin_cases i <;> rcases hs with rfl | rfl <;> simp [b]
      linarith [le_abs_self M]
    rw [widthFunction_def, realSupportFunction_eq_sSup, realSupportFunction_eq_sSup,
      Real.sSup_of_not_bddAbove (by simpa using hnb 1 (Or.inl rfl)),
      Real.sSup_of_not_bddAbove (by simpa using hnb (-1) (Or.inr rfl)), add_zero]
  have hu_img : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, u⟫) '' S = {0, -1} := by
    ext r; simp only [mem_image, mem_singleton_iff, mem_insert_iff]
    refine ⟨fun ⟨x, hx, hr⟩ ↦ hx.elim (fun h ↦ Or.inl <| by
        simp [← hr, PiLp.inner_apply, Fin.sum_univ_two, u, show x 0 = x 1 from h])
      (fun h ↦ Or.inr <| by rw [← hr, h]; simp [PiLp.inner_apply, Fin.sum_univ_two, u]),
      fun hr ↦ hr.elim (fun h ↦ ⟨0, Or.inl rfl, by simp [h]⟩) fun h ↦
        ⟨WithLp.toLp 2 ![0, 1], Or.inr rfl, by simp [PiLp.inner_apply, Fin.sum_univ_two, u, h]⟩⟩
  exact ⟨S, u, by rw [Fin.sum_univ_two, hw0 0, hw0 1, widthFunction_eq_sSup_sub_sInf, hu_img,
    sSup_pair, sInf_pair]; norm_num⟩

end Examples

end Set
