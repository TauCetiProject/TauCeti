/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum

import Mathlib.Data.Nat.Pairing
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.GelfandTransform
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Normalization
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.SpectralFormula
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Uniform Banach fields are nonarchimedean fields

Let `F` be a nonarchimedean field whose value group is dense in the positive real numbers, and let
`A` be a commutative Banach `F`-algebra whose underlying ring is a field. If `A` is uniform, that
is, if its norm is bounded by a multiple of its spectral seminorm, then the Berkovich spectrum of
`A` is a single point. So the spectral seminorm of `A` is multiplicative, and `A` is a
nonarchimedean field. Neither completeness of `F` nor an ultrametric norm on `A` is assumed.

If the spectrum has two points, some `t : A` takes different values at them. After a translation of
`t` by a scalar, the resolvents `(t - μ)⁻¹` are bounded by a multiple of `‖μ‖⁻¹` for all scalars `μ`
with `‖μ‖` in some interval `[a, b]` inside the range of values of `t`. Products of the functions
`μ / (μ - t)` then give elements of `A` that are close to `1` where `t` is small, and close to `0`
where `t` is large. An infinite product of such elements is neither zero nor a unit.

## Main results

* `TauCeti.Spectrum.subsingleton_of_isField`: the Berkovich spectrum of a uniform Banach field over
  `F` has at most one point.
* `TauCeti.Spectrum.smoothingFun_mul_of_isField`: its spectral seminorm is multiplicative.
* `TauCeti.Spectrum.normMulClass_of_isField`: if the norm is power-multiplicative, it is
  multiplicative.

## References

* K. S. Kedlaya, *On commutative nonarchimedean Banach fields*, Documenta Mathematica 23 (2018),
  Lemma 3.6 and Theorem 3.7.
-/

public section

open Filter Topology

namespace TauCeti.Spectrum

variable (F : Type*) {A : Type*} [DenselyNormedField F] [IsUltrametricDist F]

section SeminormedCommRing

variable [SeminormedCommRing A] [Algebra F A] [IsBoundedSMul F A]

/-- At a nonarchimedean point, the value of `1 - a` is at most `max 1 (x a)`. -/
private theorem apply_one_sub_le {x : Spectrum A} (hx : IsNonarchimedean x) (a : A) :
    x (1 - a) ≤ max 1 (x a) := by
  simpa [sub_eq_add_neg, map_neg_eq_map] using hx 1 (-a)

include F in
/-- A point is within `B ≤ 1` of `1` on a product if it is so on each factor. -/
private theorem apply_one_sub_prod_le (x : Spectrum A) {ι : Type*} (s : Finset ι) (f : ι → A)
    {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (h : ∀ i ∈ s, x (1 - f i) ≤ B) :
    x (1 - ∏ i ∈ s, f i) ≤ B := by
  have := x.isUltrametricDist_residueField F
  have key (a : A) : x (1 - a) = ‖x.toMulRingSeminorm.residueMap a - 1‖ := by
    rw [norm_sub_rev, ← map_one x.toMulRingSeminorm.residueMap, ← map_sub,
      MulRingSeminorm.norm_residueMap, coe_toMulRingSeminorm]
  rw [key, map_prod]
  exact norm_prod_sub_one_le s _ hB0 hB1 fun i hi ↦ (key _).symm.trans_le (h i hi)

variable {F}

/-- The values of `v = μ / (μ - t)` and of `1 - v` at the points of the spectrum. -/
private theorem exists_factor {t : A} {C : ℝ} (μ : F) (hu : IsUnit (t - algebraMap F A μ))
    (hC : ∀ x : Spectrum A, ‖μ‖ * x (Ring.inverse (t - algebraMap F A μ)) ≤ C) :
    ∃ v : A, ∀ x : Spectrum A, x v ≤ C ∧
      (x t < ‖μ‖ → x v ≤ 1 ∧ x (1 - v) = x t / ‖μ‖) ∧ (‖μ‖ < x t → x v = ‖μ‖ / x t) := by
  obtain ⟨w, hw⟩ : ∃ w, w = t - algebraMap F A μ := ⟨_, rfl⟩
  rw [← hw] at hu hC
  have ht : t = w + algebraMap F A μ := by rw [hw, sub_add_cancel]
  refine ⟨-(algebraMap F A μ * Ring.inverse w), fun x ↦ ?_⟩
  have hx := x.isNonarchimedean F
  have hμ : x (-algebraMap F A μ) = ‖μ‖ := by rw [map_neg_eq_map, apply_algebraMap]
  have hxi : x (Ring.inverse w) = (x w)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one])
  have hv : x (-(algebraMap F A μ * Ring.inverse w)) = ‖μ‖ * x (Ring.inverse w) := by
    rw [map_neg_eq_map, map_mul, apply_algebraMap]
  have hv' : 1 - -(algebraMap F A μ * Ring.inverse w) = t * Ring.inverse w := by
    rw [ht, add_mul, Ring.mul_inverse_cancel w hu, sub_neg_eq_add]
  refine ⟨hv.trans_le (hC x), fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : x t < x (-algebraMap F A μ) := by rwa [hμ]
    have hxw : x w = ‖μ‖ := by
      rw [hw, sub_eq_add_neg, hx.add_eq_right_of_lt (map_neg_eq_map x) hlt, hμ]
    rw [hv, hv', map_mul, hxi, hxw, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact ⟨div_self_le_one _, rfl⟩
  · have hlt : x (-algebraMap F A μ) < x t := by rwa [hμ]
    have hxw : x w = x t := by rw [hw, sub_eq_add_neg, hx.add_eq_left_of_lt (map_neg_eq_map x) hlt]
    rw [hv, hxi, hxw, div_eq_mul_inv]

/-- If the factors `v n` are at most `C` at a point `x`, and only a factor with `r = m n` can be
greater than `1` there, then a product of terms `1 - ∏ v` over distinct indices is at most `C`. -/
private theorem apply_prod_one_sub_prod_le {x : Spectrum A} (hx : IsNonarchimedean x) {C r : ℝ}
    (hC : 1 ≤ C) {v : ℕ → A} {m : ℕ → ℝ} (hm : Function.Injective m) (hv : ∀ n, x (v n) ≤ C)
    (hv1 : ∀ n, 1 < x (v n) → r = m n) (M : ℕ) :
    x (∏ j ∈ Finset.range M, (1 - ∏ i ∈ Finset.range M, v (Nat.pair j i))) ≤ C := by
  have hP (j : ℕ) : x (∏ i ∈ Finset.range M, v (Nat.pair j i)) ≤ C := by
    rw [map_prod]
    exact Finset.prod_le_of_forall_one_lt_eq (fun i _ ↦ apply_nonneg x _) hC (fun i _ ↦ hv _)
      fun i _ i' _ h h' ↦ (Nat.pair_eq_pair.1 (hm ((hv1 _ h).symm.trans (hv1 _ h')))).2
  have hP1 (j : ℕ) (h : 1 < x (1 - ∏ i ∈ Finset.range M, v (Nat.pair j i))) :
      ∃ i, r = m (Nat.pair j i) := by
    by_contra! h'
    refine h.not_ge ((apply_one_sub_le hx _).trans (max_le le_rfl ?_))
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ apply_nonneg x _)
      fun i _ ↦ not_lt.1 fun hi ↦ h' i (hv1 _ hi)
  rw [map_prod]
  refine Finset.prod_le_of_forall_one_lt_eq (fun j _ ↦ apply_nonneg x _) hC
    (fun j _ ↦ (apply_one_sub_le hx _).trans (max_le hC (hP j))) fun j _ j' _ h h' ↦ ?_
  obtain ⟨i, hi⟩ := hP1 j h
  obtain ⟨i', hi'⟩ := hP1 j' h'
  exact (Nat.pair_eq_pair.1 (hm (hi.symm.trans hi'))).1

/-- If the resolvents of `t` are bounded on the scalars with norm in `[p, q]`, some element of `A`
is close to `1` at the points with `x t ≤ p`, close to `0` at the points with `q ≤ x t`, and bounded
at all points by a constant that depends neither on `[p, q]` nor on the precision `ε`. -/
private theorem exists_cutoff {t : A} {C p q ε : ℝ} (hC : 1 ≤ C) (hp : 0 ≤ p) (hpq : p < q)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hunit : ∀ μ : F, IsUnit (t - algebraMap F A μ))
    (hres : ∀ μ : F, p ≤ ‖μ‖ → ‖μ‖ ≤ q →
      ∀ x : Spectrum A, ‖μ‖ * x (Ring.inverse (t - algebraMap F A μ)) ≤ C) :
    ∃ u : A, ∀ x : Spectrum A, x u ≤ C ∧ x (1 - u) ≤ C ∧
      (x t ≤ p → x (1 - u) ≤ ε) ∧ (q ≤ x t → x u ≤ ε) := by
  obtain ⟨p', hpp', hp'q⟩ := exists_between hpq
  obtain ⟨q', hp'q', hq'q⟩ := exists_between hp'q
  have hp' : 0 < p' := hp.trans_lt hpp'
  have hq : 0 < q := hp.trans_lt hpq
  obtain ⟨μ, hμ, hμm⟩ := NormedField.exists_strictAnti_norm_mem_Ioo F hp'.le hp'q'
  choose v hv using fun n ↦ exists_factor (μ n) (hunit _)
    (hres _ (hpp'.trans (hμm n).1).le ((hμm n).2.trans hq'q).le)
  obtain ⟨r, hr0, hr1, hpr, hqr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ p / p' ≤ r ∧ q' / q ≤ r :=
    ⟨max (p / p') (q' / q), le_max_of_le_left (by positivity),
      max_lt ((div_lt_one hp').2 hpp') ((div_lt_one hq).2 hq'q), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hr1
  -- the factors are indexed by pairs, and the norms of the scalars are pairwise distinct
  let P (j : ℕ) : A := ∏ i ∈ Finset.range M, v (Nat.pair j i)
  refine ⟨1 - ∏ j ∈ Finset.range M, (1 - P j), fun x ↦ ?_⟩
  have hx := x.isNonarchimedean F
  have hv1 (n : ℕ) (h : 1 < x (v n)) : x t = ‖μ n‖ := by
    rcases lt_trichotomy (x t) ‖μ n‖ with h' | h' | h'
    · exact absurd h ((hv n x).2.1 h').1.not_gt
    · exact h'
    · rw [(hv n x).2.2 h'] at h
      exact absurd h (div_le_one_of_le₀ h'.le (apply_nonneg x t)).not_gt
  have hprod : x (∏ j ∈ Finset.range M, (1 - P j)) ≤ C :=
    apply_prod_one_sub_prod_le hx hC hμ.injective (fun n ↦ (hv n x).1) hv1 M
  have hpow {f : ℕ → A} (hf : ∀ n, x (f n) ≤ r) : x (∏ i ∈ Finset.range M, f i) ≤ ε := by
    rw [map_prod]
    refine (Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg x _) fun i _ ↦ hf i).trans ?_
    simpa using hM.le
  refine ⟨(apply_one_sub_le hx _).trans (max_le hC hprod), by rwa [sub_sub_cancel],
    fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [sub_sub_cancel]
    refine hpow fun j ↦ apply_one_sub_prod_le F x _ _ hr0 hr1.le fun i _ ↦ ?_
    rw [((hv _ x).2.1 (h.trans_lt (hpp'.trans (hμm _).1))).2]
    exact (div_le_div₀ hp h hp' (hμm _).1.le).trans hpr
  · refine apply_one_sub_prod_le F x _ _ hε.le hε1 fun j _ ↦ ?_
    rw [sub_sub_cancel]
    refine hpow (f := fun i ↦ v (Nat.pair j i)) fun i ↦ ?_
    rw [(hv _ x).2.2 ((hμm _).2.trans (hq'q.trans_le h))]
    exact (div_le_div₀ (hp'.trans hp'q').le (hμm _).2.le hq h).trans hqr

end SeminormedCommRing

section NormedCommRing

variable [NormedCommRing A] [Algebra F A] [IsBoundedSMul F A]

/-- One translation step: if the resolvents of `t` violate the bound `c ^ 2`, then some translate of
`t` has the same value at `y` and a value at another point that is smaller by the factor `c⁻¹`. -/
private theorem exists_translate (hA : IsField A) {t : A} {x y : Spectrum A} {c : ℝ} (hc : 1 < c)
    (ht : c * x t < y t)
    (hno : ¬ ∀ μ : F, x t ≤ ‖μ‖ → ‖μ‖ ≤ c * x t →
      ∀ z : Spectrum A, ‖μ‖ * z (Ring.inverse (t - algebraMap F A μ)) ≤ c ^ 2) :
    ∃ (t' : A) (x' : Spectrum A),
      y t' = y t ∧ x' t' ≤ c⁻¹ * x t ∧ ‖t' - t‖ ≤ c * x t * ‖(1 : A)‖ := by
  push Not at hno
  obtain ⟨μ, -, h2, x', hlt⟩ := hno
  have hc0 : 0 < c := one_pos.trans hc
  have hy : y (t - algebraMap F A μ) = y t := by
    rw [sub_eq_add_neg]
    refine (y.isNonarchimedean F).add_eq_left_of_lt (map_neg_eq_map y) ?_
    rw [map_neg_eq_map, apply_algebraMap]
    exact h2.trans_lt ht
  refine ⟨t - algebraMap F A μ, x', hy, ?_, ?_⟩
  · have hw : t - algebraMap F A μ ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hy
      exact ((mul_nonneg hc0.le (apply_nonneg x t)).trans_lt ht).ne hy
    obtain ⟨b, hb⟩ := hA.mul_inv_cancel hw
    have hu : IsUnit (t - algebraMap F A μ) := isUnit_iff_exists_inv.2 ⟨b, hb⟩
    have hpos : 0 < x' (t - algebraMap F A μ) :=
      (apply_nonneg x' _).lt_of_ne' (hu.map x').ne_zero
    have hxi : x' (Ring.inverse (t - algebraMap F A μ)) = (x' (t - algebraMap F A μ))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one])
    rw [hxi, ← div_eq_mul_inv, lt_div_iff₀ hpos] at hlt
    rw [inv_mul_eq_div, le_div_iff₀ hc0]
    refine le_of_mul_le_mul_left ?_ hc0
    calc c * (x' (t - algebraMap F A μ) * c) = c ^ 2 * x' (t - algebraMap F A μ) := by ring
      _ ≤ c * x t := hlt.le.trans h2
  · rw [sub_sub_cancel_left, norm_neg, Algebra.algebraMap_eq_smul_one]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

variable [CompleteSpace A]

/-- In a Banach field there is no sequence `t n` whose steps are bounded by a geometric sequence,
whose values at one point `y` are a positive constant, and whose least values on the spectrum tend
to zero: the limit would be a nonzero element without an inverse. -/
private theorem false_of_translates (hA : IsField A) {t : ℕ → A} {x : ℕ → Spectrum A}
    {y : Spectrum A} {r B D E : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hB : 0 < B)
    (hy : ∀ n, y (t n) = B) (hx : ∀ n, x n (t n) ≤ D * r ^ n)
    (ht : ∀ n, ‖t (n + 1) - t n‖ ≤ E * r ^ n) : False := by
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric (f := t) r E hr1 fun n ↦ by
      rw [dist_comm, dist_eq_norm]
      exact ht n
  have hys : y s = B := tendsto_nhds_unique ((y.continuous.tendsto s).comp hs) (by
    simp only [Function.comp_def, hy]
    exact tendsto_const_nhds)
  obtain ⟨s', hs'⟩ := hA.mul_inv_cancel (a := s) (by
    rintro rfl
    exact hB.ne ((map_zero y).symm.trans hys))
  have hlim : Tendsto (fun n ↦ (D * r ^ n + ‖s - t n‖) * ‖s'‖) atTop
      (𝓝 ((D * 0 + 0) * ‖s'‖)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul _).add
      (by simpa using ((tendsto_const_nhds (x := s)).sub hs).norm)).mul_const _
  have hle (n : ℕ) : 1 ≤ (D * r ^ n + ‖s - t n‖) * ‖s'‖ := by
    have hsx : x n s ≤ D * r ^ n + ‖s - t n‖ := calc
      x n s = x n (t n + (s - t n)) := by rw [add_sub_cancel]
      _ ≤ x n (t n) + x n (s - t n) := map_add_le_add _ _ _
      _ ≤ _ := add_le_add (hx n) (apply_le_norm _ _)
    calc 1 = x n s * x n s' := by rw [← map_mul, hs', map_one]
      _ ≤ _ := mul_le_mul hsx (apply_le_norm _ _) (apply_nonneg _ _)
        ((apply_nonneg _ _).trans hsx)
  have := ge_of_tendsto' hlim hle
  norm_num at this

/-- In a Banach field, translations as in `exists_translate` cannot be repeated without end. -/
private theorem not_forall_exists_translate (hA : IsField A) {t₀ : A} {y z : Spectrum A} {c : ℝ}
    (hc : 1 < c) (h₀ : c * z t₀ < y t₀)
    (step : ∀ (t : A) (x : Spectrum A), c * x t < y t → ∃ (t' : A) (x' : Spectrum A),
      y t' = y t ∧ x' t' ≤ c⁻¹ * x t ∧ ‖t' - t‖ ≤ c * x t * ‖(1 : A)‖) : False := by
  have hc0 : 0 < c := one_pos.trans hc
  let T := {q : A × Spectrum A // c * q.2 q.1 < y q.1}
  have step' (q : T) : ∃ q' : T, y q'.val.1 = y q.val.1 ∧
      q'.val.2 q'.val.1 ≤ c⁻¹ * q.val.2 q.val.1 ∧
      ‖q'.val.1 - q.val.1‖ ≤ c * q.val.2 q.val.1 * ‖(1 : A)‖ := by
    obtain ⟨t', x', h1, h2, h3⟩ := step _ _ q.property
    have : c * x' t' < y t' := calc
      c * x' t' ≤ c * (c⁻¹ * q.val.2 q.val.1) := mul_le_mul_of_nonneg_left h2 hc0.le
      _ = q.val.2 q.val.1 := mul_inv_cancel_left₀ hc0.ne' _
      _ ≤ c * q.val.2 q.val.1 := le_mul_of_one_le_left (apply_nonneg _ _) hc.le
      _ < y q.val.1 := q.property
      _ = y t' := h1.symm
    exact ⟨⟨(t', x'), this⟩, h1, h2, h3⟩
  choose next hn1 hn2 hn3 using step'
  let q (n : ℕ) : T := next^[n] ⟨(t₀, z), h₀⟩
  have hq (n : ℕ) : q (n + 1) = next (q n) := Function.iterate_succ_apply' _ _ _
  have hy (n : ℕ) : y (q n).val.1 = y t₀ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hq, hn1, ih]
  have hx (n : ℕ) : (q n).val.2 (q n).val.1 ≤ z t₀ * c⁻¹ ^ n := by
    induction n with
    | zero => simp [q]
    | succ n ih =>
      rw [hq]
      calc _ ≤ c⁻¹ * (q n).val.2 (q n).val.1 := hn2 _
        _ ≤ c⁻¹ * (z t₀ * c⁻¹ ^ n) := mul_le_mul_of_nonneg_left ih (inv_nonneg.2 hc0.le)
        _ = z t₀ * c⁻¹ ^ (n + 1) := by ring
  refine false_of_translates hA (E := c * z t₀ * ‖(1 : A)‖) (inv_nonneg.2 hc0.le)
    (inv_lt_one_of_one_lt₀ hc) ((mul_nonneg hc0.le (apply_nonneg z t₀)).trans_lt h₀) hy hx
    fun n ↦ ?_
  rw [hq]
  calc _ ≤ c * (q n).val.2 (q n).val.1 * ‖(1 : A)‖ := hn3 _
    _ ≤ c * (z t₀ * c⁻¹ ^ n) * ‖(1 : A)‖ := by gcongr; exact hx n
    _ = c * z t₀ * ‖(1 : A)‖ * c⁻¹ ^ n := by ring

/-- If an element of a Banach field takes two values on the spectrum, then some element has bounded
resolvents on the scalars with norm in an interval inside its range of values. -/
private theorem exists_resolvent_bound (hA : IsField A) {t₀ : A} {y z : Spectrum A}
    (h : z t₀ < y t₀) :
    ∃ (t : A) (a b C : ℝ), 0 < a ∧ a < b ∧ 1 ≤ C ∧ (∃ z : Spectrum A, z t ≤ a) ∧
      (∃ y : Spectrum A, b ≤ y t) ∧ (∀ μ : F, IsUnit (t - algebraMap F A μ)) ∧
      ∀ μ : F, a ≤ ‖μ‖ → ‖μ‖ ≤ b →
        ∀ x : Spectrum A, ‖μ‖ * x (Ring.inverse (t - algebraMap F A μ)) ≤ C := by
  have hunit {a : A} (ha : a ≠ 0) : IsUnit a := isUnit_iff_exists_inv.2 (hA.mul_inv_cancel ha)
  have hpos {a : A} (ha : a ≠ 0) (x : Spectrum A) : 0 < x a :=
    (apply_nonneg x a).lt_of_ne' ((hunit ha).map x).ne_zero
  have hz : 0 < z t₀ := hpos (by rintro rfl; simp at h) z
  obtain ⟨c, hc1, hc⟩ := exists_between ((one_lt_div hz).2 h)
  by_contra hcon
  refine not_forall_exists_translate hA hc1 ((lt_div_iff₀ hz).1 hc) fun t x ht ↦
    exists_translate (F := F) hA hc1 ht fun hres ↦ hcon ?_
  have hxt : 0 < x t := hpos (by rintro rfl; simp at ht) x
  refine ⟨t, x t, c * x t, c ^ 2, hxt, lt_mul_of_one_lt_left hxt hc1, one_le_pow₀ hc1.le,
    ⟨x, le_rfl⟩, ⟨y, ht.le⟩, fun μ ↦ hunit (sub_ne_zero.2 ?_), hres⟩
  -- a scalar takes the same value at `x` and `y`
  rintro rfl
  simp only [apply_algebraMap] at ht hxt
  exact ht.not_ge (le_mul_of_one_le_left hxt.le hc1.le)

omit [CompleteSpace A] in
include F in
/-- The partial products of a sequence of cutoffs with disjoint transition intervals
`[s (2 * k), s (2 * k + 1)]` form a Cauchy sequence in a uniform normed algebra. -/
private theorem cauchySeq_prod_cutoff [Nonempty (Spectrum A)] {K : ℝ}
    (hK : ∀ a : A, ‖a‖ ≤ K * smoothingFun (normRingSeminorm A) a) {t : A} {C : ℝ} (hC : 1 ≤ C)
    {s : ℕ → ℝ} (hs : StrictMono s) {u : ℕ → A}
    (hu : ∀ (k : ℕ) (x : Spectrum A), x (u k) ≤ C ∧ x (1 - u k) ≤ C ∧
      (x t ≤ s (2 * k) → x (1 - u k) ≤ (1 / 2) ^ (k + 1)) ∧
      (s (2 * k + 1) ≤ x t → x (u k) ≤ (1 / 2) ^ (k + 1))) :
    CauchySeq fun n ↦ ∏ k ∈ Finset.range n, u k := by
  have hC0 : 0 < C := one_pos.trans_le hC
  have hpow (k : ℕ) : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 (x : Spectrum A) (k : ℕ) (h : 1 < x (u k)) : s (2 * k) < x t ∧ x t < s (2 * k + 1) := by
    constructor <;> by_contra! h' <;> refine h.not_ge ?_
    · have := apply_one_sub_le (x.isNonarchimedean F) (1 - u k)
      rw [sub_sub_cancel] at this
      exact this.trans (max_le le_rfl (((hu k x).2.2.1 h').trans (hpow k)))
    · exact ((hu k x).2.2.2 h').trans (hpow k)
  have hprod (x : Spectrum A) (n : ℕ) : x (∏ k ∈ Finset.range n, u k) ≤ C := by
    rw [map_prod]
    refine Finset.prod_le_of_forall_one_lt_eq (fun k _ ↦ apply_nonneg x _) hC
      (fun k _ ↦ (hu k x).1) fun i _ j _ hi hj ↦ ?_
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ((h1 x i hi).2.trans_le (hs.monotone (by omega))).not_gt (h1 x j hj).1
    · exact ((h1 x j hj).2.trans_le (hs.monotone (by omega))).not_gt (h1 x i hi).1
  have hhigh (x : Spectrum A) (n : ℕ) (h : s (2 * n) < x t) :
      x (∏ k ∈ Finset.range n, u k) ≤ C * (1 / 2) ^ n := by
    cases n with
    | zero => simpa using hC
    | succ m =>
      rw [Finset.prod_range_succ, map_mul]
      exact mul_le_mul (hprod x m) ((hu m x).2.2.2 ((hs.monotone (by omega)).trans h.le))
        (apply_nonneg _ _) hC0.le
  refine cauchySeq_of_le_geometric (1 / 2) (|K| * (C * C)) (by norm_num) fun n ↦ ?_
  rw [dist_eq_norm, Finset.prod_range_succ, ← mul_one_sub]
  obtain ⟨x, hx⟩ := exists_apply_eq_smoothingFun ((∏ k ∈ Finset.range n, u k) * (1 - u n))
  have hxn : x ((∏ k ∈ Finset.range n, u k) * (1 - u n)) ≤ C * C * (1 / 2) ^ n := by
    rw [map_mul]
    rcases le_or_gt (x t) (s (2 * n)) with h | h
    · calc _ ≤ C * (1 / 2) ^ (n + 1) :=
            mul_le_mul (hprod x n) ((hu n x).2.2.1 h) (apply_nonneg _ _) hC0.le
        _ = C * (1 / 2) * (1 / 2) ^ n := by ring
        _ ≤ C * C * (1 / 2) ^ n := by gcongr; linarith
    · calc _ ≤ C * (1 / 2) ^ n * C :=
            mul_le_mul (hhigh x n h) (hu n x).2.1 (apply_nonneg _ _) (by positivity)
        _ = C * C * (1 / 2) ^ n := by ring
  calc _ ≤ K * x ((∏ k ∈ Finset.range n, u k) * (1 - u n)) := by rw [hx]; exact hK _
    _ ≤ |K| * (C * C * (1 / 2) ^ n) :=
        mul_le_mul (le_abs_self K) hxn (apply_nonneg _ _) (abs_nonneg K)
    _ = |K| * (C * C) * (1 / 2) ^ n := by ring

include F in
/-- **The Berkovich spectrum of a uniform Banach field has at most one point** (Kedlaya,
Theorem 3.7). Here `A` is a commutative Banach algebra over a densely normed nonarchimedean field
`F`, its underlying ring is a field, and its norm is bounded by a multiple of its spectral
seminorm. -/
theorem subsingleton_of_isField (hA : IsField A)
    (hu : ∃ K : ℝ, ∀ a : A, ‖a‖ ≤ K * smoothingFun (normRingSeminorm A) a) :
    Subsingleton (Spectrum A) := by
  suffices key : ∀ (t : A) (y z : Spectrum A), ¬ z t < y t from
    ⟨fun y z ↦ ext fun t ↦ le_antisymm (not_lt.1 (key t y z)) (not_lt.1 (key t z y))⟩
  intro t₀ y₀ z₀ h
  obtain ⟨K, hK⟩ := hu
  obtain ⟨t, a, b, C, ha, hab, hC, ⟨z, hz⟩, ⟨y, hy⟩, hunit, hres⟩ :=
    exists_resolvent_bound F hA h
  obtain ⟨s, hs, hsm, -⟩ := exists_seq_strictMono_tendsto' hab
  choose u hu using fun k : ℕ ↦ exists_cutoff (p := s (2 * k)) (q := s (2 * k + 1))
    (ε := (1 / 2) ^ (k + 1)) hC (ha.trans (hsm _).1).le (hs (Nat.lt_succ_self _)) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hunit
    fun μ h1 h2 ↦ hres μ ((hsm _).1.le.trans h1) (h2.trans (hsm _).2.le)
  have : Nonempty (Spectrum A) := ⟨y⟩
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete (cauchySeq_prod_cutoff F hK hC hs hu)
  -- the limit is not zero, since every cutoff has the value `1` at `z`
  have hz1 (k : ℕ) : z (u k) = 1 := by
    have hlt : z (1 - u k) < 1 := ((hu k z).2.2.1 (hz.trans (hsm _).1.le)).trans_lt
      (pow_lt_one₀ (by norm_num) (by norm_num) k.succ_ne_zero)
    calc z (u k) = z (1 + -(1 - u k)) := by rw [← sub_eq_add_neg, sub_sub_cancel]
      _ = z 1 := (z.isNonarchimedean F).add_eq_left_of_lt (map_neg_eq_map z)
        (by rwa [map_neg_eq_map, map_one])
      _ = 1 := map_one z
  have hzY : z Y = 1 := tendsto_nhds_unique ((z.continuous.tendsto Y).comp hY)
    (by simp [Function.comp_def, map_prod, hz1])
  -- the limit is not a unit, since the values of the partial products at `y` tend to zero
  have hle (n : ℕ) : y (∏ k ∈ Finset.range n, u k) ≤ (1 / 2) ^ n := by
    rw [map_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ ↦ (1 / 2 : ℝ)) (fun k _ ↦ apply_nonneg y _)
      fun k _ ↦ ((hu k y).2.2.2 ((hsm _).2.le.trans hy)).trans ?_).trans (by simp)
    exact pow_le_of_le_one (by norm_num) (by norm_num) k.succ_ne_zero
  have hyY : y Y = 0 := tendsto_nhds_unique ((y.continuous.tendsto Y).comp hY)
    (squeeze_zero (fun n ↦ apply_nonneg y _) hle
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  obtain ⟨Y', hY'⟩ := hA.mul_inv_cancel (a := Y) (by rintro rfl; simp at hzY)
  have h01 := congrArg y hY'
  rw [map_mul, hyY, zero_mul, map_one] at h01
  exact zero_ne_one h01

include F in
/-- **The spectral seminorm of a uniform Banach field is multiplicative**, over a densely normed
nonarchimedean field `F` (Kedlaya, Theorem 3.7). -/
theorem smoothingFun_mul_of_isField (hA : IsField A)
    (hu : ∃ K : ℝ, ∀ a : A, ‖a‖ ≤ K * smoothingFun (normRingSeminorm A) a) (a b : A) :
    smoothingFun (normRingSeminorm A) (a * b) =
      smoothingFun (normRingSeminorm A) a * smoothingFun (normRingSeminorm A) b := by
  have := hA.nontrivial
  have := subsingleton_of_isField F hA hu
  obtain ⟨x⟩ : Nonempty (Spectrum A) := inferInstance
  have key (a : A) : smoothingFun (normRingSeminorm A) a = x a := by
    obtain ⟨y, hy⟩ := exists_apply_eq_smoothingFun a
    rw [← hy, Subsingleton.elim x y]
  simp only [key, map_mul]

include F in
/-- A commutative Banach algebra with power-multiplicative norm over a densely normed
nonarchimedean field `F` has a multiplicative norm if its underlying ring is a field. -/
theorem normMulClass_of_isField (hA : IsField A) (h : IsPowMul (norm : A → ℝ)) :
    NormMulClass A := by
  have := hA.nontrivial
  have key (a : A) : smoothingFun (normRingSeminorm A) a = ‖a‖ := by
    obtain ⟨x, hx⟩ := exists_apply_eq_norm_of_isPowMul h a
    exact le_antisymm (smoothingFun_le_self (normRingSeminorm A) a)
      (hx.ge.trans (x.apply_le_smoothingFun a))
  exact ⟨fun a b ↦ by
    simpa only [key] using
      smoothingFun_mul_of_isField F hA ⟨1, fun a ↦ by rw [key, one_mul]⟩ a b⟩

end NormedCommRing

end TauCeti.Spectrum
