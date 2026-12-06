/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Quotient.Basic
public import TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Basic
public import TauCeti.Topology.Algebra.WeightedProjectiveSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Isotropy

/-!
# The Delzant quotient of the weighted simplex is a weighted projective space

Let `Δ_(w, a)` be the weighted simplex `{y | 0 ≤ y (e k) for every k, ∑ k, w k y (e k) ≤ a}` of
size `a > 0` and positive integer weights `w k`, presented by the normals `e k` and `-w` of
`ℤ^κ` with support constants `0` and `-a` (`TauCeti.Toric.weightedSimplexNormal`,
`TauCeti.Toric.simplexSupport`). Its facets are indexed by `Option κ`, so Delzant's construction
(`TauCeti.Toric.DelzantQuotient`) takes place in `ℂ^(Option κ)`, with real coordinates
`z_o = q_o + i p_o`. The level is the weighted sphere `|z_none|² + ∑ k, w k |z_k|² = 2a` and the
kernel torus is the circle acting with the weights `(1, w)`
(`TauCeti.Toric.mem_delzantLevel_weightedSimplex_iff`,
`TauCeti.Toric.mem_ker_facetTorusHom_weightedSimplex_iff`). This file identifies the quotient with
the weighted projective space `ℙ(1, w₁, …, wₙ)`: the quotient of the nonzero vectors of
`ℂ^(Option κ)` by the weighted scaling `c • z = (c z_none, c ^ (w k) z_k)` of `ℂˣ`
(`TauCeti.WeightedProjectiveSpace ℂ (weightedSimplexWeight w)`).

* **One circle orbit on each weighted line.** For any finite family of positive weights `W` and
  a nonzero vector `v`, the function `t ↦ ∑ i, W i (t ^ W i)² |v_i|²` is strictly increasing on
  `t ≥ 0`, vanishes at `0` and is unbounded. So exactly one positive real scaling of `v` lies on
  each weighted sphere (`TauCeti.Toric.existsUnique_pos_sum_natCast_mul_pow_sq_mul_norm_sq_eq`),
  and it depends continuously on `v`. For `W = (1, w)` and the sphere of radius `√(2a)` this is
  the level. Two points of the level related by a weighted scaling `c` therefore have `|c| = 1`,
  and the scaling by `c = e^(iφ)` is the action of the element of the kernel torus with angle
  `-φ`. Hence two points of the level have the same class in the Delzant quotient exactly when
  they span the same weighted line
  (`TauCeti.Toric.DelzantQuotient.mk_eq_mk_iff_weightedProjectiveSpace_mk_eq`).
* **The quotient is `ℙ(1, w)`.** So `z ↦ [z]` descends to a homeomorphism from the Delzant quotient
  onto the weighted projective space, whose inverse sends `[v]` to the class of the positive real
  scaling of `v` lying on the level
  (`TauCeti.Toric.DelzantQuotient.weightedSimplexHomeomorph`). For unit weights, followed by
  `TauCeti.WeightedProjectiveSpace.homeomorphProjectivization`, it is again `[z] ↦ [z]`, the
  identification of the Delzant quotient of the standard simplex with `ℂPⁿ` of
  `TauCeti.Toric.DelzantQuotient.simplexHomeomorph`.
* **The moment map.** Under this homeomorphism the reduced moment map of the residual torus sends
  `[v]` to the covector with coordinates `(t ^ w k)² |v_(some k)|² / 2`, where `t > 0` is the
  scaling with `∑ o, W o (t ^ W o)² |v_o|² = 2a`
  (`TauCeti.Toric.DelzantQuotient.reducedMomentMap_weightedSimplexHomeomorph_symm_mk_apply`).

The homeomorphism records only the topology of the quotient. The points of `ℙ(1, w)` over the
vertex `(a / w p) e p*` of the weighted simplex have isotropy of order `w p` in the kernel torus
(`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_smul_proj`), and
these finite stabilizers are not erased. No coprimality of the weights is needed: the kernel torus
is a circle for all weights, because the weight of `z_none` is `1`.

The convention is the one of `TauCeti.Toric.DelzantQuotient`: the torus acts by
`z_o ↦ e^(-iθ_o) z_o` and the moment map is `⟨μ(z), t⟩ = ∑ o, t_o (|z_o|² / 2 + c_o)`.

## Main definitions

* `TauCeti.Toric.weightedSimplexWeight w`: the weights `(1, w)` of `ℙ(1, w)`, indexed by
  `Option κ`.
* `TauCeti.Toric.DelzantQuotient.weightedSimplexHomeomorph`: the homeomorphism from the Delzant
  quotient of the weighted simplex onto `ℙ(1, w)`, by `[z] ↦ [z]`.

## Main results

* `TauCeti.Toric.mem_delzantLevel_weightedSimplex_iff_sum_norm_sq`: the level in complex
  coordinates.
* `TauCeti.Toric.existsUnique_pos_sum_natCast_mul_pow_sq_mul_norm_sq_eq`: for positive weights,
  each nonzero vector has exactly one positive real scaling on each weighted sphere.
* `TauCeti.Toric.DelzantQuotient.mk_eq_mk_iff_weightedProjectiveSpace_mk_eq`: two points of the
  level have the same class exactly when they span the same weighted line.
* `TauCeti.Toric.DelzantQuotient.weightedSimplexHomeomorph_mk`: the homeomorphism sends the class of
  `z = q + i p` to the weighted line `[z]`.
* `TauCeti.Toric.DelzantQuotient.reducedMomentMap_weightedSimplexHomeomorph_symm_mk_apply`: the
  reduced moment map of `ℙ(1, w)`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 9
  (weighted projective spaces as toric orbifolds).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 29 (Delzant's construction).
-/

public section

noncomputable section

open Complex (I)
open Real Set Filter Topology

namespace TauCeti.Toric

variable {κ : Type*}

/-- The weights `(1, w)` of the weighted projective space `ℙ(1, w)`, indexed by `Option κ`: the
weight `1` of the homogeneous coordinate `none` and the weight `w k` of the coordinate `some k`.
-/
def weightedSimplexWeight (w : κ → ℕ) : Option κ → ℕ
  | none => 1
  | some k => w k

@[simp]
theorem weightedSimplexWeight_none (w : κ → ℕ) : weightedSimplexWeight w none = 1 :=
  (rfl)

@[simp]
theorem weightedSimplexWeight_some (w : κ → ℕ) (k : κ) : weightedSimplexWeight w (some k) = w k :=
  (rfl)

theorem weightedSimplexWeight_ne_zero {w : κ → ℕ} (hw : ∀ k, w k ≠ 0) (o : Option κ) :
    weightedSimplexWeight w o ≠ 0 := by
  cases o with
  | none => exact one_ne_zero
  | some k => exact hw k

/-! ### Positive real scalings onto a weighted sphere -/

section Normalization

variable {ι : Type*} [Fintype ι] {W : ι → ℕ} {b : ℝ}

/-- The weighted norm `∑ i, W i (t ^ W i)² |v_i|²` of the real scaling of `v` by `t`. -/
private def scaledNormSq (W : ι → ℕ) (v : ι → ℂ) (t : ℝ) : ℝ :=
  ∑ i, (W i : ℝ) * (t ^ W i) ^ 2 * ‖v i‖ ^ 2

private theorem continuous_scaledNormSq_left (t : ℝ) :
    Continuous fun v : ι → ℂ ↦ scaledNormSq W v t := by
  unfold scaledNormSq
  fun_prop

private theorem continuous_scaledNormSq_right (v : ι → ℂ) :
    Continuous (scaledNormSq W v) := by
  unfold scaledNormSq
  fun_prop

private theorem scaledNormSq_zero (hW : ∀ i, W i ≠ 0) (v : ι → ℂ) :
    scaledNormSq W v 0 = 0 := by
  unfold scaledNormSq
  simp [zero_pow (hW _)]

/-- If `v` has a nonzero coordinate of positive weight, the weighted norm of its real scaling by
`t` is strictly increasing in `t ≥ 0`. -/
private theorem strictMonoOn_scaledNormSq {v : ι → ℂ} {i : ι} (hW : W i ≠ 0) (hi : v i ≠ 0) :
    StrictMonoOn (scaledNormSq W v) (Ici 0) := by
  intro r hr s _ hrs
  have hr : 0 ≤ r := hr
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · have := pow_nonneg hr (W j)
    gcongr
  have hpow : r ^ W i < s ^ W i := pow_lt_pow_left₀ hrs hr hW
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hpow (pow_nonneg hr _) two_ne_zero) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hW)))
    (pow_pos (norm_pos_iff.2 hi) 2)

/-- For positive weights and a nonzero vector, the weighted norm of its real scaling by `t` is
strictly increasing in `t ≥ 0`. -/
private theorem strictMonoOn_scaledNormSq_of_ne_zero (hW : ∀ i, W i ≠ 0) {v : ι → ℂ}
    (hv : v ≠ 0) : StrictMonoOn (scaledNormSq W v) (Ici 0) :=
  have hi := (Function.ne_iff.1 hv).choose_spec
  strictMonoOn_scaledNormSq (hW _) hi

/-- For `t ≥ 1` the weighted norm of the real scaling of `v` by `t` is at least `t²` times the
weighted norm of `v`. -/
private theorem mul_scaledNormSq_one_le (hW : ∀ i, W i ≠ 0) (v : ι → ℂ) {t : ℝ}
    (ht : 1 ≤ t) : t ^ 2 * scaledNormSq W v 1 ≤ scaledNormSq W v t := by
  unfold scaledNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h : t ≤ t ^ W i := le_self_pow₀ ht (hW i)
  simp only [one_pow, mul_one]
  have : t ^ 2 ≤ (t ^ W i) ^ 2 := by gcongr
  nlinarith [sq_nonneg ‖v i‖, (Nat.cast_nonneg (W i) : (0 : ℝ) ≤ _),
    mul_nonneg (Nat.cast_nonneg (W i) : (0 : ℝ) ≤ _) (sq_nonneg ‖v i‖)]

private theorem scaledNormSq_one_pos (hW : ∀ i, W i ≠ 0) {v : ι → ℂ} (hv : v ≠ 0) :
    0 < scaledNormSq W v 1 := by
  rw [← scaledNormSq_zero hW v]
  exact strictMonoOn_scaledNormSq_of_ne_zero hW hv (mem_Ici.2 le_rfl)
    (show (0 : ℝ) ≤ 1 by norm_num) one_pos

/-- **Each nonzero vector has exactly one positive real scaling on a weighted sphere.** For a
finite family of positive weights `W`, a nonzero vector `v : ι → ℂ` and `b > 0`, there is exactly
one `t > 0` with `∑ i, W i (t ^ W i)² |v_i|² = b`. -/
theorem existsUnique_pos_sum_natCast_mul_pow_sq_mul_norm_sq_eq (hW : ∀ i, W i ≠ 0) (hb : 0 < b)
    {v : ι → ℂ} (hv : v ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ ∑ i, (W i : ℝ) * (t ^ W i) ^ 2 * ‖v i‖ ^ 2 = b := by
  -- The sum in the statement is the private weighted norm `scaledNormSq W v t`.
  change ∃! t : ℝ, 0 < t ∧ scaledNormSq W v t = b
  have hS := scaledNormSq_one_pos hW hv
  -- Scaling by `R = max 1 (b / S)` overshoots the sphere, since `R² S ≥ R S ≥ b`.
  set R := max 1 (b / scaledNormSq W v 1)
  have hR : 1 ≤ R := le_max_left _ _
  have hRS : b ≤ scaledNormSq W v R := by
    refine le_trans ?_ (mul_scaledNormSq_one_le hW v hR)
    have h1 : b / scaledNormSq W v 1 * scaledNormSq W v 1 ≤ R * scaledNormSq W v 1 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hS.le
    rw [div_mul_cancel₀ _ hS.ne'] at h1
    nlinarith
  obtain ⟨t, ⟨ht₀, -⟩, ht⟩ := intermediate_value_Icc (zero_le_one.trans hR)
    (continuous_scaledNormSq_right v).continuousOn
    ⟨by rw [scaledNormSq_zero hW]; exact hb.le, hRS⟩
  have htpos : 0 < t := by
    refine ht₀.lt_of_ne fun h ↦ ?_
    rw [← h, scaledNormSq_zero hW] at ht
    linarith
  refine ⟨t, ⟨htpos, ht⟩, fun t' ⟨ht', ht'eq⟩ ↦ ?_⟩
  exact (strictMonoOn_scaledNormSq_of_ne_zero hW hv).injOn ht'.le htpos.le (ht'eq.trans ht.symm)

/-- The weighted norm of a weighted scaling of `v` by `c` is that of the real scaling of `v` by
`|c|`. -/
private theorem scaledNormSq_weightedScale (c : ℂˣ) (v : ι → ℂ) (t : ℝ) :
    scaledNormSq W (weightedScale W c v) t = scaledNormSq W v (t * ‖(c : ℂ)‖) := by
  unfold scaledNormSq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedScale_apply, norm_mul, norm_pow]
  ring

/-- The positive real scaling of a nonzero vector onto the weighted sphere of radius `√b`. -/
private def levelScale (hW : ∀ i, W i ≠ 0) (hb : 0 < b) (v : {v : ι → ℂ // v ≠ 0}) : ℝ :=
  (existsUnique_pos_sum_natCast_mul_pow_sq_mul_norm_sq_eq hW hb v.property).exists.choose

private theorem levelScale_pos (hW : ∀ i, W i ≠ 0) (hb : 0 < b) (v : {v : ι → ℂ // v ≠ 0}) :
    0 < levelScale hW hb v :=
  (existsUnique_pos_sum_natCast_mul_pow_sq_mul_norm_sq_eq hW hb v.property).exists.choose_spec.1

private theorem scaledNormSq_levelScale (hW : ∀ i, W i ≠ 0) (hb : 0 < b)
    (v : {v : ι → ℂ // v ≠ 0}) : scaledNormSq W v (levelScale hW hb v) = b :=
  (existsUnique_pos_sum_natCast_mul_pow_sq_mul_norm_sq_eq hW hb v.property).exists.choose_spec.2

private theorem levelScale_eq (hW : ∀ i, W i ≠ 0) (hb : 0 < b) (v : {v : ι → ℂ // v ≠ 0})
    {t : ℝ} (ht : 0 < t) (htv : scaledNormSq W v t = b) : levelScale hW hb v = t :=
  (existsUnique_pos_sum_natCast_mul_pow_sq_mul_norm_sq_eq hW hb v.property).unique
    ⟨levelScale_pos hW hb v, scaledNormSq_levelScale hW hb v⟩ ⟨ht, htv⟩

/-- The positive real scaling onto the weighted sphere, as a unit of `ℂ`. -/
private def levelUnit (hW : ∀ i, W i ≠ 0) (hb : 0 < b) (v : {v : ι → ℂ // v ≠ 0}) : ℂˣ :=
  Units.mk0 ((levelScale hW hb v : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 (levelScale_pos hW hb v).ne')

/-- The positive real scaling onto the weighted sphere depends continuously on the vector: it is
the root of a family of strictly increasing functions depending continuously on the vector. -/
private theorem continuous_levelScale (hW : ∀ i, W i ≠ 0) (hb : 0 < b) :
    Continuous (levelScale (ι := ι) hW hb) := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · -- Below the root of `v₀` the weighted norm is less than `b`, and stays so nearby.
    rcases lt_or_ge l 0 with hl₀ | hl₀
    · exact Eventually.of_forall fun v ↦ hl₀.trans (levelScale_pos hW hb v)
    have hlt : scaledNormSq W v₀ l < b := by
      rw [← scaledNormSq_levelScale hW hb v₀]
      exact strictMonoOn_scaledNormSq_of_ne_zero hW v₀.property hl₀ (levelScale_pos hW hb v₀).le hl
    filter_upwards [((continuous_scaledNormSq_left l).comp continuous_subtypeVal).continuousAt
      |>.eventually (gt_mem_nhds hlt)] with v hv
    by_contra! hle
    have := (strictMonoOn_scaledNormSq_of_ne_zero hW v.property).monotoneOn
      (levelScale_pos hW hb v).le hl₀ hle
    rw [scaledNormSq_levelScale] at this
    exact (this.trans_lt hv).false
  · -- Above the root of `v₀` the weighted norm is greater than `b`, and stays so nearby.
    have hu₀ : 0 ≤ u := (levelScale_pos hW hb v₀).le.trans hu.le
    have hgt : b < scaledNormSq W v₀ u := by
      rw [← scaledNormSq_levelScale hW hb v₀]
      exact strictMonoOn_scaledNormSq_of_ne_zero hW v₀.property (levelScale_pos hW hb v₀).le hu₀ hu
    filter_upwards [((continuous_scaledNormSq_left u).comp continuous_subtypeVal).continuousAt
      |>.eventually (lt_mem_nhds hgt)] with v hv
    by_contra! hle
    have := (strictMonoOn_scaledNormSq_of_ne_zero hW v.property).monotoneOn hu₀
      (levelScale_pos hW hb v).le hle
    rw [scaledNormSq_levelScale] at this
    exact (hv.trans_le this).false

end Normalization

variable [Fintype κ] {w : κ → ℕ} {a : ℝ}

variable [DecidableEq κ]

/-! ### The level in complex coordinates -/

/-- **The level of the weighted simplex in complex coordinates.** A point `z = q + i p` of
`ℂ^(Option κ)` lies on the level of the weighted simplex of size `a` exactly when
`∑ o, W o |z_o|² = 2a`, for the weights `W = (1, w)`. -/
theorem mem_delzantLevel_weightedSimplex_iff_sum_norm_sq
    {x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)} :
    x ∈ delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
        (simplexSupport a) ↔
      ∑ o, (weightedSimplexWeight w o : ℝ) *
          ‖(complexEuclideanEquivRealProd (Option κ)).symm x o‖ ^ 2 = 2 * a := by
  rw [mem_delzantLevel_weightedSimplex_iff, Fintype.sum_option]
  simp [complexEuclideanEquivRealProd_symm_apply, Complex.sq_norm, Complex.normSq_add_mul_I]

/-! ### Weighted scalings of points of the level -/

/-- The angle `(W o φ)_o ∈ (ℝ / 2πℤ)^(Option κ)` of the weighted circle, for the weights
`W = (1, w)`; it lies in the kernel torus of the weighted simplex. -/
private def weightedAngle (w : κ → ℕ) (φ : ℝ) : Option κ → AddCircle (2 * π) :=
  fun o ↦ ((weightedSimplexWeight w o * φ : ℝ) : AddCircle (2 * π))

omit [Fintype κ] [DecidableEq κ] in
private theorem weightedAngle_none (φ : ℝ) : weightedAngle w φ none = φ := by
  simp only [weightedAngle, weightedSimplexWeight_none, Nat.cast_one, one_mul]

omit [Fintype κ] [DecidableEq κ] in
private theorem weightedAngle_some (φ : ℝ) (k : κ) :
    weightedAngle w φ (some k) = w k • (φ : AddCircle (2 * π)) := by
  simp only [weightedAngle, weightedSimplexWeight_some]
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

omit [Fintype κ] [DecidableEq κ] in
private theorem weightedAngle_eq (φ : ℝ) :
    weightedAngle w φ = fun o ↦ ((fun o ↦ weightedSimplexWeight w o * φ) o : AddCircle (2 * π)) :=
  (rfl)

private theorem weightedAngle_mem_ker (φ : ℝ) :
    weightedAngle w φ ∈
      (facetTorusHom ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w) (2 * π)).ker :=
  mem_ker_facetTorusHom_weightedSimplex_iff.2 fun k ↦ by
    rw [weightedAngle_some, weightedAngle_none]

/-- The weighted circle element of angle `φ` multiplies the complex coordinates by the weighted
scaling by `e^(-iφ)`. -/
private theorem complexEuclideanEquivRealProd_symm_weightedAngle_vadd (φ : ℝ)
    (x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    ⇑((complexEuclideanEquivRealProd (Option κ)).symm ↑(weightedAngle w φ +ᵥ x)) =
      weightedScale (weightedSimplexWeight w) (Circle.toUnits (Circle.exp (-φ)))
        ⇑((complexEuclideanEquivRealProd (Option κ)).symm x) := by
  funext o
  rw [coe_vadd_delzantLevel, weightedAngle_eq, torusRotation_coe,
    complexEuclideanEquivRealProd_symm_weightRotation_apply, weightedScale_apply,
    Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, ← Complex.exp_natCast_mul,
    Complex.ofReal_cos, Complex.ofReal_sin,
    ← Complex.exp_mul_I]
  congr 2
  simp only [Pi.neg_apply]
  push_cast
  ring

/-- The complex coordinates of a point of the level of the weighted simplex of size `a > 0` do not
all vanish. -/
theorem complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex
    (ha : 0 < a) {x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)}
    (hx : x ∈ delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    ⇑((complexEuclideanEquivRealProd (Option κ)).symm x) ≠ 0 := by
  intro h
  rw [mem_delzantLevel_weightedSimplex_iff_sum_norm_sq, h] at hx
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Finset.sum_const_zero] at hx
  linarith

/-- The weighted norm of a point of the level, read through its complex coordinates. -/
private theorem scaledNormSq_one_of_mem_delzantLevel
    {x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)}
    (hx : x ∈ delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    scaledNormSq (weightedSimplexWeight w) ⇑((complexEuclideanEquivRealProd (Option κ)).symm x) 1 =
      2 * a := by
  rw [mem_delzantLevel_weightedSimplex_iff_sum_norm_sq] at hx
  simpa [scaledNormSq] using hx

namespace DelzantQuotient

/-- **The Delzant quotient of the weighted simplex identifies weighted lines.** Two points `x`
and `y` of the level of the weighted simplex of size `a > 0` have the same
class in the Delzant quotient exactly when their complex coordinates span the same line of the
weighted projective space `ℙ(1, w)`. -/
theorem mk_eq_mk_iff_weightedProjectiveSpace_mk_eq (ha : 0 < a)
    {x y : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)} :
    mk x = mk y ↔
      WeightedProjectiveSpace.mk (weightedSimplexWeight w)
          ⇑((complexEuclideanEquivRealProd (Option κ)).symm x)
          (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
            x.property) =
        WeightedProjectiveSpace.mk (weightedSimplexWeight w)
          ⇑((complexEuclideanEquivRealProd (Option κ)).symm y)
          (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
            y.property) := by
  rw [mk_eq_mk_iff, WeightedProjectiveSpace.mk_eq_mk_iff]
  constructor
  · -- The kernel torus is the weighted circle, which acts by weighted scalings.
    rintro ⟨θ, hθ, rfl⟩
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (θ none)
    obtain rfl : weightedAngle w φ = θ := by
      funext o
      cases o with
      | none => rw [weightedAngle_none, ← hφ]
      | some k =>
        rw [weightedAngle_some, (mem_ker_facetTorusHom_weightedSimplex_iff.1 hθ) k, ← hφ]
    exact ⟨Circle.toUnits (Circle.exp (-φ)),
      (complexEuclideanEquivRealProd_symm_weightedAngle_vadd φ y).symm⟩
  · -- A weighted scaling between two points of the level has modulus one, so it is the action of
    -- an element of the weighted circle.
    rintro ⟨c, hc⟩
    -- Some coordinate of `y` of positive weight is nonzero, as the weighted norm of `y` is `2a`.
    obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((scaledNormSq_one_of_mem_delzantLevel y.property).trans_ne (by positivity))
    have hW : weightedSimplexWeight w o ≠ 0 := fun h ↦ ho (by simp [h])
    have hyo : (complexEuclideanEquivRealProd (Option κ)).symm y o ≠ 0 := fun h ↦ ho (by simp [h])
    have hnorm : ‖(c : ℂ)‖ = 1 := by
      have h := scaledNormSq_weightedScale (W := weightedSimplexWeight w) c
        (⇑((complexEuclideanEquivRealProd (Option κ)).symm y)) 1
      rw [hc, scaledNormSq_one_of_mem_delzantLevel x.property, one_mul,
        ← scaledNormSq_one_of_mem_delzantLevel y.property] at h
      exact (strictMonoOn_scaledNormSq hW hyo).injOn (norm_nonneg _) zero_le_one h.symm
    have hc' : c = Circle.toUnits (Circle.exp (-(-Complex.arg c))) := by
      ext
      rw [Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, neg_neg]
      simpa [hnorm] using (Complex.norm_mul_exp_arg_mul_I (c : ℂ)).symm
    refine ⟨weightedAngle w (-Complex.arg c), weightedAngle_mem_ker _,
      Subtype.ext ((complexEuclideanEquivRealProd _).symm.injective (PiLp.ext fun o ↦ ?_))⟩
    have h := congrFun (complexEuclideanEquivRealProd_symm_weightedAngle_vadd (-Complex.arg c) y) o
    rw [← hc', hc] at h
    exact h

/-- The point of the level spanning the same weighted line as a nonzero vector `v`: the positive
real scaling of `v` lying on the level. -/
private def levelPoint (hw : ∀ k, w k ≠ 0) (ha : 0 < a) (v : {v : Option κ → ℂ // v ≠ 0}) :
    delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w) (simplexSupport a) :=
  ⟨complexEuclideanEquivRealProd (Option κ) (WithLp.toLp 2 fun o ↦
      ((levelScale (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) v : ℝ) : ℂ) ^
        weightedSimplexWeight w o * v.val o), by
    rw [mem_delzantLevel_weightedSimplex_iff_sum_norm_sq, ContinuousLinearEquiv.symm_apply_apply]
    refine .trans (Finset.sum_congr rfl fun o _ ↦ ?_)
      (scaledNormSq_levelScale (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) v)
    rw [PiLp.toLp_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
      (levelScale_pos (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) v).le]
    ring⟩

/-- The complex coordinates of `levelPoint v` are the weighted scaling of `v` by its positive
real scaling onto the level. -/
private theorem complexEuclideanEquivRealProd_symm_levelPoint (hw : ∀ k, w k ≠ 0) (ha : 0 < a)
    (v : {v : Option κ → ℂ // v ≠ 0}) :
    ⇑((complexEuclideanEquivRealProd (Option κ)).symm (levelPoint hw ha v)) =
      weightedScale (weightedSimplexWeight w)
        (levelUnit (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) v) v.val := by
  funext o
  simp [levelPoint, levelUnit]

private theorem continuous_levelPoint (hw : ∀ k, w k ≠ 0) (ha : 0 < a) :
    Continuous (levelPoint (κ := κ) (w := w) hw ha) := by
  have hs := continuous_levelScale (ι := Option κ) (weightedSimplexWeight_ne_zero hw)
    (mul_pos two_pos ha)
  refine Continuous.subtype_mk ((complexEuclideanEquivRealProd (Option κ)).continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun o ↦ ?_))) _
  exact ((Complex.continuous_ofReal.comp hs).pow _).mul
    ((continuous_apply o).comp continuous_subtypeVal)

/-- The class of `levelPoint v` does not change under weighted scalings of `v`. -/
private theorem mk_levelPoint_weightedScale (hw : ∀ k, w k ≠ 0) (ha : 0 < a) (c : ℂˣ)
    (v : {v : Option κ → ℂ // v ≠ 0}) :
    mk (levelPoint hw ha ⟨weightedScale (weightedSimplexWeight w) c v,
      weightedScale_ne_zero _ v.property⟩) = mk (levelPoint hw ha v) := by
  rw [mk_eq_mk_iff_weightedProjectiveSpace_mk_eq ha, WeightedProjectiveSpace.mk_eq_mk_iff]
  refine ⟨levelUnit (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha)
      ⟨weightedScale (weightedSimplexWeight w) c v, weightedScale_ne_zero _ v.property⟩ * c *
      (levelUnit (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) v)⁻¹, ?_⟩
  rw [complexEuclideanEquivRealProd_symm_levelPoint, complexEuclideanEquivRealProd_symm_levelPoint,
    ← weightedScale_mul, ← weightedScale_mul, inv_mul_cancel_right]

/-- **The Delzant quotient of the weighted simplex is the weighted projective space `ℙ(1, w)`.**
For `a > 0` and positive weights, the map `[z] ↦ [z]` from the Delzant quotient of the weighted
simplex of size `a`, the quotient of the weighted sphere `|z_none|² + ∑ k, w k |z_k|² = 2a` of
`ℂ^(Option κ)` by the circle acting with the weights `(1, w)`, to the weighted projective space
`ℙ(1, w)` is a homeomorphism. Its inverse sends `[v]` to the class of the positive real scaling of
`v` lying on the weighted sphere. -/
def weightedSimplexHomeomorph (hw : ∀ k, w k ≠ 0) (ha : 0 < a) :
    DelzantQuotient ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w) (simplexSupport a) ≃ₜ
      WeightedProjectiveSpace ℂ (weightedSimplexWeight w) where
  toFun := lift (fun x ↦ WeightedProjectiveSpace.mk (weightedSimplexWeight w)
      ⇑((complexEuclideanEquivRealProd (Option κ)).symm x)
      (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
        x.property))
    fun θ hθ x ↦ (mk_eq_mk_iff_weightedProjectiveSpace_mk_eq ha).1 (mk_vadd_of_mem_ker hθ x)
  invFun := WeightedProjectiveSpace.lift _ (fun v ↦ mk (levelPoint hw ha v))
    fun c v ↦ mk_levelPoint_weightedScale hw ha c v
  left_inv q := by
    induction q using DelzantQuotient.inductionOn with | h x =>
    rw [lift_mk, WeightedProjectiveSpace.lift_mk, mk_eq_mk_iff_weightedProjectiveSpace_mk_eq ha,
      WeightedProjectiveSpace.mk_eq_mk_iff]
    exact ⟨_, (complexEuclideanEquivRealProd_symm_levelPoint hw ha
      ⟨_, complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
        x.property⟩).symm⟩
  right_inv p := by
    induction p using WeightedProjectiveSpace.inductionOn with | h v hv =>
    rw [WeightedProjectiveSpace.lift_mk, lift_mk, WeightedProjectiveSpace.mk_eq_mk_iff]
    exact ⟨_, (complexEuclideanEquivRealProd_symm_levelPoint hw ha ⟨v, hv⟩).symm⟩
  continuous_toFun := continuous_lift _ (WeightedProjectiveSpace.continuous_mk _ (by fun_prop) _)
  continuous_invFun :=
    WeightedProjectiveSpace.continuous_lift _ _ (continuous_mk.comp (continuous_levelPoint hw ha))

/-- The homeomorphism `weightedSimplexHomeomorph` sends the class of `z = q + i p` to the weighted
line `[z]`. -/
@[simp]
theorem weightedSimplexHomeomorph_mk (hw : ∀ k, w k ≠ 0) (ha : 0 < a)
    (x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    weightedSimplexHomeomorph hw ha (mk x) =
      WeightedProjectiveSpace.mk (weightedSimplexWeight w)
        ⇑((complexEuclideanEquivRealProd (Option κ)).symm x)
        (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
          x.property) :=
  lift_mk _ _ x

/-- The inverse of `weightedSimplexHomeomorph` sends the weighted line `[z]` of `z = q + i p` to
the class of `(q, p)`. -/
@[simp]
theorem weightedSimplexHomeomorph_symm_mk (hw : ∀ k, w k ≠ 0) (ha : 0 < a)
    (x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    (weightedSimplexHomeomorph hw ha).symm
        (WeightedProjectiveSpace.mk (weightedSimplexWeight w)
          ⇑((complexEuclideanEquivRealProd (Option κ)).symm x)
          (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel_weightedSimplex ha
            x.property)) =
      mk x :=
  (weightedSimplexHomeomorph hw ha).symm_apply_eq.2 (weightedSimplexHomeomorph_mk hw ha x).symm

/-- **The moment map of `ℙ(1, w)`.** Under `weightedSimplexHomeomorph`, the reduced moment map of
the residual torus sends the weighted line `[v]` to the covector with coordinates
`(t ^ w k)² |v_(some k)|² / 2`, where `t > 0` is the real scaling of `v` onto the weighted sphere:
`∑ o, W o (t ^ W o)² |v_o|² = 2a` for the weights `W = (1, w)`. Such a `t` exists and is unique
(`TauCeti.Toric.existsUnique_pos_sum_natCast_mul_pow_sq_mul_norm_sq_eq`). -/
theorem reducedMomentMap_weightedSimplexHomeomorph_symm_mk_apply (hw : ∀ k, w k ≠ 0)
    (ha : 0 < a) {v : Option κ → ℂ} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t)
    (hvt : ∑ o, (weightedSimplexWeight w o : ℝ) * (t ^ weightedSimplexWeight w o) ^ 2 *
      ‖v o‖ ^ 2 = 2 * a) (k : κ) :
    reducedMomentMap (i := (Int.castAddHom ℝ).compLeft κ) (u := weightedSimplexNormal w)
        (c := simplexSupport a) surjective_linearCombination_weightedSimplexNormal
        ((weightedSimplexHomeomorph hw ha).symm (WeightedProjectiveSpace.mk _ v hv))
        (Pi.single k 1 : κ → ℝ) =
      (t ^ w k) ^ 2 * ‖v (some k)‖ ^ 2 / 2 := by
  have hsymm : (weightedSimplexHomeomorph hw ha).symm (WeightedProjectiveSpace.mk _ v hv) =
      mk (levelPoint hw ha ⟨v, hv⟩) :=
    WeightedProjectiveSpace.lift_mk _ _ _ v hv
  rw [hsymm]
  have hk := reducedMomentMap_mk_apply (i := (Int.castAddHom ℝ).compLeft κ)
    (u := weightedSimplexNormal w) surjective_linearCombination_weightedSimplexNormal
    (levelPoint hw ha ⟨v, hv⟩) (some k)
  simp only [weightedSimplexNormal_some, AddMonoidHom.compLeft_single, Int.coe_castAddHom,
    Int.cast_one, simplexSupport_some, add_zero] at hk
  rw [hk]
  -- The coordinates of `levelPoint v` are the weighted scaling of `v` by `t`.
  have hs : levelScale (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) ⟨v, hv⟩ = t :=
    levelScale_eq (weightedSimplexWeight_ne_zero hw) (mul_pos two_pos ha) _ ht hvt
  have h := congrArg (‖·‖ ^ 2)
    (congrFun (complexEuclideanEquivRealProd_symm_levelPoint hw ha ⟨v, hv⟩) (some k))
  simp only [complexEuclideanEquivRealProd_symm_apply, Complex.sq_norm, Complex.normSq_add_mul_I,
    weightedScale_apply, levelUnit, Units.val_mk0, hs, weightedSimplexWeight_some] at h
  rw [h, ← Complex.sq_norm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  ring

end DelzantQuotient

end TauCeti.Toric
