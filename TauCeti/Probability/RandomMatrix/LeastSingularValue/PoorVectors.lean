/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Independence.Matrix

/-!
# Poor vectors for the least singular value

Let `A` be a random `N × N` matrix with independent rows and let `S` be a set of unit vectors.
Suppose that for every `u ∈ S` and every row `Aᵢ`, the scalar product `Aᵢ ⬝ u` has modulus
less than `2 √N t` with probability at most `q`. Then the probability that `‖A v‖ < t` for some
`v ∈ S` is at most `N q`. The rows need not be identically distributed, and the bound does not
depend on the size of `S`.

In the polynomial lower bound for the least singular value of `M + X`, with `M` deterministic
and `X` an i.i.d. matrix, Tao and Vu split the unit sphere into *poor* vectors, whose small-ball
probabilities are below a polynomial threshold, and *rich* vectors. For the rows of `M + X`, the
hypothesis on `S` is a small-ball bound for the poor vectors, so the theorem shows that poor
vectors almost never witness a small least singular value.

## Main results

* `ProbabilityTheory.iIndepFun.measure_exists_mem_norm_toEuclideanLin_lt_le`: if every row of
  a matrix with independent rows is anti-concentrated at scale `2 √N t` along every vector of
  `S`, then the matrix maps a vector of `S` into the open ball of radius `t` with probability at
  most `N q`.

## Implementation notes

If `‖A v‖ < t` for a unit vector `v`, then the least singular value of `A`, and hence that of
its conjugate transpose, is below `t`, so `‖Aᴴ w‖ < t` for some unit vector `w`. Some
coordinate `wᵢ` has modulus at least `1 / √N`. Conditioning on the rows other than row `i`
fixes a vector `u ∈ S` that these rows map into the ball of radius `t`; then
`|wᵢ| |Aᵢ ⬝ u| ≤ ‖Aᴴ w‖ + t < 2 t`, which the independent row `Aᵢ` satisfies with probability
at most `q`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Lemma 11.3, https://arxiv.org/abs/0708.2895.
-/

public section

open MeasureTheory Matrix Metric Set
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω n 𝕜 : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n] [RCLike 𝕜]
  [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] {P : Measure Ω} {A : Ω → Matrix n n 𝕜}

omit [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] in
/-- The deterministic step of the conditioning argument. Suppose the matrix `Z` with row `i`
zeroed maps `u` into the ball of radius `t`, and that once row `i` is replaced by `x`, the
conjugate transpose maps a vector `w` with `1 ≤ c |wᵢ|` into the same ball. If `u` and `w`
have norm at most `1`, then `|x ⬝ u| < 2 c t`. -/
private theorem norm_dotProduct_lt_of_norm_toEuclideanLin_lt {Z : Matrix n n 𝕜} {x : n → 𝕜}
    {i : n} {u w : EuclideanSpace 𝕜 n} {c t : ℝ} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hwi : 1 ≤ c * ‖w i‖) (hZu : ‖toEuclideanLin (Z.updateRow i 0) u‖ < t)
    (hxw : ‖toEuclideanLin (Z.updateRow i x)ᴴ w‖ < t) :
    ‖x ⬝ᵥ u‖ < 2 * c * t := by
  have hc : 0 < c := pos_of_mul_pos_left (one_pos.trans_le hwi) (norm_nonneg _)
  -- The image of `u` is its image under the matrix with row `i` zeroed plus `(x ⬝ u) eᵢ`.
  have hsplit : toEuclideanLin (Z.updateRow i x) u =
      toEuclideanLin (Z.updateRow i 0) u + EuclideanSpace.single i (x ⬝ᵥ u) := by
    ext j
    by_cases hj : j = i <;> simp [ofLp_toLpLin, updateRow_mulVec, hj]
  have hinner : star (x ⬝ᵥ u) * w i = inner 𝕜 u (toEuclideanLin (Z.updateRow i x)ᴴ w) -
      inner 𝕜 (toEuclideanLin (Z.updateRow i 0) u) w := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hsplit,
      inner_add_left, EuclideanSpace.inner_single_left, RCLike.star_def]
    ring
  have hprod : ‖x ⬝ᵥ u‖ * ‖w i‖ < 2 * t := by
    calc ‖x ⬝ᵥ u‖ * ‖w i‖ = ‖star (x ⬝ᵥ u) * w i‖ := by rw [norm_mul, norm_star]
      _ ≤ ‖u‖ * ‖toEuclideanLin (Z.updateRow i x)ᴴ w‖ +
          ‖toEuclideanLin (Z.updateRow i 0) u‖ * ‖w‖ := by
        rw [hinner]
        exact (norm_sub_le _ _).trans
          (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ ‖toEuclideanLin (Z.updateRow i x)ᴴ w‖ + ‖toEuclideanLin (Z.updateRow i 0) u‖ :=
        add_le_add (mul_le_of_le_one_left (norm_nonneg _) hu)
          (mul_le_of_le_one_right (norm_nonneg _) hw)
      _ < 2 * t := by linarith
  calc ‖x ⬝ᵥ u‖ ≤ c * (‖x ⬝ᵥ u‖ * ‖w i‖) :=
        (le_mul_of_one_le_right (norm_nonneg _) hwi).trans_eq (by ring)
    _ < c * (2 * t) := mul_lt_mul_of_pos_left hprod hc
    _ = 2 * c * t := by ring

omit [MeasurableSpace Ω] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] in
/-- The event of the conditioning argument at row `i`: the matrix with row `i` zeroed maps a
vector of `S` into the ball of radius `t`, and the conjugate transpose of the full matrix maps
into the same ball a unit vector `w` with `1 ≤ √N |wᵢ|`. -/
private def rowEvent (A : Ω → Matrix n n 𝕜) (S : Set (EuclideanSpace 𝕜 n)) (t : ℝ) (i : n) :
    Set Ω :=
  {ω | (∃ v ∈ S, ‖toEuclideanLin ((A ω).updateRow i 0) v‖ < t) ∧
      ∃ w ∈ sphere (0 : EuclideanSpace 𝕜 n) 1, 1 ≤ √(Fintype.card n) * ‖w i‖ ∧
        ‖toEuclideanLin (A ω)ᴴ w‖ < t}

/-- Conditioning on the rows other than row `i`. Suppose the matrix with row `i` zeroed maps a
vector of `S` into the ball of radius `t`, and `‖Aᴴ w‖ < t` for a unit vector `w` with
`1 ≤ √N |wᵢ|`. The probability of this is at most the largest probability, over `u ∈ S`, that
`|Aᵢ ⬝ u| < 2 √N t`. -/
private theorem measure_exists_mem_norm_updateRow_lt_and_exists_le_norm_apply_le
    (hind : iIndepFun (fun i ω ↦ (A ω).row i) P) (hA : AEMeasurable A P)
    {S : Set (EuclideanSpace 𝕜 n)} (hS : S ⊆ closedBall 0 1) {t : ℝ} {q : ℝ≥0∞} (i : n)
    (hq : ∀ u ∈ S, P {ω | ‖A ω i ⬝ᵥ u‖ < 2 * √(Fintype.card n) * t} ≤ q) :
    P (rowEvent A S t i) ≤ q := by
  have := hind.isProbabilityMeasure
  have hcont (v : EuclideanSpace 𝕜 n) : Continuous fun B : Matrix n n 𝕜 ↦ toEuclideanLin B v := by
    simp_rw [toLpLin_apply]
    fun_prop
  -- The event, as a condition on the matrix with row `i` zeroed and on row `i`, is open.
  let E : Set (Matrix n n 𝕜) := ⋃ v ∈ S, {B | ‖toEuclideanLin B v‖ < t}
  let G : Set (Matrix n n 𝕜) := ⋃ w ∈ sphere 0 1 ∩ {w : EuclideanSpace 𝕜 n |
    1 ≤ √(Fintype.card n) * ‖w i‖}, {B | ‖toEuclideanLin Bᴴ w‖ < t}
  have hE : IsOpen E := isOpen_biUnion fun v _ ↦ isOpen_lt (hcont v).norm continuous_const
  have hG : IsOpen G := isOpen_biUnion fun w _ ↦
    isOpen_lt ((hcont w).comp continuous_id.matrix_conjTranspose).norm continuous_const
  let s : Set (Matrix n n 𝕜 × (n → 𝕜)) := {p | p.1.updateRow i 0 ∈ E ∧ p.1.updateRow i p.2 ∈ G}
  have hs : MeasurableSet s :=
    ((hE.preimage (continuous_fst.matrix_updateRow i continuous_const)).inter
      (hG.preimage (continuous_fst.matrix_updateRow i continuous_snd))).measurableSet
  -- With the other rows fixed, row `i` lies in a slab of width `2 √N t` normal to a vector of `S`.
  have hsec (Z : Matrix n n 𝕜) : P ((fun ω ↦ A ω i) ⁻¹' (Prod.mk Z ⁻¹' s)) ≤ q := by
    by_cases hZ : Z.updateRow i 0 ∈ E
    · obtain ⟨u, hu, hZu⟩ := mem_iUnion₂.1 hZ
      refine (measure_mono fun ω hω ↦ ?_).trans (hq u hu)
      obtain ⟨w, ⟨hw, hwi⟩, hxw⟩ := mem_iUnion₂.1 hω.2
      exact norm_dotProduct_lt_of_norm_toEuclideanLin_lt (mem_closedBall_zero_iff.1 (hS hu))
        (mem_sphere_zero_iff_norm.1 hw).le hwi hZu hxw
    · have hempty : (fun ω ↦ A ω i) ⁻¹' (Prod.mk Z ⁻¹' s) = ∅ :=
        eq_empty_of_forall_notMem fun _ hω ↦ hZ hω.1
      simp [hempty]
  have hzero : Measurable fun B : Matrix n n 𝕜 ↦ B.updateRow i 0 :=
    .of_eval_matrix _ fun k j ↦ by by_cases hk : k = i <;> simp [hk, Matrix.measurable_apply]
  have hle := (hind.indepFun_updateRow_zero hA i).measure_preimage_prodMk_le_of_forall
    (hzero.comp_aemeasurable hA) ((measurable_pi_apply i).comp_aemeasurable hA) hs hsec
  rw [measure_univ, mul_one] at hle
  refine (measure_mono fun ω hω ↦ ?_).trans hle
  simp only [rowEvent, mem_ofPred_eq] at hω
  obtain ⟨⟨v, hv, hAv⟩, w, hw, hwi, hAw⟩ := hω
  simp only [s, mem_preimage, mem_ofPred_eq, updateRow_idem, updateRow_eq_self]
  exact ⟨mem_iUnion₂.2 ⟨v, hv, hAv⟩, mem_iUnion₂.2 ⟨w, ⟨hw, hwi⟩, hAw⟩⟩

/-- **Poor vectors are negligible** (Tao–Vu). Let `A` be an `N × N` random matrix with
independent rows and `S` a set of unit vectors. If for every `u ∈ S` and every row `Aᵢ` the
probability that `|Aᵢ ⬝ u| < 2 √N t` is at most `q`, then the probability that `‖A v‖ < t` for
some `v ∈ S` is at most `N q`. -/
theorem measure_exists_mem_norm_toEuclideanLin_lt_le
    (hind : iIndepFun (fun i ω ↦ (A ω).row i) P) (hA : AEMeasurable A P)
    {S : Set (EuclideanSpace 𝕜 n)} (hS : S ⊆ sphere 0 1) {t : ℝ} {q : ℝ≥0∞}
    (hq : ∀ i, ∀ u ∈ S, P {ω | ‖A ω i ⬝ᵥ u‖ < 2 * √(Fintype.card n) * t} ≤ q) :
    P {ω | ∃ v ∈ S, ‖toEuclideanLin (A ω) v‖ < t} ≤ Fintype.card n * q := by
  calc P {ω | ∃ v ∈ S, ‖toEuclideanLin (A ω) v‖ < t}
      ≤ P (⋃ i, rowEvent A S t i) := measure_mono ?_
    _ ≤ ∑ i, P (rowEvent A S t i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : n, q := Finset.sum_le_sum fun i _ ↦
      measure_exists_mem_norm_updateRow_lt_and_exists_le_norm_apply_le hind hA
        (hS.trans sphere_subset_closedBall) i (hq i)
    _ = Fintype.card n * q := by simp
  rintro ω ⟨v, hv, hAv⟩
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 (hS hv)
  have : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Subsingleton.elim v 0] at hv1
  -- The least singular value of `Aᴴ` is that of `A`, which is below `t`.
  have hmin : (toEuclideanLin (A ω)ᴴ).minimalStretch < t := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.minimalStretch_adjoint _ rfl]
    simpa [hv1] using
      ((toEuclideanLin (A ω)).minimalStretch_mul_norm_le_norm_apply v).trans_lt hAv
  obtain ⟨w, hw, hAw⟩ := (toEuclideanLin (A ω)ᴴ).exists_mem_sphere_norm_apply_eq_minimalStretch
  -- Some coordinate of the unit vector `w` has modulus at least `1 / √N`.
  have hsum : ∑ j, ‖w j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.1 hw, one_pow]
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (f := fun _ ↦ (Fintype.card n : ℝ)⁻¹)
    (g := fun j ↦ ‖w j‖ ^ 2) Finset.univ_nonempty (by simp [hsum])
  have hwi : 1 ≤ √(Fintype.card n) * ‖w i‖ := by
    have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
    rw [← Real.sqrt_sq (norm_nonneg (w i)), ← Real.sqrt_mul hN.le, Real.one_le_sqrt]
    exact (inv_le_iff_one_le_mul₀' hN).1 hi
  -- Zeroing row `i` does not increase the norm of the image of `v`.
  have hzero : ‖toEuclideanLin ((A ω).updateRow i 0) v‖ ≤ ‖toEuclideanLin (A ω) v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    gcongr with j
    by_cases hj : j = i <;> simp [ofLp_toLpLin, updateRow_mulVec, hj]
  simp only [mem_iUnion, rowEvent, mem_ofPred_eq]
  exact ⟨i, ⟨v, hv, hzero.trans_lt hAv⟩, w, hw, hwi, hAw ▸ hmin⟩

end ProbabilityTheory.iIndepFun
