/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner

/-!
# Mean width under a decomposition of the identity

Let `E` be a real inner product space of finite dimension `d`, and let `v i` be finitely many
unit vectors with nonnegative weights `c i` that decompose the identity:
`∑ i, c i ⟪v i, x⟫ v i = x` for every `x`. Equivalently, the discrete measure `∑ i, c i δ_{v i}`
on the unit sphere is *isotropic*, and the suffix `_of_isotropic` in the names below refers to
these hypotheses. Pairing with an orthonormal basis shows that the weights add up to the
dimension, `∑ i, c i = d` (`TauCeti.sum_mul_norm_sq_eq_finrank`). This is the situation of John's
theorem, where the `v i` are the contact points of a convex body in John's position.

If a set `S` satisfies `|⟪v i, x⟫| ≤ 1` for every `i` and every `x ∈ S`, then pairing the
decomposition with a direction `u` bounds its support function by
`h_S(u) ≤ ∑ i, c i |⟪v i, u⟫|` (`Set.realSupportFunction_le_of_isotropic`). Averaging over the
unit sphere with the spherical constant `m_d = TauCeti.Probability.sphereAbsMean d` gives the
*cube bound*

`meanWidth S ≤ 2 d m_d` (`Set.meanWidth_le_of_isotropic`),

where `2 d m_d` is the mean width of the cube `{x | ∀ j, |⟪b j, x⟫| ≤ 1}` of an orthonormal basis
`b` (`Set.meanWidth_setOf_abs_inner_le_one`), whose support function is `∑ j, |⟪b j, u⟫|`
(`Set.realSupportFunction_setOf_abs_inner_le_one`). For a nonempty closed convex set equality
holds exactly when `S` is such a cube (`Set.meanWidth_eq_iff_of_isotropic`). No symmetry of `S`
and no restriction on the `v i` beyond being unit vectors (repetitions and opposite pairs are
allowed) are assumed. For a symmetric convex body in John's position the bound is due to
Schechtman and Schmuckenschläger and the equality case to Barthe; we follow the statement of
Böröczky, Fodor and Hug.

## Main statements

* `TauCeti.sum_mul_norm_sq_eq_finrank`: `∑ i, c i ‖v i‖² = d` for a decomposition of the
  identity.
* `Set.realSupportFunction_le_of_isotropic`: `h_S(u) ≤ ∑ i, c i |⟪v i, u⟫|`.
* `Set.realSupportFunction_setOf_abs_inner_le_one`: the support function of the cube of an
  orthonormal basis.
* `Set.meanWidth_setOf_abs_inner_le_one`: the cube of an orthonormal basis has mean width
  `2 d m_d`.
* `Set.meanWidth_le_of_isotropic`: the cube bound `meanWidth S ≤ 2 d m_d`.
* `Set.meanWidth_eq_iff_of_isotropic`: equality holds exactly for the cubes of orthonormal bases.

## References

* K. J. Böröczky, F. Fodor, D. Hug, *Strengthened inequalities for the mean width and the
  ℓ-norm of origin symmetric convex bodies*, Math. Ann. 393 (2025), 271–316, Theorem 1.1(ii),
  which credits the bound to G. Schechtman and M. Schmuckenschläger and the equality case to
  F. Barthe.
-/

public section

noncomputable section

open Bornology Metric MeasureTheory Module TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {v : ι → E} {c : ι → ℝ}

/-- **The weights of a decomposition of the identity add up to the dimension.** If
`∑ i, c i ⟪v i, x⟫ v i = x` for every `x`, then `∑ i, c i ‖v i‖² = finrank ℝ E`: this is the
trace of the identity. The decomposition forces `E` to be finite-dimensional. -/
theorem sum_mul_norm_sq_eq_finrank (hdec : ∀ x, ∑ i, (c i * ⟪v i, x⟫) • v i = x) :
    ∑ i, c i * ‖v i‖ ^ 2 = finrank ℝ E := by
  -- `E` is finite-dimensional, being spanned by the finitely many `v i`.
  have : FiniteDimensional ℝ E := Module.Finite.of_surjective (Fintype.linearCombination ℝ v)
    fun x ↦ ⟨fun i ↦ c i * ⟪v i, x⟫, by rw [Fintype.linearCombination_apply, hdec x]⟩
  let b := stdOrthonormalBasis ℝ E
  -- Pair the decomposition of each basis vector `b k` with `b k`.
  have hb (k : Fin (finrank ℝ E)) : ∑ i, c i * (⟪v i, b k⟫ * ⟪b k, v i⟫) = 1 := by
    have h := congrArg (fun y ↦ ⟪b k, y⟫) (hdec (b k))
    simp only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 k, one_pow] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b k) (v i)]; ring
  calc ∑ i, c i * ‖v i‖ ^ 2 = ∑ i, c i * ∑ k, ⟪v i, b k⟫ * ⟪b k, v i⟫ := by
        simp only [b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
    _ = ∑ k, ∑ i, c i * (⟪v i, b k⟫ * ⟪b k, v i⟫) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = finrank ℝ E := by simp [hb]

/-- **Pairing a decomposition of the identity with a direction.** If nonnegative weights `c i`
decompose the identity, `∑ i, c i ⟪v i, y⟫ v i = y` for every `y`, and `|⟪v i, x⟫| ≤ 1` whenever
`c i > 0`, then `⟪x, u⟫ ≤ ∑ i, c i |⟪v i, u⟫|` for every direction `u`. -/
theorem inner_le_sum_mul_abs_inner (hc : ∀ i, 0 ≤ c i)
    (hdec : ∀ x, ∑ i, (c i * ⟪v i, x⟫) • v i = x) {x : E}
    (hx : ∀ i, 0 < c i → |⟪v i, x⟫| ≤ 1) (u : E) :
    ⟪x, u⟫ ≤ ∑ i, c i * |⟪v i, u⟫| := by
  calc ⟪x, u⟫ = ∑ i, c i * ⟪v i, x⟫ * ⟪v i, u⟫ := by
        conv_lhs => rw [← hdec x]
        simp only [sum_inner, real_inner_smul_left]
    _ ≤ ∑ i, c i * |⟪v i, u⟫| := Finset.sum_le_sum fun i _ ↦ ?_
  rcases (hc i).eq_or_lt with h | h
  · simp [← h]
  · calc c i * ⟪v i, x⟫ * ⟪v i, u⟫ ≤ |c i * ⟪v i, x⟫ * ⟪v i, u⟫| := le_abs_self _
      _ = c i * (|⟪v i, x⟫| * |⟪v i, u⟫|) := by rw [abs_mul, abs_mul, abs_of_pos h, mul_assoc]
      _ ≤ c i * (1 * |⟪v i, u⟫|) := by gcongr; exact hx i h
      _ = c i * |⟪v i, u⟫| := by rw [one_mul]

/-- The function `u ↦ ∑ i, c i |⟪v i, u⟫|` is continuous. -/
private theorem continuous_sum_mul_abs_inner (v : ι → E) (c : ι → ℝ) :
    Continuous fun u : E ↦ ∑ i, c i * |⟪v i, u⟫| := by
  fun_prop

/-- The spherical average of `u ↦ ∑ i, c i |⟪v i, u⟫|` is `m_d ∑ i, c i ‖v i‖`. -/
private theorem integral_sum_mul_abs_inner [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (v : ι → E) (c : ι → ℝ) :
    ∫ u : sphere (0 : E) 1, ∑ i, c i * |⟪v i, (u : E)⟫| ∂uniformSphereMeasure E =
      sphereAbsMean (finrank ℝ E) * ∑ i, c i * ‖v i‖ := by
  rw [integral_finsetSum (f := fun i (u : sphere (0 : E) 1) ↦ c i * |⟪v i, (u : E)⟫|) _
    fun i _ ↦ Continuous.integrable_uniformSphereMeasure (g := fun u : E ↦ c i * |⟪v i, u⟫|)
      (by fun_prop)]
  simp only [integral_const_mul, integral_abs_inner_uniformSphereMeasure, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- If nonnegative weights decompose the identity and the support function bound
`∑ i, c i |⟪v i, v t⟫| ≤ 1` holds at every unit vector `v t` of positive weight, then any two
vectors of positive weight are orthogonal or equal up to sign. -/
private theorem inner_eq_zero_or_eq_or_eq_neg (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i)
    (hdec : ∀ x, ∑ i, (c i * ⟪v i, x⟫) • v i = x)
    (hg : ∀ t, 0 < c t → ∑ i, c i * |⟪v i, v t⟫| ≤ 1) {i t : ι} (hi : 0 < c i) (ht : 0 < c t) :
    ⟪v i, v t⟫ = 0 ∨ v i = v t ∨ v i = -v t := by
  have habs (j : ι) : |⟪v j, v t⟫| ≤ 1 := by
    simpa [hv] using abs_real_inner_le_norm (v j) (v t)
  -- Pairing the decomposition of `v t` with `v t` gives `∑ j, c j ⟪v j, v t⟫² = 1`.
  have hsq : ∑ j, c j * ⟪v j, v t⟫ ^ 2 = 1 := by
    have h := congrArg (fun y ↦ ⟪y, v t⟫) (hdec (v t))
    simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, hv t,
      one_pow] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- Hence `∑ j, c j (|⟪v j, v t⟫| - ⟪v j, v t⟫²) ≤ 0`, a sum of nonnegative terms.
  have hnonneg (j : ι) : 0 ≤ c j * (|⟪v j, v t⟫| - ⟪v j, v t⟫ ^ 2) := by
    refine mul_nonneg (hc j) (sub_nonneg.2 ?_)
    rw [← sq_abs]
    nlinarith [abs_nonneg ⟪v j, v t⟫, habs j]
  have hzero : ∑ j, c j * (|⟪v j, v t⟫| - ⟪v j, v t⟫ ^ 2) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ hnonneg j)
    simp only [mul_sub, Finset.sum_sub_distrib, hsq]
    linarith [hg t ht]
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).1 hzero i
    (Finset.mem_univ i)
  have h01 : |⟪v i, v t⟫| = 0 ∨ |⟪v i, v t⟫| = 1 := by
    rw [← sq_abs] at hi0
    have := (mul_eq_zero.1 hi0).resolve_left hi.ne'
    have : |⟪v i, v t⟫| * (1 - |⟪v i, v t⟫|) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases h01 with h | h
  · exact Or.inl (abs_eq_zero.1 h)
  · rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h
    · exact Or.inr (Or.inl ((inner_eq_one_iff_of_norm_eq_one (hv i) (hv t)).1 h))
    · exact Or.inr (Or.inr ((inner_eq_neg_one_iff_of_norm_eq_one (hv i) (hv t)).1 h))

omit [Fintype ι] in
/-- If any two unit vectors of positive weight are orthogonal or equal up to sign, then there is
a finite orthonormal set `w` of vectors of positive weight such that every vector of positive
weight is, up to sign, a vector of `w`: take `w` maximal. -/
private theorem exists_finset_orthonormal_cover [Finite ι] (hv : ∀ i, ‖v i‖ = 1)
    (hpair : ∀ i t, 0 < c i → 0 < c t → ⟪v i, v t⟫ = 0 ∨ v i = v t ∨ v i = -v t) :
    ∃ w : Finset E, (∀ y ∈ w, ∃ t, 0 < c t ∧ v t = y) ∧
      Orthonormal ℝ (Subtype.val : ↥(w : Set E) → E) ∧
      ∀ i, 0 < c i → ∃ y ∈ w, v i = y ∨ v i = -y := by
  classical
  have := Fintype.ofFinite ι
  -- The vectors of positive weight, and the orthonormal sets among them.
  set A : Finset E := (Finset.univ.filter fun i ↦ 0 < c i).image v with hA
  set F : Finset (Finset E) := A.powerset.filter fun w ↦
    ∀ a ∈ w, ∀ a' ∈ w, ⟪a, a'⟫ = if a = a' then 1 else 0 with hF
  have hmemA {a : E} : a ∈ A ↔ ∃ i, 0 < c i ∧ v i = a := by simp [hA]
  obtain ⟨w, hwF, hwmax⟩ := F.exists_max_image Finset.card ⟨∅, by simp [hF]⟩
  rw [hF, Finset.mem_filter, Finset.mem_powerset] at hwF
  obtain ⟨hwA, hwon⟩ := hwF
  refine ⟨w, fun y hy ↦ hmemA.1 (hwA hy),
    orthonormal_subtype_iff_ite.2 fun a ha a' ha' ↦ hwon a ha a' ha', fun i hi ↦ ?_⟩
  -- If `v i` were orthogonal to all of `w`, adding it would give a larger orthonormal set.
  by_contra hne
  push Not at hne
  have horth (y : E) (hy : y ∈ w) : ⟪v i, y⟫ = 0 := by
    obtain ⟨t, ht, rfl⟩ := hmemA.1 (hwA hy)
    exact (hpair i t hi ht).resolve_right (not_or.2 (hne _ hy))
  have hvi : v i ∉ w := fun h ↦ (hne _ h).1 rfl
  have hins : insert (v i) w ∈ F := by
    rw [hF, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset (hmemA.2 ⟨i, hi, rfl⟩) hwA, ?_⟩
    intro a ha a' ha'
    rw [Finset.mem_insert] at ha ha'
    rcases ha with rfl | ha <;> rcases ha' with rfl | ha'
    · simp [hv i]
    · simp [horth a' ha', show v i ≠ a' from fun h ↦ hvi (h ▸ ha')]
    · rw [real_inner_comm, horth a ha]
      simp [show a ≠ v i from fun h ↦ hvi (h ▸ ha)]
    · exact hwon a ha a' ha'
  have := hwmax _ hins
  rw [Finset.card_insert_of_notMem hvi] at this
  omega

/-- If any two vectors of positive weight in a decomposition of the identity are orthogonal or
equal up to sign, then the constraints `|⟪v i, x⟫| ≤ 1` for the vectors of positive weight cut out
the cube of an orthonormal basis. -/
private theorem exists_orthonormalBasis_setOf_abs_inner_le_one
    (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i) (hdec : ∀ x, ∑ i, (c i * ⟪v i, x⟫) • v i = x)
    (hpair : ∀ i t, 0 < c i → 0 < c t → ⟪v i, v t⟫ = 0 ∨ v i = v t ∨ v i = -v t) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
      {x | ∀ i, 0 < c i → |⟪v i, x⟫| ≤ 1} = {x | ∀ j, |⟪b j, x⟫| ≤ 1} := by
  obtain ⟨w, hwA, hon, hcover⟩ := exists_finset_orthonormal_cover hv hpair
  -- `w` spans `E`, since every `x` is a combination of the vectors of positive weight.
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : ↥(w : Set E) → E)) := by
    rintro x -
    rw [Subtype.range_coe, ← hdec x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases (hc i).eq_or_lt with h | hi
    · simp [← h]
    · obtain ⟨y, hy, hy'⟩ := hcover i hi
      refine Submodule.smul_mem _ _ ?_
      rcases hy' with h | h <;> rw [h]
      · exact Submodule.subset_span hy
      · exact Submodule.neg_mem _ (Submodule.subset_span hy)
  let b₀ := OrthonormalBasis.mk hon hsp
  have hcard : Fintype.card ↥(w : Set E) = finrank ℝ E :=
    (finrank_eq_card_basis b₀.toBasis).symm
  let b := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  have hb (j : Fin (finrank ℝ E)) : b j = ((Fintype.equivFinOfCardEq hcard).symm j : E) := by
    simp [b, b₀, OrthonormalBasis.reindex_apply]
  refine ⟨b, Set.ext fun x ↦ ⟨fun hx j ↦ ?_, fun hx i hi ↦ ?_⟩⟩
  · obtain ⟨t, ht, hvt⟩ := hwA _ ((Fintype.equivFinOfCardEq hcard).symm j).property
    rw [hb, ← hvt]
    exact hx t ht
  · obtain ⟨y, hy, hy'⟩ := hcover i hi
    have hyb : y = b (Fintype.equivFinOfCardEq hcard ⟨y, hy⟩) := by simp [hb]
    rcases hy' with h | h <;> rw [h, hyb]
    · exact hx _
    · rw [inner_neg_left, abs_neg]
      exact hx _

end TauCeti

namespace Set

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {v : ι → E} {c : ι → ℝ} {S : Set E}

/-- **Support function bound under a decomposition of the identity.** If nonnegative weights
`c i` decompose the identity, `∑ i, c i ⟪v i, x⟫ v i = x`, and `|⟪v i, x⟫| ≤ 1` for every `i` and
every `x ∈ S`, then `h_S(u) ≤ ∑ i, c i |⟪v i, u⟫|`. -/
theorem realSupportFunction_le_of_isotropic (hc : ∀ i, 0 ≤ c i)
    (hdec : ∀ x, ∑ i, (c i * ⟪v i, x⟫) • v i = x) (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) (u : E) :
    realSupportFunction S u ≤ ∑ i, c i * |⟪v i, u⟫| := by
  have hle (x : E) (hx : x ∈ S) : ⟪x, u⟫ ≤ ∑ i, c i * |⟪v i, u⟫| :=
    inner_le_sum_mul_abs_inner hc hdec (fun i _ ↦ hS i x hx) u
  obtain rfl | hne := S.eq_empty_or_nonempty
  · simpa using Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (abs_nonneg ⟪v i, u⟫)
  exact (realSupportFunction_le_iff hne ⟨_, forall_mem_image.2 hle⟩).2 hle

/-- A set satisfying the constraints `|⟪v i, x⟫| ≤ 1` of a decomposition of the identity with
nonnegative weights is bounded: it lies in the closed ball of radius `∑ i, c i ‖v i‖`. -/
private theorem isBounded_of_isotropic (hc : ∀ i, 0 ≤ c i)
    (hdec : ∀ x, ∑ i, (c i * ⟪v i, x⟫) • v i = x) (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) :
    IsBounded S := by
  refine (isBounded_closedBall (x := (0 : E)) (r := ∑ i, c i * ‖v i‖)).subset fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  have h := inner_le_sum_mul_abs_inner hc hdec (fun i _ ↦ hS i x hx) x
  rw [real_inner_self_eq_norm_sq] at h
  have h₂ : ∑ i, c i * |⟪v i, x⟫| ≤ (∑ i, c i * ‖v i‖) * ‖x‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hc i)
  have h₀ : 0 ≤ ∑ i, c i * ‖v i‖ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (norm_nonneg _)
  nlinarith [norm_nonneg x]

/-- **The support function of a cube.** The cube `{x | ∀ j, |⟪b j, x⟫| ≤ 1}` of an orthonormal
basis `b` has support function `u ↦ ∑ j, |⟪b j, u⟫|`. -/
theorem realSupportFunction_setOf_abs_inner_le_one (b : OrthonormalBasis ι ℝ E) (u : E) :
    realSupportFunction {x | ∀ j, |⟪b j, x⟫| ≤ 1} u = ∑ j, |⟪b j, u⟫| := by
  have hdec (x : E) : ∑ j, ((1 : ℝ) * ⟪b j, x⟫) • b j = x := by
    simpa only [one_mul] using b.sum_repr' x
  -- The bound is attained at the vertex `∑ j, ± b j` with the signs of `⟪b j, u⟫`.
  set s : ι → ℝ := fun j ↦ if 0 ≤ ⟪b j, u⟫ then 1 else -1
  have hs (j : ι) : ⟪b j, ∑ k, s k • b k⟫ = s j := b.orthonormal.inner_right_fintype s j
  have hmem : ∑ k, s k • b k ∈ {x | ∀ j, |⟪b j, x⟫| ≤ 1} := fun j ↦ by
    rw [hs]
    by_cases h : 0 ≤ ⟪b j, u⟫ <;> simp [s, h]
  have hval : ⟪∑ k, s k • b k, u⟫ = ∑ j, |⟪b j, u⟫| := by
    simp only [sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : 0 ≤ ⟪b j, u⟫
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (not_le.1 h)]
  have hle (x : E) (hx : x ∈ {x | ∀ j, |⟪b j, x⟫| ≤ 1}) : ⟪x, u⟫ ≤ ∑ j, |⟪b j, u⟫| := by
    simpa only [one_mul] using inner_le_sum_mul_abs_inner (c := fun _ ↦ 1)
      (fun _ ↦ zero_le_one) hdec (fun j _ ↦ hx j) u
  have hbdd : BddAbove ((fun x ↦ ⟪x, u⟫) '' {x | ∀ j, |⟪b j, x⟫| ≤ 1}) :=
    ⟨_, forall_mem_image.2 hle⟩
  exact le_antisymm ((realSupportFunction_le_iff ⟨_, hmem⟩ hbdd).2 hle)
    (hval ▸ le_realSupportFunction hmem hbdd)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The mean width of a cube.** The cube `{x | ∀ j, |⟪b j, x⟫| ≤ 1}` of an orthonormal basis
`b` of a `d`-dimensional space has mean width `2 d m_d`, where `m_d = sphereAbsMean d`. -/
theorem meanWidth_setOf_abs_inner_le_one (b : OrthonormalBasis ι ℝ E) :
    meanWidth {x | ∀ j, |⟪b j, x⟫| ≤ 1} = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
  have hdec (x : E) : ∑ j, ((1 : ℝ) * ⟪b j, x⟫) • b j = x := by
    simpa only [one_mul] using b.sum_repr' x
  have hbdd := isBounded_of_isotropic (c := fun _ ↦ 1) (fun _ ↦ zero_le_one) hdec
    (S := {x | ∀ j, |⟪b j, x⟫| ≤ 1}) fun j _ hx ↦ hx j
  have hint := integral_sum_mul_abs_inner (E := E) b (fun _ ↦ 1)
  simp only [one_mul, b.orthonormal.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hint
  simp only [meanWidth_eq_two_mul_integral_realSupportFunction hbdd,
    realSupportFunction_setOf_abs_inner_le_one, hint, ← finrank_eq_card_basis b.toBasis]
  ring

/-- **The cube bound.** If unit vectors `v i` and nonnegative weights `c i` decompose the identity,
`∑ i, c i ⟪v i, x⟫ v i = x`, and `|⟪v i, x⟫| ≤ 1` for every `i` and every `x ∈ S`, then the mean
width of `S` is at most `2 d m_d`, the mean width of the cube `[-1, 1]^d`, where `d = finrank ℝ E`
and `m_d = sphereAbsMean d`. -/
theorem meanWidth_le_of_isotropic (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i)
    (hdec : ∀ x, ∑ i, (c i * ⟪v i, x⟫) • v i = x) (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) :
    meanWidth S ≤ 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
  have hsum : ∑ i, c i = finrank ℝ E := by
    simpa [hv] using sum_mul_norm_sq_eq_finrank hdec
  rw [meanWidth_eq_two_mul_integral_realSupportFunction (isBounded_of_isotropic hc hdec hS)]
  calc 2 * ∫ u : sphere (0 : E) 1, realSupportFunction S u ∂uniformSphereMeasure E
      ≤ 2 * ∫ u : sphere (0 : E) 1, ∑ i, c i * |⟪v i, (u : E)⟫| ∂uniformSphereMeasure E := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact integral_mono
          (integrable_realSupportFunction_uniformSphereMeasure (isBounded_of_isotropic hc hdec hS))
          (continuous_sum_mul_abs_inner v c).integrable_uniformSphereMeasure
          fun u ↦ realSupportFunction_le_of_isotropic hc hdec hS u
    _ = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
        simp only [integral_sum_mul_abs_inner, hv, mul_one, hsum]
        ring

/-- If the cube bound is attained, the support function of `S` equals `u ↦ ∑ i, c i |⟪v i, u⟫|`
everywhere. -/
private theorem realSupportFunction_eq_of_meanWidth_eq (hv : ∀ i, ‖v i‖ = 1)
    (hc : ∀ i, 0 ≤ c i) (hdec : ∀ x, ∑ i, (c i * ⟪v i, x⟫) • v i = x)
    (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1)
    (h : meanWidth S = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E)) (y : E) :
    realSupportFunction S y = ∑ i, c i * |⟪v i, y⟫| := by
  set g : E → ℝ := fun u ↦ ∑ i, c i * |⟪v i, u⟫| with hg
  have hbdd := isBounded_of_isotropic hc hdec hS
  have hle := realSupportFunction_le_of_isotropic hc hdec hS
  have hsum : ∑ i, c i = finrank ℝ E := by
    simpa [hv] using sum_mul_norm_sq_eq_finrank hdec
  -- The nonnegative continuous function `2 g - w_S` has integral zero over the sphere.
  have hcont : Continuous fun u : sphere (0 : E) 1 ↦ 2 * g u - widthFunction S u :=
    ((continuous_const.mul (continuous_sum_mul_abs_inner v c)).sub
      (continuous_widthFunction hbdd)).comp continuous_subtypeVal
  have hnonneg : 0 ≤ fun u : sphere (0 : E) 1 ↦ 2 * g u - widthFunction S u := fun u ↦ by
    have h₁ := hle u
    have h₂ := hle (-(u : E))
    simp only [inner_neg_right, abs_neg] at h₂
    simp only [Pi.zero_apply, widthFunction_def, sub_nonneg, hg]
    linarith
  have hint : ∫ u : sphere (0 : E) 1, 2 * g u - widthFunction S u ∂uniformSphereMeasure E = 0 := by
    rw [integral_sub (Continuous.integrable_uniformSphereMeasure (g := fun u : E ↦ 2 * g u)
      (continuous_const.mul (continuous_sum_mul_abs_inner v c)))
      (integrable_widthFunction_uniformSphereMeasure hbdd), integral_const_mul,
      ← meanWidth_def, h, hg, integral_sum_mul_abs_inner]
    simp only [hv, mul_one, hsum]
    ring
  have hzero := (Continuous.ae_eq_iff_eq _ hcont continuous_const).1
    ((integral_eq_zero_iff_of_nonneg hnonneg
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 hint)
  -- On the sphere, `h_S(u) + h_S(-u) = 2 g(u)` with `h_S(±u) ≤ g(u)`, so `h_S(u) = g(u)`.
  have hsphere (u : E) (hu : ‖u‖ = 1) : realSupportFunction S u = g u := by
    have h₀ : 2 * g u - widthFunction S u = 0 := congrFun hzero ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
    have h₂ := hle (-u)
    simp only [inner_neg_right, abs_neg] at h₂
    rw [widthFunction_def] at h₀
    exact le_antisymm (hle u) (by simp only [hg] at h₀ ⊢; linarith)
  -- Both sides are positively homogeneous.
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hy' : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
  rw [hy', realSupportFunction_smul_right _ hny.le, hsphere _ (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny.ne'])]
  simp only [hg, Finset.mul_sum, inner_smul_right, abs_mul, abs_norm]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Equality in the cube bound.** Let unit vectors `v i` and nonnegative weights `c i`
decompose the identity, `∑ i, c i ⟪v i, x⟫ v i = x`, and let `S` be a nonempty closed convex set
with `|⟪v i, x⟫| ≤ 1` for every `i` and every `x ∈ S`. Then `S` has mean width `2 d m_d`, where
`d = finrank ℝ E` and `m_d = sphereAbsMean d`, exactly when `S` is the cube
`{x | ∀ j, |⟪b j, x⟫| ≤ 1}` of an orthonormal basis `b`. -/
theorem meanWidth_eq_iff_of_isotropic (hSc : IsClosed S) (hconv : Convex ℝ S) (hne : S.Nonempty)
    (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i) (hdec : ∀ x, ∑ i, (c i * ⟪v i, x⟫) • v i = x)
    (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) :
    meanWidth S = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) ↔
      ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E, S = {x | ∀ j, |⟪b j, x⟫| ≤ 1} := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ meanWidth_setOf_abs_inner_le_one b⟩
  have hbdd := isBounded_of_isotropic hc hdec hS
  have hg := realSupportFunction_eq_of_meanWidth_eq hv hc hdec hS h
  -- By separation from the closed convex set `S`, the constraints of positive weight cut out `S`.
  have hS' : S = {x | ∀ i, 0 < c i → |⟪v i, x⟫| ≤ 1} := by
    refine subset_antisymm (fun x hx i _ ↦ hS i x hx) fun x hx ↦ ?_
    rw [← hSc.closure_eq, ← hconv.convexHull_eq,
      mem_closure_convexHull_iff_forall_inner_le_supportFunction]
    intro y
    rw [← coe_realSupportFunction hne (hbdd.image_inner y).bddAbove, hg, EReal.coe_le_coe_iff]
    exact inner_le_sum_mul_abs_inner hc hdec hx y
  -- At a vector `v t` of positive weight the support function is at most `1`.
  have hpair (i t : ι) (hi : 0 < c i) (ht : 0 < c t) :
      ⟪v i, v t⟫ = 0 ∨ v i = v t ∨ v i = -v t := by
    refine inner_eq_zero_or_eq_or_eq_neg hv hc hdec (fun t _ ↦ ?_) hi ht
    rw [← hg, realSupportFunction_le_iff hne (hbdd.image_inner _).bddAbove]
    intro x hx
    rw [real_inner_comm]
    exact (le_abs_self _).trans (hS t x hx)
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_setOf_abs_inner_le_one hv hc hdec hpair
  exact ⟨b, hS'.trans hb⟩

end Set
