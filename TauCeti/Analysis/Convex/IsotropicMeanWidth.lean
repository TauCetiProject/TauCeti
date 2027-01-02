/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Zonotope.MeanWidth
public import TauCeti.Analysis.InnerProductSpace.Frame.Basic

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

* `Set.realSupportFunction_le_of_isotropic`: `h_S(u) ≤ ∑ i, c i |⟪v i, u⟫|`.
* `Set.isBounded_of_isotropic`: such a set `S` is bounded.
* `Set.meanWidth_le_of_isotropic`: the cube bound `meanWidth S ≤ 2 d m_d`.
* `Set.meanWidth_lt_of_isotropic`: the bound is strict if two of the `v i` of positive weight are
  neither orthogonal nor equal up to sign.
* `Set.eq_setOf_abs_inner_le_one_of_meanWidth_eq`: a nonempty closed convex set attaining the bound
  is cut out by the constraints of positive weight.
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

/-- **Pairing a decomposition of the identity with a direction.** If nonnegative weights `c i`
decompose the identity, `∑ i, c i ⟪v i, y⟫ v i = y` for every `y`, and `|⟪v i, x⟫| ≤ 1` whenever
`c i > 0`, then `⟪x, u⟫ ≤ ∑ i, c i |⟪v i, u⟫|` for every direction `u`. -/
theorem inner_le_sum_mul_abs_inner (hc : ∀ i, 0 ≤ c i)
    (hdec : ∀ x, ∑ i, c i • ⟪v i, x⟫ • v i = x) {x : E}
    (hx : ∀ i, 0 < c i → |⟪v i, x⟫| ≤ 1) (u : E) :
    ⟪x, u⟫ ≤ ∑ i, c i * |⟪v i, u⟫| := by
  calc ⟪x, u⟫ = ∑ i, c i * ⟪v i, x⟫ * ⟪v i, u⟫ := by
        simpa only [real_inner_comm x, RCLike.ofReal_real_eq_id, id_eq] using
          inner_eq_sum_mul_inner_mul_inner (𝕜 := ℝ) hdec x u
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

/-- If nonnegative weights decompose the identity and the support function bound
`∑ i, c i |⟪v i, v t⟫| ≤ 1` holds at every unit vector `v t` of positive weight, then any two
vectors of positive weight are orthogonal or equal up to sign. -/
private theorem inner_eq_zero_or_eq_or_eq_neg (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i)
    (hdec : ∀ x, ∑ i, c i • ⟪v i, x⟫ • v i = x)
    (hg : ∀ t, 0 < c t → ∑ i, c i * |⟪v i, v t⟫| ≤ 1) {i t : ι} (hi : 0 < c i) (ht : 0 < c t) :
    ⟪v i, v t⟫ = 0 ∨ v i = v t ∨ v i = -v t := by
  have habs (j : ι) : |⟪v j, v t⟫| ≤ 1 := by
    simpa [hv] using abs_real_inner_le_norm (v j) (v t)
  -- Pairing the decomposition of `v t` with `v t` gives `∑ j, c j ⟪v j, v t⟫² = 1`.
  have hsq : ∑ j, c j * ⟪v j, v t⟫ ^ 2 = 1 := by
    simpa [real_inner_self_eq_norm_sq, hv t, real_inner_comm (v t), mul_assoc, ← sq] using
      (inner_eq_sum_mul_inner_mul_inner (𝕜 := ℝ) hdec (v t) (v t)).symm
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
weight is, up to sign, a vector of `w`. -/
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
  -- Take `w` of maximal cardinality.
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
    (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i) (hdec : ∀ x, ∑ i, c i • ⟪v i, x⟫ • v i = x)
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
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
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
    (hdec : ∀ x, ∑ i, c i • ⟪v i, x⟫ • v i = x) (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) (u : E) :
    realSupportFunction S u ≤ ∑ i, c i * |⟪v i, u⟫| := by
  have hle (x : E) (hx : x ∈ S) : ⟪x, u⟫ ≤ ∑ i, c i * |⟪v i, u⟫| :=
    inner_le_sum_mul_abs_inner hc hdec (fun i _ ↦ hS i x hx) u
  obtain rfl | hne := S.eq_empty_or_nonempty
  · simpa using Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (abs_nonneg ⟪v i, u⟫)
  exact (realSupportFunction_le_iff hne ⟨_, forall_mem_image.2 hle⟩).2 hle

/-- A set satisfying the constraints `|⟪v i, x⟫| ≤ 1` of a decomposition of the identity is
bounded. The weights `c i` may have any sign and the `v i` need not be unit vectors. -/
theorem isBounded_of_isotropic (hdec : ∀ x, ∑ i, c i • ⟪v i, x⟫ • v i = x)
    (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) : IsBounded S := by
  -- `S` lies in the closed ball of radius `∑ i, |c i| ‖v i‖`.
  refine (isBounded_closedBall (x := (0 : E)) (r := ∑ i, |c i| * ‖v i‖)).subset fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, ← hdec x]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |c i| * (|⟪v i, x⟫| * ‖v i‖) ≤ |c i| * (1 * ‖v i‖) := by gcongr; exact hS i x hx
    _ = |c i| * ‖v i‖ := by rw [one_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The cube bound.** If unit vectors `v i` and nonnegative weights `c i` decompose the identity,
`∑ i, c i ⟪v i, x⟫ v i = x`, and `|⟪v i, x⟫| ≤ 1` for every `i` and every `x ∈ S`, then the mean
width of `S` is at most `2 d m_d`, the mean width of the cube `[-1, 1]^d`, where `d = finrank ℝ E`
and `m_d = sphereAbsMean d`. -/
theorem meanWidth_le_of_isotropic (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i)
    (hdec : ∀ x, ∑ i, c i • ⟪v i, x⟫ • v i = x) (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) :
    meanWidth S ≤ 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
  have hsum : ∑ i, c i = finrank ℝ E := by
    simpa [hv] using sum_mul_norm_sq_eq_finrank hdec
  rw [meanWidth_eq_two_mul_integral_realSupportFunction (isBounded_of_isotropic hdec hS)]
  calc 2 * ∫ u : sphere (0 : E) 1, realSupportFunction S u ∂uniformSphereMeasure E
      ≤ 2 * ∫ u : sphere (0 : E) 1, ∑ i, c i * |⟪v i, (u : E)⟫| ∂uniformSphereMeasure E := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact integral_mono
          (integrable_realSupportFunction_uniformSphereMeasure (isBounded_of_isotropic hdec hS))
          (continuous_sum_mul_abs_inner v c).integrable_uniformSphereMeasure
          fun u ↦ realSupportFunction_le_of_isotropic hc hdec hS u
    _ = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
        simp only [integral_sum_mul_abs_inner_uniformSphereMeasure, hv, mul_one, hsum]
        ring

/-- If the cube bound is attained, the support function of `S` equals `u ↦ ∑ i, c i |⟪v i, u⟫|`
everywhere. -/
private theorem realSupportFunction_eq_of_meanWidth_eq (hv : ∀ i, ‖v i‖ = 1)
    (hc : ∀ i, 0 ≤ c i) (hdec : ∀ x, ∑ i, c i • ⟪v i, x⟫ • v i = x)
    (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1)
    (h : meanWidth S = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E)) (y : E) :
    realSupportFunction S y = ∑ i, c i * |⟪v i, y⟫| := by
  have hbdd := isBounded_of_isotropic hdec hS
  have hsum : ∑ i, c i = finrank ℝ E := by
    simpa [hv] using sum_mul_norm_sq_eq_finrank hdec
  have hcont := continuous_sum_mul_abs_inner v c
  -- Both spherical averages equal `d m_d`, and `h_S ≤ ∑ i, c i |⟪v i, ·⟫|` pointwise.
  have hint : ∫ u : sphere (0 : E) 1, realSupportFunction S u ∂uniformSphereMeasure E =
      ∫ u : sphere (0 : E) 1, ∑ i, c i * |⟪v i, (u : E)⟫| ∂uniformSphereMeasure E := by
    rw [meanWidth_eq_two_mul_integral_realSupportFunction hbdd] at h
    simp only [integral_sum_mul_abs_inner_uniformSphereMeasure, hv, mul_one, hsum]
    linarith
  have hae := (integral_eq_iff_of_ae_le (integrable_realSupportFunction_uniformSphereMeasure hbdd)
    hcont.integrable_uniformSphereMeasure
    (ae_of_all _ fun u ↦ realSupportFunction_le_of_isotropic hc hdec hS u)).1 hint
  -- Both sides are continuous, so they agree everywhere on the sphere.
  have hsphere (u : E) (hu : ‖u‖ = 1) : realSupportFunction S u = ∑ i, c i * |⟪v i, u⟫| :=
    congrFun ((Continuous.ae_eq_iff_eq _
      ((continuous_realSupportFunction hbdd).comp continuous_subtypeVal)
      (hcont.comp continuous_subtypeVal)).1 hae) ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
  -- Both sides are positively homogeneous.
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hy' : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
  rw [hy', realSupportFunction_smul_right _ hny.le, hsphere _ (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny.ne'])]
  simp only [Finset.mul_sum, inner_smul_right, abs_mul, abs_norm]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The cube bound is strict** unless any two of the unit vectors `v i` of positive weight are
orthogonal or equal up to sign. The set `S` is only required to satisfy the constraints
`|⟪v i, x⟫| ≤ 1`; it need not be closed or convex. -/
theorem meanWidth_lt_of_isotropic (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i)
    (hdec : ∀ x, ∑ i, c i • ⟪v i, x⟫ • v i = x) (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) {i j : ι}
    (hi : 0 < c i) (hj : 0 < c j) (hij : ⟪v i, v j⟫ ≠ 0) (hne : v i ≠ v j) (hne' : v i ≠ -v j) :
    meanWidth S < 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
  refine (meanWidth_le_of_isotropic hv hc hdec hS).lt_of_ne fun h ↦ ?_
  have hg := realSupportFunction_eq_of_meanWidth_eq hv hc hdec hS h
  -- At each vector `v t` the support function is at most `1`.
  refine (inner_eq_zero_or_eq_or_eq_neg hv hc hdec (fun t _ ↦ ?_) hi hj).elim hij
    fun h ↦ h.elim hne hne'
  rw [← hg]
  obtain rfl | hSne := S.eq_empty_or_nonempty
  · simp
  rw [realSupportFunction_le_iff hSne
    ((isBounded_of_isotropic hdec hS).image_inner _).bddAbove]
  intro x hx
  rw [real_inner_comm]
  exact (le_abs_self _).trans (hS t x hx)

/-- **Equality in the cube bound determines the set.** If a nonempty closed convex set `S`
attains the cube bound, then `S` is cut out by the constraints of positive weight. -/
theorem eq_setOf_abs_inner_le_one_of_meanWidth_eq (hSc : IsClosed S) (hconv : Convex ℝ S)
    (hne : S.Nonempty) (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i)
    (hdec : ∀ x, ∑ i, c i • ⟪v i, x⟫ • v i = x) (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1)
    (h : meanWidth S = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E)) :
    S = {x | ∀ i, 0 < c i → |⟪v i, x⟫| ≤ 1} := by
  refine subset_antisymm (fun x hx i _ ↦ hS i x hx) fun x hx ↦ ?_
  -- Separate `x` from the closed convex set `S`.
  rw [← hSc.closure_eq, ← hconv.convexHull_eq,
    mem_closure_convexHull_iff_forall_inner_le_supportFunction]
  intro y
  rw [← coe_realSupportFunction hne
    ((isBounded_of_isotropic hdec hS).image_inner y).bddAbove,
    realSupportFunction_eq_of_meanWidth_eq hv hc hdec hS h, EReal.coe_le_coe_iff]
  exact inner_le_sum_mul_abs_inner hc hdec hx y

/-- **Equality in the cube bound.** Let unit vectors `v i` and nonnegative weights `c i`
decompose the identity, `∑ i, c i ⟪v i, x⟫ v i = x`, and let `S` be a nonempty closed convex set
with `|⟪v i, x⟫| ≤ 1` for every `i` and every `x ∈ S`. Then `S` has mean width `2 d m_d`, where
`d = finrank ℝ E` and `m_d = sphereAbsMean d`, exactly when `S` is the cube
`{x | ∀ j, |⟪b j, x⟫| ≤ 1}` of an orthonormal basis `b`. -/
theorem meanWidth_eq_iff_of_isotropic (hSc : IsClosed S) (hconv : Convex ℝ S) (hne : S.Nonempty)
    (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i) (hdec : ∀ x, ∑ i, c i • ⟪v i, x⟫ • v i = x)
    (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) :
    meanWidth S = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) ↔
      ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E, S = {x | ∀ j, |⟪b j, x⟫| ≤ 1} := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ meanWidth_setOf_abs_inner_le_one b⟩
  have hpair (i t : ι) (hi : 0 < c i) (ht : 0 < c t) :
      ⟪v i, v t⟫ = 0 ∨ v i = v t ∨ v i = -v t := by
    by_contra! hne
    exact (meanWidth_lt_of_isotropic hv hc hdec hS hi ht hne.1 hne.2.1 hne.2.2).ne h
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_setOf_abs_inner_le_one hv hc hdec hpair
  exact ⟨b, (eq_setOf_abs_inner_le_one_of_meanWidth_eq hSc hconv hne hv hc hdec hS h).trans hb⟩

end Set
