/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.TwoVector
import TauCeti.Geometry.Symplectic.JHolomorphic.AffineFrame.HausdorffMeasure
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.PrescribedPoints
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg

/-!
# Pseudoholomorphic discs through given points, with countable preimage of a set of finite area

Let `J` be a `C¹` almost complex structure near a point `x₀` of a real vector space `E` of dimension
at least `4`, and let `Z ⊆ E` have finite two-dimensional Hausdorff measure. A given small
`J`-holomorphic disc `V` may meet `Z` in an uncountable set. This file moves it slightly, keeping
any finite set of its points fixed, to a `J`-holomorphic disc that meets `Z` in a countable set. The
disc `V` is assumed close to a complex line, in the sense that its derivative is close to a nonzero
`J(x₀)`-linear map `L`.

**A two-parameter family.** Choose coordinates with `x₀ = 0` and `J(0) = i`, in which `L` is
`w ↦ w v`. Let `P` be a polynomial vanishing at the given points, and let `η` be a unit vector
orthogonal to `v`, which exists as the complex dimension is at least two. Consider the discs `U_c`,
for small `c ∈ ℂ`, that agree with `V` at the zeros of `P` and are close to `V + c P η`
(`TauCeti.exists_pos_forall_exists_forall_eval_eq_zero_eq`). Then

`‖v‖ |z - z'| + |P(z)| |c - c'| ≤ 4 ‖U_c(z) - U_{c'}(z')‖`,

because `v` and `η` are orthogonal. So where `|P| ≥ m > 0` the map `(c, z) ↦ U_c(z)` is
antilipschitz, and the preimage of `Z` has finite two-dimensional Hausdorff measure. By Eilenberg's
inequality almost every `U_c` meets `Z` in finitely many points there. Letting `m → 0` gives a
countable set, since `P` has finitely many zeros.

## Main results

* `TauCeti.exists_pos_forall_exists_forall_eq_and_countable`: the disc through given points of `V`
  with countable preimage of `Z`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
* H. Federer, *Geometric Measure Theory*, Springer, 1969, 2.10.25 (Eilenberg's inequality).
-/

public section

open Complex Metric Set Filter MeasureTheory Module
open scoped ENNReal NNReal Topology InnerProductSpace

namespace TauCeti

section Standard

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {J : F → F →L[ℝ] F}
  {V : ℂ → F} {v η : F}

/-- A family of discs `U c`, for small `c ∈ ℂ`, close to the family `z v + c p(z) η`, for a unit
vector `η` orthogonal to `v ≠ 0`. -/
private structure IsNearLinearFamily (U : ℂ → ℂ → F) (p : ℂ → ℂ) (v η : F) (s ρ : ℝ) : Prop where
  ne_zero : v ≠ 0
  norm_eq_one : ‖η‖ = 1
  inner_eq_zero : ⟪v, η⟫_ℂ = 0
  differentiableAt : ∀ c ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) s, DifferentiableAt ℝ (U c) z
  norm_fderiv_sub_le : ∀ c ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) s, ∀ w,
    ‖fderiv ℝ (U c) z w - w • v‖ ≤ 4⁻¹ * ‖v‖ * ‖w‖
  norm_sub_sub_le : ∀ c ∈ ball (0 : ℂ) ρ, ∀ c' ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) s,
    ‖U c z - U c' z - p z • ((c - c') • η)‖ ≤ 8⁻¹ * ‖p z‖ * ‖c - c'‖

namespace IsNearLinearFamily

variable {U : ℂ → ℂ → F} {p : ℂ → ℂ} {s ρ : ℝ}

/-- The lower bound for the differences of the discs of the family. -/
private theorem norm_mul_add_norm_mul_le (h : IsNearLinearFamily U p v η s ρ) {c c' z z' : ℂ}
    (hc : c ∈ ball (0 : ℂ) ρ) (hc' : c' ∈ ball (0 : ℂ) ρ) (hz : z ∈ closedBall (0 : ℂ) s)
    (hz' : z' ∈ closedBall (0 : ℂ) s) :
    ‖v‖ * ‖z - z'‖ + ‖p z‖ * ‖c - c'‖ ≤ 4 * ‖U c z - U c' z'‖ := by
  have hv : (‖v‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h.ne_zero)
  have h1 := h.norm_sub_sub_le c hc c' hc' z hz
  have h2 : ‖U c' z - U c' z' - (z - z') • v‖ ≤ 4⁻¹ * ‖v‖ * ‖z - z'‖ := by
    have hlin (x : ℂ) : HasFDerivAt (𝕜 := ℝ) (fun x : ℂ ↦ x • v)
        ((ContinuousLinearMap.id ℝ ℂ).smulRight v) x := (hasFDerivAt_id x).smul_const v
    have := (convex_closedBall (0 : ℂ) s).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x ↦ U c' x - x • v) (C := 4⁻¹ * ‖v‖)
      (fun x hx ↦ ((h.differentiableAt c' hc' x hx).hasFDerivAt.sub (hlin x)).hasFDerivWithinAt)
      (fun x hx ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
        h.norm_fderiv_sub_le c' hc' x hx w) hz' hz
    rwa [sub_sub_sub_comm, ← sub_smul] at this
  have h3 : ‖v‖ * ‖z - z'‖ + ‖p z‖ * ‖c - c'‖ ≤ 2 * ‖(z - z') • v + p z • ((c - c') • η)‖ := by
    have := norm_add_norm_le_two_mul_norm_smul_add_smul (𝕜 := ℂ) (x := (‖v‖ : ℂ)⁻¹ • v)
      (by rw [norm_smul, norm_inv, norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h.ne_zero)]) h.norm_eq_one
      (by rw [inner_smul_left, h.inner_eq_zero, mul_zero]) ((z - z') * ‖v‖) (p z * (c - c'))
    rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hv, mul_one, norm_mul, norm_mul, norm_real,
      norm_norm, mul_comm ‖z - z'‖, mul_smul (p z)] at this
  have h4 : (z - z') • v + p z • ((c - c') • η) = (U c z - U c' z') -
      (U c z - U c' z - p z • ((c - c') • η)) - (U c' z - U c' z' - (z - z') • v) := by abel
  rw [h4] at h3
  have h5 := norm_sub_le ((U c z - U c' z') - (U c z - U c' z - p z • ((c - c') • η)))
    (U c' z - U c' z' - (z - z') • v)
  have h6 := norm_sub_le (U c z - U c' z') (U c z - U c' z - p z • ((c - c') • η))
  have : 0 ≤ ‖p z‖ * ‖c - c'‖ := by positivity
  linarith

variable [MeasurableSpace F] [BorelSpace F] {Z : Set F}

private theorem hausdorffMeasure_ne_top (h : IsNearLinearFamily U p v η s ρ) (hZ : μH[2] Z ≠ ∞)
    {m : ℝ} (hm : 0 < m) :
    μH[2] {q : ℂ × ℂ | q.1 ∈ ball 0 ρ ∧ q.2 ∈ closedBall 0 s ∧ m ≤ ‖p q.2‖ ∧ U q.1 q.2 ∈ Z}
      ≠ ∞ := by
  set S := {q : ℂ × ℂ | q.1 ∈ ball 0 ρ ∧ q.2 ∈ closedBall 0 s ∧ m ≤ ‖p q.2‖}
  set f : S → F := fun q ↦ U q.val.1 q.val.2
  have hv : 0 < ‖v‖ := norm_pos_iff.2 h.ne_zero
  have hf : AntilipschitzWith (Real.toNNReal (4 / min ‖v‖ m)) f := by
    refine AntilipschitzWith.of_le_mul_dist fun q q' ↦ ?_
    obtain ⟨hq1, hq2, hq3⟩ := q.property
    obtain ⟨hq1', hq2', -⟩ := q'.property
    have key := h.norm_mul_add_norm_mul_le hq1 hq1' hq2 hq2'
    rw [Subtype.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ key
    calc _ ≤ (‖q.val.1 - q'.val.1‖ + ‖q.val.2 - q'.val.2‖) * min ‖v‖ m := by
          gcongr
          exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
      _ = min ‖v‖ m * ‖q.val.2 - q'.val.2‖ + min ‖v‖ m * ‖q.val.1 - q'.val.1‖ := by ring
      _ ≤ _ := by
          gcongr
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans hq3
  have hset : {q : ℂ × ℂ | q.1 ∈ ball 0 ρ ∧ q.2 ∈ closedBall 0 s ∧ m ≤ ‖p q.2‖ ∧
      U q.1 q.2 ∈ Z} = Subtype.val '' (f ⁻¹' Z) := by
    ext q
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨q, h1, h2, h3⟩, h4, rfl⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    exact ⟨q.property.1, q.property.2.1, q.property.2.2, hq⟩
  rw [hset, isometry_subtypeVal.hausdorffMeasure_image (Or.inl zero_le_two)]
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.coe_ne_top) hZ)
    (hf.hausdorffMeasure_preimage_le zero_le_two _)

/-- **Almost every disc of the family has countable preimage of `Z`**, by Eilenberg's inequality. -/
private theorem ae_countable (h : IsNearLinearFamily U p v η s ρ) (hZ : μH[2] Z ≠ ∞)
    (hp : {z | p z = 0}.Countable) :
    ∀ᵐ c : ℂ, c ∈ ball (0 : ℂ) ρ → {z | ‖z‖ ≤ s ∧ U c z ∈ Z}.Countable := by
  have hS (n : ℕ) := ae_finite_preimage_prodMk (volume : Measure ℂ) (S := {q : ℂ × ℂ |
    q.1 ∈ ball 0 ρ ∧ q.2 ∈ closedBall 0 s ∧ ((n : ℝ) + 1)⁻¹ ≤ ‖p q.2‖ ∧ U q.1 q.2 ∈ Z}) (by
      rw [Complex.finrank_real_complex, Nat.cast_ofNat]
      exact h.hausdorffMeasure_ne_top hZ (by positivity))
  filter_upwards [ae_all_iff.2 hS] with c hc hcρ
  refine (hp.union (countable_iUnion fun n ↦ (hc n).countable)).mono fun z ⟨hz, hzZ⟩ ↦ ?_
  rcases eq_or_ne (p z) 0 with h0 | h0
  · exact .inl h0
  obtain ⟨n, hn⟩ := exists_nat_gt ‖p z‖⁻¹
  exact .inr (mem_iUnion.2 ⟨n, hcρ, mem_closedBall_zero_iff.2 hz,
    inv_le_of_inv_le₀ (norm_pos_iff.2 h0) (by linarith), hzZ⟩)

end IsNearLinearFamily

/-- In dimension at least two there is a unit vector orthogonal to a given nonzero vector. -/
private theorem exists_norm_eq_one_and_inner_eq_zero (hF : 2 ≤ finrank ℂ F) (hv : v ≠ 0) :
    ∃ η : F, ‖η‖ = 1 ∧ ⟪v, η⟫_ℂ = 0 := by
  have : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by omega)
  have h : (ℂ ∙ v)ᗮ ≠ ⊥ := fun h ↦ by
    have h1 := finrank_span_singleton (K := ℂ) hv
    rw [Submodule.orthogonal_eq_bot_iff.1 h, finrank_top] at h1
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨(‖x‖ : ℂ)⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hx, mul_zero]

/-- The discs `u (c η)` of a family `u` close to `V + c p`, for small `c`: they are close to `V`,
and to the affine family when `V` is close to `z ↦ z v`. -/
private theorem exists_pos_isNearLinearFamily (hv : v ≠ 0) (hη : ‖η‖ = 1) (hvη : ⟪v, η⟫_ℂ = 0)
    (hlin : ∀ z ∈ ball (0 : ℂ) 1, ∀ w, ‖fderiv ℝ V z w - w • v‖ ≤ 8⁻¹ * ‖v‖ * ‖w‖)
    {p : ℂ → ℂ} {A ρ : ℝ} (hA : ∀ z ∈ ball (0 : ℂ) 1, ‖p z‖ ≤ A) (hρ : 0 < ρ) {u : F → ℂ → F}
    (hu : ∀ c, ContDiffOn ℝ 1 (u c) (ball 0 1))
    (hdiff : ∀ c c', ‖c‖ ≤ ρ → ‖c'‖ ≤ ρ → ∀ z ∈ ball (0 : ℂ) 1,
      ‖u c z - u c' z - p z • (c - c')‖ ≤ 8⁻¹ * ‖p z‖ * ‖c - c'‖) (hu0 : EqOn (u 0) V (ball 0 1))
    (hD : TendstoLocallyUniformlyOn (fun c ↦ fderiv ℝ (u c)) (fderiv ℝ V) (𝓝 0) (ball 0 1))
    {s δ : ℝ} (hs : s < 1) (hδ : 0 < δ) :
    ∃ ρ' > 0, IsNearLinearFamily (fun c ↦ u (c • η)) p v η s ρ' ∧
      ∀ c ∈ ball (0 : ℂ) ρ', ∀ z ∈ ball (0 : ℂ) 1, ‖u (c • η) z - V z‖ ≤ δ := by
  have hηlim : Tendsto (fun c : ℂ ↦ c • η) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun c : ℂ ↦ c • η := by fun_prop
    simpa using h.tendsto 0
  have hnorm (c : ℂ) : ‖c • η‖ = ‖c‖ := by rw [norm_smul, hη, mul_one]
  have hsub : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs
  have hderiv := hηlim.eventually (Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hD _ hsub
      (isCompact_closedBall _ _)) (8⁻¹ * ‖v‖) (by positivity))
  have hlim : Tendsto (fun c : ℂ ↦ 2 * A * ‖c‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_norm_zero (E := ℂ)).const_mul (2 * A)
  obtain ⟨ρ', hρ', hball⟩ := Metric.eventually_nhds_iff_ball.1 (hderiv.and
    ((tendsto_norm_zero.eventually_lt_const hρ).and (hlim.eventually_lt_const hδ)))
  refine ⟨ρ', hρ', ⟨hv, hη, hvη, fun c _ z hz ↦ ((hu _).differentiableOn
    one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hsub hz)), fun c hc z hz w ↦ ?_,
    fun c hc c' hc' z hz ↦ ?_⟩, fun c hc z hz ↦ ?_⟩
  · have e1 := (hball c hc).1 z hz
    rw [dist_comm, dist_eq_norm] at e1
    replace e1 := ContinuousLinearMap.le_of_opNorm_le _ e1.le w
    have e2 := norm_add_le ((fderiv ℝ (u (c • η)) z - fderiv ℝ V z) w) (fderiv ℝ V z w - w • v)
    rw [sub_apply, sub_add_sub_cancel] at e2
    rw [sub_apply] at e1
    linarith [hlin z (hsub hz) w]
  · have := hdiff (c • η) (c' • η) ((hnorm c).trans_le (hball c hc).2.1.le)
      ((hnorm c').trans_le (hball c' hc').2.1.le) z (hsub hz)
    rwa [← sub_smul, hnorm] at this
  · have e1 := hdiff (c • η) 0 ((hnorm c).trans_le (hball c hc).2.1.le) (by simpa using hρ.le) z hz
    rw [hu0 hz, sub_zero, hnorm] at e1
    have e2 := norm_le_norm_add_norm_sub' (u (c • η) z - V z) (p z • c • η)
    rw [norm_smul, hnorm] at e2
    have e3 : ‖p z‖ * ‖c‖ ≤ A * ‖c‖ := by gcongr; exact hA z hz
    linarith [(hball c hc).2.2, mul_nonneg (norm_nonneg (p z)) (norm_nonneg c)]

/-- **A pseudoholomorphic disc through given points with countable preimage of `Z`**, for a
structure which is standard at `0`. -/
private theorem exists_pos_forall_exists_countable_of_apply_zero_eq [FiniteDimensional ℂ F]
    [MeasurableSpace F] [BorelSpace F] (hF : 2 ≤ finrank ℂ F) (hJ : ContDiffAt ℝ 1 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hJsq : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ r > 0, ∀ (V : ℂ → F) (v : F), v ≠ 0 → ContDiffOn ℝ 1 V (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z‖ < r) → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r) →
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ V z 1 + J (V z) (fderiv ℝ V z I) = 0) →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ w, ‖fderiv ℝ V z w - w • v‖ ≤ 8⁻¹ * ‖v‖ * ‖w‖) →
      ∀ (T : Finset ℂ) {Z : Set F}, μH[2] Z ≠ ∞ → ∀ {s δ : ℝ}, s < 1 → 0 < δ →
      ∃ u : ℂ → F, ContDiffOn ℝ 1 u (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) ∧
        (∀ a ∈ T, u a = V a) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖u z - V z‖ ≤ δ) ∧
        {z | ‖z‖ ≤ s ∧ u z ∈ Z}.Countable := by
  obtain ⟨r, hr, H⟩ := exists_pos_forall_exists_forall_eval_eq_zero_eq hJ hJ0 hJsq
    (κ := 8⁻¹) (by norm_num)
  refine ⟨r, hr, fun V v hv hV hVr hDV hcr hlin T Z hZ s δ hs hδ ↦ ?_⟩
  obtain ⟨η, hη, hvη⟩ := exists_norm_eq_one_and_inner_eq_zero hF hv
  set P : Polynomial ℂ := ∏ a ∈ T, (Polynomial.X - Polynomial.C a)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ ↦ Polynomial.X_sub_C_ne_zero a
  have hPT (a : ℂ) (ha : a ∈ T) : P.eval a = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero ha (by simp)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  obtain ⟨ρ, hρ, u, h1, h2, h3, h4, h5, h6⟩ := H V hV hVr hDV hcr P hP0
  obtain ⟨ρ', hρ', hfam, hclose⟩ := exists_pos_isNearLinearFamily hv hη hvη hlin
    (fun z hz ↦ hA z (ball_subset_closedBall hz)) hρ h1 h4 h5 h6 hs hδ
  have hroots : {z | P.eval z = 0}.Countable :=
    (P.roots.toFinset.finite_toSet.subset fun z hz ↦ by simpa [hP0] using hz).countable
  obtain ⟨c, hc, hcount⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0 : ℂ) hρ').ne' (ae_restrict_of_ae (hfam.ae_countable hZ hroots))
  exact ⟨u (c • η), h1 _, h2 _, fun a ha ↦ h3 _ a (hPT a ha), hclose c hc, hcount hc⟩

end Standard

section Coordinates

variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A real-linear map `L : ℂ → E` which is complex linear for `J₀`, in complex coordinates `Φ` on
`(E, J₀)`: it is `w ↦ w v` for the vector `v` corresponding to `L 1`. -/
private theorem apply_eq_apply_smul {J₀ : E →L[ℝ] E} (hJ₀ : ∀ v, J₀ (J₀ v) = -v) (Φ : F ≃L[ℝ] E)
    (hΦ : ∀ v, Φ (I • v) = J₀ (Φ v)) {L : ℂ →L[ℝ] E} (hL : L 1 + J₀ (L I) = 0) (w : ℂ) :
    L w = Φ (w • Φ.symm (L 1)) := by
  have h1 : J₀ (L 1) = L I := by
    have h := congrArg J₀ hL
    rwa [map_add, map_zero, hJ₀, add_neg_eq_zero] at h
  have h2 : w • Φ.symm (L 1) = w.re • Φ.symm (L 1) + w.im • I • Φ.symm (L 1) := by
    conv_lhs => rw [← re_add_im w, add_smul, mul_smul]
    rfl
  rw [h2, map_add, map_smul, map_smul, hΦ, Φ.apply_symm_apply, h1, ← map_smul, ← map_smul,
    ← map_add]
  simp

/-- A map close to `L` has, in complex coordinates `Φ`, derivative close to `w ↦ w v`. -/
private theorem norm_symm_apply_sub_smul_le (Φ : F ≃L[ℝ] E) {L D : ℂ →L[ℝ] E} {v : F}
    (hLv : ∀ w, L w = Φ (w • v))
    (hD : ‖D - L‖ ≤ 8⁻¹ / ((‖Φ.symm.toContinuousLinearMap‖ + 1) *
      (‖Φ.toContinuousLinearMap‖ + 1)) * ‖L‖) (w : ℂ) :
    ‖Φ.symm (D w) - w • v‖ ≤ 8⁻¹ * ‖v‖ * ‖w‖ := by
  set A := Φ.toContinuousLinearMap
  set Ψ := Φ.symm.toContinuousLinearMap
  have hLle : ‖L‖ ≤ ‖A‖ * ‖v‖ := L.opNorm_le_bound (by positivity) fun w ↦ by
    rw [hLv]
    refine (A.le_opNorm _).trans_eq ?_
    rw [norm_smul]
    ring
  have h1 : Φ.symm (D w) - w • v = Ψ ((D - L) w) := by
    rw [sub_apply, map_sub, hLv]
    exact congrArg _ (Φ.symm_apply_apply (w • v)).symm
  have h2 : ‖(D - L) w‖ ≤ 8⁻¹ / ((‖Ψ‖ + 1) * (‖A‖ + 1)) * (‖A‖ * ‖v‖) * ‖w‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (hD.trans (by gcongr)) w
  rw [h1]
  calc _ ≤ ‖Ψ‖ * (8⁻¹ / ((‖Ψ‖ + 1) * (‖A‖ + 1)) * (‖A‖ * ‖v‖) * ‖w‖) :=
        (Ψ.le_opNorm _).trans (by gcongr)
    _ = (‖Ψ‖ / (‖Ψ‖ + 1)) * (‖A‖ / (‖A‖ + 1)) * (8⁻¹ * ‖v‖ * ‖w‖) := by field_simp
    _ ≤ 1 * 1 * (8⁻¹ * ‖v‖ * ‖w‖) := by
        gcongr <;> exact (div_le_one (by positivity)).2 (by linarith)
    _ = _ := by ring

/-- The linear Cauchy–Riemann equation for `D : ℂ → E`, read in the coordinates `Φ`. -/
private theorem symm_apply_add_apply_symm_eq_zero (Φ : F ≃L[ℝ] E) {J₁ : F →L[ℝ] F}
    {J₀ : E →L[ℝ] E} (hΦ : ∀ v, Φ (J₁ v) = J₀ (Φ v)) {D : ℂ →L[ℝ] E} (hD : D 1 + J₀ (D I) = 0) :
    Φ.symm (D 1) + J₁ (Φ.symm (D I)) = 0 :=
  Φ.injective (by simpa [hΦ] using hD)

/-- If the coordinates `Φ⁻¹(x - x₀)` of a point `x` are close to `u`, then `x` is close to
`x₀ + Φ u`. -/
private theorem norm_add_apply_sub_le (Φ : F ≃L[ℝ] E) {x₀ x : E} {u : F} {δ : ℝ}
    (h : ‖u - Φ.symm (x - x₀)‖ ≤ δ / (‖Φ.toContinuousLinearMap‖ + 1)) :
    ‖x₀ + Φ u - x‖ ≤ δ := by
  have h1 : x₀ + Φ u - x = Φ.toContinuousLinearMap (u - Φ.symm (x - x₀)) :=
    (by rw [map_sub, Φ.apply_symm_apply]; abel : _ = Φ (u - Φ.symm (x - x₀)))
  rw [le_div_iff₀ (by positivity)] at h
  rw [h1]
  linarith [Φ.toContinuousLinearMap.le_opNorm (u - Φ.symm (x - x₀)),
    norm_nonneg (u - Φ.symm (x - x₀))]

end Coordinates

/-- **A pseudoholomorphic disc through given points of a disc, with countable preimage of a set of
finite area.** Let `J` be a `C¹` almost complex structure near a point `x₀` of a real normed space
`E` of dimension at least `4`, and let `Z ⊆ E` have finite two-dimensional Hausdorff measure. Let
`V` be a `J`-holomorphic disc that is close to `x₀`, has small derivative, and has derivative close
to a nonzero `J(x₀)`-linear map `L : ℂ → E`, relative to `‖L‖`. Then for every finite set `T` of
parameters in the plane, every `s < 1` and every `δ > 0` there is a `J`-holomorphic disc `u` within
`δ` of `V` that agrees with `V` on `T` and meets `Z` for only countably many parameters `‖z‖ ≤ s`.
-/
theorem exists_pos_forall_exists_forall_eq_and_countable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (hE : 4 ≤ finrank ℝ E)
    {J : E → E →L[ℝ] E} {x₀ : E} (hJ : ContDiffAt ℝ 1 J x₀)
    (hJsq : ∀ᶠ x in 𝓝 x₀, ∀ v, J x (J x v) = -v) {Z : Set E} (hZ : μH[2] Z ≠ ∞) :
    ∃ r > 0, ∃ κ > 0, ∀ (V : ℂ → E) (L : ℂ →L[ℝ] E), L ≠ 0 → L 1 + J x₀ (L I) = 0 →
      ContDiffOn ℝ 1 V (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, ‖V z - x₀‖ < r) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r) →
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ V z 1 + J (V z) (fderiv ℝ V z I) = 0) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z - L‖ ≤ κ * ‖L‖) →
      ∀ (T : Finset ℂ) {s δ : ℝ}, s < 1 → 0 < δ →
      ∃ u : ℂ → E, ContDiffOn ℝ 1 u (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) ∧
        (∀ a ∈ T, u a = V a) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖u z - V z‖ ≤ δ) ∧
        {z | ‖z‖ ≤ s ∧ u z ∈ Z}.Countable := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨n, Φ, J', hΦJ, hJ', hJ'0, hJJ', htr, r₁, hr₁, -, hZ'⟩ :=
    hJ.exists_continuousLinearEquiv_euclideanSpace_and_hausdorffMeasure_ne_top hJsq one_pos
      zero_le_two (ne_top_of_le_ne_top hZ (measure_mono inter_subset_left))
  have hF : 2 ≤ finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    have h := (finrank_real_of_complex _).symm.trans Φ.toLinearEquiv.finrank_eq
    omega
  obtain ⟨r, hr, H⟩ := exists_pos_forall_exists_countable_of_apply_zero_eq hF hJ' hJ'0 hJJ'
  set Ψ := Φ.symm.toContinuousLinearMap
  set A := Φ.toContinuousLinearMap
  have hΨ (x : E) : Φ (Ψ x) = x := Φ.apply_symm_apply x
  refine ⟨min r (r₁ / 2) / (‖Ψ‖ + 1), by positivity, 8⁻¹ / ((‖Ψ‖ + 1) * (‖A‖ + 1)), by positivity,
    fun V L hL hLJ hV hVr hDV hcr hVL T s δ hs hδ ↦ ?_⟩
  have hsmall {x : E} (hx : ‖x‖ < min r (r₁ / 2) / (‖Ψ‖ + 1)) : ‖Ψ x‖ < min r (r₁ / 2) := by
    rw [lt_div_iff₀ (by positivity)] at hx
    linarith [Ψ.le_opNorm x, norm_nonneg x]
  -- The disc `V` and the linear map `L` in the coordinates.
  set v := Ψ (L 1)
  have hLv : ∀ w, L w = Φ (w • v) := apply_eq_apply_smul (hJsq.self_of_nhds) Φ
    (fun w ↦ by simpa [hJ'0] using hΦJ 0 w) hLJ
  have hv : v ≠ 0 := fun h ↦ hL (ContinuousLinearMap.ext fun w ↦ by simp [hLv, h])
  have hdV (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      fderiv ℝ (fun w ↦ Ψ (V w - x₀)) z = Ψ ∘L fderiv ℝ V z :=
    (Ψ.hasFDerivAt.comp z (((hV.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt.sub_const x₀)).fderiv
  have hDV' (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ‖fderiv ℝ (fun w ↦ Ψ (V w - x₀)) z‖ ≤ r := by
    rw [hdV z hz]
    have h := (le_div_iff₀ (by positivity)).1 (hDV z hz)
    linarith [Ψ.opNorm_comp_le (fderiv ℝ V z), norm_nonneg (fderiv ℝ V z), min_le_left r (r₁ / 2)]
  have hcr' (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : fderiv ℝ (fun w ↦ Ψ (V w - x₀)) z 1 +
      J' (Ψ (V z - x₀)) (fderiv ℝ (fun w ↦ Ψ (V w - x₀)) z I) = 0 := by
    rw [hdV z hz]
    exact symm_apply_add_apply_symm_eq_zero Φ (hΦJ _) (by rw [hΨ, add_sub_cancel, hcr z hz])
  have hVv (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (w : ℂ) :
      ‖fderiv ℝ (fun w ↦ Ψ (V w - x₀)) z w - w • v‖ ≤ 8⁻¹ * ‖v‖ * ‖w‖ := by
    rw [hdV z hz]
    exact norm_symm_apply_sub_smul_le Φ hLv (hVL z hz) w
  obtain ⟨u, hu, hucr, huT, huV, hcount⟩ := H (fun w ↦ Ψ (V w - x₀)) v hv
    (Ψ.contDiff.comp_contDiffOn (hV.sub contDiffOn_const))
    (fun z hz ↦ (hsmall (hVr z hz)).trans_le (min_le_left _ _)) hDV' hcr' hVv T hZ' hs
    (δ := min (r₁ / 2) (δ / (‖A‖ + 1))) (by positivity)
  refine ⟨fun w ↦ x₀ + A (u w), contDiffOn_const.add (A.contDiff.comp_contDiffOn hu),
    fun z hz ↦ (htr u z).2 (hucr z hz), fun a ha ↦ ?_, fun z hz ↦ ?_, hcount.mono ?_⟩
  · exact (congrArg (fun x ↦ x₀ + Φ x) (huT a ha)).trans (by rw [hΨ, add_sub_cancel])
  · exact norm_add_apply_sub_le Φ ((huV z hz).trans (min_le_right _ _))
  · rintro z ⟨hz, hzZ⟩
    have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.trans_lt hs)
    refine ⟨hz, hzZ, mem_ball_zero_iff.2 ?_⟩
    linarith [(huV z hz1).trans (min_le_left _ _), (hsmall (hVr z hz1)).trans_le (min_le_right _ _),
      norm_le_norm_add_norm_sub' (u z) (Ψ (V z - x₀))]

end TauCeti
