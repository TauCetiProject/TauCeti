/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import TauCeti.Analysis.Normed.Module.ModulusOfContinuity
public import TauCeti.Topology.ContinuousMap.PositiveLinearMap
import TauCeti.Topology.ContinuousOn.CompactDomination

/-!
# Korovkin's theorems

Korovkin's theorem says that a sequence of positive linear maps `Lₙ` of `C(X, ℝ)`, with `X`
compact, converges to the identity on every continuous function as soon as it does so on a few test
functions. Here the convergence is along an arbitrary filter and in the uniform norm, and no
continuity of the maps is assumed.

The test functions enter through a family `P_y(x) = ∑ᵢ aᵢ(y) gᵢ(x)` that is nonnegative and vanishes
only on the diagonal `x = y`. By compactness, a continuous function of `(x, y)` that vanishes on the
diagonal is bounded by `ε e(x) + C P_y(x)`, for `e` positive. Positivity turns this into a bound for
the images under `Lₙ`.

## Main results

* `TauCeti.tendsto_of_forall_tendsto_test_of_pos`: convergence on the test functions `gᵢ` and on one
  positive function implies convergence on every continuous function.
* `TauCeti.tendsto_of_forall_tendsto_test`: Korovkin's theorem on a compact space with at least two
  points, where the positive function comes from the test functions.
* `TauCeti.tendsto_iff_tendsto_one_and_tendsto_sum_sq`: if the functions `φᵢ` separate the points,
  then `1`, the `φᵢ` and `∑ᵢ φᵢ²` are test functions.
* `TauCeti.tendsto_iff_tendsto_one_id_sq`, `TauCeti.tendsto_iff_tendsto_one_cos_sin`,
  `TauCeti.tendsto_iff_tendsto_one_coord_sum_sq`: Korovkin's theorems on an interval, on the circle
  and on a compact set of `ℝᵈ`.
* `PositiveLinearMap.abs_apply_sub_le`: a quantitative form on an interval, with the
  modulus of continuity.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, 1993, Chapter 1, §3, Theorem 3.1, pp. 8–10.
* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, 1995, §4.1, E.3, p. 163.

The quantitative estimate is of the type of O. Shisha and B. Mond (1968). The interval case was
first formalized in B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>), file
`CKMA/Analysis/Approximation/Korovkin.lean`; the proofs here go through the theorem on a compact
space instead.
-/

public section

open Filter Set Topology

namespace TauCeti

section Compact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {ι α : Type*} [Fintype ι]

/-- The estimate for one positive linear map `L` in the proof of Korovkin's theorem: a bound
`|f x e y - f y e x| ≤ ε e x + C ∑ᵢ aᵢ(y) gᵢ(x)` for functions of `x` is carried by `L` to a bound
at the point `y`. -/
private theorem norm_mul_sub_mul_le (L : C(X, ℝ) →ₚ[ℝ] C(X, ℝ)) {g a : ι → C(X, ℝ)}
    {f e : C(X, ℝ)} {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (h : ∀ x y, |f x * e y - f y * e x| ≤ ε * e x + C * ∑ i, a i y * g i x) :
    ‖e * L f - f * L e‖ ≤ ε * ‖L e‖ + C * ‖∑ i, a i * L (g i)‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y ↦ ?_
  have hle : |e y • f - f y • e| ≤ ε • e + C • ∑ i, a i y • g i :=
    ContinuousMap.le_def.mpr fun x ↦ by simpa [mul_comm (e y)] using h x y
  have h2 := ContinuousMap.le_def.mp
    ((L.abs_apply_le_apply_abs _).trans (OrderHomClass.mono L hle)) y
  simp only [map_sub, map_add, map_smul, map_sum] at h2
  calc ‖(e * L f - f * L e) y‖ ≤ ε * L e y + C * (∑ i, a i * L (g i)) y := by simpa using h2
    _ ≤ ε * ‖L e‖ + C * ‖∑ i, a i * L (g i)‖ := by
        gcongr
        · exact (le_abs_self _).trans ((L e).norm_coe_le_norm y)
        · exact (le_abs_self _).trans ((∑ i, a i * L (g i)).norm_coe_le_norm y)

variable {l : Filter α} {L : α → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)}

/-- **Korovkin's theorem, with a positive test function**: let `P_y(x) = ∑ᵢ aᵢ(y) gᵢ(x)` be
nonnegative and zero only for `x = y`. If positive linear maps converge to the identity on the test
functions `gᵢ` and on one function `e` that is positive everywhere, then they converge to the
identity on every continuous function. -/
theorem tendsto_of_forall_tendsto_test_of_pos (g a : ι → C(X, ℝ))
    (hP : ∀ x y, 0 ≤ ∑ i, a i y * g i x) (hP₀ : ∀ x y, ∑ i, a i y * g i x = 0 ↔ x = y)
    (hL : ∀ i, Tendsto (fun n ↦ L n (g i)) l (𝓝 (g i))) {e : C(X, ℝ)} (he : ∀ x, 0 < e x)
    (hLe : Tendsto (fun n ↦ L n e) l (𝓝 e)) (f : C(X, ℝ)) :
    Tendsto (fun n ↦ L n f) l (𝓝 f) := by
  -- It suffices to show that `e * L n f - f * L n e` tends to `0`, as `e` is invertible.
  suffices h : Tendsto (fun n ↦ e * L n f - f * L n e) l (𝓝 0) by
    let e' : C(X, ℝ) := ⟨fun x ↦ (e x)⁻¹, e.continuous.inv₀ fun x ↦ (he x).ne'⟩
    have he' : e' * e = 1 := by
      ext x
      exact inv_mul_cancel₀ (he x).ne'
    have h2 := ((h.add (hLe.const_mul f)).const_mul e')
    simpa only [sub_add_cancel, zero_add, ← mul_assoc, he', one_mul, mul_right_comm e' f e]
      using h2
  -- The function `D n y = L n P_y y` tends to `P_y y = 0`, uniformly in `y`.
  have hD : Tendsto (fun n ↦ ∑ i, a i * L n (g i)) l (𝓝 0) := by
    have h0 : ∑ i, a i * g i = 0 := by
      ext y
      simpa using (hP₀ y y).mpr rfl
    rw [← h0]
    exact tendsto_finsetSum _ fun i _ ↦ (hL i).const_mul (a i)
  have hLe' : Tendsto (fun n ↦ ‖L n e‖) l (𝓝 ‖e‖) := hLe.norm
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro η hη
  set ε : ℝ := η / (2 * (‖e‖ + 1))
  have hε : 0 < ε := by positivity
  -- Dominate `(f x e y - f y e x) / e x` on `X × X`.
  obtain ⟨C, hC, hdom⟩ := isCompact_univ.exists_abs_le_add_mul (X := X × X)
    (F := fun p ↦ (f p.1 * e p.2 - f p.2 * e p.1) / e p.1)
    (P := fun p ↦ (∑ i, a i p.2 * g i p.1) / e p.1)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun p _ ↦ (he p.1).ne')
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun p _ ↦ (he p.1).ne')
    (fun p _ ↦ div_nonneg (hP _ _) (he _).le)
    (fun p _ hp ↦ by
      rw [div_eq_zero_iff, or_iff_left (he p.1).ne', hP₀] at hp
      rw [hp, sub_self, zero_div]) hε
  have hbound (n : α) := norm_mul_sub_mul_le (L n) hε.le hC (g := g) (a := a) fun x y ↦ by
    have h1 := hdom (x, y) (mem_univ _)
    rwa [abs_div, abs_of_pos (he x), div_le_iff₀ (he x), add_mul, mul_assoc C,
      div_mul_cancel₀ _ (he x).ne'] at h1
  have hlim : Tendsto (fun n ↦ ε * ‖L n e‖ + C * ‖∑ i, a i * L n (g i)‖) l (𝓝 (ε * ‖e‖)) := by
    simpa using (hLe'.const_mul ε).add (hD.norm.const_mul C)
  have hsmall : ε * ‖e‖ < η := by
    have : ε * (2 * (‖e‖ + 1)) = η := div_mul_cancel₀ _ (by positivity)
    nlinarith [norm_nonneg e]
  filter_upwards [hlim.eventually_lt_const hsmall] with n hn
  rw [dist_zero_right, norm_norm]
  exact (hbound n).trans_lt hn

/-- **Korovkin's theorem on a compact space** (DeVore–Lorentz, Chapter 1, Theorem 3.1). Let `X` have
at least two points and let `P_y(x) = ∑ᵢ aᵢ(y) gᵢ(x)` be nonnegative and zero exactly for `x = y`.
Then positive linear maps that converge to the identity on the test functions `gᵢ` converge to the
identity on every continuous function. -/
theorem tendsto_of_forall_tendsto_test [Nontrivial X] (g a : ι → C(X, ℝ))
    (hP : ∀ x y, 0 ≤ ∑ i, a i y * g i x) (hP₀ : ∀ x y, ∑ i, a i y * g i x = 0 ↔ x = y)
    (hL : ∀ i, Tendsto (fun n ↦ L n (g i)) l (𝓝 (g i))) (f : C(X, ℝ)) :
    Tendsto (fun n ↦ L n f) l (𝓝 f) := by
  -- For `y₁ ≠ y₂` the function `P_y₁ + P_y₂` is positive.
  obtain ⟨y₁, y₂, hy⟩ := exists_pair_ne X
  refine tendsto_of_forall_tendsto_test_of_pos (e := ∑ i, (a i y₁ + a i y₂) • g i) g a hP hP₀ hL
    (fun x ↦ ?_) ?_ f
  · have hx : (∑ i, (a i y₁ + a i y₂) • g i) x =
        ∑ i, a i y₁ * g i x + ∑ i, a i y₂ * g i x := by
      simp [add_mul, Finset.sum_add_distrib]
    rw [hx]
    refine (add_nonneg (hP x y₁) (hP x y₂)).lt_of_ne' fun h ↦ hy ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hP x y₁) (hP x y₂)).mp h
    exact ((hP₀ x y₁).mp h1).symm.trans ((hP₀ x y₂).mp h2)
  · simp only [map_sum, map_smul]
    exact tendsto_finsetSum _ fun i _ ↦ (hL i).const_smul _

/-- **Korovkin's theorem for functions that separate points**: if finitely many continuous functions
`φᵢ` separate the points of a compact space, then positive linear maps converge to the identity
exactly when they do on `1`, on the `φᵢ` and on `∑ᵢ φᵢ²`. -/
theorem tendsto_iff_tendsto_one_and_tendsto_sum_sq (φ : ι → C(X, ℝ))
    (hφ : ∀ x y, (∀ i, φ i x = φ i y) → x = y) :
    (∀ f, Tendsto (fun n ↦ L n f) l (𝓝 f)) ↔
      Tendsto (fun n ↦ L n 1) l (𝓝 1) ∧ (∀ i, Tendsto (fun n ↦ L n (φ i)) l (𝓝 (φ i))) ∧
      Tendsto (fun n ↦ L n (∑ i, φ i ^ 2)) l (𝓝 (∑ i, φ i ^ 2)) := by
  refine ⟨fun h ↦ ⟨h 1, fun i ↦ h (φ i), h _⟩, fun ⟨h1, hid, hsq⟩ f ↦ ?_⟩
  -- The test functions combine to `P_y(x) = ∑ᵢ (φᵢ x - φᵢ y)²`.
  let g : Option (Option ι) → C(X, ℝ)
    | none => 1
    | some none => ∑ i, φ i ^ 2
    | some (some i) => φ i
  let a : Option (Option ι) → C(X, ℝ)
    | none => ∑ i, φ i ^ 2
    | some none => 1
    | some (some i) => (-2 : ℝ) • φ i
  have hPeq (x y : X) : ∑ i, a i y * g i x = ∑ i, (φ i x - φ i y) ^ 2 := by
    simp only [Fintype.sum_option, g, a, one_apply, sum_apply,
      pow_apply, smul_apply, smul_eq_mul, mul_one, one_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine tendsto_of_forall_tendsto_test_of_pos g a (fun x y ↦ ?_) (fun x y ↦ ?_) ?_
    (e := 1) (fun x ↦ by simp) h1 f
  · rw [hPeq]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  · rw [hPeq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
    refine ⟨fun h ↦ hφ x y fun i ↦ ?_, fun h i _ ↦ by rw [h, sub_self, zero_pow two_ne_zero]⟩
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h i (Finset.mem_univ i)))
  · rintro (_ | _ | i)
    exacts [h1, hsq, hid i]

end Compact

section Examples

variable {α : Type*} {l : Filter α}

/-- **Korovkin's theorem on an interval** (Borwein–Erdélyi, §4.1, E.3): positive linear maps of
`C([a, b], ℝ)` converge to the identity exactly when they do on `1`, `x` and `x²`. The interval may
be a point or empty. -/
theorem tendsto_iff_tendsto_one_id_sq {a b : ℝ}
    (L : α → C(Icc a b, ℝ) →ₚ[ℝ] C(Icc a b, ℝ)) :
    (∀ f, Tendsto (fun n ↦ L n f) l (𝓝 f)) ↔
      Tendsto (fun n ↦ L n 1) l (𝓝 1) ∧
      Tendsto (fun n ↦ L n ⟨fun x ↦ (x : ℝ), continuous_subtypeVal⟩) l
        (𝓝 ⟨fun x ↦ (x : ℝ), continuous_subtypeVal⟩) ∧
      Tendsto (fun n ↦ L n ⟨fun x ↦ (x : ℝ) ^ 2, by fun_prop⟩) l
        (𝓝 ⟨fun x ↦ (x : ℝ) ^ 2, by fun_prop⟩) := by
  have h := tendsto_iff_tendsto_one_and_tendsto_sum_sq (L := L) (l := l)
    (fun _ : Unit ↦ (⟨fun x ↦ (x : ℝ), continuous_subtypeVal⟩ : C(Icc a b, ℝ)))
    fun x y hxy ↦ Subtype.ext (hxy ())
  have hsq : ∑ _i : Unit, (⟨fun x ↦ (x : ℝ), continuous_subtypeVal⟩ : C(Icc a b, ℝ)) ^ 2 =
      ⟨fun x ↦ (x : ℝ) ^ 2, by fun_prop⟩ := by
    ext x
    simp
  rw [h, hsq, forall_const]

/-- **Korovkin's theorem for `2π`-periodic functions** (Borwein–Erdélyi, §4.1, E.3): positive linear
maps of `C(Real.Angle, ℝ)` converge to the identity exactly when they do on `1`, `cos` and
`sin`. -/
theorem tendsto_iff_tendsto_one_cos_sin
    (L : α → C(Real.Angle, ℝ) →ₚ[ℝ] C(Real.Angle, ℝ)) :
    (∀ f, Tendsto (fun n ↦ L n f) l (𝓝 f)) ↔
      Tendsto (fun n ↦ L n 1) l (𝓝 1) ∧
      Tendsto (fun n ↦ L n ⟨Real.Angle.cos, Real.Angle.continuous_cos⟩) l
        (𝓝 ⟨Real.Angle.cos, Real.Angle.continuous_cos⟩) ∧
      Tendsto (fun n ↦ L n ⟨Real.Angle.sin, Real.Angle.continuous_sin⟩) l
        (𝓝 ⟨Real.Angle.sin, Real.Angle.continuous_sin⟩) := by
  have : CompactSpace Real.Angle := by
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    exact inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  let φ : Bool → C(Real.Angle, ℝ) := fun i ↦
    i.rec ⟨Real.Angle.sin, Real.Angle.continuous_sin⟩ ⟨Real.Angle.cos, Real.Angle.continuous_cos⟩
  have h := tendsto_iff_tendsto_one_and_tendsto_sum_sq (L := L) (l := l) φ
    fun x y hxy ↦ by
      induction x using Real.Angle.induction_on
      induction y using Real.Angle.induction_on
      exact Real.Angle.cos_sin_inj (by simpa [φ] using hxy true) (by simpa [φ] using hxy false)
  have hsq : ∑ i, φ i ^ 2 = 1 := by
    ext x
    simp [φ]
  rw [h, hsq, Bool.forall_bool]
  tauto

/-- **Korovkin's theorem on a compact set `K` of `ℝᵈ`** (DeVore–Lorentz, Chapter 1, p. 10):
positive linear maps of `C(K, ℝ)` converge to the identity exactly when they do on `1`, on the
coordinates `xⱼ` and on `|x|² = ∑ⱼ xⱼ²`. -/
theorem tendsto_iff_tendsto_one_coord_sum_sq {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    [CompactSpace K] (L : α → C(K, ℝ) →ₚ[ℝ] C(K, ℝ)) :
    (∀ f, Tendsto (fun n ↦ L n f) l (𝓝 f)) ↔
      Tendsto (fun n ↦ L n 1) l (𝓝 1) ∧
      (∀ j, Tendsto (fun n ↦ L n ((ContinuousMap.eval j).restrict K)) l
        (𝓝 ((ContinuousMap.eval j).restrict K))) ∧
      Tendsto (fun n ↦ L n (∑ j, (ContinuousMap.eval j).restrict K ^ 2)) l
        (𝓝 (∑ j, (ContinuousMap.eval j).restrict K ^ 2)) :=
  tendsto_iff_tendsto_one_and_tendsto_sum_sq _ fun _ _ hxy ↦ Subtype.ext (funext hxy)

end Examples

end TauCeti

/-- **The quantitative Korovkin estimate**: for a positive linear map `L` of `C([a, b], ℝ)`, every
`δ > 0` and every `x ∈ [a, b]`,
`|L f x - f x| ≤ |f x| |L 1 x - 1| + (L 1 x + δ⁻² L((· - x)²) x) ω(f, δ)`. -/
theorem PositiveLinearMap.abs_apply_sub_le {a b : ℝ} (L : C(Icc a b, ℝ) →ₚ[ℝ] C(Icc a b, ℝ))
    (f : C(Icc a b, ℝ)) {δ : ℝ} (hδ : 0 < δ) (x : Icc a b) :
    |L f x - f x| ≤ |f x| * |L 1 x - 1| +
      (L 1 x + δ⁻¹ ^ 2 * L ⟨fun t ↦ ((t : ℝ) - x) ^ 2, by fun_prop⟩ x) *
        TauCeti.modulusOfContinuity f δ := by
  set q : C(Icc a b, ℝ) := ⟨fun t ↦ ((t : ℝ) - x) ^ 2, by fun_prop⟩
  set ω : ℝ := TauCeti.modulusOfContinuity f δ
  have hle : |f - f x • 1| ≤ ω • (1 + δ⁻¹ ^ 2 • q) := ContinuousMap.le_def.mpr fun t ↦ by
    have h := TauCeti.dist_le_one_add_sq_mul_modulusOfContinuity (convex_Icc a b) f hδ t x
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, div_pow, sq_abs] at h
    simpa [q, mul_add, mul_comm ω, add_mul, div_eq_inv_mul] using h
  have h := ContinuousMap.le_def.mp
    ((L.abs_apply_le_apply_abs _).trans (OrderHomClass.mono L hle)) x
  simp only [map_sub, map_add, map_smul] at h
  have h' : |L f x - f x * L 1 x| ≤ (L 1 x + δ⁻¹ ^ 2 * L q x) * ω := by
    simpa [mul_comm ω, add_mul] using h
  calc |L f x - f x| = |f x * (L 1 x - 1) + (L f x - f x * L 1 x)| := by ring_nf
    _ ≤ |f x * (L 1 x - 1)| + |L f x - f x * L 1 x| := abs_add_le _ _
    _ ≤ |f x| * |L 1 x - 1| + (L 1 x + δ⁻¹ ^ 2 * L q x) * ω := by
        rw [abs_mul]
        gcongr
