/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Approximation.PositiveOperators.Basic
import TauCeti.Topology.ContinuousOn.CompactDomination

/-!
# Korovkin's theorem

Let `X` be a compact space with at least two points and let `g, a : ι → C(X, ℝ)` be finite
families such that the functions `Pᵧ(x) = ∑ i, a i y * g i x` are nonnegative and vanish exactly
on the diagonal `x = y`. Korovkin's theorem says that positive linear maps `Lₙ` of `C(X, ℝ)` which
converge to the identity on each test function `g i` converge to the identity on every
continuous function. Convergence is along an arbitrary filter, in the topology of `C(X, ℝ)`, which
is uniform convergence. The second point of `X` cannot be dropped: on a one-point space the empty
family satisfies the hypotheses on `P`, while `Lₙ = 0` does not converge at `1`.

The proof follows DeVore and Lorentz. Two points `y₁ ≠ y₂` give a positive function
`Q = Pᵧ₁ + Pᵧ₂` with constant coefficients, so that `Lₙ Q → Q` and `1 ≤ Q / min Q` bounds
`Lₙ 1` eventually. Since `Pᵧ(y) = 0`, the values `Lₙ(Pᵧ)(y)` tend to `0` uniformly in `y`. For
`f ∈ C(X, ℝ)` the functions `x ↦ f x - f y * Q x / Q y` vanish at `x = y`, and compactness
bounds them by `ε + C Pᵧ` (`IsCompact.exists_abs_le_add_mul`); positivity of `Lₙ` transfers this
bound to `Lₙ`, at the point `y` (`PositiveLinearMap.abs_apply_le_add_mul`).

The classical cases follow with explicit `Pᵧ`: on a compact subset of a Euclidean space with the
test functions `1`, `xⱼ`, `‖x‖²` and `Pᵧ(x) = ‖x - y‖²`; on an interval `[a, b]` with `1`, `x`,
`x²` and `Pᵧ(x) = (x - y)²`; and on the circle `Real.Angle` with `1`, `cos`, `sin` and
`Pᵧ(x) = 1 - cos (x - y)`. In these cases no second point is needed, since on a space with at
most one point convergence at `1` is enough. The forms on the interval and on the circle are stated
as equivalences, the converse being immediate.

## Main results

* `TauCeti.tendsto_of_forall_tendsto_test`: Korovkin's theorem on a compact space.
* `TauCeti.tendsto_of_forall_tendsto_test_of_pos` also covers spaces with at most one point
  when convergence holds on a strictly positive function.
* `TauCeti.tendsto_iff_tendsto_one_and_tendsto_sum_sq` gives a criterion for separating families,
  with `TauCeti.tendsto_iff_tendsto_one_coord_sum_sq` as its coordinate case on a product.
* `TauCeti.tendsto_of_tendsto_one_coord_norm_sq`: Korovkin's theorem on a compact subset of a
  Euclidean space, with the test functions `1`, `xⱼ` and `‖x‖²`.
* `TauCeti.tendsto_iff_tendsto_one_id_sq`: on `C([a, b], ℝ)`, convergence to the identity is
  convergence on `1`, `x` and `x²`.
* `TauCeti.tendsto_iff_tendsto_one_cos_sin`: on `C(Real.Angle, ℝ)`, convergence to the identity
  is convergence on `1`, `cos` and `sin`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 1, Theorem 3.1, pp. 8–10.
* J. M. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, New York, 1995, §4.1, E.3, p. 163.
* P. P. Korovkin, *Linear operators and approximation theory*, Hindustan Publishing Corp.,
  Delhi, 1960.
-/

public section

open Filter Topology

namespace TauCeti

section CompactSpace

variable {X : Type*} [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] {α : Type*} {l : Filter α} {L : α → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)}

/-- Positive linear maps converging to the identity on the test functions converge to the
identity on their linear combinations. -/
private theorem tendsto_apply_sum_smul {g : ι → C(X, ℝ)}
    (hL : ∀ i, Tendsto (fun n ↦ L n (g i)) l (𝓝 (g i))) (c : ι → ℝ) :
    Tendsto (fun n ↦ L n (∑ i, c i • g i)) l (𝓝 (∑ i, c i • g i)) := by
  simp only [map_sum, map_smul]
  exact tendsto_finsetSum _ fun i _ ↦ (hL i).const_smul (c i)

/-- On a space with at most one point, positive linear maps converging to the identity at `1`
converge to the identity on every continuous function, since every `f` is `f x₀ • 1`. -/
private theorem tendsto_of_subsingleton [Subsingleton X]
    (h₁ : Tendsto (fun n ↦ L n 1) l (𝓝 1)) (f : C(X, ℝ)) : Tendsto (fun n ↦ L n f) l (𝓝 f) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  have hf : f = f x₀ • 1 := ContinuousMap.ext fun x ↦ by simp [Subsingleton.elim x x₀]
  rw [hf]
  simpa only [map_smul] using h₁.const_smul (f x₀)

/-- Two points `y₁ ≠ y₂` give a combination `Q = Pᵧ₁ + Pᵧ₂` of the test functions, with
constant coefficients, that is positive everywhere. -/
private theorem exists_pos_sum_mul [Nontrivial X] (g a : ι → C(X, ℝ))
    (hP : ∀ x y, 0 ≤ ∑ i, a i y * g i x) (hP₀ : ∀ x y, ∑ i, a i y * g i x = 0 ↔ x = y) :
    ∃ c : ι → ℝ, ∀ x, 0 < ∑ i, c i * g i x := by
  obtain ⟨y₁, y₂, hy⟩ := exists_pair_ne X
  refine ⟨fun i ↦ a i y₁ + a i y₂, fun x ↦ ?_⟩
  simp only [add_mul, Finset.sum_add_distrib]
  refine (add_nonneg (hP x y₁) (hP x y₂)).lt_of_ne fun h ↦ hy ?_
  rw [eq_comm, add_eq_zero_iff_of_nonneg_left (hP x y₁) (hP x y₂)] at h
  exact ((hP₀ x y₁).1 h.1).symm.trans ((hP₀ x y₂).1 h.2)

variable [CompactSpace X]

/-- The estimate behind Korovkin's theorem, for a single positive linear map `T`. Let
`Q = ∑ i, c i • g i` be bounded below by `m > 0`, and let `|f x - f y * Q x / Q y| ≤ ε + C Pᵧ(x)`
with `Pᵧ(x) = ∑ i, a i y * g i x` vanishing at `x = y`. Then `|T f y - f y|` is bounded by
`ε m⁻¹ (‖Q‖ + ‖T Q - Q‖) + C ∑ i, ‖a i‖ ‖T (g i) - g i‖ + ‖f‖ m⁻¹ ‖T Q - Q‖`. -/
private theorem abs_apply_sub_apply_le (T : C(X, ℝ) →ₚ[ℝ] C(X, ℝ)) (g a : ι → C(X, ℝ))
    (hdiag : ∀ y, ∑ i, a i y * g i y = 0) {c : ι → ℝ} (m : ℝ) (hm : 0 < m)
    (hmQ : ∀ x, m ≤ (∑ i, c i • g i) x) {f : C(X, ℝ)} {ε C : ℝ}
    (hC : 0 ≤ C)
    (hf : ∀ x y, |f x - f y * (∑ i, c i • g i) x / (∑ i, c i • g i) y| ≤
      ε + C * ∑ i, a i y * g i x) (y : X) :
    |T f y - f y| ≤ ε * (m⁻¹ * (‖∑ i, c i • g i‖ + ‖T (∑ i, c i • g i) - ∑ i, c i • g i‖)) +
      C * ∑ i, ‖a i‖ * ‖T (g i) - g i‖ +
      ‖f‖ * m⁻¹ * ‖T (∑ i, c i • g i) - ∑ i, c i • g i‖ := by
  set Q := ∑ i, c i • g i
  have hQ (x : X) : 0 < Q x := hm.trans_le (hmQ x)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (by simpa [hdiag y] using hf y y)
  set P : C(X, ℝ) := ∑ i, a i y • g i
  set h : C(X, ℝ) := f - (f y / Q y) • Q
  have hh (x : X) : |h x| ≤ ε + C * P x := by
    simpa [h, P, div_mul_eq_mul_div] using hf x y
  -- `T 1 ≤ m⁻¹ T Q`, because `1 ≤ m⁻¹ Q`.
  have hT1 : T 1 y ≤ m⁻¹ * (‖Q‖ + ‖T Q - Q‖) := by
    have h1 : 1 ≤ m⁻¹ • Q := ContinuousMap.le_def.2 fun x ↦ by
      simpa [le_inv_mul_iff₀ hm] using hmQ x
    have := ContinuousMap.le_def.1 (OrderHomClass.mono T h1) y
    rw [map_smul, smul_apply, smul_eq_mul] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm.le))
    exact (le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm (T Q) y).trans
      (norm_le_norm_add_norm_sub' (T Q) Q))
  -- `T Pᵧ (y) = ∑ i, a i y * (T (g i) y - g i y)`, since `Pᵧ(y) = 0`.
  have hTP : T P y ≤ ∑ i, ‖a i‖ * ‖T (g i) - g i‖ := by
    have hTPy : T P y = ∑ i, a i y * (T (g i) y - g i y) := by
      simp only [P, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, hdiag y, sub_zero]
    rw [hTPy]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_))
    rw [abs_mul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm (a i) y)
      (ContinuousMap.norm_coe_le_norm (T (g i) - g i) y) (abs_nonneg _) (norm_nonneg _)
  have hfQ : |f y / Q y| ≤ ‖f‖ * m⁻¹ := by
    rw [abs_div, abs_of_pos (hQ y), div_eq_mul_inv]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm f y) (inv_anti₀ hm (hmQ y))
      (inv_nonneg.2 (hQ y).le) (norm_nonneg f)
  have hQQ : |T Q y - Q y| ≤ ‖T Q - Q‖ := ContinuousMap.norm_coe_le_norm (T Q - Q) y
  have hsplit : T f y - f y = T h y + f y / Q y * (T Q y - Q y) := by
    simp only [h, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    field_simp [(hQ y).ne']
    ring
  rw [hsplit]
  calc |T h y + f y / Q y * (T Q y - Q y)|
      ≤ |T h y| + |f y / Q y| * |T Q y - Q y| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ (ε * T 1 y + C * T P y) + ‖f‖ * m⁻¹ * ‖T Q - Q‖ :=
        add_le_add ((T.abs_apply_le_add_mul hh) y)
          (mul_le_mul hfQ hQQ (abs_nonneg _) (by positivity))
    _ ≤ _ := by gcongr

/-- **Korovkin's theorem** on a compact space (DeVore–Lorentz, Chapter 1, Theorem 3.1). Let `X` be
a compact space with at least two points, and let `g, a : ι → C(X, ℝ)` be finite families such
that the functions `Pᵧ(x) = ∑ i, a i y * g i x` are nonnegative and vanish exactly on the
diagonal. Positive linear maps of `C(X, ℝ)` converging to the identity on the test functions
`g i` along a filter converge to the identity on every continuous function. -/
theorem tendsto_of_forall_tendsto_test [Nontrivial X] (g a : ι → C(X, ℝ))
    (hP : ∀ x y, 0 ≤ ∑ i, a i y * g i x) (hP₀ : ∀ x y, ∑ i, a i y * g i x = 0 ↔ x = y)
    (hL : ∀ i, Tendsto (fun n ↦ L n (g i)) l (𝓝 (g i))) (f : C(X, ℝ)) :
    Tendsto (fun n ↦ L n f) l (𝓝 f) := by
  obtain ⟨c, hc⟩ := exists_pos_sum_mul g a hP hP₀
  set Q : C(X, ℝ) := ∑ i, c i • g i
  have hQ (x : X) : 0 < Q x := by simpa [Q] using hc x
  obtain ⟨x₀, -, hx₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty Q.continuous.continuousOn
  have hmQ (x : X) : Q x₀ ≤ Q x := hx₀ (Set.mem_univ x)
  -- The two error terms of `abs_apply_sub_apply_le` tend to `0`.
  have hE : Tendsto (fun n ↦ ‖L n Q - Q‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_apply_sum_smul hL c)
  have hD : Tendsto (fun n ↦ ∑ i, ‖a i‖ * ‖L n (g i) - g i‖) l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun i _ ↦
      (tendsto_iff_norm_sub_tendsto_zero.1 (hL i)).const_mul ‖a i‖
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ε, hε, hεη⟩ := exists_pos_mul_lt hη ((Q x₀)⁻¹ * ‖Q‖)
  -- Compactness bounds `f x - f y * Q x / Q y`, which vanishes on the diagonal, by `ε + C Pᵧ`.
  obtain ⟨C, hC, hFC⟩ := (isCompact_univ (X := X × X)).exists_abs_le_add_mul
    (F := fun p ↦ f p.1 - f p.2 * Q p.1 / Q p.2) (P := fun p ↦ ∑ i, a i p.2 * g i p.1)
    (by fun_prop (disch := exact fun p _ ↦ (hQ p.2).ne')) (by fun_prop) (fun p _ ↦ hP p.1 p.2)
    (fun p _ hp ↦ by
      rw [(hP₀ p.1 p.2).1 hp, mul_div_cancel_right₀ _ (hQ p.2).ne', sub_self]) hε
  have hb : Tendsto (fun n ↦ ε * ((Q x₀)⁻¹ * (‖Q‖ + ‖L n Q - Q‖)) +
      C * ∑ i, ‖a i‖ * ‖L n (g i) - g i‖ + ‖f‖ * (Q x₀)⁻¹ * ‖L n Q - Q‖) l
      (𝓝 ((Q x₀)⁻¹ * ‖Q‖ * ε)) := by
    have := (((tendsto_const_nhds (x := ‖Q‖)).add hE).const_mul (Q x₀)⁻¹).const_mul ε |>.add
      (hD.const_mul C) |>.add (hE.const_mul (‖f‖ * (Q x₀)⁻¹))
    convert this using 2
    ring
  filter_upwards [hb.eventually (gt_mem_nhds hεη)] with n hn
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hη]
  refine fun y ↦ lt_of_le_of_lt ?_ hn
  rw [sub_apply, Real.norm_eq_abs]
  exact abs_apply_sub_apply_le (L n) g a (fun y ↦ (hP₀ y y).2 rfl) (Q x₀) (hQ x₀) hmQ
    hC (fun x y ↦ hFC (x, y) (Set.mem_univ _)) y

/-- **Korovkin's theorem, with a positive test function**: let `P_y(x) = ∑ᵢ aᵢ(y) gᵢ(x)` be
nonnegative and zero exactly for `x = y`. If positive linear maps converge to the identity on the
test functions `gᵢ` and on one function `e` that is positive everywhere, then they converge to the
identity on every continuous function. -/
theorem tendsto_of_forall_tendsto_test_of_pos (g a : ι → C(X, ℝ))
    (hP : ∀ x y, 0 ≤ ∑ i, a i y * g i x) (hP₀ : ∀ x y, ∑ i, a i y * g i x = 0 ↔ x = y)
    (hL : ∀ i, Tendsto (fun n ↦ L n (g i)) l (𝓝 (g i))) {e : C(X, ℝ)} (he : ∀ x, 0 < e x)
    (hLe : Tendsto (fun n ↦ L n e) l (𝓝 e)) (f : C(X, ℝ)) :
    Tendsto (fun n ↦ L n f) l (𝓝 f) := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · apply tendsto_of_subsingleton (L := L) _ f
    rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
    · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
    have h1 : (e x₀)⁻¹ • e = 1 := ContinuousMap.ext fun x ↦ by
      simp [Subsingleton.elim x x₀, (he x₀).ne']
    simpa only [← map_smul, h1] using hLe.const_smul (e x₀)⁻¹
  · exact tendsto_of_forall_tendsto_test g a hP hP₀ hL f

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

end CompactSpace

/-- **Korovkin's theorem on a compact set `K` of `ℝᵈ`** (DeVore–Lorentz, Chapter 1, p. 10):
positive linear maps of `C(K, ℝ)` converge to the identity exactly when they do on `1`, on the
coordinates `xⱼ` and on `|x|² = ∑ⱼ xⱼ²`. -/
theorem tendsto_iff_tendsto_one_coord_sum_sq {α : Type*} {l : Filter α}
    {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    [CompactSpace K] (L : α → C(K, ℝ) →ₚ[ℝ] C(K, ℝ)) :
    (∀ f, Tendsto (fun n ↦ L n f) l (𝓝 f)) ↔
      Tendsto (fun n ↦ L n 1) l (𝓝 1) ∧
      (∀ j, Tendsto (fun n ↦ L n ((ContinuousMap.eval j).restrict K)) l
        (𝓝 ((ContinuousMap.eval j).restrict K))) ∧
      Tendsto (fun n ↦ L n (∑ j, (ContinuousMap.eval j).restrict K ^ 2)) l
        (𝓝 (∑ j, (ContinuousMap.eval j).restrict K ^ 2)) :=
  tendsto_iff_tendsto_one_and_tendsto_sum_sq _ fun _ _ hxy ↦ Subtype.ext (funext hxy)

/-- **Korovkin's theorem** on a compact subset `K` of a Euclidean space, with the test functions
`1`, the coordinates `xⱼ` and the squared norm `‖x‖²`: positive linear maps of `C(K, ℝ)` converging
to the identity on these functions converge to the identity on every continuous function. This
follows the method of DeVore–Lorentz (Chapter 1, p. 10), who state the case of a cube with the test
functions `1`, `xⱼ` and `xⱼ²`. When `K` has two points this is `tendsto_of_forall_tendsto_test` for
`Pᵧ(x) = ‖x - y‖² = ‖y‖² - 2 ∑ⱼ yⱼ xⱼ + ‖x‖²`; otherwise convergence at `1` suffices. -/
theorem tendsto_of_tendsto_one_coord_norm_sq {d : Type*} [Fintype d]
    {K : Set (EuclideanSpace ℝ d)} [CompactSpace K] {α : Type*} {l : Filter α}
    {L : α → C(K, ℝ) →ₚ[ℝ] C(K, ℝ)} (h₁ : Tendsto (fun n ↦ L n 1) l (𝓝 1))
    (hcoord : ∀ j, Tendsto (fun n ↦ L n ⟨fun x ↦ (x : EuclideanSpace ℝ d) j, by fun_prop⟩) l
      (𝓝 ⟨fun x ↦ (x : EuclideanSpace ℝ d) j, by fun_prop⟩))
    (hnorm_sq : Tendsto (fun n ↦ L n ⟨fun x ↦ ‖(x : EuclideanSpace ℝ d)‖ ^ 2, by fun_prop⟩) l
      (𝓝 ⟨fun x ↦ ‖(x : EuclideanSpace ℝ d)‖ ^ 2, by fun_prop⟩))
    (f : C(K, ℝ)) : Tendsto (fun n ↦ L n f) l (𝓝 f) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact tendsto_of_subsingleton h₁ f
  -- The test functions are indexed by `Option (Option d)`: `1`, then `‖x‖²`, then the `xⱼ`.
  let g : Option (Option d) → C(K, ℝ) := fun i ↦ i.elim 1 fun j ↦
    j.elim ⟨fun x ↦ ‖(x : EuclideanSpace ℝ d)‖ ^ 2, by fun_prop⟩
      fun j ↦ ⟨fun x ↦ (x : EuclideanSpace ℝ d) j, by fun_prop⟩
  let a : Option (Option d) → C(K, ℝ) := fun i ↦ i.elim
    ⟨fun y ↦ ‖(y : EuclideanSpace ℝ d)‖ ^ 2, by fun_prop⟩ fun j ↦
    j.elim 1 fun j ↦ ⟨fun y ↦ -2 * (y : EuclideanSpace ℝ d) j, by fun_prop⟩
  have hP (x y : K) : ∑ i, a i y * g i x = ‖(x : EuclideanSpace ℝ d) - y‖ ^ 2 := by
    simp only [Fintype.sum_option, a, g, Option.elim, ContinuousMap.coe_mk, one_apply,
      EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, mul_one, one_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine tendsto_of_forall_tendsto_test g a (fun x y ↦ hP x y ▸ by positivity)
    (fun x y ↦ by rw [hP, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, Subtype.coe_inj])
    (fun i ↦ ?_) f
  rcases i with _ | _ | j
  exacts [h₁, hnorm_sq, hcoord j]

/-- **Korovkin's theorem** on an interval (Korovkin's second theorem; Borwein–Erdélyi, §4.1, E.3):
positive linear maps of `C([a, b], ℝ)` converge to the identity along a filter exactly when they
do on `1`, `x` and `x²`. There is no hypothesis on `a` and `b`. -/
theorem tendsto_iff_tendsto_one_id_sq {a b : ℝ} {α : Type*} {l : Filter α}
    (L : α → C(Set.Icc a b, ℝ) →ₚ[ℝ] C(Set.Icc a b, ℝ)) :
    (∀ f, Tendsto (fun n ↦ L n f) l (𝓝 f)) ↔
      Tendsto (fun n ↦ L n 1) l (𝓝 1) ∧
      Tendsto (fun n ↦ L n ⟨fun x ↦ (x : ℝ), continuous_subtypeVal⟩) l
        (𝓝 ⟨fun x ↦ (x : ℝ), continuous_subtypeVal⟩) ∧
      Tendsto (fun n ↦ L n ⟨fun x ↦ (x : ℝ) ^ 2, by fun_prop⟩) l
        (𝓝 ⟨fun x ↦ (x : ℝ) ^ 2, by fun_prop⟩) := by
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, fun ⟨h₁, hx, hx₂⟩ f ↦ ?_⟩
  rcases subsingleton_or_nontrivial (Set.Icc a b) with _ | _
  · exact tendsto_of_subsingleton h₁ f
  -- `Pᵧ(x) = y² · 1 - 2y · x + 1 · x² = (x - y)²`.
  have hP (x y : ℝ) : y ^ 2 * 1 + -2 * y * x + 1 * x ^ 2 = (x - y) ^ 2 := by ring
  refine tendsto_of_forall_tendsto_test (X := Set.Icc a b)
    ![1, ⟨fun x ↦ (x : ℝ), continuous_subtypeVal⟩, ⟨fun x ↦ (x : ℝ) ^ 2, by fun_prop⟩]
    ![⟨fun y ↦ (y : ℝ) ^ 2, by fun_prop⟩, ⟨fun y ↦ -2 * (y : ℝ), by fun_prop⟩, 1]
    (fun x y ↦ ?_) (fun x y ↦ ?_) (fun i ↦ ?_) f
  · simp only [Fin.sum_univ_three, Matrix.cons_val, one_apply, ContinuousMap.coe_mk, hP]
    positivity
  · simp only [Fin.sum_univ_three, Matrix.cons_val, one_apply, ContinuousMap.coe_mk, hP]
    rw [sq_eq_zero_iff, sub_eq_zero, Subtype.coe_inj]
  · fin_cases i
    exacts [h₁, hx, hx₂]

/-- **Korovkin's theorem** for `2π`-periodic functions (Korovkin's first theorem;
Borwein–Erdélyi, §4.1, E.3): positive linear maps of `C(Real.Angle, ℝ)` converge to the identity
along a filter exactly when they do on `1`, `cos` and `sin`. -/
theorem tendsto_iff_tendsto_one_cos_sin {α : Type*} {l : Filter α}
    (L : α → C(Real.Angle, ℝ) →ₚ[ℝ] C(Real.Angle, ℝ)) :
    (∀ f, Tendsto (fun n ↦ L n f) l (𝓝 f)) ↔
      Tendsto (fun n ↦ L n 1) l (𝓝 1) ∧
      Tendsto (fun n ↦ L n ⟨Real.Angle.cos, Real.Angle.continuous_cos⟩) l
        (𝓝 ⟨Real.Angle.cos, Real.Angle.continuous_cos⟩) ∧
      Tendsto (fun n ↦ L n ⟨Real.Angle.sin, Real.Angle.continuous_sin⟩) l
        (𝓝 ⟨Real.Angle.sin, Real.Angle.continuous_sin⟩) := by
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, fun ⟨h₁, hcos, hsin⟩ f ↦ ?_⟩
  -- `Pᵧ(x) = 1 - cos y cos x - sin y sin x = 1 - cos (x - y)`.
  have hP (x y : Real.Angle) : 1 * 1 + -Real.Angle.cos y * Real.Angle.cos x +
      -Real.Angle.sin y * Real.Angle.sin x = 1 - Real.Angle.cos (x - y) := by
    rw [sub_eq_add_neg x y, Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg]
    ring
  refine tendsto_of_forall_tendsto_test
    ![1, ⟨Real.Angle.cos, Real.Angle.continuous_cos⟩, ⟨Real.Angle.sin, Real.Angle.continuous_sin⟩]
    ![1, ⟨fun y ↦ -Real.Angle.cos y, Real.Angle.continuous_cos.neg⟩,
      ⟨fun y ↦ -Real.Angle.sin y, Real.Angle.continuous_sin.neg⟩]
    (fun x y ↦ ?_) (fun x y ↦ ?_) (fun i ↦ ?_) f
  · simp only [Fin.sum_univ_three, Matrix.cons_val, one_apply, ContinuousMap.coe_mk, hP]
    induction x - y using Real.Angle.induction_on with
    | h θ => simpa [Real.Angle.cos_coe] using Real.cos_le_one θ
  · simp only [Fin.sum_univ_three, Matrix.cons_val, one_apply, ContinuousMap.coe_mk, hP]
    rw [sub_eq_zero, eq_comm, ← Real.Angle.cos_zero, Real.Angle.cos_eq_iff_eq_or_eq_neg, neg_zero,
      or_self, sub_eq_zero]
  · fin_cases i
    exacts [h₁, hcos, hsin]

end TauCeti
