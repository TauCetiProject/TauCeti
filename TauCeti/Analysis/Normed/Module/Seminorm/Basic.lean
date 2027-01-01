/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.Analysis.Convex.Function.Basic

/-!
# Basic lemmas for seminorms

This file collects basic lemmas for `Seminorm` complementing Mathlib:

* `Seminorm.norm_toSeminormedAddCommGroup`: the norm of the seminormed additive commutative
  group induced by a seminorm agrees with evaluating the seminorm.
* `Seminorm.sSup_of_not_bddAbove` and `Seminorm.iSup_of_not_bddAbove`: Mathlib's supremum of a set
  of seminorms is the pointwise supremum when the set is bounded above (`Seminorm.sSup_apply`),
  and the junk value `⊥` otherwise (after `Real.sSup_of_not_bddAbove` and
  `Real.iSup_of_not_bddAbove`).
* `Seminorm.mul_norm_add_le_smul_add_apply`: how two weighted bounds `w ‖g‖ ≤ K p₁ u` and
  `w ‖c‖ ≤ p₂ u` combine into a bound of `w ‖g + c‖` by the single seminorm `K • p₁ + p₂`,
  the step that turns estimates of the parts of a sum into a continuous seminorm.
* `Seminorm.apply_sum_sum_le`: a seminorm of a double sum over a finite type `ι` whose terms are
  at most `B` is at most `(card ι)² B`.
* `Seminorm.apply_smul_add_smul_le`: a combination `a • x + b • y` with coefficients of norm at
  most one has seminorm at most `p x + p y`.
* `ContinuousOn.comp_seminorm`: a function continuous on `[0, ∞)` composed with a continuous
  seminorm is continuous.
* `Seminorm.two_mul_pow_le_pow_sub_add_pow_add`: midpoint convexity of the powers of a seminorm,
  `2 * p x ^ n ≤ p (x - w) ^ n + p (x + w) ^ n`.
* `Seminorm.lipschitzWith_of_le_mul_norm`: a seminorm on a seminormed space bounded by `L` times
  the norm is `L`-Lipschitz.
* `Seminorm.apply_eq_norm_mul_apply_inv_norm_smul`: a seminorm over `ℝ` or `ℂ` is homogeneous
  along rays, `p x = ‖x‖ * p ((‖x‖⁻¹ : 𝕜) • x)` when `‖x‖ ≠ 0`.
* `Seminorm.exists_finite_cover_ball_of_precompact`: if a positive-radius `q`-ball is covered by
  finitely many translates of `c • p.ball 0 s` for every nonzero scalar `c`, then every `q`-ball
  admits a finite `ε`-net for `p` for every `ε > 0`.
* `TauCeti.exists_finite_cover_finset_sup_ball`: componentwise finite `ε`-nets for seminorms
  `p i` (`i ∈ s`) yield a finite `2 * ε`-net for the finite supremum `s.sup p`.
* `Module.Basis.exists_seminorm_forall_mul_abs_repr_le`: seminorms bounding the coordinates of a
  basis of a real vector space with prescribed weights.
-/

public section

namespace Seminorm

/-- The norm of the seminormed additive commutative group induced by `p` agrees with evaluating `p`.
-/
theorem norm_toSeminormedAddCommGroup {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [SMul 𝕜 E]
    (p : Seminorm 𝕜 E) (x : E) :
    @norm E p.toAddGroupSeminorm.toSeminormedAddCommGroup.toNorm x = p x := (rfl)

/-- A combination `a • x + b • y` with coefficients of norm at most one has seminorm at most
`p x + p y`. -/
theorem apply_smul_add_smul_le {𝕜 E : Type*} [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E]
    (p : Seminorm 𝕜 E) {a b : 𝕜} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (x y : E) :
    p (a • x + b • y) ≤ p x + p y := by
  refine (map_add_le_add p _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul]
  exact add_le_add (mul_le_of_le_one_left (apply_nonneg p x) ha)
    (mul_le_of_le_one_left (apply_nonneg p y) hb)

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The supremum of a set of seminorms that is not bounded above is the junk value `⊥`. -/
protected theorem sSup_of_not_bddAbove {s : Set (Seminorm 𝕜 E)} (hs : ¬BddAbove s) :
    sSup s = ⊥ :=
  dite_eq_right fun h => (hs (Seminorm.bddAbove_iff.2 h)).elim

/-- The supremum of a family of seminorms that is not bounded above is the junk value `⊥`. -/
protected theorem iSup_of_not_bddAbove {ι : Sort*} {p : ι → Seminorm 𝕜 E}
    (hp : ¬BddAbove (Set.range p)) : ⨆ i, p i = ⊥ :=
  Seminorm.sSup_of_not_bddAbove hp

/-- **Combining two weighted bounds into one seminorm.** If `w ‖g‖ ≤ K p₁ u` and
`w ‖c‖ ≤ p₂ u`, with `w, K ≥ 0`, then `w ‖g + c‖ ≤ (K • p₁ + p₂) u`. -/
theorem mul_norm_add_le_smul_add_apply {G : Type*} [SeminormedAddCommGroup G]
    (p₁ p₂ : Seminorm 𝕜 E) (u : E) {w K : ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K) {g c : G}
    (hg : w * ‖g‖ ≤ K * p₁ u) (hc : w * ‖c‖ ≤ p₂ u) :
    w * ‖g + c‖ ≤ (K.toNNReal • p₁ + p₂) u :=
  calc w * ‖g + c‖ ≤ w * ‖g‖ + w * ‖c‖ := by rw [← mul_add]; gcongr; exact norm_add_le _ _
    _ ≤ K * p₁ u + p₂ u := add_le_add hg hc
    _ = (K.toNNReal • p₁ + p₂) u := by simp [NNReal.smul_def, Real.coe_toNNReal _ hK]

/-- A seminorm of a double sum over a finite type `ι` whose terms are at most `B` is at most
`(card ι)² B`. -/
theorem apply_sum_sum_le {ι : Type*} [Fintype ι] (p : Seminorm 𝕜 E) (f : ι → ι → E) {B : ℝ}
    (h : ∀ i j, p (f i j) ≤ B) :
    p (∑ i, ∑ j, f i j) ≤ (Fintype.card ι : ℝ) ^ 2 * B :=
  calc p (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, p (f i j) :=
        (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
          (Finset.sum_le_sum fun i _ =>
            Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, B := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Midpoint convexity of the powers of a seminorm.** The value of `p ^ n` at `x` is at most the
average of its values at `x - w` and `x + w`. -/
theorem two_mul_pow_le_pow_sub_add_pow_add [SMul ℝ 𝕜] [NormSMulClass ℝ 𝕜] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] (p : Seminorm 𝕜 E) (n : ℕ) (x w : E) :
    2 * p x ^ n ≤ p (x - w) ^ n + p (x + w) ^ n := by
  have h := (p.convexOn.pow (fun x _ ↦ apply_nonneg p x) n).map_midpoint_le
    (Set.mem_univ (x - w)) (Set.mem_univ (x + w))
  rw [midpoint_sub_add, midpoint_eq_smul_add] at h
  simp only [Pi.pow_apply, invOf_eq_inv, smul_eq_mul] at h
  linarith

/-- A seminorm on a seminormed space that is bounded by `L` times the norm is `L`-Lipschitz. -/
theorem lipschitzWith_of_le_mul_norm {F : Type*} [SeminormedAddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 F) {L : NNReal} (hp : ∀ x, p x ≤ L * ‖x‖) : LipschitzWith L p :=
  .of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_sub_map_le_sub p x y).trans (hp _)

/-- A seminorm over `ℝ` or `ℂ` is homogeneous along rays: `p x = ‖x‖ * p ((‖x‖⁻¹ : 𝕜) • x)` when
`‖x‖ ≠ 0`. -/
theorem apply_eq_norm_mul_apply_inv_norm_smul {𝕜 F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup F]
    [Module 𝕜 F] (p : Seminorm 𝕜 F) {x : F} (hx : ‖x‖ ≠ 0) :
    p x = ‖x‖ * p ((‖x‖⁻¹ : 𝕜) • x) := by
  rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_norm, mul_inv_cancel_left₀ hx]

end Seminorm

/-- A function that is continuous on `[0, ∞)`, composed with a continuous seminorm, is continuous on
the whole space. -/
theorem ContinuousOn.comp_seminorm {𝕜 E Y : Type*} [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E]
    [TopologicalSpace E] [TopologicalSpace Y] {p : Seminorm 𝕜 E} {f : ℝ → Y}
    (hf : ContinuousOn f (Set.Ici 0)) (hp : Continuous p) : Continuous fun x ↦ f (p x) :=
  hf.comp_continuous hp fun x ↦ apply_nonneg p x

/-- For a basis `b` of a real vector space, of any cardinality, and weights `w i ≥ 0`, there is a
seminorm `p` which bounds each weighted coordinate: `w i * |b.repr x i| ≤ p x`. -/
theorem Module.Basis.exists_seminorm_forall_mul_abs_repr_le {ι H : Type*} [AddCommGroup H]
    [Module ℝ H] (b : Module.Basis ι ℝ H) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ p : Seminorm ℝ H, ∀ x i, w i * |b.repr x i| ≤ p x := by
  have hsum (x : H) : Summable fun i ↦ w i * |b.repr x i| :=
    summable_of_hasFiniteSupport ((b.repr x).hasFiniteSupport.subset fun i hi h ↦ hi (by simp [h]))
  refine ⟨Seminorm.of (fun x ↦ ∑' i, w i * |b.repr x i|) (fun x y ↦ ?_) fun a x ↦ ?_,
    fun x i ↦ (hsum x).le_tsum i fun j _ ↦ mul_nonneg (hw j) (abs_nonneg _)⟩
  · rw [← (hsum x).tsum_add (hsum y)]
    refine (hsum (x + y)).tsum_le_tsum (fun i ↦ ?_) ((hsum x).add (hsum y))
    rw [map_add, add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw i)
  · rw [Real.norm_eq_abs, ← tsum_mul_left]
    simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, mul_left_comm]

open scoped Pointwise in
/-- If a ball `q.ball 0 r` (`r > 0`) is covered by finitely many translates of `c • p.ball 0 s`
for every nonzero scalar `c`, then every ball `q.ball 0 R` admits a finite `ε`-net for `p`
for every `ε > 0`. -/
theorem Seminorm.exists_finite_cover_ball_of_precompact {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] (q : Seminorm 𝕜 E)
    {p : Seminorm 𝕜 E} {r s R : ℝ} (hr : 0 < r)
    (hpre : ∀ c : 𝕜, c ≠ 0 → ∃ F : Set E, F.Finite ∧
      q.ball 0 r ⊆ ⋃ y ∈ F, y +ᵥ (c • p.ball 0 s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set E, F.Finite ∧ q.ball 0 R ⊆ ⋃ y ∈ F, p.ball y ε := by
  obtain ⟨a, haR, ha⟩ := ((q.ball_zero_absorbs_ball_zero (r₂ := R) hr).and
    (Bornology.eventually_ne_cobounded 0)).exists
  obtain ⟨b, hbs, hb⟩ := ((p.ball_zero_absorbs_ball_zero (r₂ := s) hε).and
    (Bornology.eventually_ne_cobounded 0)).exists
  obtain ⟨F₀, hF₀, hcov⟩ := hpre (a⁻¹ * b⁻¹) (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hb))
  simp only [Set.iUnion_vadd_set, vadd_eq_add] at hcov
  refine ⟨a • F₀, hF₀.smul_set, ?_⟩
  calc q.ball 0 R
      ⊆ a • q.ball 0 r := haR
    _ ⊆ a • (F₀ + (a⁻¹ * b⁻¹) • p.ball 0 s) := Set.smul_set_mono hcov
    _ = a • F₀ + a • ((a⁻¹ * b⁻¹) • p.ball 0 s) := smul_add a F₀ _
    _ = a • F₀ + b⁻¹ • p.ball 0 s := by rw [smul_smul, mul_inv_cancel_left₀ ha]
    _ ⊆ a • F₀ + b⁻¹ • (b • p.ball 0 ε) := Set.add_subset_add_left (Set.smul_set_mono hbs)
    _ = a • F₀ + p.ball 0 ε := by rw [inv_smul_smul₀ hb]
    _ = ⋃ z ∈ a • F₀, p.ball z ε := by
      rw [← vadd_eq_add, ← Set.iUnion_vadd_set]
      simp only [p.vadd_ball, vadd_eq_add, add_zero]

namespace TauCeti

/-- If a set `A` admits a finite `ε`-net for each seminorm `p i` with `i ∈ s`, then `A` admits
a finite `2 * ε`-net for the finite supremum `s.sup p`. -/
theorem exists_finite_cover_finset_sup_ball {𝕜 E ι : Type*} [SeminormedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {p : ι → Seminorm 𝕜 E} {s : Finset ι} {A : Set E} {ε : ℝ}
    (hε : 0 < ε)
    (hnet : ∀ i ∈ s, ∃ F : Set E, F.Finite ∧ A ⊆ ⋃ y ∈ F, (p i).ball y ε) :
    ∃ F : Set E, F.Finite ∧ A ⊆ ⋃ y ∈ F, (s.sup p).ball y (2 * ε) := by
  classical
  choose Fᵢ hFᵢ hcovᵢ using fun i : s ↦ hnet i.val i.property
  have hxi (x : E) (hx : x ∈ A) (i : s) : ∃ y ∈ Fᵢ i, p i.val (x - y) < ε := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcovᵢ i hx)
    exact ⟨y, hy, (Seminorm.mem_ball _).1 hxy⟩
  choose! g hg hgx using hxi
  have himg : g '' A ⊆ Set.univ.pi Fᵢ := by
    rintro _ ⟨x, hx, rfl⟩ i _
    exact hg x hx i
  obtain ⟨F, hFA, hF, hFimg⟩ :=
    ((Set.Finite.pi hFᵢ).subset himg).exists_subset_finite_image_eq Set.Subset.rfl
  refine ⟨F, hF, fun x hx ↦ ?_⟩
  obtain ⟨z, hzF, hgz⟩ := hFimg.symm ▸ Set.mem_image_of_mem g hx
  refine Set.mem_iUnion₂.2 ⟨z, hzF, (Seminorm.mem_ball _).2 ?_⟩
  refine Seminorm.finset_sup_apply_lt (by positivity) fun i hi ↦ ?_
  have hz := hgx z (hFA hzF) ⟨i, hi⟩
  rw [congr_fun hgz ⟨i, hi⟩] at hz
  simpa only [sub_sub_sub_cancel_right, ← two_mul] using
    (map_sub_le_add (p i) (x - g x ⟨i, hi⟩) (z - g x ⟨i, hi⟩)).trans_lt
      (add_lt_add (hgx x hx ⟨i, hi⟩) hz)

end TauCeti
