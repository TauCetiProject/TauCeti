/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Geometry.Symplectic.AlmostComplex
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The metric of a compatible pair

A symplectic form `ω` compatible with an almost complex structure `J` determines a Riemannian
metric `g(v, w) = ω(v, J w)`. This file records the standard compatible-triple identities tying
`ω`, `J`, and `g` together, and packages the metric of a compatible pair as a genuine inner
product through Mathlib's `InnerProductSpace.Core`.

The metric is `TauCeti.SymplecticForm.associatedBilinForm`, already defined in `AlmostComplex.lean`.
Compatibility makes it symmetric and positive definite (recorded there); here we add the relations
that turn `(ω, J, g)` into a compatible triple: `J` is a `g`-isometry, `J` is `g`-skew-adjoint, and
`ω` is recovered from `g` and `J`. The capstone `TauCeti.SymplecticForm.Compatible.innerProductCore`
exhibits `g` as an inner product, the witness that the pointwise compatibility definition is
non-vacuous and behaves as a metric should; the energy of a `J`-holomorphic curve is measured
against exactly this metric.

## Main declarations

* `TauCeti.SymplecticForm.associatedBilinForm_apply_right_apply`: `g(v, J w) = -ω(v, w)`, holding
  for any `J` from the identity `J² = -1` alone.
* `TauCeti.SymplecticForm.Invariant.associatedBilinForm_apply_left_apply`: `g(J v, w) = ω(v, w)`,
  recovering `ω` from the metric.
* `TauCeti.SymplecticForm.Invariant.associatedBilinForm_invariant`: `J` is a `g`-isometry,
  `g(J v, J w) = g(v, w)`.
* `TauCeti.SymplecticForm.Invariant.associatedBilinForm_skewAdjoint`: `J` is `g`-skew-adjoint,
  `g(J v, w) = -g(v, J w)`.
* `TauCeti.SymplecticForm.Invariant.associatedBilinForm_add_apply_self`: the symmetric
  polarization identity for `g(a + J b, a + J b)`.
* `TauCeti.SymplecticForm.associatedBilinForm_apply_apply_of_isComplexLinearMap`: symplectic
  complex-linear maps preserve the metric.
* `TauCeti.SymplecticForm.Compatible.associatedBilinForm_add_add_le`: the vectors `a`, `b`, `c`
  are controlled in the metric by `a + δ b`, `c + δ J b` and `b`.
* `TauCeti.SymplecticForm.Compatible.innerProductCore`: the metric of a compatible pair as an
  `InnerProductSpace.Core ℝ V`.
* `TauCeti.SymplecticForm.abs_apply_le_norm_mul_norm`: when the inner product of `V` is the
  metric `ω(·, J ·)`, the symplectic form is bounded by it, `|ω(v, w)| ≤ ‖v‖ ‖w‖`.
* `TauCeti.SymplecticForm.half_mul_norm_sq_le_apply` and
  `TauCeti.SymplecticForm.exists_pos_closedBall_subset_forall_half_mul_norm_sq_le_apply`: for that
  inner product, `ω` tames an operator within `1 / 2` of `J` with constant `1 / 2`, and so tames a
  continuous field of operators equal to `J` at a point on a closed ball about it.
* `TauCeti.SymplecticForm.norm_toContinuousBilinearMap_le_one`: for that inner product, the
  continuous bilinear map of `ω` has operator norm at most one.
* `TauCeti.SymplecticForm.inner_apply_left_eq_of_apply_apply_eq_inner` and
  `TauCeti.SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner`: for that inner
  product, `⟪J v, w⟫ = ω(v, w)` and `J` is skew-adjoint.
* `TauCeti.SymplecticForm.ne_zero_of_apply_apply_eq_mul_inner`,
  `TauCeti.SymplecticForm.apply_inv_smul_apply_eq_inner_of_apply_apply_eq_mul_inner` and
  `TauCeti.SymplecticForm.inner_apply_apply_eq_of_apply_apply_eq_mul_inner`: when the metric is a
  multiple `c ⟪·, ·⟫` of the inner product, `c ≠ 0` on a nonzero space, `ω(u, c⁻¹ J v) = ⟪u, v⟫`,
  and `J` is an isometry.
* `TauCeti.SymplecticForm.inner_apply_left_eq_neg_of_apply_eq_inner` and
  `TauCeti.SymplecticForm.isInvertible_of_apply_eq_inner`: if `ω(v, w) = ⟪J v, w⟫` for an
  operator `J`, then `J` is skew-adjoint, and invertible in finite dimension.
* `TauCeti.AlmostComplexStructure.symplecticForm`: the symplectic form `ω(v, w) = ⟪J v, w⟫` of an
  orthogonal almost complex structure `J` on a real inner product space, compatible with `J`
  (`TauCeti.AlmostComplexStructure.symplecticForm_compatible`) with the inner product as its
  metric (`TauCeti.AlmostComplexStructure.symplecticForm_associatedBilinForm_apply`). An
  operator within `1 / 2` of `J` is tamed by it with constant `1 / 2`
  (`TauCeti.AlmostComplexStructure.half_mul_norm_sq_le_symplecticForm_apply`).

The conventions follow McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Section 2.1: a compatible pair `(ω, J)` determines a metric `g(v, w) = ω(v, J w)`.
-/

public section

namespace TauCeti

namespace SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ω : SymplecticForm V} {J : AlmostComplexStructure V}

/-- Applying `J` to the right argument of the metric `g(v, w) = ω(v, J w)` negates the symplectic
form: `g(v, J w) = -ω(v, w)`. This uses only `J² = -1`, not compatibility. -/
lemma associatedBilinForm_apply_right_apply (v w : V) :
    ω.associatedBilinForm J v (J w) = -ω v w := by
  rw [associatedBilinForm_apply, AlmostComplexStructure.apply_apply]
  exact map_neg (ω.toBilinForm v) w

namespace Invariant

/-- Pointwise form of invariance under applying `J` to both arguments. -/
@[simp]
lemma apply (hinv : ω.Invariant J) (v w : V) : ω (J v) (J w) = ω v w :=
  (ω.invariant_iff J).mp hinv v w

/-- The metric recovers the symplectic form: `g(J v, w) = ω(v, w)`. -/
lemma associatedBilinForm_apply_left_apply (hinv : ω.Invariant J) (v w : V) :
    ω.associatedBilinForm J (J v) w = ω v w := by
  rw [associatedBilinForm_apply, hinv.apply]

/-- Pointwise recovery of the symplectic form from the metric and `J`: `ω(v, w) = g(J v, w)`. -/
lemma symplecticForm_apply_eq_associatedBilinForm_apply_left_apply
    (hinv : ω.Invariant J) (v w : V) :
    ω v w = ω.associatedBilinForm J (J v) w :=
  (hinv.associatedBilinForm_apply_left_apply v w).symm

/-- `J` is an isometry of the metric `g`: `g(J v, J w) = g(v, w)`. -/
lemma associatedBilinForm_invariant (hinv : ω.Invariant J) (v w : V) :
    ω.associatedBilinForm J (J v) (J w) = ω.associatedBilinForm J v w := by
  rw [hinv.associatedBilinForm_apply_left_apply v (J w), associatedBilinForm_apply]

/-- `J` is skew-adjoint for the metric `g`: `g(J v, w) = -g(v, J w)`. -/
lemma associatedBilinForm_skewAdjoint (hinv : ω.Invariant J) (v w : V) :
    ω.associatedBilinForm J (J v) w = -ω.associatedBilinForm J v (J w) := by
  rw [hinv.associatedBilinForm_apply_left_apply, associatedBilinForm_apply_right_apply, neg_neg]

/-- The polarization identity for the associated metric of a `J`-invariant form:
`g(a + J b, a + J b) = g(a, a) + g(b, b) - 2 ω(a, b)`, where
`g = ω.associatedBilinForm J`. -/
lemma associatedBilinForm_add_apply_self (hinv : ω.Invariant J) (a b : V) :
    ω.associatedBilinForm J (a + J b) (a + J b) =
      ω.associatedBilinForm J a a + ω.associatedBilinForm J b b - 2 * ω a b := by
  have hpol := hinv.associatedBilinForm_isSymm.polarization a (J b)
  have hcross : ω.associatedBilinForm J a (J b) = -ω a b :=
    associatedBilinForm_apply_right_apply a b
  have hself : ω.associatedBilinForm J (J b) (J b) = ω.associatedBilinForm J b b :=
    ω.associatedBilinForm_apply_apply_self_eq J b
  linarith

end Invariant

/-- The metric `g(v, v) = ω(v, J v)` is nonnegative under positive-definiteness. -/
lemma associatedBilinForm_self_nonneg
    (hpositive : (ω.associatedBilinForm J).toQuadraticMap.PosDef) (v : V) :
    0 ≤ ω.associatedBilinForm J v v := by
  simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hpositive.nonneg v

/-- The diagonal `ω(v, J v)` is nonnegative under positive-definiteness of the associated metric. -/
lemma symplecticForm_apply_apply_self_nonneg
    (hpositive : (ω.associatedBilinForm J).toQuadraticMap.PosDef) (v : V) : 0 ≤ ω v (J v) :=
  associatedBilinForm_self_nonneg hpositive v

/-- Positive-definiteness of the associated metric detects zero vectors on the diagonal. -/
lemma associatedBilinForm_self_eq_zero
    (hpositive : (ω.associatedBilinForm J).toQuadraticMap.PosDef) {v : V} :
    ω.associatedBilinForm J v v = 0 ↔ v = 0 := by
  refine ⟨fun hv => hpositive.anisotropic v ?_, ?_⟩
  · simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hv
  · rintro rfl
    simp

/-- A linear map carrying `ω` to `ω₂` and complex linear from `J` to `J₂` carries the metric
`ω(·, J ·)` to the metric `ω₂(·, J₂ ·)`. In particular a symplectic map commuting with `J`
preserves the metric of `(ω, J)`. -/
lemma associatedBilinForm_apply_apply_of_isComplexLinearMap {W : Type*} [AddCommGroup W]
    [Module ℝ W] {ω₂ : SymplecticForm W} {J₂ : AlmostComplexStructure W} {F : V →ₗ[ℝ] W}
    (hω : ∀ v w, ω₂ (F v) (F w) = ω v w) (hF : IsComplexLinearMap J J₂ F) (v w : V) :
    ω₂.associatedBilinForm J₂ (F v) (F w) = ω.associatedBilinForm J v w := by
  rw [associatedBilinForm_apply, associatedBilinForm_apply,
    ← (isComplexLinearMap_iff_apply J J₂ F).mp hF, hω]

namespace Compatible

/-- The metric recovers the symplectic form: `g(J v, w) = ω(v, w)`. -/
lemma associatedBilinForm_apply_left_apply (h : ω.Compatible J) (v w : V) :
    ω.associatedBilinForm J (J v) w = ω v w :=
  h.invariant.associatedBilinForm_apply_left_apply v w

/-- Pointwise recovery of the symplectic form from the metric and `J`: `ω(v, w) = g(J v, w)`. -/
lemma symplecticForm_apply_eq_associatedBilinForm_apply_left_apply
    (h : ω.Compatible J) (v w : V) :
    ω v w = ω.associatedBilinForm J (J v) w :=
  h.invariant.symplecticForm_apply_eq_associatedBilinForm_apply_left_apply v w

/-- `J` is an isometry of the metric `g`: `g(J v, J w) = g(v, w)`. -/
lemma associatedBilinForm_invariant (h : ω.Compatible J) (v w : V) :
    ω.associatedBilinForm J (J v) (J w) = ω.associatedBilinForm J v w :=
  h.invariant.associatedBilinForm_invariant v w

/-- `J` is skew-adjoint for the metric `g`: `g(J v, w) = -g(v, J w)`. -/
lemma associatedBilinForm_skewAdjoint (h : ω.Compatible J) (v w : V) :
    ω.associatedBilinForm J (J v) w = -ω.associatedBilinForm J v (J w) :=
  h.invariant.associatedBilinForm_skewAdjoint v w

/-- The metric `g(v, v) = ω(v, J v)` is nonnegative. -/
lemma associatedBilinForm_self_nonneg (h : ω.Compatible J) (v : V) :
    0 ≤ ω.associatedBilinForm J v v :=
  SymplecticForm.associatedBilinForm_self_nonneg h.positive v

/-- The diagonal `ω(v, J v)` of the associated metric is nonnegative. -/
lemma symplecticForm_apply_apply_self_nonneg (h : ω.Compatible J) (v : V) : 0 ≤ ω v (J v) :=
  SymplecticForm.symplecticForm_apply_apply_self_nonneg h.positive v

/-- The metric is positive definite in the sense that `g(v, v) = 0` exactly when `v = 0`. -/
lemma associatedBilinForm_self_eq_zero (h : ω.Compatible J) {v : V} :
    ω.associatedBilinForm J v v = 0 ↔ v = 0 :=
  SymplecticForm.associatedBilinForm_self_eq_zero h.positive

/-- A comparison of metric norms under a shift by `b` and `J b`: the vectors `a`, `c`, `b` are
controlled by the shifted vectors `a + δ b` and `c + δ J b`, since `g(J b, J b) = g(b, b)`. It is
the pointwise comparison of weighted energy densities under conjugation by an exponential
weight. -/
lemma associatedBilinForm_add_add_le (h : ω.Compatible J) (δ : ℝ) (a b c : V) :
    (ω.associatedBilinForm J a a + ω.associatedBilinForm J c c) + ω.associatedBilinForm J b b ≤
      (2 + 4 * δ ^ 2) * ((ω.associatedBilinForm J (a + δ • b) (a + δ • b) +
        ω.associatedBilinForm J (c + δ • J b) (c + δ • J b)) + ω.associatedBilinForm J b b) := by
  -- `g(x, x) ≤ 2 g(x + y, x + y) + 2 g(y, y)`, since the difference is `g(x + 2 y, x + 2 y)`.
  have key (x y : V) : ω.associatedBilinForm J x x ≤
      2 * ω.associatedBilinForm J (x + y) (x + y) + 2 * ω.associatedBilinForm J y y := by
    have h' := h.associatedBilinForm_self_nonneg (x + (2 : ℝ) • y)
    simp only [associatedBilinForm_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] at h' ⊢
    nlinarith [h.associatedBilinForm_apply_swap x y]
  have h₁ := key a (δ • b)
  have h₂ := key c (δ • J b)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h.associatedBilinForm_invariant b b]
    at h₁ h₂
  have ha := h.associatedBilinForm_self_nonneg (a + δ • b)
  have hc := h.associatedBilinForm_self_nonneg (c + δ • J b)
  have hb := h.associatedBilinForm_self_nonneg b
  nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) ha, mul_nonneg (sq_nonneg δ) hc,
    mul_nonneg (sq_nonneg δ) hb]

/-- The metric of a compatible pair, packaged as an `InnerProductSpace.Core ℝ V`.

The inner product is the associated metric `⟪v, w⟫ = ω(v, J w)`. -/
@[expose, implicit_reducible]
noncomputable def innerProductCore (h : ω.Compatible J) : InnerProductSpace.Core ℝ V where
  inner v w := ω v (J w)
  conj_inner_symm v w := by
    simpa [associatedBilinForm_apply, RCLike.conj_to_real]
      using h.associatedBilinForm_apply_swap w v
  re_inner_nonneg v := by
    simpa using h.symplecticForm_apply_apply_self_nonneg v
  add_left v w x := by
    simp
  smul_left v w r := by
    simp [smul_eq_mul]
  definite v hv := h.associatedBilinForm_self_eq_zero.mp hv

/-- The inner product from `innerProductCore` is the associated metric `ω(v, J w)`. -/
@[simp]
lemma innerProductCore_inner (h : ω.Compatible J) (v w : V) :
    @inner ℝ V h.innerProductCore.toInner v w = ω v (J w) :=
  rfl

end Compatible

section InnerProductSpace

open scoped RealInnerProductSpace

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V}

/-- Identifying the associated metric with a real inner product makes the symplectic form
invariant under the almost complex structure. -/
lemma invariant_of_apply_apply_eq_inner
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) : ω.Invariant J := by
  rw [ω.invariant_iff J]
  intro v w
  calc
    ω (J v) (J w) = ⟪J v, w⟫ := hg _ _
    _ = ⟪w, J v⟫ := real_inner_comm _ _
    _ = ω w (J (J v)) := (hg _ _).symm
    _ = -ω w v := by simp
    _ = ω v w := ω.neg_eq _ _

/-- The almost complex structure preserves a norm when its squared norm is the diagonal
`ω(v, J v)`. Only equality on the diagonal is needed. -/
lemma norm_apply_eq_norm_of_apply_apply_self_eq_inner
    (hg : ∀ v, ω v (J v) = ⟪v, v⟫) (v : V) : ‖J v‖ = ‖v‖ := by
  have hself : ⟪J v, J v⟫ = ⟪v, v⟫ := by
    simpa only [associatedBilinForm_apply, hg] using
      ω.associatedBilinForm_apply_apply_self_eq J v
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hself]

/-- If the inner product of `V` is the metric `ω(·, J ·)` of a symplectic form and an almost
complex structure, then `ω` is bounded by the inner product norm: `|ω(v, w)| ≤ ‖v‖ ‖w‖`. -/
theorem abs_apply_le_norm_mul_norm (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (v w : V) :
    |ω v w| ≤ ‖v‖ * ‖w‖ := by
  -- `ω(v, w) = -⟪v, J w⟫`, and `J` is an isometry.
  have hω : ω v w = -⟪v, J w⟫ := by
    rw [← hg, J.apply_apply]
    simp
  have hJ := ω.norm_apply_eq_norm_of_apply_apply_self_eq_inner (fun v => hg v v) w
  rw [hω, abs_neg, ← hJ]
  exact abs_real_inner_le_norm v (J w)

/-- **Operators near `J` are tamed.** If the inner product of `V` is the metric `ω(·, J ·)`, an
operator `T` within `1 / 2` of `J` is tamed by `ω` with constant `1 / 2`, since
`ω(v, T v) = ‖v‖² + ω(v, (T - J) v)`. -/
theorem half_mul_norm_sq_le_apply (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) {T T₀ : V →L[ℝ] V}
    (hT₀ : ∀ v, T₀ v = J v) (hT : ‖T - T₀‖ ≤ 1 / 2) (v : V) :
    1 / 2 * ‖v‖ ^ 2 ≤ ω v (T v) := by
  have hsplit : ω v (T v) = ‖v‖ ^ 2 + ω v ((T - T₀) v) := by
    rw [sub_apply, hT₀, ← real_inner_self_eq_norm_sq, ← hg]
    simp [map_sub]
  have herr : |ω v ((T - T₀) v)| ≤ ‖v‖ * (1 / 2 * ‖v‖) :=
    (abs_apply_le_norm_mul_norm hg _ _).trans (mul_le_mul_of_nonneg_left
      (((T - T₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _)))
      (norm_nonneg _))
  rw [hsplit]
  nlinarith [neg_abs_le (ω v ((T - T₀) v))]

open Metric Topology in
/-- **Taming near a point where a field is `J`.** If the inner product of `V` is the metric
`ω(·, J ·)` and a field `J'` of operators, continuous at `p₁`, equals `J` there, then `ω` tames
`J'` with constant `1 / 2` on a closed ball about `p₁` inside any given neighbourhood of `p₁`. -/
theorem exists_pos_closedBall_subset_forall_half_mul_norm_sq_le_apply
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) {X : Type*} [PseudoMetricSpace X] {J' : X → V →L[ℝ] V}
    {p₁ : X} {S : Set X} (hS : S ∈ 𝓝 p₁) (hJ' : ContinuousAt J' p₁) (hJ'₁ : ∀ v, J' p₁ v = J v) :
    ∃ r > 0, closedBall p₁ r ⊆ S ∧ ∀ p ∈ closedBall p₁ r, ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ ω v (J' p v) := by
  obtain ⟨ε, hε, hεS⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem hS (tendsto_nhds.1 hJ' (1 / 2) (by norm_num)))
  have hball : closedBall p₁ (ε / 2) ⊆ ball p₁ ε := closedBall_subset_ball (half_lt_self hε)
  refine ⟨ε / 2, half_pos hε, fun p hp ↦ (hεS (hball hp)).1, fun p hp ↦
    half_mul_norm_sq_le_apply hg hJ'₁ ?_⟩
  have hd : ‖J' p - J' p₁‖ < 1 / 2 := by simpa [dist_eq_norm] using (hεS (hball hp)).2
  exact hd.le

/-- If the inner product of `V` is the metric `ω(·, J ·)`, then the continuous bilinear map of
`ω` has operator norm at most one. -/
theorem norm_toContinuousBilinearMap_le_one [T2Space V] [FiniteDimensional ℝ V]
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) : ‖ω.toBilinForm.toContinuousBilinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun v w ↦ by
    simpa [Real.norm_eq_abs] using abs_apply_le_norm_mul_norm hg v w

/-- If the inner product of `V` is the metric `ω(·, J ·)`, then pairing with `J v` is `ω(v, ·)`:
`⟪J v, w⟫ = ω(v, w)`. -/
theorem inner_apply_left_eq_of_apply_apply_eq_inner (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (v w : V) : ⟪J v, w⟫ = ω v w := by
  have h : ω w (-v) = -ω w v := map_neg (ω.toBilinForm w) v
  rw [real_inner_comm, ← hg, J.apply_apply, h, ω.neg_eq]

/-- If the inner product of `V` is the metric `ω(·, J ·)`, then `J` is skew-adjoint:
`⟪J v, w⟫ = -⟪v, J w⟫`. -/
theorem inner_apply_left_eq_neg_of_apply_apply_eq_inner (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (v w : V) : ⟪J v, w⟫ = -⟪v, J w⟫ := by
  rw [inner_apply_left_eq_of_apply_apply_eq_inner hg, real_inner_comm,
    inner_apply_left_eq_of_apply_apply_eq_inner hg, ω.neg_eq]

/-- If the inner product of a nonzero space `V` is a multiple of the metric `ω(·, J ·)`,
`ω(v, J w) = c ⟪v, w⟫`, then the multiple is nonzero: otherwise `ω` would vanish. -/
theorem ne_zero_of_apply_apply_eq_mul_inner [Nontrivial V] {c : ℝ}
    (hg : ∀ v w, ω v (J w) = c * ⟪v, w⟫) : c ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨y, hy⟩ := ω.exists_apply_eq_one hx
  have h := hg x (-J y)
  rw [map_neg, J.apply_apply, neg_neg, hy, zero_mul] at h
  exact one_ne_zero h

/-- If the inner product of `V` is a multiple of the metric `ω(·, J ·)`,
`ω(v, J w) = c ⟪v, w⟫`, then rescaling `J` by `c⁻¹` turns the metric into the inner product:
`ω(u, c⁻¹ J v) = ⟪u, v⟫`. -/
theorem apply_inv_smul_apply_eq_inner_of_apply_apply_eq_mul_inner {c : ℝ}
    (hg : ∀ v w, ω v (J w) = c * ⟪v, w⟫) (u v : V) : ω u (c⁻¹ • J v) = ⟪u, v⟫ := by
  cases subsingleton_or_nontrivial V
  · simp [Subsingleton.elim u 0]
  rw [← J.apply_smul, hg, real_inner_smul_right,
    mul_inv_cancel_left₀ (ne_zero_of_apply_apply_eq_mul_inner hg)]

/-- If the inner product of `V` is a multiple of the metric `ω(·, J ·)`,
`ω(v, J w) = c ⟪v, w⟫`, then `J` is an isometry: `⟪J v, J w⟫ = ⟪v, w⟫`. -/
theorem inner_apply_apply_eq_of_apply_apply_eq_mul_inner {c : ℝ}
    (hg : ∀ v w, ω v (J w) = c * ⟪v, w⟫) (v w : V) : ⟪J v, J w⟫ = ⟪v, w⟫ := by
  cases subsingleton_or_nontrivial V
  · simp [Subsingleton.elim v 0]
  refine mul_left_cancel₀ (ne_zero_of_apply_apply_eq_mul_inner hg) ?_
  rw [← hg, J.apply_apply, ω.apply_neg, ω.neg_eq, hg, real_inner_comm]

/-- If `ω(v, w) = ⟪J v, w⟫` for a map `J`, then `J` is skew-adjoint: `⟪J v, w⟫ = -⟪v, J w⟫`. -/
theorem inner_apply_left_eq_neg_of_apply_eq_inner {J : V → V} (hω : ∀ v w, ω v w = ⟪J v, w⟫)
    (v w : V) : ⟪J v, w⟫ = -⟪v, J w⟫ := by
  rw [← hω, ← ω.neg_eq, hω, real_inner_comm]

/-- If `ω(v, w) = ⟪J v, w⟫` for a continuous linear map `J` of a finite-dimensional space, then `J`
is invertible, since `ω` is nondegenerate. -/
theorem isInvertible_of_apply_eq_inner [T2Space V] [FiniteDimensional ℝ V] {J : V →L[ℝ] V}
    (hω : ∀ v w, ω v w = ⟪J v, w⟫) : J.IsInvertible :=
  (J.isInvertible_iff_injective_of_finrank_eq rfl).2 <| (injective_iff_map_eq_zero J).2
    fun v hv ↦ ω.separatingLeft v fun w ↦ by simp [hω, hv]

end InnerProductSpace

end SymplecticForm

namespace AlmostComplexStructure

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The **symplectic form** `ω(v, w) = ⟪J v, w⟫` associated to an orthogonal almost complex
structure `J` on a real inner product space. -/
noncomputable def symplecticForm {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) : SymplecticForm V :=
  have halt : ((innerₗ V).comp J.toLinearMap).IsAlt := fun v ↦ by
    rw [LinearMap.comp_apply, innerₗ_apply_apply, real_inner_comm]
    exact J.bilinForm_apply_apply_self_eq_zero (g := innerₗ V) ⟨fun x y ↦ real_inner_comm y x⟩ hJ v
  { toBilinForm := (innerₗ V).comp J.toLinearMap
    isAlt := halt
    nondegenerate := by
      refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft halt.isRefl).2 fun v hv ↦ ?_
      have h0 : ⟪J v, J v⟫ = 0 := by simpa [LinearMap.comp_apply] using hv (J v)
      rw [hJ, inner_self_eq_zero] at h0
      exact h0 }

@[simp]
theorem symplecticForm_apply {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v w : V) :
    J.symplecticForm hJ v w = ⟪J v, w⟫ :=
  (rfl)

/-- For an orthogonal almost complex structure `J`, the metric `ω(·, J ·)` associated with
`ω = ⟪J ·, ·⟫` and `J` is the inner product. -/
theorem symplecticForm_associatedBilinForm_apply {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v w : V) :
    (J.symplecticForm hJ).associatedBilinForm J v w = ⟪v, w⟫ := by
  simp [hJ]

/-- The symplectic form `ω = ⟪J ·, ·⟫` of an orthogonal almost complex structure `J` is compatible
with `J`. -/
theorem symplecticForm_compatible {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) : (J.symplecticForm hJ).Compatible J := by
  refine .of_tames ((SymplecticForm.invariant_iff _ _).2 fun v w ↦ ?_) fun v hv ↦ ?_
  · simp only [symplecticForm_apply, hJ]
  · rw [symplecticForm_apply, hJ]
    exact real_inner_self_pos.2 hv

/-- **Operators near an orthogonal complex structure are tamed.** An operator `T` within `1 / 2`
of an orthogonal complex structure `J` is tamed with constant `1 / 2` by the symplectic form
`⟪J ·, ·⟫`, whose metric `⟪J ·, J ·⟫` is the inner product. -/
theorem half_mul_norm_sq_le_symplecticForm_apply {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) {T T₀ : V →L[ℝ] V} (hT₀ : ∀ v, T₀ v = J v)
    (hT : ‖T - T₀‖ ≤ 1 / 2) (v : V) :
    1 / 2 * ‖v‖ ^ 2 ≤ J.symplecticForm hJ v (T v) :=
  SymplecticForm.half_mul_norm_sq_le_apply (fun v w ↦ by rw [symplecticForm_apply, hJ]) hT₀ hT v

end AlmostComplexStructure

end TauCeti
