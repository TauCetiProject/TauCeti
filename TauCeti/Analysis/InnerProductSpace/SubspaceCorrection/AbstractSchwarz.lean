/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Coercive
public import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# The abstract Schwarz theory

Let `V` be a real Hilbert space, whose inner product plays the role of the energy form `a`, and
let `Rt i : Vi i →L[ℝ] V` be a finite family of extension maps from local Hilbert spaces `Vi i`,
whose inner products play the role of the local forms. The operator
`TauCeti.schwarzOp Rt i = Rt i ∘ (Rt i)†` is the projection-like operator of the `i`-th space, and
the additive Schwarz operator is the sum `∑ i, schwarzOp Rt i`. This file bounds its quadratic
form and spectrum under the three assumptions of the abstract theory of Toselli and Widlund.

The lower bound and the minimal-energy characterisation of the inverse hold for any finite index
type. In the upper bound the family is indexed by `Fin (N + 1)`: index `0` is the coarse space,
which is exempt from the strengthened Cauchy–Schwarz inequalities.

## Main definitions

* `TauCeti.schwarzOp`: the operator `Rt i ∘ (Rt i)†`.
* `TauCeti.IsStableDecomposition`: every `u` is `∑ i, Rt i (w i)` with
  `∑ i, ‖w i‖² ≤ C₀² ‖u‖²`.
* `TauCeti.IsStrengthenedCauchySchwarz`: the strengthened Cauchy–Schwarz inequalities among the
  spaces `1, …, N`, with a matrix `ε` of entries in `[0, 1]`.
* `TauCeti.IsLocallyStable`: `‖Rt i u‖² ≤ ω ‖u‖²` on the range of `(Rt i)†`, with `ω > 0`.

## Main results

* `TauCeti.inner_sum_apply_sq_le`: the Cauchy–Schwarz inequality
  `⟪z, ∑ i, Rt i (w i)⟫² ≤ (∑ i, ‖w i‖²) ⟪(∑ i, schwarzOp Rt i) z, z⟫`.
* `TauCeti.isLeast_inner_ringInverse_sum_schwarzOp`: when the additive operator `P` is
  invertible, `⟪P⁻¹ u, u⟫` is the least value of `∑ i, ‖w i‖²` over the decompositions
  `u = ∑ i, Rt i (w i)`.
* `TauCeti.norm_sq_le_mul_inner_sum_schwarzOp`: a splitting `u = ∑ i, Rt i (w i)` of one vector with
  `∑ i, ‖w i‖² ≤ K ‖u‖²` gives `‖u‖² ≤ K ⟪P u, u⟫`.
* `TauCeti.IsStableDecomposition.inv_mul_norm_sq_le`: under a stable decomposition,
  `(C₀²)⁻¹ ‖u‖² ≤ ⟪P u, u⟫`.
* `TauCeti.norm_schwarzOp_le` and `TauCeti.norm_sum_schwarzOp_le`: `‖schwarzOp Rt i‖ ≤ ω`, and
  `‖∑ i, schwarzOp Rt i‖ ≤ ω ‖ε‖` for a family satisfying the strengthened inequalities.
* `TauCeti.IsLocallyStable.norm_schwarzOp_apply_sq_le`,
  `TauCeti.IsLocallyStable.norm_schwarzOp_apply_le` and
  `TauCeti.IsLocallyStable.mul_inner_schwarzOp_apply_le`: one correction under local stability,
  `‖Pᵢ x‖² ≤ ω ⟪Pᵢ x, x⟫`, `‖Pᵢ x‖ ≤ √ω ‖(Rt i)† x‖` and `(2 - ω) ⟪Pᵢ x, x⟫ ≤ ‖x‖² - ‖x - Pᵢ x‖²`.
* `TauCeti.IsStrengthenedCauchySchwarz.apply_self_eq_one_or_eq_zero`,
  `TauCeti.IsStrengthenedCauchySchwarz.inner_adjoint_le` and
  `TauCeti.IsStrengthenedCauchySchwarz.norm_schwarzOp_apply_sq_le`: `ε k k = 1` unless the
  extension map of the local space `k + 1` is zero, which bounds the local inner products and
  `‖Pᵢ x‖²`.
* `TauCeti.IsStrengthenedCauchySchwarz.norm_sum_schwarzOp_succ_apply_sq_le`:
  `‖∑ k, P (k + 1) u‖² ≤ ‖ε‖² ω ∑ k, ‖(Rt (k + 1))† u‖²`.
* `TauCeti.schwarz_upper`: `⟪P u, u⟫ ≤ ω (‖ε‖ + 1) ‖u‖²`.
* `TauCeti.spectrum_schwarz_subset`: the spectrum of `P` lies in `[(C₀²)⁻¹, ω (‖ε‖ + 1)]`.

The norm `‖ε‖` is the Euclidean operator norm of the scope `Matrix.Norms.L2Operator`, which for a
symmetric `ε` is its spectral radius. The bound `‖ε‖ ≤ N` for a symmetric matrix with entries in
`[0, 1]` and at most `N` nonzero entries in each row is
`Matrix.IsHermitian.l2_opNorm_le_of_card_row_support_le`.

## References

* A. Toselli, O. Widlund, *Domain Decomposition Methods — Algorithms and Theory*, Springer Series
  in Computational Mathematics 34, Springer, 2005: Assumptions 2.2–2.4 (p. 40), Lemma 2.5
  (p. 41), Lemma 2.6 (p. 42), Theorem 2.7 (p. 43) and Lemma 2.10 (p. 47).

## Provenance

Adapted from `NASC/Multilevel/SchwarzAndMultigrid.lean` in B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>). The finite-dimensional statements there are proved
here for Hilbert spaces, with the invertibility of the additive operator obtained from its
coercivity.
-/

public section

open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {ι : Type*} {Vi : ι → Type*} [∀ i, NormedAddCommGroup (Vi i)]
  [∀ i, InnerProductSpace ℝ (Vi i)] [∀ i, CompleteSpace (Vi i)]

/-- The Schwarz projection-like operator `Pᵢ = Rt i ∘ (Rt i)†` of the `i`-th local space, for
extension maps `Rt i : Vi i →L[ℝ] V` (Toselli–Widlund, §2.2). -/
noncomputable def schwarzOp (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) : V →L[ℝ] V :=
  Rt i ∘L adjoint (Rt i)

/-- The operator `schwarzOp Rt i` is `Rt i ∘ (Rt i)†`. -/
theorem schwarzOp_def (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) :
    schwarzOp Rt i = Rt i ∘L adjoint (Rt i) :=
  (rfl)

/-- For subspace inclusions, the Schwarz operator is the orthogonal projection. -/
@[simp]
theorem schwarzOp_subtypeL (W : ι → Submodule ℝ V) [∀ i, CompleteSpace (W i)] (i : ι) :
    schwarzOp (fun j ↦ (W j).subtypeL) i = (W i).starProjection := by
  rw [schwarzOp_def, Submodule.adjoint_subtypeL]
  rfl

/-- The value of `schwarzOp Rt i` at `u` is `Rt i ((Rt i)† u)`. -/
@[simp]
theorem schwarzOp_apply (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) (u : V) :
    schwarzOp Rt i u = Rt i (adjoint (Rt i) u) :=
  (rfl)

/-- The operator `schwarzOp Rt i` is self-adjoint. -/
theorem isSelfAdjoint_schwarzOp (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) :
    IsSelfAdjoint (schwarzOp Rt i) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', schwarzOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- The bilinear form of `schwarzOp Rt i` is the local inner product of the adjoint images:
`⟪Pᵢ u, v⟫ = ⟪(Rt i)† u, (Rt i)† v⟫`. -/
theorem inner_schwarzOp_apply (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) (u v : V) :
    ⟪schwarzOp Rt i u, v⟫_ℝ = ⟪adjoint (Rt i) u, adjoint (Rt i) v⟫_ℝ := by
  rw [schwarzOp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- The quadratic form of `schwarzOp Rt i` is `‖(Rt i)† u‖²`. -/
theorem inner_schwarzOp_apply_self (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) (u : V) :
    ⟪schwarzOp Rt i u, u⟫_ℝ = ‖adjoint (Rt i) u‖ ^ 2 := by
  rw [inner_schwarzOp_apply, real_inner_self_eq_norm_sq]

/-- If `‖Rt i u‖² ≤ ω ‖u‖²` on the range of `(Rt i)†`, with `ω ≥ 0`, then
`‖schwarzOp Rt i‖ ≤ ω`. -/
theorem norm_schwarzOp_le {Rt : ∀ i, Vi i →L[ℝ] V} {i : ι} {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ∀ u ∈ Set.range (adjoint (Rt i)), ‖Rt i u‖ ^ 2 ≤ ω * ‖u‖ ^ 2) :
    ‖schwarzOp Rt i‖ ≤ ω := by
  apply ContinuousLinearMap.norm_le_of_norm_sq_le_mul_re_inner _ hω0
  intro u
  rw [RCLike.re_to_real, inner_schwarzOp_apply_self]
  exact hω _ ⟨u, rfl⟩

section Fintype

variable [Fintype ι]

/-- The bilinear form of the additive Schwarz operator:
`⟪(∑ i, Pᵢ) u, v⟫ = ∑ i, ⟪(Rt i)† u, (Rt i)† v⟫`. -/
theorem inner_sum_schwarzOp_apply (Rt : ∀ i, Vi i →L[ℝ] V) (u v : V) :
    ⟪(∑ i, schwarzOp Rt i) u, v⟫_ℝ = ∑ i, ⟪adjoint (Rt i) u, adjoint (Rt i) v⟫_ℝ := by
  simp only [sum_apply, sum_inner, inner_schwarzOp_apply]

/-- The quadratic form of the additive Schwarz operator is `∑ i, ‖(Rt i)† u‖²`. -/
theorem inner_sum_schwarzOp_apply_self (Rt : ∀ i, Vi i →L[ℝ] V) (u : V) :
    ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ = ∑ i, ‖adjoint (Rt i) u‖ ^ 2 := by
  simp only [inner_sum_schwarzOp_apply, real_inner_self_eq_norm_sq]

/-- The quadratic form of the additive Schwarz operator is nonnegative. -/
theorem inner_sum_schwarzOp_apply_self_nonneg (Rt : ∀ i, Vi i →L[ℝ] V) (u : V) :
    0 ≤ ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ := by
  rw [inner_sum_schwarzOp_apply_self]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- **The Cauchy–Schwarz inequality of the additive Schwarz operator** `P = ∑ i, Pᵢ`:
`⟪z, ∑ i, Rt i (w i)⟫² ≤ (∑ i, ‖w i‖²) ⟪P z, z⟫`. -/
theorem inner_sum_apply_sq_le (Rt : ∀ i, Vi i →L[ℝ] V) (z : V) (w : ∀ i, Vi i) :
    ⟪z, ∑ i, Rt i (w i)⟫_ℝ ^ 2 ≤ (∑ i, ‖w i‖ ^ 2) * ⟪(∑ i, schwarzOp Rt i) z, z⟫_ℝ := by
  have h : ⟪z, ∑ i, Rt i (w i)⟫_ℝ = ∑ i, ⟪adjoint (Rt i) z, w i⟫_ℝ := by
    simp only [inner_sum, ContinuousLinearMap.adjoint_inner_left]
  have habs : |∑ i, ⟪adjoint (Rt i) z, w i⟫_ℝ| ≤ ∑ i, ‖adjoint (Rt i) z‖ * ‖w i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)
  rw [h, inner_sum_schwarzOp_apply_self, mul_comm]
  calc (∑ i, ⟪adjoint (Rt i) z, w i⟫_ℝ) ^ 2 = |∑ i, ⟪adjoint (Rt i) z, w i⟫_ℝ| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (∑ i, ‖adjoint (Rt i) z‖ * ‖w i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- **The inverse of the additive Schwarz operator as a minimal energy** (Toselli–Widlund,
Lemma 2.5, (2.12)). When `P = ∑ i, Pᵢ` is invertible, `⟪P⁻¹ u, u⟫` is the least value of
`∑ i, ‖w i‖²` over the decompositions `u = ∑ i, Rt i (w i)`; it is attained at
`w i = (Rt i)† (P⁻¹ u)`. -/
theorem isLeast_inner_ringInverse_sum_schwarzOp {Rt : ∀ i, Vi i →L[ℝ] V}
    (hP : IsUnit (∑ i, schwarzOp Rt i)) (u : V) :
    IsLeast {t : ℝ | ∃ w : ∀ i, Vi i, u = ∑ i, Rt i (w i) ∧ t = ∑ i, ‖w i‖ ^ 2}
      ⟪Ring.inverse (∑ i, schwarzOp Rt i) u, u⟫_ℝ := by
  have hPz := ContinuousLinearMap.apply_ringInverse_apply hP u
  generalize Ring.inverse (∑ i, schwarzOp Rt i) u = z at hPz ⊢
  have hq : ⟪z, u⟫_ℝ = ∑ i, ‖adjoint (Rt i) z‖ ^ 2 := by
    rw [← inner_sum_schwarzOp_apply_self, hPz, real_inner_comm]
  refine ⟨⟨fun i ↦ adjoint (Rt i) z, hPz.symm.trans ?_, hq⟩, ?_⟩
  · simp only [sum_apply, schwarzOp_apply]
  · rintro t ⟨w, hu, rfl⟩
    have key := inner_sum_apply_sq_le Rt z w
    rw [← hu, hPz, real_inner_comm z u] at key
    have hq0 : 0 ≤ ⟪z, u⟫_ℝ := hq ▸ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rcases hq0.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    · exact le_of_mul_le_mul_right ((sq _).ge.trans key) hpos

/-- **Stable decomposition** (Toselli–Widlund, Assumption 2.2): every `u` has a decomposition
`u = ∑ i, Rt i (w i)` with `∑ i, ‖w i‖² ≤ C₀² ‖u‖²`. -/
def IsStableDecomposition (Rt : ∀ i, Vi i →L[ℝ] V) (C₀ : ℝ) : Prop :=
  ∀ u : V, ∃ w : ∀ i, Vi i, u = ∑ i, Rt i (w i) ∧ ∑ i, ‖w i‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2

omit [CompleteSpace V] [∀ i, CompleteSpace (Vi i)] in
/-- The defining property of a stable decomposition. -/
theorem isStableDecomposition_iff {Rt : ∀ i, Vi i →L[ℝ] V} {C₀ : ℝ} :
    IsStableDecomposition Rt C₀ ↔
      ∀ u : V, ∃ w : ∀ i, Vi i, u = ∑ i, Rt i (w i) ∧ ∑ i, ‖w i‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2 :=
  Iff.rfl

/-- **The lower bound from one stable splitting.** If `u = ∑ i, Rt i (w i)` with
`∑ i, ‖w i‖² ≤ K ‖u‖²`, then `‖u‖² ≤ K ⟪P u, u⟫` for the additive Schwarz operator `P = ∑ i, Pᵢ`.
Only the vector `u` is split, so the ranges of the `Rt i` need not span the space. -/
theorem norm_sq_le_mul_inner_sum_schwarzOp {Rt : ∀ i, Vi i →L[ℝ] V} {K : ℝ} {u : V}
    {w : ∀ i, Vi i} (hu : u = ∑ i, Rt i (w i)) (hw : ∑ i, ‖w i‖ ^ 2 ≤ K * ‖u‖ ^ 2) :
    ‖u‖ ^ 2 ≤ K * ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ := by
  have hP := inner_sum_schwarzOp_apply_self_nonneg Rt u
  have key := inner_sum_apply_sq_le Rt u w
  rw [← hu, real_inner_self_eq_norm_sq] at key
  rcases (sq_nonneg ‖u‖).eq_or_lt with h0 | hpos
  · have : u = 0 := by simpa using h0.symm
    simp [this]
  · refine le_of_mul_le_mul_left ?_ hpos
    linarith [mul_le_mul_of_nonneg_right hw hP]

/-- Under a stable decomposition with constant `C₀`, `‖u‖² ≤ C₀² ⟪P u, u⟫` for the additive
Schwarz operator `P = ∑ i, Pᵢ`. -/
theorem IsStableDecomposition.norm_sq_le {Rt : ∀ i, Vi i →L[ℝ] V} {C₀ : ℝ}
    (h : IsStableDecomposition Rt C₀) (u : V) :
    ‖u‖ ^ 2 ≤ C₀ ^ 2 * ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ :=
  have ⟨_, hu, hw⟩ := h u
  norm_sq_le_mul_inner_sum_schwarzOp hu hw

/-- **The lower bound of the additive Schwarz operator** (Toselli–Widlund, Lemma 2.5, (2.13)):
under a stable decomposition with constant `C₀`, `(C₀²)⁻¹ ‖u‖² ≤ ⟪P u, u⟫`. -/
theorem IsStableDecomposition.inv_mul_norm_sq_le {Rt : ∀ i, Vi i →L[ℝ] V} {C₀ : ℝ}
    (h : IsStableDecomposition Rt C₀) (u : V) :
    (C₀ ^ 2)⁻¹ * ‖u‖ ^ 2 ≤ ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ := by
  rcases eq_or_ne C₀ 0 with rfl | hC
  · rw [zero_pow two_ne_zero, inv_zero, zero_mul]
    exact inner_sum_schwarzOp_apply_self_nonneg Rt u
  · exact (inv_mul_le_iff₀ (by positivity)).2 (h.norm_sq_le u)

/-- Under a stable decomposition the additive Schwarz operator is invertible. For `C₀ = 0` the
space `V` is trivial. -/
theorem IsStableDecomposition.isUnit_sum_schwarzOp {Rt : ∀ i, Vi i →L[ℝ] V} {C₀ : ℝ}
    (h : IsStableDecomposition Rt C₀) : IsUnit (∑ i, schwarzOp Rt i) := by
  rcases eq_or_ne C₀ 0 with rfl | hC
  · refine ContinuousLinearMap.isUnit_of_coercive _ one_pos fun z ↦ ?_
    have hz := h.norm_sq_le z
    rw [zero_pow two_ne_zero, zero_mul] at hz
    rw [RCLike.re_to_real, one_mul]
    exact hz.trans (inner_sum_schwarzOp_apply_self_nonneg Rt z)
  · exact ContinuousLinearMap.isUnit_of_coercive _ (inv_pos.2 (by positivity)) fun z ↦
      (h.inv_mul_norm_sq_le z).trans_eq (RCLike.re_to_real).symm

/-- **Local stability** (Toselli–Widlund, Assumption 2.4): `ω > 0` and `‖Rt i u‖² ≤ ω ‖u‖²` for
`u` in the range of `(Rt i)†`. -/
def IsLocallyStable (Rt : ∀ i, Vi i →L[ℝ] V) (ω : ℝ) : Prop :=
  0 < ω ∧ ∀ i, ∀ u ∈ Set.range (adjoint (Rt i)), ‖Rt i u‖ ^ 2 ≤ ω * ‖u‖ ^ 2

omit [Fintype ι] in
/-- The defining property of local stability. -/
theorem isLocallyStable_iff {Rt : ∀ i, Vi i →L[ℝ] V} {ω : ℝ} :
    IsLocallyStable Rt ω ↔
      0 < ω ∧ ∀ i, ∀ u ∈ Set.range (adjoint (Rt i)), ‖Rt i u‖ ^ 2 ≤ ω * ‖u‖ ^ 2 :=
  Iff.rfl

omit [Fintype ι] in
/-- Under local stability with constant `ω`, each `schwarzOp Rt i` has norm at most `ω`
(Toselli–Widlund, Lemma 2.6). -/
theorem IsLocallyStable.norm_schwarzOp_le {Rt : ∀ i, Vi i →L[ℝ] V} {ω : ℝ}
    (h : IsLocallyStable Rt ω) (i : ι) : ‖schwarzOp Rt i‖ ≤ ω :=
  TauCeti.norm_schwarzOp_le h.1.le (h.2 i)

omit [Fintype ι] in
/-- Under local stability with constant `ω`, `‖Pᵢ x‖² ≤ ω ⟪Pᵢ x, x⟫`. -/
theorem IsLocallyStable.norm_schwarzOp_apply_sq_le {Rt : ∀ i, Vi i →L[ℝ] V} {ω : ℝ}
    (h : IsLocallyStable Rt ω) (i : ι) (x : V) :
    ‖schwarzOp Rt i x‖ ^ 2 ≤ ω * ⟪schwarzOp Rt i x, x⟫_ℝ := by
  rw [inner_schwarzOp_apply_self, schwarzOp_apply]
  exact (isLocallyStable_iff.1 h).2 i _ ⟨x, rfl⟩

omit [Fintype ι] in
/-- Under local stability with constant `ω`, `‖Pᵢ x‖ ≤ √ω ‖(Rt i)† x‖`. -/
theorem IsLocallyStable.norm_schwarzOp_apply_le {Rt : ∀ i, Vi i →L[ℝ] V} {ω : ℝ}
    (h : IsLocallyStable Rt ω) (i : ι) (x : V) :
    ‖schwarzOp Rt i x‖ ≤ √ω * ‖adjoint (Rt i) x‖ := by
  have hx := h.norm_schwarzOp_apply_sq_le i x
  rw [inner_schwarzOp_apply_self] at hx
  rw [← Real.sqrt_sq (norm_nonneg (schwarzOp Rt i x)), ← Real.sqrt_sq (norm_nonneg (adjoint _ x)),
    ← Real.sqrt_mul (isLocallyStable_iff.1 h).1.le]
  exact Real.sqrt_le_sqrt hx

omit [Fintype ι] in
/-- **The energy decrease of one correction**: under local stability with constant `ω`,
`(2 - ω) ⟪Pᵢ x, x⟫ ≤ ‖x‖² - ‖x - Pᵢ x‖²`. -/
theorem IsLocallyStable.mul_inner_schwarzOp_apply_le {Rt : ∀ i, Vi i →L[ℝ] V} {ω : ℝ}
    (h : IsLocallyStable Rt ω) (i : ι) (x : V) :
    (2 - ω) * ⟪schwarzOp Rt i x, x⟫_ℝ ≤ ‖x‖ ^ 2 - ‖x - schwarzOp Rt i x‖ ^ 2 := by
  have hx := h.norm_schwarzOp_apply_sq_le i x
  have hc := real_inner_comm x (schwarzOp Rt i x)
  rw [norm_sub_sq_real]
  linarith

open scoped Matrix.Norms.L2Operator

/-- If the ranges of the extension maps satisfy the strengthened Cauchy–Schwarz inequalities
`⟪Rt i u, Rt j v⟫ ≤ ε i j ‖Rt i u‖ ‖Rt j v‖` and `‖Rt i u‖² ≤ ω ‖u‖²` on the range of
`(Rt i)†`, with `ω ≥ 0`, then `‖∑ i, schwarzOp Rt i‖ ≤ ω ‖ε‖` for the Euclidean operator norm
of `ε`. -/
theorem norm_sum_schwarzOp_le [DecidableEq ι] {Rt : ∀ i, Vi i →L[ℝ] V} {ε : Matrix ι ι ℝ}
    {ω : ℝ} (hω0 : 0 ≤ ω)
    (hε : ∀ i j (u : Vi i) (v : Vi j), ⟪Rt i u, Rt j v⟫_ℝ ≤ ε i j * ‖Rt i u‖ * ‖Rt j v‖)
    (hω : ∀ i, ∀ u ∈ Set.range (adjoint (Rt i)), ‖Rt i u‖ ^ 2 ≤ ω * ‖u‖ ^ 2) :
    ‖∑ i, schwarzOp Rt i‖ ≤ ω * ‖ε‖ := by
  apply ContinuousLinearMap.norm_le_of_norm_sq_le_mul_re_inner _
    (mul_nonneg hω0 (norm_nonneg ε))
  intro u
  calc ‖(∑ i, schwarzOp Rt i) u‖ ^ 2 = ‖∑ i, schwarzOp Rt i u‖ ^ 2 := by
        rw [sum_apply]
    _ ≤ ‖ε‖ * ∑ i, ‖schwarzOp Rt i u‖ ^ 2 :=
        ε.norm_sum_sq_le_l2_opNorm_mul_of_inner_le _ fun i j ↦ hε i j _ _
    _ ≤ ‖ε‖ * ∑ i, ω * ‖adjoint (Rt i) u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hω i _ ⟨u, rfl⟩)
          (norm_nonneg ε)
    _ = ω * ‖ε‖ * RCLike.re ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ := by
        rw [RCLike.re_to_real, inner_sum_schwarzOp_apply_self, ← Finset.mul_sum]
        ring

end Fintype

section Coarse

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {Vi : Fin (N + 1) → Type*} [∀ i, NormedAddCommGroup (Vi i)]
  [∀ i, InnerProductSpace ℝ (Vi i)] [∀ i, CompleteSpace (Vi i)]

/-- **Strengthened Cauchy–Schwarz inequalities** among the local spaces `1, …, N`
(Toselli–Widlund, Assumption 2.3), with `0 ≤ ε i j ≤ 1`. The coarse space of index `0` is
exempt. -/
def IsStrengthenedCauchySchwarz (Rt : ∀ i, Vi i →L[ℝ] V) (ε : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i j, 0 ≤ ε i j ∧ ε i j ≤ 1) ∧
    ∀ i j (u : Vi i.succ) (v : Vi j.succ),
      |⟪Rt i.succ u, Rt j.succ v⟫_ℝ| ≤ ε i j * ‖Rt i.succ u‖ * ‖Rt j.succ v‖

omit [CompleteSpace V] [∀ i, CompleteSpace (Vi i)] in
/-- The defining property of the strengthened Cauchy–Schwarz inequalities. -/
theorem isStrengthenedCauchySchwarz_iff {Rt : ∀ i, Vi i →L[ℝ] V}
    {ε : Matrix (Fin N) (Fin N) ℝ} :
    IsStrengthenedCauchySchwarz Rt ε ↔ (∀ i j, 0 ≤ ε i j ∧ ε i j ≤ 1) ∧
      ∀ i j (u : Vi i.succ) (v : Vi j.succ),
        |⟪Rt i.succ u, Rt j.succ v⟫_ℝ| ≤ ε i j * ‖Rt i.succ u‖ * ‖Rt j.succ v‖ :=
  Iff.rfl

/-- **The upper bound** (Toselli–Widlund, Lemma 2.6). Under the strengthened Cauchy–Schwarz
inequalities and local stability, the additive Schwarz operator
`P = ∑ i, Pᵢ` satisfies `⟪P u, u⟫ ≤ ω (‖ε‖ + 1) ‖u‖²`. -/
theorem schwarz_upper {Rt : ∀ i, Vi i →L[ℝ] V} {ε : Matrix (Fin N) (Fin N) ℝ} {ω : ℝ}
    (hε : IsStrengthenedCauchySchwarz Rt ε) (hω : IsLocallyStable Rt ω) :
    ∀ u : V, ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ ≤ ω * (‖ε‖ + 1) * ‖u‖ ^ 2 := by
  intro u
  have hS : ‖∑ i : Fin N, schwarzOp Rt i.succ‖ ≤ ω * ‖ε‖ :=
    norm_sum_schwarzOp_le (Rt := fun i : Fin N ↦ Rt i.succ) hω.1.le
      (fun i j u v ↦ (le_abs_self _).trans (hε.2 i j u v)) fun i ↦ hω.2 i.succ
  have h0 := (le_abs_self _).trans ((schwarzOp Rt 0).abs_re_inner_map_self_le_opNorm u)
  have h1 := (le_abs_self _).trans
    ((∑ i : Fin N, schwarzOp Rt i.succ).abs_re_inner_map_self_le_opNorm u)
  rw [RCLike.re_to_real] at h0 h1
  rw [Fin.sum_univ_succ, add_apply, inner_add_left]
  nlinarith [mul_le_mul_of_nonneg_right (hω.norm_schwarzOp_le 0) (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_right hS (sq_nonneg ‖u‖)]

/-- **The condition number bound** (Toselli–Widlund, Theorem 2.7). Under a stable decomposition,
the strengthened Cauchy–Schwarz inequalities and local stability, the spectrum of the additive
Schwarz operator lies in `[(C₀²)⁻¹, ω (‖ε‖ + 1)]`. -/
theorem spectrum_schwarz_subset {Rt : ∀ i, Vi i →L[ℝ] V} {C₀ ω : ℝ}
    {ε : Matrix (Fin N) (Fin N) ℝ} (h₀ : IsStableDecomposition Rt C₀)
    (hε : IsStrengthenedCauchySchwarz Rt ε) (hω : IsLocallyStable Rt ω) :
    spectrum ℝ (∑ i, schwarzOp Rt i) ⊆ Set.Icc ((C₀ ^ 2)⁻¹) (ω * (‖ε‖ + 1)) := fun _ hc ↦
  by simpa only [Set.mem_Icc, Set.mem_ofPred_eq, RCLike.re_to_real] using
    And.intro (ContinuousLinearMap.spectrum_subset_le_re_of_le_re_inner _
      (fun u ↦ by simpa only [RCLike.re_to_real] using h₀.inv_mul_norm_sq_le u) hc)
      (ContinuousLinearMap.spectrum_subset_re_le_of_re_inner_le _
        (fun u ↦ by simpa only [RCLike.re_to_real] using schwarz_upper hε hω u) hc)

omit [CompleteSpace V] [∀ i, CompleteSpace (Vi i)] in
/-- Under the strengthened Cauchy–Schwarz inequalities, each diagonal entry `ε k k` is `1`
unless the extension map of the local space of index `k + 1` is zero. -/
theorem IsStrengthenedCauchySchwarz.apply_self_eq_one_or_eq_zero {Rt : ∀ i, Vi i →L[ℝ] V}
    {ε : Matrix (Fin N) (Fin N) ℝ} (hε : IsStrengthenedCauchySchwarz Rt ε) (k : Fin N) :
    ε k k = 1 ∨ Rt k.succ = 0 := by
  obtain ⟨h01, hcs⟩ := isStrengthenedCauchySchwarz_iff.1 hε
  refine or_iff_not_imp_left.2 fun hk ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have hlt : ε k k < 1 := lt_of_le_of_ne (h01 k k).2 hk
  have h := hcs k k v v
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), mul_assoc, ← sq] at h
  have h0 : ‖Rt k.succ v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Rt k.succ v‖]
  simpa using h0

/-- Under the strengthened Cauchy–Schwarz inequalities, the local inner product on the local
space of index `k + 1` satisfies `⟪(Rt i)† x, (Rt i)† y⟫ ≤ ε k k ‖(Rt i)† x‖ ‖(Rt i)† y‖`,
`i = k + 1`. -/
theorem IsStrengthenedCauchySchwarz.inner_adjoint_le {Rt : ∀ i, Vi i →L[ℝ] V}
    {ε : Matrix (Fin N) (Fin N) ℝ} (hε : IsStrengthenedCauchySchwarz Rt ε) (k : Fin N) (x y : V) :
    ⟪adjoint (Rt k.succ) x, adjoint (Rt k.succ) y⟫_ℝ ≤
      ε k k * ‖adjoint (Rt k.succ) x‖ * ‖adjoint (Rt k.succ) y‖ := by
  rcases hε.apply_self_eq_one_or_eq_zero k with h | h
  · rw [h, one_mul]
    exact real_inner_le_norm _ _
  · simp [h]

/-- Under the strengthened Cauchy–Schwarz inequalities and local stability with constant `ω`,
the Schwarz operator of the local space of index `i = k + 1` satisfies
`‖Pᵢ x‖² ≤ ‖ε‖ ω ‖(Rt i)† x‖²`. -/
theorem IsStrengthenedCauchySchwarz.norm_schwarzOp_apply_sq_le {Rt : ∀ i, Vi i →L[ℝ] V}
    {ε : Matrix (Fin N) (Fin N) ℝ} {ω : ℝ} (hε : IsStrengthenedCauchySchwarz Rt ε)
    (hω : IsLocallyStable Rt ω) (k : Fin N) (x : V) :
    ‖schwarzOp Rt k.succ x‖ ^ 2 ≤ ‖ε‖ * (ω * ‖adjoint (Rt k.succ) x‖ ^ 2) := by
  rcases hε.apply_self_eq_one_or_eq_zero k with h | h
  · have h1 : 1 ≤ ‖ε‖ := by simpa [h] using ε.norm_apply_le_l2_opNorm k k
    have h2 := hω.norm_schwarzOp_apply_sq_le k.succ x
    rw [inner_schwarzOp_apply_self] at h2
    exact h2.trans (le_mul_of_one_le_left
      (mul_nonneg (isLocallyStable_iff.1 hω).1.le (sq_nonneg _)) h1)
  · simp [h]

/-- Under the strengthened Cauchy–Schwarz inequalities and local stability with constant `ω`,
the local Schwarz operators satisfy `‖∑ k, P (k + 1) u‖² ≤ ‖ε‖² ω ∑ k, ‖(Rt (k + 1))† u‖²`. -/
theorem IsStrengthenedCauchySchwarz.norm_sum_schwarzOp_succ_apply_sq_le
    {Rt : ∀ i, Vi i →L[ℝ] V} {ε : Matrix (Fin N) (Fin N) ℝ} {ω : ℝ}
    (hε : IsStrengthenedCauchySchwarz Rt ε) (hω : IsLocallyStable Rt ω) (u : V) :
    ‖∑ k : Fin N, schwarzOp Rt k.succ u‖ ^ 2 ≤
      ‖ε‖ ^ 2 * (ω * ∑ k : Fin N, ‖adjoint (Rt k.succ) u‖ ^ 2) := by
  obtain ⟨-, hcs⟩ := isStrengthenedCauchySchwarz_iff.1 hε
  have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hε.norm_schwarzOp_apply_sq_le hω k u
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  calc _ ≤ ‖ε‖ * ∑ k : Fin N, ‖schwarzOp Rt k.succ u‖ ^ 2 :=
        ε.norm_sum_sq_le_l2_opNorm_mul_of_inner_le _ fun k m ↦ by
          simpa only [schwarzOp_apply] using (le_abs_self _).trans
            (hcs k m (adjoint (Rt k.succ) u) (adjoint (Rt m.succ) u))
    _ ≤ ‖ε‖ * (‖ε‖ * (ω * ∑ k : Fin N, ‖adjoint (Rt k.succ) u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg ε)
    _ = _ := by ring

end Coarse

end TauCeti
