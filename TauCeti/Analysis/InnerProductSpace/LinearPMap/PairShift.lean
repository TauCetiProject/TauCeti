/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Opus 5, Adam Bornemann
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# The pair shift and a self-adjointness criterion

Over `ℂ` the classical self-adjointness criterion of von Neumann asks that the deficiency operators
`B ± i μ` of a symmetric operator be surjective. To treat real and complex scalars uniformly we use
their real form instead. For a partial linear map `B` and `μ : ℝ`, the *pair shift* is

`B.pairShift μ (x, y) = (μ • x - B y, B x + μ • y)`,

which is the operator `μ + i B` on the complexification `E ⊕ i E` written in real coordinates,
so it makes sense over every `RCLike` field. For symmetric `B` it satisfies

`‖μ • x - B y‖² + ‖B x + μ • y‖² = μ² (‖x‖² + ‖y‖²) + ‖B x‖² + ‖B y‖²`,

and for `μ ≠ 0` it characterizes self-adjointness: a symmetric `B` is self-adjoint exactly when
`B.pairShift μ` is surjective (`LinearPMap.IsFormalAdjoint.isSelfAdjoint_iff_surjective_pairShift`).
Surjectivity of the pair shift of a self-adjoint `A` comes from the orthogonal decomposition of the
`L²` product along the closed graph of `A`.

## Main declarations

* `LinearPMap.pairShift`: the pair shift `(x, y) ↦ (μ • x - B y, B x + μ • y)`.
* `LinearPMap.IsFormalAdjoint.norm_smul_sub_sq_add_norm_add_smul_sq`: its norm identity.
* `LinearPMap.IsFormalAdjoint.re_inner_pairShift`: its real-part identity
  `re (⟪x, (B.pairShift μ (x, y)).1⟫ + ⟪y, (B.pairShift μ (x, y)).2⟫) = μ (‖x‖² + ‖y‖²)`.
* `LinearPMap.IsFormalAdjoint.dense_domain_of_surjective_pairShift`: a symmetric map with a
  surjective pair shift is densely defined.
* `LinearPMap.IsFormalAdjoint.isSelfAdjoint_of_surjective_pairShift` and
  `IsSelfAdjoint.surjective_pairShift`: the self-adjointness criterion and its converse, combined
  in `LinearPMap.IsFormalAdjoint.isSelfAdjoint_iff_surjective_pairShift`.
* `LinearPMap.IsFormalAdjoint.isClosed_range_pairShift`: the pair shift of a closed symmetric map
  has closed range for `μ ≠ 0`.
* `LinearPMap.IsFormalAdjoint.isSelfAdjoint_closure_of_denseRange_pairShift`: a densely defined
  symmetric map whose pair shift has dense range for some `μ ≠ 0` is essentially self-adjoint.
* `LinearPMap.isSelfAdjoint_of_surjective_addSub`: von Neumann's criterion over `ℂ`, a symmetric
  map with `A + i` and `A - i` surjective is self-adjoint.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Theorem VIII.3 (the basic criterion for self-adjointness).

## Provenance

The formulation of `LinearPMap.isSelfAdjoint_of_surjective_addSub` is adapted from
[`ForTauCeti/Analysis/InnerProductSpace/OneParameterUnitaryGroup/Basic.lean`](https://github.com/AIQ-Kitware/aiq-dkps-formalization/blob/main/ForTauCeti/Analysis/InnerProductSpace/OneParameterUnitaryGroup/Basic.lean)
and
[`ForTauCeti/Analysis/InnerProductSpace/OneParameterUnitaryGroup/Stone.lean`](https://github.com/AIQ-Kitware/aiq-dkps-formalization/blob/main/ForTauCeti/Analysis/InnerProductSpace/OneParameterUnitaryGroup/Stone.lean)
in the AIQ-Kitware DKPS formalization (copyright (c) 2026 Kitware, Inc.;
authors Jon Crall and Claude Opus 5; Apache-2.0). The donor `Basic.lean`
credits the earlier
[`Spectra/OneParameterUnitaryGroup/Basic.lean`](https://github.com/adambornemann-glitch/Spectra/blob/8dbaaf6728d1342ae16acf79fd7eef7c59b37e63/Spectra/OneParameterUnitaryGroup/Basic.lean)
at commit `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63` (copyright (c) 2026
Spectra Formalization Project; author Adam Bornemann; Apache-2.0).
The proof here is new: it reduces to
`LinearPMap.IsFormalAdjoint.isSelfAdjoint_of_surjective_pairShift`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The *pair shift* `(x, y) ↦ (μ • x - B y, B x + μ • y)` of a partial linear map `B`, defined on
pairs of vectors in the domain of `B`. It is the operator `μ + i B` on the complexification of `E`,
written in real coordinates. -/
def pairShift (B : E →ₗ.[𝕜] E) (μ : ℝ) : B.domain × B.domain →ₗ[𝕜] E × E :=
  ((μ : 𝕜) • (B.domain.subtype ∘ₗ LinearMap.fst 𝕜 _ _) - B.toFun ∘ₗ LinearMap.snd 𝕜 _ _).prod
    (B.toFun ∘ₗ LinearMap.fst 𝕜 _ _ + (μ : 𝕜) • (B.domain.subtype ∘ₗ LinearMap.snd 𝕜 _ _))

@[simp]
theorem pairShift_apply (B : E →ₗ.[𝕜] E) (μ : ℝ) (z : B.domain × B.domain) :
    B.pairShift μ z = ((μ : 𝕜) • (z.1 : E) - B z.2, B z.1 + (μ : 𝕜) • (z.2 : E)) :=
  (rfl)

namespace IsFormalAdjoint

variable {B : E →ₗ.[𝕜] E}

/-- The norm identity of the pair shift of a symmetric partial linear map:
`‖μ • x - B y‖² + ‖B x + μ • y‖² = μ² (‖x‖² + ‖y‖²) + ‖B x‖² + ‖B y‖²`. -/
theorem norm_smul_sub_sq_add_norm_add_smul_sq (hB : B.IsFormalAdjoint B) (μ : ℝ)
    (x y : B.domain) :
    ‖(μ : 𝕜) • (x : E) - B y‖ ^ 2 + ‖B x + (μ : 𝕜) • (y : E)‖ ^ 2 =
      μ ^ 2 * (‖(x : E)‖ ^ 2 + ‖(y : E)‖ ^ 2) + (‖B x‖ ^ 2 + ‖B y‖ ^ 2) := by
  have hxy : RCLike.re ⟪B x, (y : E)⟫_𝕜 = RCLike.re ⟪(x : E), B y⟫_𝕜 := by rw [hB x y]
  simp only [@norm_sub_sq 𝕜, @norm_add_sq 𝕜, inner_smul_left, inner_smul_right, norm_smul,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, hxy, RCLike.norm_ofReal, mul_pow, sq_abs]
  ring

/-- The real-part identity of the pair shift of a symmetric partial linear map:
`re (⟪x, μ • x - B y⟫ + ⟪y, B x + μ • y⟫) = μ (‖x‖² + ‖y‖²)`. -/
theorem re_inner_pairShift (hB : B.IsFormalAdjoint B) (μ : ℝ) (x y : B.domain) :
    RCLike.re (⟪(x : E), (B.pairShift μ (x, y)).1⟫_𝕜 + ⟪(y : E), (B.pairShift μ (x, y)).2⟫_𝕜) =
      μ * (‖(x : E)‖ ^ 2 + ‖(y : E)‖ ^ 2) := by
  have hsym : RCLike.re ⟪(y : E), B x⟫_𝕜 = RCLike.re ⟪(x : E), B y⟫_𝕜 := by
    rw [← inner_conj_symm, RCLike.conj_re, hB x y]
  simp only [pairShift_apply, inner_sub_right, inner_add_right, inner_smul_right, _root_.map_add,
    _root_.map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, hsym]
  ring

/-- A symmetric partial linear map whose pair shift is surjective, for some `μ ≠ 0`, is densely
defined. -/
theorem dense_domain_of_surjective_pairShift [CompleteSpace E] (hB : B.IsFormalAdjoint B)
    {μ : ℝ} (hμ : μ ≠ 0) (h : Function.Surjective (B.pairShift μ)) :
    Dense (B.domain : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  obtain ⟨⟨x, y⟩, hxy⟩ := h (w, w)
  have hre := hB.re_inner_pairShift μ x y
  simp only [hxy, Submodule.inner_right_of_mem_orthogonal x.property hw,
    Submodule.inner_right_of_mem_orthogonal y.property hw, add_zero, _root_.map_zero] at hre
  obtain ⟨hx, hy⟩ := sq_add_sq_eq_zero.1 ((mul_eq_zero.1 hre.symm).resolve_left hμ)
  rw [norm_eq_zero, ZeroMemClass.coe_eq_zero] at hx hy
  subst hx hy
  simpa [eq_comm] using congrArg Prod.fst hxy

/-- **A self-adjointness criterion.** A symmetric partial linear map on a Hilbert space whose pair
shift is surjective for some `μ ≠ 0` is self-adjoint. This is the real form of von Neumann's
criterion that `B ± i μ` be surjective. -/
theorem isSelfAdjoint_of_surjective_pairShift [CompleteSpace E] (hB : B.IsFormalAdjoint B)
    {μ : ℝ} (hμ : μ ≠ 0) (h : Function.Surjective (B.pairShift μ)) : IsSelfAdjoint B := by
  have hdense := hB.dense_domain_of_surjective_pairShift hμ h
  have hle : B ≤ B† := hB.le_adjoint hdense
  refine (eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun z hz ↦ ?_)).symm
  -- Write `B† z = w`. Solve `μ x - B y = μ z` and `B x + μ y = w`; then `d = (z - x, -y)` is
  -- orthogonal to itself, so `z = x` lies in the domain of `B`.
  have hadj : ∀ q : B.domain, ⟪B† ⟨z, hz⟩, (q : E)⟫_𝕜 = ⟪z, B q⟫_𝕜 :=
    fun q ↦ adjoint_isFormalAdjoint hdense ⟨z, hz⟩ q
  obtain ⟨⟨x, y⟩, hxy⟩ := h ((μ : 𝕜) • z, B† ⟨z, hz⟩)
  simp only [pairShift_apply, Prod.mk.injEq] at hxy
  obtain ⟨h₁, h₂⟩ := hxy
  obtain ⟨⟨x', y'⟩, hxy'⟩ := h (z - x, y)
  simp only [pairShift_apply, Prod.mk.injEq] at hxy'
  obtain ⟨h₁', h₂'⟩ := hxy'
  have hF₁ : ⟪z - (x : E), B y'⟫_𝕜 = (μ : 𝕜) * ⟪(y : E), y'⟫_𝕜 := by
    rw [inner_sub_left, ← hadj y', ← hB x y', ← h₂, inner_add_left, inner_smul_left,
      RCLike.conj_ofReal]
    ring
  have hF₂ : ⟪-(y : E), B x'⟫_𝕜 = (μ : 𝕜) * ⟪z - (x : E), x'⟫_𝕜 := by
    rw [inner_neg_left, ← hB y x', ← inner_neg_left, show -B y = (μ : 𝕜) • (z - x) by
      rw [smul_sub, ← h₁]; abel, inner_smul_left, RCLike.conj_ofReal]
  have hkey : ⟪z - (x : E), z - x⟫_𝕜 + ⟪-(y : E), -(y : E)⟫_𝕜 = 0 := by
    have e₁ : ⟪z - (x : E), z - x⟫_𝕜 = ⟪z - (x : E), (μ : 𝕜) • (x' : E) - B y'⟫_𝕜 := by rw [h₁']
    have e₂ : ⟪-(y : E), -(y : E)⟫_𝕜 = ⟪-(y : E), -(B x' + (μ : 𝕜) • (y' : E))⟫_𝕜 := by rw [h₂']
    rw [e₁, e₂, inner_sub_right, inner_smul_right, hF₁, inner_neg_right, inner_add_right, hF₂,
      inner_smul_right, inner_neg_left]
    ring
  have hn := congrArg RCLike.re hkey
  rw [_root_.map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq, _root_.map_zero] at hn
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_add_sq_eq_zero.1 hn).1) ▸ x.property

end IsFormalAdjoint

open WithLp in
/-- The pair shift of a self-adjoint partial linear map is surjective for every `μ ≠ 0`. -/
theorem _root_.IsSelfAdjoint.surjective_pairShift [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) {μ : ℝ} (hμ : μ ≠ 0) : Function.Surjective (A.pairShift μ) := by
  rintro ⟨u, v⟩
  have hμ' : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hμ
  -- Decompose `(u, v)` along the closed subspace `K = {(μ x, A x)}` of the `L²` product.
  let L : WithLp 2 (E × E) →L[𝕜] E × E :=
    ((((μ : 𝕜)⁻¹ • ContinuousLinearMap.id 𝕜 E).prodMap (ContinuousLinearMap.id 𝕜 E))).comp
      (prodContinuousLinearEquiv 2 𝕜 E E).toContinuousLinearMap
  have hL : ∀ w, L w = ((μ : 𝕜)⁻¹ • (ofLp w).1, (ofLp w).2) := fun w ↦
    Prod.ext (by simp [L]) (by simp [L])
  let K : Submodule 𝕜 (WithLp 2 (E × E)) := A.graph.comap (L : WithLp 2 (E × E) →ₗ[𝕜] E × E)
  have hK : _root_.IsClosed (K : Set (WithLp 2 (E × E))) := hA.isClosed.preimage L.continuous
  have : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨k, hk, z, hz, hkz⟩ := K.exists_add_mem_mem_orthogonal (toLp 2 (u, v))
  obtain ⟨x, hx₁, hx₂⟩ := A.mem_graph_iff.1 (Submodule.mem_comap.1 hk)
  simp only [ContinuousLinearMap.coe_coe, hL] at hx₁ hx₂
  -- The orthogonal component is `(-μ⁻¹ A y₀, y₀)` for some `y₀` in the domain of `A`.
  have hzq : ∀ q : A.domain, ⟪-(μ : 𝕜) • (ofLp z).1, (q : E)⟫_𝕜 = ⟪(ofLp z).2, A q⟫_𝕜 := by
    intro q
    have hmem : toLp 2 ((μ : 𝕜) • (q : E), A q) ∈ K := by
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hL, ofLp_toLp, smul_smul,
        inv_mul_cancel₀ hμ', one_smul]
      exact A.mem_graph q
    have h0 := Submodule.inner_right_of_mem_orthogonal hmem hz
    simp only [prod_inner_apply, inner_smul_left, RCLike.conj_ofReal] at h0
    have h1 := congrArg (starRingEnd 𝕜) h0
    rw [_root_.map_add, _root_.map_mul, RCLike.conj_ofReal, _root_.map_zero] at h1
    rw [inner_smul_left, _root_.map_neg, RCLike.conj_ofReal, ← inner_conj_symm (ofLp z).1,
      ← inner_conj_symm (ofLp z).2]
    linear_combination -h1
  have hz₂ : (ofLp z).2 ∈ A†.domain := mem_adjoint_domain_of_exists _ ⟨_, hzq⟩
  have hgraph : ((ofLp z).2, -(μ : 𝕜) • (ofLp z).1) ∈ A.graph := by
    rw [← LinearPMap.isSelfAdjoint_def.1 hA, ← adjoint_apply_eq hA.dense_domain ⟨_, hz₂⟩ hzq]
    exact A†.mem_graph ⟨_, hz₂⟩
  obtain ⟨y₀, hy₁, hy₂⟩ := A.mem_graph_iff.1 hgraph
  have hu : u = (ofLp k).1 + (ofLp z).1 := by simpa using congrArg (fun w ↦ (ofLp w).1) hkz
  have hv : v = (ofLp k).2 + (ofLp z).2 := by simpa using congrArg (fun w ↦ (ofLp w).2) hkz
  simp only at hy₁ hy₂
  refine ⟨(x, (μ : 𝕜)⁻¹ • y₀), Prod.ext ?_ ?_⟩
  · simp [LinearPMap.map_smul, hy₂, hx₁, hu, smul_smul, hμ']
  · simp [hx₂, hy₁, hv, smul_smul, hμ']

/-- **Self-adjointness through the pair shift.** For `μ ≠ 0`, a symmetric partial linear map on a
Hilbert space is self-adjoint exactly when its pair shift is surjective. -/
theorem IsFormalAdjoint.isSelfAdjoint_iff_surjective_pairShift [CompleteSpace E]
    {B : E →ₗ.[𝕜] E} (hB : B.IsFormalAdjoint B) {μ : ℝ} (hμ : μ ≠ 0) :
    IsSelfAdjoint B ↔ Function.Surjective (B.pairShift μ) :=
  ⟨fun h ↦ h.surjective_pairShift hμ, hB.isSelfAdjoint_of_surjective_pairShift hμ⟩

/-- The pair shift `(x, y) ↦ (μ • x - B y, B x + μ • y)` as a continuous linear map on pairs of
points `(x, B x)`, `(y, B y)` of the graph of `B`. -/
private def graphPairShift (B : E →ₗ.[𝕜] E) (μ : ℝ) : B.graph × B.graph →L[𝕜] E × E :=
  (((μ : 𝕜) • (ContinuousLinearMap.fst 𝕜 E E ∘L ContinuousLinearMap.fst 𝕜 (E × E) (E × E)) -
      ContinuousLinearMap.snd 𝕜 E E ∘L ContinuousLinearMap.snd 𝕜 (E × E) (E × E)).prod
    (ContinuousLinearMap.snd 𝕜 E E ∘L ContinuousLinearMap.fst 𝕜 (E × E) (E × E) +
      (μ : 𝕜) • (ContinuousLinearMap.fst 𝕜 E E ∘L
        ContinuousLinearMap.snd 𝕜 (E × E) (E × E)))) ∘L
    (B.graph.subtypeL.prodMap B.graph.subtypeL)

private theorem graphPairShift_apply (B : E →ₗ.[𝕜] E) (μ : ℝ) (z : B.graph × B.graph) :
    B.graphPairShift μ z = ((μ : 𝕜) • (z.1 : E × E).1 - (z.2 : E × E).2,
      (z.1 : E × E).2 + (μ : 𝕜) • (z.2 : E × E).1) :=
  (rfl)

/-- The graph form of the pair shift takes the value of the pair shift at the base points. -/
private theorem exists_graphPairShift_eq (B : E →ₗ.[𝕜] E) (μ : ℝ) (z : B.graph × B.graph) :
    ∃ x y : B.domain, (z.1 : E × E) = (↑x, B x) ∧ (z.2 : E × E) = (↑y, B y) ∧
      B.graphPairShift μ z = B.pairShift μ (x, y) := by
  obtain ⟨x, hx⟩ := B.mem_graph_iff'.1 z.1.property
  obtain ⟨y, hy⟩ := B.mem_graph_iff'.1 z.2.property
  exact ⟨x, y, hx.symm, hy.symm, by rw [graphPairShift_apply, pairShift_apply, ← hx, ← hy]⟩

/-- For symmetric `B` and `μ ≠ 0`, the pair shift bounds the graph norms of both arguments. -/
private theorem IsFormalAdjoint.norm_le_mul_norm_graphPairShift {B : E →ₗ.[𝕜] E}
    (hB : B.IsFormalAdjoint B) {μ : ℝ} (hμ : μ ≠ 0) (z : B.graph × B.graph) :
    ‖z‖ ≤ 2 * (1 + |μ|⁻¹) * ‖B.graphPairShift μ z‖ := by
  obtain ⟨x, y, hx, hy, hz⟩ := B.exists_graphPairShift_eq μ z
  have hμ' : 0 < |μ| := abs_pos.2 hμ
  set N := ‖B.graphPairShift μ z‖
  have h₁ : ‖(μ : 𝕜) • (x : E) - B y‖ ≤ N := by
    simpa only [N, hz, pairShift_apply] using
      norm_fst_le ((μ : 𝕜) • (x : E) - B y, B x + (μ : 𝕜) • (y : E))
  have h₂ : ‖B x + (μ : 𝕜) • (y : E)‖ ≤ N := by
    simpa only [N, hz, pairShift_apply] using
      norm_snd_le ((μ : 𝕜) • (x : E) - B y, B x + (μ : 𝕜) • (y : E))
  -- The four squares of the norm identity are nonnegative, so each is at most `(2 N)²`.
  have hsum : (|μ| * ‖(x : E)‖) ^ 2 + (|μ| * ‖(y : E)‖) ^ 2 + (‖B x‖ ^ 2 + ‖B y‖ ^ 2) ≤
      (2 * N) ^ 2 := by
    have hid := hB.norm_smul_sub_sq_add_norm_add_smul_sq μ x y
    have h₁' := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have h₂' := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    rw [mul_pow, mul_pow, sq_abs]
    nlinarith [sq_nonneg N]
  have hle {a : ℝ} (h : a ^ 2 ≤ (2 * N) ^ 2) : a ≤ 2 * N :=
    (le_abs_self a).trans (abs_le_of_sq_le_sq h (by positivity))
  have hx₀ := sq_nonneg (|μ| * ‖(x : E)‖)
  have hy₀ := sq_nonneg (|μ| * ‖(y : E)‖)
  have hBx₀ := sq_nonneg (‖B x‖)
  have hBy₀ := sq_nonneg (‖B y‖)
  have hxN : |μ| * ‖(x : E)‖ ≤ 2 * N := hle (by linarith)
  have hyN : |μ| * ‖(y : E)‖ ≤ 2 * N := hle (by linarith)
  have hBxN : ‖B x‖ ≤ 2 * N := hle (by linarith)
  have hByN : ‖B y‖ ≤ 2 * N := hle (by linarith)
  have hconst : 2 * (1 + |μ|⁻¹) * N = 2 * N + |μ|⁻¹ * (2 * N) := by ring
  have hpos : 0 ≤ |μ|⁻¹ * (2 * N) := by positivity
  have hdom {a : ℝ} (h : |μ| * a ≤ 2 * N) : a ≤ 2 * (1 + |μ|⁻¹) * N := by
    rw [hconst]
    exact ((le_inv_mul_iff₀ hμ').2 h).trans (le_add_of_nonneg_left (by positivity))
  have himg {a : ℝ} (h : a ≤ 2 * N) : a ≤ 2 * (1 + |μ|⁻¹) * N := by
    rw [hconst]
    exact h.trans (le_add_of_nonneg_right hpos)
  rw [Prod.norm_def, ← Submodule.norm_coe z.1, ← Submodule.norm_coe z.2, hx, hy, Prod.norm_def,
    Prod.norm_def]
  exact max_le (max_le (hdom hxN) (himg hBxN)) (max_le (hdom hyN) (himg hByN))

/-- **The pair shift has closed range.** For a closed symmetric partial linear map on a Hilbert
space and `μ ≠ 0`, the range of the pair shift is closed. -/
theorem IsFormalAdjoint.isClosed_range_pairShift [CompleteSpace E] {B : E →ₗ.[𝕜] E}
    (hB : B.IsFormalAdjoint B) (hcl : B.IsClosed) {μ : ℝ} (hμ : μ ≠ 0) :
    _root_.IsClosed (Set.range (B.pairShift μ)) := by
  have : CompleteSpace B.graph := hcl.completeSpace_coe
  have hrange : Set.range (B.pairShift μ) = Set.range (B.graphPairShift μ) := by
    ext w
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨(⟨_, B.mem_graph x⟩, ⟨_, B.mem_graph y⟩),
        (B.graphPairShift_apply μ _).trans (B.pairShift_apply μ (x, y)).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, y, -, -, hz⟩ := B.exists_graphPairShift_eq μ z
      exact ⟨(x, y), hz.symm⟩
  rw [hrange]
  let K : NNReal := ⟨2 * (1 + |μ|⁻¹), by positivity⟩
  have hbound (z : B.graph × B.graph) : ‖z‖ ≤ K * ‖B.graphPairShift μ z‖ :=
    hB.norm_le_mul_norm_graphPairShift hμ z
  exact ((B.graphPairShift μ).antilipschitz_of_bound hbound).isClosed_range
    (B.graphPairShift μ).uniformContinuous

/-- **A criterion for essential self-adjointness.** A densely defined symmetric partial linear map
on a Hilbert space whose pair shift has dense range for some `μ ≠ 0` has a self-adjoint closure.
This is the real form of the criterion that `B ± i μ` have dense range. -/
theorem IsFormalAdjoint.isSelfAdjoint_closure_of_denseRange_pairShift [CompleteSpace E]
    {B : E →ₗ.[𝕜] E} (hB : B.IsFormalAdjoint B) (hd : Dense (B.domain : Set E)) {μ : ℝ}
    (hμ : μ ≠ 0) (h : DenseRange (B.pairShift μ)) : IsSelfAdjoint B.closure := by
  have hcl : B.IsClosable :=
    (adjoint_isClosed hd).isClosable.leIsClosable (hB.le_adjoint hd)
  refine hB.closure.isSelfAdjoint_of_surjective_pairShift hμ ?_
  -- The range of the pair shift of the closure is closed and contains that of `B`.
  have hsub : Set.range (B.pairShift μ) ⊆ Set.range (B.closure.pairShift μ) := by
    rintro _ ⟨⟨x, y⟩, rfl⟩
    have hx : B x = B.closure ⟨x, B.le_closure.1 x.property⟩ := B.le_closure.2 rfl
    have hy : B y = B.closure ⟨y, B.le_closure.1 y.property⟩ := B.le_closure.2 rfl
    exact ⟨(⟨x, B.le_closure.1 x.property⟩, ⟨y, B.le_closure.1 y.property⟩), by
      rw [pairShift_apply, pairShift_apply, hx, hy]⟩
  have hrange := hB.closure.isClosed_range_pairShift hcl.closure_isClosed hμ
  rw [← Set.range_eq_univ, ← hrange.closure_eq]
  exact (Dense.mono hsub h).closure_eq

open Complex in
/-- **Von Neumann's criterion.** A symmetric partial linear map on a complex Hilbert space is
self-adjoint if its shifts by `+i` and `-i` are surjective. This is the pair-shift criterion at
`μ = 1`. -/
theorem isSelfAdjoint_of_surjective_addSub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hsym : A.IsFormalAdjoint A)
    (hplus : ∀ φ : H, ∃ ψ : A.domain, A ψ + I • (ψ : H) = φ)
    (hminus : ∀ φ : H, ∃ ψ : A.domain, A ψ - I • (ψ : H) = φ) : IsSelfAdjoint A := by
  refine hsym.isSelfAdjoint_of_surjective_pairShift one_ne_zero fun ⟨u, v⟩ ↦ ?_
  obtain ⟨p, hp⟩ := hminus (v - I • u)
  obtain ⟨q, hq⟩ := hplus (v + I • u)
  refine ⟨((2 : ℂ)⁻¹ • (p + q), (I / 2) • (q - p)), Prod.ext ?_ ?_⟩ <;>
    simp only [pairShift_apply, LinearPMap.map_smul, LinearPMap.map_add, LinearPMap.map_sub,
      Submodule.coe_smul, Submodule.coe_add, Submodule.coe_sub,
      eq_sub_of_add_eq hq, eq_add_of_sub_eq hp] <;>
    match_scalars <;> ring_nf <;> simp [Complex.I_sq]

end LinearPMap
