/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HadamardPerron.OrthogonalSum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Positivity

/-!
# Examples for the Hadamard–Perron theorem

* **The rate gap is needed.** For the constant sequence of the identity map of `ℝ × ℝ`, where
  `μ = λ = 1`, every line `y = c x` with `|c| ≤ γ` and `|c| ≤ 1` gives an invariant family of graphs
  (`TauCeti.Examples.isInvariantFamily_id`), so the family is not unique
  (`TauCeti.Examples.not_existsUnique_invariantGraphs_id`).
* **Injectivity of the maps is not needed.** The map `(x, y) ↦ (2 x, 0)` of `ℝ × ℝ` is a perturbed
  split map with `μ = 2`, `λ = 1 / 2` and `δ = 0`, although it maps every vertical line to a point
  (`TauCeti.Examples.isPerturbedSplit_two_mul_zero`). The graphs of the zero maps, which lie on the
  first axis, form an invariant family (`TauCeti.Examples.isInvariantFamily_two_mul_zero`).
* **Linear maps.** Let `V` be the orthogonal sum of `E` and `F`. For the linear maps
  `x + y ↦ A n x + B n y` with the rates `μ` and `λ`, the family of the Hadamard–Perron theorem
  consists of the zero maps, whose graphs are the balls of `E`
  (`TauCeti.Examples.isHadamardPerronFamily_splitLinear`). If `A n` is `μ` times the identity, the
  maps multiply distances on these graphs by exactly `|μ|`
  (`TauCeti.Examples.norm_splitLinear_smul_id_sub`).
* **The condition through zero is needed.** If the unstable subspace is zero, the graph of a map is
  one point (`TauCeti.Examples.hadamardPerronGraph_bot_const_eq_singleton`), on which the expansion
  property is empty. For the identity map every point of the ball is a graph with the image property
  (`TauCeti.Examples.image_id_hadamardPerronGraph_bot_const_inter_hadamardPerronBox`) and the
  backward orbit property (`TauCeti.Examples.mem_hadamardPerronGraph_bot_const_of_backward`) of the
  theorem, so without the condition `φ n 0 = 0` the family would not be unique.
-/

public section

open Filter Metric Set TauCeti.HadamardPerron
open scoped NNReal Topology

namespace TauCeti.Examples

/-- For the identity map of `ℝ × ℝ`, every line `y = c x` whose slope is at most `γ` and at most one
in absolute value gives an invariant family. -/
theorem isInvariantFamily_id {γ : ℝ≥0} {c : ℝ} (hcγ : |c| ≤ γ) (hc : |c| ≤ 1) (r : ℝ) :
    IsInvariantFamily (fun _ : ℤ ↦ (id : ℝ × ℝ → ℝ × ℝ)) γ r fun _ x ↦ c * x := by
  have hgraph {γ : ℝ≥0} (h : |c| ≤ γ) : IsGraphMap γ r fun x : ℝ ↦ c * x := by
    refine ⟨LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_, mul_zero c⟩
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  refine ⟨fun _ ↦ hgraph hcγ, fun _ ↦ ?_⟩
  rw [image_id, inter_eq_left]
  rintro _ ⟨x, hx, rfl⟩
  exact (hgraph (γ := 1) (by simpa using hc)).mk_mem_ball le_rfl hx

/-- For the identity map of `ℝ × ℝ`, the invariant family of graphs is not unique. -/
theorem not_existsUnique_invariantGraphs_id {γ : ℝ≥0} (hγ : 0 < γ) {r : ℝ} (hr : 0 < r) :
    ¬∃! W : ℤ → Set (ℝ × ℝ), ∃ φ, IsInvariantFamily (fun _ : ℤ ↦ id) γ r φ ∧
      ∀ n, W n = (ball 0 r).graphOn (φ n) := by
  intro h
  have hc : (0 : ℝ) < min γ 1 := lt_min (by exact_mod_cast hγ) one_pos
  have hc' : |min (γ : ℝ) 1| = min (γ : ℝ) 1 := abs_of_pos hc
  have heq := h.unique
    ⟨_, isInvariantFamily_id (c := 0) (by simp) (by simp) r, fun _ ↦ rfl⟩
    ⟨_, isInvariantFamily_id (c := min γ 1) (hc'.trans_le (min_le_left ..))
      (hc'.trans_le (min_le_right ..)) r, fun _ ↦ rfl⟩
  have hx : r / 2 ∈ ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hr
  have h0 : (0 : ℝ) * (r / 2) = min γ 1 * (r / 2) := graphOn_inj.1 (congrFun heq 0) hx
  rw [zero_mul] at h0
  exact (mul_pos hc (half_pos hr)).ne h0

/-- The non-injective map `(x, y) ↦ (2 x, 0)` satisfies the hypotheses of the Hadamard–Perron
theorem with `μ = 2`, `λ = 1 / 2` and no perturbation. -/
theorem isPerturbedSplit_two_mul_zero (r : ℝ) :
    IsPerturbedSplit ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (0 : ℝ →L[ℝ] ℝ) 2 (1 / 2) 0 r
      fun z : ℝ × ℝ ↦ (2 * z.1, 0) where
  map_zero := by simp
  le_norm_apply u := by simp
  opNorm_le := by simp
  norm_fst_sub_le z _ z' _ := by simp
  norm_snd_sub_le z _ z' _ := by simp

/-- The graphs of the zero maps are invariant under the non-injective map
`(x, y) ↦ (2 x, 0)`. -/
theorem isInvariantFamily_two_mul_zero (γ : ℝ≥0) (r : ℝ) :
    IsInvariantFamily (fun (_ : ℤ) (z : ℝ × ℝ) ↦ (2 * z.1, (0 : ℝ))) γ r fun _ ↦ 0 := by
  have hA (u : ℝ) : ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) u = 2 * u := by simp
  refine isInvariantFamily_zero (A := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (B := 0)
    (fun _ u ↦ ?_) fun _ u ↦ ⟨u / 2, by rw [hA, mul_div_cancel₀ _ two_ne_zero]⟩
  rw [hA, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg u) (by norm_num)

section OrthogonalSum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {E F : Submodule ℝ V}
  [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]

/-- The split linear map `x + y ↦ A x + B y` of an orthogonal sum. -/
noncomputable def splitLinear (A : E →L[ℝ] E) (B : F →L[ℝ] F) : V →L[ℝ] V :=
  E.subtypeL ∘L A ∘L E.orthogonalProjectionOnto + F.subtypeL ∘L B ∘L F.orthogonalProjectionOnto

@[simp]
theorem splitLinear_apply (A : E →L[ℝ] E) (B : F →L[ℝ] F) (z : V) : splitLinear A B z =
    (A (E.orthogonalProjectionOnto z) + B (F.orthogonalProjectionOnto z) : V) := (rfl)

/-- In an orthogonal sum, a split linear map satisfies the hypotheses of the Hadamard–Perron theorem
with `δ = 0`. -/
theorem isC1PerturbedSplit_splitLinear (hEF : Eᗮ = F) {A : E →L[ℝ] E} {B : F →L[ℝ] F} {μ lam : ℝ}
    (hA : ∀ x, μ * ‖x‖ ≤ ‖A x‖) (hB : ‖B‖ ≤ lam) (r : ℝ) :
    IsC1PerturbedSplit E F A B μ lam 0 r (splitLinear A B) where
  map_zero := by simp
  le_norm_apply := hA
  opNorm_le := hB
  contDiffOn := (splitLinear A B).contDiff.contDiffOn
  norm_fst_fderiv_sub_le z _ := by
    have h (y : F) : E.orthogonalProjectionOnto (y : V) = 0 :=
      E.orthogonalProjectionOnto_apply_of_mem_orthogonal (hEF ▸ y.property)
    exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun w ↦ by simp [h]
  norm_snd_fderiv_sub_le z _ := by
    subst hEF
    exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun w ↦ by
      simp [E.orthogonalProjectionOnto_orthogonal_apply_eq_zero]

/-- For split linear maps the family of the Hadamard–Perron theorem consists of the zero maps: the
unstable graphs are the balls of `E`. -/
theorem isHadamardPerronFamily_splitLinear [CompleteSpace E] [CompleteSpace F] (hEF : Eᗮ = F)
    {A : ℤ → E →L[ℝ] E} {B : ℤ → F →L[ℝ] F} {μ lam : ℝ} {γ : ℝ≥0}
    (hA : ∀ n x, μ * ‖x‖ ≤ ‖A n x‖) (hA' : ∀ n, Function.Surjective (A n)) (hB : ∀ n, ‖B n‖ ≤ lam)
    (h : RateConditions μ lam γ 0) (r : ℝ) :
    IsHadamardPerronFamily E F r γ lam (μ / (1 + γ)) (fun n ↦ splitLinear (A n) (B n))
      fun _ ↦ 0 := by
  have hγ : (0 : ℝ) < γ := by exact_mod_cast h.slope_pos
  have hμ : 1 < μ := by simpa using h.one_lt_expansion
  have hgap : lam < μ := by simpa using h.weighted_gap
  have hE (x : E) : E.orthogonalProjectionOnto (x : V) = x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  have hF (x : E) : F.orthogonalProjectionOnto (x : V) = 0 := by
    subst hEF
    exact E.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.property
  have key := isHadamardPerronFamily_of_isGraphMap (φ := fun _ ↦ 0) (r := r) hEF
    (fun n ↦ isC1PerturbedSplit_splitLinear hEF (hA n) (hB n) r) h
    (by simpa using mul_pos hγ (sub_pos.2 hgap)) (fun _ ↦ isGraphMap_zero γ r) fun n ↦ ?_
  · simpa using key
  ext z
  simp only [mem_inter_iff, mem_image, mem_hadamardPerronGraph, mem_hadamardPerronBox]
  constructor
  · rintro ⟨⟨_, ⟨x, -, rfl⟩, rfl⟩, hz, -⟩
    refine ⟨A n x, ?_, by simp [hE, hF]⟩
    simpa [hE, hF] using hz
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, rfl⟩ := hA' n x
    have hu : ‖u‖ < r := by
      nlinarith [hA n u, norm_nonneg u]
    refine ⟨⟨_, ⟨u, hu, rfl⟩, by simp [hE, hF]⟩, by simpa [hE] using hx, ?_⟩
    simpa [hF] using (norm_nonneg _).trans_lt hx

/-- If the unstable part of a split linear map is `μ` times the identity, the map multiplies the
distances of points of `E` by exactly `|μ|`. -/
theorem norm_splitLinear_smul_id_sub (hEF : Eᗮ = F) (B : F →L[ℝ] F) (μ : ℝ) (x y : E) :
    ‖splitLinear (μ • ContinuousLinearMap.id ℝ E) B x -
      splitLinear (μ • ContinuousLinearMap.id ℝ E) B y‖ = |μ| * ‖(x : V) - y‖ := by
  have hE (x : E) : E.orthogonalProjectionOnto (x : V) = x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  have hF (x : E) : F.orthogonalProjectionOnto (x : V) = 0 := by
    subst hEF
    exact E.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.property
  simp [hE, hF, ← smul_sub, norm_smul]

end OrthogonalSum

section BotUnstable

/-! ### The condition through zero

Let the unstable subspace be zero. The graph of a map is then a single point `p`, so the expansion
property of the Hadamard–Perron theorem is empty. For the identity map and every `p` in the ball,
the constant family with value `p` also has the image and backward orbit properties. -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r : ℝ}
  {p : (⊤ : Submodule ℝ V)}

/-- If the unstable subspace is zero, the graph of the constant map with value `p` is the point
`p`. -/
theorem hadamardPerronGraph_bot_const_eq_singleton (hr : 0 < r) (p : (⊤ : Submodule ℝ V)) :
    hadamardPerronGraph (E := ⊥) r (fun _ ↦ p) = {(p : V)} := by
  ext z
  rw [mem_hadamardPerronGraph, mem_singleton_iff]
  refine ⟨?_, fun hz ↦ ⟨0, by simpa using hr, by simp [hz]⟩⟩
  rintro ⟨x, -, rfl⟩
  simp [Subsingleton.elim x 0]

/-- If the unstable subspace is zero, the graph of the constant map with value `p` in the ball is
invariant under the identity map. -/
theorem image_id_hadamardPerronGraph_bot_const_inter_hadamardPerronBox (hp : ‖p‖ < r) :
    id '' hadamardPerronGraph (E := ⊥) r (fun _ ↦ p) ∩ hadamardPerronBox ⊥ ⊤ r =
      hadamardPerronGraph (E := ⊥) r fun _ ↦ p := by
  have hr : 0 < r := (norm_nonneg p).trans_lt hp
  rw [image_id, inter_eq_left, hadamardPerronGraph_bot_const_eq_singleton hr,
    singleton_subset_iff, mem_hadamardPerronBox]
  refine ⟨by simpa using hr, ?_⟩
  rwa [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- If the unstable subspace is zero, the graphs of the constant maps have the backward orbit
property of the Hadamard–Perron theorem for the identity map and every rate `λ' ≥ 1`: the backward
orbits of the identity map are constant, so none of them decays as required. -/
theorem mem_hadamardPerronGraph_bot_const_of_backward {lam' : ℝ} (hlam' : 1 ≤ lam') {z : V}
    {zs : ℕ → V} {C ν : ℝ} (hν : lam' < ν) (h₀ : zs 0 = z)
    (horbit : ∀ L : ℕ, id (zs (L + 1)) = zs L) (hdecay : ∀ L, ‖zs L‖ < C * ν⁻¹ ^ L * ‖z‖) :
    z ∈ hadamardPerronGraph (E := ⊥) r fun _ ↦ p := by
  have hconst (L : ℕ) : zs L = z := by
    induction L with
    | zero => exact h₀
    | succ L ih => exact (horbit L).trans ih
  have hν₁ : 1 < ν := hlam'.trans_lt hν
  have hlim : Tendsto (fun L : ℕ ↦ C * ν⁻¹ ^ L * ‖z‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (zero_le_one.trans hν₁.le))
      (inv_lt_one_of_one_lt₀ hν₁)).const_mul C).mul_const ‖z‖
  have hz : z = 0 := norm_le_zero_iff.1 (ge_of_tendsto' hlim fun L ↦ hconst L ▸ (hdecay L).le)
  have := hdecay 0
  simp [h₀, hz] at this

end BotUnstable

end TauCeti.Examples
