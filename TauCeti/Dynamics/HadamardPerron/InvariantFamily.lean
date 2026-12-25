/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HadamardPerron.GraphTransform
public import TauCeti.Dynamics.HadamardPerron.Rates
import Mathlib.Analysis.Normed.Module.RieszLemma
import TauCeti.Topology.MetricSpace.WeightedContraction

/-!
# Invariant families of Lipschitz graphs for a sequence of maps

Let `f n`, for `n : ℤ`, be maps of the box of radius `r` of `U × S` which are perturbations of split
linear maps `(x, y) ↦ (A n x, B n y)` with uniform rates: `‖A n x‖ ≥ μ ‖x‖`, `A n` surjective,
`‖B n‖ ≤ λ`, remainders with increments bounded by `δ`
(`TauCeti.HadamardPerron.IsPerturbedSplit`), and a slope `γ` satisfying
`TauCeti.HadamardPerron.RateConditions`. This file proves the Lipschitz part of the
**Hadamard–Perron theorem**: there is exactly one family of graphs `W n` over the ball of radius `r`
of `U`, of `γ`-Lipschitz maps `φ n` with `φ n 0 = 0`, such that `f n (W n)` meets the box in
`W (n + 1)` for every `n` (`TauCeti.HadamardPerron.existsUnique_invariantGraphs`).

The conditions `RateConditions` are used in full for existence only: the other results assume the
inequalities between the rates that they need, which `RateConditions` implies.

The rate `λ` may be larger than one: only the gap between `μ` and `max 1 λ` is used. The factors `U`
and `S` are arbitrary normed spaces; completeness is not used for uniqueness and for the
characterisation by backward orbits. Surjectivity of the maps `A n` is assumed for the existence of
the family only, and follows from it when `U` is complete.

## Main results

* `TauCeti.HadamardPerron.exists_isInvariantFamily`: existence of the family. It is the fixed point
  of the graph transform acting on sequences of graph maps, which under
  `RateConditions` contracts the distance `sup ‖φ n x - ψ n x‖ / ‖x‖`.
* `TauCeti.HadamardPerron.IsInvariantFamily.eqOn`: uniqueness.
* `TauCeti.HadamardPerron.IsInvariantFamily.surjective`: conversely, if there is an invariant family
  on a box of positive radius, then the maps `A n` are surjective.
* `TauCeti.HadamardPerron.IsInvariantFamily.mem_graphOn_of_backward`: a point with a backward orbit
  in the box whose norms are bounded by a multiple of `ν⁻¹ ^ L`, for a rate `ν > λ + δ (1 + γ)`,
  lies on the graph.
* `TauCeti.HadamardPerron.IsInvariantFamily.mem_graphOn_iff`: `W n` is the set of points of the box
  with a backward orbit `z` in the box satisfying `‖z L‖ ≤ (μ - (1 + γ) δ)⁻¹ ^ L * ‖z 0‖`.

These orbits decay when the rates `ν` and `μ - (1 + γ) δ` exceed one, as the second does under
`RateConditions`. On `W n`, as on the graph of every `γ`-Lipschitz map through zero, `f n`
multiplies distances by at least `μ - (1 + γ) δ`
(`TauCeti.HadamardPerron.IsPerturbedSplit.mul_norm_sub_le`).

When the maps `f n` are `C¹`, so are the graphs: see `TauCeti.Dynamics.HadamardPerron.ContDiff`.

## References

* V. Climenhaga and Ya. Pesin, *Hadamard–Perron theorems and effective hyperbolicity*,
  Theorem 11.1, *Ergodic Theory and Dynamical Systems*, 2016.
  [arXiv:1303.2375](https://arxiv.org/abs/1303.2375).
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Theorem 6.2.8, Cambridge University Press, 1995.
-/

public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace TauCeti.HadamardPerron

variable {U S : Type*} [NormedAddCommGroup U] [NormedAddCommGroup S]

/-- `IsInvariantFamily f γ r φ` says that the maps `φ n` are `γ`-Lipschitz on the ball of radius `r`
of `U` with `φ n 0 = 0`, and that the image under `f n` of the graph of `φ n` over this ball meets
the box of radius `r` in the graph of `φ (n + 1)`. -/
structure IsInvariantFamily (f : ℤ → U × S → U × S) (γ : ℝ≥0) (r : ℝ) (φ : ℤ → U → S) : Prop where
  isGraphMap : ∀ n, IsGraphMap γ r (φ n)
  image_inter : ∀ n, f n '' (ball 0 r).graphOn (φ n) ∩ ball 0 r = (ball 0 r).graphOn (φ (n + 1))

variable {γ : ℝ≥0} {r : ℝ}

/-- Every point of the graph of `φ (n + 1)` is the image under `f n` of a point of the graph of
`φ n`. -/
theorem IsInvariantFamily.exists_apply_eq {f : ℤ → U × S → U × S} {φ : ℤ → U → S}
    (hφ : IsInvariantFamily f γ r φ) (n : ℤ) {ξ : U} (hξ : ξ ∈ ball 0 r) :
    ∃ x ∈ ball (0 : U) r, f n (x, φ n x) = (ξ, φ (n + 1) ξ) := by
  have hmem : (ξ, φ (n + 1) ξ) ∈ (ball (0 : U) r).graphOn (φ (n + 1)) := mem_graphOn.2 ⟨hξ, rfl⟩
  rw [← hφ.image_inter] at hmem
  obtain ⟨⟨_, ⟨x, hx, rfl⟩, hfx⟩, -⟩ := hmem
  exact ⟨x, hx, hfx⟩

/-- The sequences of graph maps of slope `γ` on the ball of radius `r` that vanish outside this
ball, as functions on `ℤ × U`. -/
private def graphMapSequences (γ : ℝ≥0) (r : ℝ) : Set (ℤ × U → S) :=
  {Φ | ∀ n, IsGraphMap γ r (fun x ↦ Φ (n, x)) ∧ ∀ x ∉ ball (0 : U) r, Φ (n, x) = 0}

private theorem mem_graphMapSequences {Φ : ℤ × U → S} : Φ ∈ graphMapSequences γ r ↔
    ∀ n, IsGraphMap γ r (fun x ↦ Φ (n, x)) ∧ ∀ x ∉ ball (0 : U) r, Φ (n, x) = 0 :=
  Iff.rfl

private theorem isClosed_graphMapSequences :
    IsClosed (graphMapSequences γ r : Set (ℤ × U → S)) := by
  have heq : (graphMapSequences γ r : Set (ℤ × U → S)) = ⋂ n : ℤ,
      ((fun Φ x ↦ Φ (n, x)) ⁻¹' {φ : U → S | LipschitzOnWith γ φ (ball 0 r)} ∩
        {Φ | Φ (n, 0) = 0}) ∩ ⋂ x ∉ ball (0 : U) r, {Φ | Φ (n, x) = 0} := by
    ext Φ
    simp only [mem_graphMapSequences, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage]
    exact forall_congr' fun n ↦ and_congr_left fun _ ↦
      ⟨fun h ↦ ⟨h.lipschitzOnWith, h.map_zero⟩, fun h ↦ ⟨h.1, h.2⟩⟩
  rw [heq]
  refine isClosed_iInter fun n ↦ (((isClosed_setOfPred_lipschitzOnWith γ (ball (0 : U) r)).preimage
    (continuous_pi fun _ ↦ continuous_apply _)).inter ?_).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_)
  all_goals exact isClosed_eq (continuous_apply _) continuous_const

variable [NormedSpace ℝ U] [NormedSpace ℝ S]

/-- For split linear maps whose unstable parts are surjective and do not contract, the graphs
of the zero maps, that is, the balls of the unstable factor, form an invariant family. -/
theorem isInvariantFamily_zero {A : ℤ → U →L[ℝ] U} {B : ℤ → S →L[ℝ] S}
    (hA : ∀ n u, ‖u‖ ≤ ‖A n u‖) (hA' : ∀ n, Surjective (A n)) :
    IsInvariantFamily (fun n z ↦ (A n z.1, B n z.2)) γ r fun _ ↦ 0 := by
  refine ⟨fun _ ↦ isGraphMap_zero γ r, fun n ↦ ?_⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨_, ⟨u, -, rfl⟩, huv⟩, hz⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 huv
    exact mem_graphOn.2 ⟨mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt (mem_ball_zero_iff.1 hz)),
      by simp⟩
  · intro hz
    obtain ⟨hx, hy⟩ := mem_graphOn.1 hz
    rw [Pi.zero_apply] at hy
    subst hy
    obtain ⟨u, rfl⟩ := hA' n x
    have hx' := mem_ball_zero_iff.1 hx
    refine ⟨⟨(u, 0), mem_graphOn.2 ⟨mem_ball_zero_iff.2 ((hA n u).trans_lt hx'), rfl⟩, by simp⟩, ?_⟩
    simpa [Prod.norm_def] using hx'

variable {A : ℤ → U →L[ℝ] U} {B : ℤ → S →L[ℝ] S} {μ lam : ℝ} {δ : ℝ≥0}
  {f : ℤ → U × S → U × S} {φ ψ : ℤ → U → S}

/-- **Existence of the invariant graphs.** Let `U` and `S` be complete. For a sequence of perturbed
split maps with uniform constants and surjective unstable linear parts `A n`, and a slope `γ` which
satisfies `RateConditions μ λ γ δ` with these constants, there is an invariant family of graphs of
`γ`-Lipschitz maps through zero. -/
theorem exists_isInvariantFamily [CompleteSpace U] [CompleteSpace S]
    (hf : ∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n)) (hA : ∀ n, Surjective (A n))
    (h : RateConditions μ lam γ δ) :
    ∃ φ, IsInvariantFamily f γ r φ := by
  have hlam : 0 ≤ lam := (hf 0).rate_nonneg
  let T (Φ : ℤ × U → S) (p : ℤ × U) : S :=
    graphTransform (f (p.1 - 1)) r (fun x ↦ Φ (p.1 - 1, x)) p.2
  let K : Set (ℤ × U → S) := graphMapSequences γ r
  have hT_apply (Φ : ℤ × U → S) (n : ℤ) (x : U) :
      T Φ (n, x) = graphTransform (f (n - 1)) r (fun x ↦ Φ (n - 1, x)) x := rfl
  have hTK : MapsTo T K K := by
    intro Φ hΦ
    refine mem_graphMapSequences.2 fun n ↦ ?_
    simp only [hT_apply]
    exact ⟨(hf (n - 1)).isGraphMap_graphTransform h.slope_le_one h.cone_gap
      (mem_graphMapSequences.1 hΦ (n - 1)).1 (hA _) h.one_lt_expansion.le,
      fun x hx ↦ graphTransform_of_notMem _ _ hx⟩
  have h0 : (0 : ℤ × U → S) ∈ K :=
    mem_graphMapSequences.2 fun _ ↦ ⟨isGraphMap_zero γ r, fun _ _ ↦ Pi.zero_apply _⟩
  have hT : ∀ Φ ∈ K, ∀ Ψ ∈ K, ∀ C, (∀ p, dist (Φ p) (Ψ p) ≤ C * ‖p.2‖) → ∀ p,
      dist (T Φ p) (T Ψ p) ≤ (lam + δ * (1 + γ)) / (μ - (1 + γ) * δ) * C * ‖p.2‖ := by
    rintro Φ hΦ Ψ hΨ C hC ⟨n, x⟩
    by_cases hx : x ∈ ball 0 r
    · rw [dist_eq_norm, hT_apply, hT_apply]
      exact (hf (n - 1)).norm_graphTransform_sub_le h.slope_le_one h.cone_gap
        (mem_graphMapSequences.1 hΦ _).1 (mem_graphMapSequences.1 hΨ _).1 (hA _)
        h.one_lt_expansion.le
        (fun y _ ↦ (dist_eq_norm (Φ (n - 1, y)) _).symm.trans_le (hC _)) hx
    · rw [(mem_graphMapSequences.1 (hTK hΦ) n).2 x hx, (mem_graphMapSequences.1 (hTK hΨ) n).2 x hx,
        dist_self, mul_assoc]
      exact mul_nonneg (h.contraction_nonneg hlam) (dist_nonneg.trans (hC (n, x)))
  have hT0 : ∀ p : ℤ × U, dist ((0 : ℤ × U → S) p) (T 0 p) ≤ 2 * γ * ‖p.2‖ := by
    rintro ⟨n, x⟩
    by_cases hx : x ∈ ball 0 r
    · rw [dist_eq_norm]
      exact (mem_graphMapSequences.1 h0 n).1.norm_sub_apply_le
        (mem_graphMapSequences.1 (hTK h0) n).1 hx
    · rw [(mem_graphMapSequences.1 (hTK h0) n).2 x hx, Pi.zero_apply, dist_self]
      positivity
  obtain ⟨Φ, hΦK, hTΦ, -⟩ := exists_fixedPoint_of_weighted_contraction
    h.contraction_lt_one isClosed_graphMapSequences hTK hT h0 hT0
  have hΦ (n : ℤ) : IsGraphMap γ r fun x ↦ Φ (n, x) := (mem_graphMapSequences.1 hΦK n).1
  refine ⟨fun n x ↦ Φ (n, x), hΦ, fun n ↦ ?_⟩
  rw [(hf n).image_graphOn_inter_ball h.slope_le_one h.cone_gap (hΦ n) (hA n)
    h.one_lt_expansion.le, graphOn_inj]
  intro x _
  simpa only [hT_apply, add_sub_cancel_right] using congrFun hTΦ (n + 1, x)

namespace IsInvariantFamily

/-- Each map of an invariant family is the graph transform of the preceding one. -/
theorem eqOn_graphTransform (hφ : IsInvariantFamily f γ r φ) (n : ℤ)
    (hf : IsPerturbedSplit (A n) (B n) μ lam δ r (f n)) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hexp : 0 < μ - (1 + γ) * δ) :
    EqOn (graphTransform (f n) r (φ n)) (φ (n + 1)) (ball 0 r) := by
  intro ξ hξ
  obtain ⟨x, hx, hfx⟩ := hφ.exists_apply_eq n hξ
  simpa only [hfx] using
    hf.graphTransform_eq_of_fst_eq hγ hsmall (hφ.isGraphMap n) hexp hx hξ (by rw [hfx])

/-- **Uniqueness of the invariant graphs.** Consider a sequence of perturbed split maps with uniform
constants, and a slope `γ ≤ 1` with `δ (1 + γ) ^ 2 ≤ γ (μ - λ)` and
`λ + δ (1 + γ) < μ - (1 + γ) δ`, as is the case under `RateConditions μ λ γ δ`. Two invariant
families of graphs of `γ`-Lipschitz maps for this sequence agree on the ball of radius `r`. -/
theorem eqOn (hφ : IsInvariantFamily f γ r φ) (hψ : IsInvariantFamily f γ r ψ)
    (hf : ∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n)) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ)
    (n : ℤ) : EqOn (φ n) (ψ n) (ball 0 r) := by
  have hθ : 0 ≤ lam + δ * (1 + (γ : ℝ)) := add_nonneg (hf 0).rate_nonneg (by positivity)
  have hexp := hθ.trans_lt hgap
  set κ := (lam + δ * (1 + γ)) / (μ - (1 + γ) * δ)
  have hpow (L : ℕ) : ∀ n, ∀ x ∈ ball (0 : U) r, ‖φ n x - ψ n x‖ ≤ κ ^ L * (2 * γ) * ‖x‖ := by
    induction L with
    | zero =>
      intro n x hx
      simpa using (hφ.isGraphMap n).norm_sub_apply_le (hψ.isGraphMap n) hx
    | succ L ih =>
      intro n x hx
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
      obtain ⟨u, hu, hfu⟩ := hφ.exists_apply_eq m hx
      obtain ⟨v, hv, hfv⟩ := hψ.exists_apply_eq m hx
      have := (hf m).norm_snd_sub_snd_le hγ hsmall (hφ.isGraphMap m) (hψ.isGraphMap m) hexp
        hu hv (ih m v hv) (by rw [hfu, hfv])
      rw [hfu, hfv] at this
      exact this.trans_eq (by ring)
  intro x hx
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (x := atTop) ?_ fun L ↦ hpow L n x hx))
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hθ hexp.le)
    ((div_lt_one hexp).2 hgap)).mul_const (2 * (γ : ℝ))).mul_const ‖x‖

/-- **Surjectivity of the unstable parts is necessary.** Let `U` be complete and `r > 0`. If
`(1 + γ) δ < μ - (1 + γ) δ`, as under `RateConditions`, the unstable linear parts of maps which have
an invariant family of graphs are surjective: by Riesz's lemma the ball contains points far from the
range of `A n`, and they are not the unstable components of points of the image of the graph. -/
theorem surjective [CompleteSpace U] (hφ : IsInvariantFamily f γ r φ) {n : ℤ}
    (hf : IsPerturbedSplit (A n) (B n) μ lam δ r (f n)) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hgap : (1 + γ) * δ < μ - (1 + γ) * δ)
    (hr : 0 < r) : Surjective (A n) := by
  have hd : 0 ≤ (1 + (γ : ℝ)) * δ := by positivity
  have hexp := hd.trans_lt hgap
  have hμ : 0 < μ := by linarith
  have hclosed : IsClosed ((A n).range : Set U) := by
    have hanti : AntilipschitzWith μ⁻¹.toNNReal (A n) := (A n).antilipschitz_of_bound fun x ↦ by
      rw [Real.coe_toNNReal _ (inv_pos.2 hμ).le, le_inv_mul_iff₀ hμ]
      exact hf.le_norm_apply x
    rw [LinearMap.coe_range]
    exact hanti.isClosed_range (A n).uniformContinuous
  by_contra hA
  obtain ⟨ρ, hρ, hρ₁⟩ := exists_between ((div_lt_one hexp).2 hgap)
  obtain ⟨x₀, hx₀, hdist⟩ := riesz_lemma hclosed (by simpa [Surjective] using hA) hρ₁
  have hx₀' : 0 < ‖x₀‖ := norm_pos_iff.2 fun h ↦ hx₀ (h ▸ zero_mem _)
  -- a multiple of `x₀` in the ball
  obtain ⟨c, hc, hcr⟩ : ∃ c : ℝ, 0 < c ∧ c * ‖x₀‖ < r :=
    ⟨r / 2 / ‖x₀‖, by positivity, by rw [div_mul_cancel₀ _ hx₀'.ne']; exact half_lt_self hr⟩
  have hξ : ‖c • x₀‖ = c * ‖x₀‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
  obtain ⟨x, hx, hfx⟩ := hφ.exists_apply_eq n (mem_ball_zero_iff.2 (hξ.trans_lt hcr))
  have h0 : (0 : U) ∈ ball 0 r := mem_ball_self hr
  have hx' : (μ - (1 + γ) * δ) * ‖x‖ ≤ c * ‖x₀‖ := by
    have := hf.mul_norm_sub_le_norm_fst_sub hγ hsmall (hφ.isGraphMap n) hx h0
    rwa [hfx, (hφ.isGraphMap n).map_zero, Prod.mk_zero_zero, hf.map_zero, Prod.fst_zero, sub_zero,
      sub_zero, hξ] at this
  have hA' : ‖c • x₀ - A n x‖ ≤ (1 + γ) * δ * ‖x‖ := by
    have h₁ := hf.norm_fst_sub_le _ ((hφ.isGraphMap n).mk_mem_ball hγ hx) 0 (mem_ball_self hr)
    have h₂ := mul_le_mul_of_nonneg_left ((hφ.isGraphMap n).norm_apply_le hx) δ.coe_nonneg
    simp only [hfx, hf.map_zero, Prod.fst_zero, Prod.snd_zero, map_zero, sub_zero] at h₁
    linarith
  have hfar : c * (ρ * ‖x₀‖) ≤ ‖c • x₀ - A n x‖ := by
    have : c • x₀ - A n x = c • (x₀ - A n (c⁻¹ • x)) := by
      rw [map_smul, smul_sub, smul_inv_smul₀ hc.ne']
    rw [this, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (hdist _ ⟨_, rfl⟩) hc.le
  rw [div_lt_iff₀ hexp] at hρ
  have hρ₀ : 0 < ρ := pos_of_mul_pos_left (hd.trans_lt hρ) hexp.le
  have hx₁ : 0 < ‖x‖ := by
    refine (norm_nonneg x).lt_of_ne fun h ↦ ?_
    rw [← h, mul_zero] at hA'
    exact (hfar.trans hA').not_gt (by positivity)
  have h₁ := mul_lt_mul_of_pos_right hρ hx₁
  have h₂ := mul_le_mul_of_nonneg_left hx' hρ₀.le
  linarith

/-- Every point `w` of the graph of `φ n` has a backward orbit `z` in the preceding graphs with
`‖z L‖ ≤ (μ - (1 + γ) δ)⁻¹ ^ L * ‖w‖`. This decays when `μ - (1 + γ) δ > 1`, as under
`RateConditions`. -/
theorem exists_backward (hφ : IsInvariantFamily f γ r φ)
    (hf : ∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n)) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hexp : 0 < μ - (1 + γ) * δ) {n : ℤ} {w : U × S}
    (hw : w ∈ (ball 0 r).graphOn (φ n)) :
    ∃ z : ℕ → U × S, z 0 = w ∧ (∀ L : ℕ, z L ∈ (ball 0 r).graphOn (φ (n - L))) ∧
      (∀ L : ℕ, f (n - (L + 1 : ℕ)) (z (L + 1)) = z L) ∧
      ∀ L : ℕ, ‖z L‖ ≤ (μ - (1 + γ) * δ)⁻¹ ^ L * ‖w‖ := by
  have hstep (L : ℕ) (p : (ball (0 : U) r).graphOn (φ (n - L))) :
      ∃ q : (ball (0 : U) r).graphOn (φ (n - (L + 1 : ℕ))),
        f (n - (L + 1 : ℕ)) q = p ∧ ‖(q : U × S)‖ ≤ (μ - (1 + γ) * δ)⁻¹ * ‖(p : U × S)‖ := by
    obtain ⟨p, hp⟩ := p
    have hn : n - (L : ℤ) = n - (L + 1 : ℕ) + 1 := by push_cast; ring
    rw [hn, ← hφ.image_inter] at hp
    obtain ⟨⟨q, hq, hqp⟩, -⟩ := hp
    refine ⟨⟨q, hq⟩, hqp, ?_⟩
    have h0 : (0 : U × S) ∈ (ball (0 : U) r).graphOn (φ (n - (L + 1 : ℕ))) :=
      mem_graphOn.2 ⟨mem_ball_self (pos_of_mem_ball (mem_graphOn.1 hq).1),
        (hφ.isGraphMap _).map_zero⟩
    have hle := (hf (n - (L + 1 : ℕ))).mul_norm_sub_le hγ hsmall (hφ.isGraphMap _) hq h0
    rw [(hf _).map_zero, sub_zero, sub_zero, hqp] at hle
    exact (le_inv_mul_iff₀ hexp).2 hle
  choose g hg hgn using hstep
  have hw' : w ∈ (ball (0 : U) r).graphOn (φ (n - (0 : ℕ))) := by simpa using hw
  let z : ∀ L : ℕ, (ball (0 : U) r).graphOn (φ (n - L)) :=
    fun L ↦ Nat.rec ⟨w, hw'⟩ (fun L p ↦ g L p) L
  have hz_zero : (z 0).val = w := rfl
  have hz_succ (L : ℕ) : z (L + 1) = g L (z L) := rfl
  refine ⟨fun L ↦ (z L).val, hz_zero, fun L ↦ (z L).property, fun L ↦ ?_, fun L ↦ ?_⟩
  · simp only [hz_succ]
    exact hg L (z L)
  induction L with
  | zero => simp only [hz_zero, pow_zero, one_mul, le_refl]
  | succ L ih =>
    simp only [hz_succ]
    refine (hgn L (z L)).trans ((mul_le_mul_of_nonneg_left ih (inv_pos.2 hexp).le).trans_eq ?_)
    ring

/-- **Exponential characterisation of the invariant graphs.** If a point `z 0` has a backward orbit
`z L`, `L ≥ 0`, in the box, and `‖z L‖ ≤ C / ν ^ L` for some rate `ν > λ + δ (1 + γ)`, then `z 0`
lies on the graph of `φ n`. The maps `f n` are not assumed injective. -/
theorem mem_graphOn_of_backward (hφ : IsInvariantFamily f γ r φ)
    (hf : ∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n)) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) {n : ℤ} {z : ℕ → U × S} (hz : ∀ L, z L ∈ ball 0 r)
    (hfz : ∀ L : ℕ, f (n - (L + 1 : ℕ)) (z (L + 1)) = z L) {C ν : ℝ}
    (hν : lam + δ * (1 + γ) < ν) (hC : ∀ L, ‖z L‖ ≤ C * ν⁻¹ ^ L) :
    z 0 ∈ (ball 0 r).graphOn (φ n) := by
  set θ := lam + δ * (1 + (γ : ℝ))
  have hθ : 0 ≤ θ := add_nonneg (hf 0).rate_nonneg (by positivity)
  have hν₀ : 0 < ν := hθ.trans_lt hν
  have hz₁ (L) : (z L).1 ∈ ball (0 : U) r :=
    mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt (mem_ball_zero_iff.1 (hz L)))
  -- the distance to the graphs along the stable factor grows by at most `θ` in a forward step
  have hstep (L : ℕ) : ‖(z L).2 - φ (n - L) (z L).1‖ ≤
      θ * ‖(z (L + 1)).2 - φ (n - (L + 1 : ℕ)) (z (L + 1)).1‖ := by
    obtain ⟨x, hx, hfx⟩ := hφ.exists_apply_eq (n - (L + 1 : ℕ)) (hz₁ L)
    have hv := (hf _).norm_snd_sub_le_of_fst_eq hγ hsmall (hφ.isGraphMap _) (hz (L + 1)) hx
      (by rw [hfx, hfz])
    rw [hfx, hfz] at hv
    have hn : n - (L + 1 : ℕ) + 1 = n - (L : ℤ) := by push_cast; ring
    rwa [hn] at hv
  have hpow (L : ℕ) : ‖(z 0).2 - φ n (z 0).1‖ ≤ θ ^ L * ‖(z L).2 - φ (n - L) (z L).1‖ := by
    induction L with
    | zero => simp
    | succ L ih =>
      exact (ih.trans (mul_le_mul_of_nonneg_left (hstep L) (pow_nonneg hθ L))).trans_eq (by ring)
  have hbound (L : ℕ) : ‖(z L).2 - φ (n - L) (z L).1‖ ≤ 2 * (C * ν⁻¹ ^ L) := by
    have h₁ : ‖φ (n - L) (z L).1‖ ≤ ‖z L‖ :=
      ((hφ.isGraphMap _).norm_apply_le (hz₁ L)).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (by exact_mod_cast hγ)).trans (norm_fst_le _))
    linarith [norm_sub_le (z L).2 (φ (n - L) (z L).1), norm_snd_le (z L), hC L]
  have hlim : Tendsto (fun L : ℕ ↦ 2 * C * (θ / ν) ^ L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hθ hν₀.le)
      ((div_lt_one hν₀).2 hν)).const_mul (2 * C)
  refine mem_graphOn.2 ⟨hz₁ 0, (sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' hlim fun L ↦
    ((hpow L).trans (mul_le_mul_of_nonneg_left (hbound L) (pow_nonneg hθ L))).trans_eq ?_))).symm⟩
  rw [div_pow, inv_pow]
  ring

/-- **The invariant graphs in terms of backward orbits.** Let `μ - (1 + γ) δ` be larger than
`λ + δ (1 + γ)`, as is the case under `RateConditions μ λ γ δ`. A point `w` lies on the graph of
`φ n` exactly when it has a backward orbit `z` in the box with
`‖z L‖ ≤ (μ - (1 + γ) δ)⁻¹ ^ L * ‖w‖`. -/
theorem mem_graphOn_iff (hφ : IsInvariantFamily f γ r φ)
    (hf : ∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n)) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ) {n : ℤ}
    {w : U × S} :
    w ∈ (ball 0 r).graphOn (φ n) ↔ ∃ z : ℕ → U × S, z 0 = w ∧ (∀ L, z L ∈ ball 0 r) ∧
      (∀ L : ℕ, f (n - (L + 1 : ℕ)) (z (L + 1)) = z L) ∧
      ∀ L : ℕ, ‖z L‖ ≤ (μ - (1 + γ) * δ)⁻¹ ^ L * ‖w‖ := by
  constructor
  · intro hw
    obtain ⟨z, hz0, hz, hfz, hzn⟩ := hφ.exists_backward hf hγ hsmall
      ((add_nonneg (hf 0).rate_nonneg (by positivity)).trans_lt hgap) hw
    refine ⟨z, hz0, fun L ↦ ?_, hfz, hzn⟩
    obtain ⟨x, hx, hxz⟩ := hz L
    exact hxz ▸ (hφ.isGraphMap _).mk_mem_ball hγ hx
  · rintro ⟨z, rfl, hz, hfz, hzn⟩
    exact hφ.mem_graphOn_of_backward hf hγ hsmall hz hfz hgap
      fun L ↦ (hzn L).trans_eq (mul_comm _ _)

end IsInvariantFamily

/-- **The Hadamard–Perron theorem for sequences of maps, Lipschitz form.** Let `U` and `S` be
complete. For a sequence of perturbed split maps with uniform constants and surjective unstable
linear parts `A n`, and a slope `γ` which satisfies `RateConditions μ λ γ δ` with these constants,
there is exactly one family of sets `W n` which are the graphs, over the ball of radius `r`, of
`γ`-Lipschitz maps through zero and satisfy `f n (W n) ∩ box = W (n + 1)`. -/
theorem existsUnique_invariantGraphs [CompleteSpace U] [CompleteSpace S]
    (hf : ∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n)) (hA : ∀ n, Surjective (A n))
    (h : RateConditions μ lam γ δ) :
    ∃! W : ℤ → Set (U × S), ∃ φ, IsInvariantFamily f γ r φ ∧
      ∀ n, W n = (ball 0 r).graphOn (φ n) := by
  obtain ⟨φ, hφ⟩ := exists_isInvariantFamily hf hA h
  refine ⟨fun n ↦ (ball 0 r).graphOn (φ n), ⟨φ, hφ, fun _ ↦ rfl⟩, ?_⟩
  rintro W ⟨ψ, hψ, hW⟩
  funext n
  rw [hW n, graphOn_inj]
  exact hψ.eqOn hφ hf h.slope_le_one h.cone_gap h.weighted_gap n

/-- **Thresholds for the invariant graphs.** Let `U` and `S` be complete. Whenever `max 1 λ < μ`,
every small enough slope `γ` admits a perturbation size `δ₀` such that every sequence of perturbed
split maps with rates `μ`, `λ`, surjective unstable linear parts and perturbation size `δ < δ₀`, on
a box of any radius, has exactly one family of invariant graphs of slope `γ`. The
thresholds depend on the rates only. -/
theorem exists_slope_forall_existsUnique_invariantGraphs [CompleteSpace U] [CompleteSpace S]
    (hμ : max 1 lam < μ) :
    ∃ γ₀ : ℝ≥0, 0 < γ₀ ∧ ∀ γ, 0 < γ → γ < γ₀ → ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ < δ₀,
      ∀ (A : ℤ → U →L[ℝ] U) (B : ℤ → S →L[ℝ] S) (r : ℝ) (f : ℤ → U × S → U × S),
        (∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n)) → (∀ n, Surjective (A n)) →
          ∃! W : ℤ → Set (U × S), ∃ φ, IsInvariantFamily f γ r φ ∧
            ∀ n, W n = (ball 0 r).graphOn (φ n) := by
  obtain ⟨γ₀, hγ₀, H⟩ := exists_slope_threshold hμ
  refine ⟨γ₀, hγ₀, fun γ hγ hγγ₀ ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hrates⟩ := H γ hγ hγγ₀
  exact ⟨δ₀, hδ₀, fun δ hδ _ _ _ _ hf hA ↦ existsUnique_invariantGraphs hf hA (hrates δ hδ)⟩

end TauCeti.HadamardPerron
