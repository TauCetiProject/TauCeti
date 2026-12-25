/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Dynamics.HadamardPerron.InvariantFamily
public import TauCeti.Dynamics.HadamardPerron.SlopeTransform
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.MetricSpace.WeightedContraction

/-!
# Smoothness of the invariant graphs in the Hadamard–Perron theorem

Let `f n`, for `n : ℤ`, be perturbed split maps of the box of radius `r` of `U × S` with uniform
constants, and let `φ n` be an invariant family of `γ`-Lipschitz graph maps
(`TauCeti.HadamardPerron.IsInvariantFamily`). This file proves that the maps `φ n` are `C¹` on the
ball of radius `r` when the maps `f n` are `C¹` on the box
(`TauCeti.HadamardPerron.IsInvariantFamily.contDiffOn`).

The derivatives of the maps `f n` act on the slopes of the candidate tangent planes of the graphs by
`TauCeti.HadamardPerron.slopeTransform`. This action is a contraction, so it has an invariant field
of slopes of norm at most `γ`. The deviation of `φ n` from its linearisation by this field, relative
to the distance, is at most `2 γ`, and passing from a point to its preimage in the preceding graph
shows that it is smaller by the contraction factor. So the deviation is zero to first order, and the
field consists of the derivatives of the maps `φ n`. The same argument applied to the oscillation of
the field shows that it is continuous. No uniform continuity of the derivatives of `f n` is needed,
neither on the box nor in `n`.

## Main results

* `TauCeti.HadamardPerron.IsInvariantFamily.contDiffOn`: the invariant graphs are `C¹`.
* `TauCeti.HadamardPerron.IsInvariantFamily.fderiv_eq_slopeTransform`: the derivatives of the maps
  `f n` carry the tangent planes of the graphs into each other.
* `TauCeti.HadamardPerron.IsInvariantFamily.norm_fderiv_lt`: the derivatives of the maps `φ n` have
  norm less than `γ`, if the smallness condition `δ (1 + γ) ^ 2 < γ (μ - λ)` is strict.
* `TauCeti.HadamardPerron.IsInvariantFamily.fderiv_zero_eq_zero`: if the derivative of every `f n`
  at zero is the split linear map, then the graphs are tangent to `U` at zero.

## References

* V. Climenhaga and Ya. Pesin, *Hadamard–Perron theorems and effective hyperbolicity*,
  Theorem 11.1, *Ergodic Theory and Dynamical Systems*, 2016.
  [arXiv:1303.2375](https://arxiv.org/abs/1303.2375).
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Theorem 6.2.8, Cambridge University Press, 1995.
-/

public section

open ContinuousLinearMap Filter Function Metric Set
open scoped ContDiff NNReal Topology

namespace TauCeti.HadamardPerron

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup S]
  [NormedSpace ℝ S]

section GraphMap

variable {γ : ℝ≥0} {r : ℝ} {φ : U → S}

/-- The derivative of a graph map of slope `γ` has norm at most `γ`. -/
theorem IsGraphMap.norm_fderiv_le (hφ : IsGraphMap γ r φ) {x : U} (hx : x ∈ ball 0 r) :
    ‖fderiv ℝ φ x‖ ≤ γ :=
  norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hφ.lipschitzOnWith

/-- A differentiable map through zero whose derivative has norm at most `γ` is a graph map of slope
`γ`. -/
theorem isGraphMap_of_norm_fderiv_le (hφ : DifferentiableOn ℝ φ (ball 0 r))
    (hφ' : ∀ x ∈ ball (0 : U) r, ‖fderiv ℝ φ x‖ ≤ γ) (h0 : φ 0 = 0) : IsGraphMap γ r φ :=
  ⟨(convex_ball 0 r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun _ hx ↦ hφ.differentiableAt (isOpen_ball.mem_nhds hx)) hφ', h0⟩

end GraphMap

/-- Let `Q n ξ c` be statements depending on a bound `c`, which hold for every bound `c ≥ C`. If
the statement with bound `c` at the preimage `g n ξ` implies that with every bound larger than
`κ c` at `ξ`, where `κ < 1`, then the statements hold for every positive bound. -/
private theorem forall_pos_of_step {X : Type*} {Q : ℤ → X → ℝ → Prop} {g : ℤ → X → X}
    {D : Set X} {κ C : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ : κ < 1) (hC : 0 ≤ C) (hg : ∀ n, MapsTo (g n) D D)
    (h0 : ∀ n, ∀ ξ ∈ D, ∀ c, C ≤ c → Q n ξ c)
    (hstep : ∀ n, ∀ ξ ∈ D, ∀ c c', 0 ≤ c → Q n (g n ξ) c → κ * c < c' → Q (n + 1) ξ c')
    {n : ℤ} {ξ : X} (hξ : ξ ∈ D) {c : ℝ} (hc : 0 < c) : Q n ξ c := by
  have key (L : ℕ) : ∀ n, ∀ ξ ∈ D, ∀ c, κ ^ L * C < c → Q n ξ c := by
    induction L with
    | zero => exact fun n ξ hξ c hc ↦ h0 n ξ hξ c (by simpa using hc.le)
    | succ L ih =>
      intro n ξ hξ c hc
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
      rw [pow_succ', mul_assoc] at hc
      have hd : 0 < (c - κ * (κ ^ L * C)) / 2 := half_pos (sub_pos.2 hc)
      refine hstep m ξ hξ (κ ^ L * C + (c - κ * (κ ^ L * C)) / 2) c (by positivity)
        (ih _ _ (hg m hξ) _ (lt_add_of_pos_right _ hd)) ?_
      rw [mul_add]
      linarith [mul_le_of_le_one_left hd.le hκ.le]
  have hlim : Tendsto (fun L : ℕ ↦ κ ^ L * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ₀ hκ).mul_const C
  obtain ⟨L, hL⟩ := (hlim.eventually_lt_const hc).exists
  exact key L n ξ hξ c hL

section Step

variable [CompleteSpace U] {A : U →L[ℝ] U} {B : S →L[ℝ] S} {μ lam : ℝ} {γ δ : ℝ≥0}
  {T : U × S →L[ℝ] U × S} {σ : U →L[ℝ] S}

/-- Let `σ` have norm at most `γ`. The image under `T` of a vector of the plane of `σ` plus a
vertical vector `(0, e)`, changed by an error `R`, lies at distance at most
`(λ + δ (1 + γ)) ‖e‖ + (1 + γ) ‖R‖` from the plane of the slope transform of `σ`, measured along
`S`. -/
private theorem norm_snd_sub_slopeTransform_fst_le (hT : ∀ ρ, IsPerturbedSplit A B μ lam δ ρ T)
    (hA : Surjective A) (hexp : 0 < μ - (1 + γ) * δ) (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    (hσ : ‖σ‖ ≤ γ) (u : U) (e : S) (R : U × S) :
    ‖(T (u, σ u) + T (0, e) + R).2 - slopeTransform T σ (T (u, σ u) + T (0, e) + R).1‖ ≤
      (lam + δ * (1 + γ)) * ‖e‖ + (1 + γ) * ‖R‖ := by
  set τ := slopeTransform T σ
  have hτ : ‖τ‖ ≤ γ := IsPerturbedSplit.norm_slopeTransform_le hT hexp hsmall hσ
  have hτσ : τ (T (u, σ u)).1 = (T (u, σ u)).2 :=
    slopeTransform_apply_fst ((IsPerturbedSplit.isInvertible_fst_comp_iff hT hexp hσ).2 hA) _
  have hval : (T (u, σ u) + T (0, e) + R).2 - τ (T (u, σ u) + T (0, e) + R).1 =
      ((T (0, e)).2 - τ (T (0, e)).1) + (R.2 - τ R.1) := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, hτσ]
    abel
  have hR : ‖R.2 - τ R.1‖ ≤ (1 + γ) * ‖R‖ := by
    have := (τ.le_of_opNorm_le hτ R.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le R) γ.coe_nonneg)
    linarith [norm_sub_le R.2 (τ R.1), norm_snd_le R]
  rw [hval]
  exact norm_add_le_of_le (IsPerturbedSplit.norm_snd_sub_apply_fst_le hT hτ e) hR

/-- One step of the proof of differentiability. Let `f` have derivative `T` at the point of the
graph of `φ` over `g ξ`, and let `f` send the points of the graph of `φ` over `g η` to those of the
graph of `ψ` over `η`, for `η` near `ξ`. If the deviation of `φ` from its linearisation with slope
`σ` at `g ξ` is at most `c` times the distance, then that of `ψ` at `ξ`, for the slope transform of
`σ`, is at most `c'` times the distance, for every `c'` larger than `c` times the contraction
factor. -/
private theorem eventually_norm_sub_le_step (hT : ∀ ρ, IsPerturbedSplit A B μ lam δ ρ T)
    (hA : Surjective A) (hexp : 0 < μ - (1 + γ) * δ) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hσ : ‖σ‖ ≤ γ) {f : U × S → U × S}
    {φ ψ : U → S} {g : U → U} {ξ : U} (hfT : HasFDerivAt f T (g ξ, φ (g ξ)))
    (hg : ∀ᶠ η in 𝓝 ξ, f (g η, φ (g η)) = (η, ψ η))
    (hg' : ∀ᶠ η in 𝓝 ξ, (μ - (1 + γ) * δ) * ‖g η - g ξ‖ ≤ ‖η - ξ‖) (hgc : ContinuousAt g ξ)
    (hφ : ∀ᶠ y in 𝓝 (g ξ), ‖φ y - φ (g ξ)‖ ≤ γ * ‖y - g ξ‖) {c c' : ℝ} (hc : 0 ≤ c)
    (hcσ : ∀ᶠ y in 𝓝 (g ξ), ‖φ y - φ (g ξ) - σ (y - g ξ)‖ ≤ c * ‖y - g ξ‖)
    (hcc' : (lam + δ * (1 + γ)) / (μ - (1 + γ) * δ) * c < c') :
    ∀ᶠ η in 𝓝 ξ, ‖ψ η - ψ ξ - slopeTransform T σ (η - ξ)‖ ≤ c' * ‖η - ξ‖ := by
  set m := μ - (1 + (γ : ℝ)) * δ
  set θ := lam + δ * (1 + (γ : ℝ))
  have hθ : 0 ≤ θ := add_nonneg (hT 0).rate_nonneg (by positivity)
  have hc'₀ : 0 ≤ c' := (mul_nonneg (div_nonneg hθ hexp.le) hc).trans hcc'.le
  have hγ' : 0 < 1 + (γ : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hexp] at hcc'
  -- the error allowed in the linearisation of `f`
  have hε : 0 < (c' * m - θ * c) / (1 + γ) := div_pos (sub_pos.2 hcc') hγ'
  have hφc : ContinuousAt φ (g ξ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hφ
      ?_)
    have : ContinuousAt (fun y ↦ (γ : ℝ) * ‖y - g ξ‖) (g ξ) := by fun_prop
    simpa [ContinuousAt] using this
  have hpc : ContinuousAt (fun η ↦ (g η, φ (g η))) ξ :=
    hgc.prodMk (ContinuousAt.comp (g := φ) hφc hgc)
  filter_upwards [hg, hg', hgc.eventually hφ, hgc.eventually hcσ,
    hpc.eventually (hfT.isLittleO.bound hε)] with η hη hη' hηφ hησ hηf
  have hξ := hg.self_of_nhds
  rw [hη, hξ] at hηf
  set x := g ξ
  set y := g η
  set e := φ y - φ x - σ (y - x)
  set R : U × S := (η, ψ η) - (ξ, ψ ξ) - T ((y, φ y) - (x, φ x))
  have hnorm : ‖((y, φ y) : U × S) - (x, φ x)‖ ≤ ‖y - x‖ :=
    max_le le_rfl (hηφ.trans (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hγ)))
  have hR : ‖R‖ ≤ (c' * m - θ * c) / (1 + γ) * ‖y - x‖ :=
    hηf.trans (mul_le_mul_of_nonneg_left hnorm hε.le)
  -- split the increment along the graph into a vector of the plane of `σ` and a vertical one
  have hsplit : (η, ψ η) - (ξ, ψ ξ) = T (y - x, σ (y - x)) + T (0, e) + R := by
    have : ((y, φ y) : U × S) - (x, φ x) = (y - x, σ (y - x)) + (0, e) := by
      ext <;> simp [e]
    rw [← map_add, ← this]
    simp only [R]
    abel
  have h₁ : η - ξ = (T (y - x, σ (y - x)) + T (0, e) + R).1 := congrArg Prod.fst hsplit
  have h₂ : ψ η - ψ ξ = (T (y - x, σ (y - x)) + T (0, e) + R).2 := congrArg Prod.snd hsplit
  calc ‖ψ η - ψ ξ - slopeTransform T σ (η - ξ)‖ ≤ θ * ‖e‖ + (1 + γ) * ‖R‖ := by
        rw [h₂, h₁]
        exact norm_snd_sub_slopeTransform_fst_le hT hA hexp hsmall hσ _ e R
    _ ≤ θ * (c * ‖y - x‖) + (1 + γ) * ((c' * m - θ * c) / (1 + γ) * ‖y - x‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hησ hθ) (mul_le_mul_of_nonneg_left hR hγ'.le)
    _ = c' * (m * ‖y - x‖) := by
        rw [← mul_assoc (1 + (γ : ℝ)), mul_div_cancel₀ _ hγ'.ne']
        ring
    _ ≤ c' * ‖η - ξ‖ := mul_le_mul_of_nonneg_left hη' hc'₀

/-- One step of the proof of continuity of the derivative: if a field of slopes oscillates by at
most `c` near a point, the field of slopes transformed by linear maps depending continuously on the
point oscillates by at most any `c'` larger than `c` times the contraction factor. -/
private theorem eventually_norm_slopeTransform_sub_le_step {X : Type*} [TopologicalSpace X]
    {T : X → U × S →L[ℝ] U × S} {σ : X → U →L[ℝ] S} {ξ : X} (hTc : ContinuousAt T ξ)
    (hT : ∀ᶠ η in 𝓝 ξ, ∀ ρ, IsPerturbedSplit A B μ lam δ ρ (T η))
    (hA : Surjective A) (hexp : 0 < μ - (1 + γ) * δ)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hσ : ∀ᶠ η in 𝓝 ξ, ‖σ η‖ ≤ γ) {c c' : ℝ}
    (hcσ : ∀ᶠ η in 𝓝 ξ, ‖σ η - σ ξ‖ ≤ c)
    (hcc' : (lam + δ * (1 + γ)) / (μ - (1 + γ) * δ) * c < c') :
    ∀ᶠ η in 𝓝 ξ, ‖slopeTransform (T η) (σ η) - slopeTransform (T ξ) (σ ξ)‖ ≤ c' := by
  have hTξ := hT.self_of_nhds
  have hσξ := hσ.self_of_nhds
  have hκ : 0 ≤ (lam + δ * (1 + (γ : ℝ))) / (μ - (1 + γ) * δ) :=
    div_nonneg (add_nonneg (hTξ 0).rate_nonneg (by positivity)) hexp.le
  have hcont : ContinuousAt (fun η ↦ slopeTransform (T η) (σ ξ)) ξ :=
    ContinuousAt.comp (g := fun p : (U × S →L[ℝ] U × S) × (U →L[ℝ] S) ↦ slopeTransform p.1 p.2)
      (f := fun η ↦ (T η, σ ξ))
      (continuousAt_slopeTransform ((IsPerturbedSplit.isInvertible_fst_comp_iff hTξ hexp hσξ).2 hA))
      (hTc.prodMk continuousAt_const)
  filter_upwards [hT, hσ, hcσ, hcont.eventually (closedBall_mem_nhds _ (sub_pos.2 hcc'))]
    with η hTη hση hη hη'
  rw [dist_eq_norm] at hη'
  have h := (IsPerturbedSplit.norm_slopeTransform_sub_le hTη hexp hsmall hση hσξ).trans
    (mul_le_mul_of_nonneg_left hη hκ)
  linarith [norm_sub_le_norm_sub_add_norm_sub (slopeTransform (T η) (σ η))
    (slopeTransform (T η) (σ ξ)) (slopeTransform (T ξ) (σ ξ))]

end Step

variable {A : ℤ → U →L[ℝ] U} {B : ℤ → S →L[ℝ] S} {μ lam : ℝ} {γ δ : ℝ≥0} {r : ℝ}
  {f : ℤ → U × S → U × S} {φ : ℤ → U → S}

/-- Let the linear maps `T n x`, for `x` in the ball, be perturbed split maps with uniform
constants, and let `g n` map the ball to itself. Some field of slopes of norm at most `γ` has, at
the point `ξ` and time `n + 1`, the slope which `T n (g n ξ)` makes of the slope at the point
`g n ξ` and time `n`. -/
private theorem exists_slopeField [CompleteSpace U] [CompleteSpace S]
    {T : ℤ → U → U × S →L[ℝ] U × S}
    (hT : ∀ n, ∀ x ∈ ball (0 : U) r, ∀ ρ, IsPerturbedSplit (A n) (B n) μ lam δ ρ (T n x))
    (hlam : 0 ≤ lam) (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ)
    {g : ℤ → U → U} (hg : ∀ n, MapsTo (g n) (ball 0 r) (ball 0 r)) :
    ∃ σ : ℤ → U → U →L[ℝ] S, (∀ n ξ, ‖σ n ξ‖ ≤ γ) ∧ ∀ n, ∀ ξ ∈ ball (0 : U) r,
      σ (n + 1) ξ = slopeTransform (T n (g n ξ)) (σ n (g n ξ)) := by
  classical
  have hθ : 0 ≤ lam + δ * (1 + (γ : ℝ)) := by positivity
  have hexp := hθ.trans_lt hgap
  let F (Φ : ℤ × U → U →L[ℝ] S) (p : ℤ × U) : U →L[ℝ] S :=
    if p.2 ∈ ball 0 r then
      slopeTransform (T (p.1 - 1) (g (p.1 - 1) p.2)) (Φ (p.1 - 1, g (p.1 - 1) p.2)) else 0
  let K : Set (ℤ × U → U →L[ℝ] S) := {Φ | ∀ p, ‖Φ p‖ ≤ γ}
  have hK : IsClosed K := by
    simp only [K, ofPred_forall]
    exact isClosed_iInter fun p ↦ isClosed_le (continuous_apply p).norm continuous_const
  have hFK : MapsTo F K K := by
    intro Φ hΦ p
    by_cases hp : p.2 ∈ ball 0 r
    · simp only [F, ite_eq_left hp]
      exact IsPerturbedSplit.norm_slopeTransform_le (hT _ _ (hg _ hp)) hexp hsmall (hΦ _)
    · simp only [F, ite_eq_right hp, norm_zero, NNReal.zero_le_coe]
  have hF : ∀ Φ ∈ K, ∀ Ψ ∈ K, ∀ C, (∀ p, dist (Φ p) (Ψ p) ≤ C * (1 : ℝ)) → ∀ p,
      dist (F Φ p) (F Ψ p) ≤ (lam + δ * (1 + γ)) / (μ - (1 + γ) * δ) * C * (1 : ℝ) := by
    intro Φ hΦ Ψ hΨ C hC p
    simp only [mul_one] at hC ⊢
    by_cases hp : p.2 ∈ ball 0 r
    · simp only [F, ite_eq_left hp]
      rw [dist_eq_norm]
      exact (IsPerturbedSplit.norm_slopeTransform_sub_le (hT _ _ (hg _ hp)) hexp hsmall
        (hΦ _) (hΨ _)).trans (mul_le_mul_of_nonneg_left ((dist_eq_norm _ _).symm.trans_le (hC _))
          (div_nonneg hθ hexp.le))
    · simp only [F, ite_eq_right hp, dist_self]
      exact mul_nonneg (div_nonneg hθ hexp.le) (dist_nonneg.trans (hC p))
  have h0 : (0 : ℤ × U → U →L[ℝ] S) ∈ K := fun p ↦ by simp
  obtain ⟨Φ, hΦK, hFΦ, -⟩ := exists_fixedPoint_of_weighted_contraction (w := fun _ ↦ 1) (C := γ)
    ((div_lt_one hexp).2 hgap) hK hFK hF h0 fun p ↦ by simpa using hFK h0 p
  refine ⟨fun n ξ ↦ Φ (n, ξ), fun n ξ ↦ hΦK (n, ξ), fun n ξ hξ ↦ ?_⟩
  have h := congrFun hFΦ (n + 1, ξ)
  simp only [F, ite_eq_left hξ, add_sub_cancel_right] at h
  exact h.symm

/-- A field of slopes of norm at most `γ` which is carried into itself, along maps `g n` of the
ball, by perturbed split linear maps depending continuously on the point, is continuous. -/
private theorem continuousAt_slopeField [CompleteSpace U] {T : ℤ → U → U × S →L[ℝ] U × S}
    (hT : ∀ n, ∀ x ∈ ball (0 : U) r, ∀ ρ, IsPerturbedSplit (A n) (B n) μ lam δ ρ (T n x))
    (hTc : ∀ n, ∀ x ∈ ball (0 : U) r, ContinuousAt (T n) x) (hA : ∀ n, Surjective (A n))
    (hlam : 0 ≤ lam) (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ) {g : ℤ → U → U}
    (hg : ∀ n, MapsTo (g n) (ball 0 r) (ball 0 r))
    (hgc : ∀ n, ∀ ξ ∈ ball (0 : U) r, ContinuousAt (g n) ξ) {σ : ℤ → U → U →L[ℝ] S}
    (hσγ : ∀ n ξ, ‖σ n ξ‖ ≤ γ) (hσ : ∀ n, ∀ ξ ∈ ball (0 : U) r,
      σ (n + 1) ξ = slopeTransform (T n (g n ξ)) (σ n (g n ξ))) {n : ℤ} {ξ : U}
    (hξ : ξ ∈ ball 0 r) : ContinuousAt (σ n) ξ := by
  have hθ : 0 ≤ lam + δ * (1 + (γ : ℝ)) := by positivity
  have hexp := hθ.trans_lt hgap
  have hnhds {ξ : U} (hξ : ξ ∈ ball 0 r) : ∀ᶠ η in 𝓝 ξ, η ∈ ball (0 : U) r :=
    isOpen_ball.mem_nhds hξ
  -- the oscillation of `σ n` at `ξ` is zero
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun c hc ↦ ?_
  simp only [mem_closedBall, dist_eq_norm]
  refine forall_pos_of_step (Q := fun n ξ c ↦ ∀ᶠ η in 𝓝 ξ, ‖σ n η - σ n ξ‖ ≤ c)
    (div_nonneg hθ hexp.le) ((div_lt_one hexp).2 hgap) (C := 2 * γ) (by positivity) hg
    (fun n ξ _ c hc ↦ .of_forall fun η ↦ ?_) (fun n ξ hξ c c' _ hQ hcc' ↦ ?_) hξ hc
  · exact (norm_sub_le_of_le (hσγ n η) (hσγ n ξ)).trans (by linarith)
  · have h := eventually_norm_slopeTransform_sub_le_step (A := A n) (B := B n)
      (T := fun η ↦ T n (g n η)) (σ := fun η ↦ σ n (g n η))
      (ContinuousAt.comp (hTc n _ (hg n hξ)) (hgc n ξ hξ))
      ((hnhds hξ).mono fun η hη ↦ hT n _ (hg n hη)) (hA n) hexp hsmall
      (.of_forall fun η ↦ hσγ n _) ((hgc n ξ hξ).eventually hQ) hcc'
    filter_upwards [h, hnhds hξ] with η hη hη'
    rwa [hσ n η hη', hσ n ξ hξ]

namespace IsInvariantFamily

/-- The preimages of the points of the graphs in the preceding graphs, as maps `g n` of the ball.
They expand distances by at most `(μ - (1 + γ) δ)⁻¹`. -/
private theorem exists_preimage (hφ : IsInvariantFamily f γ r φ)
    (hf : ∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n)) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hexp : 0 < μ - (1 + γ) * δ) :
    ∃ g : ℤ → U → U, ∀ n, MapsTo (g n) (ball 0 r) (ball 0 r) ∧
      (∀ ξ ∈ ball (0 : U) r, f n (g n ξ, φ n (g n ξ)) = (ξ, φ (n + 1) ξ)) ∧
      (∀ ξ ∈ ball (0 : U) r, ∀ η ∈ ball (0 : U) r,
        (μ - (1 + γ) * δ) * ‖g n η - g n ξ‖ ≤ ‖η - ξ‖) ∧
      ∀ ξ ∈ ball (0 : U) r, ContinuousAt (g n) ξ := by
  have hpre (n : ℤ) (ξ : U) : ∃ x, ξ ∈ ball (0 : U) r →
      x ∈ ball (0 : U) r ∧ f n (x, φ n x) = (ξ, φ (n + 1) ξ) := by
    by_cases hξ : ξ ∈ ball (0 : U) r
    · obtain ⟨x, hx, hfx⟩ := hφ.exists_apply_eq n hξ
      exact ⟨x, fun _ ↦ ⟨hx, hfx⟩⟩
    · exact ⟨0, fun h ↦ absurd h hξ⟩
  choose g hg using hpre
  have hlip (n : ℤ) : ∀ ξ ∈ ball (0 : U) r, ∀ η ∈ ball (0 : U) r,
      (μ - (1 + γ) * δ) * ‖g n η - g n ξ‖ ≤ ‖η - ξ‖ := by
    intro ξ hξ η hη
    have h := (hf n).mul_norm_sub_le_norm_fst_sub hγ hsmall (hφ.isGraphMap n) (hg n η hη).1
      (hg n ξ hξ).1
    rwa [(hg n η hη).2, (hg n ξ hξ).2] at h
  refine ⟨g, fun n ↦ ⟨fun ξ hξ ↦ (hg n ξ hξ).1, fun ξ hξ ↦ (hg n ξ hξ).2, hlip n, fun ξ hξ ↦ ?_⟩⟩
  have hlip' : LipschitzOnWith (μ - (1 + γ) * δ)⁻¹.toNNReal (g n) (ball 0 r) :=
    LipschitzOnWith.of_dist_le_mul fun η hη ζ hζ ↦ by
      rw [Real.coe_toNNReal _ (inv_pos.2 hexp).le, dist_eq_norm, dist_eq_norm, le_inv_mul_iff₀ hexp]
      exact hlip n ζ hζ η hη
  exact hlip'.continuousOn.continuousAt (isOpen_ball.mem_nhds hξ)

/-- The slopes of an invariant field, carried into itself by the derivatives of the maps `f n` along
the preimages `g n`, are the derivatives of the maps `φ n`. -/
private theorem hasFDerivAt_of_slopeField [CompleteSpace U] (hφ : IsInvariantFamily f γ r φ)
    {T : ℤ → U → U × S →L[ℝ] U × S}
    (hT : ∀ n, ∀ x ∈ ball (0 : U) r, ∀ ρ, IsPerturbedSplit (A n) (B n) μ lam δ ρ (T n x))
    (hfT : ∀ n, ∀ x ∈ ball (0 : U) r, HasFDerivAt (f n) (T n x) (x, φ n x))
    (hA : ∀ n, Surjective (A n)) (hγ : γ ≤ 1) (hlam : 0 ≤ lam)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ)
    {g : ℤ → U → U} (hg : ∀ n, MapsTo (g n) (ball 0 r) (ball 0 r) ∧
      (∀ ξ ∈ ball (0 : U) r, f n (g n ξ, φ n (g n ξ)) = (ξ, φ (n + 1) ξ)) ∧
      (∀ ξ ∈ ball (0 : U) r, ∀ η ∈ ball (0 : U) r,
        (μ - (1 + γ) * δ) * ‖g n η - g n ξ‖ ≤ ‖η - ξ‖) ∧
      ∀ ξ ∈ ball (0 : U) r, ContinuousAt (g n) ξ) {σ : ℤ → U → U →L[ℝ] S}
    (hσγ : ∀ n ξ, ‖σ n ξ‖ ≤ γ) (hσ : ∀ n, ∀ ξ ∈ ball (0 : U) r,
      σ (n + 1) ξ = slopeTransform (T n (g n ξ)) (σ n (g n ξ))) {n : ℤ} {ξ : U}
    (hξ : ξ ∈ ball 0 r) : HasFDerivAt (φ n) (σ n ξ) ξ := by
  have hθ : 0 ≤ lam + δ * (1 + (γ : ℝ)) := by positivity
  have hexp := hθ.trans_lt hgap
  have hnhds {ξ : U} (hξ : ξ ∈ ball 0 r) : ∀ᶠ η in 𝓝 ξ, η ∈ ball (0 : U) r :=
    isOpen_ball.mem_nhds hξ
  -- the deviation of `φ n` from its linearisation is `o(‖η - ξ‖)`
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  refine forall_pos_of_step (Q := fun n ξ c ↦
    ∀ᶠ η in 𝓝 ξ, ‖φ n η - φ n ξ - σ n ξ (η - ξ)‖ ≤ c * ‖η - ξ‖) (div_nonneg hθ hexp.le)
    ((div_lt_one hexp).2 hgap) (C := 2 * γ) (by positivity) (fun n ↦ (hg n).1)
    (fun n ξ hξ c hc ↦ ?_) (fun n ξ hξ c c' hc hQ hcc' ↦ ?_) hξ hc
  · filter_upwards [hnhds hξ] with η hη
    calc ‖φ n η - φ n ξ - σ n ξ (η - ξ)‖ ≤ γ * ‖η - ξ‖ + γ * ‖η - ξ‖ :=
          norm_sub_le_of_le ((hφ.isGraphMap n).norm_sub_le hη hξ)
            ((σ n ξ).le_of_opNorm_le (hσγ n ξ) _)
      _ = 2 * γ * ‖η - ξ‖ := by ring
      _ ≤ c * ‖η - ξ‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  · obtain ⟨hgm, hgf, hglip, hgc⟩ := hg n
    rw [hσ n ξ hξ]
    exact eventually_norm_sub_le_step (hT n _ (hgm hξ)) (hA n) hexp hγ hsmall (hσγ n _)
      (hfT n _ (hgm hξ)) ((hnhds hξ).mono hgf) ((hnhds hξ).mono (hglip ξ hξ)) (hgc ξ hξ)
      ((hnhds (hgm hξ)).mono fun y hy ↦ (hφ.isGraphMap n).norm_sub_le hy (hgm hξ)) hc hQ hcc'

/-- The derivatives of the maps of an invariant family exist and depend continuously on the
point. -/
private theorem exists_hasFDerivAt [CompleteSpace U] [CompleteSpace S]
    (hφ : IsInvariantFamily f γ r φ) (hf : ∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n))
    (hA : ∀ n, Surjective (A n)) (hγ : γ ≤ 1) (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ) (hfd : ∀ n, ContDiffOn ℝ 1 (f n) (ball 0 r)) :
    ∃ σ : ℤ → U → U →L[ℝ] S, ∀ n,
      (∀ ξ ∈ ball (0 : U) r, HasFDerivAt (φ n) (σ n ξ) ξ) ∧ ContinuousOn (σ n) (ball 0 r) := by
  have hlam := (hf 0).rate_nonneg
  have hexp := (add_nonneg hlam (by positivity)).trans_lt hgap
  have hmem (n : ℤ) {x : U} (hx : x ∈ ball 0 r) : (x, φ n x) ∈ ball (0 : U × S) r :=
    (hφ.isGraphMap n).mk_mem_ball hγ hx
  let T (n : ℤ) (x : U) : U × S →L[ℝ] U × S := fderiv ℝ (f n) (x, φ n x)
  have hfT (n : ℤ) (x : U) (hx : x ∈ ball 0 r) : HasFDerivAt (f n) (T n x) (x, φ n x) :=
    ((hfd n).differentiableOn one_ne_zero |>.differentiableAt
      (isOpen_ball.mem_nhds (hmem n hx))).hasFDerivAt
  have hT (n : ℤ) (x : U) (hx : x ∈ ball 0 r) (ρ : ℝ) :
      IsPerturbedSplit (A n) (B n) μ lam δ ρ (T n x) :=
    (hf n).of_hasFDerivAt (hmem n hx) (hfT n x hx) ρ
  have hTc (n : ℤ) (x : U) (hx : x ∈ ball 0 r) : ContinuousAt (T n) x :=
    ContinuousAt.comp (g := fderiv ℝ (f n)) (f := fun y ↦ (y, φ n y))
      (((hfd n).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
        (isOpen_ball.mem_nhds (hmem n hx)))
      (continuousAt_id.prodMk
        ((hφ.isGraphMap n).lipschitzOnWith.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)))
  obtain ⟨g, hg⟩ := hφ.exists_preimage hf hγ hsmall hexp
  obtain ⟨σ, hσγ, hσ⟩ := exists_slopeField hT hlam hsmall hgap fun n ↦ (hg n).1
  exact ⟨σ, fun n ↦ ⟨fun ξ hξ ↦
    hφ.hasFDerivAt_of_slopeField hT hfT hA hγ hlam hsmall hgap hg hσγ hσ hξ, fun ξ hξ ↦
    (continuousAt_slopeField hT hTc hA hlam hsmall hgap (fun n ↦ (hg n).1)
      (fun n ↦ (hg n).2.2.2) hσγ hσ hξ).continuousWithinAt⟩⟩

/-- **Smoothness of the invariant graphs.** Let `U` and `S` be complete, and let `f n` be perturbed
split maps with uniform constants, which are `C¹` on the box.
Suppose that the slope `γ ≤ 1` satisfies `δ (1 + γ) ^ 2 ≤ γ (μ - λ)` and
`λ + δ (1 + γ) < μ - (1 + γ) δ`, as is the case under `RateConditions μ λ γ δ`. Then the maps of an
invariant family of slope `γ` are `C¹` on the ball of radius `r`. -/
theorem contDiffOn [CompleteSpace U] [CompleteSpace S]
    (hφ : IsInvariantFamily f γ r φ) (hf : ∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n))
    (hγ : γ ≤ 1) (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ) (hfd : ∀ n, ContDiffOn ℝ 1 (f n) (ball 0 r))
    (n : ℤ) : ContDiffOn ℝ 1 (φ n) (ball 0 r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr]
    exact contDiffOn_empty
  have hA (n : ℤ) : Surjective (A n) :=
    hφ.surjective (hf n) hγ hsmall (by linarith [(hf 0).rate_nonneg]) hr
  obtain ⟨σ, hσ⟩ := hφ.exists_hasFDerivAt hf hA hγ hsmall hgap hfd
  exact fun ξ hξ ↦ (contDiffAt_one_iff.2 ⟨σ n, ball 0 r, isOpen_ball.mem_nhds hξ, (hσ n).2,
    (hσ n).1⟩).contDiffWithinAt

/-- **Invariance of the tangent planes.** If `f n` sends the point of the graph of `φ n` over `x` to
the point of the graph of `φ (n + 1)` over `ξ`, its derivative sends the tangent plane of the first
graph to the tangent plane of the second one, provided that `φ n`, `φ (n + 1)` and `f n` are
differentiable at the points concerned. -/
theorem fderiv_eq_slopeTransform [CompleteSpace U] (hφ : IsInvariantFamily f γ r φ) {n : ℤ}
    (hf : IsPerturbedSplit (A n) (B n) μ lam δ r (f n)) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hgap : (1 + γ) * δ < μ - (1 + γ) * δ) {x ξ : U}
    (hx : x ∈ ball 0 r) (hξ : ξ ∈ ball 0 r) (hxξ : f n (x, φ n x) = (ξ, φ (n + 1) ξ))
    (hfd : DifferentiableAt ℝ (f n) (x, φ n x)) (hφx : DifferentiableAt ℝ (φ n) x)
    (hφξ : DifferentiableAt ℝ (φ (n + 1)) ξ) :
    fderiv ℝ (φ (n + 1)) ξ = slopeTransform (fderiv ℝ (f n) (x, φ n x)) (fderiv ℝ (φ n) x) := by
  have hexp : 0 < μ - (1 + γ) * δ := lt_of_le_of_lt (by positivity) hgap
  have hA := hφ.surjective hf hγ hsmall hgap (pos_of_mem_ball hx)
  have hmem := (hφ.isGraphMap n).mk_mem_ball hγ hx
  rw [eq_slopeTransform_iff ((IsPerturbedSplit.isInvertible_fst_comp_iff
    (hf.of_hasFDerivAt hmem hfd.hasFDerivAt) hexp ((hφ.isGraphMap n).norm_fderiv_le hx)).2 hA)]
  have hp : HasFDerivAt (fun y ↦ f n (y, φ n y)) (fderiv ℝ (f n) (x, φ n x) ∘L
      (ContinuousLinearMap.id ℝ U).prod (fderiv ℝ (φ n) x)) x :=
    HasFDerivAt.comp x hfd.hasFDerivAt ((hasFDerivAt_id x).prodMk hφx.hasFDerivAt)
  have hfst : (f n (x, φ n x)).1 = ξ := by rw [hxξ]
  -- near `x`, the second component of `f n` along the graph is `φ (n + 1)` of the first one
  have heq : (fun y ↦ (f n (y, φ n y)).2) =ᶠ[𝓝 x] fun y ↦ φ (n + 1) (f n (y, φ n y)).1 := by
    have hcont : ContinuousAt (fun y ↦ (f n (y, φ n y)).1) x := hp.continuousAt.fst
    filter_upwards [isOpen_ball.mem_nhds hx, hcont.eventually_mem
      (isOpen_ball.mem_nhds (by rwa [hfst] : (f n (x, φ n x)).1 ∈ ball (0 : U) r))] with y hy hy'
    rw [← hφ.eqOn_graphTransform n hf hγ hsmall hexp hy',
      hf.graphTransform_eq_of_fst_eq hγ hsmall (hφ.isGraphMap n) hexp hy hy' rfl]
  have h₁ := hp.snd.unique ((HasFDerivAt.comp x (by rw [hfst]; exact hφξ.hasFDerivAt)
    hp.fst).congr_of_eventuallyEq heq)
  exact fun u ↦ (congrArg (fun L : U →L[ℝ] S ↦ L u) h₁).symm

/-- **The slopes of the invariant graphs are less than `γ`.** If the smallness condition
`δ (1 + γ) ^ 2 < γ (μ - λ)` is strict, the derivatives of the maps of an invariant family of slope
`γ`, for `C¹` maps `f n` as in `contDiffOn`, have norm less than `γ`. -/
theorem norm_fderiv_lt [CompleteSpace U] [CompleteSpace S]
    (hφ : IsInvariantFamily f γ r φ) (hf : ∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n))
    (hγ : γ ≤ 1) (hsmall : δ * (1 + γ) ^ 2 < γ * (μ - lam))
    (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ) (hfd : ∀ n, ContDiffOn ℝ 1 (f n) (ball 0 r))
    (n : ℤ) {ξ : U} (hξ : ξ ∈ ball 0 r) : ‖fderiv ℝ (φ n) ξ‖ < γ := by
  have hexp := (add_nonneg (hf 0).rate_nonneg (by positivity)).trans_lt hgap
  have hd (n : ℤ) {x : U} (hx : x ∈ ball 0 r) : DifferentiableAt ℝ (φ n) x :=
    ((hφ.contDiffOn hf hγ hsmall.le hgap hfd n).differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hx)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  obtain ⟨x, hx, hxξ⟩ := hφ.exists_apply_eq m hξ
  have hmem := (hφ.isGraphMap m).mk_mem_ball hγ hx
  have hfx : DifferentiableAt ℝ (f m) (x, φ m x) :=
    ((hfd m).differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hmem)
  rw [hφ.fderiv_eq_slopeTransform (hf m) hγ hsmall.le (by linarith [(hf 0).rate_nonneg]) hx hξ hxξ
    hfx (hd m hx) (hd _ hξ)]
  exact IsPerturbedSplit.norm_slopeTransform_lt ((hf m).of_hasFDerivAt hmem hfx.hasFDerivAt)
    hexp hsmall ((hφ.isGraphMap m).norm_fderiv_le hx)

/-- **Tangency at zero.** Let the maps `f n` be `C¹` as in `contDiffOn`. If the derivative of every
`f n` at zero is the split linear map `(x, y) ↦ (A n x, B n y)`, then the derivative at zero of
every map of the invariant family vanishes: the graphs are tangent to `U`. -/
theorem fderiv_zero_eq_zero [CompleteSpace U] [CompleteSpace S]
    (hφ : IsInvariantFamily f γ r φ) (hf : ∀ n, IsPerturbedSplit (A n) (B n) μ lam δ r (f n))
    (hγ : γ ≤ 1) (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ) (hfd : ∀ n, ContDiffOn ℝ 1 (f n) (ball 0 r))
    (hr : 0 < r) (hf0 : ∀ n, fderiv ℝ (f n) 0 = (A n).prodMap (B n)) (n : ℤ) :
    fderiv ℝ (φ n) 0 = 0 := by
  have h0 : (0 : U) ∈ ball 0 r := mem_ball_self hr
  have h0' : (0 : U × S) ∈ ball 0 r := mem_ball_self hr
  have hφ0 (n : ℤ) : ((0 : U), φ n 0) = 0 := by rw [(hφ.isGraphMap n).map_zero, Prod.mk_zero_zero]
  have hfx (n : ℤ) : DifferentiableAt ℝ (f n) 0 :=
    ((hfd n).differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds h0')
  have hd (n : ℤ) : DifferentiableAt ℝ (φ n) 0 :=
    ((hφ.contDiffOn hf hγ hsmall hgap hfd n).differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds h0)
  refine congrFun (eq_of_forall_slopeTransform_eq (T := fun n ↦ (A n).prodMap (B n))
    (fun n ρ ↦ hf0 n ▸ (hf n).of_hasFDerivAt h0' (hfx n).hasFDerivAt ρ) hsmall hgap
    (σ := fun n ↦ fderiv ℝ (φ n) 0) (τ := fun _ ↦ 0)
    (fun n ↦ (hφ.isGraphMap n).norm_fderiv_le h0) (fun _ ↦ by simp) (fun n ↦ ?_)
    fun n ↦ slopeTransform_prodMap_zero _ _) n
  have h := hφ.fderiv_eq_slopeTransform (hf n) hγ hsmall (by linarith [(hf 0).rate_nonneg]) h0 h0
    (by rw [hφ0, hφ0, (hf n).map_zero]) (by rw [hφ0]; exact hfx n) (hd n) (hd (n + 1))
  rw [hφ0, hf0] at h
  exact h.symm

end IsInvariantFamily

end TauCeti.HadamardPerron
