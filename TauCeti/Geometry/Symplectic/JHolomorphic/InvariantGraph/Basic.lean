/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Linearization
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Graphs with invariant tangent planes over a pseudoholomorphic map

Let `Ψ (z, v)` be a map of normed spaces such that `z ↦ Ψ (z, 0)` is an immersion which solves the
Cauchy–Riemann equation `df ∘ j = J ∘ df`, and let `σ` be a function with a small one-jet. Suppose
that the tangent plane of the graph `z ↦ Ψ (z, σ z)` at a point is invariant under `J`. The graph
need not solve the Cauchy–Riemann equation: its defect is a linear map with values in its tangent
plane. This plane is close to that of `z ↦ Ψ (z, 0)`, so the defect is almost annihilated by any
linear maps `Q z` which vanish on the tangent planes of `z ↦ Ψ (z, 0)`. On the other hand the defect
is a `C¹` function of the one-jet of `σ` which vanishes for `σ = 0`, and its derivative there is the
linearized Cauchy–Riemann operator in the direction of `ξ z = ∂_v Ψ (z, 0) (σ z)`. Hence `Q` applied
to the linearized operator on `ξ` is bounded by a small multiple of the one-jet of `σ`
(`TauCeti.eventually_norm_comp_cauchyRiemannLinearization_le`).

## Main results

* `TauCeti.eventually_norm_comp_cauchyRiemannLinearization_le`: graphs with invariant tangent planes
  almost solve the linearized equation in the directions transverse to `z ↦ Ψ (z, 0)`.
* `TauCeti.exists_pos_eventually_norm_add_norm_fderiv_le`: the one-jet of `σ` is controlled by that
  of `z ↦ A z (σ z)`, for a `C¹` family `A` of injective linear maps.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

open Filter Set ContinuousLinearMap
open scoped Topology

namespace TauCeti

variable {U V G W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative at `z` of the graph `y ↦ Ψ (y, σ y)` of a function with `σ z = v` and
derivative `a` at `z`, as a function of the one-jet `(z, v, a)`. -/
private noncomputable def graphFDeriv (Ψ : U × G → V) (q : U × G × (U →L[ℝ] G)) : U →L[ℝ] V :=
  (fderiv ℝ Ψ (q.1, q.2.1)).comp (inl ℝ U G + (inr ℝ U G).comp q.2.2)

/-- The Cauchy–Riemann defect of the graph of a function, as a function of its one-jet. -/
private noncomputable def graphDefect (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (Ψ : U × G → V)
    (q : U × G × (U →L[ℝ] G)) : U →L[ℝ] V :=
  (graphFDeriv Ψ q).comp j - (J (Ψ (q.1, q.2.1))).comp (graphFDeriv Ψ q)

private theorem fderiv_graph {Ψ : U × G → V} {σ : U → G} {z : U}
    (hΨ : DifferentiableAt ℝ Ψ (z, σ z)) (hσ : DifferentiableAt ℝ σ z) :
    fderiv ℝ (fun y ↦ Ψ (y, σ y)) z = graphFDeriv Ψ (z, σ z, fderiv ℝ σ z) := by
  refine (hΨ.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hσ.hasFDerivAt)).fderiv.trans ?_
  ext w
  simp [graphFDeriv, ← map_add]

private theorem cauchyRiemannOperator_graph {j : U →L[ℝ] U} {J : V → V →L[ℝ] V}
    {Ψ : U × G → V} {σ : U → G} {z : U}
    (hΨ : DifferentiableAt ℝ Ψ (z, σ z)) (hσ : DifferentiableAt ℝ σ z) :
    cauchyRiemannOperator j J (fun y ↦ Ψ (y, σ y)) z =
      graphDefect j J Ψ (z, σ z, fderiv ℝ σ z) := by
  ext w
  simp only [cauchyRiemannOperator_apply, fderiv_graph hΨ hσ, graphDefect, sub_apply, comp_apply]

private theorem contDiffAt_graphFDeriv {Ψ : U × G → V} {q : U × G × (U →L[ℝ] G)}
    (hΨ : ContDiffAt ℝ 2 Ψ (q.1, q.2.1)) : ContDiffAt ℝ 1 (graphFDeriv Ψ) q := by
  have h1 : ContDiffAt ℝ 1 (fun q : U × G × (U →L[ℝ] G) ↦ fderiv ℝ Ψ (q.1, q.2.1)) q :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).comp q
      (contDiffAt_fst.prodMk (contDiffAt_fst.comp q contDiffAt_snd))
  exact h1.clm_comp (contDiffAt_const.add
    (contDiffAt_const.clm_comp (contDiffAt_snd.comp q contDiffAt_snd)))

private theorem contDiffAt_graphDefect (j : U →L[ℝ] U) {J : V → V →L[ℝ] V} {Ψ : U × G → V}
    {q : U × G × (U →L[ℝ] G)} (hΨ : ContDiffAt ℝ 2 Ψ (q.1, q.2.1))
    (hJ : ContDiffAt ℝ 1 J (Ψ (q.1, q.2.1))) : ContDiffAt ℝ 1 (graphDefect j J Ψ) q := by
  have h1 := contDiffAt_graphFDeriv hΨ
  have h2 : ContDiffAt ℝ 1 (fun q : U × G × (U →L[ℝ] G) ↦ J (Ψ (q.1, q.2.1))) q :=
    ContDiffAt.comp q hJ ((hΨ.of_le (by norm_num)).comp q
      (contDiffAt_fst.prodMk (contDiffAt_fst.comp q contDiffAt_snd)))
  exact (h1.clm_comp contDiffAt_const).sub (h2.clm_comp h1)

/-- The derivative at `t = 0` of the defect of the one-jets `(z, t v, t a)`. -/
private theorem hasDerivAt_graphDefect_smul (j : U →L[ℝ] U) {J : V → V →L[ℝ] V} {Ψ : U × G → V}
    {z : U} (hΨ : ContDiffAt ℝ 2 Ψ (z, 0)) (hJ : ContDiffAt ℝ 1 J (Ψ (z, 0))) (v : G)
    (a : U →L[ℝ] G) :
    HasDerivAt (fun t : ℝ ↦ graphDefect j J Ψ (z, t • v, t • a))
      (fderiv ℝ (graphDefect j J Ψ) (z, 0, 0) (0, v, a)) 0 := by
  have hE : DifferentiableAt ℝ (graphDefect j J Ψ) (z, 0, 0) :=
    (contDiffAt_graphDefect j hΨ hJ).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun t : ℝ ↦ ((z, t • v, t • a) : U × G × (U →L[ℝ] G))) (0, v, a) 0 := by
    simpa using HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) z)
      (HasDerivAt.prodMk ((hasDerivAt_id (0 : ℝ)).smul_const v)
        ((hasDerivAt_id (0 : ℝ)).smul_const a))
  refine HasFDerivAt.comp_hasDerivAt (l := graphDefect j J Ψ) (0 : ℝ) ?_ hline
  simpa using hE.hasFDerivAt

/-- The derivative at `t = 0` of the family of graphs `y ↦ Ψ (y, t σ y)`. -/
private theorem fderiv_smul_graph_eventuallyEq {Ψ : U × G → V} {z : U}
    (hΨ : ContDiffAt ℝ 2 Ψ (z, 0)) (σ : U → G) :
    (fun y ↦ fderiv ℝ (fun t : ℝ ↦ Ψ (y, t • σ y)) 0 1) =ᶠ[𝓝 z]
      fun y ↦ fderiv ℝ Ψ (y, 0) (0, σ y) := by
  have hc : Tendsto (fun y : U ↦ (y, (0 : G))) (𝓝 z) (𝓝 (z, 0)) :=
    (by fun_prop : Continuous fun y : U ↦ (y, (0 : G))).tendsto z
  filter_upwards [hc.eventually ((hΨ.eventually (by simp)).mono
    fun _ h ↦ h.differentiableAt (by norm_num))] with y hy
  have hl : HasDerivAt (fun t : ℝ ↦ ((y, t • σ y) : U × G)) (0, σ y) 0 := by
    simpa using HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) y)
      ((hasDerivAt_id (0 : ℝ)).smul_const (σ y))
  have : HasDerivAt (fun t : ℝ ↦ Ψ (y, t • σ y)) (fderiv ℝ Ψ (y, 0) (0, σ y)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := Ψ) (0 : ℝ) ?_ hl
    simpa using hy.hasFDerivAt
  simpa using this.deriv

/-- The derivative of the defect of a graph in the direction of the one-jet of `σ`, at the zero
section, is the linearization of the Cauchy–Riemann defect of `y ↦ Ψ (y, 0)` in the direction of
the vector field `y ↦ ∂_v Ψ (y, 0) (σ y)`. -/
private theorem fderiv_graphDefect_apply (j : U →L[ℝ] U) {J : V → V →L[ℝ] V} {Ψ : U × G → V}
    {σ : U → G} {z : U} (hΨ : ContDiffAt ℝ 2 Ψ (z, 0)) (hJ : ContDiffAt ℝ 1 J (Ψ (z, 0)))
    (hσ : ContDiffAt ℝ 2 σ z) :
    fderiv ℝ (graphDefect j J Ψ) (z, 0, 0) (0, σ z, fderiv ℝ σ z) =
      cauchyRiemannLinearization j J (fun y ↦ Ψ (y, 0))
        (fun y ↦ fderiv ℝ Ψ (y, 0) (0, σ y)) z := by
  have hσd : DifferentiableAt ℝ σ z := hσ.differentiableAt (by norm_num)
  -- The family of graphs `t ↦ Ψ (·, t σ)`.
  set u : ℝ → U → V := fun t y ↦ Ψ (y, t • σ y)
  have hu : ContDiffAt ℝ 2 (Function.uncurry u) (0, z) := by
    have hin : ContDiffAt ℝ 2 (fun p : ℝ × U ↦ (p.2, p.1 • σ p.2)) (0, z) :=
      contDiffAt_snd.prodMk (contDiffAt_fst.smul (hσ.comp (0, z) contDiffAt_snd))
    refine ContDiffAt.comp (0, z) (g := Ψ) ?_ hin
    simpa using hΨ
  have hJd : DifferentiableAt ℝ (Function.uncurry fun _ : ℝ ↦ J) (0, u 0 z) := by
    have : DifferentiableAt ℝ J (u 0 z) := by simpa [u] using hJ.differentiableAt (by norm_num)
    exact this.comp ((0 : ℝ), u 0 z) differentiableAt_snd
  -- The defect of the family at `z` is the defect of the one-jets `(z, t σ z, t dσ z)`.
  have hfam : (fun t : ℝ ↦ cauchyRiemannOperator j J (u t) z) =ᶠ[𝓝 0]
      fun t ↦ graphDefect j J Ψ (z, t • σ z, t • fderiv ℝ σ z) := by
    have hc : Tendsto (fun t : ℝ ↦ (z, t • σ z)) (𝓝 0) (𝓝 (z, (0 : G))) := by
      have : Continuous fun t : ℝ ↦ (z, t • σ z) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually ((hΨ.eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt (by norm_num))] with t ht
    have h := cauchyRiemannOperator_graph (j := j) (J := J) (σ := fun y ↦ t • σ y) ht
      (hσd.const_smul t)
    rwa [fderiv_fun_const_smul hσd] at h
  have hfd := ((hasDerivAt_graphDefect_smul j hΨ hJ (σ z) (fderiv ℝ σ z)).congr_of_eventuallyEq
    hfam).hasFDerivAt.fderiv
  have hdir := fderiv_smul_graph_eventuallyEq hΨ σ
  have hu0 : u 0 = fun y ↦ Ψ (y, 0) := by simp [u]
  ext v
  have h := fderiv_cauchyRiemannOperator_apply j (fun _ : ℝ ↦ J) u 0 z hu hJd 1 v
  rw [hfd] at h
  simp only [toSpanSingleton_apply, one_smul, fderiv_const_apply, zero_apply, sub_zero] at h
  rw [h, hu0]
  simp only [cauchyRiemannLinearization_apply, u, hdir.fderiv_eq, hdir.eq_of_nhds]

/-- The derivative of a `C¹` function is close to its value at a point. -/
private theorem eventually_norm_fderiv_sub_lt {f : V → W} {x : V} (hf : ContDiffAt ℝ 1 f x)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y - fderiv ℝ f x‖ < η :=
  (tendsto_iff_norm_sub_tendsto_zero.1
    (hf.fderiv_right (m := 0) (by norm_num)).continuousAt).eventually (gt_mem_nhds hη)

/-- A bound below for a linear map persists, with twice the constant, for nearby linear maps. -/
private theorem norm_le_two_mul_of_norm_sub_le {T₀ T : U →L[ℝ] V} {K δ : ℝ} (hK : 0 ≤ K)
    (hlow : ∀ k, ‖k‖ ≤ K * ‖T₀ k‖) (hT : ‖T - T₀‖ ≤ δ) (hKδ : K * δ ≤ 1 / 2) (k : U) :
    ‖k‖ ≤ 2 * K * ‖T k‖ := by
  have h2 : ‖(T - T₀) k‖ ≤ δ * ‖k‖ := (le_opNorm _ _).trans (by gcongr)
  have h3 := norm_sub_norm_le (T₀ k) (T k)
  rw [← norm_neg (T₀ k - T k), neg_sub, ← sub_apply] at h3
  have h4 : K * ‖T₀ k‖ ≤ K * (‖T k‖ + δ * ‖k‖) := by gcongr; linarith
  nlinarith [hlow k, norm_nonneg k]

/-- If the range of `D` lies in that of `T`, and `Q` vanishes on the range of a linear map `T'`
close to `T`, then `Q ∘ D` is small in comparison with `D`. -/
private theorem norm_comp_le_of_range_subset {T₀ T T' D : U →L[ℝ] V} {Q : V →L[ℝ] W} {K δ : ℝ}
    (hK : 0 ≤ K) (hlow : ∀ k, ‖k‖ ≤ K * ‖T₀ k‖) (hT : ‖T - T₀‖ ≤ δ) (hT' : ‖T' - T₀‖ ≤ δ)
    (hKδ : K * δ ≤ 1 / 2) (hD : range D ⊆ range T) (hQ : Q.comp T' = 0) :
    ‖Q.comp D‖ ≤ ‖Q‖ * (2 * δ * (2 * K * ‖D‖)) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hT
  have hTT : ‖T - T'‖ ≤ 2 * δ := by
    have := norm_sub_le_norm_sub_add_norm_sub T T₀ T'
    rw [norm_sub_rev T₀] at this
    linarith
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  obtain ⟨k, hk⟩ := hD ⟨w, rfl⟩
  have hk1 : ‖k‖ ≤ 2 * K * (‖D‖ * ‖w‖) := by
    refine (norm_le_two_mul_of_norm_sub_le hK hlow hT hKδ k).trans ?_
    rw [hk]
    gcongr
    exact le_opNorm _ _
  have hQT : Q (D w) = Q ((T - T') k) := by
    have : Q (T' k) = 0 := congrArg (fun L : U →L[ℝ] W ↦ L k) hQ
    rw [sub_apply, map_sub, this, sub_zero, hk]
  calc ‖Q.comp D w‖ = ‖Q ((T - T') k)‖ := by rw [comp_apply, hQT]
    _ ≤ ‖Q‖ * (2 * δ * (2 * K * (‖D‖ * ‖w‖))) := by
      refine (le_opNorm _ _).trans ?_
      gcongr
      exact (le_opNorm _ _).trans (by gcongr)
    _ = _ := by ring

omit [NormedSpace ℝ G] in
/-- Let `T` and `Q` be continuous families of linear maps such that `T (z₀, 0)` is injective. Near
`(z₀, 0)`, if `Q z` vanishes on the range of `T (z, 0)`, then `Q z ∘ D` is small in comparison with
`D` for the linear maps `D` whose range lies in that of `T (z, p)`. -/
private theorem eventually_norm_comp_le_of_range_subset [FiniteDimensional ℝ U]
    {T : U × G → U →L[ℝ] V} {Q : U → V →L[ℝ] W} {z₀ : U} (hT : ContinuousAt T (z₀, 0))
    (hinj : Function.Injective (T (z₀, 0))) (hQ : ContinuousAt Q z₀) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ q : U × G in 𝓝 (z₀, 0), (Q q.1).comp (T (q.1, 0)) = 0 → ∀ D : U →L[ℝ] V,
      range D ⊆ range (T q) → ‖(Q q.1).comp D‖ ≤ c * ‖D‖ := by
  obtain ⟨K, hK, hKT⟩ := (T (z₀, 0)).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := hK
  set C : ℝ := ‖Q z₀‖ + 1
  have hC : 0 < C := by positivity
  set δ : ℝ := min (1 / (2 * K)) (c / (4 * K * C))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hKδ : K * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) hK'.le).trans_eq
    (by field_simp)
  have hCδ : C * (2 * δ * (2 * K)) ≤ c := by
    calc C * (2 * δ * (2 * K)) ≤ C * (2 * (c / (4 * K * C)) * (2 * K)) := by
          gcongr; exact min_le_right _ _
      _ = c := by field_simp; ring
  have hbase : Tendsto (fun q : U × G ↦ ((q.1, 0) : U × G)) (𝓝 (z₀, 0)) (𝓝 (z₀, 0)) :=
    (by fun_prop : Continuous fun q : U × G ↦ ((q.1, 0) : U × G)).tendsto (z₀, 0)
  have hTq := Metric.tendsto_nhds.1 hT.tendsto δ hδ
  filter_upwards [hTq, hbase.eventually hTq, (continuous_fst.tendsto (z₀, (0 : G))).eventually
    (Metric.tendsto_nhds.1 hQ.tendsto 1 one_pos)] with q h1 h2 h3 hQ0 D hD
  rw [dist_eq_norm] at h1 h2 h3
  have hQC : ‖Q q.1‖ ≤ C := by linarith [norm_le_norm_add_norm_sub' (Q q.1) (Q z₀)]
  calc ‖(Q q.1).comp D‖ ≤ ‖Q q.1‖ * (2 * δ * (2 * K * ‖D‖)) :=
        norm_comp_le_of_range_subset hK'.le (fun k ↦ by simpa using hKT.le_mul_dist k 0) h1.le
          h2.le hKδ hD hQ0
    _ ≤ C * (2 * δ * (2 * K * ‖D‖)) := by gcongr
    _ = C * (2 * δ * (2 * K)) * ‖D‖ := by ring
    _ ≤ c * ‖D‖ := by gcongr

/-- A `C¹` function `E` of `(z, p)` with `E (z, 0) = 0` is, near `(z₀, 0)`, bounded by a constant
times `‖p‖`, and approximated by its partial derivative at `(z, 0)` up to `η ‖p‖`. -/
private theorem eventually_norm_fderiv_sub_le_of_apply_zero {E : U × G → V} {z₀ : U}
    (hE : ContDiffAt ℝ 1 E (z₀, 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : U × G in 𝓝 (z₀, 0), E (q.1, 0) = 0 →
      ‖fderiv ℝ E (q.1, 0) (0, q.2) - E q‖ ≤ 2 * η * ‖q.2‖ ∧
        ‖E q‖ ≤ (‖fderiv ℝ E (z₀, 0)‖ + η) * ‖q.2‖ := by
  set E' := fderiv ℝ E (z₀, 0)
  have hbase : Tendsto (fun q : U × G ↦ ((q.1, 0) : U × G)) (𝓝 (z₀, 0)) (𝓝 (z₀, 0)) :=
    (by fun_prop : Continuous fun q : U × G ↦ ((q.1, 0) : U × G)).tendsto (z₀, 0)
  have hstrict := (hE.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.def hη
  filter_upwards [(tendsto_id.prodMk_nhds hbase).eventually hstrict,
    hbase.eventually (eventually_norm_fderiv_sub_lt hE hη)] with ⟨z, p⟩ hEs hE1 h0
  simp only [id_eq] at hEs hE1 h0 ⊢
  have hr : ‖((0, p) : U × G)‖ = ‖p‖ := by simp [Prod.norm_def]
  have hEr : ‖E (z, p) - E' (0, p)‖ ≤ η * ‖p‖ := by
    rw [h0, sub_zero, Prod.mk_sub_mk, sub_self, sub_zero, hr] at hEs
    exact hEs
  have hEz : ‖fderiv ℝ E (z, 0) (0, p) - E' (0, p)‖ ≤ η * ‖p‖ := by
    rw [← sub_apply, ← hr]
    exact (le_opNorm _ _).trans (by gcongr)
  constructor
  · have := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ E (z, 0) (0, p)) (E' (0, p)) (E (z, p))
    rw [norm_sub_rev (E' (0, p))] at this
    linarith
  · have h1 : ‖E' (0, p)‖ ≤ ‖E'‖ * ‖p‖ := hr ▸ le_opNorm E' (0, p)
    have h3 := norm_le_norm_add_norm_sub' (E (z, p)) (E' (0, p))
    linarith

/-- The combination of the two estimates of `TauCeti.eventually_norm_fderiv_sub_le_of_apply_zero`
and `TauCeti.eventually_norm_comp_le_of_range_subset`. -/
private theorem norm_comp_le_of_norm_sub_le {Q : V →L[ℝ] W} {D D' : U →L[ℝ] V} {B C ε n N : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hB : 0 < B) (hQ : ‖Q‖ ≤ C)
    (hQD : ‖Q.comp D‖ ≤ ε / (2 * B) * ‖D‖)
    (hD' : ‖D' - D‖ ≤ 2 * min 1 (ε / (4 * C)) * n) (hD : ‖D‖ ≤ B * n) (hn : n ≤ N) :
    ‖Q.comp D'‖ ≤ ε * N := by
  have hn0 : 0 ≤ n := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hD) hB
  calc ‖Q.comp D'‖ = ‖Q.comp (D' - D) + Q.comp D‖ := by rw [comp_sub, sub_add_cancel]
    _ ≤ C * (2 * (ε / (4 * C)) * n) + ε / (2 * B) * (B * n) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (hQD.trans (by gcongr)))
        refine (opNorm_comp_le _ _).trans ?_
        gcongr
        exact hD'.trans (by gcongr; exact min_le_right _ _)
    _ = ε * n := by field_simp; ring
    _ ≤ ε * N := by gcongr

/-- The regularity of `Ψ` and `J` at the base point holds at the nearby points of the zero
section. -/
private theorem eventually_contDiffAt_zero {J : V → V →L[ℝ] V} {Ψ : U × G → V} {z₀ : U}
    (hΨ : ContDiffAt ℝ 2 Ψ (z₀, 0)) (hJ : ContDiffAt ℝ 1 J (Ψ (z₀, 0))) :
    ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 Ψ (z, 0) ∧ ContDiffAt ℝ 1 J (Ψ (z, 0)) := by
  have hc : Tendsto (fun z : U ↦ (z, (0 : G))) (𝓝 z₀) (𝓝 (z₀, 0)) :=
    (by fun_prop : Continuous fun z : U ↦ (z, (0 : G))).tendsto z₀
  exact (hc.eventually (hΨ.eventually (by simp))).and
    ((hΨ.continuousAt.tendsto.comp hc).eventually (hJ.eventually (by simp)))

/-- **Graphs with invariant tangent planes almost solve the linearized equation.** Let `Ψ (z, v)` be
a `C²` function of a point `z` and a vertical variable `v` such that `z ↦ Ψ (z, 0)` is an immersion
at `z₀` and solves the Cauchy–Riemann equation `df ∘ j = J ∘ df` near `z₀`, and let `Q z` be linear
maps which vanish on the tangent planes of `z ↦ Ψ (z, 0)`. For every `ε > 0`, if the one-jet of a
function `σ` at `z` is close enough to `(z₀, 0, 0)`, and the tangent plane at `z` of the graph
`y ↦ Ψ (y, σ y)` is `J`-invariant, then the linearized Cauchy–Riemann operator of `z ↦ Ψ (z, 0)`
on the vector field `y ↦ ∂_v Ψ (y, 0) (σ y)`, followed by `Q z`, is bounded at `z` by `ε` times the
one-jet of `σ`. -/
theorem eventually_norm_comp_cauchyRiemannLinearization_le [FiniteDimensional ℝ U]
    (j : U →L[ℝ] U) {J : V → V →L[ℝ] V} {Ψ : U × G → V} {Q : U → V →L[ℝ] W} {z₀ : U}
    (hΨ : ContDiffAt ℝ 2 Ψ (z₀, 0)) (hJ : ContDiffAt ℝ 1 J (Ψ (z₀, 0)))
    (hinj : Function.Injective (fderiv ℝ (fun z ↦ Ψ (z, 0)) z₀))
    (hhol : ∀ᶠ z in 𝓝 z₀, cauchyRiemannOperator j J (fun z ↦ Ψ (z, 0)) z = 0)
    (hQ : ContinuousAt Q z₀)
    (hQ0 : ∀ᶠ z in 𝓝 z₀, (Q z).comp (fderiv ℝ (fun z ↦ Ψ (z, 0)) z) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : U × G × (U →L[ℝ] G) in 𝓝 (z₀, 0, 0), ∀ σ : U → G, ContDiffAt ℝ 2 σ q.1 →
      σ q.1 = q.2.1 → fderiv ℝ σ q.1 = q.2.2 →
      MapsTo (J (Ψ (q.1, σ q.1))) (range (fderiv ℝ (fun z ↦ Ψ (z, σ z)) q.1))
        (range (fderiv ℝ (fun z ↦ Ψ (z, σ z)) q.1)) →
      ‖(Q q.1).comp (cauchyRiemannLinearization j J (fun z ↦ Ψ (z, 0))
        (fun z ↦ fderiv ℝ Ψ (z, 0) (0, σ z)) q.1)‖ ≤ ε * (‖σ q.1‖ + ‖fderiv ℝ σ q.1‖) := by
  set T := graphFDeriv Ψ
  set E := graphDefect j J Ψ
  -- Along the zero section `T` is the derivative of `Ψ (·, 0)` and the defect vanishes.
  have hT0 {z : U} (hz : DifferentiableAt ℝ Ψ (z, 0)) :
      fderiv ℝ (fun z ↦ Ψ (z, 0)) z = T (z, 0, 0) := by
    simpa using fderiv_graph (σ := fun _ ↦ (0 : G)) hz (differentiableAt_const _)
  have hE0 {z : U} (hz : DifferentiableAt ℝ Ψ (z, 0)) :
      cauchyRiemannOperator j J (fun z ↦ Ψ (z, 0)) z = E (z, 0, 0) := by
    simpa using cauchyRiemannOperator_graph (j := j) (J := J) (σ := fun _ ↦ (0 : G)) hz
      (differentiableAt_const _)
  rw [hT0 (hΨ.differentiableAt (by norm_num))] at hinj
  -- The constants of the estimate.
  set B : ℝ := ‖fderiv ℝ E (z₀, 0)‖ + 1
  set C : ℝ := ‖Q z₀‖ + 1
  have hB : 0 < B := by positivity
  have hC : 0 < C := by positivity
  have hη : 0 < min 1 (ε / (4 * C)) := lt_min one_pos (by positivity)
  have hfst : Tendsto (fun q : U × G × (U →L[ℝ] G) ↦ q.1) (𝓝 (z₀, 0, 0)) (𝓝 z₀) :=
    continuous_fst.tendsto _
  have hΨd : ∀ᶠ q : U × G × (U →L[ℝ] G) in 𝓝 (z₀, 0, 0), DifferentiableAt ℝ Ψ (q.1, q.2.1) :=
    ((by fun_prop : Continuous fun q : U × G × (U →L[ℝ] G) ↦ (q.1, q.2.1)).tendsto
      (z₀, 0, 0)).eventually
      ((hΨ.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by norm_num))
  filter_upwards [eventually_norm_comp_le_of_range_subset
      (contDiffAt_graphFDeriv (q := (z₀, 0, 0)) hΨ).continuousAt hinj hQ
      (by positivity : 0 < ε / (2 * B)),
    eventually_norm_fderiv_sub_le_of_apply_zero
      (contDiffAt_graphDefect (q := (z₀, 0, 0)) j hΨ hJ) hη,
    hfst.eventually (eventually_contDiffAt_zero hΨ hJ), hΨd, hfst.eventually hhol,
    hfst.eventually hQ0, hfst.eventually (Metric.tendsto_nhds.1 hQ.tendsto 1 one_pos)]
    with ⟨z, v, a⟩ hQD hEq hz hΨq hholz hQz hQ1 σ hσ hσ0 hσ1 hmaps
  simp only at hσ0 hσ1 hmaps hz hΨq hholz hQz hQ1 hσ ⊢
  subst hσ0 hσ1
  have hΨz : DifferentiableAt ℝ Ψ (z, 0) := hz.1.differentiableAt (by norm_num)
  rw [fderiv_graph hΨq (hσ.differentiableAt (by norm_num))] at hmaps
  obtain ⟨hdiff, hEB⟩ := hEq ((hE0 hΨz).symm.trans hholz)
  -- By invariance the defect takes values in the tangent plane of the graph.
  have hQE := hQD (by rw [← hQz, hT0 hΨz]; rfl) (E (z, σ z, fderiv ℝ σ z)) <| by
    rintro _ ⟨w, rfl⟩
    obtain ⟨k, hk⟩ := hmaps ⟨w, rfl⟩
    exact ⟨j w - k, by rw [map_sub, hk]; simp [E, graphDefect]⟩
  rw [← fderiv_graphDefect_apply j hz.1 hz.2 hσ]
  rw [dist_eq_norm] at hQ1
  exact norm_comp_le_of_norm_sub_le hε hC hB (by linarith [norm_le_norm_add_norm_sub' (Q z) (Q z₀)])
    hQE hdiff (hEB.trans (by simp only [B]; gcongr; exact min_le_left _ _))
      (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **A smooth family of injective linear maps controls one-jets.** If `A z₀` is injective and `A`
is `C¹` at `z₀`, then near `z₀` the one-jet of a function `σ` is bounded by a constant times the
one-jet of `z ↦ A z (σ z)`. -/
theorem exists_pos_eventually_norm_add_norm_fderiv_le [FiniteDimensional ℝ G]
    {A : U → G →L[ℝ] W} {z₀ : U} (hA : ContDiffAt ℝ 1 A z₀) (hinj : Function.Injective (A z₀)) :
    ∃ C > 0, ∀ᶠ z in 𝓝 z₀, ∀ σ : U → G, DifferentiableAt ℝ σ z →
      ‖σ z‖ + ‖fderiv ℝ σ z‖ ≤ C * (‖A z (σ z)‖ + ‖fderiv ℝ (fun y ↦ A y (σ y)) z‖) := by
  obtain ⟨K, hK, hKA⟩ := (A z₀).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have _ : (0 : ℝ) < K := hK
  set B : ℝ := ‖fderiv ℝ A z₀‖ + 1
  have _ : 0 < B := by positivity
  refine ⟨2 * K + 2 * K * (B * (2 * K)), by positivity, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hA.continuousAt.tendsto (1 / (2 * K)) (by positivity),
    eventually_norm_fderiv_sub_lt hA one_pos, hA.eventually (by simp)] with z hz hz1 hAz σ hσ
  -- `A z` is bounded below uniformly in `z`.
  rw [dist_eq_norm] at hz
  have hlow (v : G) : ‖v‖ ≤ 2 * K * ‖A z v‖ :=
    norm_le_two_mul_of_norm_sub_le (δ := 1 / (2 * K)) (NNReal.coe_nonneg K)
      (fun k ↦ by simpa using hKA.le_mul_dist k 0) hz.le (le_of_eq (by field_simp)) v
  have hBz : ‖fderiv ℝ A z‖ ≤ B := by
    have := norm_le_norm_add_norm_sub' (fderiv ℝ A z) (fderiv ℝ A z₀)
    linarith
  set a : ℝ := ‖A z (σ z)‖
  set b : ℝ := ‖fderiv ℝ (fun y ↦ A y (σ y)) z‖
  have hd : ‖fderiv ℝ σ z‖ ≤ 2 * K * (b + B * (2 * K * a)) := by
    refine opNorm_le_bound _ (by positivity) fun w ↦ (hlow _).trans ?_
    have h : A z (fderiv ℝ σ z w) =
        fderiv ℝ (fun y ↦ A y (σ y)) z w - fderiv ℝ A z w (σ z) := by
      rw [fderiv_clm_apply (hAz.differentiableAt one_ne_zero) hσ]
      simp
    have h1 : ‖A z (fderiv ℝ σ z w)‖ ≤ (b + B * (2 * K * a)) * ‖w‖ := by
      rw [h]
      calc _ ≤ b * ‖w‖ + B * ‖w‖ * (2 * K * a) :=
            (norm_sub_le _ _).trans (add_le_add (le_opNorm _ _) ((le_opNorm _ _).trans
              (mul_le_mul ((le_opNorm _ _).trans (by gcongr)) (hlow _) (norm_nonneg _)
                (by positivity))))
        _ = _ := by ring
    calc _ ≤ 2 * K * ((b + B * (2 * K * a)) * ‖w‖) := by gcongr
      _ = _ := by ring
  have hs := hlow (σ z)
  have _ : 0 ≤ b := norm_nonneg _
  have : 0 ≤ 2 * K * (B * (2 * K)) * b := by positivity
  calc _ ≤ 2 * K * a + 2 * K * (b + B * (2 * K * a)) := add_le_add hs hd
    _ ≤ _ := by linarith

end TauCeti
