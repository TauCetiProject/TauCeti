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
import TauCeti.Analysis.Calculus.ContDiff.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ContDiff.VanishingOnAxes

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

/-- If the range of `D` lies in that of `T`, and `Q` vanishes on the range of a linear map `T'`
close to `T`, then `Q ∘ D` is small in comparison with `D`. -/
private theorem norm_comp_le_of_range_subset {T₀ T T' D : U →L[ℝ] V} {Q : V →L[ℝ] W} {K δ : ℝ}
    (hK : 0 ≤ K) (hlow : ∀ k, ‖k‖ ≤ K * ‖T k‖) (hT : ‖T - T₀‖ ≤ δ) (hT' : ‖T' - T₀‖ ≤ δ)
    (hD : range D ⊆ range T) (hQ : Q.comp T' = 0) :
    ‖Q.comp D‖ ≤ ‖Q‖ * (2 * δ * (K * ‖D‖)) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hT
  have hTT : ‖T - T'‖ ≤ 2 * δ := by
    have := norm_sub_le_norm_sub_add_norm_sub T T₀ T'
    rw [norm_sub_rev T₀] at this
    linarith
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  obtain ⟨k, hk⟩ := hD ⟨w, rfl⟩
  have hk1 : ‖k‖ ≤ K * (‖D‖ * ‖w‖) := by
    refine (hlow k).trans ?_
    rw [hk]
    gcongr
    exact le_opNorm _ _
  have hQT : Q (D w) = Q ((T - T') k) := by
    have : Q (T' k) = 0 := congrArg (fun L : U →L[ℝ] W ↦ L k) hQ
    rw [sub_apply, map_sub, this, sub_zero, hk]
  calc ‖Q.comp D w‖ = ‖Q ((T - T') k)‖ := by rw [comp_apply, hQT]
    _ ≤ ‖Q‖ * (2 * δ * (K * (‖D‖ * ‖w‖))) := by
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
  obtain ⟨K₀, -, hK₀⟩ := (T (z₀, 0)).injective_iff_antilipschitz.1 hinj
  set K := K₀ + 1
  have hK : (0 : ℝ) < K := by positivity
  set C : ℝ := ‖Q z₀‖ + 1
  have hC : 0 < C := by positivity
  set δ : ℝ := c / (2 * K * C)
  have hδ : 0 < δ := by positivity
  have hCδ : C * (2 * δ * K) = c := by simp only [δ]; field_simp
  have hbase : Tendsto (fun q : U × G ↦ ((q.1, 0) : U × G)) (𝓝 (z₀, 0)) (𝓝 (z₀, 0)) :=
    (by fun_prop : Continuous fun q : U × G ↦ ((q.1, 0) : U × G)).tendsto (z₀, 0)
  have hTq := Metric.tendsto_nhds.1 hT.tendsto δ hδ
  filter_upwards [hTq, hbase.eventually hTq,
    hT.eventually (hK₀.eventually_nhds_continuousLinearMap (lt_add_one K₀)),
    (continuous_fst.tendsto (z₀, (0 : G))).eventually
      (Metric.tendsto_nhds.1 hQ.tendsto 1 one_pos)] with q h1 h2 hKT h3 hQ0 D hD
  rw [dist_eq_norm] at h1 h2 h3
  have hQC : ‖Q q.1‖ ≤ C := by linarith [norm_le_norm_add_norm_sub' (Q q.1) (Q z₀)]
  calc ‖(Q q.1).comp D‖ ≤ ‖Q q.1‖ * (2 * δ * (K * ‖D‖)) :=
        norm_comp_le_of_range_subset K.coe_nonneg ((T q).bound_of_antilipschitz hKT) h1.le h2.le
          hD hQ0
    _ ≤ C * (2 * δ * (K * ‖D‖)) := by gcongr
    _ = C * (2 * δ * K) * ‖D‖ := by ring
    _ = c * ‖D‖ := by rw [hCδ]

/-- The combination of the two estimates of `ContDiffAt.eventually_norm_fderiv_sub_le_of_apply_zero`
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
    (contDiffAt_graphDefect (q := (z₀, 0, 0)) j hΨ hJ).eventually_norm_fderiv_sub_le_of_apply_zero
      hη,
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

end TauCeti
