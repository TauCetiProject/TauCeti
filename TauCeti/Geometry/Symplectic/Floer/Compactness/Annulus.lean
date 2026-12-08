/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Symplectic.Complex.Line
import TauCeti.Geometry.Symplectic.Floer.Graph.Basic
import TauCeti.Geometry.Symplectic.Prod.Metric
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Floer solutions on long annuli: no energy is lost in the necks

In the bubbling analysis of Gromov–Floer compactness, a sphere bubble splits off a sequence of
Floer solutions `uₙ` at a point `z₀` of the domain, and it is joined to the limit of the `uₙ`
through *necks*: annuli `aₙ ≤ |z - sₙ| ≤ bₙ` with `aₙ → 0` and `bₙ → 0`, around centres
`sₙ → z₀`, whose moduli `bₙ / aₙ` may tend to infinity. The neck estimate says that these annuli
carry no energy in the limit, so that the energy of the solutions is accounted for by the limit
map and the bubbles. This file proves it for solutions of the Floer equation in local coordinates
`z = s + i t ∈ ℂ` on the domain and `x ∈ V` on the target,

`∂ₜu - X(z, u) i = J(z, u) (∂ₛu - X(z, u) 1)`,

with a domain-dependent structure `J(z, x)` tamed by a constant symplectic form `ω` and a
Hamiltonian one-form `X(z, x) : ℂ →L[ℝ] V`, both `C²`; this is the form taken by the Floer
equation `(du - X_K)^{0,1} = 0` in a chart (see
`TauCeti.Geometry.Symplectic.Floer.Compactness.Basic`).

The proof reduces to pseudoholomorphic curves by Gromov's graph construction
(`TauCeti.Geometry.Symplectic.Floer.Graph.Basic`). For a scale `μ > 0`, the rescaled graph
`G(w) = (μ w, u w)` solves the Cauchy–Riemann equation of Gromov's structure of the rescaled data
(`TauCeti.Floer.fderiv_toLp_smul_prodMk_I_eq_graphStructure_iff`), and for `μ` large, depending
only on bounds for `J` and `X` and on the taming constant of `J` over a compact window `D × K`, the
split form `σ ⊕ ω` tames that structure uniformly
(`TauCeti.Floer.mul_norm_sq_le_prodL2_graphStructure`,
`TauCeti.Floer.exists_rescaled_graphStructure`). The energy density of the graph is
`μ² + ‖∂ₛu‖²`, so the energy of the graph over a region is `μ²` times its area plus the energy of
`u` (`TauCeti.Floer.setIntegral_norm_fderiv_toLp_smul_prodMk_sq`). The neck estimates for
pseudoholomorphic curves in a symplectic vector space
(`TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck`) apply to the graph, and the area terms
are controlled by `b²`.

* **Collar control**
  (`TauCeti.Floer.exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le`). There are
  `δ > 0` and `C` such that for every solution `u` on the annulus `a / 2 ≤ |z - z₀| ≤ 3b / 2`,
  `a ≤ b`, contained in `D` and mapped into `K`, whose collars
  `a / 2 ≤ |z - z₀| ≤ 3a / 2` and `b / 2 ≤ |z - z₀| ≤ 3b / 2` have energies `E_a`, `E_b` less than
  `δ`, with `b² < δ`, the energy of the neck `a ≤ |z - z₀| ≤ b` is at most `C (E_a + E_b + b²)`.
  No bound on the modulus `b / a` of the neck or on its own energy is assumed.
* **No energy is lost in the necks**
  (`TauCeti.Floer.tendsto_integral_norm_fderiv_one_sq_annulus_of_tendsto`). Along a sequence, or
  any filter, of such solutions, if the energies of the collars tend to `0` and the outer radii
  `b` tend to `0`, then the energies of the necks tend to `0`.
* **The middles of the necks shrink to points**
  (`TauCeti.Floer.eventually_forall_norm_sub_lt_annulus_of_tendsto`). Under the same hypotheses,
  with `0 < a`, the images of the middles `2a ≤ |w - z₀| ≤ 2b / 3` of the necks have diameters
  tending to `0`, which is how a bubble is attached to the limit at the bubbling point.
* **The whole neck has small image** (`TauCeti.Floer.exists_pos_forall_norm_sub_lt_annulus`). For
  every `ε > 0` there is `δ > 0` such that a solution on the annulus `a ≤ |z - z₀| ≤ b`, `0 < a`,
  contained in `D` and mapped into `K`, with energy less than `δ`, `b < δ` and scaled derivative
  `|z - z₀| ‖∂ₛu‖ < δ`, maps the annulus to a set of diameter less than `ε`. On a manifold target
  this keeps a neck of small energy in one chart.

The energy `∫ ‖∂ₛu‖²` is the energy of the compactness theorems of
`TauCeti.Geometry.Symplectic.Floer.Compactness.Basic`; on a compact window the Floer energy and this
energy bound each other up to the area, which tends to `0` along shrinking necks.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (long cylinders of small energy in the proof
  that bubbles connect) and Section 8.1 (the graph construction for the inhomogeneous equation).
* S. Ivashkovich and V. Shevchishin, *Gromov compactness theorem for J-complex curves with
  boundary*, arXiv:math/9903047, Lemma 3.7 (long cylinders of small energy).
-/

public section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {J : ℂ × V → V →L[ℝ] V} {X : ℂ × V → ℂ →L[ℝ] V} {W : Set (ℂ × V)} {D : Set ℂ} {K : Set V}
  {c : ℝ}

/-- If the energy `E` of a collar of area `v ≤ 9π b² / 4` and the square `b²` are below
`δ / (3π μ² + 1)`, then the energy `μ² v + E` of the rescaled graph over the collar is below `δ`. -/
private theorem sq_mul_add_lt {δ μ E v b : ℝ} (hE : E < δ / (3 * π * μ ^ 2 + 1))
    (hb : b ^ 2 < δ / (3 * π * μ ^ 2 + 1)) (hv : v ≤ 9 / 4 * π * b ^ 2) : μ ^ 2 * v + E < δ := by
  have hπμ : 0 < 3 * π * μ ^ 2 + 1 := by positivity
  set q := δ / (3 * π * μ ^ 2 + 1)
  have hq : (3 * π * μ ^ 2 + 1) * q = δ := mul_div_cancel₀ δ hπμ.ne'
  have h1 : μ ^ 2 * v ≤ μ ^ 2 * (9 / 4 * π * b ^ 2) := mul_le_mul_of_nonneg_left hv (sq_nonneg μ)
  have h2 : μ ^ 2 * (9 / 4 * π * b ^ 2) ≤ μ ^ 2 * (3 * π * q) :=
    mul_le_mul_of_nonneg_left (by nlinarith [pi_pos, sq_nonneg b]) (sq_nonneg μ)
  linarith

/-- The arithmetic step from the neck estimate for the rescaled graph to the neck estimate for
the solution: if `c' (μ² V + E) ≤ 32 (1 + M)² ((μ² V_a + E_a) + (μ² V_b + E_b))` with areas
`V_a, V_b ≤ 9π b² / 4`, then `E ≤ 32 (1 + M)² / c' (1 + 5π μ²) (E_a + E_b + b²)`. -/
private theorem le_mul_add_of_mul_sq_mul_add_le {c' M μ V E Va Ea Vb Eb b : ℝ} (hc' : 0 < c')
    (hV : 0 ≤ V) (hEa : 0 ≤ Ea) (hEb : 0 ≤ Eb) (hVa : Va ≤ 9 / 4 * π * b ^ 2)
    (hVb : Vb ≤ 9 / 4 * π * b ^ 2)
    (h : c' * (μ ^ 2 * V + E) ≤ 32 * (1 + M) ^ 2 * (μ ^ 2 * Va + Ea + (μ ^ 2 * Vb + Eb))) :
    E ≤ 32 * (1 + M) ^ 2 / c' * (1 + 5 * π * μ ^ 2) * (Ea + Eb + b ^ 2) := by
  have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg μ
  have hle : c' * E ≤ 32 * (1 + M) ^ 2 * ((1 + 5 * π * μ ^ 2) * (Ea + Eb + b ^ 2)) := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hc'.le).trans
      (h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    nlinarith [mul_nonneg (mul_nonneg hμ2 pi_pos.le) (sq_nonneg b), pi_pos,
      mul_le_mul_of_nonneg_left hVa hμ2, mul_le_mul_of_nonneg_left hVb hμ2,
      mul_nonneg (mul_nonneg hμ2 pi_pos.le) hEa, mul_nonneg (mul_nonneg hμ2 pi_pos.le) hEb]
  calc E = c' * E / c' := (mul_div_cancel_left₀ E hc'.ne').symm
    _ ≤ 32 * (1 + M) ^ 2 * ((1 + 5 * π * μ ^ 2) * (Ea + Eb + b ^ 2)) / c' := by gcongr
    _ = 32 * (1 + M) ^ 2 / c' * (1 + 5 * π * μ ^ 2) * (Ea + Eb + b ^ 2) := by ring

omit [FiniteDimensional ℝ V] in
/-- **The rescaled graphs of Floer solutions.** Under the hypotheses on `J`, `X`, `D`, `K` of the
neck estimate, there are a scale `μ`, a structure `J'` that is `C²` on an open set `W'` and squares
to `-1` on a compact set `K' ⊆ W'`, and constants `c' > 0` and `M`, such that at every point
`z ∈ D` where `u` is `C³`, solves the Floer equation and takes a value in `K`, the rescaled graph
`w ↦ (μ w, u w)` is `C³`, solves the Cauchy–Riemann equation of `J'`, takes a value in `K'` at
which `J'` is tamed by `σ ⊕ ω` with constant `c'` and bounded by `M`. -/
private theorem exists_rescaled_graph_of_floer (hc : 0 < c)
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hX : ContDiffOn ℝ 2 X W) (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJsq : ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (z, x) (J (z, x) v) = -v)
    (htame : ∀ z ∈ D, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (z, x) v)) :
    ∃ (μ c' M : ℝ) (J' : WithLp 2 (ℂ × V) → WithLp 2 (ℂ × V) →L[ℝ] WithLp 2 (ℂ × V))
      (W' K' : Set (WithLp 2 (ℂ × V))),
      0 < c' ∧ IsOpen W' ∧ ContDiffOn ℝ 2 J' W' ∧ IsCompact K' ∧ K' ⊆ W' ∧
      (∀ p ∈ K', ∀ ζ, J' p (J' p ζ) = -ζ) ∧
      ∀ ⦃u : ℂ → V⦄ ⦃z : ℂ⦄, z ∈ D → ContDiffAt ℝ 3 u z →
        fderiv ℝ u z I - X (z, u z) I = J (z, u z) (fderiv ℝ u z 1 - X (z, u z) 1) → u z ∈ K →
        ContDiffAt ℝ 3 (fun w ↦ WithLp.toLp 2 (μ • w, u w)) z ∧
        fderiv ℝ (fun w ↦ WithLp.toLp 2 (μ • w, u w)) z I =
          J' (WithLp.toLp 2 (μ • z, u z)) (fderiv ℝ (fun w ↦ WithLp.toLp 2 (μ • w, u w)) z 1) ∧
        (∀ ζ, c' * ‖ζ‖ ^ 2 ≤
          stdComplexSymplecticForm.prodL2 ω ζ (J' (WithLp.toLp 2 (μ • z, u z)) ζ)) ∧
        ‖J' (WithLp.toLp 2 (μ • z, u z))‖ ≤ M ∧ WithLp.toLp 2 (μ • z, u z) ∈ K' := by
  obtain ⟨μ, c', M, J', W', K', -, hc', hW', hJ', hK', hK'W, hJsq', hK'mem, -, htame', hM, hCR⟩ :=
    exists_rescaled_graphStructure hg hc hW hJ hX hD hK hDKW hJsq
  exact ⟨μ, c', M, J', W', K', hc', hW', hJ', hK', hK'W, hJsq', fun u z hz hu hF huK ↦
    ⟨WithLp.contDiff_toLp.contDiffAt.comp z ((contDiff_id.const_smul μ).contDiffAt.prodMk hu),
      hCR (hu.differentiableAt (by norm_num)) hF, htame' z hz (u z) huK (htame z hz (u z) huK),
      hM _ (hK'mem z hz (u z) huK), hK'mem z hz (u z) huK⟩⟩

omit [FiniteDimensional ℝ V] in
/-- On a measurable subset `S` of the annulus `a / 2 ≤ |z - z₀| ≤ 3b / 2` on which `u` is `C³`, the
rescaled graph `w ↦ (μ w, u w)` has energy `μ²` times the area of `S` plus the energy of `u`. -/
private theorem setIntegral_graph_annulus_eq {u : ℂ → V} {z₀ : ℂ} {a b : ℝ} (μ : ℝ)
    (hu : ∀ z ∈ {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}, ContDiffAt ℝ 3 u z)
    {S : Set ℂ} (hS : MeasurableSet S)
    (hSA : S ⊆ {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}) :
    ∫ z in S, ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (μ • w, u w)) z 1‖ ^ 2 =
      μ ^ 2 * volume.real S + ∫ z in S, ‖fderiv ℝ u z 1‖ ^ 2 := by
  have hA := isCompact_setOf_le_norm_sub_le z₀ (a / 2) (3 * b / 2)
  have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2)
      {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2} := fun z hz ↦
    ((((hu z hz).fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).norm.pow 2).continuousWithinAt
  exact setIntegral_norm_fderiv_toLp_smul_prodMk_sq μ hS
    ((measure_mono hSA).trans_lt hA.measure_lt_top).ne
    (fun z hz ↦ (hu z (hSA hz)).differentiableAt (by norm_num))
    ((hcont.integrableOn_compact hA).mono_set hSA)

omit [FiniteDimensional ℝ V] in
/-- Along a filter, let `u i` be `C³` on the annuli `a i / 2 ≤ |z - z₀ i| ≤ 3 b i / 2`, and let
`a i ≤ r i ≤ b i`. If the energies of `u i` over the collars `r i / 2 ≤ |z - z₀ i| ≤ 3 r i / 2`
tend to `0` and `b i` tends to `0`, then so do the energies of the rescaled graphs
`w ↦ (μ w, u i w)` over the collars. -/
private theorem tendsto_setIntegral_graph_collar {ι : Type*} {l : Filter ι} {u : ι → ℂ → V}
    {z₀ : ι → ℂ} {a b r : ι → ℝ} (μ : ℝ)
    (hu : ∀ᶠ i in l, ∀ z ∈ {z : ℂ | a i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * b i / 2},
      ContDiffAt ℝ 3 (u i) z)
    (har : ∀ᶠ i in l, a i ≤ r i) (hrb : ∀ᶠ i in l, r i ≤ b i)
    (hE : Tendsto (fun i ↦ ∫ z in {z : ℂ | r i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * r i / 2},
      ‖fderiv ℝ (u i) z 1‖ ^ 2) l (𝓝 0))
    (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ z in {z : ℂ | r i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * r i / 2},
      ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (μ • w, u i w)) z 1‖ ^ 2) l (𝓝 0) := by
  -- The areas of the collars are at most `9π b² / 4`.
  have hvol : Tendsto (fun i ↦ μ ^ 2 *
      volume.real {z : ℂ | r i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * r i / 2}) l (𝓝 0) := by
    have hlim : Tendsto (fun i ↦ μ ^ 2 * (9 / 4 * π * b i ^ 2)) l (𝓝 0) := by
      simpa using ((hb.pow 2).const_mul (9 / 4 * π)).const_mul (μ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun i ↦ by positivity) ?_
    filter_upwards [hrb] with i hrb
    exact mul_le_mul_of_nonneg_left ((Complex.volume_real_setOf_le_norm_sub_le_le (z₀ i)
      (by linarith : 3 * r i / 2 ≤ 3 * b i / 2)).trans_eq (by ring)) (sq_nonneg μ)
  have h := hvol.add hE
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hu, har, hrb] with i hu har hrb
  exact (setIntegral_graph_annulus_eq μ hu
    (isCompact_setOf_le_norm_sub_le (z₀ i) _ _).isClosed.measurableSet
    (setOf_le_norm_sub_le_subset (by linarith) (by linarith))).symm

/-- **The energy of a neck of a Floer solution is controlled by its collars.** Let `J` and `X` be
`C²` on an open set `W ⊆ ℂ × V` containing `D × K` for compact `D ⊆ ℂ` and `K ⊆ V`, with
`J(z, x)² = -1` and `J(z, x)` tamed by `ω` with constant `c > 0` on `D × K`. There are `δ > 0` and
`C` with the following property. Let `u` be a `C³` solution of
`∂ₜu - X(z, u) i = J(z, u)(∂ₛu - X(z, u) 1)` on the annulus `a / 2 ≤ |z - z₀| ≤ 3b / 2`, `a ≤ b`,
contained in `D`, with image in `K`. If the energies `E_a`, `E_b` of the collars
`a / 2 ≤ |z - z₀| ≤ 3a / 2` and `b / 2 ≤ |z - z₀| ≤ 3b / 2` are less than `δ`, and `b² < δ`, then
the energy of the neck `a ≤ |z - z₀| ≤ b` is at most `C (E_a + E_b + b²)`.

No bound on the modulus `b / a` of the neck or on its own energy is assumed. -/
theorem exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le (hc : 0 < c)
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hX : ContDiffOn ℝ 2 X W) (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJsq : ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (z, x) (J (z, x) v) = -v)
    (htame : ∀ z ∈ D, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (z, x) v)) :
    ∃ δ > 0, ∃ C, ∀ ⦃u : ℂ → V⦄ ⦃z₀ : ℂ⦄ ⦃a b : ℝ⦄, a ≤ b →
      {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2} ⊆ D →
      (∀ z ∈ {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}, ContDiffAt ℝ 3 u z) →
      (∀ z ∈ {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2},
        fderiv ℝ u z I - X (z, u z) I = J (z, u z) (fderiv ℝ u z 1 - X (z, u z) 1)) →
      (∀ z ∈ {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}, u z ∈ K) →
      (∫ z in {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * a / 2}, ‖fderiv ℝ u z 1‖ ^ 2) < δ →
      (∫ z in {z : ℂ | b / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}, ‖fderiv ℝ u z 1‖ ^ 2) < δ →
      b ^ 2 < δ →
      ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2 ≤
        C * ((∫ z in {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * a / 2}, ‖fderiv ℝ u z 1‖ ^ 2) +
          (∫ z in {z : ℂ | b / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}, ‖fderiv ℝ u z 1‖ ^ 2) +
            b ^ 2) := by
  obtain ⟨μ, c', M, J', W', K', hc', hW', hJ', hK', hK'W, hJsq', hgraph⟩ :=
    exists_rescaled_graph_of_floer hc hg hW hJ hX hD hK hDKW hJsq htame
  obtain ⟨δ', hδ', hneck⟩ :=
    SymplecticForm.exists_pos_forall_mul_integral_norm_fderiv_one_sq_annulus_le
    (SymplecticForm.prodL2_apply_prodL2_eq_inner
      stdComplexSymplecticForm_apply_ofComplexModule_eq_inner hg) hW' hJ' hK' hK'W hJsq'
  refine ⟨δ' / (3 * π * μ ^ 2 + 1), by positivity, 32 * (1 + M) ^ 2 / c' * (1 + 5 * π * μ ^ 2),
    fun u z₀ a b hab hAD hu hF huK hEa hEb hb ↦ ?_⟩
  set A := {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}
  set Ca := {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * a / 2}
  set Cb := {z : ℂ | b / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}
  set N := {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  set G : ℂ → WithLp 2 (ℂ × V) := fun w ↦ WithLp.toLp 2 (μ • w, u w)
  have hmeas : ∀ r₁ r₂ : ℝ, MeasurableSet {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂} :=
    fun r₁ r₂ ↦ (isCompact_setOf_le_norm_sub_le z₀ r₁ r₂).isClosed.measurableSet
  have hCaA : Ca ⊆ A := setOf_le_norm_sub_le_subset le_rfl (by linarith)
  have hCbA : Cb ⊆ A := setOf_le_norm_sub_le_subset (by linarith) le_rfl
  -- On each part of the annulus, the energy of the graph is `μ²` times the area plus that of `u`.
  have hEGa := setIntegral_graph_annulus_eq μ hu (hmeas _ _) hCaA
  have hEGb := setIntegral_graph_annulus_eq μ hu (hmeas _ _) hCbA
  -- The collars have area at most `9π b² / 4`.
  have hVa : volume.real Ca ≤ 9 / 4 * π * b ^ 2 :=
    (Complex.volume_real_setOf_le_norm_sub_le_le z₀ (by linarith : 3 * a / 2 ≤ 3 * b / 2)).trans_eq
      (by ring)
  have hVb : volume.real Cb ≤ 9 / 4 * π * b ^ 2 :=
    (Complex.volume_real_setOf_le_norm_sub_le_le z₀ le_rfl).trans_eq (by ring)
  have hNA : N ⊆ A := setOf_le_norm_sub_le_subset_half_three_halves z₀ a b
  have hG (z : ℂ) (hz : z ∈ A) := hgraph (hAD hz) (hu z hz) (hF z hz) (huK z hz)
  have h := hneck (u := G) (z₀ := z₀) (a := a) (b := b) (c := c') (M := M)
    (fun z hz ↦ (hG z hz).1) (fun z hz ↦ (hG z hz).2.1) (fun z hz ↦ (hG z (hNA hz)).2.2.1)
    (fun z hz ↦ (hG z (hNA hz)).2.2.2.1) (fun z hz ↦ (hG z (hCaA hz)).2.2.2.2)
    (fun z hz ↦ (hG z (hCbA hz)).2.2.2.2)
    (by rw [hEGa]; exact sq_mul_add_lt hEa hb hVa)
    (by rw [hEGb]; exact sq_mul_add_lt hEb hb hVb)
  rw [hEGa, hEGb, setIntegral_graph_annulus_eq μ hu (hmeas _ _) hNA] at h
  exact le_mul_add_of_mul_sq_mul_add_le hc' measureReal_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _) hVa hVb h

/-- **No energy is lost in the necks of Floer solutions.** Under the hypotheses on `J`, `X`, `D`,
`K` of `TauCeti.Floer.exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le`, let `u i`
be `C³` solutions of `∂ₜu - X(z, u) i = J(z, u)(∂ₛu - X(z, u) 1)` on annuli
`a i / 2 ≤ |z - z₀ i| ≤ 3 b i / 2`, `a i ≤ b i`, contained in `D` and mapped into `K`, for `i`
eventually along a filter `l`. If the energies of the collars `a i / 2 ≤ |z - z₀ i| ≤ 3 a i / 2`
and `b i / 2 ≤ |z - z₀ i| ≤ 3 b i / 2` tend to `0` and the outer radii `b i` tend to `0`, then the
energies of the necks `a i ≤ |z - z₀ i| ≤ b i` tend to `0`, whatever their moduli.

In the bubbling analysis of Gromov–Floer compactness this is applied along a diagonal sequence
whose collars shrink to the bubbling point and to the node of the rescaled bubble: no energy
remains in the necks between the two. -/
theorem tendsto_integral_norm_fderiv_one_sq_annulus_of_tendsto (hc : 0 < c)
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hX : ContDiffOn ℝ 2 X W) (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJsq : ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (z, x) (J (z, x) v) = -v)
    (htame : ∀ z ∈ D, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (z, x) v))
    {ι : Type*} {l : Filter ι} {u : ι → ℂ → V} {z₀ : ι → ℂ} {a b : ι → ℝ}
    (hab : ∀ᶠ i in l, a i ≤ b i)
    (hAD : ∀ᶠ i in l, {z : ℂ | a i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * b i / 2} ⊆ D)
    (hu : ∀ᶠ i in l, ∀ z ∈ {z : ℂ | a i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * b i / 2},
      ContDiffAt ℝ 3 (u i) z)
    (hF : ∀ᶠ i in l, ∀ z ∈ {z : ℂ | a i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * b i / 2},
      fderiv ℝ (u i) z I - X (z, u i z) I = J (z, u i z) (fderiv ℝ (u i) z 1 - X (z, u i z) 1))
    (huK : ∀ᶠ i in l, ∀ z ∈ {z : ℂ | a i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * b i / 2},
      u i z ∈ K)
    (hEa : Tendsto (fun i ↦ ∫ z in {z : ℂ | a i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * a i / 2},
      ‖fderiv ℝ (u i) z 1‖ ^ 2) l (𝓝 0))
    (hEb : Tendsto (fun i ↦ ∫ z in {z : ℂ | b i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * b i / 2},
      ‖fderiv ℝ (u i) z 1‖ ^ 2) l (𝓝 0))
    (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ z in {z : ℂ | a i ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ b i},
      ‖fderiv ℝ (u i) z 1‖ ^ 2) l (𝓝 0) := by
  obtain ⟨δ, hδ, C, hneck⟩ :=
    exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le hc hg hW hJ hX hD hK hDKW
      hJsq htame
  have hb2 : Tendsto (fun i ↦ b i ^ 2) l (𝓝 0) := by simpa using hb.pow 2
  have hsum := ((hEa.add hEb).add hb2).const_mul C
  rw [add_zero, add_zero, mul_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [hab, hAD, hu, hF, huK, hEa.eventually (gt_mem_nhds hδ),
    hEb.eventually (gt_mem_nhds hδ), hb2.eventually (gt_mem_nhds hδ)]
    with i hab hAD hu hF huK hEa hEb hb2
  exact hneck hab hAD hu hF huK hEa hEb hb2

/-- **The middles of the necks of Floer solutions shrink to points.** Under the hypotheses of
`TauCeti.Floer.tendsto_integral_norm_fderiv_one_sq_annulus_of_tendsto`, with moreover `0 < a i`,
the images of the middles `2 a i ≤ |w - z₀ i| ≤ 2 b i / 3` of the necks have diameters tending
to `0`: for every `ε > 0`, eventually any two of their points have images at distance less than
`ε`.

In the bubbling analysis of Gromov–Floer compactness this is the step showing that the two ends of
the necks converge to the same point, so that the bubble is attached to the limit map at the
bubbling point. -/
theorem eventually_forall_norm_sub_lt_annulus_of_tendsto (hc : 0 < c)
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hX : ContDiffOn ℝ 2 X W) (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJsq : ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (z, x) (J (z, x) v) = -v)
    (htame : ∀ z ∈ D, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (z, x) v))
    {ι : Type*} {l : Filter ι} {u : ι → ℂ → V} {z₀ : ι → ℂ} {a b : ι → ℝ}
    (ha : ∀ᶠ i in l, 0 < a i) (hab : ∀ᶠ i in l, a i ≤ b i)
    (hAD : ∀ᶠ i in l, {z : ℂ | a i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * b i / 2} ⊆ D)
    (hu : ∀ᶠ i in l, ∀ z ∈ {z : ℂ | a i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * b i / 2},
      ContDiffAt ℝ 3 (u i) z)
    (hF : ∀ᶠ i in l, ∀ z ∈ {z : ℂ | a i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * b i / 2},
      fderiv ℝ (u i) z I - X (z, u i z) I = J (z, u i z) (fderiv ℝ (u i) z 1 - X (z, u i z) 1))
    (huK : ∀ᶠ i in l, ∀ z ∈ {z : ℂ | a i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * b i / 2},
      u i z ∈ K)
    (hEa : Tendsto (fun i ↦ ∫ z in {z : ℂ | a i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * a i / 2},
      ‖fderiv ℝ (u i) z 1‖ ^ 2) l (𝓝 0))
    (hEb : Tendsto (fun i ↦ ∫ z in {z : ℂ | b i / 2 ≤ ‖z - z₀ i‖ ∧ ‖z - z₀ i‖ ≤ 3 * b i / 2},
      ‖fderiv ℝ (u i) z 1‖ ^ 2) l (𝓝 0))
    (hb : Tendsto b l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ w₁ ∈ {w : ℂ | 2 * a i ≤ ‖w - z₀ i‖ ∧ ‖w - z₀ i‖ ≤ 2 * b i / 3},
      ∀ w₂ ∈ {w : ℂ | 2 * a i ≤ ‖w - z₀ i‖ ∧ ‖w - z₀ i‖ ≤ 2 * b i / 3},
        ‖u i w₁ - u i w₂‖ < ε := by
  obtain ⟨μ, c', M, J', W', K', hc', hW', hJ', hK', hK'W, hJsq', hgraph⟩ :=
    exists_rescaled_graph_of_floer hc hg hW hJ hX hD hK hDKW hJsq htame
  set G : ι → ℂ → WithLp 2 (ℂ × V) := fun i w ↦ WithLp.toLp 2 (μ • w, u i w)
  have hEGa := tendsto_setIntegral_graph_collar μ hu
    (Eventually.of_forall fun i ↦ le_refl (a i)) hab hEa hb
  have hEGb := tendsto_setIntegral_graph_collar μ hu hab
    (Eventually.of_forall fun i ↦ le_refl (b i)) hEb hb
  -- On the annuli, the graphs satisfy the hypotheses of the neck estimates.
  have hG := (hAD.and (hu.and (hF.and huK))).mono fun i h z hz ↦
    hgraph (h.1 hz) (h.2.1 z hz) (h.2.2.1 z hz) (h.2.2.2 z hz)
  have hNA (i : ι) := setOf_le_norm_sub_le_subset_half_three_halves (z₀ i) (a i) (b i)
  have hmid := SymplecticForm.eventually_forall_norm_sub_lt_annulus_of_tendsto
    (SymplecticForm.prodL2_apply_prodL2_eq_inner
      stdComplexSymplecticForm_apply_ofComplexModule_eq_inner hg) hW' hJ' hK' hK'W hJsq'
    (u := G) (z₀ := z₀) (a := a) (b := b) (M := M) hc' ha
    (hG.mono fun i h z hz ↦ (h z hz).1) (hG.mono fun i h z hz ↦ (h z hz).2.1)
    (hG.mono fun i h z hz ↦ (h z (hNA i hz)).2.2.1)
    (hG.mono fun i h z hz ↦ (h z (hNA i hz)).2.2.2.1)
    (hG.mono fun i h z hz ↦ (h z (hNA i hz)).2.2.2.2)
    (by
      filter_upwards [hG, hab] with i hG hab z hz
      exact (hG z (setOf_le_norm_sub_le_subset le_rfl (by linarith) hz)).2.2.2.2)
    (by
      filter_upwards [hG, hab] with i hG hab z hz
      exact (hG z (setOf_le_norm_sub_le_subset (by linarith) le_rfl hz)).2.2.2.2)
    hEGa hEGb hε
  filter_upwards [hmid] with i hmid w₁ hw₁ w₂ hw₂
  -- `u i` is the second component of its graph.
  refine lt_of_le_of_lt ?_ (hmid w₁ hw₁ w₂ hw₂)
  simpa [G] using WithLp.norm_snd_le (x := G i w₁ - G i w₂)

/-- **A neck of a Floer solution of small energy and small scaled derivative has small image.**
Under the hypotheses on `J`, `X`, `D`, `K` of
`TauCeti.Floer.exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le`, for every
`ε > 0` there is `δ > 0` with the following property. Let `u` be a `C³` solution of
`∂ₜu - X(z, u) i = J(z, u)(∂ₛu - X(z, u) 1)` on the annulus `a ≤ |z - z₀| ≤ b`, `0 < a`, contained
in `D`, with image in `K`. If its energy `∫ ‖∂ₛu‖²` is less than `δ`, `b < δ`, and
`|z - z₀| ‖∂ₛu(z)‖ < δ` on the annulus, then any two points of the whole annulus have images
within `ε` of each other, whatever the modulus `b / a`.

Unlike `TauCeti.Floer.eventually_forall_norm_sub_lt_annulus_of_tendsto`, which bounds the images
of the middles of necks, this bounds the image of the whole annulus up to its boundary circles. For
a manifold target this is what keeps a neck of small energy in a single chart. -/
theorem exists_pos_forall_norm_sub_lt_annulus (hc : 0 < c)
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hX : ContDiffOn ℝ 2 X W) (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJsq : ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (z, x) (J (z, x) v) = -v)
    (htame : ∀ z ∈ D, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (z, x) v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃u : ℂ → V⦄ ⦃z₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a →
      {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} ⊆ D →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 3 u z) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderiv ℝ u z I - X (z, u z) I = J (z, u z) (fderiv ℝ u z 1 - X (z, u z) 1)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, u z ∈ K) →
      ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2 < δ → b < δ →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖z - z₀‖ * ‖fderiv ℝ u z 1‖ < δ) →
      ∀ w₁ ∈ {w : ℂ | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b},
      ∀ w₂ ∈ {w : ℂ | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b}, ‖u w₁ - u w₂‖ < ε := by
  obtain ⟨μ, c', M, J', W', K', hc', hW', hJ', hK', hK'W, hJsq', hgraph⟩ :=
    exists_rescaled_graph_of_floer hc hg hW hJ hX hD hK hDKW hJsq htame
  obtain ⟨δ', hδ', hdiam⟩ :=
    SymplecticForm.exists_pos_forall_norm_sub_le_annulus_of_norm_sub_mul_norm_fderiv_le
      (SymplecticForm.prodL2_apply_prodL2_eq_inner
        stdComplexSymplecticForm_apply_ofComplexModule_eq_inner hg) hW' hJ' hK' hK'W hJsq'
  /- The rescaled graph `G(w) = (μ w, u w)` has energy below `μ² π x² + x` and scaled derivative at
  most `(1 + M) √(μ² + 1) x` when the bounds on `u` are `x`. The bound `g x` of the neck estimate
  for the graph is continuous in `x` and vanishes at `0`. -/
  set g : ℝ → ℝ := fun x ↦ 6 * (π + 1) * ((1 + M) * √(μ ^ 2 + 1) * x) +
    2 * ((1 + M) * (2 * π + (1 + M) ^ 2 / c') * √(32 * (μ ^ 2 * π * x ^ 2 + x) / π))
  have hlt {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) {β : ℝ} (hβ : 0 < β) :
      ∀ᶠ x in 𝓝[>] 0, f x < β :=
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (hf0 ▸ gt_mem_nhds hβ)
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hx, hxδ', hgx⟩ := (hpos.and
    ((hlt (f := fun x ↦ μ ^ 2 * π * x ^ 2 + x) (by fun_prop) (by simp) hδ').and
      (hlt (f := g) (by fun_prop) (by simp [g]) hε))).exists
  refine ⟨x, hx, fun u z₀ a b ha hAD hu hF huK hE hb hd w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  set A := {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  set G : ℂ → WithLp 2 (ℂ × V) := fun w ↦ WithLp.toLp 2 (μ • w, u w)
  have hG (z : ℂ) (hz : z ∈ A) := hgraph (hAD hz) (hu z hz) (hF z hz) (huK z hz)
  have hM : 0 ≤ M := (norm_nonneg (J' (G w₁))).trans (hG w₁ hw₁).2.2.2.1
  have hb0 : 0 ≤ b := ha.le.trans (hw₁.1.trans hw₁.2)
  have hAc := isCompact_setOf_le_norm_sub_le z₀ a b
  -- The energy of the graph is `μ²` times the area of the annulus plus that of `u`.
  have hEG : ∫ z in A, ‖fderiv ℝ G z 1‖ ^ 2 < μ ^ 2 * π * x ^ 2 + x := by
    rw [setIntegral_norm_fderiv_toLp_smul_prodMk_sq μ hAc.isClosed.measurableSet
      hAc.measure_lt_top.ne (fun z hz ↦ (hu z hz).differentiableAt (by norm_num))
      (ContinuousOn.integrableOn_compact hAc fun z hz ↦ ((((hu z hz).fderiv_right (m := 2)
        (by norm_num)).continuousAt.clm_apply continuousAt_const).norm.pow 2).continuousWithinAt)]
    have hV : volume.real A ≤ π * b ^ 2 := Complex.volume_real_setOf_le_norm_sub_le_le z₀ le_rfl
    have hbx : b ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hb0 hb.le 2
    nlinarith [mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left hbx pi_pos.le))
      (sq_nonneg μ)]
  -- The scaled derivative of the graph is at most `(1 + M) √(μ² + 1) x`.
  have hGd (z : ℂ) (hz : z ∈ A) : ‖z - z₀‖ * ‖fderiv ℝ G z‖ ≤ (1 + M) * √(μ ^ 2 + 1) * x := by
    have h1 : ‖fderiv ℝ G z‖ ≤ (1 + M) * ‖fderiv ℝ G z 1‖ :=
      (fderiv ℝ G z).norm_le_of_apply_I_eq (hG z hz).2.1 (hG z hz).2.2.2.1 le_rfl
    have hzx : ‖z - z₀‖ ≤ x := hz.2.trans hb.le
    have h2 : ‖z - z₀‖ * ‖fderiv ℝ G z 1‖ ≤ √(μ ^ 2 + 1) * x := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        norm_fderiv_toLp_smul_prodMk_sq μ ((hu z hz).differentiableAt (by norm_num))]
      have h3 := mul_self_le_mul_self (by positivity) (hd z hz).le
      nlinarith [mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg _) hzx)
        (sq_nonneg μ)]
    calc ‖z - z₀‖ * ‖fderiv ℝ G z‖ ≤ ‖z - z₀‖ * ((1 + M) * ‖fderiv ℝ G z 1‖) := by gcongr
      _ = (1 + M) * (‖z - z₀‖ * ‖fderiv ℝ G z 1‖) := by ring
      _ ≤ (1 + M) * (√(μ ^ 2 + 1) * x) := by gcongr
      _ = (1 + M) * √(μ ^ 2 + 1) * x := by ring
  have h := hdiam (u := G) (z₀ := z₀) (a := a) (b := b) (c := c') (M := M) ha hc'
    (fun z hz ↦ (hG z hz).1) (fun z hz ↦ (hG z hz).2.1) (fun z hz ↦ (hG z hz).2.2.1)
    (fun z hz ↦ (hG z hz).2.2.2.1) (fun z hz ↦ (hG z hz).2.2.2.2) (hEG.trans hxδ') hGd w₁ hw₁
    w₂ hw₂
  -- `u` is the second component of its graph.
  calc ‖u w₁ - u w₂‖ ≤ ‖G w₁ - G w₂‖ := by simpa [G] using WithLp.norm_snd_le (x := G w₁ - G w₂)
    _ ≤ g x := h.trans (by simp only [g]; gcongr)
    _ < ε := hgx

end TauCeti.Floer
