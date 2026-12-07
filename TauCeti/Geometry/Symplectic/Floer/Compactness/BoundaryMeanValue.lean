/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Graph.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Boundary.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The boundary mean-value inequality for Floer half-discs

Let `V` be a real inner product space, `J : V → (V →L[ℝ] V)` an almost complex structure and
`X : V → (ℂ →L[ℝ] V)` a Hamiltonian one-form, both independent of the domain point, and `L ⊆ V`
a closed subspace. For a real number `ε` consider the Floer equation of the one-form `ε X`,

`∂ₜu - ε X(u) i = J(u) (∂ₛu - ε X(u) 1)`,

on a half-disc `{0 ≤ im y} ∩ B_r(x₀)` of the closed upper half-plane, with the boundary condition
`u(y) ∈ L` on the real axis. Derivatives are taken within the closed upper half-plane.

Suppose that along `L` the structure `J` maps `L` into `Lᗮ` and the one-form satisfies
`X(x) i - J(x) X(x) 1 ∈ Lᗮ`. For the Floer equation `∂ₛu + J (∂ₜu - X_H(u)) = 0` of a constant
compatible structure and a Hamiltonian `H` this says that `L` is isotropic and that the gradient
of `H` is tangent to `L` along `L`, as for the zero section of a cotangent space and a function
of the base. Then the graph `w ↦ (ε w, u w)` is a holomorphic half-disc in `ℂ × V` for Gromov's
structure `TauCeti.Floer.graphStructure` of `J` and `X`, which does not depend on `ε`, with
boundary on `ℝ × L`; and `ℝ × L` satisfies the same orthogonality condition. So the boundary
mean-value inequality for holomorphic half-discs
(`TauCeti.pi_mul_sq_mul_norm_fderivWithin_one_sq_le_sixteen_mul_setIntegral_inter_ball`) applies
to the graph, whose energy is `ε²` times the area of the half-disc plus the energy of `u`.

The result
(`TauCeti.Floer.exists_pos_forall_pi_mul_sq_mul_norm_fderivWithin_one_sq_le_of_small_energy`) is a
threshold `δ > 0`, uniform over `|ε| ≤ 1` and over solutions with image in a compact set `K`,
such that if `π r² + ∫ ‖∂ₛu‖² < δ` over the half-disc, then

`π ρ² ‖∂ₛu(z)‖² ≤ 16 (π r² + ∫_{{0 ≤ im y} ∩ B_r(x₀)} ‖∂ₛu‖²)`

at every point `z` of the closed upper half-plane with `B_ρ(z) ⊆ B_r(x₀)`. This is the boundary
counterpart of
`TauCeti.Floer.exists_pos_forall_pi_mul_sq_mul_norm_fderiv_one_sq_le_of_small_energy`, and
bounds the derivative of Floer strips of small energy with Lagrangian boundary conditions up to the
boundary. The uniformity in `ε` is what the comparison of the Floer strips of a small
multiple `ε H` with the gradient lines of `H` needs, and the sign of `ε` changes when the strip is
turned upside down to treat its upper edge.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.3 (the mean-value inequality and its boundary
  version) and Section 8.1 (the graph construction for the inhomogeneous equation).
-/

public section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology
open scoped RealInnerProductSpace

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Graph

variable {J : V → V →L[ℝ] V} {X : V → ℂ →L[ℝ] V} {L : Submodule ℝ V}

/-- The boundary condition `ℝ × L` of the graph of a half-disc with boundary on `L`. -/
private noncomputable def graphBoundary (L : Submodule ℝ V) : Submodule ℝ (WithLp 2 (ℂ × V)) :=
  ((LinearMap.ker Complex.imLm).prod L).comap (WithLp.linearEquiv 2 ℝ (ℂ × V)).toLinearMap

private theorem mem_graphBoundary {p : WithLp 2 (ℂ × V)} :
    p ∈ graphBoundary L ↔ p.fst.im = 0 ∧ p.snd ∈ L := by
  simp [graphBoundary]

private theorem isClosed_graphBoundary (hL : IsClosed (L : Set V)) :
    IsClosed (graphBoundary L : Set (WithLp 2 (ℂ × V))) := by
  have h : (graphBoundary L : Set (WithLp 2 (ℂ × V))) =
      WithLp.ofLp ⁻¹' ({y : ℂ | y.im = 0} ×ˢ (L : Set V)) := by
    ext p
    simp [mem_graphBoundary]
  rw [h]
  exact ((isClosed_eq continuous_im continuous_const).prod hL).preimage
    (WithLp.prod_continuous_ofLp 2 ℂ V)

/-- Gromov's structure of autonomous data maps `ℝ × L` into its orthogonal complement at a point
of `ℝ × L`, when `J` maps `L` into `Lᗮ` and `X i - J X 1 ∈ Lᗮ` there. -/
private theorem inner_graphStructure_eq_zero {p : WithLp 2 (ℂ × V)}
    (hJL : ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p.snd w⟫ = 0)
    (hXL : ∀ v ∈ L, ⟪v, X p.snd I - J p.snd (X p.snd 1)⟫ = 0)
    {a b : WithLp 2 (ℂ × V)} (ha : a ∈ graphBoundary L) (hb : b ∈ graphBoundary L) :
    ⟪a, graphStructure (fun q ↦ J q.2) (fun q ↦ X q.2) p b⟫ = 0 := by
  rw [mem_graphBoundary] at ha hb
  -- The first coordinates of `a` and `b` are real.
  set α := a.fst.re
  set β := b.fst.re
  have ha1 : a.fst = (α : ℂ) := Complex.ext rfl (by simp [ha.1])
  have hb1 : b.fst = (β : ℂ) := Complex.ext rfl (by simp [hb.1])
  have hX : X p.snd b.fst = β • X p.snd 1 := by
    rw [hb1, ← map_smul, Complex.real_smul, mul_one]
  have hXI : X p.snd (I * b.fst) = β • X p.snd I := by
    rw [hb1, ← map_smul, Complex.real_smul, mul_comm]
  rw [graphStructure_apply, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
  rw [hX, hXI, map_sub, map_smul, inner_add_right, inner_sub_right, inner_smul_right,
    inner_smul_right, hJL _ ha.2 _ hb.2, Complex.inner, ha1, hb1]
  have h := hXL _ ha.2
  rw [inner_sub_right] at h
  simp only [mul_re, I_re, ofReal_re, I_im, ofReal_im, conj_ofReal]
  linear_combination β * h

/-- Near a point of `ℝ × L` lying over `W`, Gromov's structure maps `ℝ × L` into its orthogonal
complement, when `J` maps `L` into `Lᗮ` and `X i - J X 1 ∈ Lᗮ` along `L ∩ W`. -/
private theorem eventually_inner_graphStructure_eq_zero {W : Set V} (hW : IsOpen W)
    (hJL : ∀ x ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J x w⟫ = 0)
    (hXL : ∀ x ∈ (L : Set V) ∩ W, ∀ v ∈ L, ⟪v, X x I - J x (X x 1)⟫ = 0)
    {p₀ : WithLp 2 (ℂ × V)} (hp₀ : p₀.snd ∈ W) :
    ∀ᶠ p in 𝓝[graphBoundary L] p₀, ∀ a ∈ graphBoundary L, ∀ b ∈ graphBoundary L,
      ⟪a, graphStructure (fun q ↦ J q.2) (fun q ↦ X q.2) p b⟫ = 0 := by
  have hnhds : {p : WithLp 2 (ℂ × V) | p.snd ∈ W} ∈ 𝓝 p₀ :=
    (hW.preimage (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℂ V))).mem_nhds hp₀
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnhds] with p hpL hpW
  exact fun a ha b hb ↦ inner_graphStructure_eq_zero
    (hJL _ ⟨(mem_graphBoundary.1 hpL).2, hpW⟩) (hXL _ ⟨(mem_graphBoundary.1 hpL).2, hpW⟩) ha hb

/-- Gromov's structure of autonomous data, and all its derivatives, do not depend on the first
coordinate. -/
private theorem iteratedFDeriv_graphStructure_eq (n : ℕ) (p : WithLp 2 (ℂ × V)) :
    iteratedFDeriv ℝ n (graphStructure (fun q ↦ J q.2) (fun q ↦ X q.2)) p =
      iteratedFDeriv ℝ n (graphStructure (fun q ↦ J q.2) (fun q ↦ X q.2))
        (WithLp.toLp 2 (0, p.snd)) := by
  set a : WithLp 2 (ℂ × V) := WithLp.toLp 2 (-p.fst, 0)
  have hinv : (fun y ↦ graphStructure (fun q ↦ J q.2) (fun q ↦ X q.2) (y + a)) =
      graphStructure (fun q ↦ J q.2) (fun q ↦ X q.2) := by
    funext y
    ext1 ζ
    simp [a]
  have hpa : p + a = WithLp.toLp 2 (0, p.snd) := by
    rw [WithLp.ext_iff, Prod.ext_iff]
    simp [a]
  rw [← hpa, ← iteratedFDeriv_comp_add_right, hinv]

/-- The derivative of the graph `w ↦ (ε w, u w)` within the closed upper half-plane, at a point
of a half-disc on which `u` is `C¹`. -/
private theorem fderivWithin_graph_apply {u : ℂ → V} {x₀ : ℂ} {s : ℝ}
    (hu : ContDiffOn ℝ 1 u ({y | 0 ≤ y.im} ∩ ball x₀ s)) (ε : ℝ) {y : ℂ}
    (hy : y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x₀ s) (ζ : ℂ) :
    fderivWithin ℝ (fun w ↦ WithLp.toLp 2 (ε • w, u w)) {y | 0 ≤ y.im} y ζ =
      WithLp.toLp 2 (ε • ζ, fderivWithin ℝ u {y | 0 ≤ y.im} y ζ) := by
  have hdu : DifferentiableWithinAt ℝ u {y | 0 ≤ y.im} y :=
    (differentiableWithinAt_inter (isOpen_ball.mem_nhds hy.2)).1
      (hu.differentiableOn one_ne_zero y hy)
  have h : HasFDerivWithinAt (fun w ↦ WithLp.toLp 2 (ε • w, u w))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).symm.toContinuousLinearMap.comp
        ((ε • ContinuousLinearMap.id ℝ ℂ).prod (fderivWithin ℝ u {y | 0 ≤ y.im} y)))
      {y | 0 ≤ y.im} y :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).symm.hasFDerivAt.comp_hasFDerivWithinAt y
      (((hasFDerivAt_id y).const_smul ε).hasFDerivWithinAt.prodMk hdu.hasFDerivWithinAt)
  rw [h.fderivWithin (uniqueDiffOn_setOfPred_le_im 0 y hy.1)]
  simp

/-- The energy of the graph `w ↦ (ε w, u w)`, `|ε| ≤ 1`, over a half-disc of radius `r ≥ 0` is at
most `π r²` plus the energy of `u`. -/
private theorem setIntegral_norm_fderivWithin_graph_sq_le {u : ℂ → V} {x₀ : ℂ} {r s ε : ℝ}
    (hu : ContDiffOn ℝ 1 u ({y | 0 ≤ y.im} ∩ ball x₀ s)) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hε : |ε| ≤ 1)
    (hint : IntegrableOn (fun y ↦ ‖fderivWithin ℝ u {y | 0 ≤ y.im} y 1‖ ^ 2)
      ({y | 0 ≤ y.im} ∩ ball x₀ r)) :
    ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r,
        ‖fderivWithin ℝ (fun w ↦ WithLp.toLp 2 (ε • w, u w)) {y | 0 ≤ y.im} y 1‖ ^ 2 ≤
      π * r ^ 2 + ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r,
        ‖fderivWithin ℝ u {y | 0 ≤ y.im} y 1‖ ^ 2 := by
  have hmeas : MeasurableSet ({y : ℂ | 0 ≤ y.im} ∩ ball x₀ r) :=
    (measurableSet_le measurable_const measurable_im).inter measurableSet_ball
  have hpt : ∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r,
      ‖fderivWithin ℝ (fun w ↦ WithLp.toLp 2 (ε • w, u w)) {y | 0 ≤ y.im} y 1‖ ^ 2 =
        ε ^ 2 + ‖fderivWithin ℝ u {y | 0 ≤ y.im} y 1‖ ^ 2 := fun y hy ↦ by
    rw [fderivWithin_graph_apply hu ε (inter_subset_inter_right _ (ball_subset_ball hrs) hy),
      WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [setIntegral_congr_fun hmeas hpt, integral_add
      (integrableOn_const ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne)
      hint, setIntegral_const, smul_eq_mul]
  have hvol : volume.real ({y : ℂ | 0 ≤ y.im} ∩ ball x₀ r) ≤ π * r ^ 2 :=
    (measureReal_mono inter_subset_right measure_ball_lt_top.ne).trans_eq (volume_real_ball x₀ hr)
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith [abs_nonneg ε, sq_abs ε]
  nlinarith [measureReal_nonneg (μ := volume) (s := {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r)]

/-- Gromov's structure of autonomous `C²` data on `W` is `C²` on `ℂ × W`, and it and its first two
derivatives are bounded over `ℂ × K` for compact `K ⊆ W`. -/
private theorem exists_bound_iteratedFDeriv_graphStructure {W K : Set V} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 J W) (hX : ContDiffOn ℝ 2 X W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ContDiffOn ℝ 2 (graphStructure (fun q : ℂ × V ↦ J q.2) (fun q ↦ X q.2))
        (WithLp.ofLp ⁻¹' (univ ×ˢ W)) ∧
      ∃ C, 0 ≤ C ∧ ∀ i ≤ 2, ∀ p : WithLp 2 (ℂ × V), p.snd ∈ K →
        ‖iteratedFDeriv ℝ i (graphStructure (fun q : ℂ × V ↦ J q.2) (fun q ↦ X q.2)) p‖ ≤ C := by
  have hG : ContDiffOn ℝ 2 (graphStructure (fun q : ℂ × V ↦ J q.2) (fun q ↦ X q.2))
      (WithLp.ofLp ⁻¹' (univ ×ˢ W)) :=
    contDiffOn_graphStructure (hJ.comp contDiffOn_snd fun _ hq ↦ hq.2)
      (hX.comp contDiffOn_snd fun _ hq ↦ hq.2)
  obtain ⟨C, hC0, hC⟩ := hG.exists_nonneg_bound_iteratedFDeriv_of_isOpen (n := 2)
    ((isOpen_univ.prod hW).preimage (WithLp.prod_continuous_ofLp 2 ℂ V))
    (hK.image (WithLp.prod_continuous_toLp 2 ℂ V |>.comp (continuous_const.prodMk continuous_id)))
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨trivial, hKW hx⟩)
  -- Since the structure does not depend on the first coordinate, the bounds on `{0} × K` hold
  -- over `ℂ × K`.
  refine ⟨hG, C, hC0, fun i hi p hp ↦ ?_⟩
  rw [iteratedFDeriv_graphStructure_eq]
  exact hC i hi _ ⟨p.snd, hp, rfl⟩

/-- **The boundary mean-value inequality for the graph, at fixed radii.** Let `C` bound Gromov's
structure of `J` and `X` and its first two derivatives over `K`, and let `u` be `C³` on a half-disc
`{0 ≤ im y} ∩ B_s(x₀)` with `r < s`, solving the Floer equation of `ε X`, `|ε| ≤ 1`, on the smaller
half-disc `{0 ≤ im y} ∩ B_r(x₀)` with image in `K` and boundary values in `L`. If the energy
`π r² + ∫ ‖∂ₛu‖²` over the smaller half-disc is below `π / (16 A)`, then
`π ρ² ‖∂ₛu(z)‖² ≤ 16 (π r² + ∫ ‖∂ₛu‖²)` for every `B_ρ(z) ⊆ B_r(x₀)` with `0 ≤ im z`. The graph
`w ↦ (ε w, u w)` is a holomorphic half-disc with boundary on `ℝ × L`, and its energy is at most
`π r² + ∫ ‖∂ₛu‖²`. -/
private theorem pi_mul_sq_mul_norm_fderivWithin_one_sq_le_of_lt {W K : Set V} {C : ℝ}
    (hW : IsOpen W)
    (hG : ContDiffOn ℝ 2 (graphStructure (fun q : ℂ × V ↦ J q.2) (fun q ↦ X q.2))
      (WithLp.ofLp ⁻¹' (univ ×ˢ W)))
    (hCK : ∀ i ≤ 2, ∀ p : WithLp 2 (ℂ × V), p.snd ∈ K →
      ‖iteratedFDeriv ℝ i (graphStructure (fun q : ℂ × V ↦ J q.2) (fun q ↦ X q.2)) p‖ ≤ C)
    (hKW : K ⊆ W) (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hL : IsClosed (L : Set V))
    (hJL : ∀ x ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J x w⟫ = 0)
    (hXL : ∀ x ∈ (L : Set V) ∩ W, ∀ v ∈ L, ⟪v, X x I - J x (X x 1)⟫ = 0)
    {ε : ℝ} {u : ℂ → V} {x₀ z : ℂ} {r s ρ : ℝ} (hε : |ε| ≤ 1) (hx₀ : 0 ≤ x₀.im)
    (hz : 0 ≤ z.im) (hρ : 0 ≤ ρ) (hzρ : ball z ρ ⊆ ball x₀ r) (hr : 0 ≤ r) (hrs : r < s)
    (hu : ContDiffOn ℝ 3 u ({y | 0 ≤ y.im} ∩ ball x₀ s))
    (hint : IntegrableOn (fun y ↦ ‖fderivWithin ℝ u {y | 0 ≤ y.im} y 1‖ ^ 2)
      ({y | 0 ≤ y.im} ∩ ball x₀ r))
    (hCR : ∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r,
      fderivWithin ℝ u {y | 0 ≤ y.im} y I - ε • X (u y) I =
        J (u y) (fderivWithin ℝ u {y | 0 ≤ y.im} y 1 - ε • X (u y) 1))
    (huL : ∀ y ∈ ball x₀ r, y.im = 0 → u y ∈ L)
    (huK : ∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r, u y ∈ K)
    (hsmall : 16 * (4 * C * C + 2 * C ^ 2 + 8 * C ^ 2 * C ^ 2) * (π * r ^ 2 +
      ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {y | 0 ≤ y.im} y 1‖ ^ 2) < π) :
    π * ρ ^ 2 * ‖fderivWithin ℝ u {y | 0 ≤ y.im} z 1‖ ^ 2 ≤
      16 * (π * r ^ 2 + ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r,
        ‖fderivWithin ℝ u {y | 0 ≤ y.im} y 1‖ ^ 2) := by
  set H : Set ℂ := {y | 0 ≤ y.im}
  set G := graphStructure (fun q : ℂ × V ↦ J q.2) (fun q ↦ X q.2)
  have hWo : IsOpen (WithLp.ofLp ⁻¹' (univ ×ˢ W) : Set (WithLp 2 (ℂ × V))) :=
    (isOpen_univ.prod hW).preimage (WithLp.prod_continuous_ofLp 2 ℂ V)
  have hsub : H ∩ ball x₀ r ⊆ H ∩ ball x₀ s := inter_subset_inter_right _ (ball_subset_ball hrs.le)
  have hsubc : H ∩ closedBall x₀ r ⊆ H ∩ ball x₀ s :=
    inter_subset_inter_right _ (closedBall_subset_ball hrs)
  have hS : UniqueDiffOn ℝ (H ∩ ball x₀ s) := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hmeas : MeasurableSet (H ∩ ball x₀ r) :=
    (measurableSet_le measurable_const measurable_im).inter measurableSet_ball
  -- The graph `v w = (ε w, u w)`, with derivative `(ε, ∂ₛu)` in the direction `1`.
  set v : ℂ → WithLp 2 (ℂ × V) := fun w ↦ WithLp.toLp 2 (ε • w, u w)
  have hv : ContDiffOn ℝ 3 v (H ∩ ball x₀ s) :=
    WithLp.contDiff_toLp.comp_contDiffOn ((contDiff_id.const_smul ε).contDiffOn.prodMk hu)
  have hu1 : ContDiffOn ℝ 1 u (H ∩ ball x₀ s) := hu.of_le (by norm_num)
  have hdv : ∀ y ∈ H ∩ ball x₀ s, ∀ ζ, fderivWithin ℝ v H y ζ =
      WithLp.toLp 2 (ε • ζ, fderivWithin ℝ u H y ζ) := fun y hy ζ ↦
    fderivWithin_graph_apply hu1 ε hy ζ
  have hEv := setIntegral_norm_fderivWithin_graph_sq_le hu1 hr hrs.le hε hint
  have h : π * ρ ^ 2 * ‖fderivWithin ℝ v H z 1‖ ^ 2 ≤
      16 * ∫ y in H ∩ ball x₀ r, ‖fderivWithin ℝ v H y 1‖ ^ 2 :=
    pi_mul_sq_mul_norm_fderivWithin_one_sq_le_sixteen_mul_setIntegral_inter_ball
      (u := v) (J := G) (L := graphBoundary L) (a := C) (b := C) (c := C) hx₀ hz hρ hzρ
      (isClosed_graphBoundary hL) (hv.mono hsub)
      (((hv.continuousOn_fderivWithin hS (by norm_num)).clm_apply
        (continuousOn_const (c := (1 : ℂ)))).mono hsubc |>.congr fun y hy ↦
          (congrArg (fun D ↦ D 1) (fderivWithin_inter (𝕜 := ℝ) (f := v) (s := H)
            (isOpen_ball.mem_nhds (hsubc hy).2))).symm)
      (fun y hy ↦ by
        rw [hdv y (hsub hy), hdv y (hsub hy), graphStructure_apply]
        have hI : I * (ε • (1 : ℂ)) = ε • I := by rw [mul_smul_comm, mul_one]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_smul, hI]
        rw [sub_eq_iff_eq_add.1 (hCR y hy)])
      (fun y hy hy0 ↦ mem_graphBoundary.2 ⟨by simp [v, hy0], huL y hy hy0⟩)
      (fun y hy hy0 ↦ eventually_inner_graphStructure_eq_zero hW hJL hXL
        (hKW (huK y ⟨hy0.ge, hy⟩)))
      (fun y hy ↦ hG.contDiffAt (hWo.mem_nhds ⟨trivial, hKW (huK y hy)⟩))
      (fun y hy ↦ graphStructure_graphStructure (hJsq _ (huK y hy)))
      (fun y hy ↦ by simpa using hCK 0 (by norm_num) (v y) (huK y hy))
      (fun y hy ↦ by simpa [norm_iteratedFDeriv_one] using hCK 1 (by norm_num) (v y) (huK y hy))
      (fun y hy ↦ hCK 2 le_rfl (v y) (huK y hy))
      (by
        have hEv0 : 0 ≤ ∫ y in H ∩ ball x₀ r, ‖fderivWithin ℝ v H y 1‖ ^ 2 :=
          setIntegral_nonneg hmeas fun _ _ ↦ sq_nonneg _
        have hA0 : 0 ≤ 4 * C * C + 2 * C ^ 2 + 8 * C ^ 2 * C ^ 2 := by
          nlinarith [mul_self_nonneg C, mul_self_nonneg (C ^ 2)]
        nlinarith [mul_le_mul_of_nonneg_left hEv (by positivity : (0 : ℝ) ≤
          16 * (4 * C * C + 2 * C ^ 2 + 8 * C ^ 2 * C ^ 2)), hEv0, hA0])
  rcases hρ.eq_or_lt with rfl | hρ'
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
    positivity
  rw [hdv z (hsub ⟨hz, hzρ (mem_ball_self hρ')⟩), WithLp.prod_norm_sq_eq_of_L2] at h
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, norm_one, mul_one,
    Real.norm_eq_abs, sq_abs] at h
  nlinarith [mul_nonneg (mul_nonneg pi_pos.le (sq_nonneg ρ)) (sq_nonneg ε)]

end Graph

/-- **The boundary mean-value inequality for Floer half-discs.** Let `J` and `X` be `C²` on an
open set `W` containing a compact set `K`, with `J(x)² = -1` on `K`, and let `L` be a closed
subspace such that, at every point `x ∈ L ∩ W`, `J(x)` maps `L` into `Lᗮ` and
`X(x) i - J(x) X(x) 1 ∈ Lᗮ`. There is a threshold `δ > 0` with the following property, for every
`ε` with `|ε| ≤ 1`. Let `u` be `C³` on the half-disc `{0 ≤ im y} ∩ B_r(x₀)`, for `x₀` in the closed
upper half-plane, with `‖∂ₛu‖²` integrable there, solving
`∂ₜu - ε X(u) i = J(u)(∂ₛu - ε X(u) 1)` with image in `K` and mapping the points of the real axis
into `L`. If `π r² + ∫ ‖∂ₛu‖² < δ` over the half-disc, then every point `z` of the closed upper
half-plane and every disc `B_ρ(z) ⊆ B_r(x₀)` satisfy
`π ρ² ‖∂ₛu(z)‖² ≤ 16 (π r² + ∫_{{0 ≤ im y} ∩ B_r(x₀)} ‖∂ₛu‖²)`.
Derivatives are taken within the closed upper half-plane. -/
theorem exists_pos_forall_pi_mul_sq_mul_norm_fderivWithin_one_sq_le_of_small_energy
    {J : V → V →L[ℝ] V} {X : V → ℂ →L[ℝ] V} {L : Submodule ℝ V} {W K : Set V}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hX : ContDiffOn ℝ 2 X W) (hK : IsCompact K)
    (hKW : K ⊆ W) (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hL : IsClosed (L : Set V))
    (hJL : ∀ x ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J x w⟫ = 0)
    (hXL : ∀ x ∈ (L : Set V) ∩ W, ∀ v ∈ L, ⟪v, X x I - J x (X x 1)⟫ = 0) :
    ∃ δ > 0, ∀ ⦃ε : ℝ⦄ ⦃u : ℂ → V⦄ ⦃x₀ z : ℂ⦄ ⦃r ρ : ℝ⦄, |ε| ≤ 1 → 0 ≤ x₀.im → 0 ≤ z.im →
      0 ≤ ρ → ball z ρ ⊆ ball x₀ r →
      ContDiffOn ℝ 3 u ({y | 0 ≤ y.im} ∩ ball x₀ r) →
      IntegrableOn (fun y ↦ ‖fderivWithin ℝ u {y | 0 ≤ y.im} y 1‖ ^ 2)
        ({y | 0 ≤ y.im} ∩ ball x₀ r) →
      (∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r,
        fderivWithin ℝ u {y | 0 ≤ y.im} y I - ε • X (u y) I =
          J (u y) (fderivWithin ℝ u {y | 0 ≤ y.im} y 1 - ε • X (u y) 1)) →
      (∀ y ∈ ball x₀ r, y.im = 0 → u y ∈ L) →
      (∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r, u y ∈ K) →
      π * r ^ 2 + ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r,
          ‖fderivWithin ℝ u {y | 0 ≤ y.im} y 1‖ ^ 2 < δ →
      π * ρ ^ 2 * ‖fderivWithin ℝ u {y | 0 ≤ y.im} z 1‖ ^ 2 ≤
        16 * (π * r ^ 2 + ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x₀ r,
          ‖fderivWithin ℝ u {y | 0 ≤ y.im} y 1‖ ^ 2) := by
  set H : Set ℂ := {y | 0 ≤ y.im}
  set G := graphStructure (fun q : ℂ × V ↦ J q.2) (fun q ↦ X q.2)
  obtain ⟨hG, C, hC0, hCK⟩ := exists_bound_iteratedFDeriv_graphStructure hW hJ hX hK hKW
  set A := 4 * C * C + 2 * C ^ 2 + 8 * C ^ 2 * C ^ 2
  refine ⟨π / (16 * (A + 1)), by positivity,
    fun ε u x₀ z r ρ hε hx₀ hz hρ hzρ hu hint hCR huL huK hE ↦ ?_⟩
  set E := ∫ y in H ∩ ball x₀ r, ‖fderivWithin ℝ u H y 1‖ ^ 2
  have hδ : 16 * (A + 1) * (π * r ^ 2 + E) < π := by
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hE
  rcases hρ.eq_or_lt with rfl | hρ
  · have hR0 : 0 ≤ 16 * (π * r ^ 2 + E) := by positivity
    simpa using hR0
  have hzr : ρ + dist z x₀ ≤ r := (ball_subset_ball_iff hρ).1 hzρ
  -- On each smaller half-disc `{0 ≤ im y} ∩ B_{r - t}(x₀)`, `0 < t < ρ`, the inequality holds with
  -- `ρ - t` in place of `ρ`, since `u` is `C³` on the larger half-disc of radius `r`.
  have hsmall : ∀ t ∈ Ioo 0 ρ,
      π * (ρ - t) ^ 2 * ‖fderivWithin ℝ u H z 1‖ ^ 2 ≤ 16 * (π * r ^ 2 + E) := by
    rintro t ⟨ht0, htρ⟩
    have hsub : H ∩ ball x₀ (r - t) ⊆ H ∩ ball x₀ r :=
      inter_subset_inter_right _ (ball_subset_ball (by linarith))
    have hmono : ∫ y in H ∩ ball x₀ (r - t), ‖fderivWithin ℝ u H y 1‖ ^ 2 ≤ E :=
      setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hsub)
    have hr2 : π * (r - t) ^ 2 ≤ π * r ^ 2 := by
      have : 0 ≤ r - t := by linarith [dist_nonneg (x := z) (y := x₀)]
      gcongr
      linarith
    have h := pi_mul_sq_mul_norm_fderivWithin_one_sq_le_of_lt (s := r) hW hG hCK hKW hJsq hL hJL
      hXL hε hx₀ hz (by linarith)
      (Metric.ball_subset_ball' (show ρ - t + dist z x₀ ≤ r - t by linarith))
      (by linarith [dist_nonneg (x := z) (y := x₀)]) (by linarith) hu (hint.mono_set hsub)
      (fun y hy ↦ hCR y (hsub hy)) (fun y hy ↦ huL y (ball_subset_ball (by linarith) hy))
      (fun y hy ↦ huK y (hsub hy)) (by
        have h1 : π * (r - t) ^ 2 + ∫ y in H ∩ ball x₀ (r - t), ‖fderivWithin ℝ u H y 1‖ ^ 2 ≤
            π * r ^ 2 + E := by linarith
        have h0 : 0 ≤ π * (r - t) ^ 2 + ∫ y in H ∩ ball x₀ (r - t),
            ‖fderivWithin ℝ u H y 1‖ ^ 2 :=
          add_nonneg (by positivity) (setIntegral_nonneg ((measurableSet_le measurable_const
            measurable_im).inter measurableSet_ball) fun _ _ ↦ sq_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * A)])
    linarith
  -- Let `t` tend to `0`.
  have hlim : Tendsto (fun t : ℝ ↦ π * (ρ - t) ^ 2 * ‖fderivWithin ℝ u H z 1‖ ^ 2) (𝓝[>] 0)
      (𝓝 (π * ρ ^ 2 * ‖fderivWithin ℝ u H z 1‖ ^ 2)) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦
      π * (ρ - t) ^ 2 * ‖fderivWithin ℝ u H z 1‖ ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT hρ] with t ht using hsmall t ht)

end TauCeti.Floer
