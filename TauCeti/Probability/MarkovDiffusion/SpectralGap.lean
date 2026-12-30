/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.CurvatureDimension
public import TauCeti.Probability.MarkovDiffusion.Ergodic
public import TauCeti.Probability.MarkovDiffusion.Poincare
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Spectral gap from integrated curvature

The integrated curvature-dimension estimate passes to the graph of the generator when
the test algebra is a core (`TauCeti.DiffusionTriple.CD.integral_le_generator`).
For positive curvature this bounds the energy by a multiple of the squared generator norm.
On an ergodic probability space this implies the Poincaré inequality with the same constant
(`TauCeti.DiffusionTriple.CD.poincareInequality`).

The key duality argument uses density of the generator range in the orthogonal complement
of its kernel. Ergodicity puts every centered function in this closure. Conservativeness
is needed only in the reverse argument, to pair generator values against centered functions
without changing the pairing.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2014, (3.3.8), Propositions 4.8.1 and 4.8.3, Theorem 4.8.4.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E} {ρ C : ℝ} {n : ℝ≥0∞}

/-- The integrated curvature-dimension inequality on the entire generator domain under
essential self-adjointness. The energy is written as `-⟪Lu, u⟫`. -/
theorem CD.integral_le_generator (h : T.CD ρ n)
    (hcore : T.generator.HasCore T.testGenerator.domain) (u : T.generator.domain) :
    ρ * -⟪T.generator u, (u : Lp ℝ 2 T.μ)⟫_ℝ + (n⁻¹).toReal * ‖T.generator u‖ ^ 2 ≤
      ‖T.generator u‖ ^ 2 := by
  let s := {p : Lp ℝ 2 T.μ × Lp ℝ 2 T.μ |
    ρ * -⟪p.2, p.1⟫_ℝ + (n⁻¹).toReal * ‖p.2‖ ^ 2 ≤ ‖p.2‖ ^ 2}
  have hs : IsClosed s := isClosed_le (by fun_prop) (by fun_prop)
  have heq := (LinearPMap.hasCore_domain_iff_closure_eq testGenerator_le_generator).mp hcore
  suffices ∀ v : T.generator.domain, ((v : Lp ℝ 2 T.μ), T.generator v) ∈ s from this u
  rw [← heq]
  refine LinearPMap.closure_apply_mem_of_isClosed hs fun v ↦ ?_
  obtain ⟨f, rfl⟩ := exists_eq_toL2 v
  have he := inner_neg_testGenerator_toL2 f f
  rw [LinearPMap.neg_apply, inner_neg_left, dirichletForm_apply] at he
  have hn : ‖T.testGenerator ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩‖ ^ 2 =
      ∫ x, T.L f x ^ 2 ∂T.μ := by
    rw [testGenerator_toL2, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_of_mem (T.L_mem f f.property)).coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  simpa only [s, Set.mem_ofPred_eq, he, hn] using h.integral_le f.property

variable [IsFiniteMeasure T.μ]

/-- Every centered vector is in the closure of the generator range on an ergodic
probability space, even if the semigroup does not preserve constants. -/
theorem Ergodic.sub_const_mem_topologicalClosure_range_generator (h : T.Ergodic)
    (f : Lp ℝ 2 T.μ) :
    f - Lp.const 2 T.μ (∫ x, f x ∂T.μ) ∈ T.generator.toFun.range.topologicalClosure := by
  have := T.isProbabilityMeasure_of_isFiniteMeasure ‹_›
  rw [← Submodule.orthogonal_orthogonal_eq_closure,
    T.isSelfAdjoint_generator.orthogonal_range_eq_ker]
  refine (Submodule.mem_orthogonal _ _).2 fun g hg ↦ ?_
  obtain ⟨c, hc⟩ := ergodic_iff.mp h g (T.generator.mem_ker_iff_mem_graph.mp hg)
  obtain rfl : g = Lp.const 2 T.μ c := Lp.ext (hc.trans (Lp.coeFn_const 2 T.μ c).symm)
  rw [inner_sub_right, L2.inner_const_left, L2.inner_const_left,
    integral_congr_ae (Lp.coeFn_const 2 T.μ _)]
  simp

/-- On an ergodic probability space a bound on energy in terms of the squared generator
norm implies the Poincaré inequality with the same constant. -/
theorem Ergodic.poincareInequality_of_neg_inner_generator_le (h : T.Ergodic)
    (hb : ∀ u : T.generator.domain,
      -⟪T.generator u, (u : Lp ℝ 2 T.μ)⟫_ℝ ≤ C * ‖T.generator u‖ ^ 2) :
    T.PoincareInequality C := by
  rw [poincareInequality_def]
  intro g
  let f : T.closedDirichletForm.domain := ⟨T.toL2 g, toL2_mem_domain_closedDirichletForm g⟩
  let x := T.toL2 g
  let y := x - Lp.const 2 T.μ (∫ t, x t ∂T.μ)
  let s := {z : Lp ℝ 2 T.μ | ⟪z, x⟫_ℝ ^ 2 ≤ C * ‖z‖ ^ 2 * T.closedDirichletForm.form f f}
  have hs : IsClosed s := isClosed_le (by fun_prop) (by fun_prop)
  have hr : (T.generator.toFun.range : Set (Lp ℝ 2 T.μ)) ⊆ s := by
    rintro _ ⟨u, rfl⟩
    have hcs := LinearMap.norm_apply_sq_le_re_apply_self_mul
      T.closedDirichletForm.form_apply_eq_star
      (fun v ↦ by simpa using T.closedDirichletForm_form_self_nonneg v)
      ⟨u, domain_generator_le u.property⟩ f
    rw [closedDirichletForm_form_eq_neg_inner_generator,
      closedDirichletForm_form_eq_neg_inner_generator] at hcs
    simpa [s, x] using hcs.trans (mul_le_mul_of_nonneg_right (hb u)
      (T.closedDirichletForm_form_self_nonneg f))
  have hy : y ∈ s := closure_minimal hr hs (h.sub_const_mem_topologicalClosure_range_generator x)
  have := T.isProbabilityMeasure_of_isFiniteMeasure ‹_›
  have hi : ⟪y, x⟫_ℝ = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right y x, eq_comm, sub_eq_self]
    rw [inner_sub_left, L2.inner_const_right, L2.inner_const_right,
      integral_congr_ae (Lp.coeFn_const 2 T.μ _)]
    simp
  rw [← variance_congr (coeFn_toL2 g), variance_eq_norm_sub_const_sq,
    ← closedDirichletForm_form_toL2]
  simp only [s, Set.mem_ofPred_eq, hi, sq (‖y‖ ^ 2)] at hy
  by_cases hz : y = 0
  · have hnonneg : 0 ≤ C * T.closedDirichletForm.form f f := by
      rcases le_total 0 C with hC | hC
      · exact mul_nonneg hC (T.closedDirichletForm_form_self_nonneg f)
      -- For nonpositive C the generator bound forces every test energy to vanish.
      have hz' := (hb ⟨x, toL2_mem_domain_generator g⟩).trans
        (mul_nonpos_of_nonpos_of_nonneg hC (sq_nonneg _))
      rw [← closedDirichletForm_form_eq_neg_inner_generator _ f] at hz'
      exact mul_nonneg_of_nonpos_of_nonpos hC hz'
    exact le_trans (le_of_eq (by simp [hz] : ‖y‖ ^ 2 = 0)) hnonneg
  exact le_of_mul_le_mul_left (by linarith only [hy]) (pow_pos (norm_pos_iff.mpr hz) 2)

/-- For a conservative probability triple, Poincaré bounds the energy of every generator
domain vector by the squared norm of its image times the Poincaré constant. -/
theorem PoincareInequality.neg_inner_generator_le (h : T.PoincareInequality C)
    (hc : T.Conservative) (u : T.generator.domain) :
    -⟪T.generator u, (u : Lp ℝ 2 T.μ)⟫_ℝ ≤ C * ‖T.generator u‖ ^ 2 := by
  let x : Lp ℝ 2 T.μ := u
  let y := x - Lp.const 2 T.μ (∫ t, x t ∂T.μ)
  have h1 : Lp.const 2 T.μ (1 : ℝ) ∈ T.generator.ker := by
    rw [LinearPMap.mem_ker_iff_mem_graph, mem_graph_generator_zero_iff_semigroup]
    exact conservative_iff_semigroup_const_one.mp hc
  have hm := Submodule.inner_right_of_mem_orthogonal h1
    (isFormalAdjoint_generator.apply_mem_orthogonal_ker u)
  rw [L2.inner_const_one] at hm
  have hi : ⟪T.generator u, y⟫_ℝ = ⟪T.generator u, x⟫_ℝ := by
    rw [inner_sub_right, L2.inner_const_right, hm, inner_zero_left, sub_zero]
  have hp := poincareInequality_iff_closedDirichletForm.mp h ⟨u, domain_generator_le u.property⟩
  rw [variance_eq_norm_sub_const_sq, closedDirichletForm_form_eq_neg_inner_generator] at hp
  have hcs := real_inner_mul_inner_self_le (T.generator u) y
  rw [hi, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  rcases (inner_generator_self_nonpos u).eq_or_lt with he | he
  · have hk : (x, 0) ∈ T.generator.graph := by
      refine mem_graph_generator_zero_iff_closedDirichletForm.mpr
        ⟨domain_generator_le u.property, ?_⟩
      rw [closedDirichletForm_form_eq_neg_inner_generator, he, neg_zero]
    have hz := (LinearPMap.image_iff u.property).mpr hk
    simp [← hz]
  apply le_of_mul_le_mul_left _ (neg_pos.mpr he)
  linarith only [hcs.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg ‖T.generator u‖))]

/-- The generator criterion for Poincaré on a conservative ergodic probability triple
(Bakry–Gentil–Ledoux, Proposition 4.8.3). -/
theorem poincareInequality_iff_neg_inner_generator_le (he : T.Ergodic)
    (hc : T.Conservative) :
    T.PoincareInequality C ↔ ∀ u : T.generator.domain,
      -⟪T.generator u, (u : Lp ℝ 2 T.μ)⟫_ℝ ≤ C * ‖T.generator u‖ ^ 2 :=
  ⟨fun h ↦ h.neg_inner_generator_le hc, he.poincareInequality_of_neg_inner_generator_le⟩

/-- The Bakry–Émery Poincaré inequality with dimension correction. The constant
`(1 - (n⁻¹).toReal) / ρ` is `(n - 1) / (ρ n)` in finite dimension and `1 / ρ` at infinity. -/
theorem CD.poincareInequality (h : T.CD ρ n) (hρ : 0 < ρ) (he : T.Ergodic)
    (hcore : T.generator.HasCore T.testGenerator.domain) :
    T.PoincareInequality ((1 - (n⁻¹).toReal) / ρ) := by
  refine he.poincareInequality_of_neg_inner_generator_le fun u ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  linarith only [h.integral_le_generator hcore u]

end TauCeti.DiffusionTriple
