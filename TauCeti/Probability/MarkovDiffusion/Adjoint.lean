/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.Semigroup
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# The adjoint of the test generator

For a diffusion triple, the weak equation tested against the test algebra describes
the Hilbert adjoint of the test generator. The self-adjoint generator lies between the
test generator and this adjoint. Essential self-adjointness means that the test algebra
is an operator core, in which case every weak solution belongs to the generator domain.

We give a criterion in terms of a single positive eigenvalue of the adjoint, useful for
cutoff arguments. In finite measure, constants solve the weak equation with zero right
hand side, so essential self-adjointness implies that the semigroup fixes them.

See D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion
Operators*, Definitions 3.1.9–3.1.10 and the argument of Proposition 3.2.1.
-/

public section

open MeasureTheory LinearPMap
open scoped InnerProductSpace NNReal

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E} {u w : Lp ℝ 2 T.μ}

private theorem inner_testGenerator_toL2 (u : Lp ℝ 2 T.μ) (f : T.A₀) :
    ⟪u, T.testGenerator ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩⟫_ℝ =
      ∫ x, u x * T.L f x ∂T.μ := by
  rw [testGenerator_toL2, L2.inner_toLp]
  simp [mul_comm]

/-- The weak equation for the adjoint of the test generator, tested on the original functions. -/
theorem mem_graph_adjoint_testGenerator_iff :
    (u, w) ∈ T.testGenerator.adjoint.graph ↔ ∀ f : T.A₀,
      ∫ x, w x * (f : E → ℝ) x ∂T.μ = ∫ x, u x * T.L f x ∂T.μ := by
  rw [mem_graph_adjoint_iff dense_domain_testGenerator]
  simp_rw [← inner_toL2_right, ← inner_testGenerator_toL2]
  constructor
  · exact fun h f ↦ h ⟨_, toL2_mem_domain_testGenerator f⟩
  · intro h x
    obtain ⟨f, rfl⟩ := exists_eq_toL2 x
    exact h f

/-- The adjoint domain consists exactly of the functions for which pairing against
the test generator is bounded in the ambient square-integrable norm. -/
theorem mem_domain_adjoint_testGenerator_iff :
    u ∈ T.testGenerator.adjoint.domain ↔ ∃ C : ℝ, ∀ f : T.A₀,
      |∫ x, u x * T.L f x ∂T.μ| ≤ C * ‖T.toL2 f‖ := by
  simp_rw [← inner_testGenerator_toL2]
  constructor
  · intro hu
    let y : T.testGenerator.adjoint.domain := ⟨u, hu⟩
    refine ⟨‖T.testGenerator.adjoint y‖, fun f ↦ ?_⟩
    rw [← adjoint_isFormalAdjoint dense_domain_testGenerator y]
    exact abs_real_inner_le_norm _ _
  · rintro ⟨C, hC⟩
    rw [mem_adjoint_domain_iff]
    refine AddMonoidHomClass.continuous_of_bound _ C fun x ↦ ?_
    obtain ⟨f, rfl⟩ := exists_eq_toL2 x
    rw [LinearMap.comp_apply, innerₛₗ_apply_apply, toFun_eq_coe,
      Real.norm_eq_abs, ← Submodule.norm_coe]
    exact hC f

/-- The self-adjoint generator is a restriction of the adjoint of the test generator. -/
theorem generator_le_adjoint_testGenerator : T.generator ≤ T.testGenerator.adjoint :=
  (isSelfAdjoint_def.mp T.isSelfAdjoint_generator).ge.trans
    (adjoint_anti testGenerator_le_generator dense_domain_testGenerator)

/-- The test algebra is an operator core precisely when the closure of the test
generator is the self-adjoint generator. -/
theorem hasCore_generator_iff_closure_eq :
    T.generator.HasCore T.testGenerator.domain ↔ T.testGenerator.closure = T.generator := by
  constructor
  · intro h
    have hr : T.testGenerator = T.generator.domRestrict T.testGenerator.domain := by
      refine dExt (by rw [domRestrict_domain, inf_eq_left.mpr h.le_domain]) ?_
      intro x y hxy
      exact (testGenerator_le_generator.2 (y := ⟨x, h.le_domain x.property⟩) rfl).trans
        (domRestrict_apply hxy.symm).symm
    exact (congrArg LinearPMap.closure hr).trans h.closure_eq
  · intro h
    exact h ▸ T.testGenerator.closureHasCore

/-- Essential self-adjointness of the test generator is equivalent to the test algebra
being an operator core for the generator. -/
theorem hasCore_generator_iff_isSelfAdjoint_closure :
    T.generator.HasCore T.testGenerator.domain ↔ IsSelfAdjoint T.testGenerator.closure := by
  rw [hasCore_generator_iff_closure_eq]
  refine ⟨fun h ↦ h.symm ▸ T.isSelfAdjoint_generator, fun h ↦ ?_⟩
  have hc := T.isSelfAdjoint_generator.isClosed
  exact eq_of_le_of_isSelfAdjoint h T.isSelfAdjoint_generator
    ((hc.isClosable.closure_mono testGenerator_le_generator).trans_eq hc.closure_eq)

/-- The test algebra is an operator core exactly when the weak adjoint agrees with
the self-adjoint generator. -/
theorem hasCore_generator_iff_adjoint_eq :
    T.generator.HasCore T.testGenerator.domain ↔ T.testGenerator.adjoint = T.generator := by
  have hc := T.isSelfAdjoint_generator.isClosed.isClosable.leIsClosable testGenerator_le_generator
  have hd := dense_domain_testGenerator (T := T)
  rw [hasCore_generator_iff_closure_eq, ← adjoint_adjoint_eq_closure hc hd]
  constructor
  · intro h
    rw [← adjoint_adjoint (adjoint_isClosed hd) (dense_adjoint_domain hc), h]
    exact isSelfAdjoint_def.mp T.isSelfAdjoint_generator
  · intro h
    rw [h]
    exact isSelfAdjoint_def.mp T.isSelfAdjoint_generator

/-- For any fixed positive parameter, essential self-adjointness is equivalent to
absence of nonzero weak eigenfunctions at that parameter. -/
theorem hasCore_generator_iff_eq_zero_of_mem_graph_adjoint {a : ℝ} (ha : 0 < a) :
    T.generator.HasCore T.testGenerator.domain ↔
      ∀ v : Lp ℝ 2 T.μ, (v, a • v) ∈ T.testGenerator.adjoint.graph → v = 0 := by
  rw [hasCore_generator_iff_adjoint_eq]
  constructor
  · intro h v hv
    rw [h, mem_graph_iff] at hv
    obtain ⟨x, hx, hAx⟩ := hv
    have hx0 : x = 0 := by
      apply (T.isMDissipative_generator.1.smul_sub_injective ha)
      simp [hAx, hx]
    exact hx.symm.trans (by simp [hx0])
  · intro h
    refine (eq_of_le_of_smul_sub_surjective_of_injective generator_le_adjoint_testGenerator
      (T.isMDissipative_generator.smul_sub_surjective ha) fun x y hxy ↦ Subtype.ext ?_).symm
    apply sub_eq_zero.mp
    refine h _ ((mem_graph_iff _).2 ⟨x - y, rfl, ?_⟩)
    beta_reduce at hxy
    rw [LinearPMap.map_sub, smul_sub]
    linear_combination (norm := module) -hxy

section Finite

variable [IsFiniteMeasure T.μ]

/-- Constants are weakly harmonic in finite measure, even without a core hypothesis. -/
theorem const_mem_ker_adjoint_testGenerator (c : ℝ) :
    Lp.const 2 T.μ c ∈ T.testGenerator.adjoint.ker := by
  rw [mem_ker_iff_mem_graph, mem_graph_adjoint_testGenerator_iff]
  intro f
  rw [← inner_toL2_right, inner_zero_left, ← inner_testGenerator_toL2, L2.inner_const_left]
  have hL : ∫ x, T.testGenerator ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ x ∂T.μ = 0 := by
    rw [testGenerator_toL2]
    exact (integral_congr_ae (MemLp.coeFn_toLp _)).trans (T.integral_L f f.property)
  rw [hL, inner_zero_right]

/-- In finite measure, essential self-adjointness puts every constant in the kernel
of the self-adjoint generator. -/
theorem const_mem_ker_generator (h : T.generator.HasCore T.testGenerator.domain) (c : ℝ) :
    Lp.const 2 T.μ c ∈ T.generator.ker := by
  rw [← hasCore_generator_iff_adjoint_eq.mp h]
  exact const_mem_ker_adjoint_testGenerator c

/-- In finite measure the semigroup fixes all constants under essential self-adjointness. -/
theorem semigroup_const (h : T.generator.HasCore T.testGenerator.domain) (t : ℝ≥0) (c : ℝ) :
    T.semigroup t (Lp.const 2 T.μ c) = Lp.const 2 T.μ c := by
  have hc := const_mem_ker_generator h c
  rw [← T.semigroup_generator, mem_ker_iff] at hc
  obtain ⟨x, hx, hx0⟩ := hc
  rw [hx]
  simpa using T.semigroup.toStronglyContinuousSemigroup.apply_eq_exp_smul_of_generator_eq_smul
    x (μ := 0) (by simp [hx0]) t

end Finite

end TauCeti.DiffusionTriple
