/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import TauCeti.RepresentationTheory.Compact.ConjClasses
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.RepresentationTheory.Compact.ConjugationMean
import TauCeti.RepresentationTheory.Compact.Invariants
import TauCeti.RepresentationTheory.Continuous.Invariants
import TauCeti.RepresentationTheory.Invariants

/-!
# The Weyl criterion on conjugacy classes of a compact group

For finite samples of group elements, the classes converge in distribution to the image of
Haar probability exactly when the averages of all nontrivial irreducible characters vanish
in the limit. The samples are indexed, so a class can occur with multiplicity.

Following K. S. Kedlaya, *Notes on analytic number theory*, §24.2, we test convergence with
characters. We adapt the sample functionals of `TauCeti.SU2.tendsto_expect_classFunction_iff`
by averaging each sample over conjugation. Uniform Peter–Weyl density now applies on the
whole space of continuous functions. Schur orthogonality then turns each matrix coefficient
into a multiple of a conjugate character. This uses `IsIrrepSkeleton.dense_modelSubmodule` and
`ContRepresentation.integral_apply_conj_eq_finrank_inv_mul_trace`.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate InnerProductSpace

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

variable {ι κ : Type*} {l : Filter κ} {s : κ → Finset ι} {x : ι → G}

private theorem tendsto_expect_integral_conj_matrixCoeff (m : IrrepModel ℂ G)
    (h : Tendsto (fun k ↦ 𝔼 i ∈ s k, m.rep.character m.continuous_rep (x i)) l
      (𝓝 (∫ g, m.rep.character m.continuous_rep g ∂haarProb G)))
    (v w : EuclideanSpace ℂ (Fin m.dim)) :
    let f := m.rep.matrixCoeff m.continuous_rep v w
    Tendsto (fun k ↦ 𝔼 i ∈ s k, ∫ y, f (y⁻¹ * x i * y) ∂haarProb G) l
      (𝓝 (∫ g, f g ∂haarProb G)) := by
  intro f
  let a := (Module.finrank ℂ (EuclideanSpace ℂ (Fin m.dim)) : ℂ)⁻¹ * ⟪w, v⟫_ℂ
  have havg (g : G) :
      ∫ y, f (y⁻¹ * g * y) ∂haarProb G = conj (a * m.rep.character m.continuous_rep g) := by
    have hφ := m.rep.integral_apply_conj_eq_finrank_inv_mul_trace
      (fun _ ↦ m.continuous_rep.clm_apply continuous_const) m.isIrreducible
      (innerₛₗ ℂ w) v g
    simpa only [f, a, ContRepresentation.matrixCoeff_apply, ContRepresentation.character_apply,
      innerₛₗ_apply_apply, ← integral_conj, inner_conj_symm] using congrArg conj hφ
  have hint := integral_mul_conj_integral_conj (continuous_const (y := (1 : ℂ))) f.continuous
  simp only [one_mul, mul_one, integral_const, probReal_univ, one_smul, integral_conj] at hint
  rw [← (starRingEnd ℂ).injective hint]
  simp_rw [havg]
  rw [integral_conj, integral_const_mul]
  refine (continuous_star.tendsto _ |>.comp (h.const_mul a)).congr' ?_
  filter_upwards with k
  simp [Finset.expect_eq_sum_div_card, Finset.mul_sum, map_sum, ← mul_div_assoc]

private theorem tendsto_expect_integral_conj
    (hs : ∀ᶠ k in l, (s k).Nonempty)
    (h : ∀ m : IrrepModel ℂ G,
      Tendsto (fun k ↦ 𝔼 i ∈ s k, m.rep.character m.continuous_rep (x i)) l
        (𝓝 (∫ g, m.rep.character m.continuous_rep g ∂haarProb G))) (f : C(G, ℂ)) :
    Tendsto (fun k ↦ 𝔼 i ∈ s k, ∫ y, f (y⁻¹ * x i * y) ∂haarProb G) l
      (𝓝 (∫ g, f g ∂haarProb G)) := by
  let H : C(G, ℂ) →L[ℂ] ℂ := haarAverage G
  let A (k : κ) : C(G, ℂ) →L[ℂ] ℂ :=
    ((s k).card : ℂ)⁻¹ • ∑ i ∈ s k, H.comp
      (ContinuousMap.compCLM ℂ ℂ (⟨fun y ↦ y⁻¹ * x i * y, by fun_prop⟩ : C(G, G)))
  have hA (k : κ) (u : C(G, ℂ)) :
      A k u = 𝔼 i ∈ s k, ∫ y, u (y⁻¹ * x i * y) ∂haarProb G := by
    simp [A, H, haarAverage_apply, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  have hbound : ∀ᶠ k in l, ‖A k‖ ≤ 1 := hs.mono fun k hk ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [hA, one_mul]
      refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le hk fun i _ ↦ ?_)
      simpa using norm_integral_le_of_norm_le_const (μ := haarProb G)
        (Eventually.of_forall fun y ↦ u.norm_coe_le_norm (y⁻¹ * x i * y))
  have ht : Tendsto (fun k ↦ A k f) l (𝓝 (H f)) := by
    refine ContinuousLinearMap.tendsto_apply_of_dense
      (isIrrepSkeleton_model ℂ G).dense_modelSubmodule hbound ?_ f
    let V : Submodule ℂ C(G, ℂ) :=
      { carrier := {u | Tendsto (fun k ↦ A k u) l (𝓝 (H u))}
        zero_mem' := by simp [tendsto_const_nhds]
        add_mem' := fun hu hv ↦ by simpa only [Set.mem_ofPred_eq, map_add] using hu.add hv
        smul_mem' := fun c _ hu ↦ by
          simpa only [Set.mem_ofPred_eq, map_smul] using hu.const_smul c }
    intro u hu
    refine (modelSubmodule_le_iff (N := V)).mpr ?_ hu
    intro i v w
    -- Membership in the local submodule V has no named rewrite lemma.
    change Tendsto (fun k ↦ A k _) l (𝓝 (H _))
    simp only [hA, H, haarAverage_apply]
    exact tendsto_expect_integral_conj_matrixCoeff _ (h i.model) v w
  simpa only [hA, H, haarAverage_apply] using ht

/-- **Weyl criterion for compact groups.** The sampled conjugacy classes tend to the Haar
class law if and only if every nontrivial irreducible character has limiting mean zero.
The representatives `x i` enter both sides only through their conjugacy classes. -/
theorem tendsto_expect_conjClasses_iff (s : κ → Finset ι) (x : ι → G)
    (hs : ∀ᶠ k in l, (s k).Nonempty) :
    (∀ f : C(ConjClasses G, ℂ),
      Tendsto (fun k ↦ 𝔼 i ∈ s k, f (ConjClasses.mk (x i))) l
        (𝓝 (∫ c, f c ∂(conjLaw G : Measure (ConjClasses G))))) ↔
    ∀ m : IrrepModel ℂ G, m.rep.toRepresentation ≠ Representation.trivial ℂ G _ →
      Tendsto (fun k ↦ 𝔼 i ∈ s k, m.rep.character m.continuous_rep (x i)) l (𝓝 0) := by
  have hzero (m : IrrepModel ℂ G) (hm : m.rep.toRepresentation ≠ Representation.trivial ℂ G _) :
      ∫ g, m.rep.character m.continuous_rep g ∂haarProb G = 0 :=
    (m.rep.integral_character_eq_zero_iff m.continuous_rep).mpr
      (by simpa only [ContRepresentation.invariants_toRepresentation] using
        m.isIrreducible.invariants_eq_bot hm)
  constructor
  · intro h m hm
    let χ : ClassFunction ℂ G := ⟨m.rep.character m.continuous_rep,
      ClassFunction.mem_iff.mpr (m.rep.character_conj m.continuous_rep)⟩
    have hc : Continuous χ.val := (m.rep.character m.continuous_rep).continuous
    have ht := h ⟨ClassFunction.toConjClasses χ, ClassFunction.continuous_toConjClasses_iff.mpr hc⟩
    rw [← hzero m hm]
    simpa only [ContinuousMap.coe_mk, ClassFunction.toConjClasses_mk,
      ClassFunction.integral_toConjClasses χ hc] using ht
  · intro h f
    let u : C(G, ℂ) := ⟨fun g ↦ f (ConjClasses.mk g),
      f.continuous.comp ConjClasses.continuous_mk⟩
    have ht := tendsto_expect_integral_conj (x := x) hs (fun m ↦ ?_) u
    · have hu (g y : G) : u (y⁻¹ * g * y) = f (ConjClasses.mk g) := by
        simpa only [u, ContinuousMap.coe_mk, inv_inv, ClassFunction.ofConjClasses_apply] using
          ClassFunction.apply_conj (ClassFunction.ofConjClasses f) y⁻¹ g
      rw [toMeasure_conjLaw, integral_map ConjClasses.continuous_mk.measurable.aemeasurable
        f.continuous.aestronglyMeasurable_of_compactSpace]
      simp only [hu, integral_const, probReal_univ, one_smul] at ht
      exact ht
    · by_cases hm : m.rep.toRepresentation = Representation.trivial ℂ G _
      · have htriv (g : G) : ContRepresentation.toRepresentation ℂ G _ m.rep g = 1 := by
          rw [hm]
          ext
          simp [Representation.trivial_apply]
        simp only [ContRepresentation.coe_character, Representation.character, htriv]
        exact tendsto_const_nhds.congr' (hs.mono fun k hk ↦ by simp [Finset.expect_const hk])
      · rw [hzero m hm]
        exact h m hm

end TauCeti
