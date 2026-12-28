/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
import TauCeti.MeasureTheory.Function.L2Space.InvariantSubspace
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Polynomials in the matrix entries of a representation of a compact group

Let `φ` be a continuous homomorphism from a compact group `G` to the `n × n` matrices, and let
`p` be a polynomial of total degree at most `d` in the `n ^ 2` matrix entries. The functions
`g ↦ p (φ g)` for all such `p` form a space of dimension at most `binom (d + n ^ 2) (n ^ 2)`, which
is stable under translations, so the square of such a function is at most this binomial
coefficient times its mean square for the Haar probability measure.

## Main results

* `TauCeti.norm_eval_matrix_sq_le_choose_mul_integral_haarProb`: the pointwise bound
  `‖p (φ g)‖ ^ 2 ≤ binom (d + n ^ 2) (n ^ 2) * ∫ ‖p (φ x)‖ ^ 2`.
-/

public section

open MeasureTheory MvPolynomial

namespace TauCeti

variable {G ι 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **A polynomial in matrix entries is bounded by its mean square.** Let `φ` be a continuous
homomorphism from a compact group `G` to the square matrices over `𝕜` indexed by `ι`, and let `p`
be a polynomial of total degree at most `d` in the entries. Then for every `g` the square
`‖p (φ g)‖ ^ 2` is at most `binom (d + n ^ 2) (n ^ 2)`, with `n` the number of indices, times the
mean of `‖p (φ x)‖ ^ 2` over `G`. -/
theorem norm_eval_matrix_sq_le_choose_mul_integral_haarProb {φ : G →* Matrix ι ι 𝕜}
    (hφ : Continuous φ) {d : ℕ} {p : MvPolynomial (ι × ι) 𝕜} (hp : p.totalDegree ≤ d) (g : G) :
    ‖eval (fun q ↦ φ g q.1 q.2) p‖ ^ 2 ≤
      ((d + Fintype.card ι ^ 2).choose (Fintype.card ι ^ 2) : ℝ) *
        ∫ x, ‖eval (fun q ↦ φ x q.1 q.2) p‖ ^ 2 ∂haarProb G := by
  -- The space `V` of the functions `x ↦ p (φ x)` with `p` of total degree at most `d`.
  let E : MvPolynomial (ι × ι) 𝕜 →ₗ[𝕜] G → 𝕜 :=
    LinearMap.pi fun x ↦ (aeval fun q ↦ φ x q.1 q.2).toLinearMap
  have hE (p : MvPolynomial (ι × ι) 𝕜) : E p = fun x ↦ eval (fun q ↦ φ x q.1 q.2) p := by
    funext x
    simp [E, aeval_eq_eval]
  let V : Submodule 𝕜 (G → 𝕜) := (restrictTotalDegree (ι × ι) 𝕜 d).map E
  -- Its dimension is at most that of the space of polynomials.
  have hdim : Module.finrank 𝕜 V ≤ (d + Fintype.card ι ^ 2).choose (Fintype.card ι ^ 2) := by
    refine (Submodule.finrank_map_le _ _).trans_eq ?_
    rw [finrank_restrictTotalDegree, Fintype.card_prod, sq]
  -- Its elements are continuous, hence square-integrable.
  have hV2 : ∀ f ∈ V, MemLp f 2 (haarProb G) := by
    rintro _ ⟨p, -, rfl⟩
    have hcont : Continuous (E p) := by
      rw [hE]
      exact (MvPolynomial.continuous_eval p).comp (continuous_pi fun q ↦ hφ.matrix_elem q.1 q.2)
    exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- It is stable under translations, which act by linear substitutions.
  have hV : ∀ g : G, ∀ f ∈ V, (fun x ↦ f (g • x)) ∈ V := by
    rintro g _ ⟨p, hp, rfl⟩
    refine ⟨Matrix.mvPolynomialMulLeft (φ g) p, ?_, ?_⟩
    · rw [Matrix.mvPolynomialMulLeft_def]
      refine aeval_mem_restrictTotalDegree p (fun q _ ↦ ?_) hp
      rw [Matrix.mul_apply]
      refine totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans ?_
      simp
    · simp only [hE]
      funext x
      rw [Matrix.eval_mvPolynomialMulLeft, smul_eq_mul, map_mul]
  have h := measureReal_univ_mul_norm_sq_le_finrank_mul_integral hV2 hV
    (Submodule.mem_map_of_mem ((mem_restrictTotalDegree _ _ _).2 hp)) g
  simp only [hE, probReal_univ, one_mul] at h
  refine h.trans ?_
  gcongr

end TauCeti
