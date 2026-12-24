/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.Normed

/-!
# Analyticity of the characteristic polynomial and of its simple roots

For a matrix family `M` with analytic entries in a commutative normed algebra, the value at `z` of
the characteristic polynomial of `M(t)` is jointly analytic in `(t, z)`
(`Matrix.analyticAt_eval_charpoly`).

If the entries lie in a complete normed field extension of the parameter field, a simple root of
the characteristic polynomial lies on a locally unique analytic branch of roots
(`Matrix.exists_analyticAt_isRoot_charpoly`). This includes real-analytic families of complex
matrices.

## References

* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM (2011),
  §3.1.5, p. 57, for the analytic branch of a simple eigenvalue of a complex matrix.
* `AnalyticAt.exists_analyticAt_eventually_eq_zero_iff` supplies the local root graph.
-/

public section

namespace Matrix

open Filter Topology

variable {𝕜 n : Type*} [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace 𝕜 T]

/-- The characteristic polynomial of an entrywise analytic matrix family is jointly analytic
in the parameter and the evaluation point. The entries may lie in a commutative normed algebra,
such as `ℂ` over `ℝ`. -/
theorem analyticAt_eval_charpoly {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {M : T → Matrix n n 𝔸} {t₀ : T} (hM : ∀ i j, AnalyticAt 𝕜 (fun t ↦ M t i j) t₀) (μ : 𝔸) :
    AnalyticAt 𝕜 (fun p : T × 𝔸 ↦ (M p.1).charpoly.eval p.2) (t₀, μ) := by
  simp_rw [eval_charpoly]
  exact AnalyticAt.matrix_det (M := fun p : T × 𝔸 ↦ scalar n p.2 - M p.1)
    fun i j ↦ analyticAt_scalar_sub_apply μ (hM i j)

variable {𝕝 : Type*} [NontriviallyNormedField 𝕝] [NormedAlgebra 𝕜 𝕝] [CompleteSpace 𝕝]

open scoped Matrix.Norms.Elementwise in
/-- Near a simple eigenvalue of an analytic matrix family, the roots of the characteristic
polynomial form the graph of an analytic function of the parameter. -/
theorem exists_analyticAt_isRoot_charpoly {M : T → Matrix n n 𝕝} {t₀ : T} {μ : 𝕝}
    (hM : ∀ i j, AnalyticAt 𝕜 (fun t ↦ M t i j) t₀)
    (hμ : (M t₀).charpoly.rootMultiplicity μ = 1) :
    ∃ f : T → 𝕝, f t₀ = μ ∧ AnalyticAt 𝕜 f t₀ ∧
      (∀ᶠ t in 𝓝 t₀, (M t).charpoly.IsRoot (f t)) ∧
      ∀ᶠ p in 𝓝 (t₀, μ), (M p.1).charpoly.IsRoot p.2 ↔ f p.1 = p.2 := by
  obtain ⟨hr, hd⟩ := Polynomial.rootMultiplicity_eq_one_iff.mp hμ
  simp only [Polynomial.IsRoot.def] at hr hd ⊢
  -- Apply the implicit root theorem on the complete space of matrices, then compose with M.
  have hA : AnalyticAt 𝕜 M t₀ := TauCeti.analyticAt_matrix_iff.2 hM
  have hid : AnalyticAt 𝕝 id (M t₀) := analyticAt_id
  obtain ⟨f, hf, hf₀, hroot, hgraph⟩ :=
    (analyticAt_eval_charpoly (M := id) hid.matrix_apply μ).exists_analyticAt_eventually_eq_zero_iff
      hr (by simpa only [Polynomial.deriv, id_eq] using hd)
  refine ⟨f ∘ M, hf₀, hf.restrictScalars.comp_of_eq hA rfl, hA.continuousAt.eventually hroot, ?_⟩
  exact ((hA.continuousAt.comp (continuousAt_fst (p := (t₀, μ)))).prodMk
    continuousAt_snd).eventually hgraph

end Matrix
