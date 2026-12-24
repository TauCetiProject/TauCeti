/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Matrix.Normal
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Adjugate.Kernel
import TauCeti.LinearAlgebra.Matrix.Polynomial.Determinant

/-!
# First variation of a simple eigenvalue

For an entrywise analytic family over a complete normed field extension, a simple eigenvalue
lies on a locally unique analytic branch (`Matrix.exists_analyticAt_isRoot_charpoly`).
This includes real-analytic families of complex matrices. Even at a multiple root, a given
analytic branch lifts through any vector in a one-dimensional initial eigenspace
(`Matrix.exists_analyticAt_eigenvector_of_eventually_isRoot`).

For a simple eigenvalue with nonzero left and right eigenvectors, the branch derivative is
`wᵀ M' x / wᵀ x` (`Matrix.exists_analyticAt_eigenvalue_hasDerivAt`). Along a line `A + t E`,
`Matrix.exists_eigenvalue_branch_hasDerivAt` takes the left row as a conjugate transpose.
For normal matrices, `Matrix.exists_eigenvalue_branch_hasDerivAt_of_isStarNormal` needs
only a nonzero right eigenvector.

## References

* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM (2011),
  §§3.1.5 and 3.3.1, for the complex perturbation formula.
* `AnalyticAt.exists_analyticAt_eventually_eq_zero_iff` supplies the local root graph.
  As in the Hermitian construction `Matrix.exists_eigenvector_curve`, an adjugate supplies
  the eigenvectors. Here `Matrix.exists_adjugate_col_mem_ker_ne_zero` selects a column.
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

variable {𝕝 : Type*} [NontriviallyNormedField 𝕝] [NormedAlgebra 𝕜 𝕝]

/-- If the eigenspace at the base point is one-dimensional, lift an analytic root of the
characteristic polynomial of an analytic matrix family to an analytic solution of the
eigenvector equation through any prescribed vector `x` in that eigenspace. -/
theorem exists_analyticAt_eigenvector_of_eventually_isRoot {M : T → Matrix n n 𝕝}
    {t₀ : T} {μ : 𝕝} (hM : ∀ i j, AnalyticAt 𝕜 (fun t ↦ M t i j) t₀)
    (hk : Module.finrank 𝕝 (LinearMap.ker (scalar n μ - M t₀).mulVecLin) = 1) {x : n → 𝕝}
    (hx : M t₀ *ᵥ x = μ • x) {f : T → 𝕝} (hf₀ : f t₀ = μ) (hf : AnalyticAt 𝕜 f t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, (M t).charpoly.IsRoot (f t)) :
    ∃ v : T → n → 𝕝, v t₀ = x ∧ AnalyticAt 𝕜 v t₀ ∧
      (fun t ↦ M t *ᵥ v t) =ᶠ[𝓝 t₀] (fun t ↦ f t • v t) := by
  subst μ
  -- Scale one adjugate column to pass through the prescribed vector x.
  let B (t : T) := scalar n (f t) - M t
  obtain ⟨j, hj, hj'⟩ := exists_adjugate_col_mem_ker_ne_zero hk
  have hxk : x ∈ LinearMap.ker (B t₀).mulVecLin := by simp [B, hx]
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hk
    (by simpa only [LinearMap.mem_ker, mulVecLin_apply] using hj') hj] at hxk
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxk
  let v (t : T) := c • (B t).adjugate.col j
  refine ⟨v, by simpa only [v, col_apply'] using hc, ?_, ?_⟩
  · refine AnalyticAt.pi fun i ↦ ?_
    simp only [Pi.smul_apply, col_apply]
    refine analyticAt_const.fun_smul (AnalyticAt.matrix_adjugate (M := B) (fun a b ↦ ?_) i j)
    simpa only [Function.comp_def, id_eq, B] using
      (analyticAt_scalar_sub_apply (f t₀) (hM a b)).comp_of_eq (analyticAt_id.prod hf) rfl
  · filter_upwards [hr] with t ht
    have hdet : (B t).det = 0 := by
      simpa only [Polynomial.IsRoot.def, eval_charpoly, B] using ht
    have hz : B t *ᵥ v t = 0 := by
      simp [v, mulVec_smul, ← col_mul_eq_mulVec_col, mul_adjugate, hdet]
    simpa [B, sub_mulVec, sub_eq_zero, eq_comm] using hz

variable [CompleteSpace 𝕝]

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
  have : @CompleteSpace (Matrix n n 𝕝) Matrix.normedAddCommGroup.toUniformSpace :=
    inferInstanceAs (CompleteSpace (n → n → 𝕝))
  have hA : AnalyticAt 𝕜 M t₀ := AnalyticAt.pi fun i ↦ AnalyticAt.pi (hM i)
  have hid : AnalyticAt 𝕝 id (M t₀) := analyticAt_id
  obtain ⟨f, hf, hf₀, hroot, hgraph⟩ :=
    (analyticAt_eval_charpoly (M := id) hid.matrix_apply μ).exists_analyticAt_eventually_eq_zero_iff
      hr (by simpa only [Polynomial.deriv, id_eq] using hd)
  refine ⟨f ∘ M, hf₀, hf.restrictScalars.comp_of_eq hA rfl, hA.continuousAt.eventually hroot, ?_⟩
  exact ((hA.continuousAt.comp (continuousAt_fst (p := (t₀, μ)))).prodMk
    continuousAt_snd).eventually hgraph

/-- **First variation of a simple eigenvalue.** For an analytic curve of matrices with entrywise
derivative `M'`, the locally unique eigenvalue branch through `μ` has derivative
`wᵀ M' x / wᵀ x`. Here `w` specifies the left row directly, without conjugation. -/
theorem exists_analyticAt_eigenvalue_hasDerivAt {M : 𝕜 → Matrix n n 𝕝} {M' : Matrix n n 𝕝}
    {t₀ : 𝕜} {μ : 𝕝} (hM : ∀ i j, AnalyticAt 𝕜 (fun t ↦ M t i j) t₀)
    (hM' : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀)
    (hμ : (M t₀).charpoly.rootMultiplicity μ = 1) {x w : n → 𝕝}
    (hx : M t₀ *ᵥ x = μ • x) (hx₀ : x ≠ 0) (hw : w ᵥ* M t₀ = μ • w) (hw₀ : w ≠ 0) :
    ∃ f : 𝕜 → 𝕝, f t₀ = μ ∧ AnalyticAt 𝕜 f t₀ ∧
      HasDerivAt f ((w ⬝ᵥ (M' *ᵥ x)) / (w ⬝ᵥ x)) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, (M t).charpoly.IsRoot (f t)) ∧
      ∀ᶠ p in 𝓝 (t₀, μ), (M p.1).charpoly.IsRoot p.2 ↔ f p.1 = p.2 := by
  obtain ⟨f, hf₀, hf, hr, hg⟩ := exists_analyticAt_isRoot_charpoly hM hμ
  refine ⟨f, hf₀, hf, ?_, hr, hg⟩
  obtain ⟨v, hv₀, ha, he⟩ := exists_analyticAt_eigenvector_of_eventually_isRoot hM
    (finrank_ker_scalar_sub_eq_one_of_rootMultiplicity_eq_one hμ) hx hf₀ hf hr
  have hv := ha.differentiableAt.hasDerivAt
  -- Pairing the differentiated equation with w cancels the terms in v'.
  have hd := (hasDerivAt_mulVec_of_entries hM' hv).unique
    ((hf.differentiableAt.hasDerivAt.smul hv).congr_of_eventuallyEq he)
  have h := congrArg (w ⬝ᵥ ·) hd
  simp only [hv₀, hf₀, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec, hw, smul_dotProduct] at h
  apply hf.differentiableAt.hasDerivAt.congr_deriv
  rw [eq_div_iff (dotProduct_ne_zero_of_rootMultiplicity_eq_one hμ hx hx₀ hw hw₀),
    dotProduct_mulVec]
  linear_combination -h

/-- For a simple eigenvalue, the analytic branch along `A + t E` has derivative
`yᴴ E x / yᴴ x` at zero for nonzero right and left eigenvectors. Here `yᴴ` is the row `star y`. -/
theorem exists_eigenvalue_branch_hasDerivAt [CompleteSpace 𝕜] [StarAddMonoid 𝕜]
    {A : Matrix n n 𝕜} {μ : 𝕜} (hμ : A.charpoly.rootMultiplicity μ = 1) {x y : n → 𝕜}
    (hx : A *ᵥ x = μ • x) (hx₀ : x ≠ 0)
    (hy : star y ᵥ* A = μ • star y) (hy₀ : y ≠ 0) (E : Matrix n n 𝕜) :
    ∃ f : 𝕜 → 𝕜, f 0 = μ ∧ AnalyticAt 𝕜 f 0 ∧
      HasDerivAt f ((star y ⬝ᵥ (E *ᵥ x)) / (star y ⬝ᵥ x)) 0 ∧
      (∀ᶠ t in 𝓝 0, (A + t • E).charpoly.IsRoot (f t)) ∧
      ∀ᶠ p in 𝓝 (0, μ), (A + p.1 • E).charpoly.IsRoot p.2 ↔ f p.1 = p.2 := by
  refine exists_analyticAt_eigenvalue_hasDerivAt (M := fun t : 𝕜 ↦ A + t • E) (M' := E)
    ?_ ?_ (by simpa using hμ) (by simpa using hx) hx₀ (by simpa using hy) (star_ne_zero.mpr hy₀)
  · intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  · intro i j
    simpa only [Matrix.add_apply, Matrix.smul_apply, one_smul] using
      ((hasDerivAt_id' (0 : 𝕜)).smul_const (E i j)).const_add (A i j)

variable {K : Type*} [RCLike K]

/-- For a simple eigenvalue of a normal real or complex matrix, the first variation is the Rayleigh
quotient of the perturbation on a right eigenvector. The perturbation can be arbitrary. -/
theorem exists_eigenvalue_branch_hasDerivAt_of_isStarNormal (A : Matrix n n K) [IsStarNormal A]
    {μ : K} (hμ : A.charpoly.rootMultiplicity μ = 1)
    {x : n → K} (hx : A *ᵥ x = μ • x) (hx₀ : x ≠ 0) (E : Matrix n n K) :
    ∃ f : K → K, f 0 = μ ∧ AnalyticAt K f 0 ∧
      HasDerivAt f ((star x ⬝ᵥ (E *ᵥ x)) / (star x ⬝ᵥ x)) 0 ∧
      (∀ᶠ t in 𝓝 0, (A + t • E).charpoly.IsRoot (f t)) ∧
      ∀ᶠ p in 𝓝 (0, μ), (A + p.1 • E).charpoly.IsRoot p.2 ↔ f p.1 = p.2 := by
  exact exists_eigenvalue_branch_hasDerivAt hμ hx hx₀ (A.star_vecMul_eq_smul_of_isStarNormal hx)
    hx₀ E

end Matrix
