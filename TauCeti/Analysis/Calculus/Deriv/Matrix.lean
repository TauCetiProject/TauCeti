/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.Calculus.FDeriv.Inv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Topology.Instances.Matrix.Trace

/-!
# Differentiation of matrix curves

The transpose and the trace commute with differentiation (`HasDerivAt.matrix_transpose`,
`HasDerivAt.matrix_trace`), and a curve of matrices is differentiable (within a set) if and
only if every entry is (`Matrix.hasDerivWithinAt_iff_entries`, `Matrix.hasDerivAt_iff_entries`,
with the entrywise constructors `Matrix.hasDerivWithinAt_of_entries`,
`Matrix.hasDerivAt_of_entries` for finite matrices under the `L∞` operator norm). The inverse has
derivative `-A⁻¹ * A' * A⁻¹` at an invertible matrix (`HasDerivAt.matrix_inv`, and entrywise
`Matrix.hasDerivWithinAt_inv_of_entries`). Entrywise derivatives obey the product rule
`(A B)' = A' B + A B'` (`Matrix.hasDerivWithinAt_mul_of_entries`) and constant sandwiching
`(L M R)' = L M' R` (`Matrix.hasDerivWithinAt_const_mul_mul_const_of_entries`). Along a set with
unique derivative at `t`, the derivative of a curve of Hermitian matrices is Hermitian, provided
the parameter field has trivial star as for real parameters
(`Matrix.isHermitian_of_hasDerivWithinAt`).
These rules apply to matrix curves over a nontrivially normed field (with finiteness where the
operator norm or matrix multiplication is used). Matrices carry the operator norm when finite, and
no completeness assumption is needed. Over `ℝ` or `ℂ`, a product `A G B` of curves whose derivative
`A' G B + A G' B + A G B'` vanishes everywhere is constant
(`Matrix.mul_mul_eq_of_hasDerivAt_of_entries`).

Along a curve whose entries are differentiable, the determinant satisfies Jacobi's formula
`(det A)' = trace (adjugate A * A')` (`Matrix.hasDerivWithinAt_det_of_entries_adjugate`), which
becomes `(det A)' = det A * trace (A⁻¹ * A')` wherever `A` is invertible
(`Matrix.hasDerivWithinAt_det_of_entries`). The hypotheses and conclusions only involve
derivatives of scalar functions, so no norm on matrices appears in the statements. The curve
parameter may range over a subfield `𝕜` of the entry field `𝕜'`, as for a real curve of complex
matrices.

Vector curves obey the product rules `(x ⬝ᵥ y)' = x' ⬝ᵥ y + x ⬝ᵥ y'` (`HasDerivAt.dotProduct`)
and `(A *ᵥ y)' = A' *ᵥ y + A *ᵥ y'` (`Matrix.hasDerivAt_mulVec_of_entries`), with the matrix
again differentiated entrywise. Their entries may lie in any normed algebra over the parameter
field, not necessarily commutative. Combining them differentiates the real quadratic form
`Re ⟪w, C w⟫` along real curves over `RCLike 𝕜`
(`Matrix.hasDerivAt_re_star_dotProduct_mulVec_of_entries`). Hence a curve of Hermitian matrices
whose derivative is positive semidefinite increases in the Loewner order
(`Matrix.posSemidef_sub_of_hasDerivAt_of_entries`). For a symmetric matrix at the
evaluation point over a commutative normed algebra, the two vector-derivative terms
agree
(`Matrix.IsSymm.hasDerivAt_dotProduct_mulVec_self_of_entries`), as in the energy identity for
symmetric hyperbolic systems (F. John, *Partial Differential Equations*, 1982, Ch. 5, §3(a)).
For a constant symmetric matrix `S` this gives `(u ⬝ᵥ S *ᵥ u)' = 2 * (u ⬝ᵥ S *ᵥ u')`
(`Matrix.IsSymm.hasDerivAt_dotProduct_mulVec_self`).
-/

public section

open scoped Matrix.Norms.Operator

/-- The derivative of the trace of a matrix curve is the trace of its derivative. -/
theorem HasDerivAt.matrix_trace {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    {f : 𝕜 → Matrix ι ι 𝕜} {f' : Matrix ι ι 𝕜} {t : 𝕜} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).trace) f'.trace t :=
  (((Matrix.traceCLM ι 𝕜 𝕜).hasFDerivAt.comp_hasDerivAt t hf).congr_deriv
    (Matrix.traceCLM_apply 𝕜 f')).congr_of_eventuallyEq
      (.of_forall fun s ↦ (Matrix.traceCLM_apply 𝕜 (f s)).symm)

open scoped Matrix in
/-- The derivative of the transpose of a matrix curve is the transpose of its derivative. -/
theorem HasDerivAt.matrix_transpose {𝕜 m n : Type*} [NontriviallyNormedField 𝕜] [Finite m]
    [Finite n] {f : 𝕜 → Matrix m n 𝕜} {f' : Matrix m n 𝕜} {t : 𝕜} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let T : Matrix m n 𝕜 →L[𝕜] Matrix n m 𝕜 :=
    ⟨(Matrix.transposeLinearEquiv m n 𝕜 𝕜).toLinearMap, continuous_id.matrix_transpose⟩
  exact T.hasFDerivAt.comp_hasDerivAt t hf

/-- The derivative of the inverse of a matrix curve at an invertible matrix is
`-(A⁻¹ * A' * A⁻¹)`. No scalar completeness assumption is needed. -/
theorem HasDerivAt.matrix_inv {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    [DecidableEq ι] {A : 𝕜 → Matrix ι ι 𝕜} {A' : Matrix ι ι 𝕜} {a : 𝕜}
    (hA : HasDerivAt A A' a) (hdet : IsUnit (A a).det) :
    HasDerivAt (fun t ↦ (A t)⁻¹) (-((A a)⁻¹ * A' * (A a)⁻¹)) a := by
  simpa only [Function.comp_def, neg_apply, ContinuousLinearMap.mulLeftRight_apply] using!
    (Matrix.hasFDerivAt_inv hdet).comp_hasDerivAt a hA

/-- Product rule for the dot product of two vector curves within a set. -/
theorem HasDerivWithinAt.dotProduct {𝕜 𝔸 ι : Type*} [NontriviallyNormedField 𝕜] [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸] [Fintype ι] {x y : 𝕜 → ι → 𝔸} {x' y' : ι → 𝔸}
    {s : Set 𝕜} {t : 𝕜} (hx : HasDerivWithinAt x x' s t) (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun τ ↦ x τ ⬝ᵥ y τ) (x' ⬝ᵥ y t + x t ⬝ᵥ y') s t := by
  unfold _root_.dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ ↦ (hasDerivWithinAt_pi.1 hx i).mul
    (hasDerivWithinAt_pi.1 hy i)

/-- **Product rule for the dot product** of two vector curves. -/
theorem HasDerivAt.dotProduct {𝕜 𝔸 ι : Type*} [NontriviallyNormedField 𝕜] [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸] [Fintype ι] {x y : 𝕜 → ι → 𝔸} {x' y' : ι → 𝔸} {t : 𝕜}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun τ ↦ x τ ⬝ᵥ y τ) (x' ⬝ᵥ y t + x t ⬝ᵥ y') t :=
  (hx.hasDerivWithinAt.dotProduct hy.hasDerivWithinAt).hasDerivAt Filter.univ_mem

namespace Matrix

/-- Product rule for matrix-vector multiplication within a set, with entrywise derivatives
of the matrix curve. -/
theorem hasDerivWithinAt_mulVec_of_entries {𝕜 𝔸 ι κ : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [Fintype ι] {A : 𝕜 → Matrix κ ι 𝔸}
    {A' : Matrix κ ι 𝔸} {y : 𝕜 → ι → 𝔸} {y' : ι → 𝔸} {s : Set 𝕜} {t : 𝕜}
    (hA : ∀ i j, HasDerivWithinAt (fun τ ↦ A τ i j) (A' i j) s t)
    (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun τ ↦ A τ *ᵥ y τ) (A' *ᵥ y t + A t *ᵥ y') s t :=
  hasDerivWithinAt_pi.2 fun i ↦ by
    simpa only [mulVec, Pi.add_apply] using (hasDerivWithinAt_pi.2 fun j ↦ hA i j).dotProduct hy

/-- **Product rule for `mulVec`.** If every entry of a matrix curve `A` has derivative given by
the corresponding entry of `A'` at `t`, and the vector curve `y` has derivative `y'` there, then
`A *ᵥ y` has derivative `A' *ᵥ y t + A t *ᵥ y'` at `t`. -/
theorem hasDerivAt_mulVec_of_entries {𝕜 𝔸 ι κ : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [Fintype ι] {A : 𝕜 → Matrix κ ι 𝔸}
    {A' : Matrix κ ι 𝔸} {y : 𝕜 → ι → 𝔸} {y' : ι → 𝔸} {t : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun τ ↦ A τ i j) (A' i j) t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun τ ↦ A τ *ᵥ y τ) (A' *ᵥ y t + A t *ᵥ y') t :=
  (hasDerivWithinAt_mulVec_of_entries (fun i j ↦ (hA i j).hasDerivWithinAt)
    hy.hasDerivWithinAt).hasDerivAt Filter.univ_mem

section QuadraticForm

variable {𝕜 𝔸 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
  {M : 𝕜 → Matrix ι ι 𝔸} {M' : Matrix ι ι 𝔸}
  {u : 𝕜 → ι → 𝔸} {u' : ι → 𝔸} {t : 𝕜}

/-- The derivative within a set of a matrix quadratic form with varying coefficients and
argument. -/
theorem hasDerivWithinAt_dotProduct_mulVec_self_of_entries [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {s : Set 𝕜} (hM : ∀ i j, HasDerivWithinAt (fun r ↦ M r i j) (M' i j) s t)
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r ↦ u r ⬝ᵥ (M r *ᵥ u r))
      (u' ⬝ᵥ (M t *ᵥ u t) + u t ⬝ᵥ (M' *ᵥ u t) + u t ⬝ᵥ (M t *ᵥ u')) s t := by
  simpa only [dotProduct_add, add_assoc] using
    hu.dotProduct (hasDerivWithinAt_mulVec_of_entries hM hu)

/-- The derivative of a matrix quadratic form with varying coefficients and argument. -/
theorem hasDerivAt_dotProduct_mulVec_self_of_entries [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t)
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (M s *ᵥ u s))
      (u' ⬝ᵥ (M t *ᵥ u t) + u t ⬝ᵥ (M' *ᵥ u t) + u t ⬝ᵥ (M t *ᵥ u')) t :=
  (hasDerivWithinAt_dotProduct_mulVec_self_of_entries (fun i j ↦ (hM i j).hasDerivWithinAt)
    hu.hasDerivWithinAt).hasDerivAt Filter.univ_mem

/-- Symmetry combines the two terms from differentiating the argument of the quadratic form. -/
theorem IsSymm.hasDerivAt_dotProduct_mulVec_self_of_entries [NormedCommRing 𝔸]
    [NormedAlgebra 𝕜 𝔸] (hS : (M t).IsSymm)
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t)
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (M s *ᵥ u s))
      (u t ⬝ᵥ (M' *ᵥ u t) + 2 * (u t ⬝ᵥ (M t *ᵥ u'))) t := by
  have hswap := hS.dotProduct_mulVec_comm (x := u') (y := u t)
  simpa only [hswap, two_mul, add_left_comm, add_assoc] using
    Matrix.hasDerivAt_dotProduct_mulVec_self_of_entries hM hu

/-- The derivative of the quadratic form of a constant symmetric matrix `S` along a differentiable
vector curve `u` is `2 * (u ⬝ᵥ S *ᵥ u')`. -/
theorem IsSymm.hasDerivAt_dotProduct_mulVec_self [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {S : Matrix ι ι 𝔸} (hS : S.IsSymm) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (S *ᵥ u s)) (2 * (u t ⬝ᵥ (S *ᵥ u'))) t := by
  simpa using hS.hasDerivAt_dotProduct_mulVec_self_of_entries (M := fun _ ↦ S) (M' := 0)
    (fun _ _ ↦ hasDerivAt_const t _) hu

end QuadraticForm

/-- The derivative of the real quadratic form `t ↦ Re ⟪w t, C t w t⟫` along a real curve `w` of
vectors and an entrywise differentiable real curve `C` of matrices over `RCLike 𝕜`. -/
theorem hasDerivAt_re_star_dotProduct_mulVec_of_entries {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {w : ℝ → ι → 𝕜} {w' : ι → 𝕜} {C : ℝ → Matrix ι ι 𝕜} {C' : Matrix ι ι 𝕜} {t : ℝ}
    (hw : HasDerivAt w w' t) (hC : ∀ a b, HasDerivAt (fun s ↦ C s a b) (C' a b) t) :
    HasDerivAt (fun s ↦ RCLike.re (star (w s) ⬝ᵥ (C s *ᵥ w s)))
      (RCLike.re (star w' ⬝ᵥ (C t *ᵥ w t)) + RCLike.re (star (w t) ⬝ᵥ (C' *ᵥ w t)) +
        RCLike.re (star (w t) ⬝ᵥ (C t *ᵥ w'))) t := by
  have h := RCLike.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hw.star.dotProduct (hasDerivAt_mulVec_of_entries hC hw))
  simpa only [Function.comp_def, RCLike.reCLM_apply, dotProduct_add, map_add, add_assoc] using h

open scoped ComplexOrder in
/-- **A matrix curve with positive semidefinite derivative increases.** Let `C` be a real curve of
Hermitian matrices over `RCLike 𝕜`, continuous on a convex set `s`, whose entries have at each
interior point `t` of `s` the derivatives given by the entries of a positive semidefinite matrix
`C' t`. Then `C b - C a` is positive semidefinite for `a ≤ b` in `s`. -/
theorem posSemidef_sub_of_hasDerivAt_of_entries {𝕜 ι : Type*} [RCLike 𝕜] [Finite ι]
    {C C' : ℝ → Matrix ι ι 𝕜} {s : Set ℝ} (hs : Convex ℝ s) (hC : ∀ t ∈ s, (C t).IsHermitian)
    (hcont : ContinuousOn C s)
    (hC' : ∀ t ∈ interior s, ∀ i j, HasDerivAt (fun τ ↦ C τ i j) (C' t i j) t)
    (hpos : ∀ t ∈ interior s, (C' t).PosSemidef) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≤ b) :
    (C b - C a).PosSemidef := by
  have := Fintype.ofFinite ι
  have hH : (C b - C a).IsHermitian := (hC b hb).sub (hC a ha)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦
    RCLike.nonneg_iff.2 ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
  -- The real quadratic form of `C` at `v` is continuous on `s` and has nonnegative derivative on
  -- its interior, so it is monotone.
  have hq (t : ℝ) (ht : t ∈ interior s) : HasDerivAt (fun τ ↦ RCLike.re (star v ⬝ᵥ (C τ *ᵥ v)))
      (RCLike.re (star v ⬝ᵥ (C' t *ᵥ v))) t := by
    simpa using hasDerivAt_re_star_dotProduct_mulVec_of_entries (hasDerivAt_const t v) (hC' t ht)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg hs
    ((RCLike.continuous_re.comp (continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const))).comp_continuousOn hcont)
    (fun t ht ↦ (hq t ht).hasDerivWithinAt)
    fun t ht ↦ (hpos t ht).re_dotProduct_nonneg v
  simpa [sub_mulVec, dotProduct_sub] using hmono ha hb hab

/-- A curve of matrices has derivative `M'` within `s` at `t` if and only if every entry has
derivative `M' i j` within `s` at `t`, for the default product topology on matrices (which agrees
definitionally with the operator and `ℓ²` operator norm topologies on finite matrices). -/
theorem hasDerivWithinAt_iff_entries {𝕜 E m n : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    {M : 𝕜 → Matrix m n E} {M' : Matrix m n E} {s : Set 𝕜} {t : 𝕜} :
    HasDerivWithinAt M M' s t ↔
      ∀ i j, HasDerivWithinAt (fun τ ↦ M τ i j) (M' i j) s t := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_iff_isLittleOTVS]
  refine (Asymptotics.isLittleOTVS_pi (𝕜 := 𝕜)
    (f := fun x' : 𝕜 ↦ (M x' - M t - (ContinuousLinearMap.toSpanSingleton 𝕜 M') (x' - t)))).trans ?_
  refine forall_congr' fun i ↦ ?_
  exact Asymptotics.isLittleOTVS_pi (𝕜 := 𝕜)
    (f := fun x' : 𝕜 ↦ (M x' i - M t i - (ContinuousLinearMap.toSpanSingleton 𝕜 (M' i)) (x' - t)))

/-- A curve of matrices has derivative `M'` at `t` if and only if every entry has derivative
`M' i j` at `t`. -/
theorem hasDerivAt_iff_entries {𝕜 E m n : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    {M : 𝕜 → Matrix m n E} {M' : Matrix m n E} {t : 𝕜} :
    HasDerivAt M M' t ↔ ∀ i j, HasDerivAt (fun τ ↦ M τ i j) (M' i j) t := by
  simp_rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_entries]

/-- The derivative within `s` at `t` of a curve of matrices that are Hermitian on `s` is
Hermitian, provided `s` has unique derivative at `t` and the parameter field `𝕜` has trivial
star (as for real parameters). -/
theorem isHermitian_of_hasDerivWithinAt {𝕜 R n : Type*} [NontriviallyNormedField 𝕜]
    [StarRing 𝕜] [TrivialStar 𝕜] [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    [StarAddMonoid R] [StarModule 𝕜 R] [ContinuousStar R]
    {H : 𝕜 → Matrix n n R} {H' : Matrix n n R} {s : Set 𝕜} {t : 𝕜}
    (hs : UniqueDiffWithinAt 𝕜 s t) (hH : ∀ τ ∈ s, (H τ).IsHermitian)
    (hHd : HasDerivWithinAt H H' s t) : H'.IsHermitian := by
  have hHt : (H t).IsHermitian := by
    have : (nhdsWithin t s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hs.mem_closure
    have htend : Filter.Tendsto H (nhdsWithin t s) (nhds (H t)) :=
      tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦
        (hasDerivWithinAt_iff_entries.1 hHd i j).continuousWithinAt.tendsto
    have hmem : H t ∈ closure {X : Matrix n n R | X.IsHermitian} :=
      mem_closure_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hH)
    rwa [Matrix.isClosed_setOfPred_isHermitian.closure_eq] at hmem
  have hstar_lin :
      ((starL' 𝕜 : Matrix n n R ≃L[𝕜] Matrix n n R).toContinuousLinearMap ∘L
        ContinuousLinearMap.toSpanSingleton 𝕜 H') =
      ContinuousLinearMap.toSpanSingleton 𝕜 (star H') := by
    ext
    simp
  have hstar : HasFDerivWithinAt (fun τ ↦ star (H τ))
      (ContinuousLinearMap.toSpanSingleton 𝕜 (star H')) s t := by
    rw [← hstar_lin]
    exact (starL' 𝕜 : Matrix n n R ≃L[𝕜] Matrix n n R).toContinuousLinearMap.hasFDerivAtFilter.comp
      hHd.hasFDerivWithinAt Filter.tendsto_map
  have hsame : HasDerivWithinAt H (star H') s t :=
    hstar.congr (fun τ hτ ↦ (hH τ hτ).isSelfAdjoint.star_eq.symm)
      hHt.isSelfAdjoint.star_eq.symm
  exact IsSelfAdjoint.isHermitian (hs.eq_deriv s hsame hHd)

/-- **A matrix curve is differentiated entrywise.** If every entry of a matrix curve `A` has
derivative given by the corresponding entry of `A'` at `t` within `s`, then `A` has derivative `A'`
there, for the `L∞` operator norm on matrices. That norm induces the entrywise topology
(`Matrix.linftyOpTopologicalSpace_eq`), along which `Matrix.of` is continuous as the identity. -/
theorem hasDerivWithinAt_of_entries {𝕜 α m n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup α] [NormedSpace 𝕜 α] [Finite m] [Finite n] {A : 𝕜 → Matrix m n α}
    {A' : Matrix m n α} {s : Set 𝕜} {t : 𝕜}
    (hA : ∀ i j, HasDerivWithinAt (fun τ ↦ A τ i j) (A' i j) s t) : HasDerivWithinAt A A' s t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  -- Read `A` as a curve in the product space of its entries.
  have hA' : HasDerivWithinAt (fun τ ↦ of.symm (A τ)) (of.symm A') s t :=
    hasDerivWithinAt_pi.2 fun i ↦ hasDerivWithinAt_pi.2 fun j ↦ hA i j
  have h := (ofContinuousLinearEquiv 𝕜).hasFDerivAt.comp_hasDerivWithinAt t hA'
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, coe_ofContinuousLinearEquiv,
    Equiv.apply_symm_apply] at h
  exact h

/-- **A matrix curve is differentiated entrywise.** If every entry of a matrix curve `A` has
derivative given by the corresponding entry of `A'` at `t`, then `A` has derivative `A'` at `t`,
for the `L∞` operator norm on matrices. -/
theorem hasDerivAt_of_entries {𝕜 α m n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup α] [NormedSpace 𝕜 α] [Finite m] [Finite n] {A : 𝕜 → Matrix m n α}
    {A' : Matrix m n α} {t : 𝕜} (hA : ∀ i j, HasDerivAt (fun τ ↦ A τ i j) (A' i j) t) :
    HasDerivAt A A' t :=
  hasDerivWithinAt_univ.1 <| hasDerivWithinAt_of_entries fun i j ↦ (hA i j).hasDerivWithinAt

/-- **Product rule for matrix curves, entrywise.** If every entry of the matrix curves `A` and `B`
has derivative given by the corresponding entry of `A'` and `B'` at `t` within `s`, then every entry
of `A * B` has derivative given by the corresponding entry of `A' * B t + A t * B'` there. -/
theorem hasDerivWithinAt_mul_of_entries {𝕜 𝕜' l m p : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] [Fintype m] {A : 𝕜 → Matrix l m 𝕜'}
    {A' : Matrix l m 𝕜'} {B : 𝕜 → Matrix m p 𝕜'} {B' : Matrix m p 𝕜'} {s : Set 𝕜} {t : 𝕜}
    (hA : ∀ i j, HasDerivWithinAt (fun τ ↦ A τ i j) (A' i j) s t)
    (hB : ∀ i j, HasDerivWithinAt (fun τ ↦ B τ i j) (B' i j) s t) (i : l) (j : p) :
    HasDerivWithinAt (fun τ ↦ (A τ * B τ) i j) ((A' * B t + A t * B') i j) s t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ (hA i k).mul (hB k j)
  convert h using 1
  · exact funext fun τ ↦ by simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Finset.sum_add_distrib]

/-- **Entrywise derivative of a constant-sandwiched matrix curve.** If every entry of a matrix
curve `M` has derivative given by the corresponding entry of `M'` at `t` within `s`, then every
entry of `L * M * R` has derivative given by the corresponding entry of `L * M' * R` there. -/
theorem hasDerivWithinAt_const_mul_mul_const_of_entries {𝕜 𝕜' l m p q : Type*}
    [NontriviallyNormedField 𝕜] [NormedRing 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [Fintype m] [Fintype p] (L : Matrix l m 𝕜') (R : Matrix p q 𝕜')
    {M : 𝕜 → Matrix m p 𝕜'} {M' : Matrix m p 𝕜'} {s : Set 𝕜} {t : 𝕜}
    (hM' : ∀ i j, HasDerivWithinAt (fun τ ↦ M τ i j) (M' i j) s t) (i : l) (j : q) :
    HasDerivWithinAt (fun τ ↦ (L * M τ * R) i j) ((L * M' * R) i j) s t := by
  have h1 := hasDerivWithinAt_mul_of_entries
    (A := fun _ ↦ L) (A' := 0) (B := M) (B' := M')
    (fun _ _ ↦ hasDerivWithinAt_const _ _ _) hM'
  have h2 := hasDerivWithinAt_mul_of_entries
    (A := fun τ ↦ L * M τ) (A' := L * M') (B := fun _ ↦ R) (B' := 0)
    (fun a b ↦ by simpa using h1 a b) (fun _ _ ↦ hasDerivWithinAt_const _ _ _) i j
  simpa using h2

/-- **A product of three matrix curves with vanishing derivative is constant.** Let `A`, `G`
and `B` be matrix curves over `RCLike 𝕜` whose entries have, at every `s`, the derivatives given
by the corresponding entries of `A' s`, `G' s` and `B' s`. If the product rule derivative
`A' s * G s * B s + A s * G' s * B s + A s * G s * B' s` vanishes for every `s`, then
`A * G * B` is constant. -/
theorem mul_mul_eq_of_hasDerivAt_of_entries {𝕜 𝕜' l m n p : Type*} [RCLike 𝕜] [NormedRing 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [Fintype m] [Fintype n] {A A' : 𝕜 → Matrix l m 𝕜'}
    {G G' : 𝕜 → Matrix m n 𝕜'} {B B' : 𝕜 → Matrix n p 𝕜'}
    (hA : ∀ s i j, HasDerivAt (fun τ ↦ A τ i j) (A' s i j) s)
    (hG : ∀ s i j, HasDerivAt (fun τ ↦ G τ i j) (G' s i j) s)
    (hB : ∀ s i j, HasDerivAt (fun τ ↦ B τ i j) (B' s i j) s)
    (h : ∀ s, A' s * G s * B s + A s * G' s * B s + A s * G s * B' s = 0) (x y : 𝕜) :
    A x * G x * B x = A y * G y * B y := by
  have hF (s : 𝕜) (i : l) (j : p) : HasDerivAt (fun τ ↦ (A τ * G τ * B τ) i j) 0 s := by
    have h' := hasDerivWithinAt_mul_of_entries (s := Set.univ)
      (hasDerivWithinAt_mul_of_entries (fun i j ↦ (hA s i j).hasDerivWithinAt)
        fun i j ↦ (hG s i j).hasDerivWithinAt) (fun i j ↦ (hB s i j).hasDerivWithinAt) i j
    rwa [hasDerivWithinAt_univ, Matrix.add_mul, h s, Matrix.zero_apply] at h'
  ext i j
  exact TauCeti.is_const_of_hasDerivAt_zero (fun t ↦ hF t i j) x y

variable {𝕜 𝕜' ι : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [Fintype ι] [DecidableEq ι]
  {A : 𝕜 → Matrix ι ι 𝕜'} {A' : Matrix ι ι 𝕜'} {t : 𝕜}

/-- **Jacobi's adjugate formula along a curve.** If every entry of a matrix curve `A` has
derivative given by the corresponding entry of `A'` at `t` within `s`, then `det A` has derivative
`trace (adjugate (A t) * A')` there. The matrix `A t` may be singular. -/
theorem hasDerivWithinAt_det_of_entries_adjugate {s : Set 𝕜}
    (hA : ∀ i j, HasDerivWithinAt (fun τ ↦ A τ i j) (A' i j) s t) :
    HasDerivWithinAt (fun τ ↦ (A τ).det) ((A t).adjugate * A').trace s t := by
  have h := ((differentiable_det (𝕜 := 𝕜') _).hasFDerivAt.restrictScalars 𝕜).comp_hasDerivWithinAt
    t (hasDerivWithinAt_of_entries hA)
  exact h.congr_deriv (fderiv_det_apply_adjugate _ _)

/-- **Jacobi's adjugate formula along a curve.** If every entry of a matrix curve `A` has
derivative given by the corresponding entry of `A'` at `t`, then `det A` has derivative
`trace (adjugate (A t) * A')` at `t`. The matrix `A t` may be singular. -/
theorem hasDerivAt_det_of_entries_adjugate
    (hA : ∀ i j, HasDerivAt (fun τ ↦ A τ i j) (A' i j) t) :
    HasDerivAt (fun τ ↦ (A τ).det) ((A t).adjugate * A').trace t :=
  hasDerivWithinAt_univ.1 <|
    hasDerivWithinAt_det_of_entries_adjugate fun i j ↦ (hA i j).hasDerivWithinAt

/-- **Jacobi's formula** for a matrix of differentiable functions, with entrywise derivatives. -/
theorem deriv_det_eq_trace (hA : ∀ i j, DifferentiableAt 𝕜 (fun z ↦ A z i j) t) :
    deriv (fun z ↦ (A z).det) t =
      ((A t).adjugate * of fun i j ↦ deriv (fun z ↦ A z i j) t).trace :=
  (hasDerivAt_det_of_entries_adjugate fun i j ↦ (hA i j).hasDerivAt).deriv

/-- **Jacobi's formula along a curve.** If every entry of a matrix curve `A` has derivative given
by the corresponding entry of `A'` at `t` within `s`, and `A t` is invertible, then `det A` has
derivative `det (A t) * trace ((A t)⁻¹ * A')` there. -/
theorem hasDerivWithinAt_det_of_entries {s : Set 𝕜}
    (hA : ∀ i j, HasDerivWithinAt (fun τ ↦ A τ i j) (A' i j) s t) (hdet : IsUnit (A t).det) :
    HasDerivWithinAt (fun τ ↦ (A τ).det) ((A t).det * ((A t)⁻¹ * A').trace) s t :=
  (hasDerivWithinAt_det_of_entries_adjugate hA).congr_deriv <|
    (fderiv_det_apply_adjugate _ _).symm.trans (fderiv_det_apply hdet _)

/-- **Jacobi's formula along a curve.** If every entry of a matrix curve `A` has derivative given
by the corresponding entry of `A'` at `t`, and `A t` is invertible, then `det A` has derivative
`det (A t) * trace ((A t)⁻¹ * A')` at `t`. -/
theorem hasDerivAt_det_of_entries (hA : ∀ i j, HasDerivAt (fun τ ↦ A τ i j) (A' i j) t)
    (hdet : IsUnit (A t).det) :
    HasDerivAt (fun τ ↦ (A τ).det) ((A t).det * ((A t)⁻¹ * A').trace) t :=
  hasDerivWithinAt_univ.1 <|
    hasDerivWithinAt_det_of_entries (fun i j ↦ (hA i j).hasDerivWithinAt) hdet

/-- **The derivative of the inverse along a curve, entrywise.** If every entry of a matrix curve
`A` has derivative given by the corresponding entry of `A'` at `t` within `s`, and `A t` is
invertible, then every entry of `A⁻¹` has derivative given by the corresponding entry of
`-((A t)⁻¹ * A' * (A t)⁻¹)` there. -/
theorem hasDerivWithinAt_inv_of_entries {s : Set 𝕜}
    (hA : ∀ i j, HasDerivWithinAt (fun τ ↦ A τ i j) (A' i j) s t) (hdet : IsUnit (A t).det)
    (i j : ι) :
    HasDerivWithinAt (fun τ ↦ (A τ)⁻¹ i j) ((-((A t)⁻¹ * A' * (A t)⁻¹)) i j) s t := by
  -- Differentiate `A` as a matrix curve, invert, and read off the entries.
  exact hasDerivWithinAt_iff_entries.1
    (((hasFDerivAt_inv hdet).restrictScalars 𝕜).comp_hasDerivWithinAt t
      (hasDerivWithinAt_of_entries hA)) i j

end Matrix
