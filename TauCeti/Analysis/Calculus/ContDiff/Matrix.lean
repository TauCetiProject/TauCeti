/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
public import TauCeti.LinearAlgebra.Matrix.UpperEntries
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Smoothness of determinants, adjugates and products

The determinant of a square matrix is a polynomial in its entries, so a matrix-valued map whose
entries are `C^n` has a `C^n` determinant. This is the `C^n` counterpart of Mathlib's
`Continuous.matrix_det`, and holds at every regularity, including analytic regularity, globally
(`ContDiff.matrix_det`), on a set (`ContDiffOn.matrix_det`) and at a point
(`ContDiffAt.matrix_det`); for analytic entries the determinant is analytic
(`AnalyticAt.matrix_det`). Likewise analytic entries give analytic entries of products
(`AnalyticAt.matrix_mul_apply`) and matrix-vector products (`AnalyticAt.matrix_mulVec_apply`), of
adjugates (`AnalyticAt.matrix_adjugate`) and, where the determinant does not vanish, of inverses
over a normed field (`AnalyticAt.matrix_inv_apply`), and likewise `C^n` entries give `C^n` entries
of inverses there (`ContDiffOn.matrix_inv_apply`, `ContDiffAt.matrix_inv_apply`) and of products
`M⁻¹ * P` (`ContDiffOn.matrix_inv_mul_apply`, `ContDiffAt.matrix_inv_mul_apply`). Filling in a
symmetric matrix from its upper-triangular entries is analytic
(`AnalyticAt.matrix_ofUpperEntries_apply`, `Matrix.analyticAt_ofUpperEntries`). Conversely, a
matrix-valued map that is analytic for the elementwise norm has analytic entries
(`AnalyticAt.matrix_apply`); analyticity for that norm is equivalent to analyticity of all entries
(`TauCeti.analyticAt_matrix_iff`). For an analytic matrix family `M`, each entry of `z I - M(t)` is
jointly analytic in `(t, z)` (`Matrix.analyticAt_scalar_sub_apply`).

Each entry of the adjugate is the determinant of a matrix whose entries are entries of the
original matrix or constants, so the adjugate of such a map again has `C^n` entries
(`ContDiff.matrix_adjugate`, `ContDiffOn.matrix_adjugate` and `ContDiffAt.matrix_adjugate`), the
`C^n` counterpart of Mathlib's `Continuous.matrix_adjugate`.

The Leibniz expansion of the determinant also bounds its iterated derivatives by those of the
entries (`TauCeti.norm_iteratedFDeriv_det_le`), and likewise for the entries of the adjugate
(`TauCeti.norm_iteratedFDeriv_adjugate_apply_le`). Dividing by a determinant through the adjugate
is how a cutoff is divided by an invertible matrix symbol, as in microlocal elliptic regularity
for systems.

Matrix multiplication on arrays of entries is a continuous bilinear map
(`TauCeti.matrixMulCLM`), so the product of two matrix-valued maps that are smooth with bounded
derivatives entrywise is again smooth with bounded derivatives entrywise
(`TauCeti.matrix_mul_mem_smoothBoundedDerivatives`).

The entries of the slices `y ↦ P (t, y)` of a `C^n` map on a product, with values in matrices
over a normed space, are `C^n` (`ContDiff.matrix_apply_prodMk`), with iterated derivatives
bounded by the joint ones (`ContDiffAt.norm_iteratedFDeriv_matrix_apply_prodMk_le`); this is how
bounds on the derivatives of the coefficients of an evolution equation pass to its time slices.
-/

public section

variable {𝕜 E 𝔸 ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] [Fintype ι] [DecidableEq ι] {n : WithTop ℕ∞}
  {s : Set E}

/-- A matrix-valued map whose entries are `C^n` on a set has a determinant that is `C^n` there. -/
theorem ContDiffOn.matrix_det {M : E → Matrix ι ι 𝔸}
    (hM : ∀ i j, ContDiffOn 𝕜 n (fun x ↦ M x i j) s) :
    ContDiffOn 𝕜 n (fun x ↦ (M x).det) s := by
  simp_rw [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hM _ _)

/-- A matrix-valued map whose entries are `C^n` at a point has a determinant which is `C^n` there.
-/
theorem ContDiffAt.matrix_det {M : E → Matrix ι ι 𝔸} {x : E}
    (hM : ∀ i j, ContDiffAt 𝕜 n (fun y ↦ M y i j) x) : ContDiffAt 𝕜 n (fun y ↦ (M y).det) x := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hM _ _)

/-- A matrix-valued map with `C^n` entries has a `C^n` determinant. -/
theorem ContDiff.matrix_det {M : E → Matrix ι ι 𝔸} (hM : ∀ i j, ContDiff 𝕜 n fun x ↦ M x i j) :
    ContDiff 𝕜 n fun x ↦ (M x).det :=
  contDiffOn_univ.1 (ContDiffOn.matrix_det fun i j ↦ (hM i j).contDiffOn)

/-- A matrix-valued map whose entries are analytic at a point has a determinant which is analytic
there, the analytic counterpart of `ContDiffAt.matrix_det`. No completeness is needed. -/
theorem AnalyticAt.matrix_det {M : E → Matrix ι ι 𝔸} {x : E}
    (hM : ∀ i j, AnalyticAt 𝕜 (fun y ↦ M y i j) x) : AnalyticAt 𝕜 (fun y ↦ (M y).det) x := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ hM _ _)

/-- A matrix-valued map whose entries are `C^n` on a set has an adjugate whose entries are `C^n`
there. -/
theorem ContDiffOn.matrix_adjugate {M : E → Matrix ι ι 𝔸}
    (hM : ∀ i j, ContDiffOn 𝕜 n (fun x ↦ M x i j) s) (i j : ι) :
    ContDiffOn 𝕜 n (fun x ↦ (M x).adjugate i j) s := by
  simp only [Matrix.adjugate_apply]
  refine ContDiffOn.matrix_det fun k l ↦ ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffOn_const
  · exact hM k l

/-- A matrix-valued map whose entries are `C^n` at a point has an adjugate whose entries are `C^n`
there. -/
theorem ContDiffAt.matrix_adjugate {M : E → Matrix ι ι 𝔸} {x : E}
    (hM : ∀ i j, ContDiffAt 𝕜 n (fun y ↦ M y i j) x) (i j : ι) :
    ContDiffAt 𝕜 n (fun y ↦ (M y).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine ContDiffAt.matrix_det fun k l ↦ ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hM k l

/-- A matrix-valued map with `C^n` entries has an adjugate with `C^n` entries. -/
theorem ContDiff.matrix_adjugate {M : E → Matrix ι ι 𝔸}
    (hM : ∀ i j, ContDiff 𝕜 n fun x ↦ M x i j) (i j : ι) :
    ContDiff 𝕜 n fun x ↦ (M x).adjugate i j :=
  contDiffOn_univ.1 (ContDiffOn.matrix_adjugate (fun i j ↦ (hM i j).contDiffOn) i j)

/-- A matrix-valued map whose entries are analytic at a point has an adjugate whose entries are
analytic there, the analytic counterpart of `ContDiffAt.matrix_adjugate`. -/
theorem AnalyticAt.matrix_adjugate {M : E → Matrix ι ι 𝔸} {x : E}
    (hM : ∀ i j, AnalyticAt 𝕜 (fun y ↦ M y i j) x) (i j : ι) :
    AnalyticAt 𝕜 (fun y ↦ (M y).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine AnalyticAt.matrix_det fun k l ↦ ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact hM k l

namespace Matrix

/-- Each entry of the shifted matrix `z I - M(t)` is jointly analytic in `(t, z)` whenever
the corresponding entry of `M` is analytic in `t`. The entries may lie in a noncommutative normed
algebra. -/
theorem analyticAt_scalar_sub_apply {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    {M : E → Matrix ι ι R} {t₀ : E} (μ : R) {i j : ι} (h : AnalyticAt 𝕜 (fun t ↦ M t i j) t₀) :
    AnalyticAt 𝕜 (fun p : E × R ↦ (scalar ι p.2 - M p.1) i j) (t₀, μ) := by
  simp only [Matrix.sub_apply, scalar_apply, ← smul_one_eq_diagonal, Matrix.smul_apply,
    smul_eq_mul]
  exact (analyticAt_snd.mul analyticAt_const).sub (h.comp_of_eq analyticAt_fst rfl)

end Matrix

/-- The product of two matrix-valued maps whose entries are analytic at a point has entries that
are analytic there. The entries may lie in a noncommutative normed algebra. -/
theorem AnalyticAt.matrix_mul_apply {R l m o : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    [Fintype m]
    {M : E → Matrix l m R} {N : E → Matrix m o R} {x : E}
    (hM : ∀ i j, AnalyticAt 𝕜 (fun y ↦ M y i j) x) (hN : ∀ i j, AnalyticAt 𝕜 (fun y ↦ N y i j) x)
    (i : l) (j : o) : AnalyticAt 𝕜 (fun y ↦ (M y * N y) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦ (hM i k).mul (hN k j)

/-- A matrix-valued map and a vector-valued map whose entries are analytic at a point have a
matrix-vector product whose entries are analytic there. The entries may lie in a noncommutative
normed algebra. -/
theorem AnalyticAt.matrix_mulVec_apply {R l m : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    [Fintype m] {M : E → Matrix l m R} {v : E → m → R} {x : E}
    (hM : ∀ i j, AnalyticAt 𝕜 (fun y ↦ M y i j) x) (hv : ∀ j, AnalyticAt 𝕜 (fun y ↦ v y j) x)
    (i : l) : AnalyticAt 𝕜 (fun y ↦ (M y).mulVec (v y) i) x := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦ (hM i k).mul (hv k)

/-- The inverse of a matrix-valued map whose entries are analytic at a point, and whose value
there is invertible, has entries that are analytic there. -/
theorem AnalyticAt.matrix_inv_apply {𝕝 : Type*} [NormedField 𝕝] [NormedAlgebra 𝕜 𝕝]
    {M : E → Matrix ι ι 𝕝} {x : E} (hM : ∀ i j, AnalyticAt 𝕜 (fun y ↦ M y i j) x)
    (hdet : (M x).det ≠ 0) (i j : ι) : AnalyticAt 𝕜 (fun y ↦ (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((AnalyticAt.matrix_det hM).inv hdet).mul (AnalyticAt.matrix_adjugate hM i j)

/-- The inverse of a matrix-valued map whose entries are `C^n` on a set, and whose determinant does
not vanish there, has entries that are `C^n` there. -/
theorem ContDiffOn.matrix_inv_apply {𝕝 : Type*} [NormedField 𝕝] [NormedAlgebra 𝕜 𝕝]
    {M : E → Matrix ι ι 𝕝} (hM : ∀ i j, ContDiffOn 𝕜 n (fun x ↦ M x i j) s)
    (hdet : ∀ x ∈ s, (M x).det ≠ 0) (i j : ι) : ContDiffOn 𝕜 n (fun x ↦ (M x)⁻¹ i j) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((ContDiffOn.matrix_det hM).inv hdet).mul (ContDiffOn.matrix_adjugate hM i j)

/-- The inverse of a matrix-valued map whose entries are `C^n` at a point, and whose value there
is invertible, has entries that are `C^n` there. -/
theorem ContDiffAt.matrix_inv_apply {𝕝 : Type*} [NormedField 𝕝] [NormedAlgebra 𝕜 𝕝]
    {M : E → Matrix ι ι 𝕝} {x : E} (hM : ∀ i j, ContDiffAt 𝕜 n (fun y ↦ M y i j) x)
    (hdet : (M x).det ≠ 0) (i j : ι) : ContDiffAt 𝕜 n (fun y ↦ (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((ContDiffAt.matrix_det hM).inv hdet).mul (ContDiffAt.matrix_adjugate hM i j)

/-- For matrix-valued maps `M` and `P` whose entries are `C^n` on a set, where the determinant of
`M` does not vanish, the entries of `M⁻¹ * P` are `C^n` there. -/
theorem ContDiffOn.matrix_inv_mul_apply {𝕝 κ : Type*} [NormedField 𝕝] [NormedAlgebra 𝕜 𝕝]
    {M : E → Matrix ι ι 𝕝} {P : E → Matrix ι κ 𝕝}
    (hM : ∀ i j, ContDiffOn 𝕜 n (fun x ↦ M x i j) s)
    (hP : ∀ i j, ContDiffOn 𝕜 n (fun x ↦ P x i j) s) (hdet : ∀ x ∈ s, (M x).det ≠ 0)
    (i : ι) (j : κ) : ContDiffOn 𝕜 n (fun x ↦ ((M x)⁻¹ * P x) i j) s := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ ↦ (ContDiffOn.matrix_inv_apply hM hdet i k).mul (hP k j)

/-- For matrix-valued maps `M` and `P` whose entries are `C^n` at a point, where `M` has nonzero
determinant, the entries of `M⁻¹ * P` are `C^n` there. -/
theorem ContDiffAt.matrix_inv_mul_apply {𝕝 κ : Type*} [NormedField 𝕝] [NormedAlgebra 𝕜 𝕝]
    {M : E → Matrix ι ι 𝕝} {P : E → Matrix ι κ 𝕝} {x : E}
    (hM : ∀ i j, ContDiffAt 𝕜 n (fun y ↦ M y i j) x)
    (hP : ∀ i j, ContDiffAt 𝕜 n (fun y ↦ P y i j) x) (hdet : (M x).det ≠ 0)
    (i : ι) (j : κ) : ContDiffAt 𝕜 n (fun y ↦ ((M y)⁻¹ * P y) i j) x := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ ↦ (ContDiffAt.matrix_inv_apply hM hdet i k).mul (hP k j)

/-- If the upper-triangular entries of a family of matrices are analytic at a point, then so are
all the entries of the symmetric matrices they determine. -/
theorem AnalyticAt.matrix_ofUpperEntries_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {p : ℕ} {f : E → TauCeti.upperTriangle p → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) (i j : Fin p) :
    AnalyticAt 𝕜 (fun y ↦ Matrix.ofUpperEntries (f y) i j) x := by
  simp only [Matrix.ofUpperEntries_apply]
  split_ifs <;> exact (ContinuousLinearMap.proj (R := 𝕜) _).analyticAt _ |>.comp hf

open scoped Matrix.Norms.Elementwise in
/-- The map `Matrix.ofUpperEntries`, filling in a symmetric matrix from its upper-triangular
entries, is analytic (for the entrywise sup norm on matrices). -/
theorem Matrix.analyticAt_ofUpperEntries {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p : ℕ} (u : TauCeti.upperTriangle p → F) :
    AnalyticAt 𝕜 (Matrix.ofUpperEntries (R := F) (p := p)) u :=
  AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ analyticAt_id.matrix_ofUpperEntries_apply i j

open scoped Matrix.Norms.Elementwise in
/-- The entries of a matrix-valued map that is analytic at a point, for the elementwise (sup)
norm on matrices (`Matrix.Norms.Elementwise`), are analytic there. -/
theorem AnalyticAt.matrix_apply {F m o : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [Fintype m] [Fintype o] {M : E → Matrix m o F} {x : E} (hM : AnalyticAt 𝕜 M x) (i : m)
    (j : o) : AnalyticAt 𝕜 (fun y ↦ M y i j) x :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hM i) j

open scoped Matrix.Norms.Elementwise in
/-- A matrix-valued map is analytic at a point, for the elementwise (sup) norm on matrices
(`Matrix.Norms.Elementwise`), if and only if all its entries are analytic there. -/
theorem TauCeti.analyticAt_matrix_iff {F m o : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [Fintype m] [Fintype o] {M : E → Matrix m o F} {x : E} :
    AnalyticAt 𝕜 M x ↔ ∀ i j, AnalyticAt 𝕜 (fun y ↦ M y i j) x :=
  -- The elementwise norm is by definition the norm of `m → o → F`, so `AnalyticAt.pi` applies to
  -- the rows and then to the entries.
  ⟨fun h ↦ h.matrix_apply, fun h ↦ AnalyticAt.pi fun i ↦ AnalyticAt.pi (h i)⟩

section Slice

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {l m : Type*} [Fintype l] [Fintype m] {P : E × F → Matrix l m G}

/-- The entries of the slices `y ↦ P (t, y)` of a `C^n` map `P` with values in matrices over a
normed space are `C^n`. -/
theorem ContDiff.matrix_apply_prodMk (hP : ContDiff 𝕜 n fun p ↦ Matrix.of.symm (P p)) (t : E)
    (i : l) (j : m) : ContDiff 𝕜 n fun y ↦ P (t, y) i j := by
  have h := (contDiff_pi.1 (contDiff_pi.1 hP i) j).comp (contDiff_const (c := t).prodMk contDiff_id)
  simpa only [Function.comp_def, Matrix.of_symm_apply, id] using h

/-- The iterated derivatives of order `k ≤ n` at `y` of an entry of a slice `y ↦ P (t, y)` of a
map `P` with values in matrices over a normed space that is `C^n` at `(t, y)` are bounded by the
joint iterated derivatives of `P` there. -/
theorem ContDiffAt.norm_iteratedFDeriv_matrix_apply_prodMk_le {t : E} {y : F}
    (hP : ContDiffAt 𝕜 n (fun p ↦ Matrix.of.symm (P p)) (t, y)) (k : ℕ) (hk : k ≤ n) (i : l)
    (j : m) : ‖iteratedFDeriv 𝕜 k (fun y ↦ P (t, y) i j) y‖ ≤
      ‖iteratedFDeriv 𝕜 k (fun p ↦ Matrix.of.symm (P p)) (t, y)‖ := by
  set L : (l → m → G) →L[𝕜] G := (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : m ↦ G) j).comp
    (ContinuousLinearMap.proj (φ := fun _ : l ↦ m → G) i)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v ↦ by
    simpa [L] using (norm_le_pi_norm (v i) j).trans (norm_le_pi_norm v i)
  have hs : ContDiffAt 𝕜 n (fun y ↦ Matrix.of.symm (P (t, y))) y :=
    hP.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have he : (fun y ↦ P (t, y) i j) = L ∘ fun y ↦ Matrix.of.symm (P (t, y)) := by
    funext y
    simp only [L, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Matrix.of_symm_apply]
  calc ‖iteratedFDeriv 𝕜 k (fun y ↦ P (t, y) i j) y‖
      = ‖iteratedFDeriv 𝕜 k (L ∘ fun y ↦ Matrix.of.symm (P (t, y))) y‖ := by rw [he]
    _ ≤ ‖L‖ * ‖iteratedFDeriv 𝕜 k (fun y ↦ Matrix.of.symm (P (t, y))) y‖ :=
      L.norm_iteratedFDeriv_comp_left hs hk
    _ ≤ 1 * ‖iteratedFDeriv 𝕜 k (fun p ↦ Matrix.of.symm (P p)) (t, y)‖ := by
      gcongr
      exact hP.norm_iteratedFDeriv_prod_right_le k hk
    _ = _ := one_mul _

end Slice

namespace TauCeti

variable [NormOneClass 𝔸]

/-- **Derivative bounds for a determinant.** If the derivatives of order at most `k ≤ n` at `y` of
the `C^n` entries `M x i j` of a matrix-valued map are bounded by `C i j`, then those of its
determinant are bounded by `∑ σ, 2 ^ (k * card ι) ∏ i, C (σ i) i`, following the Leibniz expansion
of the determinant. -/
theorem norm_iteratedFDeriv_det_le {M : E → Matrix ι ι 𝔸}
    (hM : ∀ i j, ContDiff 𝕜 n fun x ↦ M x i j) {k : ℕ} (hk : k ≤ n) {C : ι → ι → ℝ} {y : E}
    (hC : ∀ i j, ∀ l ≤ k, ‖iteratedFDeriv 𝕜 l (fun x ↦ M x i j) y‖ ≤ C i j) :
    ∀ l ≤ k, ‖iteratedFDeriv 𝕜 l (fun x ↦ (M x).det) y‖ ≤
      ∑ σ : Equiv.Perm ι, 2 ^ (k * Fintype.card ι) * ∏ i, C (σ i) i := by
  intro l hl
  have hdet : (fun x ↦ (M x).det) = ∑ σ : Equiv.Perm ι,
      fun x ↦ (Equiv.Perm.sign σ : ℤ) • ∏ i, M x (σ i) i := by
    ext x
    simp [Matrix.det_apply, Units.smul_def]
  have hl' : (l : WithTop ℕ∞) ≤ n := (Nat.cast_le.2 hl).trans hk
  rw [hdet, iteratedFDeriv_sum_apply fun σ _ ↦
    ((contDiff_prod fun i _ ↦ hM _ _).const_smul _).contDiffAt.of_le hl']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  rw [iteratedFDeriv_const_smul_apply' ((contDiff_prod fun i _ ↦ hM _ _).contDiffAt.of_le hl')]
  have h := norm_iteratedFDeriv_prod_le_of_forall_le Finset.univ (fun i _ ↦ hM _ _) hk
    (fun i _ ↦ hC (σ i) i) l hl
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simpa [hσ] using h

/-- **Derivative bounds for an adjugate.** If the derivatives of order at most `k ≤ n` at `y` of
the `C^n` entries of a matrix-valued map are bounded by `X`, then those of every entry of its
adjugate are bounded by `(card ι)! 2 ^ (k * card ι) X ^ (card ι - 1)`: each term of the Leibniz
expansion of an entry of the adjugate has one constant factor. -/
theorem norm_iteratedFDeriv_adjugate_apply_le {M : E → Matrix ι ι 𝔸}
    (hM : ∀ i j, ContDiff 𝕜 n fun x ↦ M x i j) {k : ℕ} (hk : k ≤ n) {X : ℝ} {y : E}
    (hX : ∀ i j, ∀ l ≤ k, ‖iteratedFDeriv 𝕜 l (fun x ↦ M x i j) y‖ ≤ X) (i j : ι) :
    ∀ l ≤ k, ‖iteratedFDeriv 𝕜 l (fun x ↦ (M x).adjugate i j) y‖ ≤
      (Fintype.card ι).factorial * 2 ^ (k * Fintype.card ι) * X ^ (Fintype.card ι - 1) := by
  intro l hl
  -- The adjugate is the determinant of `M` with its `j`-th row replaced by a constant row, whose
  -- derivatives are bounded by `1`.
  have hrow (a b : ι) : ∀ l ≤ k, ‖iteratedFDeriv 𝕜 l
      (fun x ↦ (M x).updateRow j (Pi.single i 1) a b) y‖ ≤ if a = j then 1 else X := by
    intro l hl
    by_cases h : a = j
    · simp only [h, Matrix.updateRow_self, ↓reduceIte]
      rcases Nat.eq_zero_or_pos l with rfl | hl0
      · by_cases hb : b = i <;> simp [hb]
      · simp [iteratedFDeriv_const_of_ne hl0.ne']
    · simpa [h] using hX a b l hl
  simp_rw [Matrix.adjugate_apply]
  refine (norm_iteratedFDeriv_det_le (fun a b ↦ ?_) hk hrow l hl).trans_eq ?_
  · by_cases h : a = j
    · simp [h, contDiff_const]
    · simpa [h] using hM a b
  -- Exactly one factor of each Leibniz term comes from the constant row.
  have hprod (σ : Equiv.Perm ι) :
      ∏ a, (if σ a = j then (1 : ℝ) else X) = X ^ (Fintype.card ι - 1) := by
    rw [Equiv.prod_comp σ (fun a ↦ if a = j then (1 : ℝ) else X)]
    simp [Finset.prod_ite, Finset.filter_ne', Finset.card_erase_of_mem]
  simp only [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  ring

section MatrixMul

variable {l m o : Type*} [Fintype l] [Fintype m] [Fintype o] [CompleteSpace 𝕜]

open Matrix

variable (𝕜 l m o) in
/-- Matrix multiplication on arrays of entries, as a continuous bilinear map. -/
noncomputable def matrixMulCLM : (l → m → 𝕜) →L[𝕜] (m → o → 𝕜) →L[𝕜] (l → o → 𝕜) :=
  (((mulLinearMap 𝕜).compl₁₂ (ofLinearEquiv 𝕜).toLinearMap (ofLinearEquiv 𝕜).toLinearMap).compr₂
    (ofLinearEquiv 𝕜).symm.toLinearMap).toContinuousBilinearMap

@[simp]
theorem matrixMulCLM_apply (a : l → m → 𝕜) (b : m → o → 𝕜) :
    matrixMulCLM 𝕜 l m o a b = of.symm (of a * of b) := by
  simp [matrixMulCLM]

/-- **Products of matrix fields with bounded derivatives.** If two matrix-valued maps are smooth
with bounded derivatives entrywise, so is their product. -/
theorem matrix_mul_mem_smoothBoundedDerivatives {f : E → Matrix l m 𝕜} {g : E → Matrix m o 𝕜}
    (hf : (fun x ↦ of.symm (f x)) ∈ smoothBoundedDerivatives 𝕜 E (l → m → 𝕜))
    (hg : (fun x ↦ of.symm (g x)) ∈ smoothBoundedDerivatives 𝕜 E (m → o → 𝕜)) :
    (fun x ↦ of.symm (f x * g x)) ∈ smoothBoundedDerivatives 𝕜 E (l → o → 𝕜) := by
  have hfun : (fun x ↦ of.symm (f x * g x)) =
      fun x ↦ matrixMulCLM 𝕜 l m o (of.symm (f x)) (of.symm (g x)) := by
    funext x
    rw [matrixMulCLM_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hfun]
  exact (matrixMulCLM 𝕜 l m o).mem_smoothBoundedDerivatives_of_bilinear hf hg

end MatrixMul

end TauCeti
