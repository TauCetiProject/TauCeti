/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Instances.Int
public import TauCeti.Topology.Algebra.Module.Matrix
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.Star
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Derivatives of matrix-vector products and matrix products

For a matrix field `A`, a vector field `v`, and specified coordinate directions `e i`,
the sum of the directional derivatives of the components of `A *ᵥ v` is the trace contraction
of `A` with the directional Jacobian of `v`, plus the column-divergence term of `A` applied to
`v`. In particular, the latter term vanishes when every column has zero directional divergence.

The field and the directions may be defined on any normed vector space over a nontrivially
normed field. Neither completeness nor independence of the directions is required. Entrywise
differentiability of a rectangular matrix field `M : E → Matrix κ ι 𝕜` also implies
differentiability of the induced continuous-linear-map family `x ↦ (M x).mulVecCLM`
(`Matrix.differentiableWithinAt_mulVecCLM`, `Matrix.differentiableAt_mulVecCLM`,
`Matrix.differentiableOn_mulVecCLM`, `Matrix.differentiable_mulVecCLM`), and hence of the
matrix-vector product with a differentiable vector field
(`Matrix.differentiableWithinAt_mulVec`, `Matrix.differentiableAt_mulVec`),
whose derivative in any direction obeys the product rule (`Matrix.fderiv_mulVec_apply`).
If a coordinate of `S *ᵥ v x`, for a constant matrix `S`, is constant near a point, the same
coordinate of `S` applied to a directional derivative of `v` vanishes there
(`Matrix.mulVec_fderiv_apply_eq_zero`).
Differentiability of a matrix-valued function of two variables at a point gives
differentiability of its entries in each variable separately
(`Matrix.differentiableAt_entry_fst`, `Matrix.differentiableAt_entry_snd`). When `M x` is
symmetric, the two vector-derivative terms in the directional derivative of the quadratic form
`y ↦ ⟪u y, M y u y⟫` agree (`Matrix.IsSymm.fderiv_dotProduct_mulVec_self_apply`).
Over `RCLike 𝕜`, the real entrywise derivative of a family of Hermitian matrices is Hermitian in
every direction (`Matrix.isHermitian_fderiv_apply`). For the elementwise norm, the entries of the
self-adjoint part `(X + Xᴴ) / 2` of a matrix are smooth real-linear functions of `X`
(`Matrix.contDiff_selfAdjointPart_apply`, `Matrix.fderiv_selfAdjointPart_apply`). The
entries of a matrix in the real vector space of Hermitian matrices are real-linear functions of
it, hence their own derivatives (`Matrix.hasFDerivAt_selfAdjoint_apply`), so the matrix of these
derivatives in a direction `H` is `H` (`Matrix.of_fderiv_selfAdjoint_apply_eq`).

Differentiability (at a point or globally) passes from a matrix-valued map to its entries,
trace, and determinant (`DifferentiableAt.matrix_elem`, `Differentiable.matrix_elem`,
`DifferentiableAt.matrix_trace`, `Differentiable.matrix_trace`, `DifferentiableAt.matrix_det`,
`Differentiable.matrix_det`), the counterparts of Mathlib's `Continuous.matrix_elem`,
`Continuous.matrix_trace` and `Continuous.matrix_det`.

Over a complete nontrivially normed field, a family of finite matrices `y ↦ M y` induces a
differentiable family of continuous linear maps `y ↦ (Matrix.toLin' (M y)).toContinuousLinearMap`
within a set, at a point, or on a domain if and only if every matrix entry `y ↦ M y i j` is
differentiable (`TauCeti.differentiableWithinAt_toContinuousLinearMap_toLin'`,
`TauCeti.differentiableAt_toContinuousLinearMap_toLin'`,
`TauCeti.differentiableOn_toContinuousLinearMap_toLin'`,
`TauCeti.differentiable_toContinuousLinearMap_toLin'`).

For a constant matrix `M`, a map that agrees near `x` with `M *ᵥ f + b` has derivative `M f'(x)`
at `x` (`HasFDerivAt.of_eventuallyEq_mulVec_add`). Conversely, if the derivatives of two `C¹`
maps `A` and `A'` on an open preconnected set differ at each point by an integer matrix, and the
derivative of `A` is injective, then `A' = M A + b` for a constant integer matrix `M`
(`TauCeti.exists_eq_mulVec_add_of_forall_exists_fderiv_eq`).

The product of two differentiable rectangular matrix families is differentiable
(`DifferentiableAt.matrix_mul`).

If the entries of a square matrix family over a commutative normed algebra are differentiable on a
set, so are its determinant (`TauCeti.differentiableOn_matrix_det`) and the entries of its adjugate
(`TauCeti.differentiableOn_matrix_adjugate_apply`).

Evaluating a differentiable family of continuous bilinear forms on two fixed indexed families
of vectors gives a differentiable matrix field (`DifferentiableAt.toMatrix₂Aux_toBilinForm`).
-/

public section

/-- Evaluating a differentiable family of continuous bilinear forms on two fixed indexed
families of vectors gives a differentiable matrix field. -/
theorem DifferentiableAt.toMatrix₂Aux_toBilinForm
    {𝕜 V E ι κ : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul 𝕜 V]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    {g : V → E →L[𝕜] E →L[𝕜] 𝕜} {x : V}
    (hg : DifferentiableAt 𝕜 g x) (v : ι → E) (w : κ → E) :
    DifferentiableAt 𝕜 (fun z ↦ LinearMap.toMatrix₂Aux 𝕜 v w (g z).toBilinForm) x := by
  let A : (E →L[𝕜] E →L[𝕜] 𝕜) →L[𝕜] (ι → κ → 𝕜) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) (w j)).comp
        (ContinuousLinearMap.applyₗ (E →L[𝕜] 𝕜) (RingHom.id 𝕜) (v i))
  exact A.differentiableAt.comp x hg

namespace Matrix

variable {ι E 𝕜 : Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If every entry of `M : E → Matrix κ ι 𝕜` is differentiable within `s` at `x`, then the
induced operator family `y ↦ (M y).mulVecCLM` is differentiable within `s` at `x`. -/
theorem differentiableWithinAt_mulVecCLM {κ : Type*} [Finite κ]
    {M : E → Matrix κ ι 𝕜} {s : Set E} {x : E}
    (hM : ∀ i j, DifferentiableWithinAt 𝕜 (fun y ↦ M y i j) s x) :
    DifferentiableWithinAt 𝕜 (fun y ↦ (M y).mulVecCLM) s x := by
  classical
  cases nonempty_fintype κ
  have hEq : (fun y ↦ (M y).mulVecCLM) = fun y ↦ ∑ i : κ, ∑ j : ι, M y i j •
      (ContinuousLinearMap.single 𝕜 (fun _ : κ ↦ 𝕜) i ∘L
        ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) j) :=
    funext fun y ↦ mulVecCLM_eq_sum (M y)
  rw [hEq]
  exact DifferentiableWithinAt.fun_sum fun i _ ↦ DifferentiableWithinAt.fun_sum fun j _ ↦
    (hM i j).smul_const _

/-- If every entry of `M : E → Matrix κ ι 𝕜` is differentiable at `x`, then the induced operator
family `y ↦ (M y).mulVecCLM` is differentiable at `x`. -/
theorem differentiableAt_mulVecCLM {κ : Type*} [Finite κ]
    {M : E → Matrix κ ι 𝕜} {x : E}
    (hM : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ M y i j) x) :
    DifferentiableAt 𝕜 (fun y ↦ (M y).mulVecCLM) x :=
  differentiableWithinAt_univ.mp <|
    differentiableWithinAt_mulVecCLM fun i j ↦ (hM i j).differentiableWithinAt

/-- If every entry of `M : E → Matrix κ ι 𝕜` and every component of `v : E → ι → 𝕜` is
differentiable within `s` at `x`, then `y ↦ M y *ᵥ v y` is differentiable within `s` at `x`. -/
theorem differentiableWithinAt_mulVec {κ : Type*} [Finite κ]
    {M : E → Matrix κ ι 𝕜} {v : E → ι → 𝕜} {s : Set E} {x : E}
    (hM : ∀ i j, DifferentiableWithinAt 𝕜 (fun y ↦ M y i j) s x)
    (hv : DifferentiableWithinAt 𝕜 v s x) :
    DifferentiableWithinAt 𝕜 (fun y ↦ M y *ᵥ v y) s x := by
  cases nonempty_fintype κ
  simpa only [mulVecCLM_apply] using (differentiableWithinAt_mulVecCLM hM).clm_apply hv

/-- If every entry of `M : E → Matrix κ ι 𝕜` and every component of `v : E → ι → 𝕜` is
differentiable at `x`, then `y ↦ M y *ᵥ v y` is differentiable at `x`. -/
theorem differentiableAt_mulVec {κ : Type*} [Finite κ]
    {M : E → Matrix κ ι 𝕜} {v : E → ι → 𝕜} {x : E}
    (hM : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ M y i j) x) (hv : DifferentiableAt 𝕜 v x) :
    DifferentiableAt 𝕜 (fun y ↦ M y *ᵥ v y) x :=
  differentiableWithinAt_univ.mp <|
    differentiableWithinAt_mulVec (fun i j ↦ (hM i j).differentiableWithinAt)
      hv.differentiableWithinAt

/-- **Directional product rule for `mulVec`.** If every entry of `M : E → Matrix κ ι 𝕜` and the
vector field `v` are differentiable at `x`, then the derivative of `y ↦ M y *ᵥ v y` in the
direction `d` is the matrix of directional entry derivatives applied to `v x`, plus `M x` applied
to the directional derivative of `v`. -/
theorem fderiv_mulVec_apply {κ : Type*} [Finite κ]
    {M : E → Matrix κ ι 𝕜} {v : E → ι → 𝕜} {x : E}
    (hM : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ M y i j) x) (hv : DifferentiableAt 𝕜 v x)
    (d : E) :
    fderiv 𝕜 (fun y ↦ M y *ᵥ v y) x d =
      of (fun i j ↦ fderiv 𝕜 (fun y ↦ M y i j) x d) *ᵥ v x + M x *ᵥ fderiv 𝕜 v x d := by
  cases nonempty_fintype κ
  have hline : HasLineDerivAt 𝕜 (fun y ↦ M y *ᵥ v y)
      (of (fun i j ↦ fderiv 𝕜 (fun y ↦ M y i j) x d) *ᵥ v x + M x *ᵥ fderiv 𝕜 v x d) x d := by
    have hMd (i : κ) (j : ι) := (hM i j).hasFDerivAt.hasLineDerivAt d
    have hvd := hv.hasFDerivAt.hasLineDerivAt d
    unfold HasLineDerivAt at hMd hvd ⊢
    simpa only [zero_smul, add_zero] using hasDerivAt_mulVec_of_entries
      (A' := of fun i j ↦ fderiv 𝕜 (fun y ↦ M y i j) x d) hMd hvd
  exact ((differentiableAt_mulVec hM hv).hasFDerivAt.hasLineDerivAt d).unique hline

open scoped Topology in
/-- If the coordinate `l` of `S *ᵥ (φ k s)ₖ` is constant for `s` near `t`, the same coordinate of
`S *ᵥ (∂ᵥ φ k (t))ₖ` is `0`. The functions `φ k` may be defined on any topological vector space. -/
theorem mulVec_fderiv_apply_eq_zero {κ F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousSMul 𝕜 F] {S : Matrix κ ι 𝕜} {φ : ι → F → 𝕜} {t : F} {l : κ}
    {a : 𝕜} (hφ : ∀ k, DifferentiableAt 𝕜 (φ k) t) (h : ∀ᶠ s in 𝓝 t, (S *ᵥ (φ · s)) l = a)
    (v : F) : (S *ᵥ fun k ↦ fderiv 𝕜 (φ k) t v) l = 0 := by
  have h₁ : HasFDerivAt (fun s ↦ (S *ᵥ (φ · s)) l) (∑ k, S l k • fderiv 𝕜 (φ k) t) t := by
    simp only [mulVec_apply_eq_sum]
    exact HasFDerivAt.fun_sum fun k _ ↦ (hφ k).hasFDerivAt.fun_const_smul (S l k)
  simpa [mulVec_apply_eq_sum] using
    DFunLike.congr_fun (h₁.eq_zero_of_eventually_const (c := a) h) v

/-- **Directional derivative of a symmetric quadratic form.** If every entry of
`M : E → Matrix ι ι 𝕜` and the vector field `u` are differentiable at `x` and `M x` is symmetric,
the derivative of `y ↦ ⟪u y, M y u y⟫` in the direction `d` is `⟪u, (∂_d M) u⟫ + 2⟪u, M ∂_d u⟫`. -/
theorem IsSymm.fderiv_dotProduct_mulVec_self_apply {M : E → Matrix ι ι 𝕜} {u : E → ι → 𝕜}
    {x : E} (hS : (M x).IsSymm) (hM : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ M y i j) x)
    (hu : DifferentiableAt 𝕜 u x) (d : E) :
    fderiv 𝕜 (fun y ↦ u y ⬝ᵥ (M y *ᵥ u y)) x d =
      u x ⬝ᵥ (of (fun i j ↦ fderiv 𝕜 (fun y ↦ M y i j) x d) *ᵥ u x) +
        2 * (u x ⬝ᵥ (M x *ᵥ fderiv 𝕜 u x d)) := by
  have hline : HasLineDerivAt 𝕜 (fun y ↦ u y ⬝ᵥ (M y *ᵥ u y))
      (u x ⬝ᵥ (of (fun i j ↦ fderiv 𝕜 (fun y ↦ M y i j) x d) *ᵥ u x) +
        2 * (u x ⬝ᵥ (M x *ᵥ fderiv 𝕜 u x d))) x d := by
    have hMd (i j : ι) := (hM i j).hasFDerivAt.hasLineDerivAt d
    have hud := hu.hasFDerivAt.hasLineDerivAt d
    unfold HasLineDerivAt at hMd hud ⊢
    have hS' : (M (x + (0 : 𝕜) • d)).IsSymm := by rwa [zero_smul, add_zero]
    simpa only [zero_smul, add_zero] using IsSymm.hasDerivAt_dotProduct_mulVec_self_of_entries
      (M := fun s ↦ M (x + s • d)) (M' := of fun i j ↦ fderiv 𝕜 (fun y ↦ M y i j) x d)
      (u := fun s ↦ u (x + s • d)) hS' hMd hud
  have hf : DifferentiableAt 𝕜 (fun y ↦ u y ⬝ᵥ (M y *ᵥ u y)) x := by
    have hMu : DifferentiableAt 𝕜 (fun y ↦ M y *ᵥ u y) x := differentiableAt_mulVec hM hu
    simp only [dotProduct]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_pi.1 hu i).mul (differentiableAt_pi.1 hMu i)
  exact (hf.hasFDerivAt.hasLineDerivAt d).unique hline

/-- The componentwise divergence product rule for a matrix field times a vector field. -/
theorem sum_fderiv_mulVec_eq_trace_add
    (A : E → Matrix ι ι 𝕜) (v : E → ι → 𝕜) (e : ι → E) (x : E)
    (hA : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ A y i j) x)
    (hv : ∀ j, DifferentiableAt 𝕜 (fun y ↦ v y j) x) :
    ∑ i, fderiv 𝕜 (fun y ↦ (A y *ᵥ v y) i) x (e i) =
      (A x * Matrix.of (fun j i ↦ fderiv 𝕜 (fun y ↦ v y j) x (e i))).trace +
        ∑ j, v x j * (∑ i, fderiv 𝕜 (fun y ↦ A y i j) x (e i)) := by
  have hv' : DifferentiableAt 𝕜 v x := differentiableAt_pi.2 hv
  have hdc (i : ι) : fderiv 𝕜 (fun y ↦ (A y *ᵥ v y) i) x (e i) =
      ∑ j, (A x i j * fderiv 𝕜 (fun y ↦ v y j) x (e i) +
        v x j * fderiv 𝕜 (fun y ↦ A y i j) x (e i)) := by
    simp only [fderiv_apply (differentiableAt_mulVec hA hv'), fderiv_apply hv',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rw [fderiv_mulVec_apply hA hv', Pi.add_apply, mulVec_apply_eq_sum, mulVec_apply_eq_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [of_apply]; ring
  simp_rw [hdc, Finset.sum_add_distrib]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- If every column of a matrix field has zero directional divergence, the divergence of its
flux is the trace contraction with the directional Jacobian of the vector field. -/
theorem sum_fderiv_mulVec_eq_trace_of_sum_fderiv_eq_zero
    (A : E → Matrix ι ι 𝕜) (v : E → ι → 𝕜) (e : ι → E) (x : E)
    (hA : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ A y i j) x)
    (hv : ∀ j, DifferentiableAt 𝕜 (fun y ↦ v y j) x)
    (hdiv : ∀ j, ∑ i, fderiv 𝕜 (fun y ↦ A y i j) x (e i) = 0) :
    ∑ i, fderiv 𝕜 (fun y ↦ (A y *ᵥ v y) i) x (e i) =
      (A x * Matrix.of (fun j i ↦ fderiv 𝕜 (fun y ↦ v y j) x (e i))).trace := by
  rw [sum_fderiv_mulVec_eq_trace_add A v e x hA hv]
  simp only [hdiv, mul_zero, Finset.sum_const_zero, add_zero]

/-- If every entry of `M : E → Matrix κ ι 𝕜` is differentiable on `s`, then the induced operator
family `y ↦ (M y).mulVecCLM` is differentiable on `s`. -/
theorem differentiableOn_mulVecCLM {κ : Type*} [Finite κ]
    {M : E → Matrix κ ι 𝕜} {s : Set E}
    (hM : ∀ i j, DifferentiableOn 𝕜 (fun y ↦ M y i j) s) :
    DifferentiableOn 𝕜 (fun y ↦ (M y).mulVecCLM) s :=
  fun x hx ↦ differentiableWithinAt_mulVecCLM fun i j ↦ hM i j x hx

/-- If every entry of `M : E → Matrix κ ι 𝕜` is differentiable everywhere, then the induced
operator family `y ↦ (M y).mulVecCLM` is differentiable everywhere. -/
theorem differentiable_mulVecCLM {κ : Type*} [Finite κ]
    {M : E → Matrix κ ι 𝕜}
    (hM : ∀ i j, Differentiable 𝕜 (fun y ↦ M y i j)) :
    Differentiable 𝕜 (fun y ↦ (M y).mulVecCLM) :=
  fun x ↦ differentiableAt_mulVecCLM fun i j ↦ hM i j x

end Matrix

namespace Matrix

variable {ι κ E F 𝕜 : Type*} [Finite κ] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If a matrix-valued function `M` of two variables is differentiable in `(x, y)` at `(x₀, y₀)`,
each of its entries is differentiable in `x` at `x₀` with `y = y₀` fixed. -/
theorem differentiableAt_entry_fst {M : E → F → Matrix ι κ 𝕜} {x₀ : E} {y₀ : F}
    (hM : DifferentiableAt 𝕜 (fun p : E × F ↦ of.symm (M p.1 p.2)) (x₀, y₀)) (i : ι) (j : κ) :
    DifferentiableAt 𝕜 (fun x ↦ M x y₀ i j) x₀ := by
  cases nonempty_fintype κ
  have hg : DifferentiableAt 𝕜 (fun x : E ↦ (x, y₀)) x₀ := by fun_prop
  exact (differentiableAt_pi.1 (differentiableAt_pi.1 hM i) j).comp x₀ hg

/-- If a matrix-valued function `M` of two variables is differentiable in `(x, y)` at `(x₀, y₀)`,
each of its entries is differentiable in `y` at `y₀` with `x = x₀` fixed. -/
theorem differentiableAt_entry_snd {M : E → F → Matrix ι κ 𝕜} {x₀ : E} {y₀ : F}
    (hM : DifferentiableAt 𝕜 (fun p : E × F ↦ of.symm (M p.1 p.2)) (x₀, y₀)) (i : ι) (j : κ) :
    DifferentiableAt 𝕜 (fun y ↦ M x₀ y i j) y₀ := by
  cases nonempty_fintype κ
  have hg : DifferentiableAt 𝕜 (fun y : F ↦ (x₀, y)) y₀ := by fun_prop
  exact (differentiableAt_pi.1 (differentiableAt_pi.1 hM i) j).comp y₀ hg

end Matrix

namespace Matrix

variable {n E 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The entrywise derivative of a family of Hermitian matrices is Hermitian in every direction. -/
theorem isHermitian_fderiv_apply {M : E → Matrix n n 𝕜} (hM : ∀ x, (M x).IsHermitian)
    (x₀ v : E) :
    (of fun a b ↦ fderiv ℝ (fun x ↦ M x a b) x₀ v).IsHermitian := by
  refine IsHermitian.ext fun a b ↦ ?_
  have h : (fun x ↦ M x a b) = (RCLike.conjCLE (K := 𝕜)) ∘ fun x ↦ M x b a :=
    funext fun x ↦ by
      rw [Function.comp_apply, RCLike.conjCLE_apply, ← RCLike.star_def, (hM x).apply]
  rw [of_apply, of_apply, h, ContinuousLinearEquiv.comp_fderiv]
  simp [RCLike.star_def]

section SelfAdjointPart

open scoped Matrix.Norms.Elementwise ContDiff

/-- The `(a, b)` entry of the self-adjoint part `(X + Xᴴ) / 2` of a matrix `X`, as a continuous
real-linear functional. -/
private noncomputable def selfAdjointPartEntry (a b : n) : Matrix n n 𝕜 →L[ℝ] 𝕜 :=
  ContinuousLinearMap.proj b ∘L ContinuousLinearMap.proj a ∘L
    (selfAdjoint.submodule ℝ (Matrix n n 𝕜)).subtypeL ∘L selfAdjointPartL ℝ (Matrix n n 𝕜)

private theorem coe_selfAdjointPartEntry (a b : n) :
    ⇑(selfAdjointPartEntry (𝕜 := 𝕜) a b) =
      fun X : Matrix n n 𝕜 ↦ (selfAdjointPart ℝ X : Matrix n n 𝕜) a b :=
  rfl

/-- Each entry of the self-adjoint part `(X + Xᴴ) / 2` is a smooth function of `X`, for the
elementwise norm on matrices. -/
theorem contDiff_selfAdjointPart_apply [Fintype n] {k : ℕ∞ω} (a b : n) :
    ContDiff ℝ k (fun X : Matrix n n 𝕜 ↦ (selfAdjointPart ℝ X : Matrix n n 𝕜) a b) := by
  rw [← coe_selfAdjointPartEntry]
  exact (selfAdjointPartEntry (𝕜 := 𝕜) a b).contDiff

/-- Each entry of the self-adjoint part `(X + Xᴴ) / 2` is real-linear in `X`, so it is its own
derivative, for the elementwise norm on matrices. -/
theorem fderiv_selfAdjointPart_apply (a b : n) (X V : Matrix n n 𝕜) :
    fderiv ℝ (fun Y : Matrix n n 𝕜 ↦ (selfAdjointPart ℝ Y : Matrix n n 𝕜) a b) X V =
      (selfAdjointPart ℝ V : Matrix n n 𝕜) a b := by
  rw [← coe_selfAdjointPartEntry, ContinuousLinearMap.fderiv, coe_selfAdjointPartEntry]

end SelfAdjointPart

/-- The `(a, b)` entry of a Hermitian matrix is real-linear in the matrix, so it is its own
derivative on the real vector space of Hermitian matrices, with the entrywise topology. -/
theorem hasFDerivAt_selfAdjoint_apply [Finite n] (a b : n)
    (A : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    HasFDerivAt (fun B : selfAdjoint.submodule ℝ (Matrix n n 𝕜) ↦ (B : Matrix n n 𝕜) a b)
      (LinearMap.toContinuousLinearMap
        (entryLinearMap ℝ 𝕜 a b ∘ₗ (selfAdjoint.submodule ℝ (Matrix n n 𝕜)).subtype)) A :=
  (LinearMap.toContinuousLinearMap
    (entryLinearMap ℝ 𝕜 a b ∘ₗ (selfAdjoint.submodule ℝ (Matrix n n 𝕜)).subtype)).hasFDerivAt

/-- The matrix of entrywise derivatives at `A` in the direction `H` of a Hermitian matrix is `H`,
on the real vector space of Hermitian matrices with the entrywise topology. -/
theorem of_fderiv_selfAdjoint_apply_eq [Finite n] (A H : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    (of fun a b ↦ fderiv ℝ (fun B : selfAdjoint.submodule ℝ (Matrix n n 𝕜) ↦
      (B : Matrix n n 𝕜) a b) A H) = H :=
  ext fun a b ↦ by
    simp only [of_apply, (hasFDerivAt_selfAdjoint_apply a b A).fderiv,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Submodule.coe_subtype,
      Function.comp_apply, entryLinearMap_apply]

end Matrix

section

variable {𝕜 E α m n : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An entry of a matrix-valued map differentiable at `x` is differentiable at `x`. -/
theorem DifferentiableAt.matrix_elem [NormedAddCommGroup α] [NormedSpace 𝕜 α]
    {M : E → Matrix m n α} {x : E} (hM : DifferentiableAt 𝕜 M x) (i : m) (j : n) :
    DifferentiableAt 𝕜 (fun y ↦ M y i j) x := by
  simpa [Function.comp_def] using
    (Matrix.entryContinuousLinearMap 𝕜 α i j).differentiableAt.comp x hM

/-- An entry of a differentiable matrix-valued map is differentiable. -/
theorem Differentiable.matrix_elem [NormedAddCommGroup α] [NormedSpace 𝕜 α]
    {M : E → Matrix m n α} (hM : Differentiable 𝕜 M) (i : m) (j : n) :
    Differentiable 𝕜 fun x ↦ M x i j :=
  fun x ↦ (hM x).matrix_elem i j

/-- The trace of a square-matrix-valued map differentiable at `x` is differentiable at `x`. -/
@[fun_prop]
theorem DifferentiableAt.matrix_trace [NormedAddCommGroup α] [NormedSpace 𝕜 α] [Fintype n]
    {M : E → Matrix n n α} {x : E} (hM : DifferentiableAt 𝕜 M x) :
    DifferentiableAt 𝕜 (fun y ↦ (M y).trace) x := by
  simp_rw [Matrix.trace, Matrix.diag_apply]
  exact DifferentiableAt.fun_sum fun i _ ↦ hM.matrix_elem i i

/-- The trace of a differentiable square-matrix-valued map is differentiable. -/
@[fun_prop]
theorem Differentiable.matrix_trace [NormedAddCommGroup α] [NormedSpace 𝕜 α] [Fintype n]
    {M : E → Matrix n n α} (hM : Differentiable 𝕜 M) :
    Differentiable 𝕜 fun x ↦ (M x).trace :=
  fun x ↦ (hM x).matrix_trace

/-- The determinant of a square-matrix-valued map differentiable at `x` is differentiable
at `x`. -/
@[fun_prop]
theorem DifferentiableAt.matrix_det [NormedCommRing α] [NormedAlgebra 𝕜 α] [Fintype n]
    [DecidableEq n] {M : E → Matrix n n α} {x : E} (hM : DifferentiableAt 𝕜 M x) :
    DifferentiableAt 𝕜 (fun y ↦ (M y).det) x := by
  simp_rw [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  have hp : DifferentiableAt 𝕜 (fun y ↦ ∏ i, M y (σ i) i) x :=
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i y ↦ M y (σ i) i) fun i _ ↦
      (hM.matrix_elem (σ i) i).hasFDerivAt).differentiableAt
  exact hp.const_mul ((Equiv.Perm.sign σ : ℤ) : α)

/-- The determinant of a differentiable square-matrix-valued map is differentiable. -/
@[fun_prop]
theorem Differentiable.matrix_det [NormedCommRing α] [NormedAlgebra 𝕜 α] [Fintype n]
    [DecidableEq n] {M : E → Matrix n n α} (hM : Differentiable 𝕜 M) :
    Differentiable 𝕜 fun x ↦ (M x).det :=
  fun x ↦ (hM x).matrix_det

end

open Matrix Topology in
/-- If `g = M *ᵥ f + b` near `x` for a constant matrix `M` and a constant vector `b`, and `f` has
derivative `f'` at `x`, then `g` has derivative `M f'` at `x`. -/
theorem HasFDerivAt.of_eventuallyEq_mulVec_add {ι κ E 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E]
    {f : E → ι → 𝕜} {g : E → κ → 𝕜} {f' : E →L[𝕜] ι → 𝕜} {M : Matrix κ ι 𝕜} {b : κ → 𝕜}
    {x : E} (hf : HasFDerivAt f f' x) (h : ∀ᶠ y in 𝓝 x, g y = M *ᵥ f y + b) :
    HasFDerivAt g ((Matrix.toLin' M).toContinuousLinearMap.comp f') x := by
  have := Fintype.ofFinite κ
  refine (((Matrix.toLin' M).toContinuousLinearMap.hasFDerivAt.comp x hf).add_const
    b).congr_of_eventuallyEq ?_
  filter_upwards [h] with y hy
  simp [hy]

namespace TauCeti

open Set Function Matrix

section DifferentiableToLin

variable {ι κ E 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A family of finite matrices induces a continuous-linear-map family differentiable within `s` at
`x` if and only if each matrix entry is differentiable within `s` at `x`. -/
theorem differentiableWithinAt_toContinuousLinearMap_toLin'
    {M : E → Matrix κ ι 𝕜} {s : Set E} {x : E} :
    DifferentiableWithinAt 𝕜 (fun y ↦ (Matrix.toLin' (M y)).toContinuousLinearMap) s x ↔
      ∀ i j, DifferentiableWithinAt 𝕜 (fun y ↦ M y i j) s x := by
  have := Fintype.ofFinite κ
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hv := (differentiableWithinAt_clm_apply.mp h) (Pi.single j 1)
    simpa [Matrix.mulVec_single] using differentiableWithinAt_pi.mp hv i
  · refine differentiableWithinAt_clm_apply.mpr fun v ↦
      differentiableWithinAt_pi.mpr fun i ↦ ?_
    simp only [LinearMap.coe_toContinuousLinearMap']
    exact DifferentiableWithinAt.fun_sum fun j _ ↦ (h i j).mul_const (v j)

/-- A family of finite matrices induces a continuous-linear-map family differentiable at `x` if and
only if each matrix entry is differentiable at `x`. -/
theorem differentiableAt_toContinuousLinearMap_toLin'
    {M : E → Matrix κ ι 𝕜} {x : E} :
    DifferentiableAt 𝕜 (fun y ↦ (Matrix.toLin' (M y)).toContinuousLinearMap) x ↔
      ∀ i j, DifferentiableAt 𝕜 (fun y ↦ M y i j) x := by
  simp_rw [← differentiableWithinAt_univ]
  exact differentiableWithinAt_toContinuousLinearMap_toLin'

/-- A family of finite matrices induces a continuous-linear-map family differentiable on `s` if and
only if each matrix entry is differentiable on `s`. -/
theorem differentiableOn_toContinuousLinearMap_toLin'
    {M : E → Matrix κ ι 𝕜} {s : Set E} :
    DifferentiableOn 𝕜 (fun y ↦ (Matrix.toLin' (M y)).toContinuousLinearMap) s ↔
      ∀ i j, DifferentiableOn 𝕜 (fun y ↦ M y i j) s := by
  refine ⟨fun h i j x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · exact (differentiableWithinAt_toContinuousLinearMap_toLin'.mp (h x hx)) i j
  · exact differentiableWithinAt_toContinuousLinearMap_toLin'.mpr fun i j ↦ h i j x hx

/-- A family of finite matrices induces a differentiable continuous-linear-map family if and only
if each matrix entry is differentiable. -/
theorem differentiable_toContinuousLinearMap_toLin'
    {M : E → Matrix κ ι 𝕜} :
    Differentiable 𝕜 (fun y ↦ (Matrix.toLin' (M y)).toContinuousLinearMap) ↔
      ∀ i j, Differentiable 𝕜 (fun y ↦ M y i j) := by
  simp_rw [← differentiableOn_univ]
  exact differentiableOn_toContinuousLinearMap_toLin'

end DifferentiableToLin

variable {ι : Type*} [Fintype ι] {D : Set (ι → ℝ)} {A A' : (ι → ℝ) → ι → ℝ}

/-- **Derivatives related by integer matrices force an integral affine relation.** Let `A` and `A'`
be `C¹` maps on an open preconnected set `D`, with the derivative of `A` injective on `D`. If at
each point `c ∈ D` the derivative of `A'` is `M_c` times that of `A` for some integer matrix `M_c`,
then `M_c` does not depend on `c`, and `A' = M A + b` on `D` for some constant `b`. -/
theorem exists_eq_mulVec_add_of_forall_exists_fderiv_eq (hDo : IsOpen D) (hD : IsPreconnected D)
    (hA : ContDiffOn ℝ 1 A D) (hA' : ContDiffOn ℝ 1 A' D)
    (hinj : ∀ c ∈ D, Injective (fderiv ℝ A c))
    (hpt : ∀ c ∈ D, ∃ M : Matrix ι ι ℤ, ∀ w, fderiv ℝ A' c w = M.map (↑) *ᵥ fderiv ℝ A c w) :
    ∃ (M : Matrix ι ι ℤ) (b : ι → ℝ), ∀ c ∈ D, A' c = M.map (↑) *ᵥ A c + b := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · exact ⟨1, 0, by simp⟩
  choose! M hM using hpt
  -- The matrix `M c` is the value at `c` of the map `R c = DA'(c) DA(c)⁻¹`, continuous on `D`.
  set R : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    fun c ↦ fderiv ℝ A' c * Ring.inverse (fderiv ℝ A c)
  have hsurj {c} (hc : c ∈ D) : Surjective (fderiv ℝ A c) :=
    LinearMap.injective_iff_surjective (f := (fderiv ℝ A c : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))).1
      (hinj c hc)
  have hunit {c} (hc : c ∈ D) : IsUnit (fderiv ℝ A c) :=
    ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj c hc, hsurj hc⟩
  have hR : ContinuousOn R D := fun c hc ↦ by
    have hinv := NormedRing.inverse_continuousAt (hunit hc).unit
    rw [IsUnit.unit_spec] at hinv
    exact ((hA'.continuousOn_fderiv_of_isOpen hDo le_rfl) c hc).mul
      (hinv.comp_continuousWithinAt ((hA.continuousOn_fderiv_of_isOpen hDo le_rfl) c hc))
  have hRM {c} (hc : c ∈ D) (w : ι → ℝ) : R c w = (M c).map (↑) *ᵥ w := by
    obtain ⟨u, rfl⟩ := hsurj hc w
    rw [← hM c hc, ← mul_apply_eq_comp, mul_assoc,
      Ring.inverse_mul_cancel _ (hunit hc), mul_one]
  -- The entries of `M c` are continuous and integral, hence constant on `D`.
  have hconst {c} (hc : c ∈ D) : M c = M c₀ := by
    refine Matrix.ext fun i k ↦ hD.constant (f := fun c ↦ M c i k) ?_ hc hc₀
    have hentry : EqOn (fun c ↦ (M c i k : ℝ)) (fun c ↦ R c (Pi.single k 1) i)
        D := fun c hc ↦ by simp [hRM hc, mulVec_single]
    refine Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 ?_
    exact ((continuous_apply i).comp_continuousOn (hR.clm_apply continuousOn_const)).congr hentry
  -- So `A' - M A` has zero derivative on `D`.
  set N : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' ((M c₀).map (↑)))
  have hN (w : ι → ℝ) : N w = (M c₀).map (↑) *ᵥ w := Matrix.mulVecLin_apply _ _
  have hdA {c} (hc : c ∈ D) : DifferentiableAt ℝ A c :=
    (hA.differentiableOn one_ne_zero c hc).differentiableAt (hDo.mem_nhds hc)
  have hdA' {c} (hc : c ∈ D) : DifferentiableAt ℝ A' c :=
    (hA'.differentiableOn one_ne_zero c hc).differentiableAt (hDo.mem_nhds hc)
  have hg : EqOn (fderiv ℝ fun c ↦ A' c - N (A c)) 0 D := fun c hc ↦ by
    have h : HasFDerivAt (fun c ↦ A' c - N (A c)) (fderiv ℝ A' c - N.comp (fderiv ℝ A c)) c :=
      (hdA' hc).hasFDerivAt.sub (N.hasFDerivAt.comp c (hdA hc).hasFDerivAt)
    rw [h.fderiv]
    ext1 w
    simp [hN, hM c hc, hconst hc]
  have hgd : DifferentiableOn ℝ (fun c ↦ A' c - N (A c)) D := fun c hc ↦
    ((hdA' hc).sub (N.differentiableAt.comp c (hdA hc))).differentiableWithinAt
  refine ⟨M c₀, A' c₀ - N (A c₀), fun c hc ↦ ?_⟩
  rw [← hN, ← hDo.is_const_of_fderiv_eq_zero hD hgd hg hc hc₀]
  abel

end TauCeti

/-- For a matrix-valued family differentiable at `s`, the entries of its Fréchet derivative
applied to `v` are the corresponding entrywise derivatives applied to `v`. -/
theorem DifferentiableAt.matrixOf_fderiv_apply {𝕜 E R : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [AddCommGroup R] [Module 𝕜 R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul 𝕜 R]
    [T2Space R]
    {ι κ : Type*} {P : E → Matrix ι κ R} {s : E} (hP : DifferentiableAt 𝕜 P s) (v : E) :
    (Matrix.of fun i j ↦ fderiv 𝕜 (fun t ↦ P t i j) s v) = fderiv 𝕜 P s v := by
  ext i j
  let L := Matrix.entryContinuousLinearMap 𝕜 R i j
  simpa [L, Function.comp_def] using
    congrArg (fun T : E →L[𝕜] R ↦ T v) (L.fderiv_comp_left hP)

/-- The product of two differentiable rectangular matrix families is differentiable. -/
@[fun_prop]
theorem DifferentiableAt.matrix_mul {𝕜 R E : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing R] [NormedAlgebra 𝕜 R] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {a b c : Type*} [Fintype b] {f : E → Matrix a b R} {g : E → Matrix b c R} {x : E}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    DifferentiableAt 𝕜 (fun y ↦ f y * g y) x := by
  -- `Matrix m n R` is definitionally `m → n → R` with the product topology.
  have hcomp (i : a) (j : c) : DifferentiableAt 𝕜 (fun y ↦ (f y * g y) i j) x := by
    simp only [Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_mul ?_ ?_
    · exact (((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : b ↦ R) k).comp
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : a ↦ b → R) i)).differentiableAt).comp
        x hf
    · exact (((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : c ↦ R) j).comp
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : b ↦ c → R) k)).differentiableAt).comp
        x hg
  let L : E →L[𝕜] Matrix a c R :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      fderiv 𝕜 (fun y ↦ (f y * g y) i j) x
  refine ⟨L, hasFDerivAt_iff_isLittleOTVS.mpr ?_⟩
  refine (Asymptotics.isLittleOTVS_pi (𝕜 := 𝕜)).mpr fun i ↦
    (Asymptotics.isLittleOTVS_pi (𝕜 := 𝕜)).mpr fun j ↦ ?_
  exact hasFDerivAt_iff_isLittleOTVS.mp (hcomp i j).hasFDerivAt

/-- Each entry of a matrix product is differentiable on the common domain. -/
theorem TauCeti.differentiableOn_matrix_mul_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E R : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing R] [NormedAlgebra 𝕜 R]
    {s : Set E} {I J K : Type*} [Fintype J]
    {M : E → Matrix I J R} {N : E → Matrix J K R}
    (hM : ∀ i j, DifferentiableOn 𝕜 (fun z ↦ M z i j) s)
    (hN : ∀ j k, DifferentiableOn 𝕜 (fun z ↦ N z j k) s) (i : I) (k : K) :
    DifferentiableOn 𝕜 (fun z ↦ (M z * N z) i k) s := by
  simp_rw [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun j _ ↦ (hM i j).mul (hN j k)

/-- The determinant of a square matrix family with differentiable entries is differentiable on the
common domain. -/
theorem TauCeti.differentiableOn_matrix_det {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E R : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    {s : Set E} {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι R}
    (hM : ∀ i j, DifferentiableOn 𝕜 (fun z ↦ M z i j) s) :
    DifferentiableOn 𝕜 (fun z ↦ (M z).det) s := by
  simp_rw [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ ↦ DifferentiableOn.const_mul (fun x hx ↦
    (HasFDerivWithinAt.finsetProd (u := Finset.univ) (g := fun i z ↦ M z (σ i) i) fun i _ ↦
      (hM (σ i) i x hx).hasFDerivWithinAt).differentiableWithinAt) _

/-- Each entry of the adjugate of a square matrix family with differentiable entries is
differentiable on the common domain. -/
theorem TauCeti.differentiableOn_matrix_adjugate_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E R : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    {s : Set E} {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι R}
    (hM : ∀ i j, DifferentiableOn 𝕜 (fun z ↦ M z i j) s) (i j : ι) :
    DifferentiableOn 𝕜 (fun z ↦ (M z).adjugate i j) s := by
  simp_rw [Matrix.adjugate_apply]
  refine differentiableOn_matrix_det fun k l ↦ ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact hM k l

/-- Precomposing matrix entries with nonzero scaling preserves differentiability off zero. -/
theorem TauCeti.differentiableOn_matrix_apply_const_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {R : Type*} [NormedAddCommGroup R] [NormedSpace 𝕜 R] {I J : Type*} {M : 𝕜 → Matrix I J R}
    (q : 𝕜ˣ) (hM : ∀ i j, DifferentiableOn 𝕜 (fun z ↦ M z i j) {0}ᶜ) (i : I) (j : J) :
    DifferentiableOn 𝕜 (fun z ↦ M ((q : 𝕜) * z) i j) {0}ᶜ :=
  (hM i j).comp (differentiableOn_id.const_mul _) (fun _ hz ↦ mul_ne_zero (Units.ne_zero q) hz)
