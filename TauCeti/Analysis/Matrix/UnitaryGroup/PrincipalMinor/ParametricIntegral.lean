/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Accretive
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Matrix.PrincipalMinorProd

/-!
# Integrals of products of principal minors over unitary matrices

Let `m_w` be the product of principal minors of weight `w` (`Matrix.principalMinorProd`). If `A` is
strictly accretive, so is `uᴴ A u` for every unitary `u`, and `m_w(uᴴ A u)` does not vanish. The
integrals `∫ u, φ u / m_w(uᴴ A u) ∂ν` over the unitary group, for a measure `ν` and an
integrable function `φ`, are therefore complex analytic functions of `A`. More generally, the
integrand may contain factors `m_w(A u)` and `m_w(uᴴ B)` with `A` and `B` invertible, and `u` may
run over a continuous family of unitary matrices, for instance over a closed subgroup of `U(n)`.

## Main results

* `Matrix.analyticAt_inv_principalMinorProd` and `Matrix.analyticAt_inv_principalMinorProd_mul_mul`:
  if the entries of `f` are complex analytic at `x` and `f x` is strictly accretive, then
  `y ↦ m_w(f y)⁻¹` is complex analytic at `x`; likewise for a product `f = V Z U` of matrices with
  analytic entries.
* `Matrix.analyticAt_integral_principalMinorProd_mul_mul_inv`: let `φ` be integrable and `u_a` a
  continuous family of unitary matrices. If the entries of `A`, `B` and `Z` are complex analytic at
  `x`, with `A x` and `B x` invertible and `Z x` strictly accretive, then
  `y ↦ ∫ a, φ a * (m_{w₁}(A y u_a) * m_{w₂}(u_aᴴ B y) / m_w(u_aᴴ (Z y) u_a)) ∂ν` is complex analytic
  at `x`.
* `Matrix.analyticAt_integral_mul_inv_principalMinorProd`: if `φ` is integrable, the entries of `f`
  are complex analytic at `x` and `f x` is strictly accretive, then
  `y ↦ ∫ u, φ u / m_w(uᴴ (f y) u) ∂ν` is complex analytic at `x`. This is the case of `U(n)` and
  `w₁ = w₂ = 0`.

## Provenance

Adapted from the proof of `New.analyticAt_offOrbitIntegral` in
`src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean), which treats one
integral of this kind. `Matrix.analyticAt_integral_principalMinorProd_mul_mul_inv` also covers the
integrals of `New.HCParam.analyticAt_dsCoeff` in
`src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean` of the same repository.
-/

public section

open MeasureTheory Set
open scoped Topology
-- Analyticity in a matrix needs a norm: the proofs use the largest norm of an entry.
open scoped Matrix.Norms.Elementwise

namespace Matrix

variable {n E : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If the entries of `f` are complex analytic at `x` and `f x` is strictly accretive, then
`y ↦ m_w(f y)⁻¹` is complex analytic at `x`, for every weight `w`. -/
theorem analyticAt_inv_principalMinorProd {f : E → Matrix n n ℂ} {x : E}
    (hf : ∀ a c, AnalyticAt ℂ (fun y ↦ f y a c) x) (hx : (f x).IsStrictlyAccretive) (w : n → ℤ) :
    AnalyticAt ℂ (fun y ↦ ((f y).principalMinorProd w)⁻¹) x :=
  (analyticAt_principalMinorProd hf hx.det_ne_zero w).fun_inv (hx.principalMinorProd_ne_zero w)

/-- If the entries of `V`, `Z` and `U` are complex analytic at `x` and `V x * Z x * U x` is strictly
accretive, then `y ↦ m_w(V y * Z y * U y)⁻¹` is complex analytic at `x`, for every weight `w`. The
factors may be rectangular; only their product is square. -/
theorem analyticAt_inv_principalMinorProd_mul_mul {k l : Type*} [Fintype k] [Fintype l]
    {V : E → Matrix n k ℂ} {Z : E → Matrix k l ℂ} {U : E → Matrix l n ℂ} {x : E}
    (hV : ∀ a c, AnalyticAt ℂ (fun y ↦ V y a c) x) (hZ : ∀ a c, AnalyticAt ℂ (fun y ↦ Z y a c) x)
    (hU : ∀ a c, AnalyticAt ℂ (fun y ↦ U y a c) x) (hx : (V x * Z x * U x).IsStrictlyAccretive)
    (w : n → ℤ) : AnalyticAt ℂ (fun y ↦ ((V y * Z y * U y).principalMinorProd w)⁻¹) x :=
  analyticAt_inv_principalMinorProd (f := fun y ↦ V y * Z y * U y)
    (AnalyticAt.matrix_mul_apply (AnalyticAt.matrix_mul_apply hV hZ) hU) hx w

/-- **Analytic dependence of an integral of principal minors.** Let `ν` be a measure on a
topological space `α` whose open sets are measurable, `φ` an integrable function, `u` a continuous
map to the unitary matrices and `w₁`, `w₂`, `w` weights. If the entries of `A`, `B` and `Z` are
complex analytic at `x`, the matrices `A x` and `B x` are invertible and `Z x` is strictly
accretive, then `y ↦ ∫ a, φ a * (m_{w₁}(A y u_a) * m_{w₂}(u_aᴴ B y) / m_w(u_aᴴ (Z y) u_a)) ∂ν` is
complex analytic at `x`. -/
theorem analyticAt_integral_principalMinorProd_mul_mul_inv {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (ν : Measure α) {φ : α → ℂ} (hφ : Integrable φ ν)
    {u : α → Matrix n n ℂ} (hu : Continuous u) (hu_mem : ∀ a, u a ∈ unitaryGroup n ℂ)
    (w₁ w₂ w : n → ℤ) {A B Z : E → Matrix n n ℂ} {x : E}
    (hA : ∀ a c, AnalyticAt ℂ (fun y ↦ A y a c) x) (hB : ∀ a c, AnalyticAt ℂ (fun y ↦ B y a c) x)
    (hZ : ∀ a c, AnalyticAt ℂ (fun y ↦ Z y a c) x) (hAx : (A x).det ≠ 0) (hBx : (B x).det ≠ 0)
    (hZx : (Z x).IsStrictlyAccretive) :
    AnalyticAt ℂ (fun y ↦ ∫ a, φ a * ((A y * u a).principalMinorProd w₁ *
      ((u a)ᴴ * B y).principalMinorProd w₂ *
        (((u a)ᴴ * Z y * u a).principalMinorProd w)⁻¹) ∂ν) x := by
  -- The integrand is a function of `(A y, B y, Z y)` and of the point `(u, uᴴ)` of a compact set.
  let M := Matrix n n ℂ
  let f : (M × M × M) × M × M → ℂ := fun q ↦ (q.1.1 * q.2.1).principalMinorProd w₁ *
    (q.2.2 * q.1.2.1).principalMinorProd w₂ *
      ((q.2.2 * q.1.2.2 * q.2.1).principalMinorProd w)⁻¹
  let K : Set (M × M) := (fun v : M ↦ (v, vᴴ)) '' (unitaryGroup n ℂ : Set M)
  have hK : IsCompact K := Matrix.isCompact_unitary.image
    (continuous_id.prodMk continuous_id.matrix_conjTranspose)
  have hf : ∀ v ∈ K, AnalyticAt ℂ f ((A x, B x, Z x), v) := by
    rintro _ ⟨v, hv, rfl⟩
    have hv_unit : IsUnit v := (Unitary.toUnits ⟨v, hv⟩).isUnit
    have hv_det : v.det ≠ 0 := ((isUnit_iff_isUnit_det v).1 hv_unit).ne_zero
    have hacc := hZx.conjTranspose_mul_mul_of_isUnit hv_unit
    have hentry {g : (M × M × M) × M × M → M} (hg : AnalyticAt ℂ g ((A x, B x, Z x), v, vᴴ))
        (a c : n) : AnalyticAt ℂ (fun q ↦ g q a c) ((A x, B x, Z x), v, vᴴ) := hg.matrix_apply a c
    have h₁ := hentry (analyticAt_fst.comp analyticAt_fst)
    have h₂ := hentry ((analyticAt_fst.comp analyticAt_snd).comp analyticAt_fst)
    have h₃ := hentry ((analyticAt_snd.comp analyticAt_snd).comp analyticAt_fst)
    have hv₁ := hentry (analyticAt_fst.comp analyticAt_snd)
    have hv₂ := hentry (analyticAt_snd.comp analyticAt_snd)
    refine ((analyticAt_principalMinorProd (AnalyticAt.matrix_mul_apply h₁ hv₁) ?_ w₁).mul
      (analyticAt_principalMinorProd (AnalyticAt.matrix_mul_apply hv₂ h₂) ?_ w₂)).mul
        (analyticAt_inv_principalMinorProd_mul_mul hv₂ h₃ hv₁ hacc w)
    · simpa using ⟨hAx, hv_det⟩
    · simpa using ⟨hv_det, hBx⟩
  exact (TauCeti.analyticAt_integral_smul hK (hu.prodMk hu.matrix_conjTranspose)
    (fun a ↦ mem_image_of_mem _ (hu_mem a)) hf hφ).comp (f := fun y ↦ (A y, B y, Z y))
      ((TauCeti.analyticAt_matrix_iff.2 hA).prod
        ((TauCeti.analyticAt_matrix_iff.2 hB).prod (TauCeti.analyticAt_matrix_iff.2 hZ)))

/-- **Analytic dependence on a strictly accretive matrix.** Let `ν` be a measure on `U(n)`, `φ`
integrable and `w` a weight. If the entries of `f` are complex analytic at `x` and `f x` is
strictly accretive, then `y ↦ ∫ u, φ u / m_w(uᴴ (f y) u) ∂ν` is complex analytic at `x`. -/
theorem analyticAt_integral_mul_inv_principalMinorProd
    (ν : Measure (unitaryGroup n ℂ)) {φ : unitaryGroup n ℂ → ℂ}
    (hφ : Integrable φ ν) (w : n → ℤ) {f : E → Matrix n n ℂ} {x : E}
    (hf : ∀ a c, AnalyticAt ℂ (fun y ↦ f y a c) x) (hx : (f x).IsStrictlyAccretive) :
    AnalyticAt ℂ (fun y ↦ ∫ u : unitaryGroup n ℂ,
      φ u * (((u : Matrix n n ℂ)ᴴ * f y * u).principalMinorProd w)⁻¹ ∂ν) x := by
  simpa using analyticAt_integral_principalMinorProd_mul_mul_inv ν hφ continuous_subtypeVal
    (fun u ↦ u.property) 0 0 w (A := fun _ ↦ 1) (B := fun _ ↦ 1) (fun _ _ ↦ analyticAt_const)
      (fun _ _ ↦ analyticAt_const) hf (by simp) (by simp) hx

end Matrix
