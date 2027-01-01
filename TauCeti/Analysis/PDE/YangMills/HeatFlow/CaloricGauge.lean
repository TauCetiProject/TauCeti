/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.HeatFlow.Basic
import Mathlib.Algebra.Lie.OfAssociative
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# The Yang–Mills heat flow in the local caloric gauge and in the de Turck gauge

The covariant Yang–Mills heat flow `F_{sj} = D^ℓ F_{ℓj}` is invariant under gauge transformations
depending on the heat time `s`, so `A_s` may be prescribed. This file writes the flow as an
evolution equation for the space components in two gauges.

In the **local caloric gauge** `A_s = 0`:

* the flow is `∂_sA_i = D^ℓD_ℓA_i - D^ℓ∂_iA_ℓ`, and the divergence of `A` satisfies
  `∂_s∂^ℓA_ℓ = -[A^k, D^ℓF_{ℓk}]`;
* for `B_s = 0` the linearised flow is `∂_sB_i = D^ℓ(D_ℓB_i - D_iB_ℓ) + [B^ℓ, F_{ℓi}]`, and the
  condition `B_s = 0` is preserved by `B ↦ B - D C` for a function `C` of the space variable only;
* the components of a dynamic flow satisfy `∂_sA_0 = D^ℓF_{ℓ0}` and
  `∂_sF_{0j} - D^ℓD_ℓF_{0j} = 2 ∑ ℓ, [F_{jℓ}, F_{0ℓ}]`.

In the **de Turck gauge** `A_s = ∂^ℓA_ℓ` the flow is the parabolic system
`∂_sA_j - D^ℓD_ℓA_j = [A_j, ∂^kA_k] - [A^k, ∂_jA_k]`.

## Main results

* `TauCeti.isCovariantYangMillsHeatFlow_iff_of_localCaloric`,
  `TauCeti.IsCovariantYangMillsHeatFlow.fderiv_sum_fderiv_of_localCaloric`.
* `TauCeti.isLinearizedYangMillsHeatFlow_iff_of_localCaloric`,
  `TauCeti.IsLinearizedYangMillsHeatFlow.congr_sub_of_localCaloric`.
* `TauCeti.IsDynamicYangMillsHeatFlow.fderiv_apply_of_localCaloric`,
  `TauCeti.IsDynamicYangMillsHeatFlow.fderiv_connectionCurvature_of_localCaloric`.
* `TauCeti.isCovariantYangMillsHeatFlow_iff_of_deTurck`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, (1.7)–(1.8) for the de Turck gauge and (5.21)–(5.23), (5.26)–(5.28) for
  the local caloric gauge.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Set
open scoped ContDiff Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι W E 𝔸 : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-! ### The divergence of the curvature in terms of the connection -/

section Pointwise

variable {e : ι → W} {σ : W} {A : W → W →L[ℝ] 𝔸} {z : W}

/-- The covariant divergence of the curvature in terms of the connection:
`D^ℓF_{ℓv} = D^ℓD_ℓA_v - D^ℓ∂_vA_ℓ`. -/
theorem curvatureDivergence_eq_connectionLaplacian_sub (hA : ContDiffAt ℝ 2 A z) (v : W) :
    curvatureDivergence e A z v = connectionLaplacian e A (fun y ↦ A y v) z -
      ∑ ℓ, connectionCovariantDerivative ℝ A (fun y ↦ fderiv ℝ A y v (e ℓ)) z (e ℓ) := by
  rw [curvatureDivergence_def, connectionLaplacian_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hev : (fun y ↦ connectionCurvature ℝ A y (e ℓ) v) =ᶠ[𝓝 z]
      fun y ↦ connectionCovariantDerivative ℝ A (fun x ↦ A x v) y (e ℓ) -
        fderiv ℝ A y v (e ℓ) := by
    filter_upwards [hA.eventually (by simp)] with y hy
    rw [connectionCurvature_apply_swap A y v (e ℓ), connectionCurvature_apply_eq_fderiv_sub
      (hy.differentiableAt two_ne_zero), neg_sub]
  rw [connectionCovariantDerivative_congr rfl hev, connectionCovariantDerivative_sub
    (((hA.of_le (by norm_num)).connectionCovariantDerivative_apply (m := 1)
      (hA.clm_apply contDiffAt_const) (by norm_num) _).differentiableAt one_ne_zero)
    ((((hA.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero), sub_apply]

omit [Fintype ι] in
/-- If `A_σ = 0` near a point, then `F_{σv} = ∂_σA_v` there. -/
theorem connectionCurvature_apply_of_eventually_eq_zero (hA : DifferentiableAt ℝ A z)
    (hσ : ∀ᶠ y in 𝓝 z, A y σ = 0) (v : W) :
    connectionCurvature ℝ A z σ v = fderiv ℝ A z σ v := by
  rw [connectionCurvature_apply_eq_fderiv_sub hA, connectionCovariantDerivative_congr rfl hσ,
    connectionCovariantDerivative_zero, zero_apply, sub_zero]

omit [Fintype ι] in
/-- Mixed second derivatives of a `C²` connection, with the derivatives exchanged. -/
private theorem fderiv_fderiv_apply_swap (hA : ContDiffAt ℝ 2 A z) (u v w : W) :
    fderiv ℝ (fun y ↦ fderiv ℝ A y v w) z u = fderiv ℝ (fun y ↦ fderiv ℝ A y u w) z v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ A) z :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply_const_apply₂ hd, fderiv_clm_apply_const_apply₂ hd,
    hA.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v]

/-- The derivative of the divergence `∂^ℓA_ℓ` in the direction `u` is `∂^ℓ∂_uA_ℓ`. -/
private theorem fderiv_sum_fderiv_apply (hA : ContDiffAt ℝ 2 A z) (u : W) :
    fderiv ℝ (fun y ↦ ∑ ℓ, fderiv ℝ A y (e ℓ) (e ℓ)) z u =
      ∑ ℓ, fderiv ℝ (fun y ↦ fderiv ℝ A y u (e ℓ)) z (e ℓ) := by
  have hd (ℓ : ι) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ A y (e ℓ) (e ℓ)) z :=
    (((hA.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  rw [fderiv_fun_sum fun ℓ _ ↦ hd ℓ, sum_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ fderiv_fderiv_apply_swap hA u (e ℓ) (e ℓ)

/-- The identity `F_{σv} - D^ℓF_{ℓv} = ∂_σA_v - D^ℓD_ℓA_v - [A_v, ∂^ℓA_ℓ] + [A^ℓ, ∂_vA_ℓ]` in the
gauge `A_σ = ∂^ℓA_ℓ`: the second derivatives `∂_v∂^ℓA_ℓ` cancel. -/
private theorem connectionCurvature_sub_curvatureDivergence_of_deTurck (hA : ContDiffAt ℝ 2 A z)
    (hσ : ∀ᶠ y in 𝓝 z, A y σ = ∑ ℓ, fderiv ℝ A y (e ℓ) (e ℓ)) (v : W) :
    connectionCurvature ℝ A z σ v - curvatureDivergence e A z v =
      fderiv ℝ A z σ v - connectionLaplacian e A (fun y ↦ A y v) z -
        (⁅A z v, ∑ ℓ, fderiv ℝ A z (e ℓ) (e ℓ)⁆ - ∑ ℓ, ⁅A z (e ℓ), fderiv ℝ A z v (e ℓ)⁆) := by
  rw [connectionCurvature_apply_eq_fderiv_sub (hA.differentiableAt two_ne_zero),
    connectionCovariantDerivative_congr rfl hσ, curvatureDivergence_eq_connectionLaplacian_sub hA]
  simp only [connectionCovariantDerivative_apply, Finset.sum_add_distrib,
    fderiv_sum_fderiv_apply hA]
  abel

end Pointwise

/-! ### The local caloric gauge -/

/-- **The divergence of a flow with `A_σ = 0`**: `∂_σ∂^ℓA_ℓ = -[A^k, D^ℓF_{ℓk}]`. -/
theorem IsYangMillsHeatFlowOn.fderiv_sum_fderiv {U : Set W} {σ : W} {e : ι → W}
    {A : W → W →L[ℝ] 𝔸} (h : IsYangMillsHeatFlowOn U σ e A) {z : W} (hz : z ∈ interior U)
    (hσ : ∀ y ∈ interior U, A y σ = 0) :
    fderiv ℝ (fun y ↦ ∑ ℓ, fderiv ℝ A y (e ℓ) (e ℓ)) z σ =
      -∑ k, ⁅A z (e k), curvatureDivergence e A z (e k)⁆ := by
  have hA : ContDiffAt ℝ 3 A z := (h.contDiffAt hz).of_le (by norm_cast)
  rw [fderiv_sum_fderiv_apply (hA.of_le (by norm_num)), ← sub_eq_zero, sub_neg_eq_add,
    ← Finset.sum_add_distrib, ← sum_covariantDerivative_curvatureDivergence (e := e) hA]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hev : (fun y ↦ fderiv ℝ A y σ (e k)) =ᶠ[𝓝 z] fun y ↦ curvatureDivergence e A y (e k) := by
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy
    rw [← h.connectionCurvature_eq y hy, connectionCurvature_apply_of_eventually_eq_zero
      ((h.contDiffAt hy).differentiableAt (by simp))
      (by filter_upwards [isOpen_interior.mem_nhds hy] with x hx using hσ x hx)]
  rw [hev.fderiv_eq, connectionCovariantDerivative_apply]

section Covariant

variable [FiniteDimensional ℝ E] {J I : Set ℝ} {A B B' : ℝ × E → ℝ × E →L[ℝ] 𝔸}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem eventually_of_forall_interior {p : ℝ × E → Prop}
    (h : ∀ z ∈ interior J ×ˢ univ, p z) {s : ℝ} (hs : s ∈ interior J) (x : E) :
    ∀ᶠ y in 𝓝 (s, x), p y := by
  filter_upwards [(isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩] with y hy
  exact h y hy

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_of_interior (hA : ContDiffOn ℝ ∞ A (J ×ˢ univ)) {s : ℝ}
    (hs : s ∈ interior J) (x : E) : ContDiffAt ℝ 2 A (s, x) :=
  (hA.contDiffAt (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hs) univ_mem)).of_le (by norm_cast)

/-- The covariant flow equation at the interior times, for any orthonormal basis and one space
direction at a time. -/
private theorem isCovariantYangMillsHeatFlow_iff_forall (b : OrthonormalBasis ι ℝ E)
    (hA : ContDiffOn ℝ ∞ A (J ×ˢ univ)) :
    IsCovariantYangMillsHeatFlow J A ↔ ∀ s ∈ interior J, ∀ x v : E,
      connectionCurvature ℝ A (s, x) (1, 0) (0, v) =
        curvatureDivergence (fun i ↦ (0, b i)) A (s, x) (0, v) := by
  rw [isCovariantYangMillsHeatFlow_iff b, isYangMillsHeatFlowOn_prod_iff, and_iff_right hA]
  simp only [interior_prod_eq, interior_univ, mem_prod, mem_univ, and_true, Prod.forall]
  exact ⟨fun h s hs x ↦ h s x hs, fun h s x hs ↦ h s hs x⟩

/-- **The flow in the local caloric gauge.** A connection with `A_s = 0` is a covariant Yang–Mills
heat flow exactly when `∂_sA_i = D^ℓD_ℓA_i - D^ℓ∂_iA_ℓ`. -/
theorem isCovariantYangMillsHeatFlow_iff_of_localCaloric (b : OrthonormalBasis ι ℝ E)
    (hA : ContDiffOn ℝ ∞ A (J ×ˢ univ)) (h0 : ∀ z ∈ interior J ×ˢ univ, A z (1, 0) = 0) :
    IsCovariantYangMillsHeatFlow J A ↔ ∀ s ∈ interior J, ∀ x v : E,
      fderiv ℝ A (s, x) (1, 0) (0, v) =
        connectionLaplacian (fun i ↦ (0, b i)) A (fun y ↦ A y (0, v)) (s, x) -
          ∑ i, connectionCovariantDerivative ℝ A
            (fun y ↦ fderiv ℝ A y (0, v) (0, b i)) (s, x) (0, b i) := by
  rw [isCovariantYangMillsHeatFlow_iff_forall b hA]
  refine forall₂_congr fun s hs ↦ forall₂_congr fun x v ↦ ?_
  have hz := contDiffAt_of_interior hA hs x
  rw [connectionCurvature_apply_of_eventually_eq_zero (hz.differentiableAt two_ne_zero)
    (eventually_of_forall_interior h0 hs x), curvatureDivergence_eq_connectionLaplacian_sub hz]

/-- **The divergence in the local caloric gauge**: `∂_s∂^ℓA_ℓ = -[A^k, D^ℓF_{ℓk}]` for a covariant
Yang–Mills heat flow with `A_s = 0`. -/
theorem IsCovariantYangMillsHeatFlow.fderiv_sum_fderiv_of_localCaloric
    (h : IsCovariantYangMillsHeatFlow J A) (b : OrthonormalBasis ι ℝ E)
    (h0 : ∀ z ∈ interior J ×ˢ univ, A z (1, 0) = 0) {s : ℝ} (hs : s ∈ interior J) (x : E) :
    fderiv ℝ (fun y ↦ ∑ i, fderiv ℝ A y (0, b i) (0, b i)) (s, x) (1, 0) =
      -∑ k, ⁅A (s, x) (0, b k), curvatureDivergence (fun i ↦ (0, b i)) A (s, x) (0, b k)⁆ :=
  ((isCovariantYangMillsHeatFlow_iff b).1 h).fderiv_sum_fderiv
    (by simpa [interior_prod_eq] using hs) (by simpa [interior_prod_eq] using h0)

/-- **The flow in the de Turck gauge.** A connection with `A_s = ∂^ℓA_ℓ` is a covariant Yang–Mills
heat flow exactly when `∂_sA_j - D^ℓD_ℓA_j = [A_j, ∂^kA_k] - [A^k, ∂_jA_k]`. -/
theorem isCovariantYangMillsHeatFlow_iff_of_deTurck (b : OrthonormalBasis ι ℝ E)
    (hA : ContDiffOn ℝ ∞ A (J ×ˢ univ))
    (h0 : ∀ z ∈ interior J ×ˢ univ, A z (1, 0) = ∑ i, fderiv ℝ A z (0, b i) (0, b i)) :
    IsCovariantYangMillsHeatFlow J A ↔ ∀ s ∈ interior J, ∀ x v : E,
      fderiv ℝ A (s, x) (1, 0) (0, v) -
          connectionLaplacian (fun i ↦ (0, b i)) A (fun y ↦ A y (0, v)) (s, x) =
        ⁅A (s, x) (0, v), ∑ k, fderiv ℝ A (s, x) (0, b k) (0, b k)⁆ -
          ∑ k, ⁅A (s, x) (0, b k), fderiv ℝ A (s, x) (0, v) (0, b k)⁆ := by
  rw [isCovariantYangMillsHeatFlow_iff_forall b hA]
  refine forall₂_congr fun s hs ↦ forall₂_congr fun x v ↦ ?_
  rw [← sub_eq_zero, connectionCurvature_sub_curvatureDivergence_of_deTurck
    (contDiffAt_of_interior hA hs x) (eventually_of_forall_interior h0 hs x), sub_eq_zero]

/-! ### The linearised flow in the local caloric gauge -/

/-- **The linearised flow in the local caloric gauge.** If `A_s = 0` and `B_s = 0`, then `B` solves
the linearised flow around `A` exactly when `∂_sB_i = D^ℓ(D_ℓB_i - D_iB_ℓ) + [B^ℓ, F_{ℓi}]`. -/
theorem isLinearizedYangMillsHeatFlow_iff_of_localCaloric (b : OrthonormalBasis ι ℝ E)
    (hA : ContDiffOn ℝ ∞ A (J ×ˢ univ)) (hB : ContDiffOn ℝ ∞ B (J ×ˢ univ))
    (hA0 : ∀ z ∈ interior J ×ˢ univ, A z (1, 0) = 0)
    (hB0 : ∀ z ∈ interior J ×ˢ univ, B z (1, 0) = 0) :
    IsLinearizedYangMillsHeatFlow J A B ↔ ∀ s ∈ interior J, ∀ x v : E,
      fderiv ℝ B (s, x) (1, 0) (0, v) =
        curvatureDivergenceVariation (fun i ↦ (0, b i)) A B (s, x) (0, v) := by
  rw [isLinearizedYangMillsHeatFlow_iff b hA, and_iff_right hB]
  refine forall₂_congr fun s hs ↦ forall₂_congr fun x v ↦ ?_
  rw [curvatureVariation_def, connectionCovariantDerivative_congr rfl
    (eventually_of_forall_interior hB0 hs x), connectionCovariantDerivative_zero, zero_apply,
    sub_zero, connectionCovariantDerivative_apply, hA0 _ ⟨hs, mem_univ x⟩, zero_lie, add_zero,
    fderiv_clm_apply_const_apply ((contDiffAt_of_interior hB hs x).differentiableAt two_ne_zero)]

/-- **The residual gauge freedom of the linearised flow.** In the local caloric gauge `A_s = 0`, let
`B` solve the linearised flow with `B_s = 0`, and let `C` be a smooth function of the space variable
only. Then `B - D C` solves the linearised flow and again has vanishing `s`-component. -/
theorem IsLinearizedYangMillsHeatFlow.congr_sub_of_localCaloric {C : E → 𝔸}
    (h : IsLinearizedYangMillsHeatFlow J A B) (hA : IsCovariantYangMillsHeatFlow J A)
    (hA0 : ∀ z ∈ interior J ×ˢ univ, A z (1, 0) = 0)
    (hB0 : ∀ z ∈ interior J ×ˢ univ, B z (1, 0) = 0) (hC : ContDiff ℝ ∞ C)
    (hB' : ContDiffOn ℝ ∞ B' (J ×ˢ univ))
    (hBC : EqOn B' (fun z ↦ B z - connectionCovariantDerivative ℝ A (fun y ↦ C y.2) z)
      (interior J ×ˢ univ)) :
    IsLinearizedYangMillsHeatFlow J A B' ∧ ∀ z ∈ interior J ×ˢ univ, B' z (1, 0) = 0 := by
  refine ⟨h.congr_sub_connectionCovariantDerivative hA (hC.comp contDiff_snd).contDiffOn hB' hBC,
    fun z hz ↦ ?_⟩
  have hCz : HasFDerivAt (fun y : ℝ × E ↦ C y.2)
      (fderiv ℝ C z.2 ∘L ContinuousLinearMap.snd ℝ ℝ E) z :=
    ((hC.differentiable (by simp)) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  rw [hBC hz, sub_apply, hB0 z hz, connectionCovariantDerivative_apply, hA0 z hz, hCz.fderiv]
  simp

end Covariant

/-! ### The dynamic flow in the local caloric gauge -/

namespace IsDynamicYangMillsHeatFlow

variable [FiniteDimensional ℝ E] {J I : Set ℝ} {A : ℝ × ℝ × E → ℝ × ℝ × E →L[ℝ] 𝔸}

/-- **The dynamic flow in the local caloric gauge**: if `A_s = 0`, then `∂_sA_v = D^ℓF_{ℓv}` for
every vector `v`. For `v = (0, 1, 0)` this is the equation `∂_sA_0 = D^ℓF_{ℓ0}`. -/
theorem fderiv_apply_of_localCaloric (h : IsDynamicYangMillsHeatFlow J I A)
    (b : OrthonormalBasis ι ℝ E)
    (h0 : ∀ z ∈ interior J ×ˢ interior I ×ˢ univ, A z (1, 0) = 0) {s t : ℝ}
    (hs : s ∈ interior J) (ht : t ∈ interior I) (x : E) (v : ℝ × ℝ × E) :
    fderiv ℝ A (s, t, x) (1, 0) v =
      curvatureDivergence (fun i ↦ (0, 0, b i)) A (s, t, x) v := by
  have h' := (isDynamicYangMillsHeatFlow_iff b).1 h
  have hz : (s, t, x) ∈ interior (J ×ˢ I ×ˢ univ) := by
    simpa [interior_prod_eq] using ⟨hs, ht⟩
  rw [← h'.connectionCurvature_eq _ hz, connectionCurvature_apply_of_eventually_eq_zero
    ((h'.contDiffAt hz).differentiableAt (by simp))]
  filter_upwards [isOpen_interior.mem_nhds hz] with y hy
  exact h0 y (by simpa [interior_prod_eq] using hy)

/-- **The equation for `F_{0j}` in the local caloric gauge**: if `A_s = 0`, then
`∂_sF_{0j} - D^ℓD_ℓF_{0j} = 2 ∑ ℓ, [F_{jℓ}, F_{0ℓ}]`. -/
theorem fderiv_connectionCurvature_of_localCaloric (h : IsDynamicYangMillsHeatFlow J I A)
    (b : OrthonormalBasis ι ℝ E)
    (h0 : ∀ z ∈ interior J ×ˢ interior I ×ˢ univ, A z (1, 0) = 0) {s t : ℝ}
    (hs : s ∈ interior J) (ht : t ∈ interior I) (x v : E) :
    fderiv ℝ (fun y ↦ connectionCurvature ℝ A y (0, 1, 0) (0, 0, v)) (s, t, x) (1, 0) -
        connectionLaplacian (fun i ↦ (0, 0, b i)) A
          (fun y ↦ connectionCurvature ℝ A y (0, 1, 0) (0, 0, v)) (s, t, x) =
      2 • ∑ i, ⁅connectionCurvature ℝ A (s, t, x) (0, 0, v) (0, 0, b i),
        connectionCurvature ℝ A (s, t, x) (0, 1, 0) (0, 0, b i)⁆ := by
  have hF := h.connectionCovariantDerivative_connectionCurvature b hs ht x (0, 1, 0) (0, 0, v)
  rw [connectionCovariantDerivative_apply, h0 _ ⟨hs, ht, mem_univ x⟩, zero_lie, add_zero] at hF
  rw [hF, sub_sub_cancel_left, ← smul_neg, ← Finset.sum_neg_distrib]
  simp only [lie_skew]

end IsDynamicYangMillsHeatFlow

end TauCeti
