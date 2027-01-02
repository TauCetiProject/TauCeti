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
* for `B_s = 0` the linearised flow is `∂_sB_i = D^ℓ(D_ℓB_i - D_iB_ℓ) + [B^ℓ, F_{ℓi}]`; around a
  covariant flow `A`, its solutions with `B_s = 0` are preserved by `B ↦ B - D C` for a `C³`
  function `C` of the space variable only, if `B - D C` is smooth;
* the components of a dynamic flow satisfy `∂_sA_0 = D^ℓF_{ℓ0}` and
  `∂_sF_{0j} - D^ℓD_ℓF_{0j} = 2 ∑ ℓ, [F_{jℓ}, F_{0ℓ}]`.

In the **de Turck gauge** `A_s = ∂^ℓA_ℓ` the flow is the parabolic system
`∂_sA_j - D^ℓD_ℓA_j = [A_j, ∂^kA_k] - [A^k, ∂_jA_k]`.

The equations for `∂_σA_v`, `∂_σ∂^ℓA_ℓ` and `∂_σF_{vw}` are proved for every solution of
`F_{σv} = D^ℓF_{ℓv}` with `A_σ = 0`. The equation for `∂^ℓA_ℓ` is then specialised to the covariant
flow, and those for `A_v` and `F_{vw}` to the dynamic flow. The other cases follow from the general
theorems through `TauCeti.isCovariantYangMillsHeatFlow_iff` and
`TauCeti.isDynamicYangMillsHeatFlow_iff`.

## Main results

* `TauCeti.IsYangMillsHeatFlowOn.fderiv_apply_of_localCaloric`,
  `TauCeti.IsYangMillsHeatFlowOn.fderiv_sum_fderiv_of_localCaloric`,
  `TauCeti.IsYangMillsHeatFlowOn.fderiv_connectionCurvature_of_localCaloric`.
* `TauCeti.isCovariantYangMillsHeatFlow_iff_of_localCaloric`,
  `TauCeti.IsCovariantYangMillsHeatFlow.fderiv_sum_fderiv_of_localCaloric`.
* `TauCeti.isLinearizedYangMillsHeatFlow_iff_of_localCaloric`,
  `TauCeti.IsLinearizedYangMillsHeatFlow.congr_sub_connectionCovariantDerivative_of_localCaloric`.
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

/-! ### The flow equation in the de Turck gauge -/

section Pointwise

variable {e : ι → W} {σ : W} {A : W → W →L[ℝ] 𝔸} {z : W}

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
    fderiv_sum_fderiv_apply_apply hA (by simp [minSmoothness_of_isRCLikeNormedField])]
  abel

end Pointwise

/-! ### The local caloric gauge -/

namespace IsYangMillsHeatFlowOn

variable {U : Set W} {σ : W} {e : ι → W} {A : W → W →L[ℝ] 𝔸} {z : W}

/-- **A flow with `A_σ = 0` in the interior** solves `∂_σA_v = D^ℓF_{ℓv}` for every vector `v`. -/
theorem fderiv_apply_of_localCaloric (h : IsYangMillsHeatFlowOn U σ e A) (hz : z ∈ interior U)
    (hσ : ∀ y ∈ interior U, A y σ = 0) (v : W) :
    fderiv ℝ A z σ v = curvatureDivergence e A z v := by
  rw [← h.connectionCurvature_eq z hz, connectionCurvature_apply_of_eventually_eq_zero
    ((h.contDiffAt hz).differentiableAt (by simp))
    (by filter_upwards [isOpen_interior.mem_nhds hz] with y hy using hσ y hy)]

/-- **The divergence of a flow with `A_σ = 0` in the interior**: `∂_σ∂^ℓA_ℓ = -[A^k, D^ℓF_{ℓk}]`. -/
theorem fderiv_sum_fderiv_of_localCaloric (h : IsYangMillsHeatFlowOn U σ e A)
    (hz : z ∈ interior U) (hσ : ∀ y ∈ interior U, A y σ = 0) :
    fderiv ℝ (fun y ↦ ∑ ℓ, fderiv ℝ A y (e ℓ) (e ℓ)) z σ =
      -∑ k, ⁅A z (e k), curvatureDivergence e A z (e k)⁆ := by
  have hA : ContDiffAt ℝ 3 A z := (h.contDiffAt hz).of_le (by norm_cast)
  rw [fderiv_sum_fderiv_apply_apply hA (by norm_num [minSmoothness_of_isRCLikeNormedField]),
    ← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib,
    ← sum_connectionCovariantDerivative_curvatureDivergence_eq_zero (e := e) hA]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hev : (fun y ↦ fderiv ℝ A y σ (e k)) =ᶠ[𝓝 z] fun y ↦ curvatureDivergence e A y (e k) := by
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy
      using h.fderiv_apply_of_localCaloric hy hσ _
  rw [hev.fderiv_eq, connectionCovariantDerivative_apply]

/-- **The curvature of a flow** solves, at the interior points where `A_σ = 0`,
`∂_σF_{vw} = D^ℓD_ℓF_{vw} - 2 ∑ ℓ, [F_{vℓ}, F_{wℓ}]` for all vectors `v` and `w`. -/
theorem fderiv_connectionCurvature_of_localCaloric (h : IsYangMillsHeatFlowOn U σ e A)
    (hz : z ∈ interior U) (hσ : A z σ = 0) (v w : W) :
    fderiv ℝ (fun y ↦ connectionCurvature ℝ A y v w) z σ =
      connectionLaplacian e A (fun y ↦ connectionCurvature ℝ A y v w) z -
        2 • ∑ ℓ, ⁅connectionCurvature ℝ A z v (e ℓ), connectionCurvature ℝ A z w (e ℓ)⁆ := by
  rw [← h.connectionCovariantDerivative_connectionCurvature hz,
    connectionCovariantDerivative_apply, hσ, zero_lie, add_zero]

end IsYangMillsHeatFlowOn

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

/-- **The flow in the local caloric gauge.** A connection, smooth on `J × E`, with `A_s = 0` at the
interior times is a covariant Yang–Mills heat flow exactly when `∂_sA_i = D^ℓD_ℓA_i - D^ℓ∂_iA_ℓ` at
the interior times. -/
theorem isCovariantYangMillsHeatFlow_iff_of_localCaloric (b : OrthonormalBasis ι ℝ E)
    (hA : ContDiffOn ℝ ∞ A (J ×ˢ univ)) (h0 : ∀ z ∈ interior J ×ˢ univ, A z (1, 0) = 0) :
    IsCovariantYangMillsHeatFlow J A ↔ ∀ s ∈ interior J, ∀ x v : E,
      fderiv ℝ A (s, x) (1, 0) (0, v) =
        connectionLaplacian (fun i ↦ (0, b i)) A (fun y ↦ A y (0, v)) (s, x) -
          ∑ i, connectionCovariantDerivative ℝ A
            (fun y ↦ fderiv ℝ A y (0, v) (0, b i)) (s, x) (0, b i) := by
  rw [isCovariantYangMillsHeatFlow_iff_forall b, and_iff_right hA]
  refine forall₂_congr fun s hs ↦ forall₂_congr fun x v ↦ ?_
  have hz := contDiffAt_of_interior hA hs x
  rw [connectionCurvature_apply_of_eventually_eq_zero (hz.differentiableAt two_ne_zero)
    (eventually_of_forall_interior h0 hs x), curvatureDivergence_eq_connectionLaplacian_sub hz]

/-- **The divergence in the local caloric gauge**: `∂_s∂^ℓA_ℓ = -[A^k, D^ℓF_{ℓk}]` for a covariant
Yang–Mills heat flow with `A_s = 0` at the interior times. -/
theorem IsCovariantYangMillsHeatFlow.fderiv_sum_fderiv_of_localCaloric
    (h : IsCovariantYangMillsHeatFlow J A) (b : OrthonormalBasis ι ℝ E)
    (h0 : ∀ z ∈ interior J ×ˢ univ, A z (1, 0) = 0) {s : ℝ} (hs : s ∈ interior J) (x : E) :
    fderiv ℝ (fun y ↦ ∑ i, fderiv ℝ A y (0, b i) (0, b i)) (s, x) (1, 0) =
      -∑ k, ⁅A (s, x) (0, b k), curvatureDivergence (fun i ↦ (0, b i)) A (s, x) (0, b k)⁆ :=
  ((isCovariantYangMillsHeatFlow_iff b).1 h).fderiv_sum_fderiv_of_localCaloric
    (by simpa [interior_prod_eq] using hs) (by simpa [interior_prod_eq] using h0)

/-- **The flow in the de Turck gauge.** A connection, smooth on `J × E`, with `A_s = ∂^ℓA_ℓ` at the
interior times is a covariant Yang–Mills heat flow exactly when
`∂_sA_j - D^ℓD_ℓA_j = [A_j, ∂^kA_k] - [A^k, ∂_jA_k]` at the interior times. -/
theorem isCovariantYangMillsHeatFlow_iff_of_deTurck (b : OrthonormalBasis ι ℝ E)
    (hA : ContDiffOn ℝ ∞ A (J ×ˢ univ))
    (h0 : ∀ z ∈ interior J ×ˢ univ, A z (1, 0) = ∑ i, fderiv ℝ A z (0, b i) (0, b i)) :
    IsCovariantYangMillsHeatFlow J A ↔ ∀ s ∈ interior J, ∀ x v : E,
      fderiv ℝ A (s, x) (1, 0) (0, v) -
          connectionLaplacian (fun i ↦ (0, b i)) A (fun y ↦ A y (0, v)) (s, x) =
        ⁅A (s, x) (0, v), ∑ k, fderiv ℝ A (s, x) (0, b k) (0, b k)⁆ -
          ∑ k, ⁅A (s, x) (0, b k), fderiv ℝ A (s, x) (0, v) (0, b k)⁆ := by
  rw [isCovariantYangMillsHeatFlow_iff_forall b, and_iff_right hA]
  refine forall₂_congr fun s hs ↦ forall₂_congr fun x v ↦ ?_
  rw [← sub_eq_zero, connectionCurvature_sub_curvatureDivergence_of_deTurck
    (contDiffAt_of_interior hA hs x) (eventually_of_forall_interior h0 hs x), sub_eq_zero]

/-! ### The linearised flow in the local caloric gauge -/

/-- **The linearised flow in the local caloric gauge.** Let `A` be differentiable at the interior
times and let `B` be smooth on `J × E`. If `A_s = 0` and `B_s = 0` at the interior times, then `B`
solves the linearised flow around `A` exactly when `∂_sB_i = D^ℓ(D_ℓB_i - D_iB_ℓ) + [B^ℓ, F_{ℓi}]`
there. -/
theorem isLinearizedYangMillsHeatFlow_iff_of_localCaloric (b : OrthonormalBasis ι ℝ E)
    (hA : DifferentiableOn ℝ A (interior J ×ˢ univ)) (hB : ContDiffOn ℝ ∞ B (J ×ˢ univ))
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

/-- **The residual gauge freedom of the linearised flow.** Let `A` be a covariant Yang–Mills heat
flow with `A_s = 0` at the interior times, let `B` solve the linearised flow around `A` with
`B_s = 0` at the interior times, and let `C` be a `C³` function of the space variable only. Then a
one-form `B'` smooth on `J × E` and equal to `B - D C` at the interior times solves the linearised
flow around `A` and has vanishing `s`-component there. -/
theorem IsLinearizedYangMillsHeatFlow.congr_sub_connectionCovariantDerivative_of_localCaloric
    {C : E → 𝔸} (h : IsLinearizedYangMillsHeatFlow J A B) (hA : IsCovariantYangMillsHeatFlow J A)
    (hA0 : ∀ z ∈ interior J ×ˢ univ, A z (1, 0) = 0)
    (hB0 : ∀ z ∈ interior J ×ˢ univ, B z (1, 0) = 0) (hC : ContDiff ℝ 3 C)
    (hB' : ContDiffOn ℝ ∞ B' (J ×ˢ univ))
    (hBC : EqOn B' (fun z ↦ B z - connectionCovariantDerivative ℝ A (fun y ↦ C y.2) z)
      (interior J ×ˢ univ)) :
    IsLinearizedYangMillsHeatFlow J A B' ∧ ∀ z ∈ interior J ×ˢ univ, B' z (1, 0) = 0 := by
  refine ⟨h.congr_sub_connectionCovariantDerivative
    ((isCovariantYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)).1 hA)
    (hC.comp contDiff_snd).contDiffOn hB' (by rwa [interior_prod_eq, interior_univ]),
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

/-- **The dynamic flow in the local caloric gauge**: if `A_s = 0` at the interior times, then
`∂_sA_v = D^ℓF_{ℓv}` there, for every vector `v`. For `v = (0, 1, 0)` this is the
equation `∂_sA_0 = D^ℓF_{ℓ0}`. -/
theorem fderiv_apply_of_localCaloric (h : IsDynamicYangMillsHeatFlow J I A)
    (b : OrthonormalBasis ι ℝ E)
    (h0 : ∀ z ∈ interior J ×ˢ interior I ×ˢ univ, A z (1, 0) = 0) {s t : ℝ}
    (hs : s ∈ interior J) (ht : t ∈ interior I) (x : E) (v : ℝ × ℝ × E) :
    fderiv ℝ A (s, t, x) (1, 0) v =
      curvatureDivergence (fun i ↦ (0, 0, b i)) A (s, t, x) v :=
  ((isDynamicYangMillsHeatFlow_iff b).1 h).fderiv_apply_of_localCaloric
    (by simpa [interior_prod_eq] using ⟨hs, ht⟩) (by simpa [interior_prod_eq] using h0) v

/-- **The curvature of the dynamic flow in the local caloric gauge**: where `A_s = 0`,
`∂_sF_{vw} = D^ℓD_ℓF_{vw} - 2 ∑ ℓ, [F_{vℓ}, F_{wℓ}]` for all vectors `v` and `w`. For
`v = (0, 1, 0)` and `w = (0, 0, w')` this is the equation
`∂_sF_{0j} - D^ℓD_ℓF_{0j} = 2 ∑ ℓ, [F_{jℓ}, F_{0ℓ}]`. -/
theorem fderiv_connectionCurvature_of_localCaloric (h : IsDynamicYangMillsHeatFlow J I A)
    (b : OrthonormalBasis ι ℝ E) {s t : ℝ} (hs : s ∈ interior J) (ht : t ∈ interior I) (x : E)
    (h0 : A (s, t, x) (1, 0) = 0) (v w : ℝ × ℝ × E) :
    fderiv ℝ (fun y ↦ connectionCurvature ℝ A y v w) (s, t, x) (1, 0) =
      connectionLaplacian (fun i ↦ (0, 0, b i)) A (fun y ↦ connectionCurvature ℝ A y v w)
          (s, t, x) -
        2 • ∑ i, ⁅connectionCurvature ℝ A (s, t, x) v (0, 0, b i),
          connectionCurvature ℝ A (s, t, x) w (0, 0, b i)⁆ :=
  ((isDynamicYangMillsHeatFlow_iff b).1 h).fderiv_connectionCurvature_of_localCaloric
    (by simpa [interior_prod_eq] using ⟨hs, ht⟩) h0 v w

end IsDynamicYangMillsHeatFlow

end TauCeti
