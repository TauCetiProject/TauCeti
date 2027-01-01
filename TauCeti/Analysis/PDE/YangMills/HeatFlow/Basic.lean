/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Divergence
import Mathlib.Algebra.Lie.OfAssociative

/-!
# The Yang–Mills heat flow: definitions, covariance and curvature equations

Let `E` be a Euclidean space, for instance `ℝ⁴`, and `J` a set of heat times, for instance `[0, S)`.
A connection on `J × E` with values in a normed algebra `𝔸` is a map
`A : ℝ × E → ℝ × E →L[ℝ] 𝔸`; its components are `A_s = A (1, 0)` and `A_v = A (0, v)`. For a
structure group the values lie in its Lie algebra, which plays no role here. With the curvature `F`
of `A` on space-time, so that `F_{sj} = ∂_sA_j - ∂_jA_s + [A_s, A_j]`:

* a **covariant Yang–Mills heat flow** solves `F_{sj} = D^ℓ F_{ℓj}`;
* a **dynamic Yang–Mills heat flow** is a connection with a further time variable `t`, with
  component `A_0 = A_t`, solving `F_{sα} = D^ℓ F_{ℓα}` for `α = 0` and for the space directions, the
  sum being over the space directions only;
* a one-form `B` solves the **linearised flow** around `A` if
  `D_sB_i - D_iB_s = D^ℓ(D_ℓB_i - D_iB_ℓ) + [B^ℓ, F_{ℓi}]`.

Connections are smooth on `J × E`, up to the initial time if `J = [0, S)`, and the equations are
imposed at the interior times, where the derivatives of `A` do not depend on its values outside
`J × E`.

The covariant and the dynamic flow are both instances of one equation on a normed space `W`,
`F_{σv} = ∑ ℓ, D_{e ℓ} F_{e ℓ, v}` for all `v`, for a vector `σ` and a finite family `e`
(`TauCeti.IsYangMillsHeatFlowOn`), and the results are proved for it. It contains the equation for
`v = σ`, which follows from the others because `D^k D^ℓ F_{ℓk} = 0`.

## Main definitions

* `TauCeti.IsYangMillsHeatFlowOn`: the equation `F_{σv} = D^ℓ F_{ℓv}` on a set.
* `TauCeti.IsCovariantYangMillsHeatFlow`, `TauCeti.IsDynamicYangMillsHeatFlow`,
  `TauCeti.IsLinearizedYangMillsHeatFlow`.

## Main results

* `TauCeti.isYangMillsHeatFlowOn_comp_orthonormalBasis_iff`: the flow equation along the image of an
  orthonormal basis under a linear map does not depend on the basis.
* `TauCeti.isCovariantYangMillsHeatFlow_iff`, `TauCeti.isDynamicYangMillsHeatFlow_iff`: both flows
  are instances of `IsYangMillsHeatFlowOn`, for every orthonormal basis of `E`;
  `TauCeti.isCovariantYangMillsHeatFlow_iff_forall` and
  `TauCeti.isDynamicYangMillsHeatFlow_iff_forall` are the flow equations at the interior times, and
  `TauCeti.isLinearizedYangMillsHeatFlow_iff` is the linearised flow for every orthonormal basis.
* `TauCeti.IsYangMillsHeatFlowOn.congr_gaugeAction`: covariance under gauge transformations
  depending on all variables, with the corollaries for the covariant and the dynamic flow.
* `TauCeti.IsYangMillsHeatFlowOn.connectionCovariantDerivative_connectionCurvature`: the curvature
  equation `D_sF_{vw} = Δ_A F_{vw} - 2 ∑ ℓ, [F_{vℓ}, F_{wℓ}]` for all pairs of directions, that is
  for `F_{ij}`, `F_{si}` and, for the dynamic flow, `F_{0j}`.
* `TauCeti.IsCovariantYangMillsHeatFlow.comp_smul_prodMap`: invariance under
  `A_j ↦ λA_j(λ²s, λx)`, `A_s ↦ λ²A_s(λ²s, λx)`, and
  `TauCeti.IsLinearizedYangMillsHeatFlow.comp_smul_prodMap`, the same for the linearised flow.
* `TauCeti.isCovariantYangMillsHeatFlow_comp_snd`,
  `TauCeti.isCovariantYangMillsHeatFlow_comp_snd_of_connectionCurvature_eq_zero`: a connection on
  `E` with `D^ℓ F_{ℓj} = 0`, in particular a flat one, is a stationary flow with `A_s = 0`.
* `TauCeti.IsLinearizedYangMillsHeatFlow.add`, `TauCeti.IsLinearizedYangMillsHeatFlow.const_smul`:
  the solutions of the linearised flow form a vector space.
* `TauCeti.IsLinearizedYangMillsHeatFlow.congr_gaugeAction`: if `B` solves the linearised flow
  around `A`, then `Ad(O) B` solves it around `O·A`.
* `TauCeti.IsLinearizedYangMillsHeatFlow.congr_sub_connectionCovariantDerivative`: the linearised
  gauge invariance `B ↦ B - D C`.
* `TauCeti.IsDynamicYangMillsHeatFlow.isLinearizedYangMillsHeatFlow_connectionCurvature`,
  `TauCeti.IsDynamicYangMillsHeatFlow.isLinearizedYangMillsHeatFlow_fderiv`: at a fixed time `t`
  of a dynamic flow, `B = F_{0 ·}` and `B = ∂_tA` solve the linearised flow.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 5 (Definitions 5.1 and 5.3, Lemmas 5.2 and 5.4).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Module Set
open scoped ContDiff Ring Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι W W' E 𝔸 : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-! ### The equation `F_{σv} = D^ℓ F_{ℓv}` -/

/-- A connection `A` on a normed space `W`, smooth on `U`, is a **Yang–Mills heat flow** on `U` in
the direction `σ` along the finite family of vectors `e` if `F_{σv} = ∑ ℓ, D_{e ℓ} F_{e ℓ, v}` in
the interior of `U`, for all vectors `v`. -/
structure IsYangMillsHeatFlowOn (U : Set W) (σ : W) (e : ι → W) (A : W → W →L[ℝ] 𝔸) : Prop where
  /-- The connection is smooth on `U`. -/
  contDiffOn : ContDiffOn ℝ ∞ A U
  /-- The flow equation. -/
  connectionCurvature_eq : ∀ z ∈ interior U, ∀ v,
    connectionCurvature ℝ A z σ v = curvatureDivergence e A z v

namespace IsYangMillsHeatFlowOn

variable {U V : Set W} {σ : W} {e : ι → W} {A A' : W → W →L[ℝ] 𝔸} {z : W}

theorem contDiffAt (h : IsYangMillsHeatFlowOn U σ e A) (hz : z ∈ interior U) :
    ContDiffAt ℝ ∞ A z :=
  h.contDiffOn.contDiffAt (mem_interior_iff_mem_nhds.1 hz)

/-- A Yang–Mills heat flow on `U` is one on every subset of `U`. -/
theorem mono (h : IsYangMillsHeatFlowOn U σ e A) (hVU : V ⊆ U) :
    IsYangMillsHeatFlowOn V σ e A :=
  ⟨h.contDiffOn.mono hVU, fun z hz ↦ h.connectionCurvature_eq z (interior_mono hVU hz)⟩

/-- Being a Yang–Mills heat flow on `U` depends only on the values of the connection on `U`. -/
theorem congr (h : IsYangMillsHeatFlowOn U σ e A) (hA : EqOn A' A U) :
    IsYangMillsHeatFlowOn U σ e A' := by
  refine ⟨h.contDiffOn.congr hA, fun z hz v ↦ ?_⟩
  have hev : A' =ᶠ[𝓝 z] A := hA.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hz)
  rw [hev.connectionCurvature_eq, hev.curvatureDivergence_eq, h.connectionCurvature_eq z hz]

/-- **Gauge covariance of the Yang–Mills heat flow.** Let `O` be `C²` with invertible values in
the interior of `U`, and let `A'` be smooth on `U` and equal to the gauge transform `O·A` in the
interior. If `A` is a Yang–Mills heat flow on `U`, then so is `A'`. The gauge transformation may
depend on all variables, including the heat time. -/
theorem congr_gaugeAction [HasSummableGeomSeries 𝔸] {O : W → 𝔸}
    (h : IsYangMillsHeatFlowOn U σ e A) (hO : ContDiffOn ℝ 2 O (interior U))
    (hu : ∀ z ∈ interior U, IsUnit (O z)) (hA' : ContDiffOn ℝ ∞ A' U)
    (hOA : EqOn A' (gaugeAction ℝ O A) (interior U)) : IsYangMillsHeatFlowOn U σ e A' := by
  refine ⟨hA', fun z hz v ↦ ?_⟩
  have hOz : ContDiffAt ℝ 2 O z := hO.contDiffAt (isOpen_interior.mem_nhds hz)
  have hAz : ContDiffAt ℝ 2 A z := (h.contDiffAt hz).of_le (by norm_cast)
  have hev : A' =ᶠ[𝓝 z] gaugeAction ℝ O A :=
    hOA.eventuallyEq_of_mem (isOpen_interior.mem_nhds hz)
  rw [hev.connectionCurvature_eq, hev.curvatureDivergence_eq,
    connectionCurvature_gaugeAction hOz (by simp [minSmoothness_of_isRCLikeNormedField]) (hu z hz)
      (hAz.differentiableAt two_ne_zero), curvatureDivergence_gaugeAction hOz (hu z hz) hAz,
    h.connectionCurvature_eq z hz]

/-- **The curvature equation of the Yang–Mills heat flow**:
`D_σ F_{vw} = Δ_A F_{vw} - 2 ∑ ℓ, [F_{vℓ}, F_{wℓ}]`, for all vectors `v` and `w`. -/
theorem connectionCovariantDerivative_connectionCurvature (h : IsYangMillsHeatFlowOn U σ e A)
    (hz : z ∈ interior U) (v w : W) :
    connectionCovariantDerivative ℝ A (fun y ↦ connectionCurvature ℝ A y v w) z σ =
      connectionLaplacian e A (fun y ↦ connectionCurvature ℝ A y v w) z -
        2 • ∑ ℓ, ⁅connectionCurvature ℝ A z v (e ℓ), connectionCurvature ℝ A z w (e ℓ)⁆ := by
  have hA : ContDiffAt ℝ 3 A z := (h.contDiffAt hz).of_le (by norm_cast)
  have hev (a : W) : (fun y ↦ connectionCurvature ℝ A y σ a) =ᶠ[𝓝 z]
      fun y ↦ curvatureDivergence e A y a := by
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy using h.connectionCurvature_eq y hy a
  rw [← connectionCovariantDerivative_curvatureDivergence_sub_swap hA,
    ← curvatureVariation_connectionCurvature (hA.of_le (by norm_num)) σ v w, curvatureVariation_def,
    connectionCovariantDerivative_congr rfl (hev w),
    connectionCovariantDerivative_congr rfl (hev v)]

/-- **Affine changes of variables.** Let `φ z = L z + b` map `U'` into `U` and the interior of `U'`
into that of `U`, with `L σ' = c² σ` and `L (e' ℓ) = c (e ℓ)`. If `A` is a Yang–Mills heat flow on
`U` in the direction `σ` along `e`, then `φ^* A` is one on `U'` in the direction `σ'` along `e'`.
This contains translations, parabolic scaling and restriction to affine subspaces. -/
theorem comp_affine {U' : Set W'} {σ' : W'} {e' : ι → W'} (h : IsYangMillsHeatFlowOn U σ e A)
    (L : W' →L[ℝ] W) (b : W) (hU : MapsTo (fun z ↦ L z + b) U' U)
    (hU' : MapsTo (fun z ↦ L z + b) (interior U') (interior U)) (c : ℝ) (hσ : L σ' = c ^ 2 • σ)
    (he : ∀ ℓ, L (e' ℓ) = c • e ℓ) :
    IsYangMillsHeatFlowOn U' σ' e' (fun z ↦ A (L z + b) ∘L L) := by
  refine ⟨(h.contDiffOn.comp (L.contDiff.add contDiff_const).contDiffOn hU).clm_comp
    contDiffOn_const, fun z hz v ↦ ?_⟩
  have hA : ContDiffAt ℝ 2 A (L z + b) := (h.contDiffAt (hU' hz)).of_le (by norm_cast)
  rw [connectionCurvature_comp_affine L b (hA.differentiableAt two_ne_zero),
    curvatureDivergence_comp_affine L b e' hA, hσ, map_smul, smul_apply,
    h.connectionCurvature_eq _ (hU' hz), ← curvatureDivergence_smul_family]
  simp only [he]

end IsYangMillsHeatFlowOn

/-- **The equation in the flow direction is redundant.** Let `H` be a subspace containing the
vectors `e ℓ` which together with `σ` spans `W`. Then `A` is a Yang–Mills heat flow as soon as
`F_{σv} = D^ℓ F_{ℓv}` for `v ∈ H`: the equation for `v = σ` reads `0 = D^ℓ F_{ℓσ}`, and
`D^ℓ F_{σℓ} = D^ℓ D^k F_{kℓ} = 0`. -/
theorem isYangMillsHeatFlowOn_of_forall_mem {U : Set W} {σ : W} {e : ι → W}
    {A : W → W →L[ℝ] 𝔸} (hA : ContDiffOn ℝ ∞ A U) (H : Submodule ℝ W) (he : ∀ ℓ, e ℓ ∈ H)
    (hH : H ⊔ Submodule.span ℝ {σ} = ⊤) (h : ∀ z ∈ interior U, ∀ v ∈ H,
      connectionCurvature ℝ A z σ v = curvatureDivergence e A z v) :
    IsYangMillsHeatFlowOn U σ e A := by
  refine ⟨hA, fun z hz w ↦ ?_⟩
  have hAz : ContDiffAt ℝ 3 A z :=
    (hA.contDiffAt (mem_interior_iff_mem_nhds.1 hz)).of_le (by norm_cast)
  have hF : DifferentiableAt ℝ (connectionCurvature ℝ A) z :=
    (hAz.connectionCurvature (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hσ : curvatureDivergence e A z σ = 0 := by
    rw [← neg_eq_zero, ← sum_connectionCovariantDerivative_curvatureDivergence_eq_zero (e := e) hAz,
      curvatureDivergence_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hev : (fun y ↦ -connectionCurvature ℝ A y (e ℓ) σ) =ᶠ[𝓝 z]
        fun y ↦ curvatureDivergence e A y (e ℓ) := by
      filter_upwards [isOpen_interior.mem_nhds hz] with y hy
      rw [← connectionCurvature_apply_swap, h y hy _ (he ℓ)]
    rw [← neg_apply, ← connectionCovariantDerivative_neg,
      connectionCovariantDerivative_congr rfl hev]
  obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.1 (hH.symm ▸ Submodule.mem_top : w ∈ H ⊔ _)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
  rw [map_add, map_smul, connectionCurvature_apply_self, curvatureDivergence_add_right hF,
    curvatureDivergence_smul_right, hσ, h z hz v hv]

/-- On a product `ℝ × V`, for the flow direction `(1, 0)` and a family of vectors of `V`, the
Yang–Mills heat flow is the equation `F_{sv} = D^ℓ F_{ℓv}` for `v ∈ V`. -/
theorem isYangMillsHeatFlowOn_prod_iff {U : Set (ℝ × W)} {f : ι → W}
    {A : ℝ × W → ℝ × W →L[ℝ] 𝔸} :
    IsYangMillsHeatFlowOn U (1, 0) (fun i ↦ (0, f i)) A ↔
      ContDiffOn ℝ ∞ A U ∧ ∀ z ∈ interior U, ∀ v : W,
        connectionCurvature ℝ A z (1, 0) (0, v) =
          curvatureDivergence (fun i ↦ (0, f i)) A z (0, v) := by
  refine ⟨fun h ↦ ⟨h.contDiffOn, fun z hz v ↦ h.connectionCurvature_eq z hz _⟩, fun h ↦
    isYangMillsHeatFlowOn_of_forall_mem h.1 (LinearMap.range (LinearMap.inr ℝ ℝ W))
      (fun i ↦ ⟨f i, rfl⟩) ?_ ?_⟩
  · refine eq_top_iff.2 fun z _ ↦ Submodule.mem_sup.2 ⟨(0, z.2), ⟨z.2, rfl⟩, (z.1, 0),
      Submodule.mem_span_singleton.2 ⟨z.1, by simp⟩, by simp⟩
  · rintro z hz _ ⟨v, rfl⟩
    exact h.2 z hz v

/-- **Independence of the orthonormal basis.** For a linear map `L` from a Euclidean space `E` to
`W`, the Yang–Mills heat flow equation along the family `L (b i)` is the same for all orthonormal
bases `b` of `E`. -/
theorem isYangMillsHeatFlowOn_comp_orthonormalBasis_iff {ι' : Type*} [Fintype ι']
    {U : Set W} {σ : W} {A : W → W →L[ℝ] 𝔸} (b : OrthonormalBasis ι ℝ E)
    (b' : OrthonormalBasis ι' ℝ E) (L : E →ₗ[ℝ] W) :
    IsYangMillsHeatFlowOn U σ (fun i ↦ L (b i)) A ↔
      IsYangMillsHeatFlowOn U σ (fun i ↦ L (b' i)) A := by
  have key (hA : ContDiffOn ℝ ∞ A U) {z : W} (hz : z ∈ interior U) (v : W) :=
    curvatureDivergence_comp_orthonormalBasis b b' L
      ((((hA.contDiffAt (mem_interior_iff_mem_nhds.1 hz)).of_le
        (by norm_cast)).connectionCurvature (m := 1) (n := 2) (by norm_num)).differentiableAt
          one_ne_zero) v
  exact ⟨fun ⟨hA, h⟩ ↦ ⟨hA, fun z hz v ↦ (h z hz v).trans (key hA hz v)⟩,
    fun ⟨hA, h⟩ ↦ ⟨hA, fun z hz v ↦ (h z hz v).trans (key hA hz v).symm⟩⟩

/-! ### The covariant, dynamic and linearised flows -/

section Definitions

variable [FiniteDimensional ℝ E]

/-- A **covariant Yang–Mills heat flow** on `J × E`: a connection `A_j dx^j + A_s ds`, smooth on
`J × E`, with `F_{sj} = D^ℓ F_{ℓj}` at all interior times of `J`. The sum is over an orthonormal
basis of `E`, and does not depend on it (`TauCeti.isCovariantYangMillsHeatFlow_iff`). -/
def IsCovariantYangMillsHeatFlow (J : Set ℝ) (A : ℝ × E → ℝ × E →L[ℝ] 𝔸) : Prop :=
  ContDiffOn ℝ ∞ A (J ×ˢ univ) ∧ ∀ s ∈ interior J, ∀ x v : E,
    connectionCurvature ℝ A (s, x) (1, 0) (0, v) =
      curvatureDivergence (fun i ↦ (0, stdOrthonormalBasis ℝ E i)) A (s, x) (0, v)

/-- A **dynamic Yang–Mills heat flow** on `J × I × E`, with heat time `s ∈ J` and dynamic time
`t ∈ I`: a connection `A_α dx^α + A_s ds`, where `x^0 = t`, smooth on `J × I × E`, with
`F_{sα} = D^ℓ F_{ℓα}` at all interior times, for `α = 0` and for the space directions. The sum is
over an orthonormal basis of the space `E`, and does not depend on it
(`TauCeti.isDynamicYangMillsHeatFlow_iff`). -/
def IsDynamicYangMillsHeatFlow (J I : Set ℝ) (A : ℝ × ℝ × E → ℝ × ℝ × E →L[ℝ] 𝔸) : Prop :=
  ContDiffOn ℝ ∞ A (J ×ˢ I ×ˢ univ) ∧ ∀ s ∈ interior J, ∀ t ∈ interior I, ∀ (x : E) (v : ℝ × E),
    connectionCurvature ℝ A (s, t, x) (1, 0) (0, v) =
      curvatureDivergence (fun i ↦ (0, 0, stdOrthonormalBasis ℝ E i)) A (s, t, x) (0, v)

/-- A one-form `B` on `J × E`, smooth there, solves the **linearised Yang–Mills heat flow** around
the connection `A` if `D_sB_i - D_iB_s = D^ℓ(D_ℓB_i - D_iB_ℓ) + [B^ℓ, F_{ℓi}]` at all interior times
of `J`. The sum is over an orthonormal basis of `E`, and does not depend on it if `A` is `C¹` at
the interior times (`TauCeti.isLinearizedYangMillsHeatFlow_iff`). -/
def IsLinearizedYangMillsHeatFlow (J : Set ℝ) (A B : ℝ × E → ℝ × E →L[ℝ] 𝔸) : Prop :=
  ContDiffOn ℝ ∞ B (J ×ˢ univ) ∧ ∀ s ∈ interior J, ∀ x v : E,
    curvatureVariation A B (s, x) (1, 0) (0, v) =
      curvatureDivergenceVariation (fun i ↦ (0, stdOrthonormalBasis ℝ E i)) A B (s, x) (0, v)

variable {J I : Set ℝ}

theorem isLinearizedYangMillsHeatFlow_def {A B : ℝ × E → ℝ × E →L[ℝ] 𝔸} :
    IsLinearizedYangMillsHeatFlow J A B ↔
      ContDiffOn ℝ ∞ B (J ×ˢ univ) ∧ ∀ s ∈ interior J, ∀ x v : E,
        curvatureVariation A B (s, x) (1, 0) (0, v) =
          curvatureDivergenceVariation (fun i ↦ (0, stdOrthonormalBasis ℝ E i)) A B (s, x)
            (0, v) :=
  Iff.rfl

/-- A covariant Yang–Mills heat flow is a solution of `F_{sv} = D^ℓ F_{ℓv}` on `J × E`, for every
orthonormal basis of `E` and for all space-time vectors `v`. -/
theorem isCovariantYangMillsHeatFlow_iff (b : OrthonormalBasis ι ℝ E)
    {A : ℝ × E → ℝ × E →L[ℝ] 𝔸} :
    IsCovariantYangMillsHeatFlow J A ↔
      IsYangMillsHeatFlowOn (J ×ˢ univ) (1, 0) (fun i ↦ (0, b i)) A := by
  have h := isYangMillsHeatFlowOn_comp_orthonormalBasis_iff (U := J ×ˢ univ) (σ := (1, 0))
    (A := A) (stdOrthonormalBasis ℝ E) b (LinearMap.inr ℝ ℝ E)
  simp only [LinearMap.inr_apply] at h
  rw [← h, isYangMillsHeatFlowOn_prod_iff]
  simp only [IsCovariantYangMillsHeatFlow, interior_prod_eq, interior_univ, mem_prod, mem_univ,
    and_true, Prod.forall]
  exact and_congr_right fun _ ↦ ⟨fun h s x hs ↦ h s hs x, fun h s hs x ↦ h s x hs⟩

/-- A dynamic Yang–Mills heat flow is a solution of `F_{sv} = D^ℓ F_{ℓv}` on `J × I × E`, for every
orthonormal basis of the space `E` and for all vectors `v`. -/
theorem isDynamicYangMillsHeatFlow_iff (b : OrthonormalBasis ι ℝ E)
    {A : ℝ × ℝ × E → ℝ × ℝ × E →L[ℝ] 𝔸} :
    IsDynamicYangMillsHeatFlow J I A ↔
      IsYangMillsHeatFlowOn (J ×ˢ I ×ˢ univ) (1, 0) (fun i ↦ (0, 0, b i)) A := by
  have h := isYangMillsHeatFlowOn_comp_orthonormalBasis_iff (U := J ×ˢ I ×ˢ univ) (σ := (1, 0))
    (A := A) (stdOrthonormalBasis ℝ E) b (LinearMap.inr ℝ ℝ (ℝ × E) ∘ₗ LinearMap.inr ℝ ℝ E)
  simp only [LinearMap.comp_apply, LinearMap.inr_apply] at h
  rw [← h, isYangMillsHeatFlowOn_prod_iff (f := fun i ↦ (0, stdOrthonormalBasis ℝ E i))]
  simp only [IsDynamicYangMillsHeatFlow, interior_prod_eq, interior_univ, mem_prod, mem_univ,
    and_true]
  exact and_congr_right fun _ ↦ ⟨fun h z hz ↦ h z.1 hz.1 z.2.1 hz.2 z.2.2,
    fun h s hs t ht x ↦ h (s, t, x) ⟨hs, ht⟩⟩

/-- The covariant flow equation `F_{sj} = D^ℓ F_{ℓj}` at the interior times, for every orthonormal
basis of `E`. -/
theorem isCovariantYangMillsHeatFlow_iff_forall (b : OrthonormalBasis ι ℝ E)
    {A : ℝ × E → ℝ × E →L[ℝ] 𝔸} :
    IsCovariantYangMillsHeatFlow J A ↔
      ContDiffOn ℝ ∞ A (J ×ˢ univ) ∧ ∀ s ∈ interior J, ∀ x v : E,
        connectionCurvature ℝ A (s, x) (1, 0) (0, v) =
          curvatureDivergence (fun i ↦ (0, b i)) A (s, x) (0, v) := by
  rw [isCovariantYangMillsHeatFlow_iff b, isYangMillsHeatFlowOn_prod_iff]
  simp only [interior_prod_eq, interior_univ, mem_prod, mem_univ, and_true, Prod.forall]
  exact and_congr_right fun _ ↦ ⟨fun h s hs x ↦ h s x hs, fun h s x hs ↦ h s hs x⟩

/-- The dynamic flow equation `F_{sα} = D^ℓ F_{ℓα}` at the interior times, for `α = 0` and for the
space directions, for every orthonormal basis of the space `E`. -/
theorem isDynamicYangMillsHeatFlow_iff_forall (b : OrthonormalBasis ι ℝ E)
    {A : ℝ × ℝ × E → ℝ × ℝ × E →L[ℝ] 𝔸} :
    IsDynamicYangMillsHeatFlow J I A ↔
      ContDiffOn ℝ ∞ A (J ×ˢ I ×ˢ univ) ∧
        ∀ s ∈ interior J, ∀ t ∈ interior I, ∀ (x : E) (v : ℝ × E),
          connectionCurvature ℝ A (s, t, x) (1, 0) (0, v) =
            curvatureDivergence (fun i ↦ (0, 0, b i)) A (s, t, x) (0, v) := by
  rw [isDynamicYangMillsHeatFlow_iff b, isYangMillsHeatFlowOn_prod_iff (f := fun i ↦ (0, b i))]
  simp only [interior_prod_eq, interior_univ, mem_prod, mem_univ, and_true]
  exact and_congr_right fun _ ↦ ⟨fun h s hs t ht x ↦ h (s, t, x) ⟨hs, ht⟩,
    fun h z hz ↦ h z.1 hz.1 z.2.1 hz.2 z.2.2⟩

/-- The linearised Yang–Mills heat flow around a connection which is `C¹` at the interior times, for
every orthonormal basis of `E`. -/
theorem isLinearizedYangMillsHeatFlow_iff (b : OrthonormalBasis ι ℝ E)
    {A B : ℝ × E → ℝ × E →L[ℝ] 𝔸} (hA : ContDiffOn ℝ 1 A (interior J ×ˢ univ)) :
    IsLinearizedYangMillsHeatFlow J A B ↔
      ContDiffOn ℝ ∞ B (J ×ˢ univ) ∧ ∀ s ∈ interior J, ∀ x v : E,
        curvatureVariation A B (s, x) (1, 0) (0, v) =
          curvatureDivergenceVariation (fun i ↦ (0, b i)) A B (s, x) (0, v) := by
  rw [isLinearizedYangMillsHeatFlow_def]
  refine and_congr_right fun hB ↦ forall₂_congr fun s hs ↦ forall₂_congr fun x v ↦ ?_
  have hJ : J ×ˢ univ ∈ 𝓝 (s, x) :=
    prod_mem_nhds (mem_interior_iff_mem_nhds.1 hs) univ_mem
  have h := curvatureDivergenceVariation_comp_orthonormalBasis (stdOrthonormalBasis ℝ E) b
    (LinearMap.inr ℝ ℝ E)
    (hA.contDiffAt ((isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩))
    ((hB.contDiffAt hJ).of_le (by norm_cast)) (0, v)
  simp only [LinearMap.inr_apply] at h
  rw [h]

end Definitions

/-- The interior of the set of heat times `{s | c² s ∈ J}`. -/
private theorem interior_sq_mul_preimage {c : ℝ} (hc : c ≠ 0) (J : Set ℝ) :
    interior ((c ^ 2 * ·) ⁻¹' J) = (c ^ 2 * ·) ⁻¹' interior J :=
  ((Homeomorph.mulLeft₀ (c ^ 2) (pow_ne_zero 2 hc)).preimage_interior J).symm

/-! ### The covariant flow -/

namespace IsCovariantYangMillsHeatFlow

variable [FiniteDimensional ℝ E] {J : Set ℝ} {A A' : ℝ × E → ℝ × E →L[ℝ] 𝔸}

/-- A covariant Yang–Mills heat flow is smooth on `J × E`. -/
theorem contDiffOn (h : IsCovariantYangMillsHeatFlow J A) : ContDiffOn ℝ ∞ A (J ×ˢ univ) :=
  h.1

/-- A covariant Yang–Mills heat flow on `J × E` is one on `J' × E` for every subset `J'` of `J`. -/
theorem mono {J' : Set ℝ} (h : IsCovariantYangMillsHeatFlow J A) (hJ : J' ⊆ J) :
    IsCovariantYangMillsHeatFlow J' A :=
  ⟨h.1.mono (prod_mono_left hJ), fun s hs ↦ h.2 s (interior_mono hJ hs)⟩

/-- Being a covariant Yang–Mills heat flow on `J × E` depends only on the values of the connection
on `J × E`. -/
theorem congr (h : IsCovariantYangMillsHeatFlow J A) (hA : EqOn A' A (J ×ˢ univ)) :
    IsCovariantYangMillsHeatFlow J A' := by
  rw [isCovariantYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)] at h ⊢
  exact h.congr hA

/-- **Covariance of the covariant Yang–Mills heat flow** under gauge transformations `O(s, x)`: if
`A'` is smooth on `J × E` and equals `O·A` at the interior times, where `O` is `C²` with
invertible values, then `A'` is a covariant flow whenever `A` is. -/
theorem congr_gaugeAction [HasSummableGeomSeries 𝔸] {O : ℝ × E → 𝔸}
    (h : IsCovariantYangMillsHeatFlow J A) (hO : ContDiffOn ℝ 2 O (interior J ×ˢ univ))
    (hu : ∀ z ∈ interior J ×ˢ univ, IsUnit (O z)) (hA' : ContDiffOn ℝ ∞ A' (J ×ˢ univ))
    (hOA : EqOn A' (gaugeAction ℝ O A) (interior J ×ˢ univ)) :
    IsCovariantYangMillsHeatFlow J A' := by
  have hint : interior (J ×ˢ (univ : Set E)) = interior J ×ˢ univ := by
    rw [interior_prod_eq, interior_univ]
  rw [isCovariantYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)] at h ⊢
  exact h.congr_gaugeAction (hint ▸ hO) (hint ▸ hu) hA' (hint ▸ hOA)

/-- **The curvature equation of the covariant Yang–Mills heat flow**,
`D_sF_{vw} - D^ℓD_ℓF_{vw} = -2 ∑ ℓ, [F_{vℓ}, F_{wℓ}]` for all space-time vectors `v` and `w`. For
space directions this is the equation for `F_{ij}`, and for `v = (1, 0)` the equation for
`F_{si}`. -/
theorem connectionCovariantDerivative_connectionCurvature (h : IsCovariantYangMillsHeatFlow J A)
    (b : OrthonormalBasis ι ℝ E) {s : ℝ} (hs : s ∈ interior J) (x : E) (v w : ℝ × E) :
    connectionCovariantDerivative ℝ A (fun y ↦ connectionCurvature ℝ A y v w) (s, x) (1, 0) =
      connectionLaplacian (fun i ↦ (0, b i)) A (fun y ↦ connectionCurvature ℝ A y v w) (s, x) -
        2 • ∑ i, ⁅connectionCurvature ℝ A (s, x) v (0, b i),
          connectionCurvature ℝ A (s, x) w (0, b i)⁆ :=
  ((isCovariantYangMillsHeatFlow_iff b).1 h).connectionCovariantDerivative_connectionCurvature
    (by simpa [interior_prod_eq] using hs) v w

/-- **Parabolic scaling**: if `A` is a covariant Yang–Mills heat flow on `J × E`, then for `c ≠ 0`
so is the pullback of `A` under `(s, x) ↦ (c² s, c x)`, whose components are `c A_j(c² s, c x)`
and `c² A_s(c² s, c x)`, on `{s | c² s ∈ J}`. -/
theorem comp_smul_prodMap (h : IsCovariantYangMillsHeatFlow J A) {c : ℝ} (hc : c ≠ 0) :
    IsCovariantYangMillsHeatFlow ((c ^ 2 * ·) ⁻¹' J) fun z ↦ A (c ^ 2 * z.1, c • z.2) ∘L
      (c ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ E) := by
  have hint := interior_sq_mul_preimage hc J
  rw [isCovariantYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)] at h ⊢
  have h' := h.comp_affine (U' := ((c ^ 2 * ·) ⁻¹' J) ×ˢ univ) (σ' := (1, 0))
    (e' := fun i ↦ (0, stdOrthonormalBasis ℝ E i))
    ((c ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ E)) 0
    (fun z hz ↦ by simpa using hz) (fun z hz ↦ by simpa [interior_prod_eq, hint] using hz) c
    (by simp) (fun i ↦ by simp)
  simpa [Prod.map] using h'

end IsCovariantYangMillsHeatFlow

/-- **Stationary flows.** If a smooth connection `a` on `E` satisfies the Yang–Mills equation
`D^ℓ F_{ℓj} = 0`, then the connection on space-time with `A_j = a_j` and `A_s = 0` is a covariant
Yang–Mills heat flow. For flat connections see
`TauCeti.isCovariantYangMillsHeatFlow_comp_snd_of_connectionCurvature_eq_zero`. -/
theorem isCovariantYangMillsHeatFlow_comp_snd [FiniteDimensional ℝ E] {a : E → E →L[ℝ] 𝔸}
    (ha : ContDiff ℝ ∞ a) (b : OrthonormalBasis ι ℝ E)
    (h : ∀ x v, curvatureDivergence b a x v = 0) (J : Set ℝ) :
    IsCovariantYangMillsHeatFlow J fun z : ℝ × E ↦ a z.2 ∘L ContinuousLinearMap.snd ℝ ℝ E := by
  refine (isCovariantYangMillsHeatFlow_iff b).2
    ⟨((ha.comp contDiff_snd).clm_comp contDiff_const).contDiffOn, fun z _ v ↦ ?_⟩
  have h1 := connectionCurvature_comp_affine (A := a) (ContinuousLinearMap.snd ℝ ℝ E) 0 (z := z)
    (ha.differentiable (by simp) _) (1, 0) v
  have h2 := curvatureDivergence_comp_affine (A := a) (ContinuousLinearMap.snd ℝ ℝ E) 0 (z := z)
    (fun i ↦ (0, b i)) (ha.contDiffAt.of_le (by norm_cast)) v
  simp only [add_zero, coe_snd', map_zero, zero_apply] at h1 h2
  rw [h1, h2]
  exact (h _ _).symm

/-- **Flat connections are stationary**: if a smooth connection `a` on `E` has vanishing curvature,
then the connection on space-time with `A_j = a_j` and `A_s = 0` is a covariant Yang–Mills heat
flow. -/
theorem isCovariantYangMillsHeatFlow_comp_snd_of_connectionCurvature_eq_zero
    [FiniteDimensional ℝ E] {a : E → E →L[ℝ] 𝔸} (ha : ContDiff ℝ ∞ a)
    (h : connectionCurvature ℝ a = 0) (J : Set ℝ) :
    IsCovariantYangMillsHeatFlow J fun z : ℝ × E ↦ a z.2 ∘L ContinuousLinearMap.snd ℝ ℝ E :=
  isCovariantYangMillsHeatFlow_comp_snd ha (stdOrthonormalBasis ℝ E) (fun _ ↦
    curvatureDivergence_eq_zero_of_connectionCurvature_eventuallyEq_zero (.of_eq h)) J

/-! ### The linearised flow -/

namespace IsLinearizedYangMillsHeatFlow

variable [FiniteDimensional ℝ E] {J : Set ℝ} {A A' B B' : ℝ × E → ℝ × E →L[ℝ] 𝔸}

/-- A solution of the linearised Yang–Mills heat flow is smooth on `J × E`. -/
theorem contDiffOn (h : IsLinearizedYangMillsHeatFlow J A B) : ContDiffOn ℝ ∞ B (J ×ˢ univ) :=
  h.1

/-- A solution of the linearised Yang–Mills heat flow on `J × E` is one on `J' × E` for every subset
`J'` of `J`. -/
theorem mono {J' : Set ℝ} (h : IsLinearizedYangMillsHeatFlow J A B) (hJ : J' ⊆ J) :
    IsLinearizedYangMillsHeatFlow J' A B :=
  ⟨h.1.mono (prod_mono_left hJ), fun s hs ↦ h.2 s (interior_mono hJ hs)⟩

/-- Solving the linearised Yang–Mills heat flow on `J × E` depends only on the values of the
one-form on `J × E` and on those of the connection at the interior times. -/
theorem congr (h : IsLinearizedYangMillsHeatFlow J A B) (hA : EqOn A' A (interior J ×ˢ univ))
    (hB : EqOn B' B (J ×ˢ univ)) : IsLinearizedYangMillsHeatFlow J A' B' := by
  refine ⟨h.1.congr hB, fun s hs x v ↦ ?_⟩
  have hz : interior J ×ˢ univ ∈ 𝓝 (s, x) :=
    (isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩
  have hAz : A' =ᶠ[𝓝 (s, x)] A := hA.eventuallyEq_of_mem hz
  have hBz : B' =ᶠ[𝓝 (s, x)] B := (hB.mono (prod_mono_left interior_subset)).eventuallyEq_of_mem hz
  rw [curvatureVariation_congr hAz.self_of_nhds hBz, hAz.curvatureDivergenceVariation_eq hBz,
    h.2 s hs x v]

/-! The solutions of the linearised flow around a connection form a vector space. -/

/-- The zero one-form solves the linearised Yang–Mills heat flow. -/
theorem zero (J : Set ℝ) (A : ℝ × E → ℝ × E →L[ℝ] 𝔸) :
    IsLinearizedYangMillsHeatFlow J A fun _ ↦ 0 :=
  ⟨contDiffOn_const, fun _ _ _ _ ↦ by
    rw [curvatureVariation_zero, curvatureDivergenceVariation_zero]⟩

theorem neg (h : IsLinearizedYangMillsHeatFlow J A B) :
    IsLinearizedYangMillsHeatFlow J A fun z ↦ -B z :=
  ⟨h.1.neg, fun s hs x v ↦ by
    rw [curvatureVariation_neg, curvatureDivergenceVariation_neg, h.2 s hs x v]⟩

theorem const_smul (c : ℝ) (h : IsLinearizedYangMillsHeatFlow J A B) :
    IsLinearizedYangMillsHeatFlow J A fun z ↦ c • B z :=
  ⟨h.1.const_smul c, fun s hs x v ↦ by
    rw [curvatureVariation_const_smul, curvatureDivergenceVariation_const_smul, h.2 s hs x v]⟩

theorem add (hA : ContDiffOn ℝ 1 A (interior J ×ˢ univ)) (h : IsLinearizedYangMillsHeatFlow J A B)
    (h' : IsLinearizedYangMillsHeatFlow J A B') :
    IsLinearizedYangMillsHeatFlow J A fun z ↦ B z + B' z := by
  refine ⟨h.1.add h'.1, fun s hs x v ↦ ?_⟩
  have hz : interior J ×ˢ univ ∈ 𝓝 (s, x) :=
    (isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩
  have hz' : J ×ˢ univ ∈ 𝓝 (s, x) := mem_of_superset hz (prod_mono_left interior_subset)
  have hB : ContDiffAt ℝ 2 B (s, x) := (h.1.contDiffAt hz').of_le (by norm_cast)
  have hB' : ContDiffAt ℝ 2 B' (s, x) := (h'.1.contDiffAt hz').of_le (by norm_cast)
  rw [curvatureVariation_add (hB.differentiableAt two_ne_zero) (hB'.differentiableAt two_ne_zero),
    curvatureDivergenceVariation_add (hA.contDiffAt hz) hB hB', h.2 s hs x v, h'.2 s hs x v]

theorem sub (hA : ContDiffOn ℝ 1 A (interior J ×ˢ univ)) (h : IsLinearizedYangMillsHeatFlow J A B)
    (h' : IsLinearizedYangMillsHeatFlow J A B') :
    IsLinearizedYangMillsHeatFlow J A fun z ↦ B z - B' z := by
  simpa only [sub_eq_add_neg] using h.add hA h'.neg

/-- **Parabolic scaling of the linearised flow**: if `B` solves the linearised Yang–Mills heat flow
around `A` on `J × E`, then for `c ≠ 0` the pullback of `B` under `(s, x) ↦ (c² s, c x)` solves it
around the pullback of `A`, on `{s | c² s ∈ J}`. -/
theorem comp_smul_prodMap (h : IsLinearizedYangMillsHeatFlow J A B)
    (hA : ContDiffOn ℝ 1 A (interior J ×ˢ univ)) {c : ℝ} (hc : c ≠ 0) :
    IsLinearizedYangMillsHeatFlow ((c ^ 2 * ·) ⁻¹' J)
      (fun z ↦ A (c ^ 2 * z.1, c • z.2) ∘L
        (c ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ E))
      fun z ↦ B (c ^ 2 * z.1, c • z.2) ∘L
        (c ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ E) := by
  set L := (c ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ E)
  have hL (z : ℝ × E) : (c ^ 2 * z.1, c • z.2) = L z + 0 := by simp [L, Prod.map]
  have hLσ : L (1, 0) = c ^ 2 • (1, 0) := by simp [L]
  have hLv (v : E) : L (0, v) = c • (0, v) := by simp [L]
  simp only [hL]
  refine ⟨(h.1.comp (L.contDiff.add contDiff_const).contDiffOn fun z hz ↦ ?_).clm_comp
    contDiffOn_const, fun s hs x v ↦ ?_⟩
  · have hz' : (c ^ 2 * z.1, c • z.2) ∈ J ×ˢ (univ : Set E) := ⟨hz.1, mem_univ _⟩
    rwa [hL] at hz'
  rw [interior_sq_mul_preimage hc] at hs
  have hz : interior J ×ˢ univ ∈ 𝓝 (L (s, x) + 0) := by
    rw [← hL]
    exact (isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩
  have hB : ContDiffAt ℝ 2 B (L (s, x) + 0) := (h.1.contDiffAt
    (mem_of_superset hz (prod_mono_left interior_subset))).of_le (by norm_cast)
  rw [curvatureVariation_comp_affine L 0 (hB.differentiableAt two_ne_zero),
    curvatureDivergenceVariation_comp_affine L 0 _ (hA.contDiffAt hz) hB, ← hL]
  simp only [hLσ, hLv, curvatureVariation_smul_left, curvatureVariation_smul_right,
    curvatureDivergenceVariation_smul_right, curvatureDivergenceVariation_smul_family,
    h.2 (c ^ 2 * s) hs, smul_comm c (c ^ 2)]

/-- **Covariance of the linearised Yang–Mills heat flow** under gauge transformations `O(s, x)`: if
`B` solves the linearised flow around `A`, then `Ad(O) B` solves it around `O·A`. As in
`TauCeti.IsCovariantYangMillsHeatFlow.congr_gaugeAction`, the new connection `A'` and the new
one-form `B'` are only required to be equal to these at the interior times. -/
theorem congr_gaugeAction [HasSummableGeomSeries 𝔸] {O : ℝ × E → 𝔸}
    (h : IsLinearizedYangMillsHeatFlow J A B) (hA : ContDiffOn ℝ 1 A (interior J ×ˢ univ))
    (hO : ContDiffOn ℝ 2 O (interior J ×ˢ univ)) (hu : ∀ z ∈ interior J ×ˢ univ, IsUnit (O z))
    (hB' : ContDiffOn ℝ ∞ B' (J ×ˢ univ))
    (hOA : EqOn A' (gaugeAction ℝ O A) (interior J ×ˢ univ))
    (hOB : EqOn B' (fun z ↦ mulLeftRight ℝ 𝔸 (O z) (O z)⁻¹ʳ ∘L B z) (interior J ×ˢ univ)) :
    IsLinearizedYangMillsHeatFlow J A' B' := by
  refine ⟨hB', fun s hs x v ↦ ?_⟩
  have hz : interior J ×ˢ univ ∈ 𝓝 (s, x) :=
    (isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩
  have hOz : ContDiffAt ℝ 2 O (s, x) := hO.contDiffAt hz
  have hux : IsUnit (O (s, x)) := hu _ ⟨hs, mem_univ x⟩
  have hBz : ContDiffAt ℝ 2 B (s, x) :=
    (h.1.contDiffAt (mem_of_superset hz (prod_mono_left interior_subset))).of_le (by norm_cast)
  have hAev := hOA.eventuallyEq_of_mem hz
  have hBev := hOB.eventuallyEq_of_mem hz
  rw [curvatureVariation_congr hAev.self_of_nhds hBev, hAev.curvatureDivergenceVariation_eq hBev,
    curvatureVariation_gaugeAction (hOz.differentiableAt two_ne_zero) hux
      (hBz.differentiableAt two_ne_zero),
    curvatureDivergenceVariation_gaugeAction hOz hux (hA.contDiffAt hz) hBz, h.2 s hs x v]

/-- **Linearised gauge invariance**: if `B` solves the linearised flow around a covariant Yang–Mills
heat flow `A` and `C` is a `C³` function, then `B - D C` solves it too. As in
`TauCeti.IsCovariantYangMillsHeatFlow.congr_gaugeAction`, the new one-form `B'` is smooth on `J × E`
and is equal to `B - D C` at the interior times. -/
theorem congr_sub_connectionCovariantDerivative {C : ℝ × E → 𝔸}
    (h : IsLinearizedYangMillsHeatFlow J A B) (hA : IsCovariantYangMillsHeatFlow J A)
    (hC : ContDiffOn ℝ 3 C (interior J ×ˢ univ)) (hB' : ContDiffOn ℝ ∞ B' (J ×ˢ univ))
    (hBC : EqOn B' (fun z ↦ B z - connectionCovariantDerivative ℝ A C z)
      (interior J ×ˢ univ)) :
    IsLinearizedYangMillsHeatFlow J A B' := by
  refine ⟨hB', fun s hs x v ↦ ?_⟩
  have hz : interior J ×ˢ univ ∈ 𝓝 (s, x) :=
    (isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩
  have hz' : J ×ˢ univ ∈ 𝓝 (s, x) := mem_of_superset hz (prod_mono_left interior_subset)
  have hAz : ContDiffAt ℝ 2 A (s, x) := (hA.1.contDiffAt hz').of_le (by norm_cast)
  have hBz : ContDiffAt ℝ 2 B (s, x) := (h.1.contDiffAt hz').of_le (by norm_cast)
  have hCz : ContDiffAt ℝ 3 C (s, x) := hC.contDiffAt hz
  have hDC : ContDiffAt ℝ 2 (connectionCovariantDerivative ℝ A C) (s, x) :=
    hAz.connectionCovariantDerivative hCz (by norm_num)
  have hev : B' =ᶠ[𝓝 (s, x)] fun z ↦ B z - connectionCovariantDerivative ℝ A C z :=
    hBC.eventuallyEq_of_mem hz
  rw [curvatureVariation_congr rfl hev, (EventuallyEq.refl _ A).curvatureDivergenceVariation_eq hev,
    curvatureVariation_sub (hBz.differentiableAt two_ne_zero) (hDC.differentiableAt two_ne_zero),
    curvatureDivergenceVariation_sub (hAz.of_le (by norm_num)) hBz hDC,
    curvatureVariation_connectionCovariantDerivative (hAz.differentiableAt two_ne_zero)
      (hCz.of_le (by norm_num)),
    curvatureDivergenceVariation_connectionCovariantDerivative hAz (hCz.of_le (by norm_num)),
    h.2 s hs x v, hA.2 s hs x v]

end IsLinearizedYangMillsHeatFlow

/-! ### The dynamic flow -/

namespace IsDynamicYangMillsHeatFlow

variable [FiniteDimensional ℝ E] {J I : Set ℝ} {A A' : ℝ × ℝ × E → ℝ × ℝ × E →L[ℝ] 𝔸}

/-- A dynamic Yang–Mills heat flow is smooth on `J × I × E`. -/
theorem contDiffOn (h : IsDynamicYangMillsHeatFlow J I A) :
    ContDiffOn ℝ ∞ A (J ×ˢ I ×ˢ univ) :=
  h.1

/-- A dynamic Yang–Mills heat flow on `J × I × E` is one on `J' × I' × E` for all subsets `J'` of
`J` and `I'` of `I`. -/
theorem mono {J' I' : Set ℝ} (h : IsDynamicYangMillsHeatFlow J I A) (hJ : J' ⊆ J) (hI : I' ⊆ I) :
    IsDynamicYangMillsHeatFlow J' I' A :=
  ⟨h.1.mono (prod_mono hJ (prod_mono_left hI)), fun s hs t ht ↦
    h.2 s (interior_mono hJ hs) t (interior_mono hI ht)⟩

/-- Being a dynamic Yang–Mills heat flow on `J × I × E` depends only on the values of the connection
on `J × I × E`. -/
theorem congr (h : IsDynamicYangMillsHeatFlow J I A) (hA : EqOn A' A (J ×ˢ I ×ˢ univ)) :
    IsDynamicYangMillsHeatFlow J I A' := by
  rw [isDynamicYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)] at h ⊢
  exact h.congr hA

/-- **Covariance of the dynamic Yang–Mills heat flow** under gauge transformations `O(s, t, x)`: if
`A'` is smooth on `J × I × E` and equals `O·A` at the interior times, where `O` is `C²` with
invertible values, then `A'` is a dynamic flow whenever `A` is. -/
theorem congr_gaugeAction [HasSummableGeomSeries 𝔸] {O : ℝ × ℝ × E → 𝔸}
    (h : IsDynamicYangMillsHeatFlow J I A)
    (hO : ContDiffOn ℝ 2 O (interior J ×ˢ interior I ×ˢ univ))
    (hu : ∀ z ∈ interior J ×ˢ interior I ×ˢ univ, IsUnit (O z))
    (hA' : ContDiffOn ℝ ∞ A' (J ×ˢ I ×ˢ univ))
    (hOA : EqOn A' (gaugeAction ℝ O A) (interior J ×ˢ interior I ×ˢ univ)) :
    IsDynamicYangMillsHeatFlow J I A' := by
  have hint : interior (J ×ˢ I ×ˢ (univ : Set E)) = interior J ×ˢ interior I ×ˢ univ := by
    rw [interior_prod_eq, interior_prod_eq, interior_univ]
  rw [isDynamicYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)] at h ⊢
  exact h.congr_gaugeAction (hint ▸ hO) (hint ▸ hu) hA' (hint ▸ hOA)

/-- **The curvature equation of the dynamic Yang–Mills heat flow**,
`D_sF_{vw} - D^ℓD_ℓF_{vw} = -2 ∑ ℓ, [F_{vℓ}, F_{wℓ}]` for all vectors `v` and `w` of
`ℝ × ℝ × E`. For `v = (0, 1, 0)` this is the equation for `F_{0j}`. -/
theorem connectionCovariantDerivative_connectionCurvature (h : IsDynamicYangMillsHeatFlow J I A)
    (b : OrthonormalBasis ι ℝ E) {s t : ℝ} (hs : s ∈ interior J) (ht : t ∈ interior I) (x : E)
    (v w : ℝ × ℝ × E) :
    connectionCovariantDerivative ℝ A (fun y ↦ connectionCurvature ℝ A y v w) (s, t, x) (1, 0) =
      connectionLaplacian (fun i ↦ (0, 0, b i)) A (fun y ↦ connectionCurvature ℝ A y v w)
          (s, t, x) -
        2 • ∑ i, ⁅connectionCurvature ℝ A (s, t, x) v (0, 0, b i),
          connectionCurvature ℝ A (s, t, x) w (0, 0, b i)⁆ :=
  ((isDynamicYangMillsHeatFlow_iff b).1 h).connectionCovariantDerivative_connectionCurvature
    (by simpa [interior_prod_eq] using ⟨hs, ht⟩) v w

/-- At a fixed interior dynamic time `t`, a dynamic Yang–Mills heat flow restricts to a covariant
one. -/
theorem isCovariantYangMillsHeatFlow (h : IsDynamicYangMillsHeatFlow J I A) {t : ℝ}
    (ht : t ∈ interior I) :
    IsCovariantYangMillsHeatFlow J fun z ↦
      A (z.1, t, z.2) ∘L (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E) := by
  set i := (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E)
  have hi (z : ℝ × E) : i z = (z.1, 0, z.2) := by simp [i, Prod.map]
  rw [isCovariantYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)]
  have h' := ((isDynamicYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)).1 h).comp_affine
    (U' := J ×ˢ univ) (σ' := (1, 0)) (e' := fun ℓ ↦ (0, stdOrthonormalBasis ℝ E ℓ))
    i (0, t, 0) (fun z hz ↦ by simpa [hi, interior_subset ht] using hz)
    (fun z hz ↦ by simpa [hi, interior_prod_eq, ht] using hz) 1 (by simp [hi])
    (fun ℓ ↦ by simp [hi])
  simpa [hi] using h'

/-- **The linearised flow from the dynamic flow**: at a fixed interior dynamic time `t`, the
one-form `B_j = F_{0j}`, `B_s = F_{0s}` of a dynamic Yang–Mills heat flow solves the linearised flow
around the covariant flow at time `t`. The statement is for the interior heat times, at which the
curvature is a derivative of the connection on `J × I × E`. -/
theorem isLinearizedYangMillsHeatFlow_connectionCurvature (h : IsDynamicYangMillsHeatFlow J I A)
    {t : ℝ} (ht : t ∈ interior I) :
    IsLinearizedYangMillsHeatFlow (interior J)
      (fun z ↦
        A (z.1, t, z.2) ∘L (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E))
      fun z ↦ connectionCurvature ℝ A (z.1, t, z.2) (0, 1, 0) ∘L
        (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E) := by
  set i := (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E)
  have hi (z : ℝ × E) : i z = (z.1, 0, z.2) := by simp [i, Prod.map]
  have h' := (isDynamicYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)).1 h
  have hφ (z : ℝ × E) : (z.1, t, z.2) = i z + (0, t, 0) := by simp [hi]
  have hint {z : ℝ × E} (hz : z.1 ∈ interior J) :
      i z + (0, t, 0) ∈ interior (J ×ˢ I ×ˢ univ) := by
    simpa [hi, interior_prod_eq, ht] using hz
  have hF {z : ℝ × ℝ × E} (hz : z ∈ interior (J ×ˢ I ×ˢ univ)) :
      ContDiffAt ℝ ∞ (fun y ↦ connectionCurvature ℝ A y (0, 1, 0)) z :=
    ((h'.contDiffAt hz).connectionCurvature (by simp)).clm_apply contDiffAt_const
  simp only [hφ]
  refine ⟨fun z hz ↦ (ContDiffAt.clm_comp ((hF (hint hz.1)).comp z
    (i.contDiff.contDiffAt.add contDiffAt_const))
      contDiffAt_const).contDiffWithinAt, fun s hs x v ↦ ?_⟩
  rw [interior_interior] at hs
  have hz := hint (z := (s, x)) hs
  have hA3 : ContDiffAt ℝ 3 A (i (s, x) + (0, t, 0)) :=
    (h'.contDiffAt hz).of_le (by norm_cast)
  have hB : ContDiffAt ℝ 2 (fun y ↦ connectionCurvature ℝ A y (0, 1, 0))
      (i (s, x) + (0, t, 0)) := (hF hz).of_le (by norm_cast)
  rw [curvatureVariation_comp_affine (B := fun y ↦ connectionCurvature ℝ A y (0, 1, 0)) _ _
      (hB.differentiableAt two_ne_zero),
    curvatureDivergenceVariation_comp_affine (B := fun y ↦ connectionCurvature ℝ A y (0, 1, 0)) _ _
      _ (hA3.of_le (by norm_num)) hB,
    curvatureVariation_connectionCurvature (hA3.of_le (by norm_num)),
    curvatureDivergenceVariation_connectionCurvature hA3]
  have hev : (fun y ↦ connectionCurvature ℝ A y (i (1, 0))
      (i (0, v))) =ᶠ[𝓝 (i (s, x) + (0, t, 0))]
      fun y ↦ curvatureDivergence
        (fun ℓ ↦ i (0, stdOrthonormalBasis ℝ E ℓ)) A y
        (i (0, v)) := by
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy
    exact h'.connectionCurvature_eq y hy _
  rw [connectionCovariantDerivative_congr rfl hev]

/-- **The derivative of a family of flows solves the linearised flow**: at a fixed interior dynamic
time `t`, the one-form `B = ∂_tA` along `(s, x)` solves the linearised flow around the covariant
flow at time `t`. Here `∂_tA_j = F_{0j} + D_jA_0`, which differs from `F_{0j}` by an infinitesimal
gauge transformation. -/
theorem isLinearizedYangMillsHeatFlow_fderiv (h : IsDynamicYangMillsHeatFlow J I A)
    {t : ℝ} (ht : t ∈ interior I) :
    IsLinearizedYangMillsHeatFlow (interior J)
      (fun z ↦
        A (z.1, t, z.2) ∘L (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E))
      fun z ↦ fderiv ℝ A (z.1, t, z.2) (0, 1, 0) ∘L
        (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E) := by
  set i := (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E)
  have hi (z : ℝ × E) : i z = (z.1, 0, z.2) := by simp [i, Prod.map]
  have h' := (isDynamicYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)).1 h
  have hφ (z : ℝ × E) : (z.1, t, z.2) = i z + (0, t, 0) := by simp [hi]
  have hA {z : ℝ × E} (hz : z ∈ interior J ×ˢ univ) :
      ContDiffAt ℝ ∞ A (i z + (0, t, 0)) :=
    h'.contDiffAt (by simpa [hi, interior_prod_eq, ht] using hz)
  have hφ' (z : ℝ × E) : ContDiffAt ℝ ∞ (fun z ↦ i z + (0, t, 0)) z :=
    i.contDiff.contDiffAt.add contDiffAt_const
  have hcov := h.isCovariantYangMillsHeatFlow ht
  refine (h.isLinearizedYangMillsHeatFlow_connectionCurvature ht
    ).congr_sub_connectionCovariantDerivative (C := fun z ↦ -A (z.1, t, z.2) (0, 1, 0))
      (hcov.mono interior_subset) ?_ ?_ ?_
  · simp only [hφ, interior_interior]
    exact fun z hz ↦ ((((hA hz).comp z (hφ' z)).clm_apply contDiffAt_const).neg.of_le
      (by norm_cast)).contDiffWithinAt
  · simp only [hφ]
    exact fun z hz ↦ (ContDiffAt.clm_comp ((((hA hz).fderiv_right (m := ∞) (by simp)).comp z
      (hφ' z)).clm_apply contDiffAt_const) contDiffAt_const).contDiffWithinAt
  · intro z hz
    rw [interior_interior] at hz
    have hAz := (hA hz).differentiableAt (by simp)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [hφ, connectionCovariantDerivative_neg, sub_neg_eq_add, add_apply, comp_apply]
    rw [connectionCovariantDerivative_comp_affine i (0, t, 0)
      (B := fun y ↦ A y (0, 1, 0)) (hAz.clm_apply (differentiableAt_const _)),
      connectionCurvature_apply_eq_fderiv_sub hAz, sub_add_cancel]

end IsDynamicYangMillsHeatFlow

end TauCeti
