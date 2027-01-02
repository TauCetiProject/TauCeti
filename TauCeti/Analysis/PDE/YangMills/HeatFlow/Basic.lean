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
`v = σ`, which follows from the others because `D^k D^ℓ F_{ℓk} = 0`. Similarly, the linearised flow
is an instance of one equation on a product `ℝ × W`, along a finite family of vectors of `W`
(`TauCeti.IsLinearizedYangMillsHeatFlowOn`). As `A` is any connection there, the equation in the
flow direction does not follow from the others, and it is not imposed.

## Main definitions

* `TauCeti.IsYangMillsHeatFlowOn`: the equation `F_{σv} = D^ℓ F_{ℓv}` on a set.
* `TauCeti.IsLinearizedYangMillsHeatFlowOn`: its linearisation around a connection, on a subset of
  a product `ℝ × W`.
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
  of class `C²` depending on all variables, with corollaries for the
  covariant and the dynamic flow.
* `TauCeti.IsYangMillsHeatFlowOn.connectionCovariantDerivative_connectionCurvature`: the curvature
  equation `D_sF_{vw} = Δ_A F_{vw} - 2 ∑ ℓ, [F_{vℓ}, F_{wℓ}]` for all pairs of directions, that is
  for `F_{ij}`, `F_{si}` and, for the dynamic flow, `F_{0j}`.
* `TauCeti.IsYangMillsHeatFlowOn.comp_affine`,
  `TauCeti.IsLinearizedYangMillsHeatFlowOn.comp_affine`: pullback by affine maps, for the
  linearised flow around a connection that is differentiable in the interior. Special cases are
  `TauCeti.IsCovariantYangMillsHeatFlow.comp_smul_prodMap`, the invariance under
  `A_j ↦ λA_j(λ²s, λx)`, `A_s ↦ λ²A_s(λ²s, λx)` for `λ ≠ 0`,
  `TauCeti.IsLinearizedYangMillsHeatFlow.comp_smul_prodMap`, the same for the linearised flow, and
  the restriction of a dynamic flow to a fixed time `t`.
* `TauCeti.isCovariantYangMillsHeatFlow_comp_snd_of_curvatureDivergence_eq_zero`,
  `TauCeti.isCovariantYangMillsHeatFlow_comp_snd_of_connectionCurvature_eq_zero`: a smooth
  connection on `E` with `D^ℓ F_{ℓj} = 0`, in particular a flat one, is a stationary flow
  with `A_s = 0`.
* `TauCeti.IsLinearizedYangMillsHeatFlowOn.add`,
  `TauCeti.IsLinearizedYangMillsHeatFlowOn.const_smul`: the solutions of the linearised flow around
  a connection that is differentiable in the interior of the set form a vector space.
* `TauCeti.IsLinearizedYangMillsHeatFlowOn.congr_gaugeAction`: if `B` solves the linearised flow
  around `A`, then `Ad(O) B` solves it around `O·A`, for `A` differentiable and `O` of class `C²`
  with invertible values in the interior of the set.
* `TauCeti.IsLinearizedYangMillsHeatFlowOn.congr_sub_connectionCovariantDerivative`: the linearised
  gauge invariance `B ↦ B - D C` around a flow `A`, for functions `C` of class `C³`.
* `TauCeti.IsYangMillsHeatFlowOn.isLinearizedYangMillsHeatFlowOn_connectionCurvature`,
  `TauCeti.IsYangMillsHeatFlowOn.isLinearizedYangMillsHeatFlowOn_fderiv`: for every constant vector
  `u`, `B = F_{u ·}` and `B = ∂_uA` solve the linearised flow around a flow `A`. This is specialised
  to the covariant flow, and to the dynamic flow at a fixed time `t`, where `F_{0 ·}` and `∂_tA` are
  the case `u = ∂_t`.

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

/-- A Yang–Mills heat flow on `U` is smooth at the interior points of `U`. -/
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

/-- At an interior point, a Yang–Mills heat flow satisfies the linearised equation in every
infinitesimal gauge direction `B = D C` of a function `C` which is `C²` there. -/
theorem curvatureVariation_connectionCovariantDerivative_eq (h : IsYangMillsHeatFlowOn U σ e A)
    (hz : z ∈ interior U) {C : W → 𝔸} (hC : ContDiffAt ℝ 2 C z) (v : W) :
    curvatureVariation A (connectionCovariantDerivative ℝ A C) z σ v =
      curvatureDivergenceVariation e A (connectionCovariantDerivative ℝ A C) z v := by
  have hA : ContDiffAt ℝ 2 A z := (h.contDiffAt hz).of_le (by norm_cast)
  rw [curvatureVariation_connectionCovariantDerivative (hA.differentiableAt two_ne_zero) hC,
    curvatureDivergenceVariation_connectionCovariantDerivative hA hC, h.connectionCurvature_eq z hz]

/-- A Yang–Mills heat flow satisfies the linearised equation in the direction `B = F_{u ·}`, for
every constant vector `u`. -/
theorem curvatureVariation_connectionCurvature_eq (h : IsYangMillsHeatFlowOn U σ e A)
    (hz : z ∈ interior U) (u v : W) :
    curvatureVariation A (fun y ↦ connectionCurvature ℝ A y u) z σ v =
      curvatureDivergenceVariation e A (fun y ↦ connectionCurvature ℝ A y u) z v := by
  have hA : ContDiffAt ℝ 3 A z := (h.contDiffAt hz).of_le (by norm_cast)
  rw [curvatureVariation_connectionCurvature (hA.of_le (by norm_num)),
    curvatureDivergenceVariation_connectionCurvature hA, connectionCovariantDerivative_congr rfl
      (by filter_upwards [isOpen_interior.mem_nhds hz] with y hy
        using h.connectionCurvature_eq y hy v)]

/-- A Yang–Mills heat flow satisfies the linearised equation in the direction `B = ∂_uA`, for every
constant vector `u`. Here `∂_uA_v = F_{uv} + D_vA_u`, which differs from `F_{uv}` by an
infinitesimal gauge transformation. -/
theorem curvatureVariation_fderiv_eq (h : IsYangMillsHeatFlowOn U σ e A) (hz : z ∈ interior U)
    (u v : W) :
    curvatureVariation A (fun y ↦ fderiv ℝ A y u) z σ v =
      curvatureDivergenceVariation e A (fun y ↦ fderiv ℝ A y u) z v := by
  have hA : ContDiffAt ℝ 3 A z := (h.contDiffAt hz).of_le (by norm_cast)
  have hAu : ContDiffAt ℝ 3 (fun y ↦ A y u) z := hA.clm_apply contDiffAt_const
  have hF : ContDiffAt ℝ 2 (fun y ↦ connectionCurvature ℝ A y u) z :=
    (hA.connectionCurvature (by norm_num)).clm_apply contDiffAt_const
  have hD : ContDiffAt ℝ 2 (connectionCovariantDerivative ℝ A fun y ↦ A y u) z :=
    (hA.of_le (by norm_num)).connectionCovariantDerivative hAu (by norm_num)
  have hev : (fun y ↦ fderiv ℝ A y u) =ᶠ[𝓝 z] fun y ↦ connectionCurvature ℝ A y u +
      connectionCovariantDerivative ℝ A (fun y ↦ A y u) y := by
    filter_upwards [hA.eventually (by simp)] with y hy
    ext w
    rw [add_apply, connectionCurvature_apply_eq_fderiv_sub (hy.differentiableAt three_ne_zero),
      sub_add_cancel]
  rw [curvatureVariation_congr rfl hev, (EventuallyEq.refl _ A).curvatureDivergenceVariation_eq hev,
    curvatureVariation_add (hF.differentiableAt two_ne_zero) (hD.differentiableAt two_ne_zero),
    curvatureDivergenceVariation_add (hA.differentiableAt three_ne_zero) hF hD,
    h.curvatureVariation_connectionCurvature_eq hz,
    h.curvatureVariation_connectionCovariantDerivative_eq hz (hAu.of_le (by norm_num))]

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
vectors `e ℓ` which together with `σ` spans `W`. Then a connection `A`, smooth on `U`, is a
Yang–Mills heat flow on `U` as soon as `F_{σv} = D^ℓ F_{ℓv}` in the interior of `U` for `v ∈ H`: the
equation for `v = σ` reads `0 = D^ℓ F_{ℓσ}`, and `D^ℓ F_{σℓ} = D^ℓ D^k F_{kℓ} = 0`. -/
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

/-- On a product `ℝ × W`, for the flow direction `(1, 0)` and a family of vectors of `W`, a
Yang–Mills heat flow on `U` is a connection, smooth on `U`, with `F_{sv} = D^ℓ F_{ℓv}` in the
interior of `U` for `v ∈ W`. -/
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

/-! ### The linearised equation -/

/-- A one-form `B` on `ℝ × W`, smooth on `U`, solves the **linearised Yang–Mills heat flow** on `U`
around the connection `A`, along the finite family `f` of vectors of `W`, if
`D_sB_v - D_vB_s = ∑ ℓ, (D_{f ℓ}(D_{f ℓ}B_v - D_vB_{f ℓ}) + [B_{f ℓ}, F_{f ℓ, v}])` in the interior
of `U`, for all vectors `v` of `W`. -/
structure IsLinearizedYangMillsHeatFlowOn (U : Set (ℝ × W)) (f : ι → W)
    (A B : ℝ × W → ℝ × W →L[ℝ] 𝔸) : Prop where
  /-- The one-form is smooth on `U`. -/
  contDiffOn : ContDiffOn ℝ ∞ B U
  /-- The linearised flow equation. -/
  curvatureVariation_eq : ∀ z ∈ interior U, ∀ v : W,
    curvatureVariation A B z (1, 0) (0, v) =
      curvatureDivergenceVariation (fun i ↦ (0, f i)) A B z (0, v)

namespace IsLinearizedYangMillsHeatFlowOn

variable {U V : Set (ℝ × W)} {f : ι → W} {A A' B B' : ℝ × W → ℝ × W →L[ℝ] 𝔸} {z : ℝ × W}

/-- A solution of the linearised flow on `U` is smooth at the interior points of `U`. -/
theorem contDiffAt (h : IsLinearizedYangMillsHeatFlowOn U f A B) (hz : z ∈ interior U) :
    ContDiffAt ℝ ∞ B z :=
  h.contDiffOn.contDiffAt (mem_interior_iff_mem_nhds.1 hz)

/-- A solution of the linearised Yang–Mills heat flow on `U` is one on every subset of `U`. -/
theorem mono (h : IsLinearizedYangMillsHeatFlowOn U f A B) (hVU : V ⊆ U) :
    IsLinearizedYangMillsHeatFlowOn V f A B :=
  ⟨h.contDiffOn.mono hVU, fun z hz ↦ h.curvatureVariation_eq z (interior_mono hVU hz)⟩

/-- Solving the linearised Yang–Mills heat flow on `U` depends only on the values of the one-form on
`U` and on those of the connection in the interior of `U`. -/
theorem congr (h : IsLinearizedYangMillsHeatFlowOn U f A B) (hA : EqOn A' A (interior U))
    (hB : EqOn B' B U) : IsLinearizedYangMillsHeatFlowOn U f A' B' := by
  refine ⟨h.contDiffOn.congr hB, fun z hz v ↦ ?_⟩
  have hAz : A' =ᶠ[𝓝 z] A := hA.eventuallyEq_of_mem (isOpen_interior.mem_nhds hz)
  have hBz : B' =ᶠ[𝓝 z] B := hB.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hz)
  rw [curvatureVariation_congr hAz.self_of_nhds hBz, hAz.curvatureDivergenceVariation_eq hBz,
    h.curvatureVariation_eq z hz]

/-! The solutions of the linearised flow around a connection that is differentiable in the interior
of `U` form a vector space. -/

/-- The zero one-form solves the linearised Yang–Mills heat flow. -/
theorem zero (U : Set (ℝ × W)) (f : ι → W) (A : ℝ × W → ℝ × W →L[ℝ] 𝔸) :
    IsLinearizedYangMillsHeatFlowOn U f A fun _ ↦ 0 :=
  ⟨contDiffOn_const, fun _ _ _ ↦ by
    rw [curvatureVariation_zero, curvatureDivergenceVariation_zero]⟩

/-- If `B` solves the linearised Yang–Mills heat flow, so does `-B`. -/
theorem neg (h : IsLinearizedYangMillsHeatFlowOn U f A B) :
    IsLinearizedYangMillsHeatFlowOn U f A fun z ↦ -B z :=
  ⟨h.contDiffOn.neg, fun z hz v ↦ by
    rw [curvatureVariation_neg, curvatureDivergenceVariation_neg, h.curvatureVariation_eq z hz]⟩

/-- If `B` solves the linearised Yang–Mills heat flow, so does `c • B` for every real `c`. -/
theorem const_smul (c : ℝ) (h : IsLinearizedYangMillsHeatFlowOn U f A B) :
    IsLinearizedYangMillsHeatFlowOn U f A fun z ↦ c • B z :=
  ⟨h.contDiffOn.const_smul c, fun z hz v ↦ by
    rw [curvatureVariation_const_smul, curvatureDivergenceVariation_const_smul,
      h.curvatureVariation_eq z hz]⟩

/-- The sum of two solutions of the linearised Yang–Mills heat flow around `A` is a solution, if `A`
is differentiable in the interior of `U`. -/
theorem add (hA : DifferentiableOn ℝ A (interior U)) (h : IsLinearizedYangMillsHeatFlowOn U f A B)
    (h' : IsLinearizedYangMillsHeatFlowOn U f A B') :
    IsLinearizedYangMillsHeatFlowOn U f A fun z ↦ B z + B' z := by
  refine ⟨h.contDiffOn.add h'.contDiffOn, fun z hz v ↦ ?_⟩
  have hB : ContDiffAt ℝ 2 B z := (h.contDiffAt hz).of_le (by norm_cast)
  have hB' : ContDiffAt ℝ 2 B' z := (h'.contDiffAt hz).of_le (by norm_cast)
  rw [curvatureVariation_add (hB.differentiableAt two_ne_zero) (hB'.differentiableAt two_ne_zero),
    curvatureDivergenceVariation_add (hA.differentiableAt (isOpen_interior.mem_nhds hz)) hB hB',
    h.curvatureVariation_eq z hz, h'.curvatureVariation_eq z hz]

/-- The difference of two solutions of the linearised Yang–Mills heat flow around `A` is a solution,
if `A` is differentiable in the interior of `U`. -/
theorem sub (hA : DifferentiableOn ℝ A (interior U)) (h : IsLinearizedYangMillsHeatFlowOn U f A B)
    (h' : IsLinearizedYangMillsHeatFlowOn U f A B') :
    IsLinearizedYangMillsHeatFlowOn U f A fun z ↦ B z - B' z := by
  simpa only [sub_eq_add_neg] using h.add hA h'.neg

/-- **Affine changes of variables in the linearised flow.** Let `φ z = L z + b` map `U'` into `U`
and the interior of `U'` into that of `U`, where `L (1, 0) = (c², 0)`, `L (0, v) = (0, M v)` and
`M (f' ℓ) = c (f ℓ)`. If `A` is differentiable in the interior of `U` and `B` solves the linearised
flow around `A` on `U` along `f`, then `φ^* B` solves it around `φ^* A` on `U'` along `f'`. -/
theorem comp_affine {U' : Set (ℝ × W')} {f' : ι → W'} {M : W' → W}
    (h : IsLinearizedYangMillsHeatFlowOn U f A B) (hA : DifferentiableOn ℝ A (interior U))
    (L : ℝ × W' →L[ℝ] ℝ × W) (b : ℝ × W) (hU : MapsTo (fun z ↦ L z + b) U' U)
    (hU' : MapsTo (fun z ↦ L z + b) (interior U') (interior U)) (c : ℝ)
    (hL : L (1, 0) = (c ^ 2, 0)) (hM : ∀ v, L (0, v) = (0, M v)) (hf : ∀ ℓ, M (f' ℓ) = c • f ℓ) :
    IsLinearizedYangMillsHeatFlowOn U' f' (fun z ↦ A (L z + b) ∘L L)
      fun z ↦ B (L z + b) ∘L L := by
  refine ⟨(h.contDiffOn.comp (L.contDiff.add contDiff_const).contDiffOn hU).clm_comp
    contDiffOn_const, fun z hz v ↦ ?_⟩
  have hB : ContDiffAt ℝ 2 B (L z + b) := (h.contDiffAt (hU' hz)).of_le (by norm_cast)
  have hc : ((c ^ 2, 0) : ℝ × W) = c ^ 2 • (1, 0) := by simp
  rw [curvatureVariation_comp_affine L b (hB.differentiableAt two_ne_zero),
    curvatureDivergenceVariation_comp_affine L b _
      (hA.differentiableAt (isOpen_interior.mem_nhds (hU' hz))) hB, hL, hM, hc,
    curvatureVariation_smul_left, h.curvatureVariation_eq _ (hU' hz),
    ← curvatureDivergenceVariation_smul_family]
  simp only [hM, hf, Prod.smul_mk, smul_zero]

/-- **Gauge covariance of the linearised Yang–Mills heat flow.** In the interior of `U`, let `A` be
differentiable, let `O` be `C²` with invertible values, and let `A'` be equal to `O·A` and `B'` to
`Ad(O) B`. If `B` solves the linearised flow around `A` on `U` and `B'` is smooth on `U`, then `B'`
solves the linearised flow around `A'` on `U`. -/
theorem congr_gaugeAction [HasSummableGeomSeries 𝔸] {O : ℝ × W → 𝔸}
    (h : IsLinearizedYangMillsHeatFlowOn U f A B) (hA : DifferentiableOn ℝ A (interior U))
    (hO : ContDiffOn ℝ 2 O (interior U)) (hu : ∀ z ∈ interior U, IsUnit (O z))
    (hB' : ContDiffOn ℝ ∞ B' U) (hOA : EqOn A' (gaugeAction ℝ O A) (interior U))
    (hOB : EqOn B' (fun z ↦ mulLeftRight ℝ 𝔸 (O z) (O z)⁻¹ʳ ∘L B z) (interior U)) :
    IsLinearizedYangMillsHeatFlowOn U f A' B' := by
  refine ⟨hB', fun z hz v ↦ ?_⟩
  have hU := isOpen_interior.mem_nhds hz
  have hOz : ContDiffAt ℝ 2 O z := hO.contDiffAt hU
  have hBz : ContDiffAt ℝ 2 B z := (h.contDiffAt hz).of_le (by norm_cast)
  have hAev := hOA.eventuallyEq_of_mem hU
  have hBev := hOB.eventuallyEq_of_mem hU
  rw [curvatureVariation_congr hAev.self_of_nhds hBev, hAev.curvatureDivergenceVariation_eq hBev,
    curvatureVariation_gaugeAction (hOz.differentiableAt two_ne_zero) (hu z hz)
      (hBz.differentiableAt two_ne_zero),
    curvatureDivergenceVariation_gaugeAction hOz (hu z hz) (hA.differentiableAt hU) hBz,
    h.curvatureVariation_eq z hz]

/-- **Linearised gauge invariance.** Let `B` solve the linearised flow around a Yang–Mills heat flow
`A` on `U`, and let `C` be a function which is `C³` in the interior of `U`. Then a one-form `B'`
smooth on `U` and equal to `B - D C` in the interior of `U` solves the linearised flow too. -/
theorem congr_sub_connectionCovariantDerivative {C : ℝ × W → 𝔸}
    (h : IsLinearizedYangMillsHeatFlowOn U f A B)
    (hA : IsYangMillsHeatFlowOn U (1, 0) (fun i ↦ (0, f i)) A)
    (hC : ContDiffOn ℝ 3 C (interior U)) (hB' : ContDiffOn ℝ ∞ B' U)
    (hBC : EqOn B' (fun z ↦ B z - connectionCovariantDerivative ℝ A C z) (interior U)) :
    IsLinearizedYangMillsHeatFlowOn U f A B' := by
  refine ⟨hB', fun z hz v ↦ ?_⟩
  have hU := isOpen_interior.mem_nhds hz
  have hAz : ContDiffAt ℝ 2 A z := (hA.contDiffAt hz).of_le (by norm_cast)
  have hBz : ContDiffAt ℝ 2 B z := (h.contDiffAt hz).of_le (by norm_cast)
  have hCz : ContDiffAt ℝ 3 C z := hC.contDiffAt hU
  have hDC : ContDiffAt ℝ 2 (connectionCovariantDerivative ℝ A C) z :=
    hAz.connectionCovariantDerivative hCz (by norm_num)
  have hev : B' =ᶠ[𝓝 z] fun z ↦ B z - connectionCovariantDerivative ℝ A C z :=
    hBC.eventuallyEq_of_mem hU
  rw [curvatureVariation_congr rfl hev, (EventuallyEq.refl _ A).curvatureDivergenceVariation_eq hev,
    curvatureVariation_sub (hBz.differentiableAt two_ne_zero) (hDC.differentiableAt two_ne_zero),
    curvatureDivergenceVariation_sub (hAz.differentiableAt two_ne_zero) hBz hDC,
    h.curvatureVariation_eq z hz,
    hA.curvatureVariation_connectionCovariantDerivative_eq hz (hCz.of_le (by norm_num))]

end IsLinearizedYangMillsHeatFlowOn

/-- **Independence of the orthonormal basis for the linearised flow.** Let `L` be a linear map from
a Euclidean space `E` to `W`. If `A` is differentiable in the interior of `U`, the linearised flow
equation around `A` on `U` along the family `L (b i)` is the same for all orthonormal bases `b` of
`E`. -/
theorem isLinearizedYangMillsHeatFlowOn_comp_orthonormalBasis_iff {ι' : Type*} [Fintype ι']
    {U : Set (ℝ × W)} {A B : ℝ × W → ℝ × W →L[ℝ] 𝔸} (b : OrthonormalBasis ι ℝ E)
    (b' : OrthonormalBasis ι' ℝ E) (L : E →ₗ[ℝ] W) (hA : DifferentiableOn ℝ A (interior U)) :
    IsLinearizedYangMillsHeatFlowOn U (fun i ↦ L (b i)) A B ↔
      IsLinearizedYangMillsHeatFlowOn U (fun i ↦ L (b' i)) A B := by
  have key (hB : ContDiffOn ℝ ∞ B U) {z : ℝ × W} (hz : z ∈ interior U) (v : W) :
      curvatureDivergenceVariation (fun i ↦ (0, L (b i))) A B z (0, v) =
        curvatureDivergenceVariation (fun i ↦ (0, L (b' i))) A B z (0, v) :=
    curvatureDivergenceVariation_comp_orthonormalBasis b b' (LinearMap.inr ℝ ℝ W ∘ₗ L)
      (hA.differentiableAt (isOpen_interior.mem_nhds hz))
      ((hB.contDiffAt (mem_interior_iff_mem_nhds.1 hz)).of_le (by norm_cast)) (0, v)
  exact ⟨fun ⟨hB, h⟩ ↦ ⟨hB, fun z hz v ↦ (h z hz v).trans (key hB hz v)⟩,
    fun ⟨hB, h⟩ ↦ ⟨hB, fun z hz v ↦ (h z hz v).trans (key hB hz v).symm⟩⟩

/-- **The curvature solves the linearised flow**: if `A` is a Yang–Mills heat flow on `U`, then for
every constant vector `u` the one-form `B = F_{u ·}` solves the linearised flow around `A`. The
statement is for the interior of `U`, where the curvature is a derivative of `A`. -/
theorem IsYangMillsHeatFlowOn.isLinearizedYangMillsHeatFlowOn_connectionCurvature
    {U : Set (ℝ × W)} {f : ι → W} {A : ℝ × W → ℝ × W →L[ℝ] 𝔸}
    (h : IsYangMillsHeatFlowOn U (1, 0) (fun i ↦ (0, f i)) A) (u : ℝ × W) :
    IsLinearizedYangMillsHeatFlowOn (interior U) f A fun z ↦ connectionCurvature ℝ A z u :=
  ⟨fun _ hz ↦ (((h.contDiffAt hz).connectionCurvature (m := ∞) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt,
    fun _ hz _ ↦ h.curvatureVariation_connectionCurvature_eq (interior_subset hz) u _⟩

/-- **The derivatives of a flow solve the linearised flow**: if `A` is a Yang–Mills heat flow on
`U`, then for every constant vector `u` the one-form `B = ∂_uA` solves the linearised flow around
`A` in the interior of `U`. -/
theorem IsYangMillsHeatFlowOn.isLinearizedYangMillsHeatFlowOn_fderiv
    {U : Set (ℝ × W)} {f : ι → W} {A : ℝ × W → ℝ × W →L[ℝ] 𝔸}
    (h : IsYangMillsHeatFlowOn U (1, 0) (fun i ↦ (0, f i)) A) (u : ℝ × W) :
    IsLinearizedYangMillsHeatFlowOn (interior U) f A fun z ↦ fderiv ℝ A z u :=
  ⟨fun _ hz ↦ (((h.contDiffAt hz).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt,
    fun _ hz _ ↦ h.curvatureVariation_fderiv_eq (interior_subset hz) u _⟩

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
of `J`. The sum is over an orthonormal basis of `E`, and does not depend on it if `A` is
differentiable at the interior times (`TauCeti.isLinearizedYangMillsHeatFlow_iff`). -/
abbrev IsLinearizedYangMillsHeatFlow (J : Set ℝ) (A B : ℝ × E → ℝ × E →L[ℝ] 𝔸) : Prop :=
  IsLinearizedYangMillsHeatFlowOn (J ×ˢ univ) (stdOrthonormalBasis ℝ E) A B

variable {J I : Set ℝ}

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

/-- A covariant Yang–Mills heat flow is a connection, smooth on `J × E`, which solves the flow
equation `F_{sj} = D^ℓ F_{ℓj}` at the interior times, for every orthonormal basis of `E`. -/
theorem isCovariantYangMillsHeatFlow_iff_forall (b : OrthonormalBasis ι ℝ E)
    {A : ℝ × E → ℝ × E →L[ℝ] 𝔸} :
    IsCovariantYangMillsHeatFlow J A ↔
      ContDiffOn ℝ ∞ A (J ×ˢ univ) ∧ ∀ s ∈ interior J, ∀ x v : E,
        connectionCurvature ℝ A (s, x) (1, 0) (0, v) =
          curvatureDivergence (fun i ↦ (0, b i)) A (s, x) (0, v) := by
  rw [isCovariantYangMillsHeatFlow_iff b, isYangMillsHeatFlowOn_prod_iff]
  simp only [interior_prod_eq, interior_univ, mem_prod, mem_univ, and_true, Prod.forall]
  exact and_congr_right fun _ ↦ ⟨fun h s hs x ↦ h s x hs, fun h s x hs ↦ h s hs x⟩

/-- A dynamic Yang–Mills heat flow is a connection, smooth on `J × I × E`, which solves the flow
equation `F_{sα} = D^ℓ F_{ℓα}` at the interior times, for `α = 0` and for the space directions, for
every orthonormal basis of the space `E`. -/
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

/-- The linearised Yang–Mills heat flow around a connection which is differentiable at the interior
times: the one-form is smooth on `J × E` and solves the equation at the interior times, for every
orthonormal basis of `E`. -/
theorem isLinearizedYangMillsHeatFlow_iff (b : OrthonormalBasis ι ℝ E)
    {A B : ℝ × E → ℝ × E →L[ℝ] 𝔸} (hA : DifferentiableOn ℝ A (interior J ×ˢ univ)) :
    IsLinearizedYangMillsHeatFlow J A B ↔
      ContDiffOn ℝ ∞ B (J ×ˢ univ) ∧ ∀ s ∈ interior J, ∀ x v : E,
        curvatureVariation A B (s, x) (1, 0) (0, v) =
          curvatureDivergenceVariation (fun i ↦ (0, b i)) A B (s, x) (0, v) := by
  have hint : interior (J ×ˢ (univ : Set E)) = interior J ×ˢ univ := by
    rw [interior_prod_eq, interior_univ]
  refine (isLinearizedYangMillsHeatFlowOn_comp_orthonormalBasis_iff (stdOrthonormalBasis ℝ E) b
    LinearMap.id (hint ▸ hA)).trans ⟨fun h ↦ ⟨h.contDiffOn, fun s hs x ↦
      h.curvatureVariation_eq (s, x) (hint ▸ ⟨hs, mem_univ x⟩)⟩,
        fun h ↦ ⟨h.1, fun z hz ↦ h.2 z.1 (hint ▸ hz).1 z.2⟩⟩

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
`A'` is smooth on `J × E`, and at the interior times `O` is `C²` with invertible values and `A'`
equals `O·A`, then `A'` is a covariant flow whenever `A` is. -/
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

/-- **The curvature of a covariant flow solves the linearised flow**: for every constant space-time
vector `u`, in particular for `F_{s ·}` and `F_{j ·}`, the one-form `B = F_{u ·}` solves the
linearised flow around `A` at the interior times. -/
theorem isLinearizedYangMillsHeatFlow_connectionCurvature (h : IsCovariantYangMillsHeatFlow J A)
    (u : ℝ × E) : IsLinearizedYangMillsHeatFlow (interior J) A fun z ↦
      connectionCurvature ℝ A z u := by
  simpa only [interior_prod_eq, interior_univ] using ((isCovariantYangMillsHeatFlow_iff
    (stdOrthonormalBasis ℝ E)).1 h).isLinearizedYangMillsHeatFlowOn_connectionCurvature u

/-- **The derivatives of a covariant flow solve the linearised flow**: for every constant space-time
vector `u`, the one-form `B = ∂_uA` solves the linearised flow around `A` at the interior times. -/
theorem isLinearizedYangMillsHeatFlow_fderiv (h : IsCovariantYangMillsHeatFlow J A) (u : ℝ × E) :
    IsLinearizedYangMillsHeatFlow (interior J) A fun z ↦ fderiv ℝ A z u := by
  simpa only [interior_prod_eq, interior_univ] using ((isCovariantYangMillsHeatFlow_iff
    (stdOrthonormalBasis ℝ E)).1 h).isLinearizedYangMillsHeatFlowOn_fderiv u

end IsCovariantYangMillsHeatFlow

/-- **Stationary flows.** If a smooth connection `a` on `E` satisfies the Yang–Mills equation
`D^ℓ F_{ℓj} = 0`, then the connection on space-time with `A_j = a_j` and `A_s = 0` is a covariant
Yang–Mills heat flow. For flat connections see
`TauCeti.isCovariantYangMillsHeatFlow_comp_snd_of_connectionCurvature_eq_zero`. -/
theorem isCovariantYangMillsHeatFlow_comp_snd_of_curvatureDivergence_eq_zero
    [FiniteDimensional ℝ E] {a : E → E →L[ℝ] 𝔸} (ha : ContDiff ℝ ∞ a)
    (b : OrthonormalBasis ι ℝ E) (h : ∀ x v, curvatureDivergence b a x v = 0) (J : Set ℝ) :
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
  isCovariantYangMillsHeatFlow_comp_snd_of_curvatureDivergence_eq_zero ha
    (stdOrthonormalBasis ℝ E) (fun _ ↦
      curvatureDivergence_eq_zero_of_connectionCurvature_eventuallyEq_zero (.of_eq h)) J

/-! ### The linearised flow -/

section Linearized

variable [FiniteDimensional ℝ E] {J I : Set ℝ}

/-- **Parabolic scaling of the linearised flow**: if `A` is differentiable at the interior times and
`B` solves the linearised Yang–Mills heat flow around `A` on `J × E`, then for `c ≠ 0` the pullback
of `B` under `(s, x) ↦ (c² s, c x)` solves it around the pullback of `A`, on `{s | c² s ∈ J}`. -/
theorem IsLinearizedYangMillsHeatFlow.comp_smul_prodMap {A B : ℝ × E → ℝ × E →L[ℝ] 𝔸}
    (h : IsLinearizedYangMillsHeatFlow J A B)
    (hA : DifferentiableOn ℝ A (interior J ×ˢ univ)) {c : ℝ} (hc : c ≠ 0) :
    IsLinearizedYangMillsHeatFlow ((c ^ 2 * ·) ⁻¹' J)
      (fun z ↦ A (c ^ 2 * z.1, c • z.2) ∘L
        (c ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ E))
      fun z ↦ B (c ^ 2 * z.1, c • z.2) ∘L
        (c ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ E) := by
  have hint := interior_sq_mul_preimage hc J
  have h' := h.comp_affine (U' := ((c ^ 2 * ·) ⁻¹' J) ×ˢ univ) (f' := stdOrthonormalBasis ℝ E)
    (M := (c • ·)) (by simpa [interior_prod_eq] using hA)
    ((c ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ E)) 0
    (fun z hz ↦ by simpa using hz) (fun z hz ↦ by simpa [interior_prod_eq, hint] using hz) c
    (by simp) (fun v ↦ by simp) (fun _ ↦ rfl)
  simpa [Prod.map] using h'

/-- **Restriction of the linearised flow to a fixed time `t`**: if `A` is differentiable at the
interior times and `B` solves the linearised flow around `A` on `J × I × E`, along an orthonormal
basis of `E`, then at a fixed interior time `t` of `I` the restriction of `B` to `J × E` solves it
around the restriction of `A`. -/
theorem IsLinearizedYangMillsHeatFlowOn.isLinearizedYangMillsHeatFlow_slice
    {A B : ℝ × ℝ × E → ℝ × ℝ × E →L[ℝ] 𝔸} (h : IsLinearizedYangMillsHeatFlowOn (J ×ˢ I ×ˢ univ)
      (fun i ↦ (0, stdOrthonormalBasis ℝ E i)) A B)
    (hA : DifferentiableOn ℝ A (interior J ×ˢ interior I ×ˢ univ)) {t : ℝ} (ht : t ∈ interior I) :
    IsLinearizedYangMillsHeatFlow J
      (fun z ↦
        A (z.1, t, z.2) ∘L (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E))
      fun z ↦ B (z.1, t, z.2) ∘L
        (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E) := by
  set i := (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E)
  have hi (z : ℝ × E) : i z = (z.1, 0, z.2) := by simp [i, Prod.map]
  have h' := h.comp_affine (U' := J ×ˢ univ) (f' := stdOrthonormalBasis ℝ E) (M := fun v ↦ (0, v))
    (by simpa [interior_prod_eq] using hA) i (0, t, 0)
    (fun z hz ↦ by simpa [hi, interior_subset ht] using hz)
    (fun z hz ↦ by simpa [hi, interior_prod_eq, ht] using hz) 1 (by simp [hi])
    (fun v ↦ by simp [hi]) (fun ℓ ↦ by simp)
  simpa [hi] using h'

end Linearized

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
`A'` is smooth on `J × I × E`, and at the interior times `O` is `C²` with invertible values and `A'`
equals `O·A`, then `A'` is a dynamic flow whenever `A` is. -/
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
theorem isCovariantYangMillsHeatFlow_slice (h : IsDynamicYangMillsHeatFlow J I A) {t : ℝ}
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
restriction of `B = F_{u ·}` solves the linearised flow around the covariant flow at time `t`, for
every constant vector `u`. For `u = (0, 1, 0)` this is `B_j = F_{0j}`, `B_s = F_{0s}`. The statement
is for the interior heat times, at which the curvature is a derivative of the connection on
`J × I × E`. -/
theorem isLinearizedYangMillsHeatFlow_connectionCurvature_slice
    (h : IsDynamicYangMillsHeatFlow J I A) {t : ℝ} (ht : t ∈ interior I) (u : ℝ × ℝ × E) :
    IsLinearizedYangMillsHeatFlow (interior J)
      (fun z ↦
        A (z.1, t, z.2) ∘L (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E))
      fun z ↦ connectionCurvature ℝ A (z.1, t, z.2) u ∘L
        (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h' := ((isDynamicYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)).1 h
    ).isLinearizedYangMillsHeatFlowOn_connectionCurvature
      (f := fun i ↦ (0, stdOrthonormalBasis ℝ E i)) u
  simp only [interior_prod_eq, interior_univ] at h'
  exact h'.isLinearizedYangMillsHeatFlow_slice ((h.contDiffOn.differentiableOn (by simp)).mono
    (prod_mono (interior_subset.trans interior_subset)
      (prod_mono_left (interior_subset.trans interior_subset)))) (by rwa [interior_interior])

/-- **The derivative of a family of flows solves the linearised flow**: at a fixed interior dynamic
time `t`, the restriction of `B = ∂_uA` solves the linearised flow around the covariant flow at time
`t`, for every constant vector `u`. For `u = (0, 1, 0)` this is `B = ∂_tA`. -/
theorem isLinearizedYangMillsHeatFlow_fderiv_slice (h : IsDynamicYangMillsHeatFlow J I A)
    {t : ℝ} (ht : t ∈ interior I) (u : ℝ × ℝ × E) :
    IsLinearizedYangMillsHeatFlow (interior J)
      (fun z ↦
        A (z.1, t, z.2) ∘L (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E))
      fun z ↦ fderiv ℝ A (z.1, t, z.2) u ∘L
        (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h' := ((isDynamicYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)).1 h
    ).isLinearizedYangMillsHeatFlowOn_fderiv (f := fun i ↦ (0, stdOrthonormalBasis ℝ E i)) u
  simp only [interior_prod_eq, interior_univ] at h'
  exact h'.isLinearizedYangMillsHeatFlow_slice ((h.contDiffOn.differentiableOn (by simp)).mono
    (prod_mono (interior_subset.trans interior_subset)
      (prod_mono_left (interior_subset.trans interior_subset)))) (by rwa [interior_interior])

end IsDynamicYangMillsHeatFlow

end TauCeti
