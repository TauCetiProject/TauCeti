/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.LocalManifold.Basic
public import TauCeti.Dynamics.HyperbolicSet.Basic
public import TauCeti.Geometry.Manifold.Riemannian.UniformCharts
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Dynamics.HadamardPerron.OrbitCharts
import TauCeti.Dynamics.HyperbolicSet.AdaptedMetric
import TauCeti.Dynamics.HyperbolicSet.Inverse
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.GraphPlaque
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Existence of local stable and unstable manifolds of hyperbolic sets

Let `Λ` be a hyperbolic set of a `C¹` diffeomorphism `f` of a Riemannian manifold without boundary,
with rate `λ`, and let `λ < λ' < 1`. For a metric adapted to the splitting `T_xM = E^s_x ⊕ E^u_x`
there are families of local stable manifolds, tangent to `E^s`, and of local unstable manifolds,
tangent to `E^u`, of one uniform size and with contraction rate `λ'`
(`TauCeti.HyperbolicSplitting.exists_isLocalStableManifoldFamily`,
`TauCeti.IsHyperbolicSet.exists_isLocalStableManifoldFamily`).

The proof writes `f⁻¹` in uniform charts along `Λ` (`TauCeti.Manifold.UniformCharts`), composed with
linear isometries from the tangent spaces with the adapted inner product to one Euclidean space `V`
which carry `E^s_x` to a subspace `U` depending only on its dimension. The derivatives at zero are
split linear maps, which expand `U` and contract its orthogonal complement, and on a small ball the
derivatives are uniformly close to them. So the Hadamard–Perron theorem over the permutation of `Λ`
given by `f⁻¹` applies, and its graphs give the local stable manifolds of `f`. The local unstable
manifolds are the local stable manifolds of `f⁻¹`.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
* V. Climenhaga and Ya. Pesin, *Hadamard–Perron theorems and effective hyperbolicity*,
  Theorem 11.1, *Ergodic Theory and Dynamical Systems*, 2016.
  [arXiv:1303.2375](https://arxiv.org/abs/1303.2375).
-/

public section

noncomputable section

open Bundle Filter Function Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

open HadamardPerron TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Isometry

variable [TopologicalSpace M] [ChartedSpace H M] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A linear isometry from a tangent space, with the inner product of a Riemannian metric `g`, to a
Euclidean space of the same dimension, which carries two orthogonal complementary subspaces to a
given subspace of the right dimension and its orthogonal complement. -/
private theorem exists_equiv_map_eq (g : RiemannianMetric (TangentSpace I : M → Type _)) {x : M}
    (hV : finrank ℝ E = finrank ℝ V) {P Q : Submodule ℝ (TangentSpace I x)} (hPQ : IsCompl P Q)
    (horth : ∀ v ∈ P, ∀ w ∈ Q, g.inner x v w = 0) {U : Submodule ℝ V}
    (hU : finrank ℝ P = finrank ℝ U) :
    ∃ L : TangentSpace I x ≃L[ℝ] V, (∀ v, ‖L v‖ = √(g.inner x v v)) ∧
      (∀ v, L v ∈ U ↔ v ∈ P) ∧ ∀ v, L v ∈ Uᗮ ↔ v ∈ Q := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨L, hL, hL'⟩ := P.exists_linearIsometryEquiv_map_eq (𝕜 := ℝ) hV hU
  have hQ : Q = Pᗮ := by
    refine eq_of_le_of_inf_le_of_sup_le (z := P) (fun w hw ↦ ?_) ?_ ?_
    · exact (Submodule.mem_orthogonal _ _).2 fun v hv ↦ horth v hv w hw
    · rw [inf_comm, P.inf_orthogonal_eq_bot]
      exact bot_le
    · rw [sup_comm Q, hPQ.sup_eq_top]
      exact le_top
  have hmem {S : Submodule ℝ (TangentSpace I x)} {T : Submodule ℝ V}
      (h : S.map (L.toLinearEquiv : TangentSpace I x →ₗ[ℝ] V) = T) (v : TangentSpace I x) :
      L v ∈ T ↔ v ∈ S := by
    rw [← h]
    exact ⟨fun ⟨w, hw, h⟩ ↦ L.injective h ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
  exact ⟨L.toContinuousLinearEquiv, fun v ↦ (L.norm_map v).trans
    (RiemannianMetric.norm_eq_sqrt_inner g x v), hmem hL, hmem (by rw [hQ, hL'])⟩

end Isometry

variable [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)} {Λ : Set M}

section Charts

variable (A : UniformCharts g Λ) (D : Λ → V ≃L[ℝ] E)

/-- The parametrisation around `x` by `V`: the inverse of the uniform chart at `x`, centred at `x`
and composed with the linear map `D x`. -/
private def param (x : Λ) (z : V) : M :=
  (extChartAt I (A.center x)).symm (extChartAt I (A.center x) (x : M) + D x z)

/-- The expression of a map `h` in the parametrisations around `x` and around `h x`. -/
private def paramMap {h : M → M} (hh : MapsTo h Λ Λ) (x : Λ) (z : V) : V :=
  (D ⟨h x, hh x.property⟩).symm (extChartAt I (A.center ⟨h x, hh x.property⟩) (h (param A D x z)) -
    extChartAt I (A.center ⟨h x, hh x.property⟩) (h x))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem param_zero (x : Λ) : param A D x 0 = x := by
  rw [param, _root_.map_zero, add_zero, (extChartAt I _).left_inv (A.mem_source x)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem paramMap_zero {h : M → M} (hh : MapsTo h Λ Λ) (x : Λ) :
    paramMap A D hh x 0 = 0 := by
  rw [paramMap, param_zero, sub_self, _root_.map_zero]

variable {A D} (hD : ∀ x z, ‖D x z‖ ≤ A.K * ‖z‖ ∧ ‖z‖ ≤ A.K * ‖D x z‖)
include hD

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem add_apply_mem_ball {x : Λ} {z : V} {ρ η : ℝ} (hz : z ∈ ball (0 : V) η)
    (hη : (A.K + 1) * η ≤ ρ) :
    extChartAt I (A.center x) (x : M) + D x z ∈ ball (extChartAt I (A.center x) (x : M)) ρ := by
  rw [mem_ball_iff_norm, add_sub_cancel_left]
  rw [mem_ball_zero_iff] at hz
  have hK := A.K.coe_nonneg
  nlinarith [(hD x z).1, norm_nonneg z]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The expressions of a `C¹` map in the parametrisations are `C¹` near zero, their values are
small and their derivatives are uniformly close to that at zero. -/
private theorem eventually_paramMap [I.Boundaryless] {h : M → M}
    (hh : ContMDiff I I 1 h) (hΛ : IsCompact Λ) (hmaps : MapsTo h Λ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x : Λ, ∀ z ∈ ball (0 : V) η,
      h (param A D x z) ∈ (extChartAt I (A.center ⟨h x, hmaps x.property⟩)).source ∧
      ContDiffAt ℝ 1 (paramMap A D hmaps x) z ∧ ‖paramMap A D hmaps x z‖ < ε ∧
      ‖fderiv ℝ (paramMap A D hmaps x) z - fderiv ℝ (paramMap A D hmaps x) 0‖ < ε := by
  have hK := A.K.coe_nonneg
  have hKpos : (0 : ℝ) < A.K + 1 := by positivity
  have hε' : 0 < ε / (A.K + 1) ^ 2 := by positivity
  obtain ⟨ρ, hρ, hρ₀⟩ :=
    ((A.eventually_transition hh hΛ hmaps hε').and self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT (div_pos hρ₀ hKpos)] with η hη x z hz
  have hηρ : (A.K + 1) * η ≤ ρ := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hKpos).1 hη.2).le
  set p := A.center x
  set q := A.center ⟨h x, hmaps x.property⟩
  set y : Λ := ⟨h x, hmaps x.property⟩
  set G : E → E := extChartAt I q ∘ h ∘ (extChartAt I p).symm
  have hDsymm (w : E) : ‖(D y).symm w‖ ≤ A.K * ‖w‖ := by simpa using (hD y ((D y).symm w)).2
  -- the derivative of the expression in `V` in terms of that in the charts
  have hderiv {z : V} (hz : z ∈ ball (0 : V) η) :
      ContDiffAt ℝ 1 (paramMap A D hmaps x) z ∧ fderiv ℝ (paramMap A D hmaps x) z =
        ((D y).symm : E →L[ℝ] V) ∘L fderiv ℝ G (extChartAt I p x + D x z) ∘L
          (D x : V →L[ℝ] E) := by
    have hG := (hρ x _ (add_apply_mem_ball hD hz hηρ)).2.2.1
    have hDx : HasFDerivAt (fun z ↦ extChartAt I p x + D x z) (D x : V →L[ℝ] E) z :=
      (D x).hasFDerivAt.const_add _
    refine ⟨(D y).symm.contDiff.contDiffAt.comp z ((hG.comp z
      (contDiffAt_const.add (D x).contDiff.contDiffAt)).sub contDiffAt_const), ?_⟩
    exact ((D y).symm.hasFDerivAt.comp z
      (((hG.differentiableAt one_ne_zero).hasFDerivAt.comp z hDx).sub_const _)).fderiv
  have h0 : (0 : V) ∈ ball (0 : V) η := mem_ball_self hη.1
  obtain ⟨-, hs, -, hval, hd⟩ := hρ x _ (add_apply_mem_ball hD hz hηρ)
  have hsmall : A.K * (ε / (A.K + 1) ^ 2) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hK hK]
  refine ⟨hs, (hderiv hz).1, ?_, ?_⟩
  · exact ((hDsymm _).trans (mul_le_mul_of_nonneg_left hval.le hK)).trans_lt hsmall
  · rw [(hderiv hz).2, (hderiv h0).2, _root_.map_zero, add_zero, ← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.sub_comp]
    refine lt_of_le_of_lt (b := A.K * (ε / (A.K + 1) ^ 2) * A.K)
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_) ?_
    · refine (hDsymm _).trans ?_
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK
      exact (ContinuousLinearMap.le_of_opNorm_le _ hd.le _).trans
        (mul_le_mul_of_nonneg_left (hD x w).1 hε'.le)
    · rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hK hK]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] hD in
/-- The derivative at zero of the expression of `h`: it is the differential of `h` at `x`, if the
maps `D x` are the differentials of the charts composed with isomorphisms `L x` from the tangent
spaces to `V`. -/
private theorem fderiv_paramMap_zero [I.Boundaryless] {h : M → M}
    (hh : ContMDiff I I 1 h) (hΛ : IsCompact Λ) (hmaps : MapsTo h Λ Λ)
    {L : ∀ x : Λ, TangentSpace I (x : M) ≃L[ℝ] V}
    (hL : ∀ x v, D x (L x v) = mvfderiv I (extChartAt I (A.center x)) (x : M) v) (x : Λ)
    (v : TangentSpace I (x : M)) :
    fderiv ℝ (paramMap A D hmaps x) 0 (L x v) =
      L ⟨h x, hmaps x.property⟩ (mfderiv I I h x v) := by
  obtain ⟨ρ, hρ, hρ₀⟩ :=
    ((A.eventually_transition hh hΛ hmaps one_pos).and self_mem_nhdsWithin).exists
  have hG := (hρ x _ (mem_ball_self hρ₀)).2.2.1.differentiableAt one_ne_zero
  have hDx : HasFDerivAt (fun z ↦ extChartAt I (A.center x) (x : M) + D x z) (D x : V →L[ℝ] E) 0 :=
    (D x).hasFDerivAt.const_add _
  have hG' : HasFDerivAt
      (extChartAt I (A.center ⟨h x, hmaps x.property⟩) ∘ h ∘ (extChartAt I (A.center x)).symm)
      (fderiv ℝ
        (extChartAt I (A.center ⟨h x, hmaps x.property⟩) ∘ h ∘ (extChartAt I (A.center x)).symm)
        (extChartAt I (A.center x) (x : M))) (extChartAt I (A.center x) (x : M) + D x 0) := by
    rw [_root_.map_zero, add_zero]
    exact hG.hasFDerivAt
  have hF : HasFDerivAt (paramMap A D hmaps x) _ 0 :=
    (D ⟨h x, hmaps x.property⟩).symm.hasFDerivAt.comp 0 ((hG'.comp 0 hDx).sub_const _)
  rw [hF.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hL, A.fderiv_transition_apply (hmaps x.property)
    (hh.mdifferentiable one_ne_zero _) hG, ContinuousLinearEquiv.symm_apply_eq, hL]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The affine maps `z ↦ ψ x + D x z`, where `ψ` is the chart at `x`, are bi-Lipschitz. -/
private theorem edist_add_apply_le (x : Λ) (a b : V) :
    edist (extChartAt I (A.center x) (x : M) + D x a) (extChartAt I (A.center x) (x : M) + D x b) ≤
        A.K * edist a b ∧
      edist a b ≤ A.K * edist (extChartAt I (A.center x) (x : M) + D x a)
        (extChartAt I (A.center x) (x : M) + D x b) := by
  have h := hD x (a - b)
  rw [edist_add_left, eDist_nnDist, eDist_nnDist, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa only [NNReal.coe_mul, coe_nnDist, dist_eq_norm, _root_.map_sub] using h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The parametrisations around the points of a set invariant under a `C¹` diffeomorphism `f` and
its inverse satisfy the conditions of `IsOrbitChart`. -/
private theorem exists_isOrbitChart [I.Boundaryless] {f : M ≃ₘ^1⟮I, I⟯ M}
    (hΛ : IsCompact Λ) (hf : MapsTo f.symm Λ Λ) (e : Equiv.Perm Λ)
    (he : ∀ x, e x = ⟨f.symm x, hf x.property⟩) :
    ∃ ρ : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), IsOrbitChart f.toEquiv e (fun x : Λ ↦ (x : M)) (param A D)
      (paramMap A D hf) (A.K ^ 2 + 1) ρ r := by
  have hK := A.K.coe_nonneg
  have hKpos : (0 : ℝ) < A.K + 1 := by positivity
  set ρ : ℝ := A.radius / (A.K + 1) with hρ
  have hρ₀ : 0 < ρ := div_pos A.radius_pos hKpos
  have hρK : (A.K + 1) * ρ ≤ A.radius := by rw [hρ, mul_div_cancel₀ _ hKpos.ne']
  have hρle : ρ ≤ A.radius := div_le_self A.radius_pos.le (by linarith)
  have hK₁ : (A.K : ℝ≥0∞) * A.K ≤ (A.K ^ 2 + 1 : ℝ≥0) := by
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, ← sq]
    exact le_add_of_nonneg_right zero_le_one
  refine ⟨ρ, ?_⟩
  filter_upwards [eventually_nhdsGT_zero_mul_left two_pos
    (eventually_paramMap hD f.symm.contMDiff hΛ hf hρ₀),
    Ioo_mem_nhdsGT (half_pos hρ₀)] with r hr hrρ
  refine ⟨hrρ.1, by linarith [hrρ.2], param_zero A D,
    fun x ↦ by rw [he, Diffeomorph.toEquiv_coe_symm],
    fun x a ha b hb ↦ ?_, fun x a ha b hb ↦ ?_, fun x y hy hy' ↦ ?_,
    fun x z hz ↦ mem_ball_zero_iff.2 (hr x z hz).2.2.1, fun x z hz ↦ ?_⟩
  · refine (A.edist_symm_le x _ (add_apply_mem_ball hD ha hρK) _
      (add_apply_mem_ball hD hb hρK)).trans ?_
    refine (mul_le_mul_right (edist_add_apply_le hD x a b).1 _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left hK₁ _
  · refine (edist_add_apply_le hD x a b).2.trans ((mul_le_mul_right (A.edist_le x _
      (add_apply_mem_ball hD ha hρK) _ (add_apply_mem_ball hD hb hρK)) _).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_left hK₁ _
  · obtain ⟨hys, hyd⟩ := A.edist_extChartAt_le x y
      (hy.trans_le (ENNReal.ofReal_le_ofReal hρle))
    set z : V := (D x).symm (extChartAt I (A.center x) y - extChartAt I (A.center x) (x : M))
    have hz : extChartAt I (A.center x) (x : M) + D x z = extChartAt I (A.center x) y := by
      rw [(D x).apply_symm_apply, add_sub_cancel]
    refine ⟨z, ?_, by rw [param, hz, (extChartAt I _).left_inv hys]⟩
    have h := (edist_add_apply_le hD x 0 z).2
    rw [hz, _root_.map_zero, add_zero] at h
    have h' : edist 0 z < ENNReal.ofReal ρ := by
      refine ((h.trans (mul_le_mul_right hyd _)).trans ?_).trans_lt hy'
      rw [← mul_assoc]
      exact mul_le_mul_left hK₁ _
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hρ₀] at h'
    exact mem_ball'.2 h'
  · -- the chart at `f⁻¹ x` is inverted by its inverse
    rw [he, Diffeomorph.toEquiv_coe_symm, param, paramMap, ContinuousLinearEquiv.apply_symm_apply,
      add_sub_cancel, (extChartAt I _).left_inv (hr x z hz).1]

end Charts

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section Plaques

variable (A : UniformCharts g Λ) {D : Λ → V ≃L[ℝ] E}
  {P : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))}
  {L : ∀ x : Λ, TangentSpace I (x : M) ≃L[ℝ] V} {U : Λ → Submodule ℝ V}

/-- The restriction of `L x` to `P x`, with values in `U x`. -/
private def restr (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ P x) (x : Λ) : P x →L[ℝ] U x :=
  ((L x : TangentSpace I (x : M) →L[ℝ] V) ∘L (P x).subtypeL).codRestrict (U x)
    fun v ↦ (hLP x v).2 v.property

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [FiniteDimensional ℝ V]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private theorem coe_restr (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ P x) (x : Λ) (v : P x) :
    (restr hLP x v : V) = L x v :=
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [FiniteDimensional ℝ V]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private theorem restr_injective (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ P x) (x : Λ) :
    Injective (restr hLP x) := fun _ _ h ↦
  Subtype.ext ((L x).injective (congrArg Subtype.val h))

/-- The splitting `V = U x ⊕ (U x)ᗮ`, followed by `D x`. -/
private def splitEquiv (D : Λ → V ≃L[ℝ] E) (U : Λ → Submodule ℝ V) (x : Λ) :
    (U x × (U x)ᗮ) ≃L[ℝ] E :=
  ((U x).prodEquivOfIsTopCompl (U x)ᗮ (U x).isTopCompl_orthogonal).trans (D x)

omit [FiniteDimensional ℝ E] [PseudoEMetricSpace M] in
private theorem splitEquiv_apply (x : Λ) (p : U x × (U x)ᗮ) :
    splitEquiv D U x p = D x (p.1 + p.2 : V) := by
  simp [splitEquiv]

/-- The parametrisation of the graph of `φ x` by `P x`. -/
private def plaqueMap (D : Λ → V ≃L[ℝ] E) (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ P x)
    (φ : ∀ x, U x → (U x)ᗮ) (x : Λ) (v : P x) : M :=
  graphPlaque I (A.center x) (x : M) (splitEquiv D U x) (φ x) (restr hLP x v)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private theorem plaqueMap_eq_param (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ P x)
    (φ : ∀ x, U x → (U x)ᗮ) (x : Λ) (v : P x) :
    plaqueMap A D hLP φ x v = param A D x (restr hLP x v + φ x (restr hLP x v) : V) := by
  rw [plaqueMap, graphPlaque_apply, graphPlaqueCoord_apply, splitEquiv_apply, param]

variable {A} {φ : ∀ x, U x → (U x)ᗮ} {r : ℝ}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The plaques of the parametrisations by `P x` are the plaques of the graphs in `V`. -/
private theorem localPlaque_plaqueMap (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ P x)
    (hLnorm : ∀ x v, ‖L x v‖ = √(g.inner x v v)) (x : Λ) {t : ℝ} (ht : t < r) :
    localPlaque g.toRiemannianMetric (plaqueMap A D hLP φ) x t =
      plaque r (param A D x) (φ x) t := by
  ext y
  rw [mem_localPlaque_iff, mem_plaque_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hn : ‖restr hLP x v‖ ≤ t := (hLnorm x v).trans_le hv
    refine ⟨_, mem_hadamardPerronGraph.2 ⟨restr hLP x v, hn.trans_lt ht, rfl⟩, ?_,
      (plaqueMap_eq_param A hLP φ x v).symm⟩
    rwa [(U x).orthogonalProjectionOnto_coe_add]
  · rintro ⟨z, hz, hzt, rfl⟩
    obtain ⟨u, -, rfl⟩ := mem_hadamardPerronGraph.1 hz
    rw [(U x).orthogonalProjectionOnto_coe_add] at hzt
    have hu : L x ((L x).symm u) = u := (L x).apply_symm_apply _
    have hres : restr hLP x ⟨(L x).symm u, (hLP x _).1 (by rw [hu]; exact u.property)⟩ = u :=
      Subtype.ext hu
    refine ⟨⟨(L x).symm u, (hLP x _).1 (by rw [hu]; exact u.property)⟩, ?_, ?_⟩
    · exact (hLnorm x _).ge.trans (by rw [hu]; exact hzt)
    · rw [plaqueMap_eq_param, hres]

variable [I.Boundaryless]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] in
/-- The coordinates of the graph of `φ x` over the open ball of radius `r` lie in the target of the
chart at `x`. -/
private theorem mapsTo_graphPlaqueCoord
    (hD : ∀ x z, ‖D x z‖ ≤ A.K * ‖z‖ ∧ ‖z‖ ≤ A.K * ‖D x z‖) (x : Λ)
    (hr : (A.K + 1) * (2 * r) ≤ A.radius) (hmaps : MapsTo (φ x) (ball 0 r) (ball 0 r)) :
    MapsTo (graphPlaqueCoord I (A.center x) (x : M) (splitEquiv D U x) (φ x)) (ball 0 r)
      (extChartAt I (A.center x)).target := fun u hu ↦ by
  rw [graphPlaqueCoord_apply, splitEquiv_apply]
  refine A.ball_subset_target x (add_apply_mem_ball hD (mem_ball_zero_iff.2 ?_) hr)
  have h := mem_ball_zero_iff.1 (hmaps hu)
  refine (norm_add_le _ _).trans_lt ?_
  rw [Submodule.norm_coe, Submodule.norm_coe]
  linarith [mem_ball_zero_iff.1 hu]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The parametrisation of the graph of `φ x` by `P x`, near a point of the open ball of radius `r`:
it is `C¹`, and its expression in the chart at `x` is a graph. -/
private theorem plaqueMap_spec (hD : ∀ x z, ‖D x z‖ ≤ A.K * ‖z‖ ∧ ‖z‖ ≤ A.K * ‖D x z‖)
    (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ P x) (x : Λ) (hr : (A.K + 1) * (2 * r) ≤ A.radius)
    (hφ : ContDiffOn ℝ 1 (φ x) (ball 0 r)) (hmaps : MapsTo (φ x) (ball 0 r) (ball 0 r)) {v : P x}
    (hv : ‖restr hLP x v‖ < r) :
    ContMDiffAt 𝓘(ℝ, P x) I 1 (plaqueMap A D hLP φ x) v ∧
      plaqueMap A D hLP φ x v ∈ (extChartAt I (A.center x)).source ∧
      extChartAt I (A.center x) (plaqueMap A D hLP φ x v) =
        extChartAt I (A.center x) (x : M) + D x (restr hLP x v + φ x (restr hLP x v) : V) := by
  have hball := mem_ball_zero_iff.2 hv
  have hcoord := mapsTo_graphPlaqueCoord hD x hr hmaps
  refine ⟨((contMDiffOn_graphPlaque hφ hcoord).contMDiffAt (isOpen_ball.mem_nhds hball)).comp v
    (restr hLP x).contMDiff.contMDiffAt, ?_, ?_⟩
  · rw [plaqueMap, graphPlaque_apply]
    exact (extChartAt I _).map_target (hcoord hball)
  · rw [plaqueMap, extChartAt_graphPlaque hcoord hball, graphPlaqueCoord_apply, splitEquiv_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The parametrisation of the graph of `φ x` by `P x` is injective on the open ball of radius
`r`. -/
private theorem injOn_plaqueMap
    (hD : ∀ x z, ‖D x z‖ ≤ A.K * ‖z‖ ∧ ‖z‖ ≤ A.K * ‖D x z‖)
    (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ P x) (x : Λ) (hr : (A.K + 1) * (2 * r) ≤ A.radius)
    (hmaps : MapsTo (φ x) (ball 0 r) (ball 0 r)) :
    InjOn (plaqueMap A D hLP φ x) {v | ‖restr hLP x v‖ < r} := fun _ hv _ hw hvw ↦
  restr_injective hLP x (injOn_graphPlaque (mapsTo_graphPlaqueCoord hD x hr hmaps)
    (mem_ball_zero_iff.2 hv) (mem_ball_zero_iff.2 hw) hvw)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The derivative of the parametrisation, read in the chart at `x`, is the graph of the derivative
of `φ x`. -/
private theorem mvfderiv_extChartAt_mfderiv_plaqueMap
    (hD : ∀ x z, ‖D x z‖ ≤ A.K * ‖z‖ ∧ ‖z‖ ≤ A.K * ‖D x z‖)
    (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ P x) (x : Λ) (hr : (A.K + 1) * (2 * r) ≤ A.radius)
    (hφ : ContDiffOn ℝ 1 (φ x) (ball 0 r)) (hmaps : MapsTo (φ x) (ball 0 r) (ball 0 r)) {v : P x}
    (hv : ‖restr hLP x v‖ < r) (w : TangentSpace 𝓘(ℝ, P x) v) :
    mvfderiv I (extChartAt I (A.center x)) (plaqueMap A D hLP φ x v)
        (mfderiv 𝓘(ℝ, P x) I (plaqueMap A D hLP φ x) v w) =
      D x (restr hLP x (NormedSpace.fromTangentSpace v w) +
        fderiv ℝ (φ x) (restr hLP x v) (restr hLP x (NormedSpace.fromTangentSpace v w)) : V) := by
  obtain ⟨hcont, hsource, -⟩ := plaqueMap_spec hD hLP x hr hφ hmaps hv
  have hball := mem_ball_zero_iff.2 hv
  have hcoord := mapsTo_graphPlaqueCoord hD x hr hmaps
  have hφ' := ((hφ.differentiableOn one_ne_zero) _ hball).differentiableAt
    (isOpen_ball.mem_nhds hball)
  have hd : HasFDerivAt (extChartAt I (A.center x) ∘ plaqueMap A D hLP φ x) _ v :=
    (((hasFDerivWithinAt_graphPlaqueCoord hφ'.hasFDerivAt.hasFDerivWithinAt).congr
      (fun _ hu ↦ extChartAt_graphPlaque hcoord hu)
      (extChartAt_graphPlaque hcoord hball)).hasFDerivAt (isOpen_ball.mem_nhds hball)).comp v
        (restr hLP x).hasFDerivAt
  rw [← mvfderiv_comp_apply v (mdifferentiableAt_extChartAt (by simpa using hsource))
    (hcont.mdifferentiableAt one_ne_zero), mvfderiv_eq_fderiv, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, splitEquiv_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The derivative of the parametrisation is injective, since its component in `U x` in the chart at
`x` is the injection of `P x` into `U x`. -/
private theorem injective_mfderiv_plaqueMap
    (hD : ∀ x z, ‖D x z‖ ≤ A.K * ‖z‖ ∧ ‖z‖ ≤ A.K * ‖D x z‖)
    (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ P x) (x : Λ) (hr : (A.K + 1) * (2 * r) ≤ A.radius)
    (hφ : ContDiffOn ℝ 1 (φ x) (ball 0 r)) (hmaps : MapsTo (φ x) (ball 0 r) (ball 0 r)) {v : P x}
    (hv : ‖restr hLP x v‖ < r) :
    Injective (mfderiv 𝓘(ℝ, P x) I (plaqueMap A D hLP φ x) v) := fun w w' hww ↦ by
  have key := mvfderiv_extChartAt_mfderiv_plaqueMap hD hLP x hr hφ hmaps hv
  have h := congrArg (U x).orthogonalProjectionOnto
    ((D x).injective ((key w).symm.trans ((congrArg _ hww).trans (key w'))))
  rw [(U x).orthogonalProjectionOnto_coe_add, (U x).orthogonalProjectionOnto_coe_add] at h
  exact (NormedSpace.fromTangentSpace v).injective (restr_injective hLP x h)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The derivative at zero of the parametrisation is the inclusion of `P x`, if `φ x` vanishes
at zero with its derivative. -/
private theorem tangentMap_plaqueMap_zero
    (hD : ∀ x z, ‖D x z‖ ≤ A.K * ‖z‖ ∧ ‖z‖ ≤ A.K * ‖D x z‖)
    (hL : ∀ x v, D x (L x v) = mvfderiv I (extChartAt I (A.center x)) (x : M) v)
    (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ P x) (x : Λ) (hr₀ : 0 < r)
    (hr : (A.K + 1) * (2 * r) ≤ A.radius)
    (hφ : ContDiffOn ℝ 1 (φ x) (ball 0 r)) (hmaps : MapsTo (φ x) (ball 0 r) (ball 0 r))
    (h0 : φ x 0 = 0) (h0' : fderiv ℝ (φ x) 0 = 0) (v : P x) :
    plaqueMap A D hLP φ x 0 = x ∧ tangentMap 𝓘(ℝ, P x) I (plaqueMap A D hLP φ x) ⟨0, v⟩ =
      (⟨x, v⟩ : TangentBundle I M) := by
  have hx : plaqueMap A D hLP φ x 0 = x := by
    rw [plaqueMap, _root_.map_zero]
    exact graphPlaque_zero (by simpa using A.mem_source x) h0
  refine ⟨hx, tangentBundle_mk_eq_of_mvfderiv_eq (f := extChartAt I (A.center x)) hx ?_ ?_⟩
  · intro w w' h
    rw [← hL, ← hL] at h
    exact (L x).injective ((D x).injective h)
  · refine (mvfderiv_extChartAt_mfderiv_plaqueMap hD hLP x hr hφ hmaps (by simpa using hr₀) v).trans
      ?_
    rw [_root_.map_zero, h0', zero_apply, ZeroMemClass.coe_zero, add_zero, coe_restr, hL]
    exact congrArg (fun w : P x ↦ mvfderiv I (extChartAt I (A.center x)) (x : M) w)
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (0 : P x) v)

end Plaques

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [I.Boundaryless] {f : M ≃ₘ^1⟮I, I⟯ M}

/-- The permutation of `Λ` given by `f⁻¹`. -/
private def symmPerm (hf : MapsTo f Λ Λ) (hf' : MapsTo f.symm Λ Λ) : Equiv.Perm Λ where
  toFun x := ⟨f.symm x, hf' x.property⟩
  invFun x := ⟨f x, hf x.property⟩
  left_inv _ := Subtype.ext (f.apply_symm_apply _)
  right_inv _ := Subtype.ext (f.symm_apply_apply _)

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [I.Boundaryless] in
/-- Linear isometries from the tangent spaces along `Λ`, with the inner product of `g`, to a
Euclidean space `V`, which carry the stable subspaces to subspaces `U x` that are constant along the
orbits of `f`, and the unstable subspaces to their orthogonal complements. -/
private theorem exists_equiv_stable (hV : finrank ℝ E = finrank ℝ V)
    (S : HyperbolicSplitting I f Λ) (hf : MapsTo f.symm Λ Λ)
    (horth : ∀ x : Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x, g.inner x v w = 0) :
    ∃ (U : Λ → Submodule ℝ V) (L : ∀ x : Λ, TangentSpace I (x : M) ≃L[ℝ] V),
      (∀ x : Λ, U ⟨f.symm x, hf x.property⟩ = U x) ∧ (∀ x v, ‖L x v‖ = √(g.inner x v v)) ∧
        (∀ x v, L x v ∈ U x ↔ v ∈ S.stable x) ∧ ∀ x v, L x v ∈ (U x)ᗮ ↔ v ∈ S.unstable x := by
  have : ∀ x : M, FiniteDimensional ℝ (TangentSpace I x) :=
    fun _ ↦ inferInstanceAs (FiniteDimensional ℝ E)
  -- a subspace of `V` for each dimension of a stable subspace
  have hW (k : ℕ) : ∃ W : Submodule ℝ V, ∀ x, finrank ℝ (S.stable x) = k → finrank ℝ W = k := by
    by_cases h : ∃ x, finrank ℝ (S.stable x) = k
    · obtain ⟨x, hx⟩ := h
      let L : TangentSpace I (x : M) ≃ₗ[ℝ] V := LinearEquiv.ofFinrankEq _ _ hV
      exact ⟨(S.stable x).map (L : TangentSpace I (x : M) →ₗ[ℝ] V), fun _ _ ↦
        (L.finrank_map_eq _).trans hx⟩
    · exact ⟨⊥, fun x hx ↦ (h ⟨x, hx⟩).elim⟩
  choose W hW using hW
  choose L hLnorm hLP hLQ using fun x : Λ ↦
    exists_equiv_map_eq g.toRiemannianMetric (x := (x : M)) hV (S.isCompl x) (horth x)
      (U := W (finrank ℝ (S.stable x))) (hW _ x rfl).symm
  refine ⟨fun x ↦ W (finrank ℝ (S.stable x)), L, fun x ↦ congrArg W (le_antisymm ?_ ?_), hLnorm,
    hLP, hLQ⟩
  · rw [← S.map_stable_symm hf x]
    exact Submodule.finrank_map_le _ _
  · have h := S.map_stable ⟨f.symm x, hf x.property⟩
    rw [show (⟨f (f.symm x), S.mapsTo (hf x.property)⟩ : Λ) = x from
      Subtype.ext (f.apply_symm_apply _)] at h
    rw [← h]
    exact Submodule.finrank_map_le (mfderiv I I f (f.symm x)).toLinearMap _

section Assembly

variable {S : HyperbolicSplitting I f Λ} {A : UniformCharts g Λ} {D : Λ → V ≃L[ℝ] E}
  {L : ∀ x : Λ, TangentSpace I (x : M) ≃L[ℝ] V} {U : Λ → Submodule ℝ V}

omit [FiniteDimensional ℝ E]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- In the parametrisations by `V` the inverse of `f` is a perturbation of split linear maps, with
the rates of an adapted metric. -/
private theorem exists_isC1PerturbedSplit_paramMap (hΛ : IsCompact Λ) (hf : MapsTo f.symm Λ Λ)
    {r₁ : ℝ} (h₀ : 0 < r₁)
    (hs : ∀ x : Λ, ∀ v ∈ S.stable x,
      √(g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x v)) ≤ r₁ * √(g.inner x v v))
    (hu : ∀ x : Λ, ∀ v ∈ S.unstable x,
      √(g.inner (f.symm x) (mfderiv I I f.symm x v) (mfderiv I I f.symm x v)) ≤
        r₁ * √(g.inner x v v))
    (hU : ∀ x : Λ, U ⟨f.symm x, hf x.property⟩ = U x) (hLnorm : ∀ x v, ‖L x v‖ = √(g.inner x v v))
    (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ S.stable x) (hLQ : ∀ x v, L x v ∈ (U x)ᗮ ↔ v ∈ S.unstable x)
    (hDL : ∀ x v, D x (L x v) = mvfderiv I (extChartAt I (A.center x)) (x : M) v)
    {r : ℝ} {δ : ℝ≥0} (hr : ∀ x : Λ, ∀ z ∈ ball (0 : V) (2 * r),
      ContDiffAt ℝ 1 (paramMap A D hf x) z ∧
        ‖fderiv ℝ (paramMap A D hf x) z - fderiv ℝ (paramMap A D hf x) 0‖ ≤ δ) (x : Λ) :
    ∃ (A' : U x →L[ℝ] U x) (B' : (U x)ᗮ →L[ℝ] (U x)ᗮ),
      IsC1PerturbedSplit (U x) (U x)ᗮ A' B' r₁⁻¹ r₁ δ r (paramMap A D hf x) ∧
        ∀ (a : U x) (b : (U x)ᗮ), fderiv ℝ (paramMap A D hf x) 0 (a + b : V) = A' a + B' b := by
  have hderiv (v : TangentSpace I (x : M)) : fderiv ℝ (paramMap A D hf x) 0 (L x v) =
      L ⟨f.symm x, hf x.property⟩ (mfderiv I I f.symm x v) :=
    fderiv_paramMap_zero f.symm.contMDiff hΛ hf hDL x v
  have hbox : hadamardPerronBox (U x) (U x)ᗮ r ⊆ ball 0 (2 * r) := hadamardPerronBox_subset_ball
  have hstable {v : TangentSpace I (x : M)} (hv : v ∈ S.stable x) :
      mfderiv I I f.symm x v ∈ S.stable ⟨f.symm x, hf x.property⟩ := by
    rw [← S.map_stable_symm hf x]
    exact Submodule.mem_map_of_mem hv
  refine exists_isC1PerturbedSplit_of_norm_fderiv_sub_le (paramMap_zero A D hf x)
    (fun z hz ↦ (hr x z (hbox hz)).1.contDiffWithinAt) (fun u hu' ↦ ?_) (fun u hu' ↦ ?_)
    (fun u hu' ↦ ?_) h₀.le (fun u hu' ↦ ?_) fun z hz ↦ (hr x z (hbox hz)).2
  all_goals obtain ⟨v, rfl⟩ := (L x).surjective u
  all_goals rw [hderiv]
  · rw [← hU x, hLP]
    exact hstable ((hLP x v).1 hu')
  · rw [← hU x, hLQ, ← S.map_unstable_symm hf x]
    exact Submodule.mem_map_of_mem ((hLQ x v).1 hu')
  · -- `Df` contracts `Df⁻¹ v`, and maps it to `v`
    rw [hLnorm, hLnorm, inv_mul_le_iff₀ h₀]
    have h := hs _ _ (hstable ((hLP x v).1 hu'))
    have hinv := f.symm.mfderiv_symm_apply_mfderiv_apply one_ne_zero x v
    rw [Diffeomorph.symm_symm] at hinv
    refine le_trans (le_of_eq ?_) h
    rw [show mfderiv I I f (f.symm x) (mfderiv I I f.symm x v) = v from hinv, f.apply_symm_apply]
  · rw [hLnorm, hLnorm]
    exact hu x v ((hLQ x v).1 hu')

variable {φ : ∀ x, U x → (U x)ᗮ} {r : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
/-- The parametrisations of the graphs of the maps `φ x` by the stable subspaces are graphs in the
charts, if the maps `φ x` do not increase the norm. -/
private theorem isGraphInCharts_plaqueMap
    (hD : ∀ x z, ‖D x z‖ ≤ A.K * ‖z‖ ∧ ‖z‖ ≤ A.K * ‖D x z‖)
    (hLnorm : ∀ x v, ‖L x v‖ = √(g.inner x v v))
    (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ S.stable x) (hLQ : ∀ x v, L x v ∈ (U x)ᗮ ↔ v ∈ S.unstable x)
    (hDL : ∀ x v, D x (L x v) = mvfderiv I (extChartAt I (A.center x)) (x : M) v)
    (hr : (A.K + 1) * (2 * r) ≤ A.radius) (hφ : ∀ x, ContDiffOn ℝ 1 (φ x) (ball 0 r))
    (hmaps : ∀ x, MapsTo (φ x) (ball 0 r) (ball 0 r))
    (hle : ∀ x, ∀ u ∈ ball (0 : U x) r, ‖φ x u‖ ≤ ‖u‖) {t : ℝ} (ht : t < r) :
    IsGraphInCharts g.toRiemannianMetric S.stable S.unstable t (plaqueMap A D hLP φ) := by
  refine isGraphInCharts_iff.2 fun x ↦ ⟨A.center x, A.mem_source x, fun v hv ↦ ?_⟩
  have hball : ‖restr hLP x v‖ < r := (hLnorm x v).trans_lt (hv.trans_lt ht)
  obtain ⟨-, hsource, heq⟩ := plaqueMap_spec hD hLP x hr (hφ x) (hmaps x) hball
  set u := φ x (restr hLP x v)
  have hw : L x ((L x).symm u) = u := (L x).apply_symm_apply _
  refine ⟨hsource, (L x).symm u, (hLQ x _).1 (by rw [hw]; exact u.property), ?_, ?_⟩
  · refine (hLnorm x _).ge.trans (le_trans ?_ (hLnorm x v).le)
    rw [hw]
    exact hle x _ (mem_ball_zero_iff.2 hball)
  · rw [heq, ← hDL, _root_.map_add (L x), hw, coe_restr]

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
/-- The graphs of the Hadamard–Perron theorem for `f⁻¹` in the parametrisations by `V` are local
stable manifolds of `f`. -/
private theorem isLocalStableManifoldFamily_plaqueMap {hf : MapsTo f.symm Λ Λ} {K γ lam : ℝ≥0}
    {ρ lam' μ' : ℝ}
    (hchart : IsOrbitChart f.toEquiv (symmPerm S.mapsTo hf) (fun x : Λ ↦ (x : M)) (param A D)
      (paramMap A D hf) K ρ r)
    (hφ : IsHadamardPerronFamilyOver (symmPerm S.mapsTo hf) U r γ lam' μ' (paramMap A D hf) φ)
    (hφ0 : ∀ x, fderiv ℝ (φ x) 0 = 0) (hU : ∀ x, U (symmPerm S.mapsTo hf x) = U x)
    (hD : ∀ x z, ‖D x z‖ ≤ A.K * ‖z‖ ∧ ‖z‖ ≤ A.K * ‖D x z‖)
    (hLnorm : ∀ x v, ‖L x v‖ = √(g.inner x v v)) (hLP : ∀ x v, L x v ∈ U x ↔ v ∈ S.stable x)
    (hDL : ∀ x v, D x (L x v) = mvfderiv I (extChartAt I (A.center x)) (x : M) v)
    (hproj : ∀ x, ∀ z ∈ hadamardPerronGraph r (φ x), ‖(U x).orthogonalProjectionOnto z‖ ≤
      lam * ‖(U x).orthogonalProjectionOnto (paramMap A D hf x z)‖)
    (hK : 1 ≤ K) (hr : (A.K + 1) * (2 * r) ≤ A.radius) (hγ : γ ≤ 1) (hlam₀ : 0 < lam)
    (hlam : lam < 1) (hlam' : lam' < 1) (hμ : (lam : ℝ)⁻¹ ≤ μ') :
    IsLocalStableManifoldFamily g.toRiemannianMetric S.mapsTo S.stable (r / 2) (2 * K) (K ^ 2) lam
      (plaqueMap A D hLP φ) := by
  have hr₀ := hchart.pos
  have hK₁ : (1 : ℝ) ≤ K := hK
  have hlam₁ : (lam : ℝ) < 1 := hlam
  have hμ₁ : 1 < μ' := ((one_lt_inv₀ (NNReal.coe_pos.2 hlam₀)).2 hlam₁).trans_le hμ
  have hplaque (x : Λ) {t : ℝ} (ht : t ≤ r / 2) :
      localPlaque g.toRiemannianMetric (plaqueMap A D hLP φ) x t =
        plaque r (param A D x) (φ x) t :=
    localPlaque_plaqueMap hLP hLnorm x (by linarith)
  have hball (x : Λ) {v : S.stable x} (hv : √(g.inner x v v) ≤ r / 2) : ‖restr hLP x v‖ < r :=
    (hLnorm x v).trans_lt (hv.trans_lt (by linarith))
  have hpt (x : Λ) := tangentMap_plaqueMap_zero hD hDL hLP x hr₀ hr (hφ.contDiffOn x)
    (hφ.mapsTo x) (hφ.map_zero x) (hφ0 x)
  refine
    { radius_pos := half_pos hr₀
      one_le_K := one_le_two.trans (le_mul_of_one_le_right' hK)
      lam_lt_one := hlam
      map_zero := fun x ↦ (hpt x 0).1
      contMDiffAt := fun x v hv ↦
        (plaqueMap_spec hD hLP x hr (hφ.contDiffOn x) (hφ.mapsTo x) (hball x hv)).1
      injective_mfderiv := fun x v hv ↦
        injective_mfderiv_plaqueMap hD hLP x hr (hφ.contDiffOn x) (hφ.mapsTo x) (hball x hv)
      tangentMap_zero := fun x v ↦ (hpt x v).2
      injOn := fun x v hv w hw ↦
        injOn_plaqueMap hD hLP x hr (hφ.mapsTo x) (hball x hv) (hball x hw)
      mapsTo := fun x t ht ↦ ?_
      edist_iterate_le := fun x y hy y' hy' n ↦ ?_
      mem_localPlaque := fun x t ht₀ ht y hy ↦ ?_
      edist_iterate_le_of_mem := fun x t ht y hy n ↦ ?_ }
  · rw [hplaque x ht, hplaque _ (by nlinarith [lam.coe_nonneg])]
    exact hchart.mapsTo_plaque hφ lam.coe_nonneg hU hproj x t
  · rw [hplaque x le_rfl] at hy hy'
    exact hchart.edist_iterate_le hφ hlam₀ hμ hy hy' n
  · rw [hplaque x ht]
    have hKt : (K : ℝ) * (t / (2 * K : ℝ≥0)) = t / 2 := by
      push_cast
      field_simp
    have hle : t / (2 * K : ℝ≥0) ≤ t / 2 := by
      push_cast
      exact div_le_div_of_nonneg_left ht₀.le two_pos (by linarith)
    have := hchart.two_mul_le
    exact hchart.mem_plaque_of_forall_edist_le hφ hlam' hμ₁ (ε := t / (2 * K : ℝ≥0))
      (by linarith) (by rw [hKt]; linarith) (by linarith) (by positivity) hy
  · rw [hplaque x ht] at hy
    exact hchart.edist_iterate_le_of_mem_plaque hφ hγ hμ₁.le hy n

end Assembly

/-- The construction of the local stable manifolds, for a Euclidean model space `V` of the
dimension of the manifold. -/
private theorem exists_family_aux (hV : finrank ℝ E = finrank ℝ V)
    (S : HyperbolicSplitting I f Λ) (hΛ : IsCompact Λ) (hf : MapsTo f.symm Λ Λ) {r₁ : ℝ}
    (h₀ : 0 < r₁)
    (hs : ∀ x : Λ, ∀ v ∈ S.stable x,
      √(g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x v)) ≤ r₁ * √(g.inner x v v))
    (hu : ∀ x : Λ, ∀ v ∈ S.unstable x,
      √(g.inner (f.symm x) (mfderiv I I f.symm x v) (mfderiv I I f.symm x v)) ≤
        r₁ * √(g.inner x v v))
    (horth : ∀ x : Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x, g.inner x v w = 0) {lam : ℝ≥0}
    (h₁ : r₁ < lam) (h₂ : lam < 1) :
    ∃ (r₀ : ℝ) (K C : ℝ≥0) (φ : ∀ x : Λ, S.stable x → M),
      IsLocalStableManifoldFamily g.toRiemannianMetric S.mapsTo S.stable r₀ K C lam φ ∧
        IsGraphInCharts g.toRiemannianMetric S.stable S.unstable r₀ φ := by
  have hlam₀ : 0 < lam := NNReal.coe_pos.1 (h₀.trans h₁)
  obtain ⟨A⟩ := nonempty_uniformCharts g hΛ
  obtain ⟨U, L, hU, hLnorm, hLP, hLQ⟩ := exists_equiv_stable hV S hf horth
  choose J hJ using fun x : Λ ↦ A.exists_continuousLinearEquiv x
  let D : Λ → V ≃L[ℝ] E := fun x ↦ (L x).symm.trans (J x)
  have hDL (x : Λ) (v : TangentSpace I (x : M)) :
      D x (L x v) = mvfderiv I (extChartAt I (A.center x)) (x : M) v :=
    (congrArg (J x) ((L x).symm_apply_apply v)).trans (hJ x v)
  have hD (x : Λ) (z : V) : ‖D x z‖ ≤ A.K * ‖z‖ ∧ ‖z‖ ≤ A.K * ‖D x z‖ := by
    obtain ⟨v, rfl⟩ := (L x).surjective z
    rw [hDL, hLnorm]
    exact ⟨A.norm_mvfderiv_le x v, A.sqrt_inner_le x v⟩
  have hr₁ : r₁ < 1 := h₁.trans h₂
  have hinv : 1 < r₁⁻¹ := (one_lt_inv₀ h₀).2 hr₁
  obtain ⟨γ, δ, hδ, hrate, hsmall, hstab, hunst⟩ := exists_rateConditions
    (max_lt hinv (hr₁.trans hinv)) hr₁ (inv_strictAnti₀ h₀ h₁)
  -- the radius
  obtain ⟨ρ, hchart⟩ := exists_isOrbitChart hD hΛ hf (symmPerm S.mapsTo hf) fun _ ↦ rfl
  have hKpos : (0 : ℝ) < 2 * (A.K + 1) := by positivity
  obtain ⟨r, ⟨hsr, hFr⟩, hr₀, hrA⟩ := ((hchart.and (eventually_nhdsGT_zero_mul_left two_pos
    (eventually_paramMap hD f.symm.contMDiff hΛ hf (NNReal.coe_pos.2 hδ)))).and
      (Ioo_mem_nhdsGT (div_pos A.radius_pos hKpos))).exists
  have hrA' : (A.K + 1) * (2 * r) ≤ A.radius := by
    linarith [((lt_div_iff₀ hKpos).1 hrA).le]
  -- the expressions of `f⁻¹` are perturbations of split linear maps
  have hF := exists_isC1PerturbedSplit_paramMap hΛ hf h₀ hs hu hU hLnorm hLP hLQ hDL
    fun x z hz ↦ ⟨(hFr x z hz).2.1, (hFr x z hz).2.2.2.le⟩
  obtain ⟨φ, hφ, hφ0⟩ := hrate.exists_isHadamardPerronFamilyOver (e := symmPerm S.mapsTo hf) hU
    hsmall hr₀ hF
  have hγ := hrate.slope_le_one
  refine ⟨r / 2, 2 * (A.K ^ 2 + 1), (A.K ^ 2 + 1) ^ 2, plaqueMap A D hLP φ,
    isLocalStableManifoldFamily_plaqueMap hsr hφ hφ0 hU hD hLnorm hLP hDL (fun x z hz ↦ ?_)
      (le_add_of_nonneg_left zero_le) hrA' hγ hlam₀ h₂ hstab hunst.le,
    isGraphInCharts_plaqueMap hD hLnorm hLP hLQ hDL hrA' hφ.contDiffOn hφ.mapsTo
      (fun x u hu ↦ ((hφ.isGraphMap x).norm_apply_le hu).trans
        (mul_le_of_le_one_left (norm_nonneg _) hγ)) (half_lt_self hr₀)⟩
  -- `f⁻¹` expands the components in `U x` on the graphs
  obtain ⟨A', B', hAB, -⟩ := hF x
  have hle : (lam : ℝ)⁻¹ ≤ r₁⁻¹ - (1 + γ) * δ := by
    have h := hunst.le
    rw [unstableRate_def, le_div_iff₀ (by positivity)] at h
    linarith [show (0 : ℝ) ≤ (lam : ℝ)⁻¹ * γ by positivity]
  rw [← inv_mul_le_iff₀ (NNReal.coe_pos.2 hlam₀)]
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
    (hAB.mul_norm_projection_le rfl hsmall.le (hφ.isGraphMap x) (hφ.mapsTo x) hz)

/-- **Local stable manifolds for an adapted metric.** Let `S` be a hyperbolic splitting of the `C¹`
diffeomorphism `f` over the compact set `Λ`, let `f⁻¹(Λ) ⊆ Λ`, and let `g` be a continuous
Riemannian metric for which `E^s` and `E^u` are orthogonal and `Df` on `E^s` and `Df⁻¹` on `E^u`
contract by the factor `r₁` in one step. For `r₁ < λ < 1` there is a family of local stable
manifolds of `f`, tangent to `E^s`, with rate `λ`, whose balls are those of `g`; the
parametrisations are graphs over `E^s` in charts. -/
theorem HyperbolicSplitting.exists_isLocalStableManifoldFamily_of_adaptedMetric
    (S : HyperbolicSplitting I f Λ) (hΛ : IsCompact Λ) (hf : MapsTo f.symm Λ Λ) {r₁ : ℝ}
    (h₀ : 0 < r₁)
    (hs : ∀ x : Λ, ∀ v ∈ S.stable x,
      √(g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x v)) ≤ r₁ * √(g.inner x v v))
    (hu : ∀ x : Λ, ∀ v ∈ S.unstable x,
      √(g.inner (f.symm x) (mfderiv I I f.symm x v) (mfderiv I I f.symm x v)) ≤
        r₁ * √(g.inner x v v))
    (horth : ∀ x : Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x, g.inner x v w = 0) {lam : ℝ≥0}
    (h₁ : r₁ < lam) (h₂ : lam < 1) :
    ∃ (r₀ : ℝ) (K C : ℝ≥0) (φ : ∀ x : Λ, S.stable x → M),
      IsLocalStableManifoldFamily g.toRiemannianMetric S.mapsTo S.stable r₀ K C lam φ ∧
        IsGraphInCharts g.toRiemannianMetric S.stable S.unstable r₀ φ :=
  exists_family_aux (V := EuclideanSpace ℝ (Fin (finrank ℝ E))) (by simp) S hΛ hf h₀ hs hu horth
    h₁ h₂

variable [SigmaCompactSpace M]

/-- **Local stable and unstable manifolds.** Let `S` be a hyperbolic splitting, with rate less than
`λ < 1`, of the `C¹` diffeomorphism `f` over the compact set `Λ`, with `f⁻¹(Λ) ⊆ Λ`. There is a
continuous Riemannian metric `g`, for which `E^s` and `E^u` are orthogonal and are contracted by the
factor `λ` in one step of `f` and `f⁻¹`, and there are, for the balls of `g` and with common
constants, a family of local stable manifolds of `f` tangent to `E^s` and a family of local unstable
manifolds, that is of local stable manifolds of `f⁻¹`, tangent to `E^u`. Both have rate `λ`, and the
parametrisations are graphs over `E^s` and over `E^u` in charts. -/
theorem HyperbolicSplitting.exists_isLocalStableManifoldFamily
    (S : HyperbolicSplitting I f Λ) (hΛ : IsCompact Λ) (hf : MapsTo f.symm Λ Λ) {lam : ℝ≥0}
    (h₁ : S.rate < lam) (h₂ : lam < 1) :
    ∃ g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _),
      (∀ x : Λ, ∀ v ∈ S.stable x,
        √(g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x v)) ≤ lam * √(g.inner x v v)) ∧
      (∀ x : Λ, ∀ v ∈ S.unstable x,
        √(g.inner (f.symm x) (mfderiv I I f.symm x v) (mfderiv I I f.symm x v)) ≤
          lam * √(g.inner x v v)) ∧
      (∀ x : Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x, g.inner x v w = 0) ∧
      ∃ (r₀ : ℝ) (K C : ℝ≥0) (φs : ∀ x : Λ, S.stable x → M) (φu : ∀ x : Λ, S.unstable x → M),
        (IsLocalStableManifoldFamily g.toRiemannianMetric S.mapsTo S.stable r₀ K C lam φs ∧
          IsGraphInCharts g.toRiemannianMetric S.stable S.unstable r₀ φs) ∧
        IsLocalStableManifoldFamily g.toRiemannianMetric hf S.unstable r₀ K C lam φu ∧
          IsGraphInCharts g.toRiemannianMetric S.unstable S.stable r₀ φu := by
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_between h₁
  have := I.t1Space M
  obtain ⟨g, hs, hu, horth⟩ := S.exists_adaptedMetric hΛ.isClosed hf hr₁
  have h₀ : 0 < r₁ := S.rate_pos.trans hr₁
  obtain ⟨r, K, C, φ, hφ, hφ'⟩ :=
    S.exists_isLocalStableManifoldFamily_of_adaptedMetric hΛ hf h₀ hs hu horth hr₁' h₂
  -- the unstable subspaces of `f` are the stable subspaces of `f⁻¹`
  obtain ⟨r', K', C', ψ, hψ, hψ'⟩ :=
    (S.symm hf).exists_isLocalStableManifoldFamily_of_adaptedMetric hΛ S.mapsTo h₀ hu hs
      (fun x v hv w hw ↦ (g.symm x v w).trans (horth x w hw v hv)) hr₁' h₂
  have hr := lt_min hφ.radius_pos hψ.radius_pos
  refine ⟨g, fun x v hv ↦ (hs x v hv).trans (by gcongr), fun x v hv ↦ (hu x v hv).trans
    (by gcongr), horth, min r r', max K K', max C C', φ, ψ, ⟨?_, hφ'.mono (min_le_left _ _)⟩,
    ?_, hψ'.mono (min_le_right _ _)⟩
  · exact hφ.mono hr (min_le_left _ _) (le_max_left _ _) (le_max_left _ _)
  · exact hψ.mono hr (min_le_right _ _) (le_max_right _ _) (le_max_right _ _)

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Local stable and unstable manifolds of a hyperbolic set.** A hyperbolic set of a `C¹`
diffeomorphism `f` has a hyperbolic splitting, a continuous Riemannian metric `g`, and families of
local stable and local unstable manifolds tangent to the splitting, of one uniform size for `g`.
See `TauCeti.HyperbolicSplitting.exists_isLocalStableManifoldFamily` for a given splitting and rate,
and for the properties of `g`. -/
theorem IsHyperbolicSet.exists_isLocalStableManifoldFamily (h : IsHyperbolicSet I f Λ) :
    ∃ (S : HyperbolicSplitting I f Λ)
      (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) (r₀ : ℝ) (K C lam : ℝ≥0)
      (φs : ∀ x : Λ, S.stable x → M) (φu : ∀ x : Λ, S.unstable x → M),
      IsLocalStableManifoldFamily g.toRiemannianMetric S.mapsTo S.stable r₀ K C lam φs ∧
        IsLocalStableManifoldFamily g.toRiemannianMetric h.mapsTo_symm S.unstable r₀ K C lam
          φu := by
  have := h.isContinuousRiemannianBundle
  obtain ⟨S⟩ := h.nonempty_hyperbolicSplitting
  obtain ⟨lam, h₁, h₂⟩ := exists_between S.rate_lt_one
  obtain ⟨g, -, -, -, r₀, K, C, φs, φu, hs, hu⟩ :=
    S.exists_isLocalStableManifoldFamily h.isCompact h.mapsTo_symm
      (lam := ⟨lam, S.rate_pos.le.trans h₁.le⟩) h₁ h₂
  exact ⟨S, g, r₀, K, C, _, φs, φu, hs.1, hu.1⟩

end TauCeti
