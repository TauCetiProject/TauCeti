/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.Order.Interval.Basic

/-!
# Exponential maps of connections: a flat example and an incomplete one

On an inner-product space the connection with vanishing Christoffel map has the affine exponential
map `exp_p v = p + v`, defined everywhere.

On the real line the connection `∇_u V = V' u + V u` has Christoffel map `Γ_x (v, u) = v u`, so its
geodesic equation is `x'' + (x')² = 0`. The geodesic with initial point `0` and initial velocity
`v` is `t ↦ log (1 + v t)`, defined as long as `1 + v t > 0`. So although the connection is smooth,
its geodesics are not defined for all time: the domain of the exponential map at `0` is `(-1, ∞)`,
where `exp_0 v = log (1 + v)`.

The results on geodesics of a connection apply to a Levi-Civita connection of a nondegenerate
metric of any signature. This is checked in the last example.
-/

public section

open Bundle CovariantDerivative Filter Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Examples.GeodesicExponential

/-! ### The flat connection -/

/-- **The exponential map of the flat connection** of an inner-product space is translation. -/
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (p v : F) : (leviCivitaConnection 𝓘(ℝ, F) F).exp p v = p + v := by
  rw [← riemannianExp_eq_exp_leviCivitaConnection]
  exact riemannianExp_model_space p v

/-! ### An incomplete smooth connection on the line -/

/-- The connection `∇_u V = V' u + V u` on the real line, with Christoffel map `Γ_x (v, u) = v u`:
the flat connection plus the coordinate one-form `dx` times the identity. -/
def lineConnection : _root_.CovariantDerivative 𝓘(ℝ, ℝ) ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
  (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).addOneForm (smulRightOneForm
    (SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (.id ℝ ℝ)))
    fun x ↦ .id ℝ (TangentSpace 𝓘(ℝ, ℝ) x))

/-- The connection on the line is smooth. -/
instance instContMDiffCovariantDerivativeLineConnection :
    ContMDiffCovariantDerivative lineConnection ∞ :=
  contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) ∞) _
    contMDiff_id_endomorphism

/-- The connection on the line is of class `C¹`. -/
instance instContMDiffCovariantDerivativeOneLineConnection :
    ContMDiffCovariantDerivative lineConnection 1 :=
  instContMDiffCovariantDerivativeLineConnection.of_le (by simp)

/-- The Christoffel map of the connection on the line is multiplication. -/
theorem christoffelMap_lineConnection (x v u : ℝ) :
    christoffelMap (finBasis ℝ ℝ) (lineConnection.isCovariantDerivativeOn
      (s := (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).baseSet)) x v u = v * u := by
  rw [christoffelMap_model_space]
  refine (addOneForm_smulRightOneForm_apply _ _ _ _ _ _).trans ?_
  rw [leviCivitaConnection_const_model_space, SmoothForm.const_apply]
  -- The Christoffel map of the flat connection is `0`, and the one-form of `lineConnection` sends
  -- `u` to `u`. The remaining sum is `0 + u * v` by definition of `TangentSpace`, of
  -- `ContinuousAlternatingMap.ofSubsingleton` and of the scalar multiplication on `ℝ`.
  exact (zero_add _).trans (mul_comm u v)

/-- **The geodesic equation on the line** is `x'' + (x')² = 0`. -/
theorem isGeodesicOn_lineConnection_iff {γ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) :
    lineConnection.IsGeodesicOn γ s ↔
      ContDiffOn ℝ 2 γ s ∧ ∀ t ∈ s, deriv (deriv γ) t + deriv γ t ^ 2 = 0 := by
  rw [isGeodesicOn_iff_chart hs.uniqueDiffOn, contMDiffOn_iff_contDiffOn]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have h1 : EqOn (derivWithin γ s) (deriv γ) s := fun r hr ↦ derivWithin_of_isOpen hs hr
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
  rw [christoffelMap_lineConnection, derivWithin_congr h1 (h1 ht), derivWithin_of_isOpen hs ht,
    h1 ht, sq]

/-- The parameters at which `log (1 + v t)` solves the geodesic equation. -/
private theorem isOpen_setOfPred_pos (v : ℝ) : IsOpen {t : ℝ | 0 < 1 + v * t} :=
  isOpen_lt continuous_const (by fun_prop)

/-- The curve `t ↦ log (1 + v t)` is a geodesic as long as `1 + v t > 0`. -/
theorem isGeodesicOn_log (v : ℝ) :
    lineConnection.IsGeodesicOn (fun t ↦ Real.log (1 + v * t)) {t | 0 < 1 + v * t} := by
  have h1 (t : ℝ) (ht : 0 < 1 + v * t) :
      HasDerivAt (fun t ↦ Real.log (1 + v * t)) (v / (1 + v * t)) t :=
    ((hasDerivAt_const_mul v).const_add 1).log ht.ne'
  refine (isGeodesicOn_lineConnection_iff (isOpen_setOfPred_pos v)).2 ⟨?_, fun t ht ↦ ?_⟩
  · exact ContDiffOn.log (by fun_prop) fun t ht ↦ ne_of_gt ht
  · have hd : deriv (fun t ↦ Real.log (1 + v * t)) =ᶠ[𝓝 t] fun t ↦ v / (1 + v * t) :=
      eventually_of_mem ((isOpen_setOfPred_pos v).mem_nhds ht) fun r hr ↦ (h1 r hr).deriv
    have h2 : HasDerivAt (fun t ↦ v / (1 + v * t)) (-(v * v) / (1 + v * t) ^ 2) t := by
      have h := ((hasDerivAt_const_mul v).const_add 1).fun_inv ht.ne' |>.const_mul v
      exact h.congr_deriv (by ring)
    rw [hd.deriv_eq, h2.deriv, hd.eq_of_nhds, div_pow, ← add_div, sq v, neg_add_cancel, zero_div]

/-- The position and velocity of `t ↦ log (1 + v t)` at time `0`. -/
private theorem curveVelocityLift_log (v : ℝ) :
    curveVelocityLift 𝓘(ℝ, ℝ) (fun t ↦ Real.log (1 + v * t)) 0 =
      TotalSpace.mk' ℝ (0 : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) := by
  have h : HasDerivAt (fun t ↦ Real.log (1 + v * t)) v 0 := by
    simpa using ((hasDerivAt_const_mul v).const_add 1).log (x := 0) (by simp)
  rw [curveVelocityLift_apply]
  refine TotalSpace.ext (by simp) (heq_of_eq ?_)
  rw [curveVelocity_apply, mfderiv_eq_fderiv]
  exact h.deriv

/-- As long as `1 + v t > 0`, the geodesic from `0` with initial velocity `v` is defined at time `t`
and has the value `log (1 + v t)` there. -/
theorem mem_geodesicInterval_and_maximalGeodesic_lineConnection {v t : ℝ}
    (ht : 0 < 1 + v * t) :
    t ∈ lineConnection.geodesicInterval 0 v ∧
      lineConnection.maximalGeodesic 0 v t = Real.log (1 + v * t) := by
  have hconv : uIcc 0 t ⊆ {t : ℝ | 0 < 1 + v * t} := by
    rw [← segment_eq_uIcc]
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    rcases hb.eq_or_lt with rfl | hb
    · simp
    · simp only [mem_ofPred_eq, smul_eq_mul, mul_zero, zero_add]
      nlinarith [mul_pos hb ht]
  obtain ⟨a, b, hab, hsub⟩ := (isOpen_setOfPred_pos v).exists_Ioo_subset_of_uIcc_subset hconv
  have hγ := (isGeodesicOn_log v).mono (uniqueDiffOn_Ioo a b) hsub
  exact ⟨hγ.subset_geodesicInterval (hab left_mem_uIcc) (curveVelocityLift_log v)
      (hab right_mem_uIcc),
    hγ.eqOn_maximalGeodesic (hab left_mem_uIcc) (curveVelocityLift_log v) (hab right_mem_uIcc)⟩

/-- **A smooth connection need not be complete**: the domain of the exponential map at `0` of the
connection on the line is `(-1, ∞)`. -/
theorem expDomain_lineConnection : lineConnection.expDomain 0 = Ioi (-1 : ℝ) := by
  refine Subset.antisymm (fun (v : ℝ) hv ↦ ?_) fun (v : ℝ) (hv : -1 < v) ↦
    (CovariantDerivative.mem_expDomain_iff _).2
      (mem_geodesicInterval_and_maximalGeodesic_lineConnection (v := v) (t := 1)
        (by linarith)).1
  by_contra hv1
  have hv1 : v ≤ -1 := not_lt.1 hv1
  have hv0 : v < 0 := by linarith
  -- The geodesic would be continuous at the time `t₀ = -1 / v ≤ 1` at which `log (1 + v t)`
  -- diverges.
  set t₀ : ℝ := -v⁻¹ with ht₀
  have hvt : 1 + v * t₀ = 0 := by rw [ht₀, mul_neg, mul_inv_cancel₀ hv0.ne, add_neg_cancel]
  have ht₀0 : 0 < t₀ := neg_pos.2 (inv_lt_zero.2 hv0)
  have ht₀1 : t₀ ≤ 1 := by nlinarith
  have hmem : t₀ ∈ lineConnection.geodesicInterval 0 v :=
    (lineConnection.ordConnected_geodesicInterval 0 v).out
      (lineConnection.zero_mem_geodesicInterval 0 v)
      ((CovariantDerivative.mem_expDomain_iff _).1 hv) ⟨ht₀0.le, ht₀1⟩
  have hcont : Tendsto (lineConnection.maximalGeodesic 0 v) (𝓝[<] t₀)
      (𝓝 (lineConnection.maximalGeodesic 0 v t₀)) :=
    ((lineConnection.isGeodesicOn_maximalGeodesic 0 v).continuousOn.continuousAt
      ((lineConnection.isOpen_geodesicInterval 0 v).mem_nhds hmem)).mono_left nhdsWithin_le_nhds
  have hpos {t : ℝ} (ht : t < t₀) : 0 < 1 + v * t := by nlinarith
  have hlog : Tendsto (fun t ↦ Real.log (1 + v * t)) (𝓝[<] t₀) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ hpos ht⟩)
    rw [← hvt]
    exact ((by fun_prop : Continuous fun t : ℝ ↦ 1 + v * t).tendsto t₀).mono_left
      nhdsWithin_le_nhds
  refine not_tendsto_nhds_of_tendsto_atBot hlog _ (hcont.congr' ?_)
  exact eventually_nhdsWithin_of_forall fun t ht ↦
    (mem_geodesicInterval_and_maximalGeodesic_lineConnection (hpos ht)).2

/-- **The exponential map of the connection on the line** at `0` is `v ↦ log (1 + v)` on its
domain. -/
theorem exp_lineConnection {v : ℝ} (hv : -1 < v) : lineConnection.exp 0 v = Real.log (1 + v) := by
  have h := (mem_geodesicInterval_and_maximalGeodesic_lineConnection (v := v) (t := 1)
    (by linarith)).2
  rw [mul_one] at h
  exact (lineConnection.exp_def 0 v).trans h

/-! ### Metrics of any signature -/

/-- The geodesic flow of a Levi-Civita connection of a nondegenerate metric, of any signature, is
smooth on its open domain, and its exponential map is smooth. -/
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : g.IsLeviCivitaConnection cov) :
    (IsOpen {q : TangentBundle I M × ℝ | q.2 ∈ cov.geodesicInterval q.1.proj q.1.snd} ∧
      ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I ∞
        (fun q : TangentBundle I M × ℝ ↦ cov.maximalGeodesic q.1.proj q.1.snd q.2)
        {q | q.2 ∈ cov.geodesicInterval q.1.proj q.1.snd}) ∧
      ContMDiffOn I.tangent I ∞ (fun z : TangentBundle I M ↦ cov.exp z.proj z.snd)
        {z | z.snd ∈ cov.expDomain z.proj} := by
  have h1 : ContMDiffCovariantDerivative cov 1 := h.contMDiffCovariantDerivative (by simp) (by simp)
  have : ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : ℕ∞ω) :=
    h.contMDiffCovariantDerivative le_rfl (by simp)
  exact ⟨⟨cov.isOpen_setOfPred_mem_geodesicInterval,
    cov.contMDiffOn_maximalGeodesic (n := ⊤) le_top⟩,
    cov.contMDiffOn_exp_tangentBundle (n := ⊤) le_top⟩

end TauCeti.Examples.GeodesicExponential

end
