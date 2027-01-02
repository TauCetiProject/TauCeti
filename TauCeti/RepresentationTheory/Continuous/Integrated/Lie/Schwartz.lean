/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Convolution
public import TauCeti.MeasureTheory.Integral.LocallyConvex.Weak
public import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.Basic
public import TauCeti.RepresentationTheory.Continuous.ModerateGrowth
import Mathlib.Analysis.LocallyConvex.WeakDual
import TauCeti.Analysis.LocallyConvex.Polynormable
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Schwartz functions acting on representations of moderate growth

Let `G` be a real Lie group with a height `H` and a measure `μ` for which some negative power of `H`
is integrable. Let `π` be a strongly continuous representation of `G` on a complete Hausdorff
locally convex space `V`, for instance a Fréchet space, which has moderate growth relative to `H`
(`ContRepresentation.IsOfModerateGrowth`). A Schwartz function `Φ` on `G` decays faster than every
power of `H`, so the integral
```
π(Φ) v = ∫ Φ g • π g v dμ
```
converges absolutely in every continuous seminorm of `V`. This file constructs the operators `π(Φ)`
as weak integrals. They depend jointly continuously on `Φ` and `v`, they turn convolution into
composition if `μ` is left invariant. If `μ` is positive on nonempty open sets and `G` is finite
dimensional, the vectors `π(Φ) v` span a dense subspace, and no nonzero vector is killed by all `Φ`.
That the vectors `π(Φ) v` span the whole space is a stronger statement, which is not proved here.

On a Banach space and for compactly supported smooth functions these are the operators
`ContRepresentation.lieIntegratedOperator`.

## Main definitions

* `ContRepresentation.schwartzIntegratedOperator`: the operators `π(Φ)`, linear in `Φ`.

## Main results

* `ContRepresentation.hasWeakIntegral_schwartzIntegratedOperator`: `π(Φ) v` is the weak integral of
  `g ↦ Φ g • π g v`.
* `ContRepresentation.exists_seminorm_schwartzIntegratedOperator_le`,
  `ContRepresentation.continuous_schwartzIntegratedOperator`: joint continuity, with an estimate.
* `ContRepresentation.map_schwartzIntegratedOperator`,
  `ContRepresentation.schwartzIntegratedOperator_mem`: compatibility with intertwining maps, and
  stability of closed invariant subspaces.
* `ContRepresentation.comp_schwartzIntegratedOperator`,
  `ContRepresentation.schwartzIntegratedOperator_comp`: compatibility with translation.
* `ContRepresentation.schwartzIntegratedOperator_convolution`: convolution acts by composition.
* `ContRepresentation.tendsto_schwartzIntegratedOperator_smoothApproximateIdentity`,
  `ContRepresentation.dense_span_range_schwartzIntegratedOperator`,
  `ContRepresentation.forall_schwartzIntegratedOperator_eq_zero_iff`: strong convergence of
  approximate identities, density of the span of the vectors `π(Φ) v`, and the vanishing of a vector
  killed by all `Φ`.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §§2.1–2.5.
-/

public section

noncomputable section

open Filter MeasureTheory TauCeti TauCeti.LieSchwartzFunction
open scoped ContDiff Manifold Topology

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] {μ : Measure G} {H : GroupHeight G}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  {π : ContRepresentation ℂ G V} [PolynormableSpace ℂ V]

/-! ### Convergence -/

section Convergence

variable [OpensMeasurableSpace G]

/-- **Absolute convergence.** For every continuous seminorm `p` there are a continuous seminorm `q`
and an exponent `n` such that the integral `∫ p (Φ g • π g v) dμ` converges and is at most
`‖Φ‖ₙ * q v`, where `‖Φ‖ₙ = sup_g H g ^ n * ‖Φ g‖`. -/
theorem IsOfModerateGrowth.exists_seminorm_integral_smul_le (hm : π.IsOfModerateGrowth H)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hH : H.HasIntegrableInvPow μ) {p : Seminorm ℂ V}
    (hp : Continuous p) :
    ∃ q : Seminorm ℂ V, Continuous q ∧ ∃ n : ℕ, ∀ (Φ : LieSchwartzFunction I H) (v : V),
      Integrable (fun g ↦ p (Φ g • π g v)) μ ∧
        ∫ g, p (Φ g • π g v) ∂μ ≤ seminorm n [] [] Φ * q v := by
  obtain ⟨q, hq, n, hle⟩ := isOfModerateGrowth_iff.1 hm hp
  obtain ⟨N, hN⟩ := GroupHeight.hasIntegrableInvPow_def.1 hH
  refine ⟨(∫ g, (H g ^ N)⁻¹ ∂μ).toNNReal • q, hq.const_smul (∫ g, (H g ^ N)⁻¹ ∂μ).toNNReal, n + N,
    fun Φ v ↦ ?_⟩
  have hb (g : G) : p (Φ g • π g v) ≤ H g ^ n * ‖Φ g‖ * q v := by
    rw [map_smul_eq_mul, mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hle g v) (norm_nonneg _)
  have hi : Integrable (fun g ↦ H g ^ n * ‖Φ g‖ * q v) μ := by
    simpa using (integrable_pow_mul_invariantDeriv hH n [] [] Φ).mul_const (q v)
  have hi' : Integrable (fun g ↦ p (Φ g • π g v)) μ :=
    hi.mono' (hp.comp (Φ.continuous.smul (hπ v))).aestronglyMeasurable
      (.of_forall fun g ↦ by simpa [abs_of_nonneg (apply_nonneg p _)] using hb g)
  refine ⟨hi', ?_⟩
  calc ∫ g, p (Φ g • π g v) ∂μ ≤ ∫ g, H g ^ n * ‖Φ g‖ * q v ∂μ := integral_mono hi' hi hb
    _ = (∫ g, H g ^ n * ‖Φ g‖ ∂μ) * q v := integral_mul_const _ _
    _ ≤ seminorm (n + N) [] [] Φ * (∫ g, (H g ^ N)⁻¹ ∂μ) * q v := by
      gcongr
      simpa using integral_pow_mul_invariantDeriv_le hN n [] [] Φ
    _ ≤ seminorm (n + N) [] [] Φ * ((∫ g, (H g ^ N)⁻¹ ∂μ).toNNReal • q) v := by
      rw [mul_assoc, smul_apply, NNReal.smul_def, smul_eq_mul]
      gcongr
      exact Real.le_coe_toNNReal _

/-- For a Schwartz function `Φ` the orbit map `g ↦ Φ g • π g v` has a weak integral. -/
theorem IsOfModerateGrowth.exists_hasWeakIntegral_smul [SecondCountableTopology G]
    [CompleteSpace V] (hm : π.IsOfModerateGrowth H)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hH : H.HasIntegrableInvPow μ)
    (Φ : LieSchwartzFunction I H) (v : V) : ∃ w, HasWeakIntegral (fun g ↦ Φ g • π g v) μ w := by
  refine exists_hasWeakIntegral ℂ (Φ.continuous.smul (hπ v)) fun p hp ↦ ?_
  obtain ⟨_, _, _, h⟩ := hm.exists_seminorm_integral_smul_le (I := I) hπ hH hp
  exact (h Φ v).1

end Convergence

/-! ### The operators -/

section Operator

variable [OpensMeasurableSpace G] [SecondCountableTopology G] [CompleteSpace V] [T2Space V]
  (hm : π.IsOfModerateGrowth H) (hπ : ∀ v, Continuous fun g ↦ π g v)
  (hH : H.HasIntegrableInvPow μ)

/-- The action of Schwartz functions as a bilinear map, before its continuity in the vector is
known. -/
private def schwartzAction : LieSchwartzFunction I H →ₗ[ℂ] V →ₗ[ℂ] V :=
  have h Φ v := (hm.exists_hasWeakIntegral_smul (I := I) hπ hH Φ v).choose_spec
  LinearMap.mk₂ ℂ (fun Φ v ↦ (hm.exists_hasWeakIntegral_smul hπ hH Φ v).choose)
    (fun Φ Ψ v ↦ (h _ v).unique ℂ <| by
      simpa only [FunLike.coe_add, Pi.add_apply, add_smul, Pi.add_def] using (h Φ v).add (h Ψ v))
    (fun c Φ v ↦ (h _ v).unique ℂ <| by
      simpa only [FunLike.coe_smul, Pi.smul_apply, smul_assoc, Pi.smul_def] using
        (h Φ v).const_smul c)
    (fun Φ v w ↦ (h Φ _).unique ℂ <| by
      simpa only [map_add, smul_add, Pi.add_def] using (h Φ v).add (h Φ w))
    (fun c Φ v ↦ (h Φ _).unique ℂ <| by
      simpa only [map_smul, smul_comm _ c, Pi.smul_def] using (h Φ v).const_smul c)

private theorem hasWeakIntegral_schwartzAction (Φ : LieSchwartzFunction I H) (v : V) :
    HasWeakIntegral (fun g ↦ Φ g • π g v) μ (schwartzAction hm hπ hH Φ v) :=
  (hm.exists_hasWeakIntegral_smul hπ hH Φ v).choose_spec

private theorem exists_seminorm_schwartzAction_le {p : Seminorm ℂ V} (hp : Continuous p) :
    ∃ q : Seminorm ℂ V, Continuous q ∧ ∃ n : ℕ, ∀ (Φ : LieSchwartzFunction I H) (v : V),
      p (schwartzAction hm hπ hH Φ v) ≤ seminorm n [] [] Φ * q v := by
  obtain ⟨q, hq, n, h⟩ := hm.exists_seminorm_integral_smul_le (I := I) hπ hH hp
  exact ⟨q, hq, n, fun Φ v ↦
    ((hasWeakIntegral_schwartzAction hm hπ hH Φ v).seminorm_le hp (h Φ v).1).trans (h Φ v).2⟩

/-- **The integrated operator of a Schwartz function.** Let `π` be a strongly continuous
representation of moderate growth on a complete Hausdorff locally convex space `V`, for instance a
Fréchet space. A Schwartz function `Φ` acts on `V` by the continuous operator
`π(Φ) v = ∫ Φ g • π g v dμ`, a weak integral
(`ContRepresentation.hasWeakIntegral_schwartzIntegratedOperator`). -/
def schwartzIntegratedOperator : LieSchwartzFunction I H →ₗ[ℂ] V →L[ℂ] V where
  toFun Φ := ⟨schwartzAction hm hπ hH Φ, by
    refine (PolynormableSpace.withSeminorms ℂ V).continuous_of_continuous_comp _ fun p ↦ ?_
    obtain ⟨q, hq, n, h⟩ := exists_seminorm_schwartzAction_le (I := I) hm hπ hH p.property
    exact Seminorm.continuous_of_le (q := (seminorm n [] [] Φ).toNNReal • q)
      (hq.const_smul (seminorm n [] [] Φ).toNNReal) fun v ↦ (h Φ v).trans <| by
        rw [smul_apply, NNReal.smul_def, smul_eq_mul]
        gcongr
        exact Real.le_coe_toNNReal _⟩
  map_add' Φ Ψ := ContinuousLinearMap.ext fun v ↦ by simp
  map_smul' c Φ := ContinuousLinearMap.ext fun v ↦ by simp

/-- The vector `π(Φ) v` is the weak integral of `g ↦ Φ g • π g v`. -/
theorem hasWeakIntegral_schwartzIntegratedOperator (Φ : LieSchwartzFunction I H) (v : V) :
    HasWeakIntegral (fun g ↦ Φ g • π g v) μ (schwartzIntegratedOperator hm hπ hH Φ v) :=
  hasWeakIntegral_schwartzAction hm hπ hH Φ v

/-- A continuous functional takes `π(Φ) v` to the integral of a matrix coefficient. -/
theorem strongDual_apply_schwartzIntegratedOperator (ℓ : StrongDual ℂ V)
    (Φ : LieSchwartzFunction I H) (v : V) :
    ℓ (schwartzIntegratedOperator hm hπ hH Φ v) = ∫ g, Φ g * ℓ (π g v) ∂μ := by
  simpa using ((hasWeakIntegral_schwartzIntegratedOperator hm hπ hH Φ v).integral_apply ℓ).symm

/-- **Continuity estimate**: for every continuous seminorm `p` there are a continuous seminorm `q`
and an exponent `n` with `p (π(Φ) v) ≤ ‖Φ‖ₙ * q v`, where `‖Φ‖ₙ = sup_g H g ^ n * ‖Φ g‖`. -/
theorem exists_seminorm_schwartzIntegratedOperator_le {p : Seminorm ℂ V} (hp : Continuous p) :
    ∃ q : Seminorm ℂ V, Continuous q ∧ ∃ n : ℕ, ∀ (Φ : LieSchwartzFunction I H) (v : V),
      p (schwartzIntegratedOperator hm hπ hH Φ v) ≤ seminorm n [] [] Φ * q v :=
  exists_seminorm_schwartzAction_le hm hπ hH hp

/-- **The Schwartz functions act jointly continuously**: `(Φ, v) ↦ π(Φ) v` is continuous. -/
theorem continuous_schwartzIntegratedOperator :
    Continuous fun x : LieSchwartzFunction I H × V ↦ schwartzIntegratedOperator hm hπ hH x.1 x.2 :=
  (withSeminorms I H).continuous_bilinear_of_seminorm_le (PolynormableSpace.withSeminorms ℂ V)
    (PolynormableSpace.withSeminorms ℂ V)
    (ContinuousLinearMap.coeLM ℂ ∘ₗ schwartzIntegratedOperator hm hπ hH) fun p ↦ by
      obtain ⟨q, hq, n, h⟩ :=
        exists_seminorm_schwartzIntegratedOperator_le (I := I) hm hπ hH p.property
      exact ⟨{(n, [], [])}, {⟨q, hq⟩}, 1, fun Φ v ↦ by simpa using h Φ v⟩

/-- **Functoriality.** A continuous linear map which intertwines two representations of moderate
growth intertwines the actions of the Schwartz functions. -/
theorem map_schwartzIntegratedOperator {W : Type*} [AddCommGroup W] [Module ℂ W] [UniformSpace W]
    [IsUniformAddGroup W] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
    {σ : ContRepresentation ℂ G W} (hm' : σ.IsOfModerateGrowth H)
    (hσ : ∀ w, Continuous fun g ↦ σ g w) (T : V →L[ℂ] W) (hT : ∀ g v, T (π g v) = σ g (T v))
    (Φ : LieSchwartzFunction I H) (v : V) :
    T (schwartzIntegratedOperator hm hπ hH Φ v) =
      schwartzIntegratedOperator hm' hσ hH Φ (T v) :=
  ((hasWeakIntegral_schwartzIntegratedOperator hm hπ hH Φ v).map T).unique ℂ <| by
    simpa only [map_smul, hT] using hasWeakIntegral_schwartzIntegratedOperator hm' hσ hH Φ (T v)

/-- **Closed invariant subspaces are stable under the Schwartz functions.** -/
theorem schwartzIntegratedOperator_mem {W : Submodule ℂ V} (hW : IsClosed (W : Set V))
    (hinv : ∀ g, ∀ v ∈ W, π g v ∈ W) (Φ : LieSchwartzFunction I H) {v : V} (hv : v ∈ W) :
    schwartzIntegratedOperator hm hπ hH Φ v ∈ W :=
  (hasWeakIntegral_schwartzIntegratedOperator hm hπ hH Φ v).mem hW <|
    .of_forall fun g ↦ W.smul_mem _ (hinv g v hv)

/-- On an invariant vector a Schwartz function acts by its integral. -/
theorem schwartzIntegratedOperator_apply_of_forall_eq (Φ : LieSchwartzFunction I H) {v : V}
    (hv : ∀ g, π g v = v) :
    schwartzIntegratedOperator hm hπ hH Φ v = (∫ g, Φ g ∂μ) • v := by
  refine (hasWeakIntegral_schwartzIntegratedOperator hm hπ hH Φ v).unique ℂ ?_
  simpa only [hv, ContinuousLinearMap.toSpanSingleton_apply] using
    (Φ.integrable hH).hasWeakIntegral.map (ContinuousLinearMap.toSpanSingleton ℂ v)

/-! ### Translation -/

/-- **Right translation.** If right translation by `y` preserves `μ`, for instance if `μ` is right
invariant, then `π(Φ) ∘ π y = π(R_{y⁻¹} Φ)`, where `R_y Φ = Φ (· * y)`. -/
theorem schwartzIntegratedOperator_comp {y : G} (hμ : MeasurePreserving (· * y) μ μ)
    (Φ : LieSchwartzFunction I H) :
    schwartzIntegratedOperator hm hπ hH Φ ∘L π y =
      schwartzIntegratedOperator hm hπ hH (rightTranslate y⁻¹ Φ) :=
  ContinuousLinearMap.ext fun v ↦
    (hasWeakIntegral_schwartzIntegratedOperator hm hπ hH Φ (π y v)).unique ℂ <| by
      simpa [mul_apply_eq_comp] using (hasWeakIntegral_schwartzIntegratedOperator hm hπ hH
        (rightTranslate y⁻¹ Φ) v).comp_measurePreserving hμ

/-- **Left translation.** If left translation by `y` preserves `μ`, for instance if `μ` is left
invariant, then `π y ∘ π(Φ) = π(L_y Φ)`, where `L_y Φ = Φ (y⁻¹ * ·)`. -/
theorem comp_schwartzIntegratedOperator {y : G} (hμ : MeasurePreserving (y * ·) μ μ)
    (Φ : LieSchwartzFunction I H) :
    π y ∘L schwartzIntegratedOperator hm hπ hH Φ =
      schwartzIntegratedOperator hm hπ hH (leftTranslate y Φ) :=
  ContinuousLinearMap.ext fun v ↦ ((hasWeakIntegral_schwartzIntegratedOperator hm hπ hH Φ v).map
    (π y : V →L[ℂ] V)).unique ℂ <| by
      simpa [mul_apply_eq_comp] using (hasWeakIntegral_schwartzIntegratedOperator hm hπ hH
        (leftTranslate y Φ) v).comp_measurePreserving hμ

end Operator

/-! ### Convolution -/

section Convolution

variable [BorelSpace G] [SecondCountableTopology G]

omit [PolynormableSpace ℂ V] in
/-- The integrand on `G × G` behind `π(Φ ⋆ Ψ) = π(Φ) π(Ψ)` is integrable. -/
private theorem integrable_mul_smul_strongDual
    (hm : π.IsOfModerateGrowth H) (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hH : H.HasIntegrableInvPow μ) (ℓ : StrongDual ℂ V) (Φ Ψ : LieSchwartzFunction I H) (v : V) :
    Integrable (fun x : G × G ↦ (Φ x.1 * Ψ x.2) • ℓ (π (x.1 * x.2) v)) (μ.prod μ) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := hH.sigmaFinite
  obtain ⟨q, hq, n, hn⟩ := isOfModerateGrowth_iff.1 hm (p := ℓ.toLinearMap.toSeminorm)
    (by simpa only [LinearMap.coe_toSeminorm, ContinuousLinearMap.coe_coe] using ℓ.continuous.norm)
  simp only [LinearMap.toSeminorm_apply, ContinuousLinearMap.coe_coe] at hn
  obtain ⟨q', -, k, hk⟩ := isOfModerateGrowth_iff.1 hm hq
  have hi (Θ : LieSchwartzFunction I H) (r : ℕ) : Integrable (fun g ↦ H g ^ r * ‖Θ g‖) μ := by
    simpa using integrable_pow_mul_invariantDeriv hH r [] [] Θ
  have hc : Continuous fun x : G × G ↦ (Φ x.1 * Ψ x.2) • ℓ (π (x.1 * x.2) v) := by
    have := ℓ.continuous.comp ((hπ v).comp continuous_mul)
    exact ((Φ.continuous.comp continuous_fst).mul (Ψ.continuous.comp continuous_snd)).smul this
  refine (((hi Φ n).mul_prod (hi Ψ k)).mul_const (q' v)).mono' hc.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have h₁ : ‖ℓ (π (x.1 * x.2) v)‖ ≤ H x.1 ^ n * (H x.2 ^ k * q' v) := by
    rw [map_mul, mul_apply_eq_comp]
    have := H.nonneg x.1
    exact (hn x.1 (π x.2 v)).trans (by gcongr; exact hk x.2 v)
  calc ‖(Φ x.1 * Ψ x.2) • ℓ (π (x.1 * x.2) v)‖
      ≤ ‖Φ x.1‖ * ‖Ψ x.2‖ * (H x.1 ^ n * (H x.2 ^ k * q' v)) := by
        rw [norm_smul, norm_mul]
        gcongr
    _ = H x.1 ^ n * ‖Φ x.1‖ * (H x.2 ^ k * ‖Ψ x.2‖) * q' v := by ring

/-- **Convolution acts by composition**: `π(Φ ⋆ Ψ) = π(Φ) ∘ π(Ψ)` for a left-invariant measure. So
`V` is a module over the convolution algebra of Schwartz functions. -/
theorem schwartzIntegratedOperator_convolution [FiniteDimensional ℝ E] [I.Boundaryless]
    [CompleteSpace V] [T2Space V] [μ.IsMulLeftInvariant] (hm : π.IsOfModerateGrowth H)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hH : H.HasIntegrableInvPow μ)
    (Φ Ψ : LieSchwartzFunction I H) :
    schwartzIntegratedOperator hm hπ hH (convolution hH Φ Ψ) =
      schwartzIntegratedOperator hm hπ hH Φ ∘L schwartzIntegratedOperator hm hπ hH Ψ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := hH.sigmaFinite
  ext v
  have h := hasWeakIntegral_schwartzIntegratedOperator hm hπ hH (convolution hH Φ Ψ) v
  refine h.unique ℂ ((hasWeakIntegral_iff_forall_strongDual ℂ).2 fun ℓ ↦
    ⟨h.integrable_apply ℓ, ?_⟩)
  simp only [map_smul, coe_convolution]
  rw [integral_mconvolution_smul (integrable_mul_smul_strongDual hm hπ hH ℓ Φ Ψ v)]
  rw [ContinuousLinearMap.comp_apply, strongDual_apply_schwartzIntegratedOperator]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simpa [mul_apply_eq_comp] using congrArg (Φ g * ·)
    (strongDual_apply_schwartzIntegratedOperator hm hπ hH (ℓ ∘L (π g : V →L[ℂ] V)) Ψ v).symm

end Convolution

/-! ### Test functions -/

/-- On a Banach space `π(Φ) v` is the Bochner integral `∫ g, Φ g • π g v ∂μ`. -/
theorem schwartzIntegratedOperator_apply [OpensMeasurableSpace G]
    [SecondCountableTopology G] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {σ : ContRepresentation ℂ G W} (hm : σ.IsOfModerateGrowth H)
    (hσ : ∀ w, Continuous fun g ↦ σ g w) (hH : H.HasIntegrableInvPow μ)
    (Φ : LieSchwartzFunction I H) (w : W) :
    schwartzIntegratedOperator hm hσ hH Φ w = ∫ g, Φ g • σ g w ∂μ := by
  have h : HasModerateGrowth H fun g ↦ σ g w :=
    .of_norm_le_mul (isOfModerateGrowth_iff_hasModerateGrowth.1 hm)
      (.of_bounded (f := fun _ ↦ w) fun _ ↦ le_rfl) H.nonneg fun g ↦ (σ g : W →L[ℂ] W).le_opNorm w
  exact (hasWeakIntegral_schwartzIntegratedOperator hm hσ hH Φ w).unique ℂ
    (Φ.integrable_smul_of_hasModerateGrowth hH (hσ w).aestronglyMeasurable h).hasWeakIntegral

/-- On a Banach space the operator of a test function is
`ContRepresentation.lieIntegratedOperator`. -/
theorem schwartzIntegratedOperator_ofTestFunction [OpensMeasurableSpace G] [FiniteDimensional ℝ E]
    [SecondCountableTopology G] [IsFiniteMeasureOnCompacts μ] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {σ : ContRepresentation ℂ G W}
    (hm : σ.IsOfModerateGrowth H) (hσ : ∀ w, Continuous fun g ↦ σ g w)
    (hH : H.HasIntegrableInvPow μ) (a : LieTestFunction I G) :
    schwartzIntegratedOperator hm hσ hH (ofTestFunction I H a) = lieIntegratedOperator σ hσ μ a :=
  ContinuousLinearMap.ext fun w ↦ by
    simp [schwartzIntegratedOperator_apply, lieIntegratedOperator_apply]

/-! ### Approximate identities and density -/

section Density

variable [OpensMeasurableSpace G] [FiniteDimensional ℝ E] [SecondCountableTopology G]
  [CompleteSpace V] [T2Space V] [μ.IsOpenPosMeasure]
  (hm : π.IsOfModerateGrowth H) (hπ : ∀ v, Continuous fun g ↦ π g v)
  (hH : H.HasIntegrableInvPow μ)

variable (I) in
/-- **Approximate identity.** The operators of a smooth approximate identity converge strongly to
the identity: `π(u_U) v → v` as the identity neighbourhood `U` shrinks. -/
theorem tendsto_schwartzIntegratedOperator_smoothApproximateIdentity
    [IsFiniteMeasureOnCompacts μ] (v : V) :
    Tendsto (fun U ↦ schwartzIntegratedOperator hm hπ hH
      (ofTestFunction I H (LieTestFunction.smoothApproximateIdentity I μ U)) v) atBot (𝓝 v) := by
  refine (PolynormableSpace.withSeminorms ℂ V).tendsto_nhds_iff_tendsto_zero.2 fun p ↦ ?_
  let u (U : TopologicalSpace.OpenNhdsOf (1 : G)) := LieTestFunction.smoothApproximateIdentity I μ U
  have hφ : Continuous fun g ↦ π g v - v := (hπ v).sub continuous_const
  have hlim := (Complex.continuous_re.tendsto _).comp
    (LieTestFunction.tendsto_integral_smoothApproximateIdentity_smul I μ
      (Complex.continuous_ofReal.comp (p.property.comp hφ)))
  simp only [map_one, one_apply_eq_self, sub_self, map_zero, Function.comp_def,
    Complex.ofReal_zero, Complex.zero_re] at hlim
  refine squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun U ↦ ?_) hlim
  have hw : HasWeakIntegral (fun g ↦ u U g • (π g v - v)) μ
      (schwartzIntegratedOperator hm hπ hH (ofTestFunction I H (u U)) v - v) := by
    have h1 := ((ofTestFunction I H (u U)).integrable hH).hasWeakIntegral.map
      (ContinuousLinearMap.toSpanSingleton ℂ v)
    simpa [u, smul_sub, Pi.sub_def] using
      (hasWeakIntegral_schwartzIntegratedOperator hm hπ hH (ofTestFunction I H (u U)) v).sub h1
  have hpu (g : G) : p.val (u U g • (π g v - v)) = (u U g • (p.val (π g v - v) : ℂ)).re := by
    have h := congrArg Complex.re <| Complex.norm_of_nonneg'
      (LieTestFunction.smoothApproximateIdentity_nonneg I μ U g)
    rw [Complex.ofReal_re] at h
    rw [map_smul_eq_mul, smul_eq_mul, Complex.re_mul_ofReal, h]
  have hi : Integrable (fun g ↦ u U g • (p.val (π g v - v) : ℂ)) μ :=
    ((u U).continuous.smul (Complex.continuous_ofReal.comp
      (p.property.comp hφ))).integrable_of_hasCompactSupport (u U).hasCompactSupport.smul_right
  calc p.val (schwartzIntegratedOperator hm hπ hH (ofTestFunction I H (u U)) v - v)
      ≤ ∫ g, p.val (u U g • (π g v - v)) ∂μ :=
        hw.seminorm_le p.property (by simpa only [hpu, RCLike.re_eq_complex_re] using hi.re)
    _ = (∫ g, u U g • (p.val (π g v - v) : ℂ) ∂μ).re := by
        simpa only [hpu, RCLike.re_eq_complex_re] using integral_re hi

/-- **The vectors `π(Φ) v` span a dense subspace of `V`.** -/
theorem dense_span_range_schwartzIntegratedOperator :
    Dense (Submodule.span ℂ {w | ∃ (Φ : LieSchwartzFunction I H) (v : V),
      schwartzIntegratedOperator hm hπ hH Φ v = w} : Set V) := fun v ↦ by
  have := hH.isLocallyFiniteMeasure
  exact mem_closure_of_tendsto
    (tendsto_schwartzIntegratedOperator_smoothApproximateIdentity I hm hπ hH v)
    (.of_forall fun _ ↦ Submodule.subset_span ⟨_, v, rfl⟩)

/-- **A vector killed by all Schwartz functions is zero.** -/
theorem forall_schwartzIntegratedOperator_eq_zero_iff {v : V} :
    (∀ Φ : LieSchwartzFunction I H, schwartzIntegratedOperator hm hπ hH Φ v = 0) ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h Φ ↦ by rw [h, map_zero]⟩
  have := hH.isLocallyFiniteMeasure
  have hv := tendsto_schwartzIntegratedOperator_smoothApproximateIdentity I hm hπ hH v
  simp only [h] at hv
  exact tendsto_nhds_unique hv tendsto_const_nhds

end Density

end ContRepresentation
