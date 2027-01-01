/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Height
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Basic
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Analysis.Sobolev.Conformal.Vanishing

/-!
# Nondegenerate solutions of the Floer equation are isolated

Let `M` be a manifold with a nondegenerate two-form `σ`, let `(K, J)` be Floer data over an open set
`U` of the plane, with values in `M`, with `K` of class `C²` and `J` of class `C¹`, and let `ρ` be a
conformal weight on `U`. A solution `u : U → M` of the Floer equation is **nondegenerate** if its
linearized Floer operator is an isomorphism `W^{1,p}_0(U, F) → Lᵖ(U, F)` for the metric
`ρ (ds² + dt²)`, in a chart along `u` with uniform coefficients
(`TauCeti.SmoothTwoForm.IsFloerChart`). This file shows that a nondegenerate solution is isolated
among all solutions in the topology of uniform convergence on `U`, if `U` has a height function
(`TauCeti.ConformalSobolev.IsHeight`), as domains with cylindrical ends do.

In the topology of locally uniform convergence, in which moduli spaces are compact up to breaking
and bubbling, a solution need not be isolated among all solutions, since energy may escape along the
ends. It is isolated in every class of solutions in which locally uniform convergence to `u` is
uniform. For pairs of pants these are the solutions with the orbits and the class of `u`.

## The proof

In the chart a solution near `u` is a small section `ξ` with values in `F` which solves a
quasilinear first-order equation with solution `0`, whose linearization at `0` is the operator
above. By `TauCeti.ConformalSobolev.IsHeight.exists_pos_forall_eqOn_zero_of_isUniformlyC1On` a
uniformly small solution vanishes. This does not need the exponential decay of `ξ` along the ends.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `HasBijectiveFloerLinearization`: the linearized Floer operator along `u` is an isomorphism in a
  chart with uniform coefficients.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerChart.exists_isOpen_forall_eqOn`: solutions uniformly near `u` are equal to `u` if the
  linearized operator is injective with closed range.
* `HasBijectiveFloerLinearization.eventually_nhds_eq_of_forall_seq`: nondegenerate solutions are
  isolated for the topology of locally uniform convergence, in every class of solutions in which
  locally uniform convergence to `u` is uniform, if `M` is pseudometrizable.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1, on moduli spaces near regular curves, and
  Section 8.1, on perturbed pseudoholomorphic curves.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of surfaces with cylindrical ends.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function Metric Set TauCeti.ConformalSobolev
  TauCeti.Floer
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M]

section Definition

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- **Maps with bijective linearized Floer operator.** Let `U` be a subset of the plane and `ρ` a
weight on it. A map `u : U → M` has bijective linearization for the data `(K, J)` if for a chart `Φ`
along `u` with uniform coefficients (`TauCeti.SmoothTwoForm.IsFloerChart`), a torsion-free
connection on `TM` and some `1 < p < ∞` the linearized Floer operator in the chart is an isomorphism
from `W^{1,p}_0(U, F)` to `Lᵖ(U, F)`, for the metric `ρ (ds² + dt²)`. The complex inner product
space `F` is the model of the fibres of `u^* TM`. A solution of the Floer equation with this
property is *nondegenerate*; the definition constrains the linearization only, and does not imply
that `u` solves the Floer equation. -/
def HasBijectiveFloerLinearization (σ : SmoothTwoForm I M) (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ)
    (K : ℂ → M → ℂ →L[ℝ] ℝ) (J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x))
    (u : ℝ × ℝ → M) : Prop :=
  ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerChart σ U ρ K J u Φ r ∧
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.IsTorsionFree ∧
      ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), 1 < p ∧ p ≠ ∞ ∧
        Bijective ((jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov ρ
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
              (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
              fun z ↦ fiberChartFrame I Φ z 0)).comp
          (ConformalSobolev.W1p F U ρ p).subtypeL)

end Definition

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {σ : SmoothTwoForm I M} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u u' : ℝ × ℝ → M}

/-- The defining property of maps with bijective linearized Floer operator. -/
theorem hasBijectiveFloerLinearization_iff : HasBijectiveFloerLinearization F σ U ρ K J u ↔
  ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerChart σ U ρ K J u Φ r ∧
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.IsTorsionFree ∧
      ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), 1 < p ∧ p ≠ ∞ ∧
        Bijective ((jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov ρ
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
              (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
              fun z ↦ fiberChartFrame I Φ z 0)).comp
          (ConformalSobolev.W1p F U ρ p).subtypeL) :=
  Iff.rfl

/-- Whether the linearized Floer operator along `u` is bijective depends only on the values of `u`
on `U`. -/
theorem HasBijectiveFloerLinearization.congr (hu : HasBijectiveFloerLinearization F σ U ρ K J u)
    (h : EqOn u u' U) : HasBijectiveFloerLinearization F σ U ρ K J u' :=
  let ⟨Φ, r, hΦ, h'⟩ := hu
  ⟨Φ, r, hΦ.congr h, h'⟩

variable {τ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
  (hu : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
    (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
  (hσ : σ.IsNondegenerate)
  (hK : ∀ z ∈ U, ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))

include hρ hτ hu hσ hK hJ

/-- **A nondegenerate solution of the Floer equation is isolated in `C⁰`, uniformly over `U`.** Let
`σ` be a nondegenerate two-form on `M`, and `ρ` a weight on the open set `U` which has a height
function. Let `Φ` be a chart with uniform
coefficients along a solution `u` of the Floer equation, for data with `K` of class `C²` and `J` of
class `C¹`, and suppose that for a torsion-free connection and some `1 < p < ∞` the linearized
operator in the chart is injective with closed range on `W^{1,p}_0(U, F)`. Then there is a
neighbourhood `D` of the diagonal of `M` such that every `C¹` solution `v` for which
`(u z, v z) ∈ D` for all `z ∈ U` is equal to `u` on `U`. -/
theorem IsFloerChart.exists_isOpen_forall_eqOn {Φ : ℝ × ℝ → F → M} {r : ℝ}
    (hΦ : IsFloerChart σ U ρ K J u Φ r)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (hD :
      let D := (jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov ρ
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
            fun z ↦ fiberChartFrame I Φ z 0)).comp (ConformalSobolev.W1p F U ρ p).subtypeL
      Injective D ∧ IsClosed (range D)) :
    ∃ D : Set (M × M), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧
      ∀ {v : ℝ × ℝ → M}, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U →
        (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
          (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap) →
        (∀ z ∈ U, (u z, v z) ∈ D) → EqOn u v U := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hU := hρ.isOpen
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hΦ.pos
  have hfl := hΦ.floerOperator_eq_zero hU hu
  rw [jetOperator_congr_ae ((ae_areaMeasure_mem hU.measurableSet).mono
    fun z hz ↦ hΦ.floerFrameConformalJetCoeff_eq hU hu hσ hK hJ htor hz)] at hD
  obtain ⟨ε, hε, h⟩ := hτ.exists_pos_forall_eqOn_zero_of_isUniformlyC1On
    (C := 1) hρ hp hpt hΦ.pos hΦ.isUniformlyC1On_structure (fun z hz ↦ by
      rw [hΦ.fiberChartStructure_zero hz]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [norm_smul])
    hΦ.isUniformlyC1On_zerothOrder (fun z hz ↦ by
      rw [(σ.fiberChartZerothOrder_eq_zero_iff _ _ _ (hΦ.isInvertible z hz 0 h0)).2 (hfl z hz),
        smul_zero]) hD.1 hD.2
  obtain ⟨D, hDo, hDd, hDr⟩ := hΦ.exists_isOpen (min ε r) (lt_min hε hΦ.pos)
  refine ⟨D, hDo, hDd, fun {v} hv hvfl hvD ↦ ?_⟩
  choose! ξ hξ using fun z hz ↦ hDr z hz (v z) (hvD z hz)
  have hξr (z) (hz : z ∈ U) : ξ z ∈ ball 0 r ∧ Φ z (ξ z) = v z :=
    ⟨ball_subset_ball (min_le_right _ _) (hξ z hz).1, (hξ z hz).2⟩
  have hξc := hΦ.contDiffOn_of_apply_eq hU le_rfl (by simp) hv hξr
  -- The Floer operator of `Φ(·, ξ)` vanishes, since that of `v` does.
  have hfl' (z) (hz : z ∈ U) : σ.floerOperator
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z (ξ z)) z = 0 := by
    rw [← σ.floerOperator_congr_of_eventuallyEq _ _ _
      (eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ (hξr w hw).2.symm),
      (σ.floerOperator_eq_zero_iff J _ _ ((hv.contMDiffAt
        (hU.mem_nhds hz)).mdifferentiableAt one_ne_zero)).2 (hvfl z hz), map_zero]
  have hξ0 := h hξc (fun z hz ↦ mem_ball_zero_iff.1 (ball_subset_ball (min_le_left _ _)
    (hξ z hz).1)) fun z hz ↦ (σ.floerOperator_fiberChart_eq_zero_iff_orthonormalJet _ _ _
      (hρ.pos z hz) ((hΦ.contMDiffOn.contMDiffAt ((hU.prod isOpen_ball).mem_nhds
        ⟨hz, (hξr z hz).1⟩)).mdifferentiableAt (by simp)) (hΦ.isInvertible z hz _ (hξr z hz).1)
      ((hξc.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)).1 (hfl' z hz)
  intro z hz
  rw [← hΦ.apply_zero z hz, ← (hξr z hz).2, hξ0 hz, Pi.zero_apply]

/-- **Nondegenerate solutions of the Floer equation are isolated.** Let `M` be a pseudometrizable
manifold with a nondegenerate two-form `σ`. Let `ρ` be a weight on the open set `U` which has a
height function, and let `u` be a nondegenerate solution of the Floer equation
on `U`, for data with `K` of class `C²` and `J` of class `C¹`. Let `P` be a class of `C¹` solutions
such that every sequence in `P` which converges to `u` locally uniformly on `U` converges uniformly:
for every neighbourhood `D` of the diagonal of `M`, almost all of its members `v` satisfy
`(u z, v z) ∈ D` for all `z ∈ U`. Then near the restriction `f` of `u` in `C(U, M)`, that is, near
`f` locally uniformly on `U`, there is no other restriction of a member of `P`. -/
theorem HasBijectiveFloerLinearization.eventually_nhds_eq_of_forall_seq
    [TopologicalSpace.PseudoMetrizableSpace M]
    (hnu : HasBijectiveFloerLinearization F σ U ρ K J u) {P : (ℝ × ℝ → M) → Prop}
    (hP : ∀ v, P v → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U ∧
      ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hunif : ∀ v : ℕ → ℝ × ℝ → M, (∀ k, P (v k)) →
      (∀ z ∈ U, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ v p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (u z))) →
      ∀ D : Set (M × M), IsOpen D → (∀ y, (y, y) ∈ D) →
        ∀ᶠ k in atTop, ∀ z ∈ U, (u z, v k z) ∈ D)
    {f : C(U, M)} (hf : ∀ z, f z = u z) :
    ∀ᶠ g in 𝓝 f, ∀ v, P v → (∀ z : U, g z = v z) → g = f := by
  have hU := hρ.isOpen
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨Φ, r, hΦ, cov, htor, p, _, hp, hpt, hD⟩ := hnu
  obtain ⟨D, hDo, hdiag, hDu⟩ := hΦ.exists_isOpen_forall_eqOn hρ hτ hu hσ hK hJ htor hp hpt
    ⟨hD.1, by rw [hD.2.range_eq]; exact isClosed_univ⟩
  -- Otherwise there is a sequence of such solutions converging to `u` locally uniformly on `U`.
  by_contra hcon
  obtain ⟨g, hg, h⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at h
  choose v hv hgv hgf using h
  have hlim (z) (hz : z ∈ U) :
      Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ v p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (u z)) := by
    have h : Tendsto (fun p : ℕ × U ↦ g p.1 p.2) (atTop ×ˢ 𝓝 ⟨z, hz⟩) (𝓝 (f ⟨z, hz⟩)) :=
      (continuous_eval.tendsto (f, (⟨z, hz⟩ : U))).comp
        ((hg.comp tendsto_fst).prodMk_nhds tendsto_snd)
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨z, hz⟩, ← map_id (f := atTop),
      prod_map_map_eq, tendsto_map'_iff, ← hf ⟨z, hz⟩]
    exact h.congr fun p ↦ hgv p.1 p.2
  obtain ⟨k, hk⟩ := (hunif v hv hlim D hDo hdiag).exists
  exact hgf k <| ContinuousMap.ext fun z ↦ (hgv k z).trans
    ((hDu (hP _ (hv k)).1 (hP _ (hv k)).2 hk z.property).symm.trans (hf z).symm)

end TauCeti.SmoothTwoForm
