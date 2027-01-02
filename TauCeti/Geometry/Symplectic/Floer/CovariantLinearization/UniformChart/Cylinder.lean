/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Basic
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Sobolev.Cylinder.Vanishing

/-!
# Nondegenerate Floer cylinders are isolated

Let `M` be a manifold with a nondegenerate two-form `σ`, and let `(K, J)` be Floer data on the
cylinder `ℝ × S¹` with values in `M`, with `K` of class `C²` and `J` of class `C¹`. Maps of the
cylinder are maps `u : ℝ × ℝ → M` of period one in the second variable `t`. A solution `u` of the
Floer equation is **nondegenerate** if its linearized Floer operator is an isomorphism
`W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)`, in a chart along `u` which has period one in `t` and uniform
coefficients for the flat metric `ds² + dt²` (`TauCeti.SmoothTwoForm.IsFloerChart`). This file shows
that a nondegenerate solution is isolated among all `C²` solutions of period one in the topology of
uniform convergence on the cylinder.

In the topology of locally uniform convergence, in which moduli spaces are compact up to breaking
and bubbling, a solution need not be isolated among all these solutions, since energy may escape
along the ends. It is isolated in every class of `C²` solutions of period one in which locally
uniform convergence to `u` is uniform.

The corresponding statements for domains in the plane, such as the pair of pants and the plane with
their cylindrical metrics, are in
`TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Isolation`. There the Sobolev
spaces are those of sections over the domain, and here they are those of periodic sections over the
universal cover of the cylinder.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `HasBijectiveCylinderFloerLinearization`: the linearized Floer operator along a map of the
  cylinder is an isomorphism in a periodic chart with uniform coefficients.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerChart.exists_isOpen_forall_eq_of_periodic`: periodic `C²` solutions uniformly near `u` are
  equal to `u` if the linearized operator is injective with closed range.
* `HasBijectiveCylinderFloerLinearization.eventually_nhds_eq_of_forall_seq`: nondegenerate solutions
  are isolated for the topology of locally uniform convergence, in every class of periodic `C²`
  solutions in which locally uniform convergence to `u` is uniform, if `M` is pseudometrizable.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, Section 2, on the linearized operator and the moduli spaces of
  Floer cylinders.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1, on moduli spaces near regular curves.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function Metric Set TauCeti.ConformalSobolev
  TauCeti.Floer
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M]

section Definition

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- **Maps of the cylinder with bijective linearized Floer operator.** A map `u : ℝ × ℝ → M`, of
period one in the second variable, has bijective linearization on the cylinder for the data `(K, J)`
if for a chart `Φ` along `u` which has period one and uniform coefficients for the weight `1`
(`TauCeti.SmoothTwoForm.IsFloerChart`), a torsion-free connection on `TM` and some `1 < p < ∞` the
linearized Floer operator in the chart is an isomorphism from `W^{1,p}(ℝ × S¹, F)` to
`Lᵖ(ℝ × S¹, F)`. The complex inner product space `F` is the model of the fibres of `u^* TM`. A
solution of the Floer equation with this property is *nondegenerate*; the definition constrains the
linearization only, and does not imply that `u` solves the Floer equation. That `u` has period one
follows from the periodicity of the chart. -/
def HasBijectiveCylinderFloerLinearization (σ : SmoothTwoForm I M) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)) (u : ℝ × ℝ → M) : Prop :=
  ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerChart σ univ (fun _ ↦ 1) K J u Φ r ∧
    (∀ z, Φ (z + (0, 1)) = Φ z) ∧
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.IsTorsionFree ∧
      ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), 1 < p ∧ p ≠ ∞ ∧
        Bijective ((jetOperator p stripMeasure (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
              (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
              fun z ↦ fiberChartFrame I Φ z 0)).comp
          (CylinderSobolev.W1p F p).subtypeL)

end Definition

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}

/-- The defining property of maps of the cylinder with bijective linearized Floer operator. -/
theorem hasBijectiveCylinderFloerLinearization_iff :
    HasBijectiveCylinderFloerLinearization F σ K J u ↔
      ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerChart σ univ (fun _ ↦ 1) K J u Φ r ∧
        (∀ z, Φ (z + (0, 1)) = Φ z) ∧
        ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.IsTorsionFree ∧
          ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), 1 < p ∧ p ≠ ∞ ∧
            Bijective ((jetOperator p stripMeasure (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
                  fun z ↦ fiberChartFrame I Φ z 0)).comp
              (CylinderSobolev.W1p F p).subtypeL) :=
  Iff.rfl

/-- A map of the cylinder with bijective linearized Floer operator has period one. -/
theorem HasBijectiveCylinderFloerLinearization.map_add_period
    (hu : HasBijectiveCylinderFloerLinearization F σ K J u) (z : ℝ × ℝ) : u (z + (0, 1)) = u z := by
  obtain ⟨Φ, r, hΦ, hper, -⟩ := hu
  rw [← hΦ.apply_zero _ (mem_univ _), hper, hΦ.apply_zero _ (mem_univ _)]

variable
  (hu : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
    (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
  (hσ : σ.IsNondegenerate)
  (hK : ∀ (z : ℝ × ℝ) (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))

include hu hσ hK hJ

/-- **A nondegenerate Floer cylinder is isolated in `C⁰`, uniformly over the cylinder.** Let `σ` be
a nondegenerate two-form on `M`. Let `Φ` be a chart with uniform coefficients along a solution `u`
of the Floer equation on `ℝ × ℝ`, of period one in the second variable, for data with `K` of class
`C²` and `J` of class `C¹`, and suppose that for a torsion-free connection and some `1 < p < ∞` the
linearized operator in the chart is injective with closed range on `W^{1,p}(ℝ × S¹, F)`. Then there
is a neighbourhood `D` of the diagonal of `M` such that every `C²` solution `v` of period one for
which `(u z, v z) ∈ D` for all `z` is equal to `u`. -/
theorem IsFloerChart.exists_isOpen_forall_eq_of_periodic {Φ : ℝ × ℝ → F → M} {r : ℝ}
    (hΦ : IsFloerChart σ univ (fun _ ↦ 1) K J u Φ r) (hper : ∀ z, Φ (z + (0, 1)) = Φ z)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (hD :
      let D := (jetOperator p stripMeasure (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
            fun z ↦ fiberChartFrame I Φ z 0)).comp (CylinderSobolev.W1p F p).subtypeL
      Injective D ∧ IsClosed (range D)) :
    ∃ D : Set (M × M), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧
      ∀ {v : ℝ × ℝ → M}, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v → (∀ z, v (z + (0, 1)) = v z) →
        (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
          (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap) →
        (∀ z, (u z, v z) ∈ D) → v = u := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have := FiniteDimensional.completeSpace ℝ F
  have hu' (z : ℝ × ℝ) (_ : z ∈ univ) := hu z
  rw [jetOperator_congr_ae (.of_forall fun z ↦ hΦ.floerFrameConformalJetCoeff_eq isOpen_univ hu' hσ
    (fun z _ ↦ hK z) hJ htor (mem_univ z))] at hD
  obtain ⟨ε, hε, h⟩ := CylinderSobolev.exists_pos_forall_eq_zero_of_isUniformlyC1On (C := 1) hp hpt
    hΦ.pos hΦ.isUniformlyC1On_structure
    (fun z ↦ hΦ.norm_fiberChartStructure_zero_le (mem_univ z)) hΦ.isUniformlyC1On_zerothOrder
    (fun z ↦ by rw [hΦ.fiberChartZerothOrder_zero isOpen_univ hu' (mem_univ z), smul_zero])
    hD.1 hD.2
  obtain ⟨D, hDo, hDd, hDξ⟩ :=
    hΦ.exists_isOpen_forall_exists_add_eq_zero isOpen_univ (fun _ _ ↦ one_pos) hε
  refine ⟨D, hDo, hDd, fun {v} hv hvp hvfl hvD ↦ ?_⟩
  obtain ⟨ξ, hξc, hξ⟩ := hDξ one_le_two (by norm_num) hv.contMDiffOn (fun z _ ↦ hvfl z)
    fun z _ ↦ hvD z
  have hξ' (z) := hξ z (mem_univ z)
  -- The coordinate `ξ` has period one, as `v` and the chart do.
  have hξp : Periodic ξ (0, 1) := fun z ↦ by
    refine hΦ.injOn z (mem_univ _) (hξ' _).2.1 (hξ' _).2.1 ?_
    rw [(hξ' z).2.2.1, ← hper, ← hvp, (hξ' (z + (0, 1))).2.2.1]
  have hξ0 := h (contDiffOn_univ.1 hξc) (periodic_zero_prodMk_iff.1 hξp)
    (fun z ↦ (hξ' z).1) fun z ↦ by
    simpa only [orthonormalJet_apply, Real.sqrt_one, inv_one, one_smul] using (hξ' z).2.2.2
  ext z
  rw [← hΦ.apply_zero z (mem_univ z), ← (hξ' z).2.2.1, hξ0, Pi.zero_apply]

omit hu in
/-- **Nondegenerate Floer cylinders are isolated.** Let `M` be a pseudometrizable manifold with a
nondegenerate two-form `σ`, and let `f` be a nondegenerate solution of the Floer equation on the
cylinder, for data with `K` of class `C²` and `J` of class `C¹`. Let `P` be a class of `C²`
solutions of period one such that every sequence in `P` which converges to `f` locally uniformly
converges uniformly: for every neighbourhood `D` of the diagonal of `M`, almost all of its members
`v` satisfy `(f z, v z) ∈ D` for all `z`. Then near `f` in `C(ℝ × ℝ, M)`, that is, near `f` locally
uniformly, there is no other member of `P`. -/
theorem HasBijectiveCylinderFloerLinearization.eventually_nhds_eq_of_forall_seq
    [TopologicalSpace.PseudoMetrizableSpace M] {f : C(ℝ × ℝ, M)}
    (hnu : HasBijectiveCylinderFloerLinearization F σ K J f)
    (hf : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (f z))
      (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) f z).toLinearMap)
    {P : C(ℝ × ℝ, M) → Prop}
    (hP : ∀ v, P v → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧ (∀ z, v (z + (0, 1)) = v z) ∧
      ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hunif : ∀ v : ℕ → C(ℝ × ℝ, M), (∀ k, P (v k)) → Tendsto v atTop (𝓝 f) →
      ∀ D : Set (M × M), IsOpen D → (∀ y, (y, y) ∈ D) → ∀ᶠ k in atTop, ∀ z, (f z, v k z) ∈ D) :
    ∀ᶠ g in 𝓝 f, P g → g = f := by
  obtain ⟨Φ, r, hΦ, hper, cov, htor, p, _, hp, hpt, hD⟩ := hnu
  obtain ⟨D, hDo, hdiag, hDu⟩ := hΦ.exists_isOpen_forall_eq_of_periodic hf hσ hK hJ hper htor hp hpt
    ⟨hD.1, by rw [hD.2.range_eq]; exact isClosed_univ⟩
  -- Otherwise there is a sequence of such solutions converging to `f` locally uniformly.
  by_contra hcon
  obtain ⟨g, hg, h⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at h
  obtain ⟨k, hk⟩ := (hunif g (fun k ↦ (h k).1) hg D hDo hdiag).exists
  obtain ⟨hv, hvp, hvfl⟩ := hP _ (h k).1
  exact (h k).2 (DFunLike.coe_injective (hDu hv hvp hvfl hk))

end TauCeti.SmoothTwoForm
