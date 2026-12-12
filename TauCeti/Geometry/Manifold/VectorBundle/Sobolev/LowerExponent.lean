/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.LowerExponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Lp

/-!
# Lowering the exponent of the spaces `H^{s,p}` of a square chart partition

Let `A` be a square chart partition of a smooth real vector bundle `V → M`
(`TauCeti.SquareChartPartition`), which exists on every compact boundaryless manifold
(`TauCeti.exists_squareChartPartition`), with its Bessel-potential spaces `H^{s,p}` of real
functionals on the bundle tests of `V` (`TauCeti.SquareChartPartition.besselPotentialSpace`).

On `ℝⁿ` the spaces `H^{s,p}` for different exponents are not nested, because a function may decay
too slowly at infinity to lie in `L^q` for `q < p`. The spaces of `A` see only the localizations
`χᵢ Tᵢⱼ` of a functional, which are supported in the finitely many compact sets
`A.chartSupport i`, so this obstruction disappears. This file proves that for `1 < q ≤ p < ∞`,
**`H^{s,p} ⊆ H^{s,q}`**, for every real order `s`:

* a functional which is `H^{s,p}` with respect to `A` is `H^{s,q}` with respect to `A`
  (`TauCeti.SquareChartPartition.MemBesselPotential.mono_exponent`);
* the inclusion is a bounded operator
  `TauCeti.SquareChartPartition.besselPotentialExponentInclusion` between the Bessel-potential
  spaces, which represents the same functional on bundle tests
  (`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialExponentInclusion`);
* the inclusion has dense range
  (`TauCeti.SquareChartPartition.denseRange_besselPotentialExponentInclusion`), since the
  functionals reconstructed from tuples of Schwartz functions lie in every `H^{s,p}` and are dense
  in `H^{s,q}`.

A Schwartz function `φ` equal to `1` on every chart support exists
(`TauCeti.SquareChartPartition.exists_schwartzMap_eqOn_one_chartSupport`), and multiplication by
`φ` fixes every localization
(`TauCeti.SquareChartPartition.smulLeftCLM_localization_of_eqOn_one`). In each component the
inclusion is therefore multiplication by `φ`, which maps `H^{s,p}(E, ℂ)` boundedly into
`H^{s,q}(E, ℂ)` (`BesselPotentialSpace.smulLeftCLMOfLE`).

Composed with the Rellich theorem at the exponent `q`, this inclusion gives the compactness of
`H^{s,p} → H^{r,q}` for `r < s` and `q ≤ p`
(`isCompactOperator_besselPotentialInclusion_comp_besselPotentialExponentInclusion`).

## Main declarations

* `TauCeti.SquareChartPartition.MemBesselPotential.mono_exponent`: `H^{s,p}` regularity with
  respect to `A` implies `H^{s,q}` regularity for `1 < q ≤ p < ∞`.
* `TauCeti.SquareChartPartition.besselPotentialExponentInclusion`: the bounded inclusion
  `H^{s,p} → H^{s,q}`, with
  `TauCeti.SquareChartPartition.toDistr_besselPotentialExponentInclusion_apply` (it does not change
  the components as tempered distributions) and its compatibility with the order inclusions
  `TauCeti.SquareChartPartition.besselPotentialInclusion`.
* `TauCeti.SquareChartPartition.denseRange_besselPotentialExponentInclusion`: the inclusion has
  dense range.

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.8.2 (pointwise multipliers) and
  §3.3.2 (spaces of distributions with compact support on `ℝⁿ`).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal SchwartzMap BesselPotentialSpace CompactConvergenceCLM

namespace TauCeti

namespace SquareChartPartition

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (Bundle.TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

variable (A : SquareChartPartition ι I F V)

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable {A} in
/-- **`H^{s,p} ⊆ H^{s,q}` for `q ≤ p`.** For `1 < q ≤ p < ∞`, a functional on bundle tests which is
`H^{s,p}` with respect to `A` is `H^{s,q}` with respect to `A`, for every real order `s`. -/
theorem MemBesselPotential.mono_exponent (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p)
    {T : BundleTest I F V →L_c[ℝ] ℝ} (hT : A.MemBesselPotential s p T) :
    A.MemBesselPotential s q T := by
  obtain ⟨φ, hφ⟩ := A.exists_schwartzMap_eqOn_one_chartSupport
  exact memBesselPotential_iff.2 fun i j ↦
    (hT.localization i j).of_smulLeftCLM_schwartzMap_eq hp_top hq hqp
    (A.smulLeftCLM_localization_of_eqOn_one φ.hasTemperateGrowth (hφ i) j T)

/-- Multiplication by a Schwartz function equal to `1` on the chart supports, in a component of an
element of the Bessel-potential space `H^{s,p}` of `A`, lowers the exponent from `p` to `q`
without changing the underlying tempered distribution. -/
private theorem toDistr_smulLeftCLMOfLE_apply_of_eqOn_one (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hqp : q ≤ p) {φ : 𝓢(E, ℂ)} (hφ : ∀ i, EqOn φ 1 (A.chartSupport i))
    (u : A.besselPotentialSpace s p) (k : ι × Fin (Module.finrank ℝ F)) :
    (BesselPotentialSpace.smulLeftCLMOfLE hq hp_top hqp φ (u.val k)).toDistr =
      (u.val k).toDistr := by
  rw [BesselPotentialSpace.toDistr_smulLeftCLMOfLE,
    ← A.localization_besselPotentialToDistribution u k]
  exact A.smulLeftCLM_localization_of_eqOn_one φ.hasTemperateGrowth (hφ k.1) k.2 _

variable (s) in
/-- **The inclusion `H^{s,p} ⊆ H^{s,q}`** of the Bessel-potential spaces of `A`, for
`1 < q ≤ p < ∞`. In every component it is multiplication by a Schwartz function equal to `1` on the
chart supports, from `H^{s,p}(E, ℂ)` to `H^{s,q}(E, ℂ)` (`BesselPotentialSpace.smulLeftCLMOfLE`),
which does not change the component as a tempered distribution
(`TauCeti.SquareChartPartition.toDistr_besselPotentialExponentInclusion_apply`). It represents the
same functional on bundle tests
(`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialExponentInclusion`). -/
def besselPotentialExponentInclusion (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) :
    A.besselPotentialSpace s p →L[ℝ] A.besselPotentialSpace s q :=
  A.besselPotentialMapOfToDistrEq
    (BesselPotentialSpace.smulLeftCLMOfLE hq hp_top hqp
      A.exists_schwartzMap_eqOn_one_chartSupport.choose)
    (A.toDistr_smulLeftCLMOfLE_apply_of_eqOn_one hq hp_top hqp
      A.exists_schwartzMap_eqOn_one_chartSupport.choose_spec)

/-- The inclusion `H^{s,p} ⊆ H^{s,q}` does not change the components of an element as tempered
distributions. -/
@[simp]
theorem toDistr_besselPotentialExponentInclusion_apply (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hqp : q ≤ p) (u : A.besselPotentialSpace s p) (k : ι × Fin (Module.finrank ℝ F)) :
    ((A.besselPotentialExponentInclusion s hq hp_top hqp u).val k).toDistr = (u.val k).toDistr := by
  rw [besselPotentialExponentInclusion, besselPotentialMapOfToDistrEq_apply]
  exact A.toDistr_smulLeftCLMOfLE_apply_of_eqOn_one hq hp_top hqp
    A.exists_schwartzMap_eqOn_one_chartSupport.choose_spec u k

/-- The inclusion `H^{s,p} ⊆ H^{s,q}` does not change the represented functional on bundle
tests. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialExponentInclusion (hq : 1 < q)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (u : A.besselPotentialSpace s p) :
    A.besselPotentialToDistribution s q (A.besselPotentialExponentInclusion s hq hp_top hqp u) =
      A.besselPotentialToDistribution s p u :=
  A.besselPotentialToDistribution_besselPotentialMapOfToDistrEq _ _ u

@[simp]
theorem besselPotentialExponentInclusion_ofMemBesselPotential (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hqp : q ≤ p) {T : BundleTest I F V →L_c[ℝ] ℝ} (hT : A.MemBesselPotential s p T) :
    A.besselPotentialExponentInclusion s hq hp_top hqp (A.ofMemBesselPotential hT) =
      A.ofMemBesselPotential (hT.mono_exponent hq hp_top hqp) :=
  A.besselPotentialToDistribution_injective (by simp)

theorem besselPotentialExponentInclusion_injective (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hqp : q ≤ p) :
    Function.Injective (A.besselPotentialExponentInclusion s hq hp_top hqp) :=
  A.besselPotentialMapOfToDistrEq_injective _ _

@[simp]
theorem besselPotentialExponentInclusion_self (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (u : A.besselPotentialSpace s p) :
    A.besselPotentialExponentInclusion s hp hp_top le_rfl u = u :=
  A.besselPotentialToDistribution_injective (by simp)

@[simp]
theorem besselPotentialExponentInclusion_besselPotentialExponentInclusion {t : ℝ≥0∞}
    [Fact (1 ≤ t)] (hq : 1 < q) (ht : 1 < t) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p)
    (htq : t ≤ q)
    (u : A.besselPotentialSpace s p) :
    A.besselPotentialExponentInclusion s ht (ne_top_of_le_ne_top hp_top hqp) htq
        (A.besselPotentialExponentInclusion s hq hp_top hqp u) =
      A.besselPotentialExponentInclusion s ht hp_top (htq.trans hqp) u :=
  A.besselPotentialToDistribution_injective (by simp)

/-- The inclusions `H^{s,p} ⊆ H^{s,q}` lowering the exponent commute with the inclusions
`H^{s,p} ⊆ H^{r,p}` lowering the order. -/
theorem besselPotentialInclusion_besselPotentialExponentInclusion {r : ℝ} (h : r ≤ s)
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (u : A.besselPotentialSpace s p) :
    A.besselPotentialInclusion h (A.besselPotentialExponentInclusion s hq hp_top hqp u) =
      A.besselPotentialExponentInclusion r hq hp_top hqp (A.besselPotentialInclusion h u) :=
  A.besselPotentialToDistribution_injective (by simp)

/-- **Density of the higher exponents.** For `1 < q ≤ p < ∞`, the inclusion `H^{s,p} ⊆ H^{s,q}` of
the Bessel-potential spaces of `A` has dense range: the reconstructions of Schwartz tuples, which
are dense in `H^{s,q}`, lie in its range. -/
theorem denseRange_besselPotentialExponentInclusion (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hqp : q ≤ p) : DenseRange (A.besselPotentialExponentInclusion s hq hp_top hqp) :=
  (A.denseRange_besselPotentialReconstruction_toBesselPotentialSpaceCLM s hq
    (ne_top_of_le_ne_top hp_top hqp)).mono <| by
    rintro _ ⟨f, rfl⟩
    refine ⟨A.besselPotentialReconstruction s (hq.trans_le hqp) hp_top
      (fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM s p (f k)), ?_⟩
    simp only [besselPotentialReconstruction_toBesselPotentialSpaceCLM,
      besselPotentialExponentInclusion_ofMemBesselPotential]

end SquareChartPartition

end TauCeti
