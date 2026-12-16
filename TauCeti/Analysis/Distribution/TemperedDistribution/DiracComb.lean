/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Algebra.Module.ZLattice.Integral
import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# The Dirac comb of a lattice

The **Dirac comb** of a `ℤ`-submodule `L` of a real normed space `V` is the tempered distribution

`comb_L = ∑_{ℓ ∈ L} δ_ℓ`,   `comb_L(φ) = ∑_{ℓ ∈ L} φ(ℓ)`,

that is, integration against the counting measure `ZLattice.latticeMeasure L` of `L`. It is defined
whenever this measure has temperate growth, which holds when `V` is finite-dimensional and `L` is
discrete, of any rank: then `∑_{ℓ ∈ L} (1 + ‖ℓ‖) ^ (-n)` converges for `n > rank L`.

Let now `V` be a finite-dimensional real inner product space and `L` a full lattice in `V`, with
dual lattice `L^∨`. Poisson's summation formula, read as an identity of tempered distributions, is

`𝓕 comb_L = (covolume L)⁻¹ comb_{L^∨}`

for Mathlib's normalization `𝓕 f ξ = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`. In particular the comb of a
unimodular lattice, `L = L^∨`, is its own Fourier transform. This applies to the lattice spanned by
an orthonormal basis (`ℤⁿ` in `ℝⁿ`) and to `ℤ` in `ℝ`.

## Main definitions

* `ZLattice.latticeMeasure L`: the measure `∑_{ℓ ∈ L} δ_ℓ`, which counts the points of `L`.
* `TemperedDistribution.diracComb L`: the Dirac comb of `L`.

## Main results

* `ZLattice.latticeMeasure_apply`: the measure of a measurable set `s` is the number of points of
  `L` in `s`.
* `ZLattice.hasTemperateGrowth_latticeMeasure`: the counting measure of a discrete subgroup of a
  finite-dimensional space has temperate growth.
* `TemperedDistribution.diracComb_apply`: `comb_L(φ) = ∑' ℓ : L, φ ℓ`.
* `TemperedDistribution.fourier_diracComb`: `𝓕 comb_L = (covolume L)⁻¹ comb_{L^∨}`.
* `ZLattice.IsUnimodular.fourier_diracComb`: `𝓕 comb_L = comb_L` for a unimodular lattice, with
  the cases `TemperedDistribution.fourier_diracComb_span_orthonormalBasis` and
  `TemperedDistribution.fourier_diracComb_span_one`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Exercise 2.3.8 and
  Theorem 3.2.8.
* R. N. Bracewell, *The Fourier Transform and Its Applications*, 2nd ed., McGraw-Hill, 1978,
  p. 214.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped FourierTransform SchwartzMap

/-! ### The counting measure of a lattice -/

namespace ZLattice

section Def

variable {V : Type*} [AddCommGroup V] [MeasurableSpace V]

/-- The **counting measure of a lattice** `L`, `∑_{ℓ ∈ L} δ_ℓ`, as a measure on the ambient space.
It is defined for every `ℤ`-submodule `L`. -/
def latticeMeasure (L : Submodule ℤ V) : Measure V :=
  Measure.sum fun ℓ : L ↦ Measure.dirac (ℓ : V)

theorem latticeMeasure_def (L : Submodule ℤ V) :
    latticeMeasure L = Measure.sum fun ℓ : L ↦ Measure.dirac (ℓ : V) := (rfl)

/-- The counting measure of `L` gives a measurable set `s` the number of points of `L` in `s`,
which is `∞` when there are infinitely many. -/
theorem latticeMeasure_apply (L : Submodule ℤ V) {s : Set V} (hs : MeasurableSet s) :
    latticeMeasure L s = ((L : Set V) ∩ s).encard := by
  have h : latticeMeasure L = (Measure.count : Measure L).map (↑) := by
    rw [latticeMeasure_def, Measure.count, Measure.map_sum measurable_subtypeVal.aemeasurable]
    simp only [Measure.map_dirac' measurable_subtypeVal]
  rw [h, Measure.map_apply measurable_subtypeVal hs,
    Measure.count_apply (measurable_subtypeVal hs), ← Subtype.val_injective.encard_image]
  exact congrArg (fun t : Set V ↦ (t.encard : ENNReal)) (Subtype.image_preimage_val (L : Set V) s)

end Def

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [OpensMeasurableSpace V]

/-- **The counting measure of a discrete subgroup `L` of a finite-dimensional real normed space has
temperate growth**: `∑_{ℓ ∈ L} (1 + ‖ℓ‖) ^ (-n)` converges for `n > rank L`. -/
instance hasTemperateGrowth_latticeMeasure (L : Submodule ℤ V) [DiscreteTopology L] :
    (latticeMeasure L).HasTemperateGrowth := by
  refine ⟨finrank ℤ L + 1, ?_⟩
  have h := summable_one_add_norm_rpow L (-((finrank ℤ L + 1 : ℕ) : ℝ)) (by push_cast; linarith)
  have hm : StronglyMeasurable fun x : V ↦ (1 + ‖x‖) ^ (-((finrank ℤ L + 1 : ℕ) : ℝ)) := by
    have : Measurable fun x : V ↦ (1 + ‖x‖) ^ (-((finrank ℤ L + 1 : ℕ) : ℝ)) := by fun_prop
    exact this.stronglyMeasurable
  have hint := hm.integrable_sum_dirac (x := fun ℓ : L ↦ (ℓ : V)) (c := fun _ ↦ 1) (by simp)
    (by simpa using h.norm)
  simpa only [latticeMeasure_def, one_smul] using hint

end Normed

end ZLattice

/-! ### The Dirac comb -/

namespace TemperedDistribution

open ZLattice

section Def

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

/-- The **Dirac comb** `comb_L = ∑_{ℓ ∈ L} δ_ℓ` of a `ℤ`-submodule `L` whose counting measure has
temperate growth, for instance of a discrete subgroup of a finite-dimensional space
(`ZLattice.hasTemperateGrowth_latticeMeasure`). -/
def diracComb (L : Submodule ℤ V) [(latticeMeasure L).HasTemperateGrowth] : 𝓢'(V, ℂ) :=
  (latticeMeasure L).toTemperedDistribution

theorem diracComb_def (L : Submodule ℤ V) [(latticeMeasure L).HasTemperateGrowth] :
    diracComb L = (latticeMeasure L).toTemperedDistribution := (rfl)

/-- **The action of the Dirac comb**: `comb_L(φ) = ∑_{ℓ ∈ L} φ(ℓ)`. -/
@[simp]
theorem diracComb_apply (L : Submodule ℤ V) [(latticeMeasure L).HasTemperateGrowth]
    (φ : 𝓢(V, ℂ)) : diracComb L φ = ∑' ℓ : L, φ ℓ := by
  have hφ : Integrable φ (latticeMeasure L) := φ.integrable
  rw [latticeMeasure_def] at hφ
  calc diracComb L φ = ∫ x, φ x ∂latticeMeasure L := by
        simp only [diracComb_def, Measure.toTemperedDistribution_apply]
    _ = ∑' ℓ : L, φ ℓ := by
        rw [latticeMeasure_def, integral_sum_measure hφ]
        simp only [integral_dirac]

end Def

section Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The Fourier transform of the Dirac comb**: for a full lattice `L` with dual lattice `L^∨`,
`𝓕 comb_L = (covolume L)⁻¹ comb_{L^∨}`. -/
theorem fourier_diracComb (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    𝓕 (diracComb L) = (covolume L : ℂ)⁻¹ • diracComb (dual L) := by
  ext φ
  have h := SchwartzMap.tsum_eq_tsum_dual_fourier (𝓕 φ) L 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    ← SchwartzMap.fourier_coe, SchwartzMap.fourier_fourier_apply] at h
  -- The sum over `L^∨` is invariant under `m ↦ -m`.
  have hneg : ∑' m : dual L, φ (-m) = ∑' m : dual L, φ m := by
    simpa using (Equiv.neg (dual L)).tsum_eq fun m ↦ φ m
  rw [fourier_apply, diracComb_apply, h, hneg, _root_.smul_apply, diracComb_apply, smul_eq_mul]

/-- **The Dirac comb of a unimodular lattice is its own Fourier transform.** A unimodular lattice is
a full lattice, so its counting measure has temperate growth; this is an instance argument because
the comb is written with it. -/
theorem _root_.ZLattice.IsUnimodular.fourier_diracComb {L : Submodule ℤ V}
    [(latticeMeasure L).HasTemperateGrowth] (hL : IsUnimodular L) :
    𝓕 (diracComb L) = diracComb L := by
  have := hL.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨hL.span_eq_top⟩
  ext φ
  rw [TemperedDistribution.fourier_diracComb, hL.covolume_eq_one, Complex.ofReal_one, inv_one,
    one_smul, diracComb_apply, diracComb_apply, hL.dual_eq]

/-- The Dirac comb of the lattice spanned by an orthonormal basis, such as `ℤⁿ` in `ℝⁿ`, is its own
Fourier transform. -/
theorem fourier_diracComb_span_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    𝓕 (diracComb (Submodule.span ℤ (Set.range b.toBasis))) =
      diracComb (Submodule.span ℤ (Set.range b.toBasis)) := by
  have hb : IsUnimodular (Submodule.span ℤ (Set.range b.toBasis)) := by
    rw [b.coe_toBasis]
    exact isUnimodular_span_orthonormalBasis b
  exact hb.fourier_diracComb

/-- The Dirac comb of `ℤ` in `ℝ` is its own Fourier transform. -/
theorem fourier_diracComb_span_one :
    𝓕 (diracComb (Submodule.span ℤ {(1 : ℝ)})) = diracComb (Submodule.span ℤ {(1 : ℝ)}) :=
  isUnimodular_span_one.fourier_diracComb

end Fourier

end TemperedDistribution
