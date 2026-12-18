/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Algebra.Module.ZLattice.Integral
public import TauCeti.Algebra.Module.ZLattice.Measure
import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Poisson.Lattice

/-!
# The Dirac comb of a lattice

The **Dirac comb** of a `ℤ`-submodule `L` of a real normed space `V` is the tempered distribution

`comb_L = ∑_{ℓ ∈ L} δ_ℓ`,   `comb_L(φ) = ∑_{ℓ ∈ L} φ(ℓ)`,

that is, integration against the counting measure `ZLattice.latticeMeasure L` of `L`. It is defined
whenever this measure has temperate growth, which holds when `V` is finite-dimensional and `L` is
discrete, of any rank (`ZLattice.hasTemperateGrowth_latticeMeasure`).

Let now `V` be a finite-dimensional real inner product space and `L` a full lattice in `V`, with
dual lattice `L^∨`. Poisson's summation formula, read as an identity of tempered distributions, is

`𝓕 comb_L = (covolume L)⁻¹ comb_{L^∨}`

for Mathlib's normalization `𝓕 f ξ = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`. In particular the comb of a
unimodular lattice, `L = L^∨`, is its own Fourier transform. This applies to the lattice spanned by
an orthonormal basis (`ℤⁿ` in `ℝⁿ`) and to `ℤ` in `ℝ`.

## Main definitions

* `TemperedDistribution.diracComb L`: the Dirac comb of `L`.

## Main results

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

open MeasureTheory
open scoped FourierTransform SchwartzMap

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
  rw [← integral_latticeMeasure φ.integrable]
  simp only [diracComb_def, Measure.toTemperedDistribution_apply]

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
