/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Hermitian.Gram
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.FreeEntries
public import TauCeti.MeasureTheory.Measure.FiberMeasure
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.SkewHermitian
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Gram.Fiber
import TauCeti.Analysis.Matrix.SelfAdjoint
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Topology.Instances.Matrix

/-!
# The tuples dual to the isotropic frame vectors, in the coordinates of `U⁰`

Let `U⁰ = TauCeti.besselU0 ϱ (middleGram N)`, for `N ≠ 0`, be the group of complex isometries of the
split form of `diag(1_κ, -N)` (basis `e_a`, `x_i`, `z`, `e*_a`) that are block unitriangular for the
levels and fix the frame `(e₀, …, e_{ϱ-1}, z)`, with the measure `μ⁰ = TauCeti.besselU0Volume ϱ κ N`
carried to Lebesgue measure by the free entries. Consider the `ϱ`-tuples `e* + e a + x c`
(`Matrix.besselDualCols a c`, for `a ∈ M_ϱ(ℂ)` and `c ∈ M_{κ×ϱ}(ℂ)`). Each of them is
`u (e* + e T / 2)` with `u ∈ U⁰` and `T` Hermitian, and in these coordinates

`∫ K(e* + e a + x c) da dc = 2^(-ϱ) ∫ ∫_{U⁰} K(u (e* + e T / 2)) dμ⁰(u) dT`

for measurable `K ≥ 0`, with `dT` the Lebesgue measure `TauCeti.hermitianLebesgue ϱ` of the
entries of `T` on and above the diagonal.

The Eichler matrix of `(ω, μ)` sends `e* + e T / 2` to `e* + e (T / 2 - μ) - x ω`. Write
`μ = -S + μ(ω)`, where `S` is skew-Hermitian with free coordinates the entries of `-μ` above the
diagonal and the imaginary parts of its diagonal, and `μ(ω)` depends only on `ω`. Then
`T / 2 - μ = S + T / 2 - μ(ω)`, and for fixed `ω` the decomposition `Z = S + T / 2` of complex
matrices into skew-Hermitian and Hermitian parts has Jacobian `2^(-ϱ)`
(`TauCeti.lintegral_eq_inv_two_pow_mul_lintegral_lintegral_add`).

## Main results

* `TauCeti.exists_besselU0_mul_besselDualCols`: every tuple `e* + e a + x c` is
  `u (e* + e T / 2)` with `u ∈ U⁰` and `T` Hermitian.
* `TauCeti.measurePreserving_neg_besselOmegaOfFreeCoords`: the free entries `u (e_a, x_i)` carry
  Lebesgue measure to Lebesgue measure on `-ω`.
* `TauCeti.lintegral_besselU0Volume_mul_besselDualCols`: the integral over `U⁰` of
  `K(u (e* + e T))` in the free coordinates of `U⁰`.
* `TauCeti.lintegral_besselDualCols`: Lebesgue measure on the tuples `e* + e a + x c`, in the
  coordinates `(T, u)`.
* `TauCeti.isLeFiberMeasure_besselDualCols`: the orbit measure at fixed Gram matrix `T`,
  scaled by `2^{-ϱ}`, is bounded by the Gram fiber measure on the dual tuples.

## Provenance

The Gram step adapts `New.RealPlace.leFibreMeasure_dualCols` from [ShortProof] to any Hermitian
value of the Gram matrix. The source is `grh/src/Lib/DiscreteSeries/Bessel/FrameFibre.lean`
in grh-lean (https://github.com/lsernau/grh-lean, commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* The statement `TauCeti.lintegral_besselDualCols` is ported from the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
  bc0e48a9c6), file `src/Lib/DiscreteSeries/Bessel/FrameFibre.lean`, declaration
  `New.RealPlace.lintegral_eq_unipotent_coords`; that project descends from grh-lean
  (https://github.com/lsernau/grh-lean). There `U⁰` is parametrised by a complex `ϱ × κ` matrix
  and a real `ϱ × ϱ` matrix and `T` by a real `ϱ × ϱ` matrix; here `U⁰` carries the measure `μ⁰`
  of its free entries and `T` the Hermitian Lebesgue measure.
* C. L. Siegel, *Über die analytische Theorie der quadratischen Formen*, Ann. of Math. 36 (1935).
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ]

/-- The map `x ↦ -ω`, sending the free entries `x_{ai} = u (e_a, x_i)` to the matrix
`-ω_{ia} = -conj x_{ai}`, carries Lebesgue measure to Lebesgue measure. -/
theorem measurePreserving_neg_besselOmegaOfFreeCoords :
    MeasurePreserving (fun x : Fin ϱ → κ → ℂ ↦ -besselOmegaOfFreeCoords (x, 0)) volume volume := by
  -- `z ↦ -conj z` is the real-linear isometry `Complex.negConjLIE`
  have hz : MeasurePreserving (fun z : ℂ ↦ -star z) volume volume := by
    simpa [funext Complex.negConjLIE_apply] using Complex.negConjLIE.measurePreserving
  -- then transpose, through `Fin ϱ × κ ≃ κ × Fin ϱ`
  have h1 : MeasurePreserving (fun (x : Fin ϱ → κ → ℂ) a i ↦ -star (x a i)) volume volume :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_pi _ _ fun _ ↦ hz
  have h2 := (measurePreserving_piCongrLeft (fun _ : κ × Fin ϱ ↦ (volume : Measure ℂ))
    (Equiv.prodComm (Fin ϱ) κ)).comp
      ((measurePreserving_curry (ι := Fin ϱ) (κ := κ) (α := ℂ) fun _ _ ↦ volume).symm.comp h1)
  convert (volume_preserving_ofMeasurableEquiv κ (Fin ϱ) ℂ).comp
    ((measurePreserving_curry (ι := κ) (κ := Fin ϱ) (α := ℂ) fun _ _ ↦ volume).comp h2) using 1
  funext x
  ext i a
  simp only [Function.comp_apply, MeasurableEquiv.coe_curry, MeasurableEquiv.coe_curry_symm,
    MeasurableEquiv.coe_piCongrLeft, Matrix.ofMeasurableEquiv_apply, of_apply,
    Function.curry_apply, Matrix.neg_apply, besselOmegaOfFreeCoords_apply]
  exact (Equiv.piCongrLeft_apply_apply (P := fun _ ↦ ℂ) (Equiv.prodComm (Fin ϱ) κ)
    (Function.uncurry fun a i ↦ -star (x a i)) (a, i)).symm

variable [DecidableEq κ]

/-- The Eichler matrix of `(ω, μ)` sends `e* + e a` to `e* + e (a - μ) - x ω`: the case `c = 0` of
`Matrix.besselEichler_mul_besselDualCols`. -/
private theorem besselEichler_mul_besselDualCols_zero (ω : Matrix κ (Fin ϱ) ℂ)
    (μ a : Matrix (Fin ϱ) (Fin ϱ) ℂ) :
    besselEichler ω μ * besselDualCols a 0 = besselDualCols (a - μ) (-ω) := by
  simp [besselEichler_mul_besselDualCols]

/-- **Every tuple `e* + e a + x c` is `u (e* + e T / 2)`** with `u ∈ U⁰` and `T` Hermitian, for the
split form of `diag(1_κ, -N)` and any `N`. -/
theorem exists_besselU0_mul_besselDualCols (N : ℂ) (a : Matrix (Fin ϱ) (Fin ϱ) ℂ)
    (c : Matrix κ (Fin ϱ) ℂ) :
    ∃ u : besselU0 ϱ (middleGram (κ := κ) N),
      ∃ T : selfAdjoint.submodule ℝ (Matrix (Fin ϱ) (Fin ϱ) ℂ),
        besselDualCols a c = ((u : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
            besselDualCols ((2⁻¹ : ℝ) • (T : Matrix (Fin ϱ) (Fin ϱ) ℂ)) 0 := by
  have hT : IsSelfAdjoint (a + aᴴ + cᴴ * c) := by
    simp [IsSelfAdjoint, Matrix.star_eq_conjTranspose, add_comm aᴴ]
  have h : ((2⁻¹ : ℝ) • (a + aᴴ + cᴴ * c) - a) + ((2⁻¹ : ℝ) • (a + aᴴ + cᴴ * c) - a)ᴴ =
      (-c)ᴴ * -c := by
    simp only [smul_add, conjTranspose_sub, conjTranspose_add, conjTranspose_smul, star_trivial,
      conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_neg, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg]
    module
  refine ⟨besselEichlerU0 N h, ⟨_, hT⟩, ?_⟩
  simp [besselEichler_mul_besselDualCols_zero]

/-- **The integral over `U⁰` of `K(u (e* + e T))` in the free coordinates.** For the split form of
`diag(1_κ, -N)` with `N ≠ 0`, `μ⁰` is Lebesgue measure in the free entries `x = u (e_a, x_i)` and in
the skew-Hermitian matrix `S` given by the other free entries, and
`u (e* + e T) = e* + e (S + T - μ(x)) - x ω(x)`, where `ω(x)` and `μ(x)` are the coordinates of the
free entries `(x, 0)`. -/
theorem lintegral_besselU0Volume_mul_besselDualCols {N : ℂ} (hN : N ≠ 0)
    [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    {K : Matrix (BesselIndex ϱ κ) (Fin ϱ) ℂ → ℝ≥0∞} (hK : Measurable K)
    (T : Matrix (Fin ϱ) (Fin ϱ) ℂ) :
    ∫⁻ u, K (((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        besselDualCols T 0) ∂besselU0Volume ϱ κ N =
      ∫⁻ x : Fin ϱ → κ → ℂ, ∫⁻ S, K (besselDualCols
        ((S : Matrix (Fin ϱ) (Fin ϱ) ℂ) + T - besselMuOfFreeCoords (x, 0))
        (-besselOmegaOfFreeCoords (x, 0))) ∂skewHermitianLebesgue ϱ := by
  rw [besselU0Volume_eq_map ϱ κ hN, ← Homeomorph.toMeasurableEquiv_symm_coe,
    lintegral_map_equiv, Measure.volume_eq_prod, lintegral_prod]
  swap
  · exact (hK.comp (((Units.continuous_val.comp
      (continuous_subtypeVal.comp continuous_subtypeVal)).comp
        (besselU0FreeEntriesHomeomorph hN).symm.continuous).matrix_mul
          continuous_const).measurable).aemeasurable
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_skewHermitianLebesgue_eq_lintegral_upper fun S ↦ K (besselDualCols
    (S + T - besselMuOfFreeCoords (x, 0)) (-besselOmegaOfFreeCoords (x, 0)))]
  refine lintegral_congr fun q ↦ ?_
  have hω : besselOmegaOfFreeCoords (x, q) = besselOmegaOfFreeCoords (x, 0) := by
    ext i a
    simp
  rw [Homeomorph.toMeasurableEquiv_symm_coe, besselU0FreeEntriesHomeomorph_symm_apply,
    coe_besselEichlerU0, besselEichler_mul_besselDualCols_zero, besselMuOfFreeCoords_mk_eq_add x q,
    hω, ← neg_besselMuOfFreeCoords_zero_mk (κ := κ)]
  exact congrArg (fun a ↦ K (besselDualCols a _)) (by abel)

/-- **Lebesgue measure on the tuples `e* + e a + x c` in the coordinates of `U⁰`.** For the split
form of `diag(1_κ, -N)` with `N ≠ 0` and measurable `K ≥ 0` on `ϱ`-tuples,
`∫ K(e* + e a + x c) da dc = 2^(-ϱ) ∫ ∫_{U⁰} K(u (e* + e T / 2)) dμ⁰(u) dT`, where `da dc` is
Lebesgue measure on `M_ϱ(ℂ) × M_{κ×ϱ}(ℂ)`, `dT` is `TauCeti.hermitianLebesgue ϱ` and `μ⁰` is
`TauCeti.besselU0Volume ϱ κ N`. -/
theorem lintegral_besselDualCols {N : ℂ} (hN : N ≠ 0)
    [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    {K : Matrix (BesselIndex ϱ κ) (Fin ϱ) ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p : Matrix (Fin ϱ) (Fin ϱ) ℂ × Matrix κ (Fin ϱ) ℂ, K (besselDualCols p.1 p.2) =
      (2 ^ ϱ)⁻¹ * ∫⁻ T, ∫⁻ u, K (((u : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        besselDualCols ((2⁻¹ : ℝ) • (T : Matrix (Fin ϱ) (Fin ϱ) ℂ)) 0)
          ∂besselU0Volume ϱ κ N ∂hermitianLebesgue ϱ := by
  have hF : Measurable fun z : ((Fin ϱ → κ → ℂ) ×
      selfAdjoint.submodule ℝ (Matrix (Fin ϱ) (Fin ϱ) ℂ)) ×
        skewAdjoint.submodule ℝ (Matrix (Fin ϱ) (Fin ϱ) ℂ) ↦
      K (besselDualCols ((z.2 : Matrix (Fin ϱ) (Fin ϱ) ℂ) +
        (2⁻¹ : ℝ) • (z.1.2 : Matrix (Fin ϱ) (Fin ϱ) ℂ) - besselMuOfFreeCoords (z.1.1, 0))
        (-besselOmegaOfFreeCoords (z.1.1, 0))) :=
    hK.comp (Continuous.measurable (by fun_prop))
  have hD : Measurable fun p : Matrix (Fin ϱ) (Fin ϱ) ℂ × Matrix κ (Fin ϱ) ℂ ↦
      K (besselDualCols p.1 p.2) :=
    hK.comp (Continuous.measurable (by fun_prop))
  calc
    _ = ∫⁻ c : Matrix κ (Fin ϱ) ℂ, ∫⁻ a, K (besselDualCols a c) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod_symm _ hD.aemeasurable
    _ = ∫⁻ x : Fin ϱ → κ → ℂ, ∫⁻ a, K (besselDualCols a (-besselOmegaOfFreeCoords (x, 0))) :=
      (measurePreserving_neg_besselOmegaOfFreeCoords.lintegral_comp
        hD.lintegral_prod_left').symm
    _ = ∫⁻ x : Fin ϱ → κ → ℂ, ∫⁻ a, K (besselDualCols (a - besselMuOfFreeCoords (x, 0))
          (-besselOmegaOfFreeCoords (x, 0))) :=
      lintegral_congr fun x ↦ (lintegral_sub_right_eq_self
        (fun a ↦ K (besselDualCols a (-besselOmegaOfFreeCoords (x, 0)))) _).symm
    _ = ∫⁻ x : Fin ϱ → κ → ℂ, (2 ^ ϱ)⁻¹ * ∫⁻ T, ∫⁻ S, K (besselDualCols
          ((S : Matrix (Fin ϱ) (Fin ϱ) ℂ) + (2⁻¹ : ℝ) • (T : Matrix (Fin ϱ) (Fin ϱ) ℂ) -
            besselMuOfFreeCoords (x, 0)) (-besselOmegaOfFreeCoords (x, 0)))
          ∂skewHermitianLebesgue ϱ ∂hermitianLebesgue ϱ :=
      lintegral_congr fun x ↦ lintegral_eq_inv_two_pow_mul_lintegral_lintegral_add
        (g := fun a ↦ K (besselDualCols (a - besselMuOfFreeCoords (x, 0))
          (-besselOmegaOfFreeCoords (x, 0)))) (hK.comp (Continuous.measurable (by fun_prop)))
    _ = _ := by
      rw [lintegral_const_mul _ hF.lintegral_prod_right'.lintegral_prod_right',
        lintegral_lintegral_swap hF.lintegral_prod_right'.aemeasurable]
      simp_rw [lintegral_besselU0Volume_mul_besselDualCols hN hK]

/-- On the affine space of dual tuples with Lebesgue measure in the coordinates `(a, c)`,
the Gram fiber at `T` dominates the image of `2^{-ϱ} μ⁰` under `u ↦ u (e* + e T/2)`.
At `T = 0` this gives the orbit of the standard dual columns. -/
theorem isLeFiberMeasure_besselDualCols {N : ℂ} (hN : N ≠ 0) (hNs : star N = N)
    [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    (T : selfAdjoint.submodule ℝ (Matrix (Fin ϱ) (Fin ϱ) ℂ)) :
    IsLeFiberMeasure
      (volume.map fun p : Matrix (Fin ϱ) (Fin ϱ) ℂ × Matrix κ (Fin ϱ) ℂ ↦
        besselDualCols p.1 p.2) (hermitianLebesgue ϱ)
      (isHermitian_hyperbolicGram (isHermitian_middleGram hNs)).gram T
      ((((2 : ℝ≥0∞) ^ ϱ)⁻¹ • besselU0Volume ϱ κ N).map
        fun u : besselU0 ϱ (middleGram (κ := κ) N) ↦
        ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
          besselDualCols ((2⁻¹ : ℝ) • (T : Matrix (Fin ϱ) (Fin ϱ) ℂ)) 0) := by
  let ψ (S : selfAdjoint.submodule ℝ (Matrix (Fin ϱ) (Fin ϱ) ℂ))
      (u : besselU0 ϱ (middleGram (κ := κ) N)) :=
    ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      besselDualCols ((2⁻¹ : ℝ) • (S : Matrix (Fin ϱ) (Fin ϱ) ℂ)) 0
  have hJ := isHermitian_hyperbolicGram (κ := Fin ϱ) (isHermitian_middleGram (κ := κ) hNs)
  rw [← withDensity_const]
  refine hJ.measurable_gram.isLeFiberMeasure_of_coordinates
    (ψ := ψ) (w := fun _ _ ↦ (2 ^ ϱ)⁻¹) (Measure.finiteAt_nhds _ _)
    (fun _ ↦ ((Matrix.unitaryGroupOf.continuous_val.comp continuous_subtypeVal).matrix_mul
      continuous_const).measurable)
    (fun _ ↦ measurable_const) Filter.univ_mem (fun S _ ↦ .of_forall fun u _ ↦ ?_)
    (.of_forall fun u ↦ ⟨Continuous.continuousAt (by unfold ψ; fun_prop),
      continuousAt_const.lowerSemicontinuousAt⟩) fun K hK ↦ ?_
  · unfold ψ
    rw [Matrix.unitaryGroupOf.gram_mul u.val hJ]
    apply Subtype.ext
    rw [IsHermitian.coe_gram, conjTranspose_besselDualCols_mul_splitGram_mul_besselDualCols]
    simp only [conjTranspose_smul, star_trivial, selfAdjoint.conjTranspose_coe,
      Matrix.mul_zero, add_zero]
    module
  · rw [Measure.restrict_univ, lintegral_map hK (by fun_prop), lintegral_besselDualCols hN hK]
    have hc : ((2 : ℝ≥0∞) ^ ϱ)⁻¹ ≠ ∞ := by finiteness
    simp only [ψ, lintegral_const_mul' _ _ hc, le_refl]

end TauCeti
