/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.Wkp.Algebra
import TauCeti.MeasureTheory.Function.Lp.BilinOfAeEq
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Bilinear products in supercritical Bessel-potential spaces

Let `E` be a real inner product space of dimension `n`, let `1 < p < ∞` and let `k` be an integer
with `k p > n`. Then the Bessel-potential space `H^{k,p}(E)` is closed under pointwise products of
vector-valued functions: if `F` and `G` are finite-dimensional complex normed spaces, `K` is a
complex Banach space, `B : F →L[ℝ] G →L[ℝ] K` is real bilinear, and `u ∈ H^{k,p}(E, F)` and
`v ∈ H^{k,p}(E, G)` are `Lᵖ` functions, then `x ↦ B (u x) (v x)` is again an `Lᵖ` function in
`H^{k,p}(E, K)`
(`TemperedDistribution.MemSobolev.exists_memSobolev_bilin`). Only real bilinearity is asked of
`B`, so that quadratic expressions such as `B (u, conj u)` are included. The product is a bounded
bilinear map `H^{k,p}(E, F) × H^{k,p}(E, G) → H^{k,p}(E, K)`
(`BesselPotentialSpace.bilinOfFinrankLtL`), so that

`‖B (u, v)‖_{H^{k,p}} ≤ C ‖u‖_{H^{k,p}} ‖v‖_{H^{k,p}}`

with `C` depending on `B`, `k`, `p` and `E`. For `B` the multiplication of `ℂ` this is the algebra
property of `H^{k,p}(E)`, `k p > n`.

This is the form in which nonlinear terms enter elliptic regularity on the `Lᵖ` Sobolev scale:
once a solution lies in `H^{k,p}` with `k p > n`, a quadratic nonlinearity `Q (u, u)` lies in the
same space, and an elliptic operator of order `m` returns the solution in `H^{k + m,p}`.

## The argument

The real-valued case is the algebra property of the weak-derivative spaces `W^{k,p}(E)`, `k p > n`
(`TauCeti.Wkp.value_mulOfFinrankLtL_ae`), transported through Calderón's identification of
`W^{k,p}(E)` with the real-valued elements of `H^{k,p}(E, ℂ)`
(`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`). Vector values are reduced to real
values by real bases of `F` and `G`, since a real-linear functional of the values of an element
of `H^{k,p}` is the value of an element of `W^{k,p}`
(`TemperedDistribution.MemSobolev.exists_wkp_value_ae_eq_comp`), and conversely the value of an
element of `W^{k,p}` times a fixed vector is in `H^{k,p}`
(`TauCeti.Wkp.exists_memSobolev_value_smul`).

Boundedness needs no further estimate: an element of `H^{k,p}` is determined by its `Lᵖ`
function (`BesselPotentialSpace.inclusionLp`), and the closed graph theorem applies
(`ContinuousLinearMap.bilinOfAeEq`).

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39.
* A.-P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math. **4** (1961), 33–49.
-/

public section

noncomputable section

open MeasureTheory Module TauCeti
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

namespace TemperedDistribution

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]

section Product

variable {k : ℕ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

/-- **Bilinear products in supercritical Bessel-potential spaces.** Let `1 < p` and let `k` be an
integer with `k p > n`, where `n` is the dimension of `E`. Let `B` be a real bilinear map from
finite-dimensional complex normed spaces `F` and `G` to a complex Banach space `K`. For `Lᵖ`
functions `u ∈ H^{k,p}(E, F)` and `v ∈ H^{k,p}(E, G)`, the function `x ↦ B (u x) (v x)` is an
`Lᵖ` function in `H^{k,p}(E, K)`. -/
theorem MemSobolev.exists_memSobolev_bilin (hp : 1 < p) (hkp : (finrank ℝ E : ℝ) < k * p)
    (B : F →L[ℝ] G →L[ℝ] K) {u : Lp F p (volume : Measure E)}
    {v : Lp G p (volume : Measure E)} (hu : MemSobolev k p (u : 𝓢'(E, F)))
    (hv : MemSobolev k p (v : 𝓢'(E, G))) :
    ∃ w : Lp K p (volume : Measure E), (w =ᵐ[volume] fun x ↦ B (u x) (v x)) ∧
      MemSobolev k p (w : 𝓢'(E, K)) := by
  have hkp' : (finrank ℝ E : ℝ) < k * (p : ℝ≥0∞).toReal := by simpa using hkp
  set bF := Module.finBasis ℝ F
  set bG := Module.finBasis ℝ G
  -- The real coordinates of `u` and `v` in the bases `bF` and `bG`, as elements of `W^{k,p}`.
  choose r hr using fun i ↦ hu.exists_wkp_value_ae_eq_comp (mod_cast hp) ENNReal.coe_ne_top
    (bF.coord i).toContinuousLinearMap
  choose t ht using fun j ↦ hv.exists_wkp_value_ae_eq_comp (mod_cast hp) ENNReal.coe_ne_top
    (bG.coord j).toContinuousLinearMap
  -- Their products, again in `W^{k,p}` since `k p > n`.
  have hw (ij : Fin (finrank ℝ F) × Fin (finrank ℝ G)) :=
    Wkp.value_mulOfFinrankLtL_ae hkp' (r ij.1) (t ij.2)
  -- The products times the vectors `B (bF i) (bG j)`, as elements of `H^{k,p}(E, K)`.
  choose z hz hzS using fun ij : _ × _ ↦
    Wkp.exists_memSobolev_value_smul (mod_cast hp) ENNReal.coe_ne_top _
      (Wkp.mulOfFinrankLtL hkp' (r ij.1) (t ij.2)) (B (bF ij.1) (bG ij.2))
  have hsum : ∀ᵐ x ∂volume, ∑ ij, z ij x = B (u x) (v x) := by
    filter_upwards [ae_all_iff.2 hz, ae_all_iff.2 hw, ae_all_iff.2 hr, ae_all_iff.2 ht]
      with x hzx hwx hrx htx
    conv_rhs => rw [← bF.sum_repr (u x), ← bG.sum_repr (v x)]
    simp only [hzx, hwx, hrx, htx, map_sum, map_smul, sum_apply,
      smul_apply, Fintype.sum_prod_type, LinearMap.coe_toContinuousLinearMap',
      Basis.coord_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_comm]
  refine ⟨∑ ij, z ij, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ z, hsum] with x h₁ h₂
    rw [h₁, h₂]
  rw [Lp.toTemperedDistribution_sum]
  exact MemSobolev.sum fun ij _ ↦ hzS ij

end Product

end TemperedDistribution

namespace BesselPotentialSpace

open TemperedDistribution

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
  {k : ℕ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The products of elements of `H^{k,p}(E, F)` and `H^{k,p}(E, G)` lie in `H^{k,p}(E, K)`, read
through their `Lᵖ` functions. -/
private theorem exists_inclusionLp_ae_eq_bilin (hp : 1 < p)
    (hkp : (finrank ℝ E : ℝ) < k * p) (B : F →L[ℝ] G →L[ℝ] K) (u : H^{k, p}(E, F))
    (v : H^{k, p}(E, G)) :
    ∃ w : H^{k, p}(E, K), ((inclusionLp (Nat.cast_nonneg k)).restrictScalars ℝ w : E → K)
      =ᵐ[volume] fun x ↦ B ((inclusionLp (Nat.cast_nonneg k)).restrictScalars ℝ u x)
        ((inclusionLp (Nat.cast_nonneg k)).restrictScalars ℝ v x) := by
  obtain ⟨w, hw, hwS⟩ := (memSobolev_inclusionLp (Nat.cast_nonneg k) u).exists_memSobolev_bilin
    hp hkp B (memSobolev_inclusionLp (Nat.cast_nonneg k) v)
  refine ⟨hwS.toBesselPotentialSpace, ?_⟩
  rw [ContinuousLinearMap.coe_restrictScalars',
    (inclusionLp_eq_iff (Nat.cast_nonneg k)).2 (hwS.toBesselPotentialSpace_toDistr).symm]
  exact hw

/-- The `Lᵖ` function of an element of `H^{k,p}(E, K)` determines it, as a real-linear map. -/
private theorem inclusionLp_restrictScalars_injective :
    Function.Injective ((inclusionLp (Nat.cast_nonneg k)).restrictScalars ℝ :
      H^{k, p}(E, K) →L[ℝ] Lp K p (volume : Measure E)) := by
  simpa only [ContinuousLinearMap.coe_restrictScalars'] using
    inclusionLp_injective (Nat.cast_nonneg k)

variable (k) in
/-- **Multiplication in supercritical Bessel-potential spaces.** Let `1 < p` and let `k` be an
integer with `k p > n`, where `n` is the dimension of `E`. A real bilinear map `B : F × G → K`,
with `F` and `G` finite-dimensional, acts on `H^{k,p}(E, F) × H^{k,p}(E, G)` by pointwise
application, `(u, v) ↦ (x ↦ B (u x) (v x))`, as a bounded real bilinear map into `H^{k,p}(E, K)`.
It is characterized by `BesselPotentialSpace.coeFn_inclusionLp_bilinOfFinrankLtL` and
`BesselPotentialSpace.eq_bilinOfFinrankLtL_iff`. -/
def bilinOfFinrankLtL (hp : 1 < p) (hkp : (finrank ℝ E : ℝ) < k * p) (B : F →L[ℝ] G →L[ℝ] K) :
    H^{k, p}(E, F) →L[ℝ] H^{k, p}(E, G) →L[ℝ] H^{k, p}(E, K) :=
  ContinuousLinearMap.bilinOfAeEq B ((inclusionLp (Nat.cast_nonneg k)).restrictScalars ℝ)
    ((inclusionLp (Nat.cast_nonneg k)).restrictScalars ℝ)
    inclusionLp_restrictScalars_injective (exists_inclusionLp_ae_eq_bilin hp hkp B)

/-- The `Lᵖ` function of the product `bilinOfFinrankLtL k hp hkp B u v` is the pointwise
application of `B` to the `Lᵖ` functions of `u` and `v`. -/
theorem coeFn_inclusionLp_bilinOfFinrankLtL (hp : 1 < p) (hkp : (finrank ℝ E : ℝ) < k * p)
    (B : F →L[ℝ] G →L[ℝ] K) (u : H^{k, p}(E, F)) (v : H^{k, p}(E, G)) :
    inclusionLp (Nat.cast_nonneg k) (bilinOfFinrankLtL k hp hkp B u v) =ᵐ[volume]
      fun x ↦ B (inclusionLp (Nat.cast_nonneg k) u x) (inclusionLp (Nat.cast_nonneg k) v x) := by
  simpa only [bilinOfFinrankLtL, ContinuousLinearMap.coe_restrictScalars'] using
    ContinuousLinearMap.coeFn_bilinOfAeEq (hiZ := inclusionLp_restrictScalars_injective)
      (h := exists_inclusionLp_ae_eq_bilin hp hkp B) u v

/-- The product `bilinOfFinrankLtL k hp hkp B u v` is the unique element of `H^{k,p}(E, K)` whose
`Lᵖ` function is the pointwise application of `B` to those of `u` and `v`. -/
theorem eq_bilinOfFinrankLtL_iff (hp : 1 < p) (hkp : (finrank ℝ E : ℝ) < k * p)
    (B : F →L[ℝ] G →L[ℝ] K) {u : H^{k, p}(E, F)} {v : H^{k, p}(E, G)} {w : H^{k, p}(E, K)} :
    w = bilinOfFinrankLtL k hp hkp B u v ↔ inclusionLp (Nat.cast_nonneg k) w =ᵐ[volume]
      fun x ↦ B (inclusionLp (Nat.cast_nonneg k) u x) (inclusionLp (Nat.cast_nonneg k) v x) := by
  simpa only [bilinOfFinrankLtL, ContinuousLinearMap.coe_restrictScalars'] using
    ContinuousLinearMap.eq_bilinOfAeEq_iff (hiZ := inclusionLp_restrictScalars_injective)
      (h := exists_inclusionLp_ae_eq_bilin hp hkp B) (x := u) (y := v) (z := w)

/-- Exchanging the factors: the product of `v` and `u` for the flipped map `B.flip` is the product
of `u` and `v` for `B`. -/
theorem bilinOfFinrankLtL_flip (hp : 1 < p) (hkp : (finrank ℝ E : ℝ) < k * p)
    (B : F →L[ℝ] G →L[ℝ] K) (u : H^{k, p}(E, F)) (v : H^{k, p}(E, G)) :
    bilinOfFinrankLtL k hp hkp B.flip v u = bilinOfFinrankLtL k hp hkp B u v :=
  (eq_bilinOfFinrankLtL_iff hp hkp B).2 <| by
    simpa using coeFn_inclusionLp_bilinOfFinrankLtL hp hkp B.flip v u

/-- For a complex bilinear map `B`, the product `bilinOfFinrankLtL k hp hkp B` of the underlying
real bilinear map is complex linear in its first factor. -/
theorem bilinOfFinrankLtL_bilinearRestrictScalars_smul_left (hp : 1 < p)
    (hkp : (finrank ℝ E : ℝ) < k * p) (B : F →L[ℂ] G →L[ℂ] K) (c : ℂ) (u : H^{k, p}(E, F))
    (v : H^{k, p}(E, G)) :
    bilinOfFinrankLtL k hp hkp (B.bilinearRestrictScalars ℝ ℝ) (c • u) v =
      c • bilinOfFinrankLtL k hp hkp (B.bilinearRestrictScalars ℝ ℝ) u v := by
  refine ((eq_bilinOfFinrankLtL_iff hp hkp _).2 ?_).symm
  filter_upwards [Lp.coeFn_smul c (inclusionLp (Nat.cast_nonneg k)
      (bilinOfFinrankLtL k hp hkp (B.bilinearRestrictScalars ℝ ℝ) u v)),
    coeFn_inclusionLp_bilinOfFinrankLtL hp hkp (B.bilinearRestrictScalars ℝ ℝ) u v,
    Lp.coeFn_smul c (inclusionLp (Nat.cast_nonneg k) u)] with x h₁ h₂ h₃
  simp [h₁, h₂, h₃]

/-- For a complex bilinear map `B`, the product `bilinOfFinrankLtL k hp hkp B` of the underlying
real bilinear map is complex linear in its second factor. -/
theorem bilinOfFinrankLtL_bilinearRestrictScalars_smul_right (hp : 1 < p)
    (hkp : (finrank ℝ E : ℝ) < k * p) (B : F →L[ℂ] G →L[ℂ] K) (c : ℂ) (u : H^{k, p}(E, F))
    (v : H^{k, p}(E, G)) :
    bilinOfFinrankLtL k hp hkp (B.bilinearRestrictScalars ℝ ℝ) u (c • v) =
      c • bilinOfFinrankLtL k hp hkp (B.bilinearRestrictScalars ℝ ℝ) u v := by
  refine ((eq_bilinOfFinrankLtL_iff hp hkp _).2 ?_).symm
  filter_upwards [Lp.coeFn_smul c (inclusionLp (Nat.cast_nonneg k)
      (bilinOfFinrankLtL k hp hkp (B.bilinearRestrictScalars ℝ ℝ) u v)),
    coeFn_inclusionLp_bilinOfFinrankLtL hp hkp (B.bilinearRestrictScalars ℝ ℝ) u v,
    Lp.coeFn_smul c (inclusionLp (Nat.cast_nonneg k) v)] with x h₁ h₂ h₃
  simp [h₁, h₂, h₃]

/-- The products of two orders and exponents agree: if `u₀ ∈ H^{k₀,p₀}` and `u₁ ∈ H^{k₁,p₁}` are
the same tempered distribution, and so are `v₀` and `v₁`, then so are the products
`bilinOfFinrankLtL k₀ hp₀ hkp₀ B u₀ v₀` and `bilinOfFinrankLtL k₁ hp₁ hkp₁ B u₁ v₁`. -/
theorem toDistr_bilinOfFinrankLtL_eq_toDistr_bilinOfFinrankLtL {k₀ k₁ : ℕ} {p₀ p₁ : ℝ≥0}
    [Fact (1 ≤ (p₀ : ℝ≥0∞))] [Fact (1 ≤ (p₁ : ℝ≥0∞))] (hp₀ : 1 < p₀)
    (hkp₀ : (finrank ℝ E : ℝ) < k₀ * p₀) (hp₁ : 1 < p₁) (hkp₁ : (finrank ℝ E : ℝ) < k₁ * p₁)
    (B : F →L[ℝ] G →L[ℝ] K) {u₀ : H^{k₀, p₀}(E, F)} {u₁ : H^{k₁, p₁}(E, F)}
    {v₀ : H^{k₀, p₀}(E, G)} {v₁ : H^{k₁, p₁}(E, G)} (hu : u₀.toDistr = u₁.toDistr)
    (hv : v₀.toDistr = v₁.toDistr) :
    (bilinOfFinrankLtL k₀ hp₀ hkp₀ B u₀ v₀).toDistr =
      (bilinOfFinrankLtL k₁ hp₁ hkp₁ B u₁ v₁).toDistr := by
  rw [toDistr_eq_toDistr_iff_inclusionLp_ae_eq (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hu hv ⊢
  filter_upwards [coeFn_inclusionLp_bilinOfFinrankLtL hp₀ hkp₀ B u₀ v₀,
    coeFn_inclusionLp_bilinOfFinrankLtL hp₁ hkp₁ B u₁ v₁, hu, hv] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

end BesselPotentialSpace
