/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.Diagonal
public import TauCeti.Examples.Analysis.Normed.Operator.Nonarchimedean.DominantMinor

/-!
# Finite-slope and unit-root summands of diagonal operators

Let `K` be a complete ultrametric field whose norm comes from a real additive valuation `v` with
base `b > 1`, and let `ϖ ∈ K` have `v ϖ = 1`.

* For `u = diag (ϖ ^ i)` on `C₀(ℕ, K)` the slopes are `0, 1, 2, …`, and the finite-slope
  summand `M_(≤h)` is spanned by the coordinate vectors `e i` with `i ≤ h`: the finite-slope
  projector at `h` is the coordinate projection onto these indices, and it is zero for `h < 0`.
* For `u = diag (ϖ⁻¹, 1, ϖ, ϖ ^ 2, …)`, with entries `ϖ⁻¹ * ϖ ^ i`, the operator norm is `‖ϖ⁻¹‖ > 1`
  and the slope `-1` occurs. The finite-slope summand `M_(≤0)` is spanned by `e 0` and `e 1`, while
  the unit-root summand `M_(=0)`, the pure-slope summand of slope `0`, is spanned by `e 1` alone.
  So the two differ: without the bound `‖u‖ ≤ 1` of
  `ContinuousLinearMap.IsPrCompact.eq_of_dvd_of_norm_le_one`, the summand `M_(≤0)` also contains
  eigenvectors of negative slope.

## References

* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127** (1997),
  417–479, Appendix A.
-/

public section

open Filter Topology Polynomial ContinuousLinearMap ZeroAtInftyContinuousMap
open TauCeti.PowerSeries (IsEntirePreparation)
open TauCeti.DominantMinorExample (powEntries powEntries_apply)
open scoped ZeroAtInfty BoundedContinuousFunction PowerSeries

namespace TauCeti.FiniteSlopeExample

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
  (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {ϖ : K} (hϖ : v ϖ = (1 : ℝ))

omit [IsUltrametricDist K] [CompleteSpace K] in
include hϖ in
private theorem valuation_pow (i : ℕ) : v (ϖ ^ i) = ((i : ℝ) : WithTop ℝ) := by
  rw [AddValuation.map_pow, hϖ, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem tendsto_powEntries (hϖ1 : ‖ϖ‖ < 1) :
    Tendsto (powEntries ϖ hϖ1 id) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  convert tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ1 using 1
  exact funext fun i ↦ powEntries_apply ϖ hϖ1 id i

include hb hv hϖ

/-- The diagonal entries `ϖ ^ i`, using `‖ϖ‖ < 1`, which follows from `v ϖ = 1`. -/
noncomputable abbrev powIdEntries : ℕ →ᵇ K :=
  powEntries ϖ ((v.norm_lt_one_iff hb hv).2 (hϖ ▸ WithTop.coe_pos.2 one_pos)) id

/-- **Finite-slope summands of `diag (ϖ ^ i)`.** If `v ϖ = 1`, the Riesz–Coleman projection of
`diag (ϖ ^ i)` for the polynomial factor of the normalised entire preparation of its Fredholm
series at `b ^ h` is the coordinate projection onto the `i ≤ h`. -/
theorem eq_indicatorCLM_setOf_le_of_isEntirePreparation {h : ℝ} {Q : K[X]} {S : K⟦X⟧}
    {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ σ ∈ Set.Iic h,
        (diagonalCLM (powIdEntries v hb hv hϖ)).charPowerSeries.newtonSlopeMultiplicity v σ)
      (diagonalCLM (powIdEntries v hb hv hϖ)).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM (powIdEntries v hb hv hϖ)) Q E) :
    E = indicatorCLM K {i : ℕ | (i : ℝ) ≤ h} := by
  rw [eq_indicatorCLM_of_isEntirePreparation_diagonalCLM v hb hv (tendsto_powEntries _) hQS hE]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, powEntries_apply, id, valuation_pow v hϖ, WithTop.coe_le_coe]

/-- At a negative cutoff the finite-slope summand of `diag (ϖ ^ i)` is zero. -/
theorem eq_zero_of_isEntirePreparation {h : ℝ} (hh : h < 0) {Q : K[X]} {S : K⟦X⟧}
    {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ σ ∈ Set.Iic h,
        (diagonalCLM (powIdEntries v hb hv hϖ)).charPowerSeries.newtonSlopeMultiplicity v σ)
      (diagonalCLM (powIdEntries v hb hv hϖ)).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM (powIdEntries v hb hv hϖ)) Q E) :
    E = 0 := by
  rw [eq_indicatorCLM_setOf_le_of_isEntirePreparation v hb hv hϖ hQS hE,
    Set.eq_empty_of_forall_notMem (s := {i : ℕ | (i : ℝ) ≤ h}) fun i hi ↦
      (Nat.cast_nonneg (α := ℝ) i).not_gt (Set.mem_ofPred_eq ▸ hi |>.trans_lt hh),
    indicatorCLM_empty]

omit [IsUltrametricDist K] [CompleteSpace K] hb hv in
private theorem valuation_inv_mul_pow {hϖ1 : ‖ϖ‖ < 1} (i : ℕ) :
    v ((ϖ⁻¹ • powEntries ϖ hϖ1 id) i) = (((i : ℝ) - 1 : ℝ) : WithTop ℝ) := by
  rw [FunLike.coe_smul, Pi.smul_apply, powEntries_apply, smul_eq_mul, AddValuation.map_mul,
    AddValuation.map_inv, id, valuation_pow v hϖ, hϖ, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
    ← WithTop.coe_add, neg_add_eq_sub]

omit [IsUltrametricDist K] [CompleteSpace K] hb hv hϖ in
private theorem tendsto_inv_smul_powEntries (hϖ1 : ‖ϖ‖ < 1) :
    Tendsto (ϖ⁻¹ • powEntries ϖ hϖ1 id) cofinite (𝓝 0) := by
  have := (tendsto_powEntries hϖ1).const_smul ϖ⁻¹
  rwa [smul_zero] at this

/-- **A negative slope.** If `v ϖ = 1`, the Fredholm series of `diag (ϖ⁻¹, 1, ϖ, ϖ ^ 2, …)` has the
slope `-1`, with multiplicity one. -/
theorem newtonSlopeMultiplicity_inv_smul_neg_one :
    (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)).charPowerSeries.newtonSlopeMultiplicity v (-1) =
      1 := by
  rw [newtonSlopeMultiplicity_charPowerSeries_diagonalCLM v hb hv
    (tendsto_inv_smul_powEntries _), Set.ncard_eq_one]
  refine ⟨0, Set.ext fun i ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, valuation_inv_mul_pow v hϖ, WithTop.coe_eq_coe,
    Set.mem_singleton_iff]
  constructor
  · intro hi
    exact_mod_cast (by linarith : (i : ℝ) = 0)
  · rintro rfl
    norm_num

/-- **The finite-slope summand at `0` of `diag (ϖ⁻¹, 1, ϖ, ϖ ^ 2, …)`.** If `v ϖ = 1`, the
Riesz–Coleman projection for the polynomial factor of the normalised entire preparation of the
Fredholm series at `b ^ 0` is the coordinate projection onto `{0, 1}`: `M_(≤0)` is spanned by
`e 0` and `e 1`. -/
theorem eq_indicatorCLM_pair_of_isEntirePreparation {Q : K[X]} {S : K⟦X⟧}
    {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ (0 : ℝ))
      (∑ᶠ σ ∈ Set.Iic (0 : ℝ),
        (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)).charPowerSeries.newtonSlopeMultiplicity v σ)
      (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)) Q E) :
    E = indicatorCLM K {0, 1} := by
  rw [eq_indicatorCLM_of_isEntirePreparation_diagonalCLM v hb hv
    (tendsto_inv_smul_powEntries _) hQS hE]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, valuation_inv_mul_pow v hϖ, WithTop.coe_le_coe,
    Set.mem_insert_iff, Set.mem_singleton_iff, sub_nonpos]
  constructor
  · intro hi
    have : i ≤ 1 := by exact_mod_cast hi
    omega
  · rintro (rfl | rfl) <;> norm_num

/-- **The unit-root summand of `diag (ϖ⁻¹, 1, ϖ, ϖ ^ 2, …)`.** If `v ϖ = 1`, let `H = Q * S` be the
normalised entire preparation of the Fredholm series at `b ^ 0`, and let `g ∣ Q` have only the
slope `0` and degree the multiplicity of `0`. Then the Riesz–Coleman projection for `g` is the
coordinate projection onto `{1}`: the unit-root summand `M_(=0)` is spanned by `e 1`. It differs
from `M_(≤0)` by `ne_of_isEntirePreparation_of_dvd`. -/
theorem eq_indicatorCLM_singleton_of_dvd {Q g : K[X]} {S : K⟦X⟧}
    {E : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ (0 : ℝ))
      (∑ᶠ σ ∈ Set.Iic (0 : ℝ),
        (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)).charPowerSeries.newtonSlopeMultiplicity v σ)
      (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)).charPowerSeries Q S)
    (hgQ : g ∣ Q) (hg : ∀ s ∈ g.newtonSlopes v, s = 0)
    (hgdeg : g.natDegree =
      (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)).charPowerSeries.newtonSlopeMultiplicity v 0)
    (hE : IsRieszColemanProjection (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)) g E) :
    E = indicatorCLM K {1} := by
  rw [eq_indicatorCLM_of_dvd_diagonalCLM v hb hv (tendsto_inv_smul_powEntries _) le_rfl hQS
    hgQ hg hgdeg hE]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, valuation_inv_mul_pow v hϖ, WithTop.coe_eq_coe,
    Set.mem_singleton_iff, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- **The unit-root summand of `diag (ϖ⁻¹, 1, ϖ, ϖ ^ 2, …)` is not its finite-slope summand at
`0`.** If `v ϖ = 1`, the finite-slope projector at the cutoff `0` and the projector of the slope-`0`
factor differ: `M_(≤0)` contains the eigenvector `e 0` of slope `-1`, which `M_(=0)` does not. -/
theorem ne_of_isEntirePreparation_of_dvd {Q g : K[X]} {S : K⟦X⟧}
    {E E' : C₀(ℕ, K) →L[K] C₀(ℕ, K)}
    (hQS : IsEntirePreparation (b ^ (0 : ℝ))
      (∑ᶠ σ ∈ Set.Iic (0 : ℝ),
        (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)).charPowerSeries.newtonSlopeMultiplicity v σ)
      (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)).charPowerSeries Q S)
    (hE : IsRieszColemanProjection (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)) Q E)
    (hgQ : g ∣ Q) (hg : ∀ s ∈ g.newtonSlopes v, s = 0)
    (hgdeg : g.natDegree =
      (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)).charPowerSeries.newtonSlopeMultiplicity v 0)
    (hE' : IsRieszColemanProjection (diagonalCLM (ϖ⁻¹ • powIdEntries v hb hv hϖ)) g E') :
    E ≠ E' := by
  rw [eq_indicatorCLM_pair_of_isEntirePreparation v hb hv hϖ hQS hE,
    eq_indicatorCLM_singleton_of_dvd v hb hv hϖ hQS hgQ hg hgdeg hE']
  intro h
  simpa using congr($h (single 0 1) 0)

end TauCeti.FiniteSlopeExample
