/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.NumberTheory.LocalField.DeepUnits.Basic
public import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm
public import TauCeti.NumberTheory.Padics.Exp.Disc

/-!
# Deep units and the disc of the `p`-adic exponential

Let `K` be a finite extension of `ℚ_[p]` with absolute ramification index `e`. Two theories of the
exponential and the logarithm apply to `K`, and both use Mathlib's `NormedSpace.exp` and
`NormedSpace.log`:

* the valuation-theoretic one, at every depth `i` with `e < (p - 1) i`: the exponential series
  converges on `𝓂[K] ^ i`, and `exp` and `log` are inverse isomorphisms between `𝓂[K] ^ i` and the
  deep units `U(K,i)` (`TauCeti.deepUnitExpLogEquiv`);
* the normed one, for any complete ultrametric normed `ℚ_[p]`-algebra: `exp` and `log` are
  inverse isometries between the open discs of radius `r₀ = p ^ (-1 / (p - 1))` about `0` and
  about `1` (`TauCeti.expDiscIsometryEquiv`).

Through the `p`-adic norm `TauCeti.padicNormedField K p`, whose topology is the given topology of
`K`, the two theories concern the same functions, and this file compares their domains. An element
of normalised valuation `v` has norm `p ^ (-v / e)`, which is less than `r₀` exactly when
`e < (p - 1) v` (`TauCeti.rpow_neg_div_lt_amiceRadius_zero_iff`). Hence:

* the convergence range `e < (p - 1) i` is exactly the range of depths for which `𝓂[K] ^ i` lies
  in the disc of radius `r₀`
  (`TauCeti.forall_mem_maximalIdeal_pow_padicNormedField_norm_lt_amiceRadius_zero_iff`), and
  likewise for `U(K,i)` and the disc about `1`
  (`TauCeti.forall_mem_unitFiltration_padicNormedField_norm_sub_one_lt_amiceRadius_zero_iff`);
* the disc of radius `r₀` about `0` is `𝓂[K] ^ i₀` for the least depth `i₀ = ⌊e / (p - 1)⌋ + 1`
  in the convergence range, and the disc about `1` is `U(K,i₀)`
  (`TauCeti.ball_zero_amiceRadius_zero_eq_image_maximalIdeal_pow`,
  `TauCeti.ball_one_amiceRadius_zero_eq_image_unitFiltration`);
* on every deep depth, the deep-unit isomorphism is the restriction of the disc isometry
  (`TauCeti.coe_deepUnitExpLogEquiv_apply_eq_expDiscIsometryEquiv_symm`,
  `TauCeti.coe_deepUnitExpLogEquiv_symm_apply_eq_expDiscIsometryEquiv`).

So the disc of the normed theory is the union of the domains of the valuation-theoretic one, and
the normed results, such as the isometry `‖exp x - exp y‖ = ‖x - y‖`, apply on every deep depth.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, Proposition (5.5).
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, 2nd ed., Chapter IV, §1.
-/

public section

open ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [hp : Fact p.Prime] [FinitePadicExtension K p]

/-- The norm `p ^ (-i / e)` of the elements of normalised valuation `i` lies in the disc of
radius `r₀` exactly when `e < (p - 1) i`. -/
private theorem rpow_lt_amiceRadius_zero_iff_natCast {i : ℕ} :
    (p : ℝ) ^ (-(i : ℝ) / absoluteRamificationIndex K p) < amiceRadius p 0 ↔
      absoluteRamificationIndex K p < (p - 1) * i := by
  rw [rpow_neg_div_lt_amiceRadius_zero_iff
    (Nat.cast_pos.mpr (absoluteRamificationIndex_pos K p)),
    ← Nat.cast_pred hp.out.pos, ← Nat.cast_mul, Nat.cast_lt]

/-- The power `πⁱ` of a uniformizer lies in `𝓂[K] ^ i` and has norm at least `p ^ (-i / e)`. -/
private theorem exists_mem_maximalIdeal_pow_rpow_le_padicNormedField_norm (i : ℕ) :
    letI := padicNormedField K p
    ∃ x ∈ 𝓂[K] ^ i,
      (p : ℝ) ^ (-(i : ℝ) / absoluteRamificationIndex K p) ≤ ‖(x : K)‖ := by
  obtain ⟨π, hπ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  refine ⟨π ^ i, Ideal.pow_mem_pow ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit) i, ?_⟩
  have hnot : π ^ i ∉ 𝓂[K] ^ (i + 1) := by
    rw [IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hπ.addVal_pow]
    norm_cast
    omega
  rwa [mem_maximalIdeal_pow_succ_iff_padicNormedField_norm_lt p, not_lt] at hnot

/-! ### Deep filtrations inside the disc -/

/-- **Deep elements lie in the exponential disc.** At a depth `i` with `e < (p - 1) i`, every
element of `𝓂[K] ^ i` has `p`-adic norm less than `r₀ = p ^ (-1 / (p - 1))`. -/
theorem padicNormedField_norm_lt_amiceRadius_zero_of_mem_maximalIdeal_pow {i : ℕ}
    (hi : absoluteRamificationIndex K p < (p - 1) * i) {x : 𝒪[K]} (hx : x ∈ 𝓂[K] ^ i) :
    letI := padicNormedField K p
    ‖(x : K)‖ < amiceRadius p 0 :=
  ((mem_maximalIdeal_pow_iff_padicNormedField_norm_le p x i).mp hx).trans_lt
    (rpow_lt_amiceRadius_zero_iff_natCast.mpr hi)

/-- **Deep units lie in the logarithmic disc.** At a depth `i` with `e < (p - 1) i`, every unit `u`
of `U(K,i)` has `‖u - 1‖ < r₀ = p ^ (-1 / (p - 1))`. -/
theorem padicNormedField_norm_sub_one_lt_amiceRadius_zero_of_mem_unitFiltration {i : ℕ}
    (hi : absoluteRamificationIndex K p < (p - 1) * i) {u : Kˣ} (hu : u ∈ unitFiltration K i) :
    letI := padicNormedField K p
    ‖(u : K) - 1‖ < amiceRadius p 0 := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  exact ((mem_unitFiltration_iff_padicNormedField_norm_sub_one_le p hi0 u).mp hu).trans_lt
    (rpow_lt_amiceRadius_zero_iff_natCast.mpr hi)

/-- **The convergence range is sharp.** The ideal `𝓂[K] ^ i` lies in the disc of radius
`r₀ = p ^ (-1 / (p - 1))` exactly when `e < (p - 1) i`, the range of depths on which the
exponential series of `K` converges. -/
theorem forall_mem_maximalIdeal_pow_padicNormedField_norm_lt_amiceRadius_zero_iff (i : ℕ) :
    letI := padicNormedField K p
    (∀ x ∈ 𝓂[K] ^ i, ‖(x : K)‖ < amiceRadius p 0) ↔
      absoluteRamificationIndex K p < (p - 1) * i := by
  refine ⟨fun h ↦ ?_, fun hi x hx ↦
    padicNormedField_norm_lt_amiceRadius_zero_of_mem_maximalIdeal_pow hi hx⟩
  obtain ⟨x, hx, hle⟩ :=
    exists_mem_maximalIdeal_pow_rpow_le_padicNormedField_norm (K := K) (p := p) i
  exact rpow_lt_amiceRadius_zero_iff_natCast.mp (hle.trans_lt (h x hx))

/-- **The convergence range is sharp for units.** The unit group `U(K,i)` lies in the disc of
radius `r₀ = p ^ (-1 / (p - 1))` about `1` exactly when `e < (p - 1) i`. At `i = 0` the unit `-1`
is too far from `1`: `‖-2‖` is `1` for odd `p` and `r₀ = 2⁻¹` for `p = 2`. -/
theorem forall_mem_unitFiltration_padicNormedField_norm_sub_one_lt_amiceRadius_zero_iff (i : ℕ) :
    letI := padicNormedField K p
    (∀ u ∈ unitFiltration K i, ‖(u : K) - 1‖ < amiceRadius p 0) ↔
      absoluteRamificationIndex K p < (p - 1) * i := by
  let _ := padicNormedField K p
  refine ⟨fun h ↦ ?_, fun hi u hu ↦
    padicNormedField_norm_sub_one_lt_amiceRadius_zero_of_mem_unitFiltration hi hu⟩
  rcases eq_or_ne i 0 with rfl | hi0
  · -- At depth zero, `-1 ∈ U(K,0)` and `‖-1 - 1‖ = ‖2‖` is not less than `r₀`.
    exfalso
    have hmem : (-1 : Kˣ) ∈ unitFiltration K 0 := by
      rw [mem_unitFiltration_zero, Units.val_neg, Units.val_one, Valuation.map_neg,
        Valuation.map_one]
    have h2 := h (-1) hmem
    rw [Units.val_neg, Units.val_one, ← neg_add', norm_neg, one_add_one_eq_two,
      ← map_ofNat (algebraMap ℚ_[p] K) 2, padicNormedField_norm_algebraMap] at h2
    rcases eq_or_ne p 2 with rfl | hp2
    · have hnorm : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by exact_mod_cast Padic.norm_p (p := 2)
      exact inv_lt_amiceRadius_zero_iff.not.mpr (not_not.mpr rfl)
        (by exact_mod_cast hnorm ▸ h2)
    · have hnorm : ‖(2 : ℚ_[p])‖ = 1 := by
        simpa using (Padic.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr
          ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2)
      exact (amiceRadius_lt_one (p := p) 0).not_gt (hnorm ▸ h2)
  · -- At a positive depth, `1 + πⁱ ∈ U(K,i)` has `‖(1 + πⁱ) - 1‖ ≥ p ^ (-i / e)`.
    obtain ⟨x, hx, hle⟩ :=
    exists_mem_maximalIdeal_pow_rpow_le_padicNormedField_norm (K := K) (p := p) i
    have hxle := (mem_maximalIdeal_pow_iff_padicNormedField_norm_le p x i).mp hx
    have hlt : ‖(x : K)‖ < 1 := hxle.trans_lt <| Real.rpow_lt_one_of_one_lt_of_neg
      (Nat.one_lt_cast.mpr hp.out.one_lt) <| div_neg_of_neg_of_pos
        (neg_neg_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)))
        (Nat.cast_pos.mpr (absoluteRamificationIndex_pos K p))
    have hne : (1 : K) + x ≠ 0 := by
      intro h0
      rw [add_eq_zero_iff_neg_eq] at h0
      simp [← h0] at hlt
    have hmem : Units.mk0 (1 + (x : K)) hne ∈ unitFiltration K i := by
      rw [mem_unitFiltration_iff_padicNormedField_norm_sub_one_le p hi0, Units.val_mk0,
        add_sub_cancel_left]
      exact hxle
    have h' := h _ hmem
    rw [Units.val_mk0, add_sub_cancel_left] at h'
    exact rpow_lt_amiceRadius_zero_iff_natCast.mp (hle.trans_lt h')

/-! ### The disc is the least deep filtration step -/

/-- **The exponential disc is a power of the maximal ideal.** In the `p`-adic norm, the open disc
of radius `r₀ = p ^ (-1 / (p - 1))` about `0` in `K` is `𝓂[K] ^ i₀`, for the least depth
`i₀ = ⌊e / (p - 1)⌋ + 1` with `e < (p - 1) i₀`. -/
theorem ball_zero_amiceRadius_zero_eq_image_maximalIdeal_pow :
    letI := padicNormedField K p
    Metric.ball (0 : K) (amiceRadius p 0) =
      ((↑) : 𝒪[K] → K) '' ↑(𝓂[K] ^ (absoluteRamificationIndex K p / (p - 1) + 1)) := by
  let _ := padicNormedField K p
  ext x
  simp only [Metric.mem_ball, dist_zero_right, Set.mem_image, SetLike.mem_coe]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hx1 : x ∈ 𝒪[K] := (mem_integer_iff_padicNormedField_norm_le_one p x).mpr
      (hx.trans (amiceRadius_lt_one 0)).le
    refine ⟨⟨x, hx1⟩, ?_, rfl⟩
    -- Since `(p - 1) ⌊e / (p - 1)⌋ ≤ e`, the radius `p ^ (-⌊e / (p - 1)⌋ / e)` is at least `r₀`.
    rw [mem_maximalIdeal_pow_succ_iff_padicNormedField_norm_lt p]
    exact hx.trans_le <| not_lt.mp fun h ↦
      (Nat.mul_div_le _ _).not_gt (rpow_lt_amiceRadius_zero_iff_natCast.mp h)
  · rintro ⟨y, hy, rfl⟩
    exact padicNormedField_norm_lt_amiceRadius_zero_of_mem_maximalIdeal_pow
      (Nat.lt_mul_div_succ _ (Nat.sub_pos_of_lt hp.out.one_lt)) hy

/-- **The logarithmic disc is a step of the unit filtration.** In the `p`-adic norm, the open disc
of radius `r₀ = p ^ (-1 / (p - 1))` about `1` in `K` is `U(K,i₀)`, for the least depth
`i₀ = ⌊e / (p - 1)⌋ + 1` with `e < (p - 1) i₀`. -/
theorem ball_one_amiceRadius_zero_eq_image_unitFiltration :
    letI := padicNormedField K p
    Metric.ball (1 : K) (amiceRadius p 0) =
      ((↑) : Kˣ → K) '' ↑(unitFiltration K (absoluteRamificationIndex K p / (p - 1) + 1)) := by
  let _ := padicNormedField K p
  ext x
  simp only [Metric.mem_ball, dist_eq_norm, Set.mem_image, SetLike.mem_coe]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_sub, norm_neg, norm_one] at hx
      exact (amiceRadius_lt_one 0).not_gt hx
    refine ⟨Units.mk0 x hx0, ?_, rfl⟩
    rw [mem_unitFiltration_succ_iff_padicNormedField_norm_sub_one_lt p, Units.val_mk0]
    exact hx.trans_le <| not_lt.mp fun h ↦
      (Nat.mul_div_le _ _).not_gt (rpow_lt_amiceRadius_zero_iff_natCast.mp h)
  · rintro ⟨u, hu, rfl⟩
    exact padicNormedField_norm_sub_one_lt_amiceRadius_zero_of_mem_unitFiltration
      (Nat.lt_mul_div_succ _ (Nat.sub_pos_of_lt hp.out.one_lt)) hu

/-! ### The deep-unit isomorphism and the disc isometry -/

/-- **The deep-unit logarithm is the disc logarithm.** At a depth `i` with `e < (p - 1) i`, the
logarithm `U(K,i) → 𝓂[K] ^ i` of `TauCeti.deepUnitExpLogEquiv` is the restriction of the inverse
of the disc isometry `TauCeti.expDiscIsometryEquiv` of `K` with its `p`-adic norm. -/
theorem coe_deepUnitExpLogEquiv_apply_eq_expDiscIsometryEquiv_symm {i : ℕ}
    (hi : absoluteRamificationIndex K p < (p - 1) * i) (u : unitFiltration K i) :
    letI := padicNormedField K p
    letI := padicNormedAlgebra K p
    haveI : CompleteSpace K := FiniteDimensional.completeSpace ℚ_[p] K
    haveI : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
    (((deepUnitExpLogEquiv K hi u).toAdd : 𝒪[K]) : K) =
      (expDiscIsometryEquiv p K).symm ⟨((u : Kˣ) : K), mem_ball_iff_norm.mpr <|
        padicNormedField_norm_sub_one_lt_amiceRadius_zero_of_mem_unitFiltration hi
          u.property⟩ := by
  let _ := padicNormedField K p
  let _ := padicNormedAlgebra K p
  have : CompleteSpace K := FiniteDimensional.completeSpace ℚ_[p] K
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  rw [coe_deepUnitExpLogEquiv_apply, expDiscIsometryEquiv_symm_apply_coe]

/-- **The deep-unit exponential is the disc exponential.** At a depth `i` with `e < (p - 1) i`,
the exponential `𝓂[K] ^ i → U(K,i)` of `TauCeti.deepUnitExpLogEquiv` is the restriction of the
disc isometry `TauCeti.expDiscIsometryEquiv` of `K` with its `p`-adic norm. -/
theorem coe_deepUnitExpLogEquiv_symm_apply_eq_expDiscIsometryEquiv {i : ℕ}
    (hi : absoluteRamificationIndex K p < (p - 1) * i)
    (x : Multiplicative (𝓂[K] ^ i : Ideal 𝒪[K])) :
    letI := padicNormedField K p
    letI := padicNormedAlgebra K p
    haveI : CompleteSpace K := FiniteDimensional.completeSpace ℚ_[p] K
    haveI : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
    (((deepUnitExpLogEquiv K hi).symm x : Kˣ) : K) =
      expDiscIsometryEquiv p K ⟨((x.toAdd : 𝒪[K]) : K), mem_ball_zero_iff.mpr <|
        padicNormedField_norm_lt_amiceRadius_zero_of_mem_maximalIdeal_pow hi
          x.toAdd.property⟩ := by
  let _ := padicNormedField K p
  let _ := padicNormedAlgebra K p
  have : CompleteSpace K := FiniteDimensional.completeSpace ℚ_[p] K
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  rw [coe_deepUnitExpLogEquiv_symm_apply, expDiscIsometryEquiv_apply_coe]

end TauCeti
