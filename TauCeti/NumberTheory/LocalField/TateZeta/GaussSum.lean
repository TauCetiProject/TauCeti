/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.TateZeta.Epsilon
import TauCeti.NumberTheory.LocalField.AddChar.Fourier
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean

/-!
# The local Gauss sum and explicit epsilon factors at a nonarchimedean place

Let `K` be a nonarchimedean local field with residue field of cardinality `q`, `ψ` a nontrivial
continuous additive character of `K` of conductor exponent `ν` (`ψ` is trivial on `P ^ (-ν)` and
not on `P ^ (-ν - 1)`), and `ω` a quasi-character of `Kˣ` of conductor exponent `c`. Write

`f̂(y) = ∫ f(x) ψ(x y) dx`

for the Fourier transform with the self-dual measure of `ψ`, as in
`TauCeti.TateZeta.epsilonFactor`.

For ramified `ω` (that is, `c ≥ 1`) the standard test vector is `f° = ω⁻¹ 1_{𝒪ˣ}`, and for a
uniformizer `ϖ` the **local Gauss sum** is (Kudla (3.31))

`𝔤(ω, ψ) = q ^ ((ν + c) / 2) ∫_{𝒪ˣ} ω⁻¹(y) ψ(ϖ ^ (-ν - c) y) dy`,

that is, `𝔤(ω, ψ) = q ^ ((ν + c) / 2) f̂°(ϖ ^ (-ν - c))`.

Two symmetries of `f°` determine its transform. It transforms by `ω` under the units, so
`f̂°(u x) = ω(u) f̂°(x)` for `u ∈ 𝒪ˣ`, by the dilation law of the transform. It is supported in
`𝒪`, so `f̂°` is periodic under the annihilator `P ^ (-ν)` of `𝒪`; and it is periodic under
`P ^ c`, so `f̂°` is supported in the annihilator `P ^ (-ν - c)` of `P ^ c`. On `P ^ (-ν - c + 1)`
the first two symmetries are incompatible, because `ω` is nontrivial on `1 + P ^ (c - 1)`. Hence
`f̂°` lives on the shell `{x | v_K(x) = -ν - c}`, where it is
`f̂°(x) = 𝔤(ω, ψ) q ^ (-(ν + c) / 2) ω(ϖ ^ (ν + c) x)` (Kudla (3.31)). Fourier inversion then gives
`𝔤(ω, ψ) 𝔤(ω⁻¹, ψ) = ω(-1)`, and comparison with the complex conjugate gives `|𝔤(ω, ψ)| = 1`.

This gives the explicit epsilon factors: for `ω` unramified (by rescaling `ψ` to conductor
exponent `0`), `ε(s, ω, ψ) = ω(ϖ ^ ν) q ^ ((1/2 - s) ν)`, and for `ω` ramified (by Kudla's
(3.27) at `f°`), `ε(s, ω, ψ) = ω(ϖ ^ (ν + c)) q ^ ((1/2 - s) (ν + c)) 𝔤(ω, ψ)`. In particular
`|ε(s, ω, ψ)| = q ^ ((1/2 - re s - r) (ν + c))`, `r` the exponent of `ω`, so
`|ε(1/2, ω, ψ)| = 1` for unitary `ω`.

## Main definitions

* `TauCeti.TateZeta.ramifiedTestVector ω`: the test vector `f° = ω⁻¹ 1_{𝒪ˣ}` in `S(K)`.
* `TauCeti.TateZeta.localGaussSum ψ ω ϖ`: the local Gauss sum `𝔤(ω, ψ)` computed with the
  uniformizer `ϖ`.

## Main results

* `TauCeti.TateZeta.fourierCompactlySupported_ramifiedTestVector_apply_eq_zero`: `f̂°(x) = 0` unless
  `v_K(x) = -ν - c`.
* `TauCeti.TateZeta.fourierCompactlySupported_ramifiedTestVector`: Kudla's (3.31),
  `f̂° = 𝔤(ω, ψ) q ^ (-(ν + c) / 2) ω(ϖ ^ (ν + c) ·) 1_{𝒪ˣ}(ϖ ^ (ν + c) ·)`.
* `TauCeti.TateZeta.localGaussSum_mul_localGaussSum_inv`: `𝔤(ω, ψ) 𝔤(ω⁻¹, ψ) = ω(-1)`.
* `TauCeti.TateZeta.conj_localGaussSum`: `conj 𝔤(ω, ψ) = ω(-1) 𝔤(ω⁻¹, ψ)`.
* `TauCeti.TateZeta.norm_localGaussSum`: `|𝔤(ω, ψ)| = 1`.
* `TauCeti.TateZeta.apply_zpow_mul_localGaussSum_eq`: `ω(ϖ ^ (ν + c)) 𝔤(ω, ψ)` does not depend on
  the uniformizer `ϖ`.
* `TauCeti.TateZeta.epsilonFactor_of_unramified`,
  `TauCeti.TateZeta.epsilonFactor_of_ramified`: the explicit epsilon factors.
* `TauCeti.TateZeta.norm_epsilonFactor`, `TauCeti.TateZeta.norm_epsilonFactor_eq_one`: the
  absolute value of the epsilon factor, which is `1` on the line `re s + r = 1/2`.

## References

* S. S. Kudla, *Tate's thesis*, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, (3.27)–(3.31).
* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, Thesis (1950), in
  Cassels–Fröhlich, *Algebraic Number Theory*, §2.5.
-/

public section

noncomputable section

open MeasureTheory LocallyConstant AddChar ValuativeRel
open scoped ComplexConjugate

namespace TauCeti.TateZeta

open ClassFieldTheory

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-! ### The standard test vector `ω⁻¹ 1_{𝒪ˣ}` -/

/-- **Kudla's standard test vector** `f° = ω⁻¹ 1_{𝒪ˣ}` for a ramified quasi-character `ω`: the
function equal to `ω(x)⁻¹` on the units `𝒪ˣ` of the ring of integers and to `0` elsewhere, as a
test function in `S(K)`. -/
def ramifiedTestVector (ω : Kˣ →ₜ* ℂˣ) : compactlySupported ℂ K ℂ :=
  extendByZeroUnits ℂ K ℂ
    ⟨(ω⁻¹).isSmoothCharacter.toLocallyConstant.indicator
        ⟨Subgroup.isClosed_of_isOpen _ (isOpen_unitFiltration 0), isOpen_unitFiltration 0⟩,
      indicator_mem_compactlySupported _ _ (isCompact_unitFiltration 0)⟩

variable (ω : Kˣ →ₜ* ℂˣ)

/-- On `Kˣ`, the test vector `f°` is the indicator of `𝒪ˣ` times `ω⁻¹`. -/
theorem ramifiedTestVector_apply_val (u : Kˣ) :
    (ramifiedTestVector ω : LocallyConstant K ℂ) u =
      (unitFiltration K 0 : Set Kˣ).indicator (fun u ↦ (ω u : ℂ)⁻¹) u := by
  rw [ramifiedTestVector, extendByZeroUnits_apply_val]
  simp [LocallyConstant.indicator_apply, Units.val_inv_eq_inv_val]

variable {ω}

/-- `f°(u) = ω(u)⁻¹` for a unit `u` of `𝒪[K]`. -/
theorem ramifiedTestVector_apply_of_mem {u : Kˣ} (hu : u ∈ unitFiltration K 0) :
    (ramifiedTestVector ω : LocallyConstant K ℂ) u = (ω u : ℂ)⁻¹ := by
  rw [ramifiedTestVector_apply_val, Set.indicator_of_mem hu]

variable (ω) in
/-- `f°` vanishes off the units of `𝒪[K]`, that is, wherever the valuation is not `1`. -/
theorem ramifiedTestVector_apply_of_valuation_ne_one {x : K} (hx : valuation K x ≠ 1) :
    (ramifiedTestVector ω : LocallyConstant K ℂ) x = 0 := by
  by_cases h0 : x = 0
  · rw [h0, ramifiedTestVector, extendByZeroUnits_apply_of_not_isUnit _ not_isUnit_zero]
  · rw [← Units.val_mk0 h0, ramifiedTestVector_apply_val, Set.indicator_of_notMem]
    rwa [SetLike.mem_coe, mem_unitFiltration_zero, Units.val_mk0]

variable (ω) in
@[simp]
theorem ramifiedTestVector_apply_zero : (ramifiedTestVector ω : LocallyConstant K ℂ) 0 = 0 :=
  ramifiedTestVector_apply_of_valuation_ne_one ω (by simp)

variable (ω) in
/-- `f°` is supported in the ring of integers `𝒪 = P ^ 0`. -/
theorem support_ramifiedTestVector_subset :
    Function.support (ramifiedTestVector ω : LocallyConstant K ℂ) ⊆
      ((valuation K).leAddSubgroup (uniformizer K ^ (0 : ℤ)) : Set K) := by
  intro x hx
  by_contra h
  refine hx (ramifiedTestVector_apply_of_valuation_ne_one ω fun h1 ↦ h ?_)
  simp [Valuation.coe_leAddSubgroup, h1]

/-- **`f°` transforms by `ω` under the units**: translating `f°` by `u ∈ 𝒪ˣ`, `x ↦ f°(u⁻¹ x)`,
multiplies it by `ω(u)`. -/
theorem compactlySupportedRep_ramifiedTestVector {u : Kˣ} (hu : u ∈ unitFiltration K 0) :
    compactlySupportedRep ℂ Kˣ K ℂ u (ramifiedTestVector ω) = (ω u : ℂ) • ramifiedTestVector ω := by
  refine compactlySupported.ext fun x ↦ ?_
  rw [coe_compactlySupportedRep_units]
  simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : x = 0
  · simp [h0]
  · rw [← Units.val_mk0 h0, ← Units.val_mul, ramifiedTestVector_apply_val,
      ramifiedTestVector_apply_val]
    by_cases hx : Units.mk0 x h0 ∈ unitFiltration K 0
    · rw [Set.indicator_of_mem (mul_mem (inv_mem hu) hx), Set.indicator_of_mem hx, map_mul,
        map_inv, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
    · rw [Set.indicator_of_notMem (fun h ↦ hx (by simpa using mul_mem hu h)),
        Set.indicator_of_notMem hx, mul_zero]

/-- `conj f°_ω = f°_{ω⁻¹}`: on the units of `𝒪[K]` the values of `ω` have absolute value one. -/
@[simp]
theorem conj_ramifiedTestVector_apply (x : K) :
    conj ((ramifiedTestVector ω : LocallyConstant K ℂ) x) =
      (ramifiedTestVector ω⁻¹ : LocallyConstant K ℂ) x := by
  by_cases hx : valuation K x = 1
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have hu : Units.mk0 x hx0 ∈ unitFiltration K 0 := (mem_unitFiltration_zero _).2 hx
    have hn : ‖(ω (Units.mk0 x hx0) : ℂ)‖ = 1 := by
      rw [norm_coe_apply_eq_rpow_characterExponent,
        normalizedAbsoluteValue_of_mem_unitFiltration_zero hu, NNRat.cast_one, Real.one_rpow]
    rw [← Units.val_mk0 hx0, ramifiedTestVector_apply_of_mem hu,
      ramifiedTestVector_apply_of_mem hu, map_inv₀, ← Complex.inv_eq_conj hn, _root_.inv_apply,
      Units.val_inv_eq_inv_val]
  · rw [ramifiedTestVector_apply_of_valuation_ne_one ω hx,
      ramifiedTestVector_apply_of_valuation_ne_one ω⁻¹ hx, map_zero]

variable (ω) in
/-- **`f°` is periodic under `P ^ c` for ramified `ω`**, `c ≥ 1` the conductor exponent: if
`v_K(w) ≥ c` then `f°(x + w) = f°(x)`, since `x + w = x (1 + w / x)` with `1 + w / x ∈ U(K, c)`
for a unit `x` of `𝒪[K]`, and `v_K(x + w) ≠ 0` when `v_K(x) ≠ 0`. -/
theorem ramifiedTestVector_apply_add (hω : ¬ unitFiltration K 0 ≤ ω.ker) {w : K}
    (hw : valuation K w ≤ uniformizer K ^ (characterConductorExp K ω : ℤ)) (x : K) :
    (ramifiedTestVector ω : LocallyConstant K ℂ) (x + w) =
      (ramifiedTestVector ω : LocallyConstant K ℂ) x := by
  set c := characterConductorExp K ω
  have hc : c ≠ 0 := fun h ↦ hω ((characterConductorExp_eq_zero_iff K ω).1 h)
  have hw1 : valuation K w < 1 := hw.trans_lt <| by
    rw [zpow_natCast]
    exact pow_lt_one₀ zero_le uniformizer_lt_one hc
  by_cases hx : valuation K x = 1
  · -- `x + w = x t` with `t = 1 + w / x ∈ U(K, c)`, on which `ω` is trivial.
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have hwx : valuation K (w / x) = valuation K w := by rw [map_div₀, hx, div_one]
    have ht : valuation K (1 + w / x) = 1 := (valuation K).map_one_add_of_lt (hwx ▸ hw1)
    have ht0 : 1 + w / x ≠ 0 := by intro h; simp [h] at ht
    set u := Units.mk0 x hx0
    set t := Units.mk0 (1 + w / x) ht0
    have hxw : x + w = ((u * t : Kˣ) : K) := by
      simp only [u, t, Units.val_mul, Units.val_mk0]
      field_simp
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have htc : t ∈ unitFiltration K c := by
      rw [mem_unitFiltration_iff_valuation_sub_one_le hc hπ,
        valuation_eq_uniformizer_of_irreducible hπ]
      simpa [t, hwx, zpow_natCast] using hw
    have hu : u ∈ unitFiltration K 0 := (mem_unitFiltration_zero u).2 hx
    have hωt : ω t = 1 := unitFiltration_characterConductorExp_le_ker K ω htc
    rw [hxw, ← Units.val_mk0 hx0, ramifiedTestVector_apply_of_mem hu,
      ramifiedTestVector_apply_of_mem (mul_mem hu (unitFiltration_antitone (Nat.zero_le c) htc)),
      map_mul, hωt, mul_one]
  · -- Off the units, `x + w` is not a unit of `𝒪[K]` either.
    have hxw : valuation K (x + w) ≠ 1 := by
      by_cases hlt : valuation K w < valuation K x
      · rwa [(valuation K).map_add_eq_of_lt_left hlt]
      · exact ((valuation K).map_add_lt ((not_lt.1 hlt).trans_lt hw1) hw1).ne
    rw [ramifiedTestVector_apply_of_valuation_ne_one ω hx,
      ramifiedTestVector_apply_of_valuation_ne_one ω hxw]

/-! ### Auxiliary computations -/

/-- The normalized absolute value of `ϖ ^ m` is `q ^ (-m)`, for a uniformizer `ϖ`. -/
private theorem coe_normalizedAbsoluteValue_zpow {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (m : ℤ) :
    ((normalizedAbsoluteValue K ((ϖ ^ m : Kˣ) : K) : ℚ≥0) : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-m) := by
  rw [coe_normalizedAbsoluteValue_eq_zpow,
    normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def ϖ).1 hϖ), toAdd_ofAdd]

/-- `q ^ (-m / 2) q ^ (m / 2) = 1`. -/
private theorem natCard_rpow_neg_half_mul_rpow_half (m : ℤ) :
    (Nat.card 𝓀[K] : ℝ) ^ (-(m : ℝ) / 2) * (Nat.card 𝓀[K] : ℝ) ^ ((m : ℝ) / 2) = 1 := by
  rw [← Real.rpow_add (natCard_residueField_pos (K := K) (R := ℝ)), neg_div, neg_add_cancel,
    Real.rpow_zero]

/-- `ϖ ^ m x` is a unit of `𝒪[K]` exactly when `v_K(x) = -m`. -/
private theorem valuation_zpow_mul_eq_one_iff {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (m : ℤ) (x : K) :
    valuation K (((ϖ ^ m : Kˣ) : K) * x) = 1 ↔ valuation K x = uniformizer K ^ (-m) := by
  rw [map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ.valuation_eq, zpow_neg, mul_comm,
    mul_eq_one_iff_eq_inv₀ (zpow_ne_zero _ uniformizer_ne_zero)]

/-- `|ϖ ^ m| ^ (s - 1/2) = q ^ ((1/2 - s) m)` for a uniformizer `ϖ`. -/
private theorem normalizedAbsoluteValue_zpow_cpow {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (m : ℤ)
    (s : ℂ) :
    (((normalizedAbsoluteValue K ((ϖ ^ m : Kˣ) : K) : ℚ≥0) : ℝ) : ℂ) ^ (s - 1 / 2) =
      (Nat.card 𝓀[K] : ℂ) ^ ((1 / 2 - s) * m) := by
  rw [coe_normalizedAbsoluteValue_zpow hϖ, ← Real.rpow_intCast,
    ← Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _), Complex.ofReal_natCast]
  congr 1
  push_cast
  ring

/-- `‖ω(ϖ ^ m) q ^ ((1/2 - s) m)‖ = q ^ ((1/2 - re s - r) m)`, `r` the exponent of `ω`. -/
private theorem norm_apply_zpow_mul_cpow {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (ω : Kˣ →ₜ* ℂˣ)
    (m : ℤ) (s : ℂ) :
    ‖(ω (ϖ ^ m) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ ((1 / 2 - s) * m)‖ =
      (Nat.card 𝓀[K] : ℝ) ^ ((1 / 2 - s.re - characterExponent K ω) * m) := by
  have hq := natCard_residueField_pos (K := K) (R := ℝ)
  rw [norm_mul, norm_coe_apply_eq_rpow_characterExponent, coe_normalizedAbsoluteValue_zpow hϖ,
    Complex.norm_natCast_cpow_of_pos (Nat.cast_pos.1 hq), ← Real.rpow_intCast,
    ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
  congr 1
  have hre : ((1 / 2 - s) * (m : ℂ)).re = (1 / 2 - s.re) * m := by
    norm_num [Complex.mul_re]
  rw [hre]
  push_cast
  ring

/-! ### The Fourier transform of `f°` -/

/-- **`f̂°` transforms by `ω` under the units**: `f̂°(u x) = ω(u) f̂°(x)` for `u ∈ 𝒪ˣ`, for the
Fourier transform `f ↦ ∫ e(-(x y)) f(x) dμ(x)` of any additive character `e` and any additive Haar
measure `μ`, by the substitution `x ↦ u x`. -/
theorem fourierIntegral_ramifiedTestVector_mul [MeasurableSpace K] [BorelSpace K]
    (e : AddChar K Circle) (μ : Measure K) [μ.IsAddHaarMeasure] {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) (x : K) :
    Fourier.fourierIntegral e μ (ramifiedTestVector ω : LocallyConstant K ℂ) (u * x) =
      ω u * Fourier.fourierIntegral e μ (ramifiedTestVector ω : LocallyConstant K ℂ) x := by
  have h := fourierIntegral_comp_smul_of_isNonarchimedeanLocalField e μ (LinearMap.mul K K)
    (ramifiedTestVector ω : LocallyConstant K ℂ) u⁻¹ x
  have hf : (fun v ↦ (ramifiedTestVector ω : LocallyConstant K ℂ) (u⁻¹ • v)) =
      (ω u : ℂ) • ⇑(ramifiedTestVector ω : LocallyConstant K ℂ) := by
    funext v
    have hv := congrArg (fun g : compactlySupported ℂ K ℂ ↦ (g : LocallyConstant K ℂ) v)
      (compactlySupportedRep_ramifiedTestVector (ω := ω) hu)
    simpa [coe_compactlySupportedRep_units, Units.smul_def] using hv
  rw [hf, VectorFourier.fourierIntegral_const_smul, Pi.smul_apply,
    normalizedAbsoluteValue_of_mem_unitFiltration_zero (inv_mem hu), Module.finrank_self,
    NNRat.cast_one, one_pow, inv_one, one_smul, inv_inv, Units.smul_def, smul_eq_mul,
    smul_eq_mul] at h
  rw [Fourier.fourierIntegral_eq_vectorFourierIntegral, ← h]

variable [MeasurableSpace K] [BorelSpace K] {ψ : AddChar K Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)

/-- The transform of `f°` for the kernel `ψ(x y)` is Mathlib's Fourier integral for `ψ⁻¹`. -/
private theorem coe_fourier_ramifiedTestVector (ω : Kˣ →ₜ* ℂˣ) :
    ⇑(fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
        (ramifiedTestVector ω) : LocallyConstant K ℂ) =
      VectorFourier.fourierIntegral ψ⁻¹ ψ.selfDualMeasure (LinearMap.mul K K)
        (ramifiedTestVector ω : LocallyConstant K ℂ) := by
  rw [coe_fourierCompactlySupported_apply, selfDualMeasure_inv,
    Fourier.fourierIntegral_eq_vectorFourierIntegral]

omit [MeasurableSpace K] [BorelSpace K] in
include hψ h1 in
/-- The annihilator of `P ^ m` under `(x, y) ↦ ψ⁻¹(x y)` is `P ^ (-ν - m)`. -/
private theorem characterAnnihilator_inv_leAddSubgroup (m : ℤ) :
    ((valuation K).leAddSubgroup (uniformizer K ^ m)).characterAnnihilator ψ⁻¹
        (LinearMap.mul K K) =
      (valuation K).leAddSubgroup (uniformizer K ^ (-ψ.conductorExponent - m)) := by
  rw [characterAnnihilator_leAddSubgroup (setOf_eq_one_mem_nhds_zero (AddChar.continuous_inv hψ))
    (inv_ne_one.2 h1), conductorExponent_inv]

/-- **`f̂°` is periodic under `P ^ (-ν)`**, the annihilator of the ring of integers, which
contains the support of `f°`. -/
private theorem fourierCompactlySupported_ramifiedTestVector_apply_add {t : K}
    (ht : valuation K t ≤ uniformizer K ^ (-ψ.conductorExponent)) (x : K) :
    (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
        (ramifiedTestVector ω) : LocallyConstant K ℂ) (x + t) =
      (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
        (ramifiedTestVector ω) : LocallyConstant K ℂ) x := by
  rw [coe_fourier_ramifiedTestVector hψ h1]
  refine VectorFourier.periodic_fourierIntegral _ _ _ (support_ramifiedTestVector_subset ω) ?_ x
  rw [characterAnnihilator_inv_leAddSubgroup hψ h1, sub_zero]
  simpa [Valuation.mem_leAddSubgroup_iff] using ht

variable (ω) in
/-- **`f̂°` is supported in `P ^ (-ν - c)`** for ramified `ω`: it is the annihilator of `P ^ c`,
under which `f°` is periodic. -/
private theorem fourierCompactlySupported_ramifiedTestVector_apply_eq_zero_of_not_le
    (hω : ¬ unitFiltration K 0 ≤ ω.ker)
    {x : K} (hx : ¬ valuation K x ≤
      uniformizer K ^ (-ψ.conductorExponent - characterConductorExp K ω)) :
    (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
        (ramifiedTestVector ω) : LocallyConstant K ℂ) x = 0 := by
  rw [coe_fourier_ramifiedTestVector hψ h1]
  by_contra hne
  have hsupp := VectorFourier.support_fourierIntegral_subset ψ⁻¹ ψ.selfDualMeasure
    (LinearMap.mul K K) (f := ⇑(ramifiedTestVector ω : LocallyConstant K ℂ))
    (U := (valuation K).leAddSubgroup (uniformizer K ^ (characterConductorExp K ω : ℤ)))
    (fun w hw y ↦ ramifiedTestVector_apply_add ω hω (by simpa [Valuation.mem_leAddSubgroup_iff]
      using hw) y) hne
  rw [characterAnnihilator_inv_leAddSubgroup hψ h1] at hsupp
  exact hx (by simpa [Valuation.mem_leAddSubgroup_iff] using hsupp)

variable (ω) in
/-- **`f̂°` vanishes on `P ^ (-ν - c + 1)`** for ramified `ω`: there it is invariant under
`1 + P ^ (c - 1)`, by the periodicity under `P ^ (-ν)`, while it transforms by `ω`, which is
nontrivial on `1 + P ^ (c - 1)`. -/
private theorem fourierCompactlySupported_ramifiedTestVector_apply_eq_zero_of_le
    (hω : ¬ unitFiltration K 0 ≤ ω.ker)
    {x : K} (hx : valuation K x ≤
      uniformizer K ^ (-ψ.conductorExponent - characterConductorExp K ω + 1)) :
    (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
        (ramifiedTestVector ω) : LocallyConstant K ℂ) x = 0 := by
  set c := characterConductorExp K ω
  have hc : c ≠ 0 := fun h ↦ hω ((characterConductorExp_eq_zero_iff K ω).1 h)
  -- A unit `u ∈ U(K, c - 1)` with `ω(u) ≠ 1`.
  have hle : ¬ unitFiltration K (c - 1) ≤ ω.ker := by
    rw [← characterConductorExp_le_iff]
    omega
  obtain ⟨u, hu, hωu⟩ := not_le_iff_exists_mem_notMem.1 hle
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨-, hu1⟩ := (mem_unitFiltration_iff_valuation_le hπ).1 hu
  rw [valuation_eq_uniformizer_of_irreducible hπ] at hu1
  -- `u x = x + (u - 1) x` with `(u - 1) x ∈ P ^ (-ν)`.
  have ht : valuation K (((u : K) - 1) * x) ≤ uniformizer K ^ (-ψ.conductorExponent) := by
    rw [map_mul]
    calc valuation K ((u : K) - 1) * valuation K x
        ≤ uniformizer K ^ (c - 1) *
            uniformizer K ^ (-ψ.conductorExponent - (c : ℤ) + 1) :=
          mul_le_mul' hu1 hx
      _ = uniformizer K ^ (-ψ.conductorExponent) := by
          rw [← zpow_natCast, ← zpow_add₀ uniformizer_ne_zero]
          congr 1
          omega
  have h := fourierCompactlySupported_ramifiedTestVector_apply_add (ω := ω) hψ h1 ht x
  rw [show x + ((u : K) - 1) * x = u * x by ring, coe_fourierCompactlySupported_apply,
    fourierIntegral_ramifiedTestVector_mul _ _ (unitFiltration_antitone (Nat.zero_le _) hu)] at h
  rw [coe_fourierCompactlySupported_apply]
  have hsub : ((ω u : ℂ) - 1) * Fourier.fourierIntegral ψ⁻¹ ψ⁻¹.selfDualMeasure
      (ramifiedTestVector ω : LocallyConstant K ℂ) x = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  refine (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 fun h' ↦ hωu ?_)
  exact Units.ext (by simpa using h')

variable (ω) in
/-- **The support of `f̂°`** for ramified `ω` is the shell `v_K(x) = -ν - c`: `f̂°(x) = 0` at every
other `x`. -/
theorem fourierCompactlySupported_ramifiedTestVector_apply_eq_zero
    (hω : ¬ unitFiltration K 0 ≤ ω.ker) {x : K}
    (hx : valuation K x ≠
      uniformizer K ^ (-(ψ.conductorExponent + characterConductorExp K ω))) :
    (fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
        (ramifiedTestVector ω) : LocallyConstant K ℂ) x = 0 := by
  by_cases h0 : x = 0
  · exact fourierCompactlySupported_ramifiedTestVector_apply_eq_zero_of_le ω hψ h1 hω (by simp [h0])
  by_cases hle : valuation K x ≤
      uniformizer K ^ (-ψ.conductorExponent - characterConductorExp K ω)
  · refine fourierCompactlySupported_ramifiedTestVector_apply_eq_zero_of_le ω hψ h1 hω ?_
    rw [← Units.val_mk0 h0] at hle hx ⊢
    rw [valuation_le_uniformizer_zpow_iff] at hle ⊢
    rw [valuation_eq_uniformizer_zpow] at hx
    have hne : (normalizedValuation K (Units.mk0 x h0)).toAdd ≠
        -(ψ.conductorExponent + characterConductorExp K ω) := fun h ↦ hx (by rw [h])
    omega
  · exact fourierCompactlySupported_ramifiedTestVector_apply_eq_zero_of_not_le ω hψ h1 hω hle

/-! ### The local Gauss sum -/

/-- **The local Gauss sum** `𝔤(ω, ψ) = q ^ ((ν + c) / 2) ∫_{𝒪ˣ} ω⁻¹(y) ψ(ϖ ^ (-ν - c) y) dy`
(Kudla (3.31)), for the self-dual measure `dy` of `ψ`, where `q` is the cardinality of the residue
field, `ν` the conductor exponent of `ψ`, `c` that of `ω` and `ϖ` a uniformizer. It is meaningful
for ramified `ω` and nontrivial continuous `ψ`, where `|𝔤(ω, ψ)| = 1`
(`TauCeti.TateZeta.norm_localGaussSum`). It depends on `ϖ` through the factor `ω(ϖ) ^ (-ν - c)`
(`TauCeti.TateZeta.apply_zpow_mul_localGaussSum_eq`). -/
def localGaussSum (ψ : AddChar K Circle) (ω : Kˣ →ₜ* ℂˣ) (ϖ : Kˣ) : ℂ :=
  ((Nat.card 𝓀[K] : ℝ) ^ (((ψ.conductorExponent + characterConductorExp K ω : ℤ) : ℝ) / 2) : ℝ) *
    ∫ y, (ramifiedTestVector ω : LocallyConstant K ℂ) y *
      (ψ (((ϖ ^ (-(ψ.conductorExponent + characterConductorExp K ω)) : Kˣ) : K) * y) : ℂ)
      ∂ψ.selfDualMeasure

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [BorelSpace K] in
/-- An integral against the phase `ψ(z y)` is the Fourier integral for `ψ⁻¹`. -/
private theorem integral_mul_apply_mul_eq_fourierIntegral (μ : Measure K) (f : K → ℂ) (z : K) :
    ∫ y, f y * (ψ (z * y) : ℂ) ∂μ = Fourier.fourierIntegral ψ⁻¹ μ f z := by
  rw [Fourier.fourierIntegral_def]
  congr 1 with y
  rw [AddChar.inv_apply, neg_neg, Circle.smul_def, smul_eq_mul, mul_comm y, mul_comm]

/-- **The Gauss sum as a Fourier coefficient**: `𝔤(ω, ψ) = q ^ ((ν + c) / 2) f̂°(ϖ ^ (-ν - c))`,
for the transform `f̂(z) = ∫ f(y) ψ(z y) dy`. -/
theorem localGaussSum_eq_fourierIntegral (ϖ : Kˣ) :
    localGaussSum ψ ω ϖ =
      ((Nat.card 𝓀[K] : ℝ) ^ (((ψ.conductorExponent + characterConductorExp K ω : ℤ) : ℝ) / 2) :
        ℝ) *
      Fourier.fourierIntegral ψ⁻¹ ψ.selfDualMeasure (ramifiedTestVector ω : LocallyConstant K ℂ)
          ((ϖ ^ (-(ψ.conductorExponent + characterConductorExp K ω)) : Kˣ) : K) := by
  rw [localGaussSum, integral_mul_apply_mul_eq_fourierIntegral]

/-- **Kudla's (3.31)**: for ramified `ω` and a uniformizer `ϖ`, the transform of `f° = ω⁻¹ 1_{𝒪ˣ}`
is `f̂°(x) = 𝔤(ω, ψ) q ^ (-(ν + c) / 2) ω(ϖ ^ (ν + c) x) 1_{𝒪ˣ}(ϖ ^ (ν + c) x)`; that is,
`𝔤(ω, ψ) q ^ (-(ν + c) / 2)` times the translate `x ↦ (ω 1_{𝒪ˣ})(ϖ ^ (ν + c) x)` of the standard
test vector of `ω⁻¹`. -/
theorem fourierCompactlySupported_ramifiedTestVector (hω : ¬ unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) :
    fourierCompactlySupported ψ⁻¹ (AddChar.continuous_inv hψ) (inv_ne_one.2 h1)
        (ramifiedTestVector ω) =
      ((((Nat.card 𝓀[K] : ℝ) ^
          (-((ψ.conductorExponent + characterConductorExp K ω : ℤ) : ℝ) / 2) : ℝ) : ℂ) *
          localGaussSum ψ ω ϖ) •
        compactlySupportedRep ℂ Kˣ K ℂ (ϖ ^ (-(ψ.conductorExponent + characterConductorExp K ω)))
          (ramifiedTestVector ω⁻¹) := by
  set n : ℤ := ψ.conductorExponent + characterConductorExp K ω
  refine compactlySupported.ext fun x ↦ ?_
  simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    coe_compactlySupportedRep_units, zpow_neg, inv_inv]
  by_cases hx : valuation K x = uniformizer K ^ (-n)
  · -- `x = u ϖ ^ (-n)` with `u = ϖ ^ n x ∈ 𝒪ˣ`.
    have hu1 := (valuation_zpow_mul_eq_one_iff hϖ n x).2 hx
    have hu0 : ((ϖ ^ n : Kˣ) : K) * x ≠ 0 := fun h ↦ by
      rw [h, map_zero] at hu1
      exact zero_ne_one hu1
    set u := Units.mk0 _ hu0
    have hu : u ∈ unitFiltration K 0 := (mem_unitFiltration_zero u).2 hu1
    have hxu : x = u * ((ϖ ^ (-n) : Kˣ) : K) := by
      simp only [u, Units.val_mk0, zpow_neg, Units.val_inv_eq_inv_val]
      field_simp
    rw [show ((ϖ ^ n : Kˣ) : K) * x = u from rfl, ramifiedTestVector_apply_of_mem hu,
      _root_.inv_apply, Units.val_inv_eq_inv_val, inv_inv, localGaussSum_eq_fourierIntegral,
      ← mul_assoc, ← Complex.ofReal_mul, natCard_rpow_neg_half_mul_rpow_half, Complex.ofReal_one,
      one_mul, hxu, coe_fourierCompactlySupported_apply, selfDualMeasure_inv,
      fourierIntegral_ramifiedTestVector_mul _ _ hu, zpow_neg, mul_comm]
  · rw [fourierCompactlySupported_ramifiedTestVector_apply_eq_zero ω hψ h1 hω hx,
      ramifiedTestVector_apply_of_valuation_ne_one _
        (fun h ↦ hx ((valuation_zpow_mul_eq_one_iff hϖ n x).1 h)), mul_zero]

include hψ h1 in
/-- **`𝔤(ω, ψ) 𝔤(ω⁻¹, ψ) = ω(-1)`** for ramified `ω`, by Fourier inversion `f̂̂° = f°(-·)`
evaluated at `1` with (3.31). -/
theorem localGaussSum_mul_localGaussSum_inv (hω : ¬ unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) :
    localGaussSum ψ ω ϖ * localGaussSum ψ ω⁻¹ ϖ = ω (-1) := by
  have h := fourierCompactlySupported_fourierCompactlySupported (AddChar.continuous_inv hψ)
    (inv_ne_one.2 h1) (ramifiedTestVector ω)
  rw [fourierCompactlySupported_ramifiedTestVector hψ h1 hω hϖ, map_smul,
    fourierCompactlySupported_compactlySupportedRep] at h
  have h' := congrArg (fun g : compactlySupported ℂ K ℂ ↦ (g : LocallyConstant K ℂ) 1) h
  simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    coe_compactlySupportedRep_units, inv_inv, mul_one] at h'
  -- `ω(-1)⁻¹ = ω(-1)`, as `(-1) ^ 2 = 1`.
  have hω1 : (ω (-1) : ℂ)⁻¹ = ω (-1) := inv_eq_of_mul_eq_one_right (by
    rw [← Units.val_mul, ← map_mul, neg_one_mul, neg_neg, map_one, Units.val_one])
  rw [show (((-1 : Kˣ)⁻¹ : Kˣ) : K) = ((-1 : Kˣ) : K) by simp, ramifiedTestVector_apply_of_mem
    ((mem_unitFiltration_zero (-1 : Kˣ)).2 (by simp)), hω1, coe_fourierCompactlySupported_apply,
    selfDualMeasure_inv, coe_normalizedAbsoluteValue_zpow hϖ] at h'
  rw [← h', localGaussSum_eq_fourierIntegral (ω := ω⁻¹), characterConductorExp_inv]
  set n : ℤ := ψ.conductorExponent + characterConductorExp K ω
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hq : 0 < q := natCard_residueField_pos
  have ha : ((q ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hq _).ne'
  have hsq : q ^ n = (q ^ ((n : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  rw [neg_div, Real.rpow_neg hq.le, neg_neg, hsq]
  push_cast
  field_simp

/-- **The complex conjugate of the Gauss sum**: `conj 𝔤(ω, ψ) = ω(-1) 𝔤(ω⁻¹, ψ)`. -/
theorem conj_localGaussSum (ϖ : Kˣ) :
    conj (localGaussSum ψ ω ϖ) = ω (-1) * localGaussSum ψ ω⁻¹ ϖ := by
  set n : ℤ := ψ.conductorExponent + characterConductorExp K ω
  rw [localGaussSum, map_mul, Complex.conj_ofReal, ← integral_conj]
  -- `conj (f°_ω(y) ψ(z y)) = f°_{ω⁻¹}(y) ψ(-z y)`.
  have hconj (y : K) : conj ((ramifiedTestVector ω : LocallyConstant K ℂ) y *
      (ψ (((ϖ ^ (-n) : Kˣ) : K) * y) : ℂ)) =
      (ramifiedTestVector ω⁻¹ : LocallyConstant K ℂ) y *
        (ψ ((((-1 : Kˣ) : K) * ((ϖ ^ (-n) : Kˣ) : K)) * y) : ℂ) := by
    rw [map_mul, conj_ramifiedTestVector_apply, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv, Units.val_neg, Units.val_one, neg_one_mul, neg_mul]
  -- `ω(-1)⁻¹ = ω(-1)`, as `(-1) ^ 2 = 1`.
  have hω1 : (ω (-1) : ℂ)⁻¹ = ω (-1) := inv_eq_of_mul_eq_one_right (by
    rw [← Units.val_mul, ← map_mul, neg_one_mul, neg_neg, map_one, Units.val_one])
  rw [integral_congr_ae (Filter.Eventually.of_forall hconj),
    integral_mul_apply_mul_eq_fourierIntegral,
    fourierIntegral_ramifiedTestVector_mul _ _ ((mem_unitFiltration_zero (-1 : Kˣ)).2 (by simp)),
    localGaussSum_eq_fourierIntegral (ω := ω⁻¹), characterConductorExp_inv, _root_.inv_apply,
    Units.val_inv_eq_inv_val, hω1]
  ring

include hψ h1 in
/-- **The Gauss sum has absolute value one** for ramified `ω`: `𝔤(ω, ψ) conj 𝔤(ω, ψ) = 1`. -/
theorem localGaussSum_mul_conj (hω : ¬ unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) : localGaussSum ψ ω ϖ * conj (localGaussSum ψ ω ϖ) = 1 := by
  rw [conj_localGaussSum, mul_left_comm, localGaussSum_mul_localGaussSum_inv hψ h1 hω hϖ,
    ← Units.val_mul, ← map_mul, neg_one_mul, neg_neg, map_one, Units.val_one]

include hψ h1 in
/-- **`|𝔤(ω, ψ)| = 1`** for ramified `ω`. -/
theorem norm_localGaussSum (hω : ¬ unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) : ‖localGaussSum ψ ω ϖ‖ = 1 := by
  have h := localGaussSum_mul_conj hψ h1 hω hϖ
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have h' : ‖localGaussSum ψ ω ϖ‖ ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'

/-- **Independence of the uniformizer**: `ω(ϖ ^ (ν + c)) 𝔤(ω, ψ)` is the same for all
uniformizers `ϖ`. -/
theorem apply_zpow_mul_localGaussSum_eq {ϖ ϖ' : Kˣ} (hϖ : IsUniformizer K ϖ)
    (hϖ' : IsUniformizer K ϖ') :
    (ω (ϖ ^ (ψ.conductorExponent + characterConductorExp K ω)) : ℂ) * localGaussSum ψ ω ϖ =
      ω (ϖ' ^ (ψ.conductorExponent + characterConductorExp K ω)) * localGaussSum ψ ω ϖ' := by
  -- `ϖ' = u ϖ` with `u ∈ 𝒪ˣ`.
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ unitFiltration K 0, ϖ' = u * ϖ := by
    refine ⟨ϖ' * ϖ⁻¹, ?_, by simp⟩
    rw [mem_unitFiltration_zero, Units.val_mul, map_mul, hϖ'.valuation_eq, Units.val_inv_eq_inv_val,
      map_inv₀, hϖ.valuation_eq, mul_inv_cancel₀ uniformizer_ne_zero]
  set n : ℤ := ψ.conductorExponent + characterConductorExp K ω
  rw [localGaussSum_eq_fourierIntegral, localGaussSum_eq_fourierIntegral (ϖ := u * ϖ),
    mul_zpow u ϖ n, mul_zpow u ϖ (-n), map_mul, Units.val_mul, Units.val_mul,
    fourierIntegral_ramifiedTestVector_mul _ _ (zpow_mem hu _)]
  have hun : (ω (u ^ n) : ℂ) * ω (u ^ (-n)) = 1 := by
    rw [← Units.val_mul, ← map_mul, ← zpow_add, add_neg_cancel, zpow_zero, map_one, Units.val_one]
  linear_combination (-(ω (ϖ ^ n) : ℂ) * ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℝ) / 2) : ℝ) *
    Fourier.fourierIntegral ψ⁻¹ ψ.selfDualMeasure (ramifiedTestVector ω : LocallyConstant K ℂ)
      ((ϖ ^ (-n) : Kˣ) : K)) * hun

/-! ### Explicit epsilon factors -/

/-- On the standard test vector, the regularized zeta distribution is the volume of the units:
`R_s(ω⁻¹ 1_{𝒪ˣ}) = ν(𝒪ˣ)`. -/
theorem regularizedZetaFunctional_ramifiedTestVector (ν : Measure Kˣ) [ν.IsHaarMeasure]
    (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    regularizedZetaFunctional ν ω s (ramifiedTestVector ω) = ν.real (unitFiltration K 0) := by
  rw [regularizedZetaFunctional_apply_of_apply_zero _ _ _
      (ramifiedTestVector_apply_zero ω), localZetaIntegral_def,
    show ((ν.real (unitFiltration K 0) : ℝ) : ℂ) =
        ∫ x, (unitFiltration K 0 : Set Kˣ).indicator (fun _ ↦ (1 : ℂ)) x ∂ν by
      rw [integral_indicator_const _ (isOpen_unitFiltration 0).measurableSet, Complex.real_smul,
        mul_one]]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ramifiedTestVector_apply_val]
  by_cases hx : x ∈ unitFiltration K 0
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
      normalizedAbsoluteValue_of_mem_unitFiltration_zero hx, NNRat.cast_one, Complex.ofReal_one,
      Complex.one_cpow, mul_one, inv_mul_cancel₀ (Units.ne_zero _)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, zero_mul]

include hψ h1 in
/-- **The explicit epsilon factor of an unramified character**: for unramified `ω`
and a uniformizer `ϖ`, `ε(s, ω, ψ) = ω(ϖ ^ ν) q ^ ((1/2 - s) ν)`, where `ν` is the conductor
exponent of `ψ`. -/
theorem epsilonFactor_of_unramified (hω : unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) (s : ℂ) :
    epsilonFactor ψ ω s =
      ω (ϖ ^ ψ.conductorExponent) * (Nat.card 𝓀[K] : ℂ) ^ ((1 / 2 - s) * ψ.conductorExponent) := by
  -- `ψ = ψ₀(ϖ ^ ν ·)` for the character `ψ₀ = ψ(ϖ ^ (-ν) ·)` of conductor exponent `0`.
  set ν := ψ.conductorExponent
  set ψ₀ := ψ.mulShift ((ϖ ^ (-ν) : Kˣ) : K)
  have hψ₀ : Continuous ψ₀ := continuous_mulShift hψ _
  have h1₀ : ψ₀ ≠ 1 := (mulShift_unit_eq_one_iff _ (ϖ ^ (-ν)).isUnit).not.2 h1
  have hν₀ : ψ₀.conductorExponent = 0 := by
    rw [conductorExponent_mulShift (setOf_eq_one_mem_nhds_zero hψ) h1,
      normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def ϖ).1 hϖ), toAdd_ofAdd,
      add_neg_cancel]
  have hψψ₀ : ψ = ψ₀.mulShift ((ϖ ^ ν : Kˣ) : K) := by
    rw [mulShift_mulShift, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      mulShift_one]
  rw [hψψ₀, epsilonFactor_mulShift, epsilonFactor_eq_one_of_unramified hψ₀ h1₀ hν₀ hω, mul_one,
    normalizedAbsoluteValue_zpow_cpow hϖ]

include hψ h1 in
/-- **The explicit epsilon factor of a ramified character**: for ramified `ω` and a
uniformizer `ϖ`, `ε(s, ω, ψ) = ω(ϖ ^ (ν + c)) q ^ ((1/2 - s) (ν + c)) 𝔤(ω, ψ)`, where `ν` and `c`
are the conductor exponents of `ψ` and `ω`. This is (3.27) at the standard test vector
`ω⁻¹ 1_{𝒪ˣ}`, whose transform is given by (3.31). -/
theorem epsilonFactor_of_ramified (hω : ¬ unitFiltration K 0 ≤ ω.ker) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) (s : ℂ) :
    epsilonFactor ψ ω s =
      ω (ϖ ^ (ψ.conductorExponent + characterConductorExp K ω)) *
        (Nat.card 𝓀[K] : ℂ) ^ ((1 / 2 - s) * (ψ.conductorExponent + characterConductorExp K ω)) *
          localGaussSum ψ ω ϖ := by
  have hω' : ¬ unitFiltration K 0 ≤ (ω⁻¹).ker := by rwa [ContinuousMonoidHom.ker_inv]
  have h0 : normalizedZetaFunctional (unitsHaar K) ω s (ramifiedTestVector ω) =
      (unitsHaar K).real (unitFiltration K 0) := by
    rw [normalizedZetaFunctional_of_ramified _ _ hω, regularizedZetaFunctional_ramifiedTestVector]
  have hU : ((unitsHaar K).real (unitFiltration K 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (measureReal_unitFiltration_pos _ _).ne'
  rw [epsilonFactor_eq_div hψ h1 (unitsHaar K) (h0 ▸ hU), h0,
    fourierCompactlySupported_ramifiedTestVector hψ h1 hω hϖ,
    map_smul, normalizedZetaFunctional_of_ramified _ _ hω',
    regularizedZetaFunctional_compactlySupportedRep_of_apply_zero _ _ _ _
      (ramifiedTestVector_apply_zero _),
    regularizedZetaFunctional_ramifiedTestVector, smul_eq_mul, div_eq_iff hU]
  -- The eigencharacter `ω⁻¹ ω_{1 - s}` takes the value `ω(ϖ ^ n) q ^ (n (1 - s))` at `ϖ ^ (-n)`.
  have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := by exact_mod_cast (natCard_residueField_pos (K := K)).ne'
  simp only [_root_.mul_apply, _root_.inv_apply, Units.val_mul,
    coe_normalizedAbsCpowCharacter_apply_eq_zpow,
    normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def ϖ).1 hϖ), toAdd_ofAdd,
    ← map_inv, ← zpow_neg, neg_neg]
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, ← Complex.cpow_int_mul,
    show ∀ a g b c d : ℂ, a * g * (b * c * d) = b * (a * c) * g * d from
      fun _ _ _ _ _ ↦ by ring, ← Complex.cpow_add _ _ hq]
  congr 4
  push_cast
  ring

include hψ h1 in
/-- **The absolute value of the epsilon factor**:
`|ε(s, ω, ψ)| = q ^ ((1/2 - re s - r) (ν + c))`, where `r` is the exponent of `ω` and `ν`, `c` the
conductor exponents of `ψ` and `ω`. -/
theorem norm_epsilonFactor (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    ‖epsilonFactor ψ ω s‖ = (Nat.card 𝓀[K] : ℝ) ^
      ((1 / 2 - s.re - characterExponent K ω) *
        (ψ.conductorExponent + characterConductorExp K ω)) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  by_cases hω : unitFiltration K 0 ≤ ω.ker
  · rw [(characterConductorExp_eq_zero_iff K ω).2 hω, Nat.cast_zero, add_zero,
      epsilonFactor_of_unramified hψ h1 hω hϖ, norm_apply_zpow_mul_cpow hϖ]
  · have h := norm_apply_zpow_mul_cpow hϖ ω (ψ.conductorExponent + characterConductorExp K ω) s
    push_cast at h
    rw [epsilonFactor_of_ramified hψ h1 hω hϖ, norm_mul,
      norm_localGaussSum hψ h1 hω hϖ, mul_one, h]

include hψ h1 in
/-- **The epsilon factor has absolute value one on the line `re s + r = 1/2`**, `r` the exponent
of `ω`; for unitary `ω` this is `|ε(1/2, ω, ψ)| = 1`. -/
theorem norm_epsilonFactor_eq_one {ω : Kˣ →ₜ* ℂˣ} {s : ℂ}
    (hs : s.re + characterExponent K ω = 1 / 2) : ‖epsilonFactor ψ ω s‖ = 1 := by
  rw [norm_epsilonFactor hψ h1, show 1 / 2 - s.re - characterExponent K ω = 0 by linarith,
    zero_mul, Real.rpow_zero]

end TauCeti.TateZeta
