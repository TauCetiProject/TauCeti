/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.SmulLeft
public import TauCeti.Analysis.Distribution.Mass.Support
public import TauCeti.Analysis.Distribution.TestFunction.Pullback

/-!
# Normal and locally normal currents

Let `Ω` be an open set of a real normed space `E`. A `k`-current on `Ω` is a continuous linear map
`T` on the test `k`-forms `𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)`, and for `k = j + 1` its boundary is the
`j`-current `∂T = T ∘ d`. The boundary of a `0`-current is zero. The current `T` is

* *locally normal* (`Distribution.IsLocallyNormal`) if `T` and `∂T` both have locally finite
  mass, that is, satisfy order-zero bounds on the tests supported in each compact subset of `Ω`;
* *normal* (`Distribution.IsNormal`) if `T` and `∂T` both have finite mass.

Neither notion includes a support condition: unlike Federer's normal currents, a normal current
here need not have compact support. A current whose support is a compact subset of `Ω` is normal
exactly when it is locally normal, and multiplying a locally normal current by a test function
gives a normal current with compact support. Locally normal currents form a real vector space
stable under the boundary, restriction to open subsets, multiplication by smooth functions and
pushforward along smooth maps proper from `Ω` to an open target set. Normal currents are stable
under the same operations given bounds on the multiplier and its derivative, or on the derivative
of the map; the mass bounds of `TauCeti.Analysis.Distribution.Mass.SmulLeft` and
`TauCeti.Analysis.Distribution.TestFunction.Pullback` control the result.

## Main declarations

* `Distribution.IsLocallyNormal`, `Distribution.IsNormal`: locally normal and normal currents.
* `Distribution.IsNormal.isLocallyNormal`: normal currents are locally normal.
* `Distribution.isNormal_iff_isLocallyNormal_of_isCompact_dsupport`: for a current with compact
  support in `Ω`, normality is local normality.
* `Distribution.IsLocallyNormal.comp_extDerivCLM`, `Distribution.IsNormal.comp_extDerivCLM`: the
  boundary of a (locally) normal current is (locally) normal.
* `Distribution.IsNormal.isNormal_and_isNormal_of_eq_add_comp_extDerivCLM`: in a decomposition
  `T = R + ∂S` of a normal current into currents of finite mass, `R` and `S` are normal.
* `Distribution.IsLocallyNormal.comp_monoCLM`, `Distribution.IsLocallyNormal.comp_smulLeftCLM`,
  `Distribution.IsLocallyNormal.comp_pullbackCLM`: restriction, smooth multiples and pushforward,
  with the corresponding statements for `Distribution.IsNormal`.
* `Distribution.IsLocallyNormal.isNormal_comp_smulLeftCLM`: a test function times a locally normal
  current is normal.
* `Distribution.IsNormal.exists_eq_add_dsupport_subset`: a normal current `T` with compact support
  is the sum of a normal current supported off a closed set `B` and a normal current `T₁` for which
  the integral of a given function `h` against `‖T₁‖` is at most `∫_B h d‖T‖`, up to a given error.
* `Distribution.isNormal_comp_evalCLM_comp_toBoundedContinuousFunctionCLM`: degree-zero point
  currents are normal.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (normal and locally normal currents).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2.
-/

public section

noncomputable section

open Set TopologicalSpace TestFunction ContinuousLinearMap
open scoped ENNReal NNReal Distributions

namespace Distribution

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : Opens E} {k : ℕ}

section Defs

/-- A current `T` on the test `k`-forms on `Ω` is *locally normal* if both `T` and its boundary
`∂T = T ∘ d` have locally finite mass. The boundary of a `0`-current is zero, so in degree zero
this is local finiteness of the mass of `T`. No support condition is imposed. -/
def IsLocallyNormal : {k : ℕ} → (𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V) → Prop
  | 0, T => HasLocallyFiniteMass T
  | _ + 1, T => HasLocallyFiniteMass T ∧ HasLocallyFiniteMass (T ∘L extDerivCLM)

/-- A current `T` on the test `k`-forms on `Ω` is *normal* if both `T` and its boundary
`∂T = T ∘ d` have finite mass. The boundary of a `0`-current is zero, so in degree zero this is
finiteness of the mass of `T`. No support condition is imposed. -/
def IsNormal : {k : ℕ} → (𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V) → Prop
  | 0, T => mass T ≠ ⊤
  | _ + 1, T => mass T ≠ ⊤ ∧ mass (T ∘L extDerivCLM) ≠ ⊤

/-- In degree zero, local normality is local finiteness of the mass. -/
@[simp]
theorem isLocallyNormal_finZero_iff {T : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] V} :
    IsLocallyNormal T ↔ HasLocallyFiniteMass T :=
  Iff.rfl

/-- In degree `k + 1`, local normality is local finiteness of the masses of `T` and `∂T`. -/
theorem isLocallyNormal_succ_iff {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V} :
    IsLocallyNormal T ↔ HasLocallyFiniteMass T ∧ HasLocallyFiniteMass (T ∘L extDerivCLM) :=
  Iff.rfl

/-- In degree zero, normality is finiteness of the mass. -/
@[simp]
theorem isNormal_finZero_iff {T : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] V} :
    IsNormal T ↔ mass T ≠ ⊤ :=
  Iff.rfl

/-- In degree `k + 1`, normality is finiteness of the masses of `T` and `∂T`. -/
theorem isNormal_succ_iff {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V} :
    IsNormal T ↔ mass T ≠ ⊤ ∧ mass (T ∘L extDerivCLM) ≠ ⊤ :=
  Iff.rfl

variable {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}

/-- A locally normal current has locally finite mass. -/
theorem IsLocallyNormal.hasLocallyFiniteMass (hT : IsLocallyNormal T) : HasLocallyFiniteMass T := by
  cases k
  exacts [hT, hT.1]

/-- A normal current has finite mass. -/
theorem IsNormal.mass_ne_top (hT : IsNormal T) : mass T ≠ ⊤ := by
  cases k
  exacts [hT, hT.1]

/-- Normal currents are locally normal. -/
theorem IsNormal.isLocallyNormal (hT : IsNormal T) : IsLocallyNormal T := by
  cases k with
  | zero => exact hasLocallyFiniteMass_of_mass_ne_top T hT
  | succ k =>
    exact ⟨hasLocallyFiniteMass_of_mass_ne_top T hT.1, hasLocallyFiniteMass_of_mass_ne_top _ hT.2⟩

end Defs

section Module

variable {T S : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}

@[simp]
theorem isLocallyNormal_zero : IsLocallyNormal (0 : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V) := by
  cases k
  · rw [isLocallyNormal_finZero_iff]
    simpa using hasLocallyFiniteMass_zero
  · rw [isLocallyNormal_succ_iff]
    exact ⟨by simpa using hasLocallyFiniteMass_zero, by simpa using hasLocallyFiniteMass_zero⟩

theorem IsLocallyNormal.add (hT : IsLocallyNormal T) (hS : IsLocallyNormal S) :
    IsLocallyNormal (T + S) := by
  cases k
  · rw [isLocallyNormal_finZero_iff]
    simpa using HasLocallyFiniteMass.add hT hS
  · rw [isLocallyNormal_succ_iff]
    exact ⟨by simpa using hT.1.add hS.1, by simpa using hT.2.add hS.2⟩

theorem IsLocallyNormal.smul (hT : IsLocallyNormal T) (a : ℝ) : IsLocallyNormal (a • T) := by
  cases k
  · rw [isLocallyNormal_finZero_iff]
    simpa using HasLocallyFiniteMass.smul hT a
  · rw [isLocallyNormal_succ_iff]
    exact ⟨by simpa using hT.1.smul a, by simpa using hT.2.smul a⟩

theorem IsLocallyNormal.neg (hT : IsLocallyNormal T) : IsLocallyNormal (-T) := by
  simpa using hT.smul (-1)

theorem IsLocallyNormal.sub (hT : IsLocallyNormal T) (hS : IsLocallyNormal S) :
    IsLocallyNormal (T - S) := by
  simpa [sub_eq_add_neg] using hT.add hS.neg

@[simp]
theorem isNormal_zero : IsNormal (0 : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V) := by
  cases k
  · simp [isNormal_finZero_iff]
  · simp [isNormal_succ_iff]

theorem IsNormal.add (hT : IsNormal T) (hS : IsNormal S) : IsNormal (T + S) := by
  cases k
  · rw [isNormal_finZero_iff, FunLike.coe_add]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hT, hS⟩) mass_add_le
  · rw [isNormal_succ_iff, add_comp, FunLike.coe_add, FunLike.coe_add]
    exact ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hT.1, hS.1⟩) mass_add_le,
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hT.2, hS.2⟩) mass_add_le⟩

theorem IsNormal.smul (hT : IsNormal T) (a : ℝ) : IsNormal (a • T) := by
  cases k
  · rw [isNormal_finZero_iff, FunLike.coe_smul, mass_smul]
    exact ENNReal.mul_ne_top eNorm_ne_top hT
  · rw [isNormal_succ_iff, smul_comp, FunLike.coe_smul, FunLike.coe_smul, mass_smul, mass_smul]
    exact ⟨ENNReal.mul_ne_top eNorm_ne_top hT.1, ENNReal.mul_ne_top eNorm_ne_top hT.2⟩

theorem IsNormal.neg (hT : IsNormal T) : IsNormal (-T) := by
  simpa using hT.smul (-1)

theorem IsNormal.sub (hT : IsNormal T) (hS : IsNormal S) : IsNormal (T - S) := by
  simpa [sub_eq_add_neg] using hT.add hS.neg

end Module

section Boundary

variable {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V}

/-- **The boundary of a locally normal current is locally normal**, since `∂ ∂ T = 0`. -/
theorem IsLocallyNormal.comp_extDerivCLM (hT : IsLocallyNormal T) :
    IsLocallyNormal (T ∘L extDerivCLM) := by
  cases k
  · exact hT.2
  · refine ⟨hT.2, ?_⟩
    rw [comp_assoc, extDerivCLM_comp_extDerivCLM, comp_zero]
    simpa using hasLocallyFiniteMass_zero

/-- **The boundary of a normal current is normal**, since `∂ ∂ T = 0`. -/
theorem IsNormal.comp_extDerivCLM (hT : IsNormal T) : IsNormal (T ∘L extDerivCLM) := by
  cases k
  · exact hT.2
  · refine ⟨hT.2, ?_⟩
    rw [comp_assoc, extDerivCLM_comp_extDerivCLM, comp_zero, FunLike.coe_zero, mass_zero]
    exact ENNReal.zero_ne_top

/-- In a decomposition `T = R + ∂S` of a normal current into currents of finite mass, `R` and `S`
are normal: `∂R = ∂T` since `∂∂S = 0`, and `∂S = T - R`. -/
theorem IsNormal.isNormal_and_isNormal_of_eq_add_comp_extDerivCLM
    {T R : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V} {S : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V}
    (hT : IsNormal T) (hR : mass R ≠ ⊤) (hS : mass S ≠ ⊤) (h : T = R + S ∘L extDerivCLM) :
    IsNormal R ∧ IsNormal S := by
  refine ⟨?_, isNormal_succ_iff.2 ⟨hS, ?_⟩⟩
  · cases k with
    | zero => exact isNormal_finZero_iff.2 hR
    | succ k =>
      have hRd : R ∘L extDerivCLM = T ∘L extDerivCLM := by
        rw [h, add_comp_extDerivCLM_comp_extDerivCLM]
      exact isNormal_succ_iff.2 ⟨hR, hRd ▸ (isNormal_succ_iff.1 hT).2⟩
  · have hSd : S ∘L extDerivCLM = T - R := by rw [h]; abel
    exact hSd ▸ ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hT.mass_ne_top, hR⟩) mass_sub_le

end Boundary

section CompactSupport

variable {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}

/-- **Compactly supported locally normal currents are normal.** If the support of a locally normal
current is a compact subset of `Ω`, then the current and its boundary have finite mass. -/
theorem IsLocallyNormal.isNormal (hT : IsLocallyNormal T) (hc : IsCompact (dsupport T))
    (hΩ : dsupport T ⊆ Ω) : IsNormal T := by
  cases k with
  | zero => exact HasLocallyFiniteMass.mass_ne_top hT hc hΩ
  | succ k =>
    have hsub : dsupport (T ∘L extDerivCLM) ⊆ dsupport T := by
      rw [coe_comp]
      exact dsupport_comp_extDerivCLM_subset T
    exact ⟨hT.1.mass_ne_top hc hΩ,
      hT.2.mass_ne_top (hc.of_isClosed_subset isClosed_dsupport hsub) (hsub.trans hΩ)⟩

/-- For a current whose support is a compact subset of `Ω`, normality and local normality
agree. -/
theorem isNormal_iff_isLocallyNormal_of_isCompact_dsupport (hc : IsCompact (dsupport T))
    (hΩ : dsupport T ⊆ Ω) : IsNormal T ↔ IsLocallyNormal T :=
  ⟨IsNormal.isLocallyNormal, fun hT => hT.isNormal hc hΩ⟩

end CompactSupport

section Restriction

variable {Ω' : Opens E} {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}

/-- **Restriction.** Precomposing a locally normal current with `monoCLM` is locally normal: for
`Ω' ≤ Ω` this restricts `T` to `Ω'`, and otherwise `monoCLM` is zero (cf.
`TestFunction.extDerivCLM_monoCLM`). -/
theorem IsLocallyNormal.comp_monoCLM (hT : IsLocallyNormal T) :
    IsLocallyNormal (T ∘L (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] F) →L[ℝ] _)) := by
  cases k with
  | zero =>
    rw [isLocallyNormal_finZero_iff, coe_comp]
    exact HasLocallyFiniteMass.comp_monoCLM hT
  | succ k =>
    rw [isLocallyNormal_succ_iff, comp_monoCLM_comp_extDerivCLM, coe_comp, coe_comp]
    exact ⟨hT.1.comp_monoCLM, hT.2.comp_monoCLM⟩

/-- **Restriction.** Precomposing a normal current with `monoCLM` is normal: for `Ω' ≤ Ω` this
restricts `T` to `Ω'`, and otherwise `monoCLM` is zero. -/
theorem IsNormal.comp_monoCLM (hT : IsNormal T) :
    IsNormal (T ∘L (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] F) →L[ℝ] _)) := by
  cases k with
  | zero =>
    rw [isNormal_finZero_iff, coe_comp]
    exact ne_top_of_le_ne_top hT mass_comp_monoCLM_le
  | succ k =>
    rw [isNormal_succ_iff, comp_monoCLM_comp_extDerivCLM, coe_comp, coe_comp]
    exact ⟨ne_top_of_le_ne_top hT.1 mass_comp_monoCLM_le,
      ne_top_of_le_ne_top hT.2 mass_comp_monoCLM_le⟩

end Restriction

section SmulLeft

variable {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V} {f : E → ℝ}

/-- **Smooth multiples.** Multiplying a locally normal current by a smooth function gives a
locally normal current; the boundary obeys `∂(fT) = f ∂T - T ⌞ df`. -/
theorem IsLocallyNormal.comp_smulLeftCLM (hT : IsLocallyNormal T) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    IsLocallyNormal (T ∘L TestFunction.smulLeftCLM _ _ _ f) := by
  cases k with
  | zero =>
    rw [isLocallyNormal_finZero_iff, coe_comp]
    exact HasLocallyFiniteMass.comp_smulLeftCLM hT hf
  | succ k =>
    rw [isLocallyNormal_succ_iff, coe_comp]
    exact ⟨hT.1.comp_smulLeftCLM hf, hT.1.comp_smulLeftCLM_comp_extDerivCLM hf hT.2⟩

/-- **Smooth multiples.** Multiplying a normal current by a smooth function that is bounded on `Ω`
with bounded derivative on `Ω` gives a normal current. -/
theorem IsNormal.comp_smulLeftCLM (hT : IsNormal T) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {C C' : ℝ≥0}
    (hfC : ∀ x ∈ Ω, ‖f x‖ ≤ C) (hdfC : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ C') :
    IsNormal (T ∘L TestFunction.smulLeftCLM _ _ _ f) := by
  have hfC' (x : E) (hx : x ∈ Ω) : ‖f x‖ₑ ≤ C := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hfC x hx)
  have hM (S : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V) (hS : mass S ≠ ⊤) :
      mass (S ∘L TestFunction.smulLeftCLM _ _ _ f) ≠ ⊤ := by
    rw [coe_comp]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hS)
      (mass_comp_smulLeftCLM_le S hf hfC')
  cases k with
  | zero => exact hM T hT
  | succ k =>
    have hdfC' (x : E) (hx : x ∈ Ω) : ‖fderiv ℝ f x‖ₑ ≤ C' := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hdfC x hx)
    refine ⟨hM T hT.1, ne_top_of_le_ne_top ?_
      (mass_comp_smulLeftCLM_comp_extDerivCLM_le T hf hfC' hdfC')⟩
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hT.2,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top) hT.1⟩

/-- **Cutoffs of locally normal currents are normal.** The product `χ T` of a locally normal
current with a test function `χ` on `Ω` is a normal current supported in `tsupport χ`. -/
theorem IsLocallyNormal.isNormal_comp_smulLeftCLM (hT : IsLocallyNormal T) (χ : 𝓓(Ω, ℝ)) :
    IsNormal (T ∘L TestFunction.smulLeftCLM _ _ _ ⇑χ) := by
  have hsub : dsupport (T ∘L TestFunction.smulLeftCLM _ _ _ ⇑χ) ⊆ tsupport χ := by
    rw [coe_comp]
    exact (dsupport_comp_smulLeftCLM_subset T _).trans inter_subset_left
  exact (hT.comp_smulLeftCLM χ.contDiff).isNormal
    (χ.hasCompactSupport.of_isClosed_subset isClosed_dsupport hsub)
    (hsub.trans χ.tsupport_subset)

section Cutting

open Filter MeasureTheory
open scoped Topology

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} {B : Set E}

/-- **Cutting a normal current near a closed set**: let `T` be a normal current whose support is a
compact subset of `Ω`, `B` a closed set and `h` a function with finite integral against the mass
measure of `T`. Then `T = T₁ + T₂` with `T₁` and `T₂` normal, `T₂` supported in the support of `T`
off `B`, and the integral of `h` against the mass measure of `T₁` at most its integral over `B`
against the mass measure of `T`, up to a given error. -/
theorem IsNormal.exists_eq_add_dsupport_subset (hT : IsNormal T) (hKc : IsCompact (dsupport T))
    (hKΩ : dsupport T ⊆ Ω) (hB : IsClosed B) {h : Ω → ℝ≥0∞}
    (hh : ∫⁻ x, h x ∂massMeasure T ≠ ⊤) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ T₁ T₂ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ, T = T₁ + T₂ ∧ IsNormal T₁ ∧ IsNormal T₂ ∧
      dsupport T₁ ⊆ dsupport T ∧ dsupport T₂ ⊆ dsupport T \ B ∧
      ∫⁻ x, h x ∂massMeasure T₁ ≤ ∫⁻ x in (↑) ⁻¹' B, h x ∂massMeasure T + δ := by
  have hTf := hT.isLocallyNormal.hasLocallyFiniteMass
  have hfin : IsFiniteMeasure (massMeasure T) :=
    ⟨by rw [massMeasure_univ hTf]; exact hT.mass_ne_top.lt_top⟩
  have hνfin : IsFiniteMeasure ((massMeasure T).withDensity h) := isFiniteMeasure_withDensity hh
  -- An open neighbourhood `W` of `B` on which the integral of `h` is almost that over `B`.
  obtain ⟨W₀, hBW, hW₀, hW⟩ := ((↑) ⁻¹' B : Set Ω).exists_isOpen_lt_add
    (measure_ne_top ((massMeasure T).withDensity h) _) hδ
  rw [withDensity_apply _ hW₀.measurableSet,
    withDensity_apply _ (hB.preimage continuous_subtypeVal).measurableSet] at hW
  obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.1 hW₀
  -- Cut off with a test function equal to one near `B` on the support, and supported in `W`.
  obtain ⟨χ, hχ01, hχ1, hχW⟩ := exists_cutoff_tsupport_subset (Ω := Ω) (n := ⊤)
    (hKc.inter_right hB) (hWo.mem_nhdsSet.2 fun x hx ↦ hBW (a := ⟨x, hKΩ hx.1⟩) hx.2)
    (inter_subset_left.trans hKΩ)
  have hχd : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ 1 - χ x := contDiff_const.sub χ.contDiff
  set T₁ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ := T ∘L TestFunction.smulLeftCLM _ _ _ ⇑χ
  have hT₁ : IsNormal T₁ := hT.isLocallyNormal.isNormal_comp_smulLeftCLM χ
  have hT₂ : T - T₁ = T ∘L TestFunction.smulLeftCLM _ _ _ (fun x ↦ 1 - χ x) := by
    ext ω
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_sub]
    congr 1
    ext x : 1
    rw [_root_.sub_apply, TestFunction.smulLeftCLM_apply_apply χ.contDiff,
      TestFunction.smulLeftCLM_apply_apply hχd, sub_smul, one_smul]
  refine ⟨T₁, T - T₁, (add_sub_cancel _ _).symm, hT₁, hT.sub hT₁,
    (dsupport_comp_smulLeftCLM_subset T _).trans inter_subset_right, ?_, ?_⟩
  · rw [hT₂]
    intro x hx
    obtain ⟨hx1, hxT⟩ := dsupport_comp_smulLeftCLM_subset T _ hx
    refine ⟨hxT, fun hxB ↦ (notMem_tsupport_iff_eventuallyEq.2 ?_) hx1⟩
    have hev : ∀ᶠ y in 𝓝 x, χ y = 1 := mem_nhdsSet_iff_forall.1 hχ1 x ⟨hxT, hxB⟩
    exact hev.mono fun y hy ↦ by simp [hy]
  · have hle : massMeasure T₁ ≤ (massMeasure T).restrict ((↑) ⁻¹' W) := by
      refine massMeasure_le_of_enorm_apply_le _ fun φ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ← lintegral_indicator hW₀.measurableSet]
      refine (enorm_apply_le_lintegral_massMeasure hTf _).trans (lintegral_mono fun x ↦ ?_)
      rw [TestFunction.smulLeftCLM_apply_apply χ.contDiff, eNorm_smul]
      by_cases hx : (x : E) ∈ W
      · rw [indicator_of_mem (show x ∈ ((↑) ⁻¹' W : Set Ω) from hx)]
        refine mul_le_of_le_one_left' ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (hχ01 x).1]
        exact ENNReal.ofReal_le_one.2 (hχ01 x).2
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχW h)]
    exact (lintegral_mono' hle le_rfl).trans hW.le

end Cutting

end SmulLeft

section Pushforward

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Ω' : Opens E'} {Φ : E → E'}
  {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
  {hΦp : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)}
  {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}

/-- **Pushforward.** The pushforward `Φ_# T = T ∘ Φ^*` of a locally normal current along a map
smooth on `Ω` and proper from `Ω` to `Ω'` is locally normal. -/
theorem IsLocallyNormal.comp_pullbackCLM (hT : IsLocallyNormal T) :
    IsLocallyNormal (T ∘L pullbackCLM Φ hΦ hΦp) := by
  cases k with
  | zero =>
    rw [isLocallyNormal_finZero_iff, coe_comp]
    exact HasLocallyFiniteMass.comp_pullbackCLM hT
  | succ k =>
    rw [isLocallyNormal_succ_iff, comp_pullbackCLM_comp_extDerivCLM, coe_comp, coe_comp]
    exact ⟨hT.1.comp_pullbackCLM, hT.2.comp_pullbackCLM⟩

/-- **Pushforward.** If `‖DΦ‖ ≤ L` on `Ω`, the pushforward `Φ_# T = T ∘ Φ^*` of a normal current
is normal. -/
theorem IsNormal.comp_pullbackCLM (hT : IsNormal T) {L : ℝ≥0}
    (hL : ∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ L) : IsNormal (T ∘L pullbackCLM Φ hΦ hΦp) := by
  have hM {j : ℕ} (S : 𝓓(Ω, E [⋀^Fin j]→L[ℝ] F) →L[ℝ] V) (hS : mass S ≠ ⊤) :
      mass (S ∘L pullbackCLM Φ hΦ hΦp) ≠ ⊤ := by
    rw [coe_comp]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hS)
      (mass_comp_pullbackCLM_le S hL)
  cases k with
  | zero => exact hM T hT
  | succ k =>
    rw [isNormal_succ_iff, comp_pullbackCLM_comp_extDerivCLM]
    exact ⟨hM T hT.1, hM _ hT.2⟩

end Pushforward

section Point

/-- **Point currents are normal.** For `x ∈ E` and a continuous linear map `ℓ` on `0`-forms, the
degree-zero point current `ω ↦ ℓ (ω x)` is normal: its mass is at most `‖ℓ‖`, with equality when
`x ∈ Ω` and `E` is finite-dimensional (`Distribution.mass_apply_apply`). -/
theorem isNormal_comp_evalCLM_comp_toBoundedContinuousFunctionCLM
    (ℓ : (E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] V) (x : E) :
    IsNormal (ℓ ∘L BoundedContinuousFunction.evalCLM ℝ x ∘L
      (toBoundedContinuousFunctionCLM ℝ : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] _)) := by
  rw [isNormal_finZero_iff]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ‖ℓ‖)) (mass_le_iff.2 fun φ hφ => ?_)
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa [TestFunction.coe_toBoundedContinuousFunction] using (ℓ.le_opNorm (φ x)).trans
      (mul_le_of_le_one_right (norm_nonneg ℓ) (hφ x))

end Point

variable (F V)

/-- Normal currents form a real submodule of the continuous linear maps on test forms. -/
def normalCurrentSubmodule (Ω : Opens E) (k : ℕ) :
    Submodule ℝ (𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V) where
  carrier := {T | IsNormal T}
  zero_mem' := isNormal_zero
  add_mem' := IsNormal.add
  smul_mem' a _ h := h.smul a

variable {F V}

@[simp] theorem mem_normalCurrentSubmodule {Ω : Opens E} {k : ℕ}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V} :
    T ∈ normalCurrentSubmodule F V Ω k ↔ IsNormal T := Iff.rfl

end Distribution
