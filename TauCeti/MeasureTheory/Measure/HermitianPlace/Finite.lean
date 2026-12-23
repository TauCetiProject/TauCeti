/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Basic
public import TauCeti.RingTheory.Valuation.Pair
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.ValuationPair
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Star.SkewAdjoint

/-!
# Finite places for hermitian analysis

A place (`TauCeti.HermitianPlace`) is a locally compact ring `A` with involution and the data of
hermitian analysis. It is a *finite place* with ring of integers `O` when `O` is a compact open
subring of volume one to which these data are normalised (`TauCeti.HermitianPlace.IsFinitePlace`):
`O` is stable under the involution, is a valuation pair in `A` (`Subring.IsValuationPair`), and is
self-dual for the character `ψ`; `O` contains a topologically nilpotent unit of `A`, an element `c`
with `star c * c = -1`, a skew element `i` with `i * i = -1`, the element `τ` of trace one, the skew
unit `δ` and its inverse; and the Plancherel constant is one. The rings in view are finite products
of completions of a CM field at finite places, stable under complex conjugation. Such a product is
treated as one ring, so `A` can have zero divisors.

Two normalisations that one could expect among the conditions follow from them. The skew elements of
`O` have measure one, since `(a, b) ↦ τδ⁻¹a + b` identifies pairs of skew elements of `O` with the
elements of `O`. And as the modulus of a place is the Haar character of `A`, the index of `uO` in
`O` is the inverse modulus of `u`, for a unit `u` of `A` in `O`
(`Subring.cardQuot_span_singleton_eq_inv_distribHaarChar`).

Conversely, the integers supply two of the laws of a place. The matrix law follows from the
diagonalisation of matrices over `O`. And the indicator function of `O` is its own transform
`w ↦ ∫ G(v) ψ(star v * w) dv` (`TauCeti.integral_indicator_mul_addChar_star_mul`), so it is a
damping kernel with Plancherel constant one. The construction `TauCeti.HermitianPlace.ofIntegers`
makes a place from the remaining data.

## Main definitions

* `TauCeti.HermitianPlace.IsFinitePlace`: the place `P` is a finite place with integers `O`.
* `TauCeti.HermitianPlace.ofIntegers`: the place with given integers, trace-one element, skew unit,
  measure on the skew elements and character.

## Main results

* `TauCeti.HermitianPlace.IsFinitePlace.skewSplitEquiv_mem_iff`: `τδ⁻¹a + b` is integral exactly
  when `a` and `b` are.
* `TauCeti.HermitianPlace.IsFinitePlace.ν_setOf_mem`,
  `TauCeti.HermitianPlace.IsFinitePlace.ν_setOf_mul_mem`: the measures of the skew elements of `O`
  and of `u⁻¹O`, for a self-adjoint unit `u`.
* `TauCeti.HermitianPlace.IsFinitePlace.ν_setOf_inv_mul_sub_mem`: the measure of the skew elements
  of `t + uO` is inverse to that of the skew elements of `u⁻¹O`.
* `TauCeti.HermitianPlace.IsFinitePlace.forall_ψ_eq_one_iff`: duality on the skew elements.
* `TauCeti.HermitianPlace.IsFinitePlace.volume_setOf_mul_mem`: the volume of `u⁻¹O`.
* `TauCeti.HermitianPlace.IsFinitePlace.distribHaarChar_le_one`,
  `TauCeti.HermitianPlace.IsFinitePlace.distribHaarChar_eq_one`: the modulus of a unit in `O` is at
  most `1`, and it is `1` if the inverse lies in `O` too.
* `TauCeti.HermitianPlace.IsFinitePlace.integral_indicator_mul_ψ`: the indicator function of `O` is
  its own transform.
* `TauCeti.HermitianPlace.isFinitePlace_ofIntegers`: `ofIntegers` is a finite place.
* `TauCeti.HermitianPlace.exists_isFinitePlace`: under the same conditions on `O`, `τ`, `δ`, the
  character and the units of `A`, there is a finite place with these data, without a given measure
  on the skew elements.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis (1950), in
  Cassels–Fröhlich, *Algebraic Number Theory* (1967), §2.2: self-dual measures and the integers at
  a finite place.

The definition, the measures of the skew elements and the duality on them follow
`New.Floors.IntegralPlace`, `New.Floors.IntegralPlace.psi_skew_eq_one_iff`,
`New.Floors.IntegralPlace.volume_setOf_mul_mem` and
`New.Floors.IntegralPlace.skewMeasure_setOf_mul_mem` in
`src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the measure of the integral skew elements
and the index formula for the modulus are part of the definition.
-/

public section

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A]

namespace HermitianPlace

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]

/-- A place `P` over `A` is a **finite place** with ring of integers `O` when the subring `O` of `A`
is open and compact of volume one, is stable under the involution, is a valuation pair in `A` and is
self-dual for the character `P.ψ`, when `O` contains a topologically nilpotent unit of `A`, an
element `c` with `star c * c = -1`, a skew element `i` with `i * i = -1`, the element `P.τ` of trace
one, the skew unit `P.δ` and its inverse, and when the Plancherel constant of `P` is one. -/
structure IsFinitePlace (P : HermitianPlace A) (O : Subring A) : Prop where
  isOpen : IsOpen (O : Set A)
  isCompact : IsCompact (O : Set A)
  volume_eq_one : volume (O : Set A) = 1
  star_mem : ∀ a ∈ O, star a ∈ O
  isValuationPair : O.IsValuationPair
  /-- Some topologically nilpotent element of `O` is a unit of `A`. -/
  exists_isTopologicallyNilpotent : ∃ ϖ : Aˣ, (ϖ : A) ∈ O ∧ IsTopologicallyNilpotent (ϖ : A)
  /-- `-1` is a norm from `O`. -/
  exists_star_mul_self_eq_neg_one : ∃ c ∈ O, star c * c = -1
  /-- `-1` is the square of a skew element of `O`. -/
  exists_star_eq_neg_and_mul_self_eq_neg_one : ∃ i ∈ O, star i = -i ∧ i * i = -1
  τ_mem : P.τ ∈ O
  δ_mem : (P.δ : A) ∈ O
  δ_inv_mem : (↑P.δ⁻¹ : A) ∈ O
  /-- `O` is self-dual for `ψ`: the character `r ↦ ψ(r a)` is trivial on `O` exactly when
  `a ∈ O`. -/
  forall_ψ_mul_eq_one_iff : ∀ a, (∀ r ∈ O, P.ψ (r * a) = 1) ↔ a ∈ O
  plancherelConst_eq_one : P.plancherelConst = 1

namespace IsFinitePlace

variable {P : HermitianPlace A} {O : Subring A} (h : P.IsFinitePlace O)
include h

/-- At a finite place, `τδ⁻¹a + b` is integral exactly when the skew elements `a` and `b` are. -/
theorem skewSplitEquiv_mem_iff [ContinuousStar A] {p : skewAdjoint A × skewAdjoint A} :
    P.skewSplitEquiv p ∈ O ↔ (p.1 : A) ∈ O ∧ (p.2 : A) ∈ O := by
  refine ⟨fun hp ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hs := O.add_mem hp (h.star_mem _ hp)
    have h₁ := P.coe_skewSplitEquiv_symm_fst (P.skewSplitEquiv p)
    have h₂ := P.coe_skewSplitEquiv_symm_snd (P.skewSplitEquiv p)
    rw [ContinuousAddEquiv.symm_apply_apply] at h₁ h₂
    rw [h₁, h₂]
    exact ⟨O.mul_mem h.δ_mem hs, O.sub_mem hp (O.mul_mem h.τ_mem hs)⟩
  · rw [skewSplitEquiv_apply]
    exact O.add_mem (O.mul_mem (O.mul_mem h.τ_mem h.δ_inv_mem) h₁) h₂

/-- At a finite place, the indicator function of the integers is its own transform:
`∫ 1_O(v) ψ(star v * w) dv = 1_O(w)`. -/
theorem integral_indicator_mul_ψ [MeasurableAdd A] [OpensMeasurableSpace A]
    [(volume : Measure A).IsAddRightInvariant] (w : A) :
    ∫ v, (((O : Set A).indicator 1 v : ℝ) : ℂ) * P.ψ (star v * w) =
      (O : Set A).indicator 1 w := by
  rw [integral_indicator_mul_addChar_star_mul h.isOpen.measurableSet h.star_mem
    h.forall_ψ_mul_eq_one_iff]
  simp [Measure.real, h.volume_eq_one, Pi.one_def]

/-- **Duality on the skew elements.** At a finite place with integers `O`, let `ψ` be trivial on the
traces `x + star x`, let `u` be a self-adjoint unit of `A` and `β` skew. The character
`b ↦ ψ(τ b δ⁻¹β)` is trivial on the skew `b` with `u b ∈ O` if and only if `u⁻¹β ∈ O`. -/
theorem forall_ψ_eq_one_iff (hψ : ∀ x, P.ψ (x + star x) = 1) {u : Aˣ}
    (hu : IsSelfAdjoint (u : A)) (β : skewAdjoint A) :
    (∀ b : skewAdjoint A, (u : A) * b ∈ O → P.ψ (P.τ * b * (↑P.δ⁻¹ * β)) = 1) ↔
      (↑u⁻¹ : A) * β ∈ O := by
  have hu' : star (↑u⁻¹ : A) = ↑u⁻¹ := (Units.isSelfAdjoint_coe_inv hu).star_eq
  have hβ : star (β : A) = -β := skewAdjoint.mem_iff.1 β.property
  refine ⟨fun hall ↦ (h.forall_ψ_mul_eq_one_iff _).1 fun r hr ↦ ?_, fun hv b hb ↦ ?_⟩
  · -- Take `b = u⁻¹ δ (r + star r)`; then `r u⁻¹β` is `τ b δ⁻¹β` plus a trace.
    have hb : (↑u⁻¹ : A) * (P.δ * (r + star r)) ∈ skewAdjoint A := by
      rw [skewAdjoint.mem_iff, star_mul', star_mul', hu', P.star_δ, star_add, star_star]
      ring
    have hbO : (u : A) * (↑u⁻¹ * (P.δ * (r + star r))) ∈ O := by
      rw [u.mul_inv_cancel_left]
      exact O.mul_mem h.δ_mem (O.add_mem hr (h.star_mem r hr))
    have hsplit : r * (↑u⁻¹ * β) =
        P.τ * (↑u⁻¹ * (P.δ * (r + star r))) * (↑P.δ⁻¹ * β) +
          (star P.τ * r * (↑u⁻¹ * β) + star (star P.τ * r * (↑u⁻¹ * β))) := by
      simp only [star_mul', star_star, hu', hβ]
      linear_combination (-(r * ↑u⁻¹ * β)) * P.τ_add_star -
        P.τ * ↑u⁻¹ * (r + star r) * β * P.δ.mul_inv
    rw [hsplit, P.ψ.map_add_eq_mul, hall ⟨_, hb⟩ hbO, hψ, one_mul]
  · have hsplit : P.τ * b * (↑P.δ⁻¹ * β) = P.τ * ↑P.δ⁻¹ * (u * b) * (↑u⁻¹ * β) := by
      linear_combination (-(P.τ * b * ↑P.δ⁻¹ * β)) * u.mul_inv
    rw [hsplit]
    exact (h.forall_ψ_mul_eq_one_iff _).2 hv _
      (O.mul_mem (O.mul_mem h.τ_mem h.δ_inv_mem) hb)

/-- The skew elements `b` with `a b` integral form a measurable set. -/
theorem measurableSet_setOf_mul_mem [BorelSpace A] (a : A) :
    MeasurableSet {b : skewAdjoint A | a * b ∈ O} :=
  (h.isOpen.preimage (continuous_const.mul continuous_subtypeVal)).measurableSet

variable [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A]

/-- At a finite place, the integral skew elements have measure one. -/
theorem ν_setOf_mem : P.ν {b | (b : A) ∈ O} = 1 := by
  have hO : MeasurableSet (O : Set A) := h.isOpen.measurableSet
  have hpre : P.skewSplitEquiv ⁻¹' (O : Set A) =
      {b : skewAdjoint A | (b : A) ∈ O} ×ˢ {b : skewAdjoint A | (b : A) ∈ O} :=
    Set.ext fun _ ↦ h.skewSplitEquiv_mem_iff
  have hsq : P.ν {b | (b : A) ∈ O} ^ 2 = 1 := by
    rw [sq, ← Measure.prod_prod, ← hpre,
      P.measurePreserving_skewSplitEquiv.measure_preimage hO.nullMeasurableSet, h.volume_eq_one]
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective (by simpa using hsq)

/-- At a finite place, `u⁻¹O` has volume the inverse modulus of `u`, for a unit `u` of `A`. -/
theorem volume_setOf_mul_mem (u : Aˣ) :
    volume {x : A | (u : A) * x ∈ O} = (distribHaarChar A u : ℝ≥0∞)⁻¹ := by
  have := P.isAddHaarMeasure_volume
  simpa [h.volume_eq_one] using measure_setOf_units_mul_mem volume u (O : Set A)

/-- At a finite place, a unit of `A` that lies in `O` has modulus at most `1`, since `u⁻¹O`
contains `O`. -/
theorem distribHaarChar_le_one {u : Aˣ} (hu : (u : A) ∈ O) : distribHaarChar A u ≤ 1 := by
  have hle : volume (O : Set A) ≤ volume {x : A | (u : A) * x ∈ O} :=
    measure_mono fun x hx ↦ O.mul_mem hu hx
  rw [h.volume_eq_one, h.volume_setOf_mul_mem, ENNReal.one_le_inv] at hle
  exact_mod_cast hle

/-- At a finite place, a unit of `A` that lies in `O` with its inverse has modulus `1`. -/
theorem distribHaarChar_eq_one {u : Aˣ} (hu : (u : A) ∈ O) (hu' : (↑u⁻¹ : A) ∈ O) :
    distribHaarChar A u = 1 := by
  refine le_antisymm (h.distribHaarChar_le_one hu) ?_
  have := h.distribHaarChar_le_one hu'
  rwa [map_inv, inv_le_one₀ distribHaarChar_pos] at this

/-- At a finite place, the skew elements of `u⁻¹O` have measure the inverse square root of the
modulus of `u`, for a self-adjoint unit `u` of `A`. -/
theorem ν_setOf_mul_mem (u : Aˣ) (hu : IsSelfAdjoint (u : A)) :
    P.ν {b | (u : A) * b ∈ O} = (distribHaarChar A u : ℝ≥0∞) ^ (-(1 / 2 : ℝ)) := by
  have hS : MeasurableSet {b : skewAdjoint A | (b : A) ∈ O} :=
    measurable_subtypeVal h.isOpen.measurableSet
  have hmap := congrArg (· {b : skewAdjoint A | (b : A) ∈ O}) (P.map_mul_ν u hu)
  rw [Measure.map_apply hu.measurable_mulSkewAdjoint hS] at hmap
  simpa [h.ν_setOf_mem] using hmap

/-- For a self-adjoint unit `u`, the skew `b` with `u b ∈ O` have positive measure. -/
theorem ν_setOf_mul_mem_ne_zero {u : Aˣ} (hu : IsSelfAdjoint (u : A)) :
    P.ν {b : skewAdjoint A | (u : A) * b ∈ O} ≠ 0 := by
  rw [h.ν_setOf_mul_mem _ hu]
  simp [ENNReal.rpow_eq_zero_iff, distribHaarChar_pos.ne']

/-- For a self-adjoint unit `u`, the skew `b` with `u b ∈ O` have finite measure. -/
theorem ν_setOf_mul_mem_ne_top {u : Aˣ} (hu : IsSelfAdjoint (u : A)) :
    P.ν {b : skewAdjoint A | (u : A) * b ∈ O} ≠ ∞ := by
  rw [h.ν_setOf_mul_mem _ hu]
  simp [ENNReal.rpow_eq_top_iff, distribHaarChar_pos.ne']

/-- For a self-adjoint unit `u`, the measure of the skew elements in `t + uO` is inverse to the
measure of the skew `b` with `u b ∈ O`. -/
theorem ν_setOf_inv_mul_sub_mem {u : Aˣ} (hu : IsSelfAdjoint (u : A))
    (t : skewAdjoint A) :
    P.ν {β : skewAdjoint A | (↑u⁻¹ : A) * ↑(β - t) ∈ O} =
      (P.ν {b : skewAdjoint A | (u : A) * b ∈ O})⁻¹ := by
  -- `t + uO` has the measure of `uO`.
  have htrans : P.ν {β : skewAdjoint A | (↑u⁻¹ : A) * ↑(β - t) ∈ O} =
      P.ν {b : skewAdjoint A | (↑u⁻¹ : A) * b ∈ O} := by
    have := measure_preimage_add_right P.ν (-t) {b : skewAdjoint A | (↑u⁻¹ : A) * b ∈ O}
    simp only [sub_eq_add_neg]
    exact this
  rw [htrans, h.ν_setOf_mul_mem _ (Units.isSelfAdjoint_coe_inv hu),
    h.ν_setOf_mul_mem _ hu, map_inv, ENNReal.coe_inv distribHaarChar_pos.ne', ENNReal.inv_rpow]

end IsFinitePlace

/-! ### The place with given integers -/

section OfIntegers

variable [SecondCountableTopology A] [BorelSpace A] [(volume : Measure A).IsAddHaarMeasure]
  (O : Subring A) (hO : IsOpen (O : Set A)) (hOc : IsCompact (O : Set A))
  (hvol : volume (O : Set A) = 1) (hstar : ∀ a ∈ O, star a ∈ O) (hOv : O.IsValuationPair)
  (τ : A) (hτ : τ + star τ = 1) (δ : Aˣ) (hδ : star (δ : A) = -δ)
  (ν : Measure (skewAdjoint A)) [ν.IsAddHaarMeasure]
  (hν : (ν.prod ν).map (fun p ↦ τ * ↑δ⁻¹ * ↑p.1 + ↑p.2) = volume)
  (ψ : AddChar A Circle) (hψ : ∀ a, (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O)
  (hunit : ∀ᵐ x ∂(volume : Measure A), IsUnit x)
  (hint : ∃ g : A → ℝ, LocallyIntegrable g ∧ ∀ u : Aˣ, (distribHaarChar A u)⁻¹ ≤ ‖g u‖₊ ^ 2)

/-- **The place with given integers.** Let `O` be a compact open subring of `A` of volume one that
is stable under the involution, is a valuation pair in `A` and is self-dual for the additive
character `ψ`. With an element `τ` of trace one, a skew unit `δ`, a Haar measure `ν` on the skew
elements such that `(a, b) ↦ τδ⁻¹a + b` carries `ν × ν` to the volume, and the two conditions of a
place on the units of `A`, these data make `A` a place with Plancherel constant one. -/
noncomputable def ofIntegers : HermitianPlace A where
  τ := τ
  τ_add_star := hτ
  δ := δ
  star_δ := hδ
  ν := ν
  map_prod_ν := hν
  map_mulVec_fin _ _ _ hM := hOv.map_mulVec_eq_inv_distribHaarChar_smul hOc hO volume hM
  ψ := ψ
  continuous_ψ := (AddChar.isLocallyConstant_of_setOf_eq_one_mem_nhds_zero
    (Filter.mem_of_superset (hO.mem_nhds O.zero_mem) fun x hx ↦ by
      simpa using (hψ 1).2 O.one_mem x hx)).continuous
  plancherelConst := 1
  exists_damping_kernel := ⟨(O : Set A).indicator 1,
    (IsClopen.continuous_indicator ⟨O.toAddSubgroup.isClosed_of_isOpen hO, hO⟩ continuous_one),
    (integrable_indicator_iff hO.measurableSet).2 (integrableOn_const (by simp [hvol])),
    fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, by simp,
    (lintegral_enorm_integral_indicator_mul_addChar_star_mul hO.measurableSet hstar hψ volume
      hvol).le⟩
  ae_isUnit := hunit
  exists_locallyIntegrable := hint

local notation "P₀" => ofIntegers O hO hOc hvol hstar hOv τ hτ δ hδ ν hν ψ hψ hunit hint

@[simp] theorem ofIntegers_τ : (P₀).τ = τ := (rfl)
@[simp] theorem ofIntegers_δ : (P₀).δ = δ := (rfl)
@[simp] theorem ofIntegers_ν : (P₀).ν = ν := (rfl)
@[simp] theorem ofIntegers_ψ : (P₀).ψ = ψ := (rfl)
@[simp] theorem ofIntegers_plancherelConst : (P₀).plancherelConst = 1 := (rfl)

/-- The place `TauCeti.HermitianPlace.ofIntegers` with integers `O` is a finite place when `O`
contains a topologically nilpotent unit of `A`, an element of norm `-1`, a skew square root of `-1`,
the element `τ`, the skew unit `δ` and its inverse. -/
theorem isFinitePlace_ofIntegers
    (hϖ : ∃ ϖ : Aˣ, (ϖ : A) ∈ O ∧ IsTopologicallyNilpotent (ϖ : A))
    (hc : ∃ c ∈ O, star c * c = -1) (hi : ∃ i ∈ O, star i = -i ∧ i * i = -1)
    (hτO : τ ∈ O) (hδO : (δ : A) ∈ O) (hδO' : (↑δ⁻¹ : A) ∈ O) : (P₀).IsFinitePlace O where
  isOpen := hO
  isCompact := hOc
  volume_eq_one := hvol
  star_mem := hstar
  isValuationPair := hOv
  exists_isTopologicallyNilpotent := hϖ
  exists_star_mul_self_eq_neg_one := hc
  exists_star_eq_neg_and_mul_self_eq_neg_one := hi
  τ_mem := hτO
  δ_mem := hδO
  δ_inv_mem := hδO'
  forall_ψ_mul_eq_one_iff := hψ
  plancherelConst_eq_one := ofIntegers_plancherelConst ..

end OfIntegers

section Exists

variable [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A]
  [(volume : Measure A).IsAddHaarMeasure]

/-- **A finite place from its integers.** Let `O` be a compact open subring of volume one that is
stable under the involution, is a valuation pair in `A` and is self-dual for the character `ψ`.
Suppose that `O` contains an element `τ` of trace one, a skew unit `δ` and its inverse, a
topologically nilpotent unit of `A`, an element of norm `-1` and a skew square root of `-1`, and
that `A` satisfies the two conditions of a place on its units. Then some place with this character,
this `τ` and this `δ` is a finite place with integers `O`. -/
theorem exists_isFinitePlace {O : Subring A} (hO : IsOpen (O : Set A))
    (hOc : IsCompact (O : Set A)) (hvol : volume (O : Set A) = 1) (hstar : ∀ a ∈ O, star a ∈ O)
    (hOv : O.IsValuationPair) {τ : A} (hτ : τ + star τ = 1) (hτO : τ ∈ O) {δ : Aˣ}
    (hδ : star (δ : A) = -δ) (hδO : (δ : A) ∈ O) (hδO' : (↑δ⁻¹ : A) ∈ O)
    {ψ : AddChar A Circle} (hψ : ∀ a, (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O)
    (hunit : ∀ᵐ x ∂(volume : Measure A), IsUnit x)
    (hint : ∃ g : A → ℝ, LocallyIntegrable g ∧ ∀ u : Aˣ, (distribHaarChar A u)⁻¹ ≤ ‖g u‖₊ ^ 2)
    (hϖ : ∃ ϖ : Aˣ, (ϖ : A) ∈ O ∧ IsTopologicallyNilpotent (ϖ : A))
    (hc : ∃ c ∈ O, star c * c = -1) (hi : ∃ i ∈ O, star i = -i ∧ i * i = -1) :
    ∃ P : HermitianPlace A, P.IsFinitePlace O ∧ P.ψ = ψ ∧ P.τ = τ ∧ P.δ = δ := by
  obtain ⟨ν, _, hν⟩ := exists_isAddHaarMeasure_map_prod_eq_volume hτ hδ
  exact ⟨ofIntegers O hO hOc hvol hstar hOv τ hτ δ hδ ν hν ψ hψ hunit hint,
    isFinitePlace_ofIntegers O hO hOc hvol hstar hOv τ hτ δ hδ ν hν ψ hψ hunit hint hϖ hc hi hτO
      hδO hδO', ofIntegers_ψ .., ofIntegers_τ .., ofIntegers_δ ..⟩

end Exists

end HermitianPlace

end TauCeti
