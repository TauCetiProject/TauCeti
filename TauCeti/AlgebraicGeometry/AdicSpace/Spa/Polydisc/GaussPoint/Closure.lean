/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Eval
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.GaussPoint.Unit
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UnitBall
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Closure of rational points and the unit Gauss point

Let `K` be a complete ultrametric normed field and `D = closedPolydisc n K` the closed unit
polydisc `Spa (K⟨T₁, …, Tₙ⟩, K⟨T₁, …, Tₙ⟩°)` of dimension `n`, with unit Gauss point
`unitGaussPoint n K : closedPolydisc n K` defined in
`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.GaussPoint.Unit`, and `K`-rational locus
`rationalPoints n K : Set (closedPolydisc n K)` defined in
`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Basic`.

For any complete ultrametric normed field `K` (including trivially normed fields), every rational
neighbourhood `R(T/s)` of `unitGaussPoint n K` can be rescaled by a scalar unit dividing a
coefficient attaining `unitGaussValuation n K s` so that `unitGaussValuation n K s = 1` and
`unitGaussValuation n K f ≤ 1` for all `f ∈ T`. Then `s` has a nonzero polynomial reduction
`p = TauCeti.MvPowerSeries.restrictedReduction (weightedSubringEquivUnitClosedBall g)`
in `𝓀[K][T₁, …, Tₙ]`, and every integral tuple `a : Fin n → K°` whose residue `ā` satisfies
`p(ā) ≠ 0` gives a rational point `normClassicalPoint a ∈ R(T/s)`. When the residue field `𝓀[K]`
is infinite, `MvPolynomial.funext` provides such a tuple `ā`, which lifts to `𝒪[K]ⁿ`. Since
rational subsets form a basis of `closedPolydisc n K`, every open neighbourhood of
`unitGaussPoint n K` meets `rationalPoints n K`, so `unitGaussPoint n K` lies in its closure, and
for `n ≥ 1` `rationalPoints n K` is therefore not closed.

Conversely, for any complete ultrametric normed field `K` whose residue field `𝓀[K]` is finite of
cardinality `q` and `n ≥ 1`, the rational open `R({1} / (T₀^q - T₀))` contains `unitGaussPoint n K`
(since the coefficient of `T₀` is `-1`) but no `K`-rational point (since `a₀^q - a₀` has zero
residue and hence norm strictly less than `1`). Thus, for every complete ultrametric normed field
`K` and `n ≥ 1`, `unitGaussPoint n K` lies in the closure of `rationalPoints n K` if and only if
the residue field `𝓀[K]` is infinite.

## Main results

* `normClassicalPoint_mem_rationalSubset_of_eval_restrictedReduction_ne_zero`:
  for any complete ultrametric normed field `K`, normalized basic opens `R(T/g)` around
  `unitGaussPoint n K` contain `normClassicalPoint a` whenever `ā` does not vanish on
  `TauCeti.MvPowerSeries.restrictedReduction (weightedSubringEquivUnitClosedBall g)`.
* `TauCeti.ValuationSpectrum.exists_rationalPoint_mem_rationalSubset_of_unitGaussPoint_mem`:
  over a complete ultrametric normed field with infinite residue field `𝓀[K]`, every rational
  neighbourhood of `unitGaussPoint n K` meets `rationalPoints n K`.
* `TauCeti.ValuationSpectrum.unitGaussPoint_mem_closure_rationalPoints`,
  `TauCeti.ValuationSpectrum.gaussPoint_mem_closure_rationalPoints`, and
  `TauCeti.ValuationSpectrum.not_isClosed_rationalPoints`: over a complete ultrametric normed field
  with infinite residue field `𝓀[K]`, `unitGaussPoint n K` lies in the closure of
  `rationalPoints n K`, and for `n ≥ 1` `rationalPoints n K` is not closed.
* `TauCeti.ValuationSpectrum.unitGaussPoint_notMem_closure_rationalPoints_of_finite`: for any
  complete ultrametric normed field with finite residue field `𝓀[K]` and `n ≥ 1`,
  `unitGaussPoint n K` does not lie in the closure of `rationalPoints n K`.
* `TauCeti.ValuationSpectrum.unitGaussPoint_mem_closure_rationalPoints_iff`: over a complete
  ultrametric normed field, for `n ≥ 1`, `unitGaussPoint n K` lies in the closure of
  `rationalPoints n K` if and only if the residue field `𝓀[K]` is infinite.

## References

* S. Howe and C. Klevdal, *Admissible pairs and p-adic Hodge structures II: the bi-analytic
  Ax–Lindemann theorem*, arXiv:2308.11064v2, proof of Lemma 9.3.5, p. 60.
* B. Bhatt and D. Hansen, *The six functors for Zariski-constructible sheaves in rigid geometry*,
  arXiv:2101.09759v2, Example 2.1, p. 6.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Example 7.57.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber
open scoped NNReal

section Closure

open scoped NormedField

section InfiniteResidueField

open scoped Valued

variable {n : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]

variable [CompleteSpace K]

/-- **Normalized rational-neighbourhood criterion at the unit Gauss point.** Over any complete
ultrametric normed field `K`, if `g ∈ K°⟨T⟩` and every `f ∈ T` has unit Gauss valuation at most
`1`, then `R(T/g)` contains `normClassicalPoint a` whenever the residue tuple `ā` does not
annihilate `TauCeti.MvPowerSeries.restrictedReduction (weightedSubringEquivUnitClosedBall g)`. -/
theorem normClassicalPoint_mem_rationalSubset_of_eval_restrictedReduction_ne_zero
    {T : Finset (weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K))
      isWeightFamily_one_weight)}
    {g : weightedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
      (powerBoundedSubring K)}
    (hT : ∀ f ∈ T, unitGaussValuation n K f ≤ 1)
    {a : Fin n → powerBoundedSubring K}
    (hga : MvPolynomial.eval
      (fun i ↦ IsLocalRing.residue 𝒪[K] (powerBoundedSubringEquivInteger (a i)))
      (TauCeti.MvPowerSeries.restrictedReduction (weightedSubringEquivUnitClosedBall g)) ≠ 0) :
    (normClassicalPoint a).val ∈ rationalSubset (powerBoundedSubring _) T g.val := by
  have ha : ∀ i, IsPowerBounded (a i : K) := fun i ↦ mem_powerBoundedSubring.mp (a i).property
  let x : Fin n → 𝒪[K] := fun i ↦ powerBoundedSubringEquivInteger (a i)
  have hx : (fun i ↦ (x i : K)) = fun i ↦ (a i : K) :=
    funext fun i ↦ coe_powerBoundedSubringEquivInteger (a i)
  have heval : evalAtPowerBoundedHom a g.val =
      _root_.MvPowerSeries.restrictedEval₂ (RingHom.id K) (fun i ↦ (x i : K))
        (fun _ ↦ le_rfl)
        (fun i ↦ isPowerBounded_iff_norm_le_one.mp
          ((coe_powerBoundedSubringEquivInteger (a i)).symm ▸ ha i))
        (weightedSubringEquivUnitClosedBall g :
          _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)) := by
    rw [evalAtPowerBoundedHom_apply, coe_weightedSubringEquivUnitClosedBall]
    exact (evalAtHom_eq_restrictedEval₂ (fun i ↦ (a i : K)) ha
      (fun i ↦ isPowerBounded_iff_norm_le_one.mp (ha i)) g.val).trans (by simp [hx])
  have hle : ‖evalAtPowerBoundedHom a g.val‖ ≤ 1 := by
    rw [heval]
    exact (_root_.MvPowerSeries.norm_restrictedEval₂_le (RingHom.id K) _
      (fun _ ↦ le_rfl) _ _).trans
      (Subring.mem_unitClosedBall.mp (weightedSubringEquivUnitClosedBall g).property)
  have hnot_lt : ¬ ‖evalAtPowerBoundedHom a g.val‖ < 1 := by
    rw [heval]
    intro hlt
    have hzero := (TauCeti.MvPowerSeries.norm_restrictedEval₂_lt_one_iff (RingHom.id K)
      (fun _ ↦ le_rfl) x (weightedSubringEquivUnitClosedBall g)).mp hlt
    have hmap : IsLocalRing.ResidueField.map ((RingHom.id K).integerRestrict fun _ ↦ le_rfl) =
        RingHom.id 𝓀[K] := by
      ext c
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) c
      simp
    rw [hmap] at hzero
    exact hga hzero
  have hg1 : ‖evalAtPowerBoundedHom a g.val‖ = 1 := le_antisymm hle (not_lt.mp hnot_lt)
  rw [normClassicalPoint_mem_rationalSubset_iff]
  refine ⟨fun f hf ↦ ?_, norm_pos_iff.mp (by linarith)⟩
  rw [hg1, evalAtPowerBoundedHom_apply]
  exact isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp
    (evalAtHom_mem_powerBoundedSubring _ ha
      (weightedSubring_powerBoundedSubring_eq (K := K) n ▸
        (unitGaussValuation_le_one_iff_mem_weightedSubring n K).mp (hT f hf))))

open scoped Classical in
/-- **Every rational neighbourhood of the unit Gauss point meets `rationalPoints n K`**, over a
complete ultrametric normed field `K` whose residue field `𝓀[K]` is infinite. Rescaling by a
coefficient attaining `unitGaussValuation n K s` reduces to `unitGaussValuation n K (s * u) = 1` and
`unitGaussValuation n K f ≤ 1` for all `f ∈ T.image (· * u)`, and `MvPolynomial.funext` over the
infinite residue field `𝓀[K]` produces a non-root of
`TauCeti.MvPowerSeries.restrictedReduction (weightedSubringEquivUnitClosedBall ⟨s * u, _⟩)`. -/
theorem exists_rationalPoint_mem_rationalSubset_of_unitGaussPoint_mem
    [Infinite 𝓀[K]]
    (T : Finset (weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K))
      isWeightFamily_one_weight))
    (s : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight)
    (hs : unitGaussPoint n K ∈ Subtype.val ⁻¹' rationalSubset (powerBoundedSubring _) T s) :
    ∃ p ∈ rationalPoints n K,
      p ∈ Subtype.val ⁻¹' rationalSubset (powerBoundedSubring _) T s := by
  rw [Set.mem_preimage, mem_rationalSubset_iff] at hs
  obtain ⟨-, hT, hs0⟩ := hs
  have hs_ne : s ≠ 0 := fun h0 ↦ hs0 ((unitGaussPoint_vle_zero_iff n s).mpr h0)
  obtain ⟨c, hg_val, hdiv⟩ := exists_units_unitGaussValuation_mul_weightedC_eq_one hs_ne
  set u := weightedC (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight (c : K)
  have hu_unit : IsUnit u := c.isUnit.map _
  have hT_val : ∀ f ∈ T.image (· * u), unitGaussValuation n K f ≤ 1 := by
    intro f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
    rw [hdiv t]
    exact div_le_one_of_le₀ ((unitGaussPoint_vle_iff n t s).mp (hT t ht)) zero_le
  have hg_mem : s * u ∈ weightedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
      (powerBoundedSubring K) :=
    (unitGaussValuation_le_one_iff_mem_weightedSubring n K).mp hg_val.le
  have hred_ne : TauCeti.MvPowerSeries.restrictedReduction
      (weightedSubringEquivUnitClosedBall ⟨s * u, hg_mem⟩) ≠ 0 := by
    rw [TauCeti.MvPowerSeries.restrictedReduction_ne_zero_iff,
      coe_weightedSubringEquivUnitClosedBall, ← coe_unitGaussValuation_eq_norm]
    exact congrArg NNReal.toReal hg_val
  have hex : ∃ ā : Fin n → 𝓀[K],
      MvPolynomial.eval ā (TauCeti.MvPowerSeries.restrictedReduction
        (weightedSubringEquivUnitClosedBall ⟨s * u, hg_mem⟩)) ≠ 0 := by
    by_contra! hall
    exact hred_ne (MvPolynomial.funext fun ā ↦ by simpa using hall ā)
  obtain ⟨ā, hā⟩ := hex
  choose b hb using fun i ↦ IsLocalRing.residue_surjective (ā i)
  let a : Fin n → powerBoundedSubring K := fun i ↦ powerBoundedSubringEquivInteger.symm (b i)
  have hmem := normClassicalPoint_mem_rationalSubset_of_eval_restrictedReduction_ne_zero
    (g := ⟨s * u, hg_mem⟩) hT_val (a := a) (by simpa [a, hb] using hā)
  have hrat : rationalSubset (powerBoundedSubring _) (T.image (· * u)) (s * u) =
      rationalSubset (powerBoundedSubring _) T s := by
    convert rationalSubset_image_mul_right (powerBoundedSubring _) T s u hu_unit
  rw [hrat] at hmem
  exact ⟨normClassicalPoint a,
    range_normClassicalPoint_eq_rationalPoints (K := K) ▸ Set.mem_range_self a, hmem⟩

/-- **Gauss-point closure.** Over a complete ultrametric normed field `K` whose residue field `𝓀[K]`
is infinite, the unit Gauss point of `closedPolydisc n K` lies in the closure of
`rationalPoints n K`. -/
theorem unitGaussPoint_mem_closure_rationalPoints [Infinite 𝓀[K]] :
    unitGaussPoint n K ∈ closure (rationalPoints n K) := by
  have : IsHuberRing K := IsHuberRing.of_normedField K
  have : IsHuberRing (weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K))
      isWeightFamily_one_weight) :=
    isHuberRing_weightedRestrictedSubring
  let e := Homeomorph.setCongr (closedPolydisc_def n K)
  have hbasis := e.isInducing.isTopologicalBasis
    (isTopologicalBasis_spaRationalFamily (powerBoundedSubring
      (weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight)))
  rw [hbasis.mem_closure_iff]
  rintro _ ⟨V, hV, rfl⟩ hηV
  obtain ⟨T, s, -, rfl⟩ := mem_spaRationalFamily_iff.mp hV
  obtain ⟨p, hp_cl, hpV⟩ :=
    exists_rationalPoint_mem_rationalSubset_of_unitGaussPoint_mem T s
      (by simpa only [Set.mem_preimage, e, Homeomorph.setCongr_apply] using hηV)
  exact ⟨p, by simpa only [Set.mem_preimage, e, Homeomorph.setCongr_apply] using hpV, hp_cl⟩

/-- **In positive dimension with infinite residue field `𝓀[K]`, `rationalPoints n K` is not a
closed subset of `closedPolydisc n K`**: its closure contains the non-rational unit Gauss point. -/
theorem not_isClosed_rationalPoints [Infinite 𝓀[K]] [NeZero n] :
    ¬ IsClosed (rationalPoints n K) := fun hclosed ↦
  unitGaussPoint_notMem_rationalPoints
    (closure_minimal Set.Subset.rfl hclosed unitGaussPoint_mem_closure_rationalPoints)

end InfiniteResidueField

section FiniteResidueField

open scoped Valued

variable {n : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- **Failure of Gauss-point closure over finite residue fields.** Over any complete ultrametric
normed field `K` whose residue field `𝓀[K]` is finite of cardinality `q` and `n ≥ 1`, the rational
open `R({1} / (T₀^q - T₀))` is a neighbourhood of `unitGaussPoint n K` disjoint from
`rationalPoints n K`, because `a₀^q - a₀` reduces to `0` in the residue field and therefore has
norm strictly less than `1`. -/
theorem unitGaussPoint_notMem_closure_rationalPoints_of_finite
    [Finite 𝓀[K]] [NeZero n] :
    unitGaussPoint n K ∉ closure (rationalPoints n K) := by
  let : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  set q : ℕ := Fintype.card 𝓀[K]
  set T₀ : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight :=
    weightedX _ isWeightFamily_one_weight 0
  set s := T₀ ^ q - T₀
  set U : Set (closedPolydisc n K) :=
    Subtype.val ⁻¹' rationalSubset (powerBoundedSubring _) {1} s
  have hUopen : IsOpen U := isOpen_val_preimage_rationalSubset_closedPolydisc {1} s
  have hs_norm_ge : 1 ≤ ‖restrictedMvPowerSeriesGaussEquiv s‖ :=
    one_le_norm_weightedX_pow_sub_weightedX 0 Fintype.one_lt_card
  have hηU : unitGaussPoint n K ∈ U := by
    rw [Set.mem_preimage, mem_rationalSubset_iff, ← closedPolydisc_def]
    refine ⟨(unitGaussPoint n K).property, ?_, ?_⟩
    · intro f hf
      rw [Finset.mem_singleton.mp hf, unitGaussPoint_vle_iff_norm, map_one, norm_one]
      exact hs_norm_ge
    · rw [unitGaussPoint_vle_zero_iff]
      intro hs0
      have : (1 : ℝ) ≤ 0 := by simpa [hs0] using hs_norm_ge
      linarith
  intro hcl
  obtain ⟨p, hpU, hp_cl⟩ := mem_closure_iff.mp hcl U hUopen hηU
  rw [← range_normClassicalPoint_eq_rationalPoints, Set.mem_range] at hp_cl
  obtain ⟨a, rfl⟩ := hp_cl
  rw [Set.mem_preimage, normClassicalPoint_mem_rationalSubset_iff] at hpU
  have h1le := hpU.1 1 (Finset.mem_singleton_self 1)
  rw [map_one, norm_one] at h1le
  -- Every `a₀ ∈ 𝒪[K]` satisfies `a₀^q - a₀ ∈ 𝓂[K]`, so `‖a₀^q - a₀‖ < 1`.
  have heval_s : evalAtPowerBoundedHom a s = (a 0 : K) ^ q - (a 0 : K) := by
    simp [s, T₀]
  let b : 𝒪[K] := powerBoundedSubringEquivInteger (a 0)
  have hres : IsLocalRing.residue 𝒪[K] (b ^ q - b) = 0 := by
    rw [map_sub, map_pow, FiniteField.pow_card, sub_self]
  have hlt : ‖evalAtPowerBoundedHom a s‖ < 1 := by
    simpa only [heval_s, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, b,
      coe_powerBoundedSubringEquivInteger] using
      Valued.integer.residue_eq_zero_iff_norm_lt_one.mp hres
  exact hlt.not_ge h1le

end FiniteResidueField

section EquivalenceAndHeadline

open scoped Valued

/-- **Characterization of Gauss-point closure in positive dimension.** Over a complete ultrametric
normed field `K` and for `n ≥ 1`, the unit Gauss point of `closedPolydisc n K` lies in the closure
of `rationalPoints n K` if and only if the residue field `𝓀[K]` is infinite. -/
theorem unitGaussPoint_mem_closure_rationalPoints_iff {n : ℕ} [NeZero n]
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    unitGaussPoint n K ∈ closure (rationalPoints n K) ↔ Infinite 𝓀[K] :=
  ⟨fun h ↦ not_finite_iff_infinite.mp fun _ ↦
      unitGaussPoint_notMem_closure_rationalPoints_of_finite h,
    fun _ ↦ unitGaussPoint_mem_closure_rationalPoints⟩

/-- **Gauss-point closure.** Over a complete ultrametric normed field `K` whose residue field `𝓀[K]`
is infinite, the unit Gauss point exists on the closed unit polydisc of every dimension `n` and
lies in the closure of `rationalPoints n K`. -/
theorem gaussPoint_mem_closure_rationalPoints
    (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Infinite 𝓀[K]] (n : ℕ) :
    ∃ η : closedPolydisc n K,
      IsUnitGaussPoint K n η ∧ η ∈ closure (rationalPoints n K) :=
  ⟨unitGaussPoint n K, isUnitGaussPoint_unitGaussPoint n K,
    unitGaussPoint_mem_closure_rationalPoints⟩

end EquivalenceAndHeadline

end Closure

end TauCeti.ValuationSpectrum
