/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.GaussPoint.Unit
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization

import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PowerBounded
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The specialization map of the closed polydisc

Let `D = Spa (A⟨T₁, …, Tₖ⟩, A⟨T₁, …, Tₖ⟩°)` be the closed unit polydisc over a complete
nonarchimedean ring `A`, and `sp : D → Spec (A⟨T⟩° / A⟨T⟩°°)` its specialization map to the
spectrum of the canonical reduction (`TauCeti.ValuationSpectrum.canonicalSpecialization`). This
file computes `sp` at the two kinds of points that test it, and its fibre over the generic
point.

* A classical point `x_a` at a tuple `a ∈ (A°)ᵏ` is the pullback of a point `x` of `Spa (A, A°)`
  along evaluation at `a`, so by naturality `sp(x_a)` is the contraction of `sp(x)` along the
  reduction of evaluation at `a`, which is surjective since evaluation fixes the constants. Over a
  complete ultrametric normed field `K` the canonical reduction of `K` is its residue field, so
  every rational point specializes to a closed point of `Spec (K⟨T⟩° / K⟨T⟩°°)`.
* The unit Gauss point `η` compares series by their Gauss norms, and a power-bounded series is
  topologically nilpotent exactly when its Gauss norm is less than `1`. Hence `sp(η)` is the zero
  ideal of the reduction: over a nontrivially normed ultrametric field the Gauss point specializes
  to the generic point of `Spec (K⟨T⟩° / K⟨T⟩°°)`, which is in particular a domain.
* Conversely, `η` is the only point specializing to the zero ideal. At such a point `x`, a series
  of Gauss norm `1` is power-bounded but not topologically nilpotent, so it has value `1`. Every
  nonzero series is a constant multiple of one of Gauss norm `1`, and a constant `c` with
  `‖c‖ < 1` is topologically nilpotent, so `x` compares series as their Gauss norms do.

These computations are the basic examples for the specialization theory of affinoid spaces, in
which the Shilov points of an affinoid are the rank-one points specializing to the generic points
of the irreducible components of the canonical reduction.

## Main results

* `TauCeti.ValuationSpectrum.canonicalSpecialization_classicalPoint`: naturality of the
  specialization map along evaluation at `a`.
* `TauCeti.ValuationSpectrum.isMaximal_canonicalSpecialization_classicalPoint`: a classical point
  over a point with closed specialization has closed specialization.
* `TauCeti.ValuationSpectrum.isMaximal_canonicalSpecialization_normClassicalPoint`: over a complete
  ultrametric normed field, rational points specialize to closed points.
* `TauCeti.ValuationSpectrum.canonicalSpecialization_unitGaussPoint_asIdeal`: the unit Gauss point
  specializes to the zero ideal of the reduction.
* `TauCeti.ValuationSpectrum.isGenericPoint_canonicalSpecialization_unitGaussPoint`: the unit Gauss
  point specializes to the generic point of the spectrum of the reduction.
* `TauCeti.ValuationSpectrum.canonicalSpecialization_asIdeal_eq_bot_iff`: the unit Gauss point is
  the only point specializing to the zero ideal of the reduction.

## References

* B. Bhatt and D. Hansen, *The six functors for Zariski-constructible sheaves in rigid geometry*,
  arXiv:2101.09759v2, Proposition 2.2 and its proof, pp. 6–7.
* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §§6.3.1 and 7.1.5.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber
open scoped NormedField Valued

section ClassicalPoint

variable {k : ℕ} {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T3Space A]

/-- **Naturality of specialization at classical points.** The specialization of the classical
point at `a` is the contraction of the specialization of `x` along the reduction of evaluation at
`a`. -/
theorem canonicalSpecialization_classicalPoint (x : spa (powerBoundedSubring A)) (a : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i)) :
    canonicalSpecialization
        (Homeomorph.setCongr (closedPolydisc_def k A) (classicalPoint x a ha)) =
      PrimeSpectrum.comap (CanonicalReduction.map (evalAtHom a ha) (continuous_evalAtHom a ha)
        fun _ hf ↦ evalAtHom_mem_powerBoundedSubring a ha hf) (canonicalSpecialization x) := by
  have h : Homeomorph.setCongr (closedPolydisc_def k A) (classicalPoint x a ha) =
      spaComap (evalAtHom a ha) (continuous_evalAtHom a ha) _ _
        (fun _ hf ↦ evalAtHom_mem_powerBoundedSubring a ha hf) x :=
    Subtype.ext (by simp only [Homeomorph.setCongr_apply, spaComap_val, classicalPoint_val])
  rw [h, canonicalSpecialization_spaComap]

/-- The reduction of evaluation at `a` is surjective, since evaluation fixes the power-bounded
constants. -/
theorem canonicalReductionMap_evalAtHom_surjective (a : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i)) :
    Function.Surjective (CanonicalReduction.map (evalAtHom a ha) (continuous_evalAtHom a ha)
      fun _ hf ↦ evalAtHom_mem_powerBoundedSubring a ha hf) := by
  intro y
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hc : IsPowerBounded
      (weightedC (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight c) :=
    isPowerBounded_weightedC _ (mem_powerBoundedSubring.mp c.property)
  refine ⟨Ideal.Quotient.mk _ ⟨_, mem_powerBoundedSubring.mpr hc⟩, ?_⟩
  rw [CanonicalReduction.map_mk]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (evalAtHom_weightedC a ha c))

/-- **Classical points over a point with closed specialization have closed specialization.** -/
theorem isMaximal_canonicalSpecialization_classicalPoint {x : spa (powerBoundedSubring A)}
    (hx : (canonicalSpecialization x).asIdeal.IsMaximal) (a : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i)) :
    (canonicalSpecialization (Homeomorph.setCongr (closedPolydisc_def k A)
      (classicalPoint x a ha))).asIdeal.IsMaximal := by
  rw [canonicalSpecialization_classicalPoint, PrimeSpectrum.comap_asIdeal]
  exact Ideal.comap_isMaximal_of_surjective _ (canonicalReductionMap_evalAtHom_surjective a ha)

end ClassicalPoint

section NormedField

variable {k : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- **Rational points of the closed polydisc specialize to closed points** of the spectrum of the
canonical reduction, over a complete ultrametric normed field. -/
theorem isMaximal_canonicalSpecialization_normClassicalPoint
    (a : Fin k → powerBoundedSubring K) :
    (canonicalSpecialization
      (Homeomorph.setCongr (closedPolydisc_def k K) (normClassicalPoint a))).asIdeal.IsMaximal := by
  rw [normClassicalPoint_def]
  refine isMaximal_canonicalSpecialization_classicalPoint ?_ _ _
  -- The canonical reduction of `K` is its residue field, in which every prime is maximal.
  let := (canonicalReductionRingEquivResidueField.toMulEquiv.isField
    (Field.toIsField 𝓀[K])).toField
  exact Ideal.isMaximal_of_isPrime _

end NormedField

section GaussPoint

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- **The unit Gauss point specializes to the zero ideal** of the canonical reduction of the
closed polydisc: a power-bounded series of Gauss norm less than `1` is topologically nilpotent. -/
theorem canonicalSpecialization_unitGaussPoint_asIdeal :
    (canonicalSpecialization
      (Homeomorph.setCongr (closedPolydisc_def n K) (unitGaussPoint n K))).asIdeal = ⊥ := by
  refine Ideal.ext fun f ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  rw [mk_mem_canonicalSpecialization_asIdeal_iff, Homeomorph.setCongr_apply, Ideal.mem_bot,
    Ideal.Quotient.eq_zero_iff_mem, mem_topologicallyNilpotentIdeal,
    isTopologicallyNilpotent_iff_unitGaussValuation_lt_one, unitGaussPoint_valuation_lt_one_iff]

/-- The canonical reduction of the closed polydisc over a nontrivially normed ultrametric field is
a domain, since its zero ideal is the specialization of the unit Gauss point. -/
instance isDomain_canonicalReduction_weightedRestrictedSubring :
    IsDomain (CanonicalReduction
      (weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight)) := by
  have := (canonicalSpecialization
    (Homeomorph.setCongr (closedPolydisc_def n K) (unitGaussPoint n K))).isPrime
  rw [canonicalSpecialization_unitGaussPoint_asIdeal] at this
  exact IsDomain.of_bot_isPrime _

/-- **The unit Gauss point specializes to the generic point** of the spectrum of the canonical
reduction of the closed polydisc. -/
theorem isGenericPoint_canonicalSpecialization_unitGaussPoint :
    IsGenericPoint (canonicalSpecialization
      (Homeomorph.setCongr (closedPolydisc_def n K) (unitGaussPoint n K))) Set.univ := by
  rw [IsGenericPoint, PrimeSpectrum.closure_singleton,
    canonicalSpecialization_unitGaussPoint_asIdeal, Submodule.bot_coe,
    PrimeSpectrum.zeroLocus_singleton_zero]

/-- At a point of the closed polydisc over which the specialization map takes the value `(0)`, a
series of unit Gauss valuation at most `1` has value strictly below `1` exactly when its unit Gauss
valuation is strictly below `1`. -/
private theorem valuation_lt_one_iff_of_canonicalSpecialization_asIdeal_eq_bot
    {x : closedPolydisc n K}
    (hx : (canonicalSpecialization (Homeomorph.setCongr (closedPolydisc_def n K) x)).asIdeal = ⊥)
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight}
    (hf : unitGaussValuation n K f ≤ 1) :
    x.val.valuation f < 1 ↔ unitGaussValuation n K f < 1 := by
  have hf' : f ∈ powerBoundedSubring (weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K))
      isWeightFamily_one_weight) :=
    weightedSubring_powerBoundedSubring_eq (K := K) n ▸
      (unitGaussValuation_le_one_iff_mem_weightedSubring n K).mp hf
  have h := mk_mem_canonicalSpecialization_asIdeal_iff
    (Homeomorph.setCongr (closedPolydisc_def n K) x) ⟨f, hf'⟩
  rw [hx, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, mem_topologicallyNilpotentIdeal,
    isTopologicallyNilpotent_iff_unitGaussValuation_lt_one, Homeomorph.setCongr_apply] at h
  exact h.symm

/-- At a point of the closed polydisc over which the specialization map takes the value `(0)`, a
series has value at most `1` exactly when its unit Gauss valuation is at most `1`. -/
private theorem valuation_le_one_iff_of_canonicalSpecialization_asIdeal_eq_bot
    {x : closedPolydisc n K}
    (hx : (canonicalSpecialization (Homeomorph.setCongr (closedPolydisc_def n K) x)).asIdeal = ⊥)
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    x.val.valuation f ≤ 1 ↔ unitGaussValuation n K f ≤ 1 := by
  have hspa : x.val ∈ spa (powerBoundedSubring (weightedRestrictedSubring
      (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight)) :=
    closedPolydisc_def n K ▸ x.property
  refine ⟨fun hle ↦ ?_, fun hle ↦ valuation_le_one_of_mem_spa hspa <|
    weightedSubring_powerBoundedSubring_eq (K := K) n ▸
      (unitGaussValuation_le_one_iff_mem_weightedSubring n K).mp hle⟩
  by_contra! hlt
  -- Rescale `f` by a constant `c` to unit Gauss valuation `1`. The constant `c` then has unit
  -- Gauss valuation `1 / ‖f‖ < 1`, so it is topologically nilpotent and `x(c) < 1`, while
  -- `x(f c) = 1`; this forces `x(f) > 1`.
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hlt
  obtain ⟨c, hfc, hdiv⟩ := exists_units_unitGaussValuation_mul_weightedC_eq_one hf0
  have hc : unitGaussValuation n K
      (weightedC (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight (c : K)) < 1 := by
    have h1 := hdiv 1
    rw [one_mul, map_one, one_div] at h1
    exact h1 ▸ inv_lt_one_of_one_lt₀ hlt
  have hxc : x.val.valuation
      (weightedC (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight (c : K)) < 1 :=
    ((isContinuous_def _).mp ((mem_closedPolydisc_iff n K _).mp x.property).1
      ).lt_one_of_isTopologicallyNilpotent
        (isTopologicallyNilpotent_iff_unitGaussValuation_lt_one.mpr hc)
  have hxfc : ¬ x.val.valuation
      (f * weightedC (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight (c : K)) < 1 := by
    rw [valuation_lt_one_iff_of_canonicalSpecialization_asIdeal_eq_bot hx hfc.le, hfc]
    exact lt_irrefl 1
  exact hxfc (map_mul x.val.valuation _ _ ▸ (mul_le_of_le_one_left' hle).trans_lt hxc)

/-- At a point of the closed polydisc over which the specialization map takes the value `(0)`,
every series of unit Gauss valuation `1` has value `1`. -/
private theorem valuation_eq_one_of_canonicalSpecialization_asIdeal_eq_bot
    {x : closedPolydisc n K}
    (hx : (canonicalSpecialization (Homeomorph.setCongr (closedPolydisc_def n K) x)).asIdeal = ⊥)
    {f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight}
    (hf : unitGaussValuation n K f = 1) :
    x.val.valuation f = 1 :=
  le_antisymm ((valuation_le_one_iff_of_canonicalSpecialization_asIdeal_eq_bot hx f).mpr hf.le)
    (not_lt.mp fun h ↦
      ((valuation_lt_one_iff_of_canonicalSpecialization_asIdeal_eq_bot hx hf.le).mp h).ne hf)

/-- **The unit Gauss point is the only point specializing to the generic point** of the spectrum
of the canonical reduction of the closed polydisc: the fibre of the specialization map over the
zero ideal is the unit Gauss point. -/
theorem canonicalSpecialization_asIdeal_eq_bot_iff {x : closedPolydisc n K} :
    (canonicalSpecialization (Homeomorph.setCongr (closedPolydisc_def n K) x)).asIdeal = ⊥ ↔
      x = unitGaussPoint n K := by
  refine ⟨fun hx ↦ Subtype.ext <| ext' fun f g ↦ ?_,
    fun h ↦ h ▸ canonicalSpecialization_unitGaussPoint_asIdeal⟩
  rw [unitGaussPoint_vle_iff, ← valuation_le_iff]
  rcases eq_or_ne g 0 with rfl | hg
  · -- A nonzero series rescales to one of unit Gauss valuation `1`, which has value `1`.
    rw [map_zero, map_zero, nonpos_iff_eq_zero, nonpos_iff_eq_zero,
      unitGaussValuation_eq_zero_iff]
    refine ⟨fun h ↦ by_contra fun hf ↦ ?_, fun h ↦ h ▸ map_zero _⟩
    obtain ⟨c, hfc, -⟩ := exists_units_unitGaussValuation_mul_weightedC_eq_one hf
    have := valuation_eq_one_of_canonicalSpecialization_asIdeal_eq_bot hx hfc
    rw [map_mul, h, zero_mul] at this
    exact zero_ne_one this
  · -- Rescale `g` by a constant `c` to unit Gauss valuation `1`; then `x(g c) = 1` and
    -- `x(f) ≤ x(g)` reads `x(f c) ≤ 1`.
    obtain ⟨c, hgc, hdiv⟩ := exists_units_unitGaussValuation_mul_weightedC_eq_one hg
    set u := weightedC (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight (c : K)
    have hu : x.val.valuation u ≠ 0 :=
      ((c.isUnit.map (weightedC (fun _ : Fin n ↦ ({1} : Set K))
        isWeightFamily_one_weight)).map x.val.valuation).ne_zero
    have hg0 : 0 < unitGaussValuation n K g :=
      pos_iff_ne_zero.mpr ((unitGaussValuation_eq_zero_iff n K).not.mpr hg)
    rw [← mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr hu), ← map_mul, ← map_mul,
      valuation_eq_one_of_canonicalSpecialization_asIdeal_eq_bot hx hgc,
      valuation_le_one_iff_of_canonicalSpecialization_asIdeal_eq_bot hx, hdiv,
      div_le_one₀ hg0]

end GaussPoint

end TauCeti.ValuationSpectrum
