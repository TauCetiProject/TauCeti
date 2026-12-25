/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Scatter
public import TauCeti.MeasureTheory.Integral.FinMarginal
import TauCeti.Dynamics.HardSphere.Configurations.CollisionNull
import TauCeti.Dynamics.HardSphere.PositionSpace.Measure

/-!
# Marginals of hard-sphere densities

Let `W` be a density of `N` hard spheres of diameter `ε` which vanishes off the closed hard-core set
`HardSphere.hardCoreSet ε N`. Its marginal of order `s ≤ N` (`TauCeti.finMarginal`) then vanishes
off the closed hard-core set of `s` particles, because particles that overlap still overlap after
further particles are added.

The marginals also inherit the specular boundary condition `W(X, V) = W(X, σ_M V)`, where `σ_M` is
the contact scattering `TauCeti.HardSphere.contactScatter`. Fix `s` particles. The states of the
added particles for which one of them is at contact with another particle form a null set. Off this
set the contacts of all `N` particles are those of the `s` given ones, so that the contact
scattering of the full configuration moves only the first `s` velocities, and the boundary condition
passes under the integral.

## Main results

* `TauCeti.HardSphere.contactScatter_append`: added particles without contacts do not change the
  contact scattering.
* `TauCeti.HardSphere.ae_contactPairs_append`: almost every choice of added particles adds no
  contact.
* `TauCeti.HardSphere.finMarginal_eq_zero_of_notMem_hardCoreSet`: the marginals vanish off the
  closed hard-core set.
* `TauCeti.HardSphere.finMarginal_contactScatter` and
  `TauCeti.HardSphere.finMarginal_contactScatter_of_hardCoreSet`: **specular inheritance**.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.2, (4.2.2) and the statement after (4.2.3).
-/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {N s m : ℕ} {ε : ℝ}

section Metric

variable {X V : Type*} [PseudoMetricSpace X]

/-- The marginals of a density that vanishes off the closed hard-core set vanish off the closed
hard-core set. -/
theorem finMarginal_eq_zero_of_notMem_hardCoreSet [MeasurableSpace X] [MeasurableSpace V]
    {μ : Measure (X × V)} {W : (Fin N → X × V) → ℝ≥0∞} (hW : ∀ Z ∉ hardCoreSet ε N, W Z = 0)
    (hs : s ≤ N) {Z : Fin s → X × V} (hZ : Z ∉ hardCoreSet ε s) : finMarginal μ hs W Z = 0 := by
  refine finMarginal_eq_zero fun Z' h ↦ hW Z' fun hZ' ↦ hZ ?_
  rw [← h]
  exact comp_mem_hardCoreSet hZ' (Fin.castLEEmb hs)

/-- Two given particles are at contact in a larger configuration exactly when they are at contact
among the given ones. -/
theorem mk_castAdd_mem_contactPairs_append {Z : Fin s → X × V} {Z' : Fin m → X × V} {i j : Fin s} :
    s(Fin.castAdd m i, Fin.castAdd m j) ∈ contactPairs ε (Fin.append Z Z') ↔
      s(i, j) ∈ contactPairs ε Z := by
  simp

/-- When no added particle is at contact with another particle, the contact pairs are those of the
given particles. -/
theorem contactPairs_append {Z : Fin s → X × V} {Z' : Fin m → X × V}
    (h : ∀ i k, dist (Z i).1 (Z' k).1 ≠ ε) (h' : ∀ k l, k ≠ l → dist (Z' k).1 (Z' l).1 ≠ ε) :
    contactPairs ε (Fin.append Z Z') = Sym2.map (Fin.castAdd m) '' contactPairs ε Z := by
  ext p
  induction p using Sym2.ind with
  | mk a b =>
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) a <;>
      refine Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) b
    · rw [mk_castAdd_mem_contactPairs_append, ← Sym2.map_mk,
        (Sym2.map.injective (Fin.castAdd_injective s m)).mem_set_image]
    · refine iff_of_false (by simpa using fun _ ↦ h i l) ?_
      rintro ⟨q, -, hq⟩
      have := hq ▸ Sym2.mem_mk_right (Fin.castAdd m i) (Fin.natAdd s l)
      obtain ⟨j, -, hj⟩ := Sym2.mem_map.1 this
      exact absurd (congrArg Fin.val hj) (by simp; omega)
    · refine iff_of_false (by simpa [dist_comm] using fun _ ↦ h j k) ?_
      rintro ⟨q, -, hq⟩
      have := hq ▸ Sym2.mem_mk_left (Fin.natAdd s k) (Fin.castAdd m j)
      obtain ⟨i, -, hi⟩ := Sym2.mem_map.1 this
      exact absurd (congrArg Fin.val hi) (by simp; omega)
    · refine iff_of_false (by simpa using fun hkl ↦ h' k l hkl) ?_
      rintro ⟨q, -, hq⟩
      have := hq ▸ Sym2.mem_mk_left (Fin.natAdd s k) (Fin.natAdd s l)
      obtain ⟨i, -, hi⟩ := Sym2.mem_map.1 this
      exact absurd (congrArg Fin.val hi) (by simp; omega)

/-- If the contact pairs are those of the given particles, then they form a matching exactly when
those of the given particles do. -/
theorem isContactMatching_append_iff {Z : Fin s → X × V} {Z' : Fin m → X × V}
    (h : contactPairs ε (Fin.append Z Z') = Sym2.map (Fin.castAdd m) '' contactPairs ε Z) :
    IsContactMatching ε (Fin.append Z Z') ↔ IsContactMatching ε Z := by
  have hinj := Fin.castAdd_injective s m
  rw [isContactMatching_iff, isContactMatching_iff, h,
    (Sym2.map.injective hinj).injOn.pairwise_image]
  refine ⟨fun H p hp q hq hpq i hi hi' ↦ ?_, fun H p hp q hq hpq a ha ha' ↦ ?_⟩
  · exact H hp hq hpq _ (Sym2.mem_map.2 ⟨i, hi, rfl⟩) (Sym2.mem_map.2 ⟨i, hi', rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨j, hj, hij⟩ := Sym2.mem_map.1 ha'
    exact H hp hq hpq i hi (hinj hij ▸ hj)

end Metric

section Scatter

variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X] [BorelSpace X]
  [FlatPositionSpace d X]

/-- **Added particles without contacts do not change the contact scattering**: if the contact pairs
are those of the given particles, it scatters these as before and keeps the added ones. -/
theorem contactScatter_append {Z : Fin s → X × EuclideanSpace ℝ (Fin d)}
    {Z' : Fin m → X × EuclideanSpace ℝ (Fin d)}
    (h : contactPairs ε (Fin.append Z Z') = Sym2.map (Fin.castAdd m) '' contactPairs ε Z) :
    contactScatter d ε (Fin.append Z Z') = Fin.append (contactScatter d ε Z) Z' := by
  by_cases hM : IsContactMatching ε Z
  · have hM' := (isContactMatching_append_iff h).2 hM
    have hp (i : Fin s) : contactPartner ε (Fin.append Z Z') (Fin.castAdd m i) =
        Fin.castAdd m (contactPartner ε Z i) := by
      by_cases hi : ∃ j, s(i, j) ∈ contactPairs ε Z
      · exact contactPartner_eq_of_mem hM' (mk_castAdd_mem_contactPairs_append.2
          (mk_contactPartner_mem_contactPairs hi))
      · rw [contactPartner_of_not_exists hi, contactPartner_of_not_exists]
        rintro ⟨a, ha⟩
        rw [h] at ha
        obtain ⟨q, hq, hqa⟩ := ha
        induction q using Sym2.ind with
        | mk k l =>
          have hinj := Fin.castAdd_injective s m
          rw [Sym2.map_mk, Sym2.eq_iff] at hqa
          rcases hqa with ⟨hk, -⟩ | ⟨-, hl⟩
          · exact hi ⟨l, hinj hk ▸ hq⟩
          · exact hi ⟨k, Sym2.eq_swap ▸ hinj hl ▸ hq⟩
    have hq (k : Fin m) : contactPartner ε (Fin.append Z Z') (Fin.natAdd s k) =
        Fin.natAdd s k := by
      refine contactPartner_of_not_exists ?_
      rintro ⟨a, ha⟩
      rw [h] at ha
      obtain ⟨q, -, hqa⟩ := ha
      obtain ⟨i, -, hi⟩ := Sym2.mem_map.1 (hqa ▸ Sym2.mem_mk_left (Fin.natAdd s k) a)
      exact absurd (congrArg Fin.val hi) (by simp; omega)
    funext a
    rw [contactScatter_of_isContactMatching hM', contactScatter_of_isContactMatching hM]
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) a
    · simp [contactVelocity_def, matchingVelocityScatter_apply, partnerNormal_def, hp]
    · simp [contactVelocity_def, matchingVelocityScatter_apply_of_fixed _ _ _ (hq k)]
  · rw [contactScatter_of_not_isContactMatching hM,
      contactScatter_of_not_isContactMatching fun h' ↦ hM ((isContactMatching_append_iff h).1 h')]

/-- **Almost every choice of added particles adds no contact**, for a diameter `ε ≠ 0` below
the injectivity radius. -/
theorem ae_contactPairs_append (hε : ε ≠ 0) (hρ : ENNReal.ofReal ε < radius d X)
    (Z : Fin s → X × EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∀ᵐ Z' : Fin m → X × EuclideanSpace ℝ (Fin d) ∂Measure.pi fun _ ↦ volume,
      contactPairs ε (Fin.append Z Z') = Sym2.map (Fin.castAdd m) '' contactPairs ε Z := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have hSphere (x : X) : volume (sphere x ε) = 0 := by
    rcases hε.lt_or_gt with hε | hε
    · rw [sphere_eq_empty_of_neg hε, measure_empty]
    · exact volume_sphere_eq_zero x hε hρ
  have h1 : ∀ᵐ Z' : Fin m → X × EuclideanSpace ℝ (Fin d) ∂Measure.pi fun _ ↦ volume,
      ∀ i k, dist (Z i).1 (Z' k).1 ≠ ε := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ ?_
    have h0 : (volume : Measure (X × EuclideanSpace ℝ (Fin d)))
        (sphere (Z i).1 ε ×ˢ Set.univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hSphere, zero_mul]
    refine measure_mono_null (fun Z' hZ' ↦ ?_) (Measure.pi_eval_preimage_null _ (i := k) h0)
    exact ⟨mem_sphere_comm.1 (not_not.1 hZ'), Set.mem_univ _⟩
  have h2 := measure_eq_zero_iff_ae_notMem.1
    (Measure.pi_anyContact_eq_zero volume (volume : Measure (EuclideanSpace ℝ (Fin d))) hSphere m)
  filter_upwards [h1, h2] with Z' h1 h2
  exact contactPairs_append h1 fun k l hkl h ↦ h2 ⟨k, l, hkl, h⟩

/-- **Specular inheritance**: the marginals of a density that is invariant under the contact
scattering are invariant under the contact scattering. -/
theorem finMarginal_contactScatter {W : (Fin N → X × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hW : ∀ Z, W (contactScatter d ε Z) = W Z)
    (hs : s ≤ N) (Z : Fin s → X × EuclideanSpace ℝ (Fin d)) :
    finMarginal volume hs W (contactScatter d ε Z) = finMarginal volume hs W Z := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [contactScatter_of_nonpos hε]
  rcases le_or_gt (radius d X) (ENNReal.ofReal ε) with hρ | hρ
  · rw [contactScatter_of_radius_le hρ]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  simp only [finMarginal_eq_lintegral volume hs W rfl]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_contactPairs_append hε.ne' hρ Z m] with Z' h
  change W (Fin.append (contactScatter d ε Z) Z') = W (Fin.append Z Z')
  rw [← contactScatter_append h, hW]

/-- **Specular inheritance for hard-sphere densities.** Let `W` vanish off the closed hard-core set
and satisfy the specular boundary condition `W(σ_M Z) = W(Z)` at every configuration of the closed
hard-core set whose contacts form a nonempty matching. Then its marginals satisfy the specular
boundary condition. -/
theorem finMarginal_contactScatter_of_hardCoreSet
    {W : (Fin N → X × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hW : ∀ Z ∉ hardCoreSet ε N, W Z = 0)
    (hW' : ∀ Z ∈ hardCoreSet ε N, (contactPairs ε Z).Nonempty → IsContactMatching ε Z →
      W (contactScatter d ε Z) = W Z)
    (hs : s ≤ N) (Z : Fin s → X × EuclideanSpace ℝ (Fin d)) :
    finMarginal volume hs W (contactScatter d ε Z) = finMarginal volume hs W Z := by
  refine finMarginal_contactScatter (fun Y ↦ ?_) hs Z
  by_cases hY : Y ∈ hardCoreSet ε N
  · by_cases hM : IsContactMatching ε Y
    · rcases (contactPairs ε Y).eq_empty_or_nonempty with h0 | h0
      · rw [contactScatter_of_contactPairs_eq_empty h0]
      · exact hW' Y hY h0 hM
    · rw [contactScatter_of_not_isContactMatching hM]
  · rw [hW Y hY, hW]
    rwa [mem_hardCoreSet_congr (contactScatter_fst ε Y)]

end Scatter

end TauCeti.HardSphere
