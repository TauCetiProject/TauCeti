/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
public import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.NormalClosure
import TauCeti.RingTheory.Ideal.PrimesOver.Transport

/-!
# Bauer's splitting criteria for inclusion of number fields

Cox, *Primes of the Form x² + ny²*, Proposition 8.20, compares two subfields by their primes.
If the larger comparison field is Galois, complete splitting detects inclusion. If the smaller
comparison field is Galois, it suffices to ask for one prime of residue degree one in the
larger field. In both statements finitely many exceptions may be discarded.

## Provenance

Both criteria adapt Xiangmiao Yin’s formalization over `ℚ`. See the proofs of
[complete splitting](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Splitting.lean#L825-L836)
and the [residue-degree-one criterion](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Splitting.lean#L647-L655).
-/

public section

open Filter IsDedekindDomain Module NumberField NumberField.Chebotarev
open scoped NumberField

namespace IntermediateField

section GaloisAmbient

variable {K N : Type*} [Field K] [Field N] [NumberField N]
  [Algebra K N] [IsGalois K N]

/-- **Bauer's criterion**, Cox Proposition 8.20(i). When the larger comparison field is Galois,
inclusion is detected by complete splitting outside a finite set of primes. -/
private theorem le_iff_eventually_splitCompletely_imp_splitCompletely_of_isGalois
    (E F : IntermediateField K N) [IsGalois K F] :
    E ≤ F ↔ ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      (v.asIdeal.primesOver (𝓞 F)).ncard = finrank K F →
        (v.asIdeal.primesOver (𝓞 E)).ncard = finrank K E := by
  have : CharZero K := (algebraMap K N).charZero
  have : NumberField K := NumberField.of_tower ℚ N K
  rw [eventually_cofinite_iff_forall_frobeniusClass (L := N) (S := fun C ↦
    C.carrier ⊆ F.fixingSubgroup → C.carrier ⊆ E.fixingSubgroup) fun hv ↦ by
    simp only
      [ncard_primesOver_eq_finrank_iff_carrier_subset_fixingSubgroup_of_mem_frobeniusPrimeSet hv]]
  refine ⟨fun h _ hF ↦ hF.trans (fixingSubgroup_le h), fun h ↦ ?_⟩
  apply IsGalois.intermediateFieldEquivSubgroup.le_iff_le.mp
  intro σ hσ
  exact h (ConjClasses.mk σ) (Group.conjugates_subset_normal hσ) ConjClasses.mem_carrier_mk

/-- **Bauer's degree-one criterion**, Cox Proposition 8.20(ii). When the smaller comparison
field is Galois, the existence of one prime of residue degree one in the larger field suffices.
Primes ramified in the ambient Galois field form a finite exceptional set. -/
private theorem le_iff_eventually_exists_inertiaDeg_eq_one_imp_splitCompletely_of_isGalois
    (E F : IntermediateField K N) [IsGalois K E] :
    E ≤ F ↔ ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      (∃ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) →
        (v.asIdeal.primesOver (𝓞 E)).ncard = finrank K E := by
  have : CharZero K := (algebraMap K N).charZero
  have : NumberField K := NumberField.of_tower ℚ N K
  rw [eventually_cofinite_iff_forall_frobeniusClass (L := N) (S := fun C ↦
    (∃ σ ∈ C.carrier, σ ∈ F.fixingSubgroup) → C.carrier ⊆ E.fixingSubgroup) (fun hv ↦ by
      simp only [exists_inertiaDeg_eq_one_iff_exists_mem_fixingSubgroup_of_mem_frobeniusPrimeSet hv,
        ncard_primesOver_eq_finrank_iff_carrier_subset_fixingSubgroup_of_mem_frobeniusPrimeSet hv])]
  constructor
  · rintro h C ⟨σ, hσC, hσF⟩
    rw [← ConjClasses.mem_carrier_iff_mk_eq.mp hσC]
    exact Group.conjugates_subset_normal (fixingSubgroup_le h hσF)
  · intro h
    apply IsGalois.intermediateFieldEquivSubgroup.le_iff_le.mp
    intro σ hσ
    exact h (ConjClasses.mk σ) ⟨σ, ConjClasses.mem_carrier_mk, hσ⟩ ConjClasses.mem_carrier_mk

end GaloisAmbient

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- **Cox Proposition 8.20(i)** (Bauer's criterion). When `F/K` is Galois, `E ≤ F` precisely
when almost every prime splitting completely in `F` also splits completely in `E`. -/
theorem le_iff_eventually_splitCompletely_imp_splitCompletely (E F : IntermediateField K Ω)
    [NumberField E] [NumberField F] [Normal K F] :
    E ≤ F ↔ ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      (v.asIdeal.primesOver (𝓞 F)).ncard = finrank K F →
        (v.asIdeal.primesOver (𝓞 E)).ncard = finrank K E := by
  have : CharZero K := (algebraMap K E).charZero
  have : NumberField K := NumberField.of_tower ℚ E K
  obtain ⟨N, hN, hGal, E', F', ⟨e⟩, ⟨f⟩, hle⟩ := exists_common_galois_model E F
  have : IsGalois K F := .mk
  have := IsGalois.of_algEquiv f
  rw [hle, le_iff_eventually_splitCompletely_imp_splitCompletely_of_isGalois E' F']
  apply eventually_congr <| Eventually.of_forall fun v ↦ ?_
  rw [v.asIdeal.ncard_primesOver_congr (RingOfIntegers.mapAlgEquiv e),
    v.asIdeal.ncard_primesOver_congr (RingOfIntegers.mapAlgEquiv f),
    ← e.toLinearEquiv.finrank_eq, ← f.toLinearEquiv.finrank_eq]

/-- **Cox Proposition 8.20(ii)** (the degree-one criterion). When `E/K` is Galois, `E ≤ F`
precisely when almost every prime admitting a degree-one prime in `F` splits completely in `E`.
Excluding primes ramified in `F` gives the same cofinite condition. -/
theorem le_iff_eventually_exists_inertiaDeg_eq_one_imp_splitCompletely (E F : IntermediateField K Ω)
    [NumberField E] [NumberField F] [Normal K E] :
    E ≤ F ↔ ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      (∃ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) →
        (v.asIdeal.primesOver (𝓞 E)).ncard = finrank K E := by
  have : CharZero K := (algebraMap K E).charZero
  have : NumberField K := NumberField.of_tower ℚ E K
  obtain ⟨N, hN, hGal, E', F', ⟨e⟩, ⟨f⟩, hle⟩ := exists_common_galois_model E F
  have : IsGalois K E := .mk
  have := IsGalois.of_algEquiv e
  rw [hle, le_iff_eventually_exists_inertiaDeg_eq_one_imp_splitCompletely_of_isGalois E' F']
  apply eventually_congr <| Eventually.of_forall fun v ↦ ?_
  rw [f.exists_inertiaDeg_eq_congr,
    v.asIdeal.ncard_primesOver_congr (RingOfIntegers.mapAlgEquiv e),
    ← e.toLinearEquiv.finrank_eq]

end IntermediateField
