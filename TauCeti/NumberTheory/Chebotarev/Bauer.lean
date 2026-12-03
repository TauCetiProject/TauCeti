/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.Ideal.PrimesOver
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Bauer's splitting criteria for inclusion of number fields

Cox, *Primes of the Form x² + ny²*, Proposition 8.20, compares two subfields by their primes.
If the larger comparison field is Galois, complete splitting detects inclusion. If the smaller
comparison field is Galois, it suffices to ask for one prime of residue degree one in the
larger field. In both statements finitely many exceptions may be discarded.
-/

public section

open Filter IntermediateField IsDedekindDomain Module
open scoped NumberField

namespace NumberField.Chebotarev

section GaloisAmbient

variable {K N : Type*} [Field K] [NumberField K] [Field N] [NumberField N]
  [Algebra K N] [IsGalois K N]

/-- A prime in a Frobenius fibre splits completely in an intermediate field exactly when
every member of its Frobenius class fixes that field pointwise. -/
theorem ncard_primesOver_eq_finrank_iff_carrier_subset (E : IntermediateField K N)
    {v : HeightOneSpectrum (𝓞 K)} {C : ConjClasses (N ≃ₐ[K] N)}
    (hv : v ∈ frobeniusPrimeSet K N C) :
    (v.asIdeal.primesOver (𝓞 E)).ncard = finrank K E ↔ C.carrier ⊆ E.fixingSubgroup := by
  rw [Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le]
  constructor
  · intro h σ hσ
    obtain ⟨Q, hQ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hσ).symm ▸ hv)
    exact h Q.val Q.property hQ.mem_stabilizer
  · obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    intro h Q hQ
    have := hQ.1
    have := hQ.2
    have := isUnramifiedAt_of_mem_frobeniusPrimeSet hv Q
    obtain ⟨γ, hγ⟩ := exists_isArithFrobAt_conj_of_mem_frobeniusPrimeSet_mk hv Q
    rw [← Ideal.zpowers_eq_stabilizer_of_isArithFrobAt Q hγ, Subgroup.zpowers_le]
    exact h (isConj_iff.mpr ⟨γ, rfl⟩)

/-- A property determined by a Frobenius class holds outside finitely many primes exactly when
it holds on every class. -/
theorem eventually_cofinite_iff_forall_frobeniusClass
    {P : HeightOneSpectrum (𝓞 K) → Prop} {S : ConjClasses (N ≃ₐ[K] N) → Prop}
    (h : ∀ {v C}, v ∈ frobeniusPrimeSet K N C → (P v ↔ S C)) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ C, S C := by
  constructor
  · intro hp C
    obtain ⟨v, hv, hP⟩ :=
      ((infinite_frobeniusPrimeSet K N C).frequently_cofinite.and_eventually hp).exists
    exact (h hv).mp hP
  · intro hC
    filter_upwards [(ramifiedPrimes K N).eventually_cofinite_notMem] with v hv
    obtain ⟨C, hvC, -⟩ := existsUnique_mem_frobeniusPrimeSet hv
    exact (h hvC).mpr (hC C)

private theorem exists_inertiaDeg_one_iff_class_meets (E : IntermediateField K N)
    {v : HeightOneSpectrum (𝓞 K)} {C : ConjClasses (N ≃ₐ[K] N)}
    (hv : v ∈ frobeniusPrimeSet K N C) :
    (∃ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) ↔
      ∃ σ ∈ C.carrier, σ ∈ E.fixingSubgroup := by
  obtain ⟨H, rfl⟩ : ∃ H, fixedField H = E := ⟨_, IsGalois.fixedField_fixingSubgroup E⟩
  simpa only [fixingSubgroup_fixedField, Subgroup.relIndex_eq_one, Subgroup.zpowers_le] using
    exists_inertiaDeg_eq_iff_of_mem_frobeniusPrimeSet (H := H) (n := 1) hv

/-- **Bauer's criterion**, Cox Proposition 8.20(i). When the larger comparison field is Galois,
inclusion is detected by complete splitting outside a finite set of primes. -/
private theorem le_iff_split_in_galois (E F : IntermediateField K N) [IsGalois K F] :
    E ≤ F ↔ ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      (v.asIdeal.primesOver (𝓞 F)).ncard = finrank K F →
        (v.asIdeal.primesOver (𝓞 E)).ncard = finrank K E := by
  rw [eventually_cofinite_iff_forall_frobeniusClass (N := N) (S := fun C ↦
    C.carrier ⊆ F.fixingSubgroup → C.carrier ⊆ E.fixingSubgroup) (fun hv ↦ by
      rw [ncard_primesOver_eq_finrank_iff_carrier_subset F hv,
        ncard_primesOver_eq_finrank_iff_carrier_subset E hv])]
  refine ⟨fun h _ hF ↦ hF.trans (fixingSubgroup_le h), fun h ↦ ?_⟩
  apply IsGalois.intermediateFieldEquivSubgroup.le_iff_le.mp
  intro σ hσ
  exact h (ConjClasses.mk σ) (Group.conjugates_subset_normal hσ) ConjClasses.mem_carrier_mk

/-- **Bauer's degree-one criterion**, Cox Proposition 8.20(ii). When the smaller comparison
field is Galois, the existence of one prime of residue degree one in the larger field suffices.
Primes ramified in the ambient Galois field form a finite exceptional set. -/
private theorem le_iff_degreeOne_in_galois (E F : IntermediateField K N)
    [IsGalois K E] :
    E ≤ F ↔ ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      (∃ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) →
        (v.asIdeal.primesOver (𝓞 E)).ncard = finrank K E := by
  rw [eventually_cofinite_iff_forall_frobeniusClass (N := N) (S := fun C ↦
    (∃ σ ∈ C.carrier, σ ∈ F.fixingSubgroup) → C.carrier ⊆ E.fixingSubgroup) (fun hv ↦ by
      rw [exists_inertiaDeg_one_iff_class_meets F hv,
        ncard_primesOver_eq_finrank_iff_carrier_subset E hv])]
  constructor
  · rintro h C ⟨σ, hσC, hσF⟩
    rw [← ConjClasses.mem_carrier_iff_mk_eq.mp hσC]
    exact Group.conjugates_subset_normal (fixingSubgroup_le h hσF)
  · intro h
    apply IsGalois.intermediateFieldEquivSubgroup.le_iff_le.mp
    intro σ hσ
    exact h (ConjClasses.mk σ) ⟨σ, ConjClasses.mem_carrier_mk, hσ⟩ ConjClasses.mem_carrier_mk

end GaloisAmbient

section Transport

variable {K L L' : Type*} [Field K] [Field L]
  [Field L'] [Algebra K L] [Algebra K L']

private theorem exists_inertiaDeg_eq_congr (e : L ≃ₐ[K] L') (v : HeightOneSpectrum (𝓞 K))
    (n : ℕ) :
    (∃ w : HeightOneSpectrum (𝓞 L'), w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = n) ↔
      ∃ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = n := by
  let f := RingOfIntegers.mapAlgEquiv e
  refine (HeightOneSpectrum.equivOfRingEquiv f.toRingEquiv).symm.exists_congr_left.trans ?_
  refine exists_congr fun w ↦ ?_
  rw [HeightOneSpectrum.under_eq_iff_liesOver, HeightOneSpectrum.under_eq_iff_liesOver,
    Equiv.symm_symm, HeightOneSpectrum.asIdeal_equivOfRingEquiv]
  change ((w.asIdeal.map f).LiesOver v.asIdeal ∧ (w.asIdeal.map f).inertiaDeg (𝓞 K) = n) ↔ _
  rw [Ideal.inertiaDeg_map_algEquiv]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact Ideal.LiesOver.of_eq_comap v.asIdeal f (Ideal.comap_map_of_bijective _ f.bijective).symm
  · infer_instance

end Transport

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]

private theorem exists_common_galois_model (E F : IntermediateField K Ω)
    [NumberField E] [NumberField F] :
    ∃ (N : IntermediateField K (AlgebraicClosure K)) (_ : NumberField N) (_ : IsGalois K N)
      (E' F' : IntermediateField K N), Nonempty (E ≃ₐ[K] E') ∧ Nonempty (F ≃ₐ[K] F') ∧
        (E ≤ F ↔ E' ≤ F') := by
  let S := E ⊔ F
  let N := normalClosure K S (AlgebraicClosure K)
  let f := (normalClosure.algHomEquiv K S (AlgebraicClosure K)).symm
    (IsAlgClosed.lift : S →ₐ[K] AlgebraicClosure K)
  have hE : E ≤ S := le_sup_left
  have hF : F ≤ S := le_sup_right
  refine ⟨N, NumberField.of_module_finite K N, inferInstance,
    (restrict hE).map f, (restrict hF).map f,
    ⟨(restrictAlgEquiv hE).trans ((restrict hE).equivMap f)⟩,
    ⟨(restrictAlgEquiv hF).trans ((restrict hF).equivMap f)⟩, ?_⟩
  rw [IntermediateField.map_le_map_iff]
  constructor
  · intro h x hx
    exact (mem_restrict hF x).mpr (h ((mem_restrict hE x).mp hx))
  · intro h x hx
    let y : S := ⟨x, hE hx⟩
    exact (mem_restrict hF y).mp (h ((mem_restrict hE y).mpr hx))

/-- **Cox Proposition 8.20(i)** (Bauer's criterion). When `F/K` is Galois, `E ≤ F` precisely
when almost every prime splitting completely in `F` also splits completely in `E`. -/
theorem le_iff_eventually_splitCompletely (E F : IntermediateField K Ω)
    [NumberField E] [NumberField F] [Normal K F] :
    E ≤ F ↔ ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      (v.asIdeal.primesOver (𝓞 F)).ncard = finrank K F →
        (v.asIdeal.primesOver (𝓞 E)).ncard = finrank K E := by
  obtain ⟨N, hN, hGal, E', F', ⟨e⟩, ⟨f⟩, hle⟩ := exists_common_galois_model E F
  have : IsGalois K F := .mk
  have := IsGalois.of_algEquiv f
  rw [hle, le_iff_split_in_galois E' F']
  apply eventually_congr <| Eventually.of_forall fun v ↦ ?_
  rw [Ideal.ncard_primesOver_congr (RingOfIntegers.mapAlgEquiv e),
    Ideal.ncard_primesOver_congr (RingOfIntegers.mapAlgEquiv f),
    ← e.toLinearEquiv.finrank_eq, ← f.toLinearEquiv.finrank_eq]

/-- **Cox Proposition 8.20(ii)** (the degree-one criterion). When `E/K` is Galois, `E ≤ F`
precisely when almost every prime admitting a degree-one prime in `F` splits completely in `E`.
Excluding primes ramified in `F` gives the same cofinite condition. -/
theorem le_iff_eventually_degreeOne_imp_splitCompletely (E F : IntermediateField K Ω)
    [NumberField E] [NumberField F] [Normal K E] :
    E ≤ F ↔ ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      (∃ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) →
        (v.asIdeal.primesOver (𝓞 E)).ncard = finrank K E := by
  obtain ⟨N, hN, hGal, E', F', ⟨e⟩, ⟨f⟩, hle⟩ := exists_common_galois_model E F
  have : IsGalois K E := .mk
  have := IsGalois.of_algEquiv e
  rw [hle, le_iff_degreeOne_in_galois E' F']
  apply eventually_congr <| Eventually.of_forall fun v ↦ ?_
  rw [exists_inertiaDeg_eq_congr f, Ideal.ncard_primesOver_congr (RingOfIntegers.mapAlgEquiv e),
    ← e.toLinearEquiv.finrank_eq]

end NumberField.Chebotarev
