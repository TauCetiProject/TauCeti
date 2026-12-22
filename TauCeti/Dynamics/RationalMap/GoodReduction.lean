/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.RationalMap.Action
public import TauCeti.LinearAlgebra.Projectivization.Reduction
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Good reduction of rational maps

A map of the projective line over the fraction field of a valuation ring has good reduction
if a normalized integral lift has unit resultant. Normalization requires a unit coefficient
among the two forms, including in degree zero where the resultant is always one.

We construct the reduction over the residue field and prove independence of the normalized
lift. The reduction has the same degree as the original map and evaluation commutes with
reduction of projective points.

## Main definitions

* `TauCeti.NormalizedLift`: integral homogeneous forms with nonzero resultant and a unit
  coefficient.
* `TauCeti.RationalMap.HasGoodReduction`: existence of a normalized integral lift with unit
  resultant.
* `TauCeti.RationalMap.HasGoodReduction.reduction`: the induced rational map over the
  residue field.

## Main results

* `TauCeti.RationalMap.exists_normalizedLift`: normalized lifts exist over valuation rings.
* `TauCeti.RationalMap.hasGoodReduction_mk_iff`: good reduction is detected by the resultant
  of any normalized lift.
* `TauCeti.RationalMap.hasGoodReduction_ofPolynomial_iff`: the leading coefficient criterion
  for integral polynomials.
* `TauCeti.RationalMap.HasGoodReduction.reduction_mul` and
  `TauCeti.RationalMap.HasGoodReduction.reduction_pow`: reduction commutes with composition
  and iteration.
* `TauCeti.RationalMap.HasGoodReduction.reduction_toEnd`: reduction commutes with evaluation
  on projective points.

## References

* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §6.
* R. Rumely, *The minimal resultant locus*, §0.
-/

public section

open MvPolynomial IsLocalRing
open scoped LinearAlgebra.Projectivization Polynomial MatrixGroups

namespace TauCeti

/-- A normalized integral lift of a rational map: homogeneous forms of the same degree,
with nonzero resultant and at least one unit coefficient. -/
@[ext]
structure NormalizedLift (R : Type*) [CommRing R] (d : ℕ) where
  /-- The two homogeneous forms. -/
  forms : Fin 2 → MvPolynomial (Fin 2) R
  /-- The prescribed formal degree of the forms. -/
  isHomogeneous_forms : ∀ i, (forms i).IsHomogeneous d
  /-- At least one coefficient is a unit. -/
  exists_isUnit_coeff : ∃ i m, IsUnit ((forms i).coeff m)
  /-- Nonvanishing of the resultant. -/
  resultant_ne_zero : (forms 0).binaryResultant (forms 1) d d ≠ 0

namespace NormalizedLift

variable {R K : Type*} [CommRing R] [Field K] {d : ℕ}

/-- The binary resultant of the two forms, using their prescribed degree. -/
noncomputable def resultant (F : NormalizedLift R d) : R :=
  (F.forms 0).binaryResultant (F.forms 1) d d

theorem resultant_def (F : NormalizedLift R d) :
    F.resultant = (F.forms 0).binaryResultant (F.forms 1) d d :=
  (rfl)

/-- A specialization to a field where the resultant stays nonzero defines a homogeneous lift. -/
noncomputable def specialize (F : NormalizedLift R d) (σ : R →+* K)
    (h : σ F.resultant ≠ 0) : HomogeneousLift K d where
  forms i := MvPolynomial.map σ (F.forms i)
  isHomogeneous_forms i := (F.isHomogeneous_forms i).map σ
  forms_ne_zero hz := by
    obtain ⟨i, m, hm⟩ := F.exists_isUnit_coeff
    have hc := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff m) (congrFun hz i)
    exact (hm.map σ).ne_zero (by simpa [MvPolynomial.coeff_map] using hc)
  binaryResultant_forms_ne_zero := by
    simpa [resultant_def] using h

@[simp]
theorem forms_specialize (F : NormalizedLift R d) (σ : R →+* K) (h : σ F.resultant ≠ 0)
    (i : Fin 2) : (F.specialize σ h).forms i = MvPolynomial.map σ (F.forms i) :=
  (rfl)

/-- Specialization of a homogeneous lift commutes with evaluation on integral vectors. -/
theorem eval_specialize (F : NormalizedLift R d) (σ : R →+* K) (h : σ F.resultant ≠ 0)
    (y : Fin 2 → R) :
    (F.specialize σ h).eval (σ ∘ y) = σ ∘ fun i ↦ (F.forms i).eval y := by
  ext i
  simp [MvPolynomial.eval₂_comp, MvPolynomial.eval_map]

/-- The standard integral lift of a polynomial has a unit coefficient in its second form
`X₁ ^ natDegree p`. -/
noncomputable def ofPolynomial [IsDomain R] (p : R[X]) : NormalizedLift R p.natDegree where
  forms := p.toTupleMvPolynomial
  isHomogeneous_forms := p.isHomogeneous_toTupleMvPolynomial
  exists_isUnit_coeff := ⟨1, Finsupp.single 1 p.natDegree, by
    simp [Polynomial.toTupleMvPolynomial_one_eq, MvPolynomial.coeff_X_pow]⟩
  resultant_ne_zero := by
    rw [Polynomial.binaryResultant_toTupleMvPolynomial]
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp)

@[simp]
theorem forms_ofPolynomial [IsDomain R] (p : R[X]) (i : Fin 2) :
    (ofPolynomial p).forms i = p.toTupleMvPolynomial i :=
  (rfl)

/-- The resultant of the standard polynomial lift. -/
@[simp]
theorem resultant_ofPolynomial [IsDomain R] (p : R[X]) :
    (ofPolynomial p).resultant = p.leadingCoeff ^ p.natDegree := by
  simp [resultant_def]

section Local

variable [IsLocalRing R]

/-- The homogeneous lift over the residue field of a normalized integral lift with unit
resultant. -/
noncomputable def specialFiber (F : NormalizedLift R d) (h : IsUnit F.resultant) :
    HomogeneousLift (ResidueField R) d :=
  F.specialize (residue R) ((residue_ne_zero_iff_isUnit _).2 h)

@[simp]
theorem forms_specialFiber (F : NormalizedLift R d) (h : IsUnit F.resultant) (i : Fin 2) :
    (F.specialFiber h).forms i = MvPolynomial.map (residue R) (F.forms i) :=
  (rfl)

/-- The resultant is a unit exactly when the residue forms have nonzero resultant. -/
theorem isUnit_resultant_iff (F : NormalizedLift R d) :
    IsUnit F.resultant ↔ (MvPolynomial.map (residue R) (F.forms 0)).binaryResultant
      (MvPolynomial.map (residue R) (F.forms 1)) d d ≠ 0 := by
  rw [binaryResultant_map, ← F.resultant_def, residue_ne_zero_iff_isUnit]

/-- In positive degree, an integral homogeneous pair with unit resultant is
automatically normalized. -/
noncomputable def ofIsUnitResultant (F : Fin 2 → MvPolynomial (Fin 2) R)
    (hd : d ≠ 0) (hF : ∀ i, (F i).IsHomogeneous d)
    (h : IsUnit ((F 0).binaryResultant (F 1) d d)) : NormalizedLift R d where
  forms := F
  isHomogeneous_forms := hF
  exists_isUnit_coeff := by
    have hn : MvPolynomial.map (residue R) (F 0) ≠ 0 := by
      intro hz
      have hr := (residue_ne_zero_iff_isUnit _).2 h
      rw [← binaryResultant_map, hz, binaryResultant_zero_left _ _ hd] at hr
      exact hr rfl
    obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hn
    exact ⟨0, m, (residue_ne_zero_iff_isUnit _).1 (by simpa [MvPolynomial.coeff_map] using hm)⟩
  resultant_ne_zero := h.ne_zero

@[simp]
theorem forms_ofIsUnitResultant (F : Fin 2 → MvPolynomial (Fin 2) R)
    (hd : d ≠ 0) (hF : ∀ i, (F i).IsHomogeneous d)
    (h : IsUnit ((F 0).binaryResultant (F 1) d d)) (i : Fin 2) :
    (ofIsUnitResultant F hd hF h).forms i = F i :=
  (rfl)

/-- An invertible integral matrix defines a normalized lift of degree one. -/
noncomputable def ofGL (γ : GL (Fin 2) R) : NormalizedLift R 1 :=
  ofIsUnitResultant _ one_ne_zero
    (γ : Matrix (Fin 2) (Fin 2) R).toMvPolynomial_isHomogeneous (by
    rw [Matrix.binaryResultant_toMvPolynomial]
    exact γ.det.isUnit)

@[simp]
theorem forms_ofGL (γ : GL (Fin 2) R) (i : Fin 2) :
    (ofGL γ).forms i = (γ : Matrix (Fin 2) (Fin 2) R).toMvPolynomial i :=
  (rfl)

/-- The resultant of a linear lift is the determinant of its matrix. -/
@[simp]
theorem resultant_ofGL (γ : GL (Fin 2) R) :
    (ofGL γ).resultant = (γ : Matrix (Fin 2) (Fin 2) R).det :=
  Matrix.binaryResultant_toMvPolynomial _

/-- Composition of two integral lifts with unit resultant is again a normalized integral
lift with unit resultant. Its forms are obtained by homogeneous substitution. -/
noncomputable def comp (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) : NormalizedLift R (d * e) := by
  let p : Fin 2 → MvPolynomial (Fin 2) R := fun i ↦ aeval G.forms (F.forms i)
  let H := (F.specialFiber hF).comp (G.specialFiber hG)
  have hp (i : Fin 2) : MvPolynomial.map (residue R) (p i) = H.forms i := by
    simp only [p, H, HomogeneousLift.forms_comp, forms_specialFiber,
      map_aeval_eq_aeval_map_map]
    exact congrArg (aeval · _) (funext fun j ↦ (forms_specialFiber G hG j).symm)
  have hn : residue R ((p 0).binaryResultant (p 1) (d * e) (d * e)) ≠ 0 := by
    rw [← binaryResultant_map, hp, hp]
    exact H.binaryResultant_forms_ne_zero
  refine
    { forms := p
      isHomogeneous_forms := fun i ↦ mul_comm e d ▸
        (F.isHomogeneous_forms i).aeval G.forms G.isHomogeneous_forms
      exists_isUnit_coeff := ?_
      resultant_ne_zero := fun hz ↦ hn (by rw [hz, map_zero]) }
  obtain ⟨i, hi⟩ := Function.ne_iff.mp H.forms_ne_zero
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hi
  refine ⟨i, m, (residue_ne_zero_iff_isUnit _).mp ?_⟩
  rw [← MvPolynomial.coeff_map, hp]
  exact hm

@[simp]
theorem forms_comp (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) (i : Fin 2) :
    (F.comp G hF hG).forms i = aeval G.forms (F.forms i) :=
  (rfl)

/-- The resultant of the composite of two good integral lifts is a unit. -/
theorem isUnit_resultant_comp (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) :
    IsUnit (F.comp G hF hG).resultant := by
  rw [← residue_ne_zero_iff_isUnit, resultant_def, ← binaryResultant_map]
  have hp (i : Fin 2) : MvPolynomial.map (residue R) ((F.comp G hF hG).forms i) =
      ((F.specialFiber hF).comp (G.specialFiber hG)).forms i := by
    simp only [forms_comp, HomogeneousLift.forms_comp, forms_specialFiber,
      map_aeval_eq_aeval_map_map]
    exact congrArg (aeval · _) (funext fun j ↦ (forms_specialFiber G hG j).symm)
  rw [hp, hp]
  exact ((F.specialFiber hF).comp (G.specialFiber hG)).binaryResultant_forms_ne_zero

@[simp]
theorem specialFiber_comp (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) :
    (F.comp G hF hG).specialFiber (F.isUnit_resultant_comp G hF hG) =
      (F.specialFiber hF).comp (G.specialFiber hG) := by
  ext i : 2
  simp only [forms_specialFiber, forms_comp, HomogeneousLift.forms_comp,
    map_aeval_eq_aeval_map_map]
  exact congrArg (aeval · _) (funext fun j ↦ (forms_specialFiber G hG j).symm)

end Local

variable [IsDomain R] [Algebra R K] [IsFractionRing R K]

variable (K) in
/-- The homogeneous lift over the fraction field of an integral lift. -/
noncomputable def genericFiber (F : NormalizedLift R d) : HomogeneousLift K d :=
  F.specialize (algebraMap R K) (by
    simpa [resultant_def] using (IsFractionRing.injective R K).ne F.resultant_ne_zero)

@[simp]
theorem forms_genericFiber (F : NormalizedLift R d) (i : Fin 2) :
    (F.genericFiber K).forms i = MvPolynomial.map (algebraMap R K) (F.forms i) :=
  (rfl)

/-- Normalized integral lifts proportional over the fraction field are proportional by an
integral unit. -/
theorem exists_unit_smul_of_smul_genericFiber_eq (F G : NormalizedLift R d)
    {c : Kˣ} (hc : c • F.genericFiber K = G.genericFiber K) :
    ∃ u : Rˣ, ∀ i, G.forms i = (u : R) • F.forms i := by
  have heq (i : Fin 2) (m : Fin 2 →₀ ℕ) :
      algebraMap R K ((G.forms i).coeff m) =
        (c : K) * algebraMap R K ((F.forms i).coeff m) := by
    have h := congrArg (fun H : HomogeneousLift K d ↦ (H.forms i).coeff m) hc
    simpa [Units.smul_def, MvPolynomial.coeff_map] using h.symm
  obtain ⟨i, m, hi⟩ := F.exists_isUnit_coeff
  let a := (G.forms i).coeff m * (↑hi.unit⁻¹ : R)
  have ha : algebraMap R K a = (c : K) := by
    rw [map_mul, heq, mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]
  have hforms (j : Fin 2) : G.forms j = a • F.forms j := by
    ext n
    apply IsFractionRing.injective R K
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul, ha, heq]
  obtain ⟨j, n, hj⟩ := G.exists_isUnit_coeff
  have hau : IsUnit a := isUnit_of_mul_isUnit_left (by simpa [hforms] using hj)
  exact ⟨hau.unit, fun j ↦ by simpa using hforms j⟩

/-- Two normalized lifts proportional over the fraction field have resultants that are units
simultaneously. -/
theorem isUnit_resultant_iff_of_mk_eq (F G : NormalizedLift R d)
    (h : RationalMap.mk (F.genericFiber K) = RationalMap.mk (G.genericFiber K)) :
    IsUnit F.resultant ↔ IsUnit G.resultant := by
  obtain ⟨c, hc⟩ := RationalMap.mk_eq_mk_iff.mp h
  obtain ⟨u, hu⟩ := F.exists_unit_smul_of_smul_genericFiber_eq G hc
  rw [G.resultant_def, hu 0, hu 1, binaryResultant_smul_smul, ← F.resultant_def]
  exact ⟨fun h ↦ (u.isUnit.pow _).mul h, isUnit_of_mul_isUnit_right⟩

variable [IsLocalRing R]

@[simp]
theorem genericFiber_comp (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) :
    (F.comp G hF hG).genericFiber K = (F.genericFiber K).comp (G.genericFiber K) := by
  ext i : 2
  simp only [forms_genericFiber, forms_comp, HomogeneousLift.forms_comp,
    map_aeval_eq_aeval_map_map]
  exact congrArg (aeval · _) (funext fun j ↦ (forms_genericFiber G j).symm)

/-- Proportional normalized lifts with unit resultant give the same reduced rational map. -/
theorem mk_specialFiber_eq_of_mk_genericFiber_eq (F : NormalizedLift R d) {e : ℕ}
    (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant)
    (h : RationalMap.mk (F.genericFiber K) = RationalMap.mk (G.genericFiber K)) :
    RationalMap.mk (F.specialFiber hF) = RationalMap.mk (G.specialFiber hG) := by
  have he : e = d := by simpa using congrArg RationalMap.degree h.symm
  subst e
  obtain ⟨c, hc⟩ := RationalMap.mk_eq_mk_iff.mp h
  obtain ⟨u, hu⟩ := F.exists_unit_smul_of_smul_genericFiber_eq G hc
  refine RationalMap.mk_eq_mk_iff.mpr ⟨Units.map (residue R) u, ?_⟩
  ext i : 2
  simp [hu, smul_eq_C_mul]

end NormalizedLift

namespace RationalMap

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

variable (R) in
/-- A rational map has good reduction if it admits a normalized integral lift with unit
resultant. -/
def HasGoodReduction (f : RationalMap K) : Prop :=
  ∃ (d : ℕ) (F : NormalizedLift R d), mk (F.genericFiber K) = f ∧ IsUnit F.resultant

/-- Good reduction is witnessed by a normalized integral lift of the map's degree. -/
theorem hasGoodReduction_iff {f : RationalMap K} :
    HasGoodReduction R f ↔
      ∃ F : NormalizedLift R f.degree, mk (F.genericFiber K) = f ∧ IsUnit F.resultant := by
  constructor
  · rintro ⟨d, F, hF, hu⟩
    have hd : d = f.degree := by simpa using congrArg degree hF
    subst d
    exact ⟨F, hF, hu⟩
  · rintro ⟨F, hF, hu⟩
    exact ⟨f.degree, F, hF, hu⟩

/-- A normalized integral lift yields good reduction exactly when its resultant is a unit. -/
theorem hasGoodReduction_mk_iff {d : ℕ} (F : NormalizedLift R d) :
    HasGoodReduction R (mk (F.genericFiber K)) ↔ IsUnit F.resultant := by
  constructor
  · rintro ⟨e, G, hG, hu⟩
    have he : e = d := by simpa using congrArg degree hG
    subst e
    exact (F.isUnit_resultant_iff_of_mk_eq G hG.symm).2 hu
  · exact fun h ↦ ⟨d, F, rfl, h⟩

/-! ### Existence of normalized lifts -/

/-- Every rational map over the fraction field of a valuation ring has a normalized integral
lift. Divide all coefficients by a nonzero coefficient of largest valuation. -/
theorem exists_normalizedLift [ValuationRing R] (f : RationalMap K) :
    ∃ F : NormalizedLift R f.degree, mk (F.genericFiber K) = f := by
  obtain ⟨G, hG⟩ := f.exists_mk_eq
  classical
  let s : Finset K := Finset.univ.biUnion fun i : Fin 2 ↦ (G.forms i).coeffs
  obtain ⟨i, hi⟩ := Function.ne_iff.mp G.forms_ne_zero
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hi
  obtain ⟨a, ha, ha0, hdiv⟩ :=
    (ValuationRing.valuation R K).valuationSubring.exists_ne_zero_and_div_mem
      (s := s) (g := id)
      ⟨(G.forms i).coeff m, Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, MvPolynomial.coeff_mem_coeffs m hm⟩, hm⟩
  have ha0' : a ≠ 0 := ha0
  let H := (Units.mk0 a ha0)⁻¹ • G
  have hcoeff (j : Fin 2) (n : Fin 2 →₀ ℕ) :
      (H.forms j).coeff n = (G.forms j).coeff n / a := by
    simp [H, div_eq_inv_mul]
  have hint (j : Fin 2) : ∃ p : MvPolynomial (Fin 2) R,
      MvPolynomial.map (algebraMap R K) p = H.forms j := by
    apply (MvPolynomial.mem_range_map_iff_coeffs_subset).2
    intro b hb
    obtain ⟨n, hn, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hb
    rw [hcoeff]
    apply (ValuationRing.mem_integer_iff R K _).1
    apply hdiv
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_univ _, MvPolynomial.coeff_mem_coeffs n ?_⟩
    intro hz
    exact (MvPolynomial.mem_support_iff.mp hn) (by simp [hcoeff, hz])
  choose p hp using hint
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨n, -, hn⟩ := MvPolynomial.mem_coeffs_iff.mp hj
  have hunit : (p j).coeff n = 1 := by
    apply IsFractionRing.injective R K
    rw [← MvPolynomial.coeff_map, hp, hcoeff, ← hn, div_self ha0', map_one]
  let F : NormalizedLift R _ :=
    { forms := p
      isHomogeneous_forms := fun j ↦
        MvPolynomial.IsHomogeneous.of_map (IsFractionRing.injective R K)
          (hp j ▸ H.isHomogeneous_forms j)
      exists_isUnit_coeff := ⟨j, n, hunit ▸ isUnit_one⟩
      resultant_ne_zero := by
        intro hz
        apply H.binaryResultant_forms_ne_zero
        rw [← hp, ← hp, binaryResultant_map, hz, map_zero] }
  refine ⟨F, ?_⟩
  exact (mk_eq_mk_of_forms_eq (G := H) (funext hp)).trans (by simpa [H] using hG)

/-- Every degree-zero map over a valuation ring's fraction field has good reduction. -/
theorem hasGoodReduction_of_degree_eq_zero [ValuationRing R] {f : RationalMap K}
    (hd : f.degree = 0) : HasGoodReduction R f := by
  obtain ⟨F, hF⟩ := exists_normalizedLift (R := R) f
  rw [← hF, hasGoodReduction_mk_iff]
  simp [NormalizedLift.resultant_def, hd]

section Local

variable [IsLocalRing R]

/-- The reduction of a rational map with good reduction, obtained by specializing a
normalized integral lift with unit resultant. -/
noncomputable def HasGoodReduction.reduction {f : RationalMap K} (h : HasGoodReduction R f) :
    RationalMap (ResidueField R) :=
  mk (h.choose_spec.choose.specialFiber h.choose_spec.choose_spec.2)

/-- Good reduction preserves degree. -/
@[simp]
theorem HasGoodReduction.degree_reduction {f : RationalMap K} (h : HasGoodReduction R f) :
    h.reduction.degree = f.degree := by
  simpa [HasGoodReduction.reduction] using congrArg degree h.choose_spec.choose_spec.1

/-- Reduction is computed by any normalized integral lift with unit resultant. -/
theorem HasGoodReduction.reduction_eq_mk {f : RationalMap K} (h : HasGoodReduction R f)
    {d : ℕ} (F : NormalizedLift R d) (hF : mk (F.genericFiber K) = f)
    (hu : IsUnit F.resultant) :
    h.reduction = mk (F.specialFiber hu) :=
  h.choose_spec.choose.mk_specialFiber_eq_of_mk_genericFiber_eq F
    h.choose_spec.choose_spec.2 hu (h.choose_spec.choose_spec.1.trans hF.symm)

omit [IsLocalRing R] in
/-- A polynomial with integral coefficients has good reduction exactly when its leading
coefficient is a unit or its degree is zero. -/
theorem hasGoodReduction_ofPolynomial_iff (p : R[X]) :
    HasGoodReduction R (ofPolynomial (p.map (algebraMap R K))) ↔
      p.natDegree = 0 ∨ IsUnit p.leadingCoeff := by
  have hp : mk ((NormalizedLift.ofPolynomial p).genericFiber K) =
      ofPolynomial (p.map (algebraMap R K)) := by
    rw [← mk_ofPolynomial]
    apply mk_eq_mk_of_forms_eq
    ext1 i
    fin_cases i <;>
      simp [Polynomial.toTupleMvPolynomial_zero_eq, Polynomial.toTupleMvPolynomial_one_eq,
        Polynomial.homogenize_map, Polynomial.natDegree_map_eq_of_injective
          (IsFractionRing.injective R K)]
  rw [← hp, hasGoodReduction_mk_iff, NormalizedLift.resultant_ofPolynomial]
  rcases eq_or_ne p.natDegree 0 with hd | hd
  · simp [hd]
  · simp [hd, isUnit_pow_iff]

/-- The linear map attached to an invertible integral matrix has good reduction. -/
theorem hasGoodReduction_mk_ofGL (γ : GL (Fin 2) R) :
    HasGoodReduction R (mk (HomogeneousLift.ofGL (Matrix.GeneralLinearGroup.map
      (algebraMap R K) γ))) := by
  have h : mk ((NormalizedLift.ofGL γ).genericFiber K) =
      mk (HomogeneousLift.ofGL (Matrix.GeneralLinearGroup.map (algebraMap R K) γ)) := by
    apply mk_eq_mk_of_forms_eq
    ext1 i
    simp [Matrix.toMvPolynomial_map, Matrix.GeneralLinearGroup.map]
  rw [← h, hasGoodReduction_mk_iff, NormalizedLift.resultant_ofGL]
  exact γ.det.isUnit

/-- The identity has good reduction. -/
theorem hasGoodReduction_one : HasGoodReduction R (1 : RationalMap K) := by
  simpa using hasGoodReduction_mk_ofGL (R := R) (K := K) (1 : GL (Fin 2) R)

/-- Good reduction is closed under composition. -/
theorem HasGoodReduction.mul {f g : RationalMap K} (hf : HasGoodReduction R f)
    (hg : HasGoodReduction R g) : HasGoodReduction R (f * g) := by
  obtain ⟨d, F, hF, hu⟩ := hf
  obtain ⟨e, G, hG, hv⟩ := hg
  refine ⟨d * e, F.comp G hu hv, ?_, F.isUnit_resultant_comp G hu hv⟩
  simp [hF, hG]

/-- Reduction of a composite of maps with good reduction is the composite of their reductions. -/
@[simp]
theorem HasGoodReduction.reduction_mul {f g : RationalMap K} (hf : HasGoodReduction R f)
    (hg : HasGoodReduction R g) :
    (hf.mul hg).reduction = hf.reduction * hg.reduction := by
  have hf' := hf
  have hg' := hg
  obtain ⟨d, F, hF, hu⟩ := hf'
  obtain ⟨e, G, hG, hv⟩ := hg'
  rw [HasGoodReduction.reduction_eq_mk _ (F.comp G hu hv) (by simp [hF, hG])
    (F.isUnit_resultant_comp G hu hv),
    HasGoodReduction.reduction_eq_mk hf F hF hu, HasGoodReduction.reduction_eq_mk hg G hG hv]
  simp

/-- The identity reduces to the identity. -/
@[simp]
theorem reduction_one : (hasGoodReduction_one (R := R) (K := K)).reduction = 1 := by
  let F := NormalizedLift.ofGL (1 : GL (Fin 2) R)
  have hF : mk (F.genericFiber K) = 1 := by
    rw [← mk_id]
    apply mk_eq_mk_of_forms_eq
    ext1 i
    simp [F]
  have hu : IsUnit F.resultant := by simp [F]
  rw [HasGoodReduction.reduction_eq_mk _ F hF hu, ← mk_id]
  apply mk_eq_mk_of_forms_eq
  ext1 i
  simp [F]

/-- Every iterate of a map of good reduction has good reduction. -/
theorem HasGoodReduction.pow {f : RationalMap K} (hf : HasGoodReduction R f) (n : ℕ) :
    HasGoodReduction R (f ^ n) := by
  induction n with
  | zero => simpa using hasGoodReduction_one (R := R) (K := K)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Reduction commutes with iteration of a map of good reduction. -/
@[simp]
theorem HasGoodReduction.reduction_pow {f : RationalMap K} (hf : HasGoodReduction R f) (n : ℕ) :
    (hf.pow n).reduction = hf.reduction ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using reduction_one (R := R) (K := K)
  | succ n ih =>
    convert (hf.pow n).reduction_mul hf using 1 <;> simp [pow_succ, ih]

end Local

/-- Evaluation of a rational map with good reduction commutes with reduction of projective
points. -/
theorem HasGoodReduction.reduction_toEnd [ValuationRing R] {f : RationalMap K}
    (h : HasGoodReduction R f) (P : ℙ K (Fin 2 → K)) :
    Projectivization.reduction R (toEnd f P) =
      toEnd h.reduction (Projectivization.reduction R P) := by
  obtain ⟨y, i, hi, rfl⟩ :=
    Projectivization.exists_isUnit_mk_algebraMap_comp_eq (R := R) P
  obtain ⟨d, F, hF, hu⟩ := h
  let z : Fin 2 → R := fun j ↦ (F.forms j).eval y
  have hgen : (F.genericFiber K).eval (algebraMap R K ∘ y) = algebraMap R K ∘ z :=
    F.eval_specialize _ _ y
  have hres : (F.specialFiber hu).eval (residue R ∘ y) = residue R ∘ z :=
    F.eval_specialize _ _ y
  have hz : residue R ∘ z ≠ 0 :=
    hres ▸ (F.specialFiber hu).eval_ne_zero hi.residue_comp_ne_zero
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  have hj' : IsUnit (z j) := (residue_ne_zero_iff_isUnit _).1 hj
  have hred := HasGoodReduction.reduction_eq_mk
    (show HasGoodReduction R f from ⟨d, F, hF, hu⟩) F hF hu
  rw [hred, ← hF, toEnd_mk, Projectivization.reduction_mk_of_eq _ hj' hgen.symm,
    Projectivization.reduction_mk hi, toEnd_mk]
  congr 1
  exact hres.symm

end RationalMap

end TauCeti
