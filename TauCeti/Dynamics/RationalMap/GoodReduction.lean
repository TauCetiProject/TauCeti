/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.RationalMap.Action
public import TauCeti.LinearAlgebra.Projectivization.Reduction
import TauCeti.RingTheory.LocalRing.MvPolynomial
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
* `Polynomial.hasGoodReduction_iff`: the leading coefficient criterion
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
  binaryResultant_forms_ne_zero : (forms 0).binaryResultant (forms 1) d d ≠ 0

namespace NormalizedLift

variable {R K : Type*} [CommRing R] [Field K] {d : ℕ}

/-- The binary resultant of the two forms, using their prescribed degree. -/
noncomputable def resultant (F : NormalizedLift R d) : R :=
  (F.forms 0).binaryResultant (F.forms 1) d d

theorem resultant_def (F : NormalizedLift R d) :
    F.resultant = (F.forms 0).binaryResultant (F.forms 1) d d :=
  (rfl)

/-- The resultant of a normalized lift is nonzero. -/
@[simp]
theorem resultant_ne_zero (F : NormalizedLift R d) : F.resultant ≠ 0 := by
  rw [F.resultant_def]
  exact F.binaryResultant_forms_ne_zero

/-- The resultant of any degree-zero normalized lift is one. -/
@[simp]
theorem resultant_degree_zero (F : NormalizedLift R 0) : F.resultant = 1 := by
  simp [resultant_def]

/-- The degree-zero integral lift at a vector with a unit coordinate. -/
noncomputable def ofConst [Nontrivial R] (y : Fin 2 → R) {i : Fin 2} (hi : IsUnit (y i)) :
    NormalizedLift R 0 where
  forms j := C (y j)
  isHomogeneous_forms j := isHomogeneous_C _ _
  exists_isUnit_coeff := ⟨i, 0, by simpa using hi⟩
  binaryResultant_forms_ne_zero := by simp

@[simp]
theorem forms_ofConst [Nontrivial R] (y : Fin 2 → R) {i : Fin 2} (hi : IsUnit (y i))
    (j : Fin 2) : (ofConst y hi).forms j = C (y j) :=
  (rfl)

/-- The forms of a normalized lift remain a nonzero pair under any coefficient map to a
nontrivial commutative semiring, even if the resultant vanishes after mapping. -/
theorem map_forms_ne_zero {S : Type*} [CommSemiring S] [Nontrivial S]
    (F : NormalizedLift R d) (σ : R →+* S) :
    (fun i ↦ MvPolynomial.map σ (F.forms i)) ≠ 0 := by
  intro hz
  obtain ⟨i, m, hm⟩ := F.exists_isUnit_coeff
  have hc := congrArg (fun p : MvPolynomial (Fin 2) S ↦ p.coeff m) (congrFun hz i)
  exact (hm.map σ).ne_zero (by simpa [MvPolynomial.coeff_map] using hc)

/-- A specialization to a field where the resultant stays nonzero defines a homogeneous lift. -/
noncomputable def specialize (F : NormalizedLift R d) (σ : R →+* K)
    (h : σ F.resultant ≠ 0) : HomogeneousLift K d where
  forms i := MvPolynomial.map σ (F.forms i)
  isHomogeneous_forms i := (F.isHomogeneous_forms i).map σ
  forms_ne_zero := F.map_forms_ne_zero σ
  binaryResultant_forms_ne_zero := by
    simpa [resultant_def] using h

@[simp]
theorem forms_specialize (F : NormalizedLift R d) (σ : R →+* K) (h : σ F.resultant ≠ 0)
    (i : Fin 2) : (F.specialize σ h).forms i = MvPolynomial.map σ (F.forms i) :=
  (rfl)

/-- The specialization of a normalized constant lift is constant at the image of its value. -/
@[simp]
theorem specialize_ofConst [Nontrivial R] (y : Fin 2 → R) {i : Fin 2} (hi : IsUnit (y i))
    (σ : R →+* K) (h : σ (ofConst y hi).resultant ≠ 0) :
    (ofConst y hi).specialize σ h = HomogeneousLift.ofConst (σ ∘ y)
      (fun hz ↦ (hi.map σ).ne_zero (congrFun hz i)) := by
  ext j : 2
  simp only [forms_specialize, forms_ofConst, HomogeneousLift.forms_ofConst, MvPolynomial.map_C,
    Function.comp_apply]

/-- Specialization of a normalized lift commutes with evaluation on integral vectors. -/
@[simp]
theorem eval_specialize (F : NormalizedLift R d) (σ : R →+* K) (h : σ F.resultant ≠ 0)
    (y : Fin 2 → R) :
    (F.specialize σ h).eval (σ ∘ y) = σ ∘ fun i ↦ (F.forms i).eval y := by
  ext i
  simp [MvPolynomial.eval₂_comp, MvPolynomial.eval_map]

/-- The standard integral lift of a polynomial has a unit coefficient in its second form
`X₁ ^ natDegree p`. -/
noncomputable def _root_.Polynomial.toNormalizedLift [IsDomain R] (p : R[X]) :
    NormalizedLift R p.natDegree where
  forms := p.toTupleMvPolynomial
  isHomogeneous_forms := p.isHomogeneous_toTupleMvPolynomial
  exists_isUnit_coeff := ⟨1, Finsupp.single 1 p.natDegree, by
    simp [Polynomial.toTupleMvPolynomial_one_eq, MvPolynomial.coeff_X_pow]⟩
  binaryResultant_forms_ne_zero := by
    rw [Polynomial.binaryResultant_toTupleMvPolynomial]
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp)

@[simp]
theorem _root_.Polynomial.forms_toNormalizedLift [IsDomain R] (p : R[X]) (i : Fin 2) :
    p.toNormalizedLift.forms i = p.toTupleMvPolynomial i :=
  (rfl)

/-- The resultant of the standard polynomial lift. -/
@[simp]
theorem _root_.Polynomial.resultant_toNormalizedLift [IsDomain R] (p : R[X]) :
    p.toNormalizedLift.resultant = p.leadingCoeff ^ p.natDegree := by
  simp [resultant_def]

/-- The specialization of a normalized polynomial lift represents the mapped polynomial
whenever the resultant survives. -/
@[simp]
theorem _root_.Polynomial.mk_specialize_toNormalizedLift [IsDomain R] (p : R[X])
    (σ : R →+* K) (h : σ p.toNormalizedLift.resultant ≠ 0) :
    RationalMap.mk (p.toNormalizedLift.specialize σ h) = RationalMap.ofPolynomial (p.map σ) := by
  have hd : (p.map σ).natDegree = p.natDegree := by
    apply Polynomial.natDegree_map_eq_iff.mpr
    by_cases hz : p.natDegree = 0
    · exact Or.inr hz
    · refine Or.inl fun he ↦ h ?_
      simp [he, hz]
  rw [← RationalMap.mk_ofPolynomial]
  apply RationalMap.mk_eq_mk_of_forms_eq
  ext1 i
  fin_cases i <;>
    simp [Polynomial.toTupleMvPolynomial_zero_eq, Polynomial.toTupleMvPolynomial_one_eq,
      Polynomial.homogenize_map, hd]

private theorem map_comp_forms (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (σ : R →+* K) (hF : σ F.resultant ≠ 0) (hG : σ G.resultant ≠ 0) (i : Fin 2) :
    MvPolynomial.map σ (aeval G.forms (F.forms i)) =
      ((F.specialize σ hF).comp (G.specialize σ hG)).forms i := by
  simp only [HomogeneousLift.forms_comp, forms_specialize, map_aeval_eq_aeval_map_map]
  exact congrArg (aeval · _) (funext fun j ↦ (forms_specialize G σ hG j).symm)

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

/-- The special fiber of a constant lift is constant at the residue of its value. -/
@[simp]
theorem specialFiber_ofConst (y : Fin 2 → R) {i : Fin 2} (hi : IsUnit (y i))
    (h : IsUnit (ofConst y hi).resultant) :
    (ofConst y hi).specialFiber h = HomogeneousLift.ofConst (residue R ∘ y)
      hi.residue_comp_ne_zero :=
  specialize_ofConst y hi (residue R) _

/-- The special fiber evaluates on the residues of an integral vector by reducing the
evaluation of the integral forms. -/
@[simp]
theorem eval_specialFiber (F : NormalizedLift R d) (h : IsUnit F.resultant) (y : Fin 2 → R) :
    (F.specialFiber h).eval (residue R ∘ y) = residue R ∘ fun i ↦ (F.forms i).eval y :=
  F.eval_specialize _ _ y

/-- A normalized lift with unit resultant sends an integral vector having a unit
coordinate to another vector having a unit coordinate. -/
theorem exists_isUnit_eval (F : NormalizedLift R d) (h : IsUnit F.resultant)
    {y : Fin 2 → R} {i : Fin 2} (hi : IsUnit (y i)) :
    ∃ j, IsUnit ((F.forms j).eval y) := by
  have hn := (F.specialFiber h).eval_ne_zero hi.residue_comp_ne_zero
  rw [F.eval_specialFiber h] at hn
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  exact ⟨j, (residue_ne_zero_iff_isUnit _).1 hj⟩

/-- The special fiber of a normalized polynomial lift represents the residue polynomial. -/
@[simp]
theorem _root_.Polynomial.mk_specialFiber_toNormalizedLift [IsDomain R] (p : R[X])
    (h : IsUnit p.toNormalizedLift.resultant) :
    RationalMap.mk (p.toNormalizedLift.specialFiber h) =
      RationalMap.ofPolynomial (p.map (residue R)) :=
  p.mk_specialize_toNormalizedLift _ _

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
    obtain ⟨m, hm⟩ := exists_isUnit_coeff_of_map_residue_ne_zero hn
    exact ⟨0, m, hm⟩
  binaryResultant_forms_ne_zero := h.ne_zero

@[simp]
theorem forms_ofIsUnitResultant (F : Fin 2 → MvPolynomial (Fin 2) R)
    (hd : d ≠ 0) (hF : ∀ i, (F i).IsHomogeneous d)
    (h : IsUnit ((F 0).binaryResultant (F 1) d d)) (i : Fin 2) :
    (ofIsUnitResultant F hd hF h).forms i = F i :=
  (rfl)

/-- The constructor from a unit resultant retains the resultant of the given forms. -/
@[simp]
theorem resultant_ofIsUnitResultant (F : Fin 2 → MvPolynomial (Fin 2) R)
    (hd : d ≠ 0) (hF : ∀ i, (F i).IsHomogeneous d)
    (h : IsUnit ((F 0).binaryResultant (F 1) d d)) :
    (ofIsUnitResultant F hd hF h).resultant = (F 0).binaryResultant (F 1) d d :=
  (rfl)

/-- An invertible integral matrix defines a normalized lift of degree one. -/
noncomputable def _root_.Matrix.GeneralLinearGroup.toNormalizedLift (γ : GL (Fin 2) R) :
    NormalizedLift R 1 :=
  ofIsUnitResultant _ one_ne_zero
    (γ : Matrix (Fin 2) (Fin 2) R).toMvPolynomial_isHomogeneous (by
    rw [Matrix.binaryResultant_toMvPolynomial]
    exact γ.det.isUnit)

@[simp]
theorem _root_.Matrix.GeneralLinearGroup.forms_toNormalizedLift (γ : GL (Fin 2) R) (i : Fin 2) :
    γ.toNormalizedLift.forms i = (γ : Matrix (Fin 2) (Fin 2) R).toMvPolynomial i :=
  (rfl)

/-- The resultant of a linear lift is the determinant of its matrix. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.resultant_toNormalizedLift (γ : GL (Fin 2) R) :
    γ.toNormalizedLift.resultant = (γ : Matrix (Fin 2) (Fin 2) R).det :=
  Matrix.binaryResultant_toMvPolynomial _

/-- Specializing an integral invertible matrix lift gives the lift of the mapped matrix. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.specialize_toNormalizedLift (γ : GL (Fin 2) R)
    (σ : R →+* K) (h : σ γ.toNormalizedLift.resultant ≠ 0) :
    γ.toNormalizedLift.specialize σ h =
      HomogeneousLift.ofGL (Matrix.GeneralLinearGroup.map σ γ) := by
  ext i : 2
  simp [Matrix.toMvPolynomial_map, Matrix.GeneralLinearGroup.map]

/-- The special fiber of a normalized matrix lift is the lift of the residue matrix. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.specialFiber_toNormalizedLift (γ : GL (Fin 2) R)
    (h : IsUnit γ.toNormalizedLift.resultant) :
    γ.toNormalizedLift.specialFiber h =
      HomogeneousLift.ofGL (Matrix.GeneralLinearGroup.map (residue R) γ) :=
  γ.specialize_toNormalizedLift _ _

private theorem isUnit_resultant_comp_forms (F : NormalizedLift R d) {e : ℕ}
    (G : NormalizedLift R e) (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) :
    IsUnit ((aeval G.forms (F.forms 0)).binaryResultant
      (aeval G.forms (F.forms 1)) (d * e) (d * e)) := by
  have hp := F.map_comp_forms G (residue R) ((residue_ne_zero_iff_isUnit _).2 hF)
    ((residue_ne_zero_iff_isUnit _).2 hG)
  rw [← residue_ne_zero_iff_isUnit, ← binaryResultant_map, hp, hp]
  exact ((F.specialFiber hF).comp (G.specialFiber hG)).binaryResultant_forms_ne_zero

/-- Composition of two integral lifts with unit resultant is again a normalized integral
lift with unit resultant. Its forms are obtained by homogeneous substitution. -/
noncomputable def comp (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) : NormalizedLift R (d * e) where
  forms i := aeval G.forms (F.forms i)
  isHomogeneous_forms i := mul_comm e d ▸
    (F.isHomogeneous_forms i).aeval G.forms G.isHomogeneous_forms
  exists_isUnit_coeff := by
    obtain ⟨i, hi⟩ :=
      Function.ne_iff.mp ((F.specialFiber hF).comp (G.specialFiber hG)).forms_ne_zero
    have hp : MvPolynomial.map (residue R) (aeval G.forms (F.forms i)) ≠ 0 := by
      rw [F.map_comp_forms G (residue R) ((residue_ne_zero_iff_isUnit _).2 hF)
        ((residue_ne_zero_iff_isUnit _).2 hG)]
      exact hi
    obtain ⟨m, hm⟩ := exists_isUnit_coeff_of_map_residue_ne_zero hp
    exact ⟨i, m, hm⟩
  binaryResultant_forms_ne_zero := (F.isUnit_resultant_comp_forms G hF hG).ne_zero

@[simp]
theorem forms_comp (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) (i : Fin 2) :
    (F.comp G hF hG).forms i = aeval G.forms (F.forms i) :=
  (rfl)

/-- The resultant of the composite of two good integral lifts is a unit. -/
@[simp]
theorem isUnit_resultant_comp (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) :
    IsUnit (F.comp G hF hG).resultant :=
  F.isUnit_resultant_comp_forms G hF hG

/-- Composition of normalized lifts with unit resultant commutes with specialization
to any field. -/
@[simp]
theorem specialize_comp (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) (σ : R →+* K) :
    (F.comp G hF hG).specialize σ ((F.isUnit_resultant_comp G hF hG).map σ).ne_zero =
      (F.specialize σ (hF.map σ).ne_zero).comp (G.specialize σ (hG.map σ).ne_zero) := by
  ext i : 2
  exact F.map_comp_forms G σ _ _ i

/-- The special fiber of a composite of lifts with unit resultant is the composite of
their special fibers. -/
@[simp]
theorem specialFiber_comp (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) :
    (F.comp G hF hG).specialFiber (F.isUnit_resultant_comp G hF hG) =
      (F.specialFiber hF).comp (G.specialFiber hG) :=
  F.specialize_comp G hF hG (residue R)

end Local

variable [Algebra R K] [FaithfulSMul R K]

variable (K) in
/-- The homogeneous lift over a field containing the coefficient ring. -/
noncomputable def genericFiber (F : NormalizedLift R d) : HomogeneousLift K d :=
  F.specialize (algebraMap R K) (by
    simpa only [map_zero] using (FaithfulSMul.algebraMap_injective R K).ne F.resultant_ne_zero)

@[simp]
theorem forms_genericFiber (F : NormalizedLift R d) (i : Fin 2) :
    (F.genericFiber K).forms i = MvPolynomial.map (algebraMap R K) (F.forms i) :=
  (rfl)

/-- The generic fiber of a constant lift is constant at the image of its value. -/
@[simp]
theorem genericFiber_ofConst [Nontrivial R] (y : Fin 2 → R) {i : Fin 2} (hi : IsUnit (y i)) :
    (ofConst y hi).genericFiber K = HomogeneousLift.ofConst (algebraMap R K ∘ y)
      hi.algebraMap_comp_ne_zero :=
  specialize_ofConst y hi (algebraMap R K) _

/-- The generic fiber evaluates on the image of an integral vector by mapping the
evaluation of the integral forms. -/
@[simp]
theorem eval_genericFiber (F : NormalizedLift R d) (y : Fin 2 → R) :
    (F.genericFiber K).eval (algebraMap R K ∘ y) = algebraMap R K ∘ fun i ↦ (F.forms i).eval y :=
  F.eval_specialize _ _ y

/-- Normalized integral lifts proportional over the containing field are proportional by an
integral unit. -/
theorem exists_unit_smul_of_smul_genericFiber_eq (F G : NormalizedLift R d)
    {c : Kˣ} (hc : c • F.genericFiber K = G.genericFiber K) :
    ∃ u : Rˣ, ∀ i, G.forms i = (u : R) • F.forms i := by
  have heq (i : Fin 2) (m : Fin 2 →₀ ℕ) :
      algebraMap R K ((G.forms i).coeff m) =
        (c : K) * algebraMap R K ((F.forms i).coeff m) := by
    have h := congrArg (fun H : HomogeneousLift K d ↦ (H.forms i).coeff m) hc
    simpa only [HomogeneousLift.forms_smul, AddMonoidAlgebra.coeff_smul, Pi.smul_apply,
      smul_apply, forms_genericFiber, MvPolynomial.coeff_map, smul_eq_mul] using h.symm
  let y (H : NormalizedLift R d) (j : Fin 2 × (Fin 2 →₀ ℕ)) :=
    (H.forms j.1).coeff j.2
  obtain ⟨i, m, hi⟩ := F.exists_isUnit_coeff
  obtain ⟨j, n, hj⟩ := G.exists_isUnit_coeff
  have := (algebraMap R K).domain_nontrivial
  have hi' : IsUnit (y F (i, m)) := hi
  have hj' : IsUnit (y G (j, n)) := hj
  have h : Projectivization.mk K (algebraMap R K ∘ y G) hj'.algebraMap_comp_ne_zero =
      Projectivization.mk K (algebraMap R K ∘ y F) hi'.algebraMap_comp_ne_zero := by
    apply (Projectivization.mk_eq_mk_iff _ _ _ _ _).2
    refine ⟨c, funext fun l ↦ ?_⟩
    simpa only [Units.smul_def, Pi.smul_apply, Function.comp_apply, smul_eq_mul, y] using
      (heq l.1 l.2).symm
  obtain ⟨u, hu⟩ := (Projectivization.mk_algebraMap_comp_eq_mk_iff hj' hi').mp h
  refine ⟨u, fun i ↦ ?_⟩
  ext m
  simpa only [Units.smul_def, AddMonoidAlgebra.coeff_smul, Pi.smul_apply, smul_apply,
    smul_eq_mul, y] using (congrFun hu (i, m)).symm

/-- Two normalized lifts represent the same map exactly when their degrees agree and
their forms differ by an integral unit. -/
theorem mk_genericFiber_eq_iff (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e) :
    RationalMap.mk (F.genericFiber K) = RationalMap.mk (G.genericFiber K) ↔
      d = e ∧ ∃ u : Rˣ, ∀ i, G.forms i = (u : R) • F.forms i := by
  constructor
  · intro h
    have he : d = e := by simpa using congrArg RationalMap.degree h
    subst e
    obtain ⟨c, hc⟩ := RationalMap.mk_eq_mk_iff.mp h
    exact ⟨rfl, F.exists_unit_smul_of_smul_genericFiber_eq G hc⟩
  · rintro ⟨rfl, u, hu⟩
    refine RationalMap.mk_eq_mk_iff.mpr ⟨Units.map (algebraMap R K) u, ?_⟩
    ext i : 2
    simp only [HomogeneousLift.forms_smul, Pi.smul_apply, forms_genericFiber, hu,
      smul_eq_C_mul, map_mul, MvPolynomial.map_C, Units.coe_map]
    rfl

/-- Two normalized lifts representing the same map have resultants that are units
simultaneously. -/
theorem isUnit_resultant_iff_of_mk_genericFiber_eq (F : NormalizedLift R d) {e : ℕ}
    (G : NormalizedLift R e)
    (h : RationalMap.mk (F.genericFiber K) = RationalMap.mk (G.genericFiber K)) :
    IsUnit F.resultant ↔ IsUnit G.resultant := by
  obtain ⟨rfl, u, hu⟩ := (F.mk_genericFiber_eq_iff G).mp h
  rw [G.resultant_def, hu 0, hu 1, binaryResultant_smul_smul, ← F.resultant_def]
  exact ⟨fun h ↦ (u.isUnit.pow _).mul h, isUnit_of_mul_isUnit_right⟩

/-- The rational map of the generic fiber of a polynomial lift is the polynomial map
over the containing field. -/
@[simp]
theorem _root_.Polynomial.mk_genericFiber_toNormalizedLift [IsDomain R] (p : R[X]) :
    RationalMap.mk (p.toNormalizedLift.genericFiber K) =
      RationalMap.ofPolynomial (p.map (algebraMap R K)) :=
  p.mk_specialize_toNormalizedLift _ _

variable [IsLocalRing R]

/-- The generic fiber of a normalized matrix lift is the lift of the image matrix. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.genericFiber_toNormalizedLift (γ : GL (Fin 2) R) :
    γ.toNormalizedLift.genericFiber K =
      HomogeneousLift.ofGL (Matrix.GeneralLinearGroup.map (algebraMap R K) γ) :=
  γ.specialize_toNormalizedLift _ _

/-- The generic fiber of a composite of lifts with unit resultant is the composite of
their generic fibers. -/
@[simp]
theorem genericFiber_comp (F : NormalizedLift R d) {e : ℕ} (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant) :
    (F.comp G hF hG).genericFiber K = (F.genericFiber K).comp (G.genericFiber K) :=
  F.specialize_comp G hF hG (algebraMap R K)

/-- Proportional normalized lifts with unit resultant give the same reduced rational map. -/
theorem mk_specialFiber_eq_of_mk_genericFiber_eq (F : NormalizedLift R d) {e : ℕ}
    (G : NormalizedLift R e)
    (hF : IsUnit F.resultant) (hG : IsUnit G.resultant)
    (h : RationalMap.mk (F.genericFiber K) = RationalMap.mk (G.genericFiber K)) :
    RationalMap.mk (F.specialFiber hF) = RationalMap.mk (G.specialFiber hG) := by
  obtain ⟨rfl, u, hu⟩ := (F.mk_genericFiber_eq_iff G).mp h
  refine RationalMap.mk_eq_mk_iff.mpr ⟨Units.map (residue R) u, ?_⟩
  ext i : 2
  simp [hu, smul_eq_C_mul]

end NormalizedLift

namespace RationalMap

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

variable (R) in
/-- A rational map over the fraction field of a local ring has good reduction if it
admits a normalized integral lift whose resultant has nonzero residue. -/
def HasGoodReduction [IsLocalRing R] (f : RationalMap K) : Prop :=
  ∃ (d : ℕ) (F : NormalizedLift R d), mk (F.genericFiber K) = f ∧ residue R F.resultant ≠ 0

section Local

variable [IsLocalRing R]

/-- Good reduction is witnessed by a normalized integral lift of the map's degree. -/
theorem hasGoodReduction_iff {f : RationalMap K} :
    HasGoodReduction R f ↔
      ∃ F : NormalizedLift R f.degree, mk (F.genericFiber K) = f ∧ IsUnit F.resultant := by
  constructor
  · rintro ⟨d, F, hF, hu⟩
    have hd : d = f.degree := by simpa using congrArg degree hF
    subst d
    exact ⟨F, hF, (residue_ne_zero_iff_isUnit _).mp hu⟩
  · rintro ⟨F, hF, hu⟩
    exact ⟨f.degree, F, hF, (residue_ne_zero_iff_isUnit _).mpr hu⟩

/-- A normalized integral lift yields good reduction exactly when its resultant is a unit. -/
@[simp↓]
theorem hasGoodReduction_mk_iff {d : ℕ} (F : NormalizedLift R d) :
    HasGoodReduction R (mk (F.genericFiber K)) ↔ IsUnit F.resultant := by
  constructor
  · rintro ⟨e, G, hG, hu⟩
    exact (F.isUnit_resultant_iff_of_mk_genericFiber_eq G hG.symm).2
      ((residue_ne_zero_iff_isUnit _).mp hu)
  · exact fun h ↦ ⟨d, F, rfl, (residue_ne_zero_iff_isUnit _).mpr h⟩

end Local

/-! ### Existence of normalized lifts -/

/-- Every rational map over the fraction field of a valuation ring has a normalized integral
lift. -/
theorem exists_normalizedLift [IsDomain R] [ValuationRing R] (f : RationalMap K) :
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
      binaryResultant_forms_ne_zero := by
        intro hz
        apply H.binaryResultant_forms_ne_zero
        rw [← hp, ← hp, binaryResultant_map, hz, map_zero] }
  refine ⟨F, ?_⟩
  exact (mk_eq_mk_of_forms_eq (G := H) (funext hp)).trans (by simpa [H] using hG)

/-- Every degree-zero map over a valuation ring's fraction field has good reduction. -/
theorem hasGoodReduction_of_degree_eq_zero [IsDomain R] [ValuationRing R] {f : RationalMap K}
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
  mk (h.choose_spec.choose.specialFiber
    ((residue_ne_zero_iff_isUnit _).mp h.choose_spec.choose_spec.2))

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
    ((residue_ne_zero_iff_isUnit _).mp h.choose_spec.choose_spec.2) hu
    (h.choose_spec.choose_spec.1.trans hF.symm)

-- This simp rule fires before simplification of the generic fiber of a composite.
/-- The reduction of a map presented by a normalized integral lift is the class of its
special fiber. -/
@[simp↓]
theorem HasGoodReduction.reduction_mk {d : ℕ} (F : NormalizedLift R d)
    (h : HasGoodReduction R (mk (F.genericFiber K))) :
    h.reduction = mk (F.specialFiber ((hasGoodReduction_mk_iff F).mp h)) :=
  h.reduction_eq_mk F rfl ((hasGoodReduction_mk_iff F).mp h)

/-- The constant map at an integral vector with nonzero residue has good reduction. -/
@[simp]
theorem hasGoodReduction_mk_ofConst (y : Fin 2 → R)
    {hK : algebraMap R K ∘ y ≠ 0} (hy : residue R ∘ y ≠ 0) :
    HasGoodReduction R (mk (HomogeneousLift.ofConst (algebraMap R K ∘ y) hK)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  have hi : IsUnit (y i) := (residue_ne_zero_iff_isUnit _).mp hi
  rw [← NormalizedLift.genericFiber_ofConst y hi, hasGoodReduction_mk_iff]
  simp

/-- A constant map at an integral vector with nonzero residue reduces to the constant map
at the residue of that vector. -/
@[simp]
theorem HasGoodReduction.reduction_mk_ofConst (y : Fin 2 → R)
    {hK : algebraMap R K ∘ y ≠ 0} (hy : residue R ∘ y ≠ 0)
    (h : HasGoodReduction R (mk (HomogeneousLift.ofConst (algebraMap R K ∘ y) hK))) :
    h.reduction = mk (HomogeneousLift.ofConst (residue R ∘ y) hy) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  have hi : IsUnit (y i) := (residue_ne_zero_iff_isUnit _).mp hi
  have hu : IsUnit (NormalizedLift.ofConst y hi).resultant := by simp
  rw [h.reduction_eq_mk (NormalizedLift.ofConst y hi) (by simp) hu]
  simp

/-- A polynomial with integral coefficients has good reduction exactly when its leading
coefficient is a unit or its degree is zero. -/
@[simp]
theorem _root_.Polynomial.hasGoodReduction_iff (p : R[X]) :
    HasGoodReduction R (ofPolynomial (p.map (algebraMap R K))) ↔
      p.natDegree = 0 ∨ IsUnit p.leadingCoeff := by
  let := IsDomain.of_faithfulSMul R K
  rw [← p.mk_genericFiber_toNormalizedLift, hasGoodReduction_mk_iff,
    Polynomial.resultant_toNormalizedLift]
  rcases eq_or_ne p.natDegree 0 with hd | hd
  · simp [hd]
  · simp [hd, isUnit_pow_iff]

/-- The reduction of an integral polynomial map of good reduction is its residue polynomial. -/
@[simp]
theorem _root_.Polynomial.reduction_ofPolynomial (p : R[X])
    (h : HasGoodReduction R (ofPolynomial (p.map (algebraMap R K)))) :
    h.reduction = ofPolynomial (p.map (residue R)) := by
  let := IsDomain.of_faithfulSMul R K
  have hgen := p.mk_genericFiber_toNormalizedLift (K := K)
  have hu := (hasGoodReduction_mk_iff p.toNormalizedLift).mp (hgen.symm ▸ h)
  rw [h.reduction_eq_mk p.toNormalizedLift hgen hu]
  exact p.mk_specialFiber_toNormalizedLift hu

/-- The linear map attached to an invertible integral matrix has good reduction. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.hasGoodReduction (γ : GL (Fin 2) R) :
    HasGoodReduction R (mk (HomogeneousLift.ofGL (Matrix.GeneralLinearGroup.map
      (algebraMap R K) γ))) := by
  rw [← γ.genericFiber_toNormalizedLift, hasGoodReduction_mk_iff,
    Matrix.GeneralLinearGroup.resultant_toNormalizedLift]
  exact γ.det.isUnit

/-- The reduction of an invertible integral matrix map is the map of its residue matrix. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.reduction_mk_ofGL (γ : GL (Fin 2) R)
    (h : HasGoodReduction R (mk (HomogeneousLift.ofGL (Matrix.GeneralLinearGroup.map
      (algebraMap R K) γ)))) :
    h.reduction = mk (HomogeneousLift.ofGL (Matrix.GeneralLinearGroup.map (residue R) γ)) := by
  have hu : IsUnit γ.toNormalizedLift.resultant := by simp
  rw [h.reduction_eq_mk γ.toNormalizedLift (congrArg mk γ.genericFiber_toNormalizedLift) hu]
  exact congrArg mk (γ.specialFiber_toNormalizedLift hu)

/-- The identity has good reduction. -/
@[simp]
theorem hasGoodReduction_one : HasGoodReduction R (1 : RationalMap K) := by
  simpa using Matrix.GeneralLinearGroup.hasGoodReduction (K := K) (1 : GL (Fin 2) R)

/-- Good reduction is closed under composition. -/
theorem HasGoodReduction.mul {f g : RationalMap K} (hf : HasGoodReduction R f)
    (hg : HasGoodReduction R g) : HasGoodReduction R (f * g) := by
  obtain ⟨F, hF, hu⟩ := hasGoodReduction_iff.mp hf
  obtain ⟨G, hG, hv⟩ := hasGoodReduction_iff.mp hg
  refine ⟨f.degree * g.degree, F.comp G hu hv, ?_,
    (residue_ne_zero_iff_isUnit _).mpr (F.isUnit_resultant_comp G hu hv)⟩
  simp [hF, hG]

/-- Reduction of a composite of maps with good reduction is the composite of their reductions. -/
@[simp]
theorem HasGoodReduction.reduction_mul {f g : RationalMap K} (hf : HasGoodReduction R f)
    (hg : HasGoodReduction R g) :
    (hf.mul hg).reduction = hf.reduction * hg.reduction := by
  obtain ⟨F, hF, hu⟩ := hasGoodReduction_iff.mp hf
  obtain ⟨G, hG, hv⟩ := hasGoodReduction_iff.mp hg
  rw [HasGoodReduction.reduction_eq_mk _ (F.comp G hu hv) (by simp [hF, hG])
    (F.isUnit_resultant_comp G hu hv),
    HasGoodReduction.reduction_eq_mk hf F hF hu, HasGoodReduction.reduction_eq_mk hg G hG hv]
  simp

/-- The identity reduces to the identity. -/
@[simp]
theorem HasGoodReduction.reduction_one :
    (hasGoodReduction_one (R := R) (K := K)).reduction = 1 := by
  simpa using (Matrix.GeneralLinearGroup.reduction_mk_ofGL (1 : GL (Fin 2) R)
    (Matrix.GeneralLinearGroup.hasGoodReduction (K := K) (1 : GL (Fin 2) R)))

/-- Every iterate of a map of good reduction has good reduction. -/
theorem HasGoodReduction.pow {f : RationalMap K} (hf : HasGoodReduction R f) (n : ℕ) :
    HasGoodReduction R (f ^ n) := by
  induction n with
  | zero => simp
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
theorem HasGoodReduction.reduction_toEnd [IsDomain R] [ValuationRing R] {f : RationalMap K}
    (h : HasGoodReduction R f) (P : ℙ K (Fin 2 → K)) :
    Projectivization.reduction R (toEnd f P) =
      toEnd h.reduction (Projectivization.reduction R P) := by
  obtain ⟨y, i, hi, rfl⟩ :=
    Projectivization.exists_isUnit_mk_algebraMap_comp_eq (R := R) P
  obtain ⟨F, hF, hu⟩ := hasGoodReduction_iff.mp h
  let z : Fin 2 → R := fun j ↦ (F.forms j).eval y
  have hgen : (F.genericFiber K).eval (algebraMap R K ∘ y) = algebraMap R K ∘ z :=
    F.eval_genericFiber y
  have hres : (F.specialFiber hu).eval (residue R ∘ y) = residue R ∘ z :=
    F.eval_specialFiber hu y
  obtain ⟨j, hj'⟩ : ∃ j, IsUnit (z j) := F.exists_isUnit_eval hu hi
  have hred := h.reduction_eq_mk F hF hu
  conv_lhs => rw [← hF, toEnd_mk]
  rw [hred, Projectivization.reduction_mk_of_eq _ hj' hgen.symm,
    Projectivization.reduction_mk hi, toEnd_mk]
  congr 1
  exact hres.symm

end RationalMap

end TauCeti
