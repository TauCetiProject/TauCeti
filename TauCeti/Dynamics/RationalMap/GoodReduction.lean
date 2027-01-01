/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.RationalMap.Action
public import TauCeti.LinearAlgebra.Projectivization.Reduction

import TauCeti.RingTheory.LocalRing.MvPolynomial
import TauCeti.RingTheory.Polynomial.Resultant.LinearSubst

/-!
# Good reduction of rational maps of the projective line

Let `R` be a local ring with residue field `k`, contained in a field `K`; the main case is a
valuation ring `R` with fraction field `K`. A homogeneous lift `F = (F₀, F₁)` of degree `d` of a
rational map of `ℙ¹` over `K` is *normalized* when it has coefficients in `R`, at least one of which
is a unit, that is, when it is the image of a pair `P = (P₀, P₁)` of polynomials over `R` with a
unit coefficient (`TauCeti.HomogeneousLift.IsNormalizedModel F P`). The map has *good reduction*
when it has a normalized lift whose resultant `Res_{d,d}(P₀, P₁)` is a unit of `R`
(`TauCeti.RationalMap.HasGoodReduction`). Reducing the coefficients of `P` modulo the maximal ideal
then gives a homogeneous lift over `k`, whose class is the *reduction* of the map, a rational map
over `k` of the same degree.

Two normalized lifts of the same map differ by a unit of `R`. So the reduction does not depend on
the lift, and good reduction can be tested on any normalized lift. Over a valuation ring every map
has a normalized lift. In positive degree an integral lift with unit resultant is automatically
normalized (`TauCeti.HomogeneousLift.IsNormalizedModel.of_isUnit_binaryResultant`). In degree zero
the resultant is `1` for every pair, and it is the unit coefficient that makes the reduction of a
constant map the reduction of its value.

Good reduction is what allows the dynamics of a map to be compared with that of its reduction. It is
preserved by composition, reduction is multiplicative, and over a valuation ring the reduction of
points `ℙ¹(K) → ℙ¹(k)` (`Projectivization.reduction`) intertwines the actions of `f` and of its
reduction. When the reduction is bad, the forms obtained by reducing a normalized lift have a common
zero over an algebraic closure of `k`, by
`MvPolynomial.IsHomogeneous.binaryResultant_eq_zero_iff`, so they do not define a map of degree `d`.

## Main definitions

* `TauCeti.HomogeneousLift.IsNormalizedModel F P`: the pair `P` of polynomials over `R` has a unit
  coefficient, and its image over `K` is the pair of forms of `F`.
* `TauCeti.HomogeneousLift.IsNormalizedModel.reduction`: the homogeneous lift over `k` given by the
  residues of `P`, when the resultant of `P` is a unit.
* `TauCeti.RationalMap.HasGoodReduction R f`: good reduction of a rational map.
* `TauCeti.RationalMap.HasGoodReduction.reduction`: the reduction of a map with good reduction.

## Main results

* `TauCeti.RationalMap.exists_isNormalizedModel`: over a valuation ring, every rational map has a
  normalized lift.
* `TauCeti.HomogeneousLift.IsNormalizedModel.mk_eq_mk_iff`: normalized lifts of the same degree
  define the same map exactly when they differ by a unit of `R`.
* `TauCeti.HomogeneousLift.IsNormalizedModel.hasGoodReduction_mk_iff`,
  `TauCeti.HomogeneousLift.IsNormalizedModel.hasGoodReduction_mk_iff_map_residue`: good reduction
  is read off the resultant of any normalized lift, or off the resultant of its reduced forms.
* `TauCeti.RationalMap.hasGoodReduction_ofPolynomial_map_iff`: for `p ∈ R[X]`, the map `z ↦ p(z)`
  has good reduction exactly when `p` is constant or its leading coefficient is a unit.
* `TauCeti.RationalMap.HasGoodReduction.mul`, `TauCeti.RationalMap.HasGoodReduction.reduction_mul`
  and their analogues for powers: reduction commutes with composition and iteration.
* `TauCeti.RationalMap.HasGoodReduction.toEnd_reduction_reduction`: reduction commutes with
  evaluation.

## References

* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §6.1.
* R. Rumely, *The minimal resultant locus*, Acta Arith. 169 (2015), §0.
-/

public section

open IsLocalRing MvPolynomial
open scoped LinearAlgebra.Projectivization Polynomial

namespace TauCeti

/-! ### Normalized lifts -/

namespace HomogeneousLift

section CommSemiring

variable {R K : Type*} [CommSemiring R] [Field K] [Algebra R K] {d : ℕ}

/-- The pair `P = (P₀, P₁)` of polynomials over `R` is a **normalized model** of the homogeneous
lift `F` over `K`: its image over `K` is the pair of forms of `F`, and it has a unit coefficient. In
other words, `F` is normalized, with forms `P` once its coefficients are regarded in `R`. -/
structure IsNormalizedModel (F : HomogeneousLift K d) (P : Fin 2 → MvPolynomial (Fin 2) R) :
    Prop where
  /-- The image of `P` over `K` is the pair of forms of the lift. -/
  map_eq_forms (i : Fin 2) : MvPolynomial.map (algebraMap R K) (P i) = F.forms i
  /-- Some coefficient is a unit. -/
  exists_isUnit_coeff : ∃ i m, IsUnit ((P i).coeff m)

namespace IsNormalizedModel

variable {F G : HomogeneousLift K d} {P Q : Fin 2 → MvPolynomial (Fin 2) R}

/-- The polynomials of a normalized model are homogeneous, of the degree of the lift. -/
theorem isHomogeneous [FaithfulSMul R K] (hF : F.IsNormalizedModel P) (i : Fin 2) :
    (P i).IsHomogeneous d :=
  .of_map (FaithfulSMul.algebraMap_injective R K) (hF.map_eq_forms i ▸ F.isHomogeneous_forms i)

/-- The value of a lift at an integral vector is the value of its normalized model. -/
theorem eval_algebraMap_comp (hF : F.IsNormalizedModel P) (y : Fin 2 → R) :
    F.eval (algebraMap R K ∘ y) = algebraMap R K ∘ fun i ↦ MvPolynomial.eval y (P i) := by
  ext i
  simp [← hF.map_eq_forms, eval₂_comp]

/-- **Normalized lifts are unique up to a unit.** Two normalized lifts of the same degree define the
same rational map exactly when their models differ by a unit of `R`. -/
theorem mk_eq_mk_iff [FaithfulSMul R K] (hF : F.IsNormalizedModel P)
    (hG : G.IsNormalizedModel Q) : RationalMap.mk F = RationalMap.mk G ↔ ∃ u : Rˣ, u • P = Q := by
  rw [RationalMap.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    -- Compare the coefficient vectors of `P` and `Q`, which are primitive.
    obtain ⟨i, m, hi⟩ := hF.exists_isUnit_coeff
    obtain ⟨j, n, hj⟩ := hG.exists_isUnit_coeff
    let coeffs (P : Fin 2 → MvPolynomial (Fin 2) R) (a : Fin 2 × (Fin 2 →₀ ℕ)) : R :=
      (P a.1).coeff a.2
    have hP : IsUnit (coeffs P (i, m)) := hi
    have hQ : IsUnit (coeffs Q (j, n)) := hj
    obtain ⟨u, hu⟩ := (Projectivization.mk_algebraMap_comp_eq_mk_iff (K := K) hQ hP).mp <| by
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨c, funext fun a ↦ ?_⟩
      have := congrArg (fun H : HomogeneousLift K d ↦ (H.forms a.1).coeff a.2) hc
      simpa [coeffs, ← hF.map_eq_forms, ← hG.map_eq_forms, coeff_map, Units.smul_def] using this
    refine ⟨u, funext fun i ↦ MvPolynomial.ext _ _ fun m ↦ ?_⟩
    simpa [coeffs, Units.smul_def] using congrFun hu (i, m)
  · rintro ⟨u, rfl⟩
    refine ⟨Units.map (algebraMap R K) u, HomogeneousLift.ext (funext fun i ↦ ?_)⟩
    simp [← hF.map_eq_forms, ← hG.map_eq_forms, Units.smul_def, Algebra.smul_def]

end IsNormalizedModel

/-- The constant lift at a primitive integral vector is normalized. -/
theorem isNormalizedModel_ofConst {y : Fin 2 → R} {i : Fin 2} (hi : IsUnit (y i)) :
    (ofConst (algebraMap R K ∘ y) hi.algebraMap_comp_ne_zero).IsNormalizedModel
      fun j ↦ C (y j) where
  map_eq_forms j := by simp
  exists_isUnit_coeff := ⟨i, 0, by simpa using hi⟩

/-- The homogeneous lift of a polynomial with coefficients in `R` is normalized, provided that its
degree does not drop over `K`. -/
theorem isNormalizedModel_ofPolynomial_map {p : R[X]}
    (hp : (p.map (algebraMap R K)).natDegree = p.natDegree) :
    (ofPolynomial (p.map (algebraMap R K))).IsNormalizedModel p.toTupleMvPolynomial where
  map_eq_forms i := by
    rw [forms_ofPolynomial, Polynomial.toTupleMvPolynomial_map hp]
  exists_isUnit_coeff := ⟨1, Finsupp.single 1 p.natDegree, by
    simp [Polynomial.toTupleMvPolynomial_one_eq, coeff_X_pow]⟩

end CommSemiring

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {d e : ℕ}

namespace IsNormalizedModel

variable {F : HomogeneousLift K d} {G : HomogeneousLift K e} {P Q : Fin 2 → MvPolynomial (Fin 2) R}

/-- The resultant of a normalized model is the resultant of the lift. -/
theorem algebraMap_binaryResultant (hF : F.IsNormalizedModel P) :
    algebraMap R K ((P 0).binaryResultant (P 1) d d) =
      (F.forms 0).binaryResultant (F.forms 1) d d := by
  rw [← binaryResultant_map, hF.map_eq_forms, hF.map_eq_forms]

/-- Whether the resultant of a normalized lift of a rational map is a unit does not depend on the
lift. -/
theorem isUnit_binaryResultant_iff [FaithfulSMul R K] (hF : F.IsNormalizedModel P)
    (hG : G.IsNormalizedModel Q) (h : RationalMap.mk F = RationalMap.mk G) :
    IsUnit ((P 0).binaryResultant (P 1) d d) ↔ IsUnit ((Q 0).binaryResultant (Q 1) e e) := by
  obtain rfl : d = e := by simpa using congrArg RationalMap.degree h
  obtain ⟨u, rfl⟩ := (hF.mk_eq_mk_iff hG).mp h
  simp only [Pi.smul_apply, Units.smul_def]
  rw [binaryResultant_smul_smul, IsUnit.mul_iff, and_iff_right (u.isUnit.pow _)]

/-- The resultant of the composite of two models with unit resultants is a unit. -/
theorem isUnit_binaryResultant_comp [FaithfulSMul R K] (hF : F.IsNormalizedModel P)
    (hG : G.IsNormalizedModel Q) (hP : IsUnit ((P 0).binaryResultant (P 1) d d))
    (hQ : IsUnit ((Q 0).binaryResultant (Q 1) e e)) :
    IsUnit ((aeval Q (P 0)).binaryResultant (aeval Q (P 1)) (d * e) (d * e)) := by
  rw [mul_comm d e, binaryResultant_aeval hG.isHomogeneous (hF.isHomogeneous 0)
    (hF.isHomogeneous 1)]
  exact (hP.pow _).mul (hQ.pow _)

variable [IsLocalRing R]

/-- In positive degree, a lift with coefficients in `R` and unit resultant is automatically
normalized. In degree zero the resultant is always `1`, and this fails. -/
theorem of_isUnit_binaryResultant (hd : d ≠ 0)
    (h : ∀ i, MvPolynomial.map (algebraMap R K) (P i) = F.forms i)
    (hP : IsUnit ((P 0).binaryResultant (P 1) d d)) : F.IsNormalizedModel P where
  map_eq_forms := h
  exists_isUnit_coeff := by
    refine ⟨0, map_residue_ne_zero_iff.mp fun h₀ ↦ (residue_ne_zero_iff_isUnit _).mpr hP ?_⟩
    rw [← binaryResultant_map, h₀, binaryResultant_zero_left _ _ hd]

/-- The **reduction of a normalized lift** with unit resultant: the homogeneous lift over the
residue field obtained by reducing the coefficients of its model. -/
noncomputable def reduction [FaithfulSMul R K] (hF : F.IsNormalizedModel P)
    (hP : IsUnit ((P 0).binaryResultant (P 1) d d)) : HomogeneousLift (ResidueField R) d where
  forms i := MvPolynomial.map (residue R) (P i)
  isHomogeneous_forms i := (hF.isHomogeneous i).map _
  forms_ne_zero := Function.ne_iff.mpr <|
    hF.exists_isUnit_coeff.imp fun _ ↦ map_residue_ne_zero_iff.mpr
  binaryResultant_forms_ne_zero := by
    rwa [binaryResultant_map, residue_ne_zero_iff_isUnit]

@[simp]
theorem forms_reduction [FaithfulSMul R K] (hF : F.IsNormalizedModel P)
    (hP : IsUnit ((P 0).binaryResultant (P 1) d d)) (i : Fin 2) :
    (hF.reduction hP).forms i = MvPolynomial.map (residue R) (P i) :=
  (rfl)

/-- The value of the reduced lift at the residues of an integral vector is the residue of the value
of the model. -/
@[simp]
theorem eval_reduction_residue_comp [FaithfulSMul R K] (hF : F.IsNormalizedModel P)
    (hP : IsUnit ((P 0).binaryResultant (P 1) d d)) (y : Fin 2 → R) :
    (hF.reduction hP).eval (residue R ∘ y) = residue R ∘ fun i ↦ MvPolynomial.eval y (P i) := by
  ext i
  simp [eval₂_comp]

/-- A normalized lift with unit resultant sends primitive integral vectors to primitive integral
vectors. -/
theorem exists_isUnit_eval [FaithfulSMul R K] (hF : F.IsNormalizedModel P)
    (hP : IsUnit ((P 0).binaryResultant (P 1) d d)) {y : Fin 2 → R} {i : Fin 2}
    (hi : IsUnit (y i)) : ∃ j, IsUnit (MvPolynomial.eval y (P j)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ((hF.reduction hP).eval_ne_zero hi.residue_comp_ne_zero)
  rw [eval_reduction_residue_comp] at hj
  exact ⟨j, (residue_ne_zero_iff_isUnit _).mp hj⟩

/-- The class of the reduction of a normalized lift with unit resultant depends only on the class of
the lift. -/
theorem mk_reduction_eq_mk_reduction [FaithfulSMul R K] (hF : F.IsNormalizedModel P)
    (hG : G.IsNormalizedModel Q) (hP : IsUnit ((P 0).binaryResultant (P 1) d d))
    (h : RationalMap.mk F = RationalMap.mk G) :
    RationalMap.mk (hF.reduction hP) =
      RationalMap.mk (hG.reduction ((hF.isUnit_binaryResultant_iff hG h).mp hP)) := by
  obtain rfl : d = e := by simpa using congrArg RationalMap.degree h
  obtain ⟨u, rfl⟩ := (hF.mk_eq_mk_iff hG).mp h
  refine RationalMap.mk_eq_mk_iff.mpr ⟨Units.map (residue R) u, ?_⟩
  ext i : 2
  simp [Units.smul_def, smul_eq_C_mul]

/-- Substituting a normalized model into a normalized model with unit resultant gives a normalized
model of the composite. The inner lift need not have unit resultant: the reduced forms of the outer
lift generate a power of each variable, so they do not both vanish at the reduced forms of the inner
one, which are not both zero. -/
theorem comp [FaithfulSMul R K] (hF : F.IsNormalizedModel P) (hG : G.IsNormalizedModel Q)
    (hP : IsUnit ((P 0).binaryResultant (P 1) d d)) :
    (F.comp G).IsNormalizedModel fun i ↦ aeval Q (P i) where
  map_eq_forms i := by
    rw [map_aeval_eq_aeval_map_map, hF.map_eq_forms, forms_comp]
    exact congrArg (aeval · _) (funext hG.map_eq_forms)
  exists_isUnit_coeff := by
    obtain ⟨k, hk⟩ := hG.exists_isUnit_coeff
    obtain ⟨q, -, hq⟩ := (hF.reduction hP).exists_sum_mul_forms_eq_X_pow
    simp_rw [← map_residue_ne_zero_iff] at hk ⊢
    contrapose! hk
    have h := congrArg (aeval fun i ↦ MvPolynomial.map (residue R) (Q i)) (hq k)
    simp only [map_sum, map_mul, map_pow, aeval_X, forms_reduction, ← map_aeval_eq_aeval_map_map,
      hk, mul_zero, Finset.sum_const_zero] at h
    exact eq_zero_of_pow_eq_zero h.symm

/-- Reduction of normalized lifts commutes with composition. -/
@[simp]
theorem reduction_comp [FaithfulSMul R K] (hF : F.IsNormalizedModel P)
    (hG : G.IsNormalizedModel Q) (hP : IsUnit ((P 0).binaryResultant (P 1) d d))
    (hQ : IsUnit ((Q 0).binaryResultant (Q 1) e e)) :
    (hF.comp hG hP).reduction (hF.isUnit_binaryResultant_comp hG hP hQ) =
      (hF.reduction hP).comp (hG.reduction hQ) := by
  ext i : 2
  rw [forms_reduction, map_aeval_eq_aeval_map_map, forms_comp, forms_reduction,
    funext (hG.forms_reduction hQ)]

end IsNormalizedModel

/-- The linear lift of a matrix in `GL₂(R)` is normalized. -/
theorem isNormalizedModel_ofGL_map [IsLocalRing R] (γ : GL (Fin 2) R) :
    (ofGL (Matrix.GeneralLinearGroup.map (algebraMap R K) γ)).IsNormalizedModel
      (γ : Matrix (Fin 2) (Fin 2) R).toMvPolynomial :=
  .of_isUnit_binaryResultant one_ne_zero (fun i ↦ by simp [Matrix.toMvPolynomial_map]) <| by
    rw [Matrix.binaryResultant_toMvPolynomial]
    exact γ.isUnit.map Matrix.detMonoidHom

end HomogeneousLift

namespace RationalMap

open HomogeneousLift (ofGL ofConst)

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {d : ℕ}

variable (R) in
/-- **Normalized lifts exist.** Over a valuation ring `R` with fraction field `K`, every rational
map over `K` has a homogeneous lift with coefficients in `R`, at least one of which is a unit. -/
theorem exists_isNormalizedModel [IsDomain R] [ValuationRing R] [IsFractionRing R K]
    (f : RationalMap K) : ∃ (F : HomogeneousLift K f.degree) (P : Fin 2 → MvPolynomial (Fin 2) R),
      mk F = f ∧ F.IsNormalizedModel P := by
  classical
  obtain ⟨F, hF⟩ := f.exists_mk_eq
  -- The nonzero coefficients of the forms define a point of a projective space; take a primitive
  -- integral representative of it.
  let s : Finset (Fin 2 × (Fin 2 →₀ ℕ)) :=
    Finset.univ ×ˢ Finset.univ.biUnion fun i ↦ (F.forms i).support
  have hs {j n} (hn : (F.forms j).coeff n ≠ 0) : (j, n) ∈ s :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, mem_support_iff.mpr hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp F.forms_ne_zero
  obtain ⟨m₀, hm₀⟩ := ne_zero_iff.mp hi₀
  obtain ⟨y, ⟨⟨i, m⟩, him⟩, hy, hmk⟩ :=
    Projectivization.exists_isUnit_mk_algebraMap_comp_eq (R := R)
      (Projectivization.mk K (fun a : s ↦ (F.forms a.val.1).coeff a.val.2)
        (Function.ne_iff.mpr ⟨⟨(i₀, m₀), hs hm₀⟩, hm₀⟩))
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ..).mp hmk
  have hcoeff {j n} (h : (j, n) ∈ s) :
      ((c • F).forms j).coeff n = algebraMap R K (y ⟨(j, n), h⟩) := by
    simpa [Units.smul_def] using congrFun hc ⟨(j, n), h⟩
  have hint (j : Fin 2) :
      (c • F).forms j ∈ Set.range (MvPolynomial.map (σ := Fin 2) (algebraMap R K)) := by
    refine mem_range_map_iff_coeffs_subset.mpr fun a ha ↦ ?_
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp ha
    exact ⟨_, (hcoeff (hs fun h ↦ mem_support_iff.mp hn (by simp [h]))).symm⟩
  choose P hP using hint
  refine ⟨c • F, P, by rw [mk_smul, hF], hP, i, m, ?_⟩
  rwa [IsFractionRing.injective R K ((coeff_map _ _ _).symm.trans (hP i ▸ hcoeff him))]

/-! ### Good reduction -/

section IsLocalRing

variable [IsLocalRing R]

variable (R) in
/-- A rational map `f` over `K` has **good reduction** over the local ring `R` if it has a
homogeneous lift `F` with coefficients in `R`, at least one of which is a unit, whose resultant is
nonzero modulo the maximal ideal of `R`, that is, is a unit
(`TauCeti.RationalMap.hasGoodReduction_iff`). -/
def HasGoodReduction (f : RationalMap K) : Prop :=
  ∃ (d : ℕ) (F : HomogeneousLift K d) (P : Fin 2 → MvPolynomial (Fin 2) R),
    mk F = f ∧ F.IsNormalizedModel P ∧ residue R ((P 0).binaryResultant (P 1) d d) ≠ 0

variable (R) in
/-- A rational map has good reduction if and only if some normalized lift has unit resultant. -/
theorem hasGoodReduction_iff {f : RationalMap K} :
    HasGoodReduction R f ↔
      ∃ (d : ℕ) (F : HomogeneousLift K d) (P : Fin 2 → MvPolynomial (Fin 2) R),
        mk F = f ∧ F.IsNormalizedModel P ∧ IsUnit ((P 0).binaryResultant (P 1) d d) := by
  simp only [HasGoodReduction, residue_ne_zero_iff_isUnit]

variable {F : HomogeneousLift K d} {P : Fin 2 → MvPolynomial (Fin 2) R}

/-- **Good reduction is read off any normalized lift**: a map with normalized model `P` has good
reduction exactly when the resultant of `P` is a unit. -/
theorem _root_.TauCeti.HomogeneousLift.IsNormalizedModel.hasGoodReduction_mk_iff [FaithfulSMul R K]
    (hF : F.IsNormalizedModel P) :
    HasGoodReduction R (mk F) ↔ IsUnit ((P 0).binaryResultant (P 1) d d) := by
  rw [hasGoodReduction_iff]
  exact ⟨fun ⟨_, _, _, h, hG, hQ⟩ ↦ (hG.isUnit_binaryResultant_iff hF h).mp hQ,
    fun hP ↦ ⟨d, F, P, rfl, hF, hP⟩⟩

/-- A map with normalized model `P` has good reduction exactly when the resultant of the reduced
forms over the residue field is nonzero. -/
theorem _root_.TauCeti.HomogeneousLift.IsNormalizedModel.hasGoodReduction_mk_iff_map_residue
    [FaithfulSMul R K] (hF : F.IsNormalizedModel P) :
    HasGoodReduction R (mk F) ↔
      (MvPolynomial.map (residue R) (P 0)).binaryResultant (MvPolynomial.map (residue R) (P 1))
        d d ≠ 0 := by
  rw [hF.hasGoodReduction_mk_iff, binaryResultant_map, residue_ne_zero_iff_isUnit]

variable [FaithfulSMul R K] {f g : RationalMap K}

namespace HasGoodReduction

/-- The **reduction** of a rational map with good reduction: the class over the residue field of the
reduced forms of a normalized lift. It does not depend on the lift
(`TauCeti.RationalMap.HasGoodReduction.reduction_eq_mk`). -/
noncomputable def reduction (h : HasGoodReduction R f) : RationalMap (ResidueField R) :=
  have h' := ((hasGoodReduction_iff R).mp h).choose_spec.choose_spec.choose_spec
  mk (h'.2.1.reduction h'.2.2)

/-- The reduction of a map is the class of the reduction of any of its normalized lifts. -/
theorem reduction_eq_mk (h : HasGoodReduction R f) (hf : mk F = f) (hF : F.IsNormalizedModel P) :
    h.reduction = mk (hF.reduction (hF.hasGoodReduction_mk_iff.mp (hf.symm ▸ h))) :=
  have h' := ((hasGoodReduction_iff R).mp h).choose_spec.choose_spec.choose_spec
  h'.2.1.mk_reduction_eq_mk_reduction hF h'.2.2 (h'.1.trans hf.symm)

/-- Reduction preserves the degree. -/
@[simp]
theorem degree_reduction (h : HasGoodReduction R f) : h.reduction.degree = f.degree := by
  obtain ⟨d, F, P, rfl, hF, -⟩ := (hasGoodReduction_iff R).mp h
  rw [h.reduction_eq_mk rfl hF, degree_mk, degree_mk]

/-! ### Composition and iteration -/

/-- **Good reduction is preserved by composition.** -/
theorem mul (hf : HasGoodReduction R f) (hg : HasGoodReduction R g) :
    HasGoodReduction R (f * g) := by
  obtain ⟨d, F, P, rfl, hF, hP⟩ := (hasGoodReduction_iff R).mp hf
  obtain ⟨e, G, Q, rfl, hG, hQ⟩ := (hasGoodReduction_iff R).mp hg
  rw [← mk_comp, (hF.comp hG hP).hasGoodReduction_mk_iff]
  exact hF.isUnit_binaryResultant_comp hG hP hQ

/-- **Reduction commutes with composition.** -/
@[simp]
theorem reduction_mul (hf : HasGoodReduction R f) (hg : HasGoodReduction R g) :
    (hf.mul hg).reduction = hf.reduction * hg.reduction := by
  obtain ⟨d, F, P, rfl, hF, hP⟩ := (hasGoodReduction_iff R).mp hf
  obtain ⟨e, G, Q, rfl, hG, hQ⟩ := (hasGoodReduction_iff R).mp hg
  rw [hf.reduction_eq_mk rfl hF, hg.reduction_eq_mk rfl hG,
    (hf.mul hg).reduction_eq_mk (mk_comp F G) (hF.comp hG hP), hF.reduction_comp hG hP hQ, mk_comp]

end HasGoodReduction

/-! ### Linear maps -/

omit [FaithfulSMul R K] in
/-- The map of a matrix in `GL₂(R)` has good reduction. -/
@[simp]
theorem hasGoodReduction_mk_ofGL_map (γ : GL (Fin 2) R) :
    HasGoodReduction R (mk (ofGL (Matrix.GeneralLinearGroup.map (algebraMap R K) γ))) := by
  refine (hasGoodReduction_iff R).mpr
    ⟨1, _, _, rfl, HomogeneousLift.isNormalizedModel_ofGL_map γ, ?_⟩
  rw [Matrix.binaryResultant_toMvPolynomial]
  exact γ.isUnit.map Matrix.detMonoidHom

/-- The reduction of the map of a matrix in `GL₂(R)` is the map of its residue. -/
@[simp]
theorem HasGoodReduction.reduction_mk_ofGL_map {γ : GL (Fin 2) R}
    (h : HasGoodReduction R (mk (ofGL (Matrix.GeneralLinearGroup.map (algebraMap R K) γ)))) :
    h.reduction = mk (ofGL (Matrix.GeneralLinearGroup.map (residue R) γ)) := by
  have hF := HomogeneousLift.isNormalizedModel_ofGL_map (K := K) γ
  rw [h.reduction_eq_mk rfl hF]
  refine mk_eq_mk_of_forms_eq (funext fun i ↦ ?_)
  simp [Matrix.toMvPolynomial_map]

omit [FaithfulSMul R K] in
/-- The identity map has good reduction. -/
@[simp]
theorem hasGoodReduction_one : HasGoodReduction R (1 : RationalMap K) := by
  simpa using hasGoodReduction_mk_ofGL_map (K := K) (1 : GL (Fin 2) R)

/-- The reduction of the identity map is the identity map. -/
@[simp]
theorem HasGoodReduction.reduction_one (h : HasGoodReduction R (1 : RationalMap K)) :
    h.reduction = 1 := by
  simpa using reduction_mk_ofGL_map (K := K) (γ := (1 : GL (Fin 2) R)) (by simp)

/-- **Good reduction is preserved by iteration.** -/
theorem HasGoodReduction.pow (hf : HasGoodReduction R f) (n : ℕ) : HasGoodReduction R (f ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => exact pow_succ f n ▸ ih.mul hf

/-- **Reduction commutes with iteration.** -/
@[simp]
theorem HasGoodReduction.reduction_pow (hf : HasGoodReduction R f) (n : ℕ) :
    (hf.pow n).reduction = hf.reduction ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, ← ih, ← reduction_mul]

/-! ### Constant maps -/

omit [FaithfulSMul R K] in
/-- The constant map at a primitive integral vector has good reduction. -/
theorem hasGoodReduction_mk_ofConst {y : Fin 2 → R} {i : Fin 2} (hi : IsUnit (y i)) :
    HasGoodReduction R (mk (ofConst (algebraMap R K ∘ y) hi.algebraMap_comp_ne_zero)) :=
  (hasGoodReduction_iff R).mpr
    ⟨0, _, _, rfl, HomogeneousLift.isNormalizedModel_ofConst hi, by simp⟩

/-- The reduction of the constant map at a primitive integral vector is the constant map at its
residue. -/
theorem HasGoodReduction.reduction_mk_ofConst {y : Fin 2 → R} {i : Fin 2} (hi : IsUnit (y i))
    (h : HasGoodReduction R (mk (ofConst (algebraMap R K ∘ y) hi.algebraMap_comp_ne_zero))) :
    h.reduction = mk (ofConst (residue R ∘ y) hi.residue_comp_ne_zero) := by
  rw [h.reduction_eq_mk rfl (HomogeneousLift.isNormalizedModel_ofConst hi)]
  refine mk_eq_mk_of_forms_eq (funext fun i ↦ ?_)
  simp

/-! ### Polynomial maps -/

/-- **Good reduction of polynomial maps.** For a polynomial `p` with coefficients in `R`, the map
`z ↦ p(z)` has good reduction exactly when `p` is constant or its leading coefficient is a unit. -/
@[simp]
theorem hasGoodReduction_ofPolynomial_map_iff {p : R[X]} :
    HasGoodReduction R (ofPolynomial (p.map (algebraMap R K))) ↔
      IsUnit p.leadingCoeff ∨ p.natDegree = 0 := by
  have hp := Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K) p
  rw [← mk_ofPolynomial,
    (HomogeneousLift.isNormalizedModel_ofPolynomial_map hp).hasGoodReduction_mk_iff, hp,
    Polynomial.binaryResultant_toTupleMvPolynomial]
  rcases eq_or_ne p.natDegree 0 with h | h
  · simp [h]
  · simp [isUnit_pow_iff h, h]

/-- The reduction of the polynomial map `z ↦ p(z)` is the map of the reduction of `p`. -/
@[simp]
theorem HasGoodReduction.reduction_ofPolynomial_map {p : R[X]}
    (h : HasGoodReduction R (ofPolynomial (p.map (algebraMap R K)))) :
    h.reduction = ofPolynomial (p.map (residue R)) := by
  have hF := HomogeneousLift.isNormalizedModel_ofPolynomial_map (K := K) (p := p)
    (Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K) p)
  have hp := Polynomial.natDegree_map_eq_iff.mpr <|
    (hasGoodReduction_ofPolynomial_map_iff.mp h).imp_left (residue_ne_zero_iff_isUnit _).mpr
  rw [h.reduction_eq_mk (mk_ofPolynomial _) hF, ← mk_ofPolynomial (p.map (residue R))]
  refine mk_eq_mk_of_forms_eq (funext fun i ↦ ?_)
  rw [HomogeneousLift.IsNormalizedModel.forms_reduction, HomogeneousLift.forms_ofPolynomial,
    Polynomial.toTupleMvPolynomial_map hp]

end IsLocalRing

/-- Over a valuation ring, every constant map has good reduction. -/
theorem hasGoodReduction_of_degree_eq_zero [IsDomain R] [ValuationRing R] [IsFractionRing R K]
    {f : RationalMap K} (hf : f.degree = 0) : HasGoodReduction R f := by
  obtain ⟨F, P, hFf, hF⟩ := f.exists_isNormalizedModel R
  rw [← hFf, hF.hasGoodReduction_mk_iff]
  simp [hf]

/-- **Reduction commutes with evaluation.** Over a valuation ring `R` with fraction field `K`, if
`f` has good reduction then the value of its reduction at the reduction of `x` is the reduction of
`f(x)`, for every `x ∈ ℙ¹(K)`. -/
@[simp]
theorem HasGoodReduction.toEnd_reduction_reduction [IsDomain R] [ValuationRing R]
    [IsFractionRing R K] {f : RationalMap K} (h : HasGoodReduction R f) (x : ℙ K (Fin 2 → K)) :
    toEnd h.reduction (Projectivization.reduction R x) =
      Projectivization.reduction R (toEnd f x) := by
  obtain ⟨d, F, P, rfl, hF, hP⟩ := (hasGoodReduction_iff R).mp h
  obtain ⟨y, i, hi, rfl⟩ := Projectivization.exists_isUnit_mk_algebraMap_comp_eq (R := R) x
  obtain ⟨j, hj⟩ := hF.exists_isUnit_eval hP hi
  rw [Projectivization.reduction_mk hi, h.reduction_eq_mk rfl hF, toEnd_mk, toEnd_mk,
    Projectivization.reduction_mk_of_eq _ (y := fun l ↦ MvPolynomial.eval y (P l)) hj
      (hF.eval_algebraMap_comp y).symm]
  congr 1
  exact hF.eval_reduction_residue_comp hP y

/-- Reduction of points is a semiconjugacy from a map with good reduction to its reduction. -/
theorem HasGoodReduction.semiconj_reduction [IsDomain R] [ValuationRing R] [IsFractionRing R K]
    {f : RationalMap K} (h : HasGoodReduction R f) :
    Function.Semiconj (Projectivization.reduction R) (toEnd f) (toEnd h.reduction) :=
  fun x ↦ (h.toEnd_reduction_reduction x).symm

end RationalMap

end TauCeti
