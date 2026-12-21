/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.SectionRing.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap

/-!
# Section rings twisted by an automorphism and a multiplier

Let `F / k` be an algebraic function field, `σ` a `k`-automorphism of `F` and `u ∈ Fˣ`. For
divisors `D` and `D'` with `D' = σ • D - div u`, the map `f ↦ uⁿ σ(f)` carries `L(nD)` into
`L(nD')` for every `n`, and these maps are multiplicative: `uᵐ σ(f) · uⁿ σ(g) = uᵐ⁺ⁿ σ(fg)`. So
they assemble into a graded `k`-algebra map of section rings `⨁ₙ L(nD) → ⨁ₙ L(nD')`, which on
`F[X]` is `∑ fₙ Xⁿ ↦ ∑ uⁿ σ(fₙ) Xⁿ`. In degree one it is the linear map `f ↦ u σ(f)` from `L(D)`
to `L(D')`, and it is compatible with the graded lifts `Sym_k L(D) → ⨁ₙ L(nD)` and
`Sym_k L(D') → ⨁ₙ L(nD')`. When the section rings are generated in degree one these lifts are
surjective, presenting the section rings as quotients of the symmetric algebras.

Two cases motivate the construction. For `σ = 1`, it is the isomorphism of section rings of the
linearly equivalent divisors `D` and `D - div u`. For `D' = D`, that is `σ • D - D = div u`, it is
an automorphism of the section ring of `D`, through which `σ` acts on `Proj` of the section ring.
When moreover `D` is positive and its section ring is generated in degree one, this `Proj` is the
model of the curve embedded by the complete linear system of `D`, and the degree-one map is the
linear map by which `σ` acts on that projective space. For a canonical divisor `D = W` and the
multiplier `c(σ)` of a nonzero differential the degree-`n` maps are the pluricanonical
representations (`TauCeti.pluricanonicalRepresentation`).

On homogeneous localizations, the twist is `σ` itself: under the identification of the
homogeneous localization at a nonzero homogeneous element with a ring of functions of `F`
(`TauCeti.Divisor.sectionRingAwayEquiv`), the induced map of homogeneous localizations sends
`g / fʳ` to `σ (g / fʳ)`, since the multipliers cancel in degree zero.

## Main definitions

* `TauCeti.Divisor.sectionRingTwist hF σ u hD`: the `k`-algebra map
  `⨁ₙ L(nD) → ⨁ₙ L(nD')`, `∑ fₙ Xⁿ ↦ ∑ uⁿ σ(fₙ) Xⁿ`.
* `TauCeti.Divisor.sectionRingTwistGraded hF σ u hD`: the same map as a graded ring
  homomorphism.
* `TauCeti.Divisor.riemannRochSpaceTwist hF σ u hD`: the linear map `f ↦ u σ(f)` from `L(D)` to
  `L(D')`.
* `TauCeti.Divisor.riemannRochSpaceTwistEquiv hF σ u hD`: the same map as a linear equivalence,
  with inverse `f ↦ σ⁻¹(u⁻¹ f)`.

## Main results

* `TauCeti.Divisor.mul_pow_apply_mem_riemannRochSpace_nsmul`: `uⁿ σ(f) ∈ L(nD')` for
  `f ∈ L(nD)`.
* `TauCeti.Divisor.coeff_sectionRingTwist`: the twist acts on the `n`-th coefficient by
  `f ↦ uⁿ σ(f)`.
* `TauCeti.Divisor.coe_sectionRingTwist_of_coe_eq_monomial`: the twist sends the monomial `f Xⁿ`
  to `uⁿ σ(f) Xⁿ`.
* `TauCeti.Divisor.sectionRingTwistGraded_comp_gradedLift`: in degree one the twist is
  `TauCeti.Divisor.riemannRochSpaceTwist`, compatibly with the graded lifts
  `Sym_k L(D) → ⨁ₙ L(nD)` and `Sym_k L(D') → ⨁ₙ L(nD')`.
* `TauCeti.Divisor.sectionRingTwist_inv_sectionRingTwist` and
  `TauCeti.Divisor.sectionRingTwist_sectionRingTwist_inv`: the twist by `σ⁻¹` and `(σ⁻¹ u)⁻¹`
  is inverse to the twist by `σ` and `u`, for `D = σ⁻¹ • D' - div ((σ⁻¹ u)⁻¹)`
  (`TauCeti.Divisor.eq_inv_smul_sub_principal`).
* `TauCeti.Divisor.coe_sectionRingAwayEquiv_awayMap_sectionRingTwistGraded`: on homogeneous
  localizations the twist is `σ`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.4 (Riemann–Roch spaces) and Section III.5 (automorphisms acting on divisors).
* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, first Lemma (automorphisms act on a pluricanonical model by projective transformations).
-/

public section

open Polynomial HomogeneousLocalization

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Divisor

variable (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) (u : Fˣ) {D D' : Divisor k F}
  (hD : D' = σ • D - principal hF u)

include hD in
/-- **The twist preserves Riemann–Roch spaces**: if `D' = σ • D - div u`, then `uⁿ σ(f) ∈ L(nD')`
for every `f ∈ L(nD)`. -/
theorem mul_pow_apply_mem_riemannRochSpace_nsmul (n : ℕ) {f : F}
    (hf : f ∈ riemannRochSpace (n • D)) : (u : F) ^ n * σ f ∈ riemannRochSpace (n • D') := by
  have h := mul_mem_riemannRochSpace_sub_principal hF (u ^ n)
    ((mem_riemannRochSpace_smul_iff σ (n • D)).mpr hf)
  rwa [← zpow_natCast, principal_zpow, natCast_zsmul, smul_comm σ n D, ← smul_sub, ← hD,
    zpow_natCast, Units.val_pow_eq_pow_val] at h

/-- **The section ring twisted by `σ` and `u`**: for `D' = σ • D - div u`, the `k`-algebra map
`⨁ₙ L(nD) → ⨁ₙ L(nD')`, `∑ fₙ Xⁿ ↦ ∑ uⁿ σ(fₙ) Xⁿ` (`TauCeti.Divisor.coeff_sectionRingTwist`). On
`F[X]` it is the coefficientwise action of `σ` followed by the substitution `X ↦ u X`. -/
noncomputable def sectionRingTwist : sectionRing D →ₐ[k] sectionRing D' :=
  ((((aeval (C (u : F) * X)).restrictScalars k).comp (mapAlgHom σ.toAlgHom)).comp
    (sectionRing D).val).codRestrict (sectionRing D') fun p ↦
    mem_coeffSubalgebra_iff.mpr fun n ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← comp_eq_aeval,
        comp_C_mul_X_coeff, coe_mapAlgHom, coeff_map, mul_comm]
      exact mul_pow_apply_mem_riemannRochSpace_nsmul hF σ u hD n
        (mem_coeffSubalgebra_iff.mp p.property n)

/-- The twisted section ring map acts on the `n`-th coefficient by `f ↦ uⁿ σ(f)`. -/
@[simp]
theorem coeff_sectionRingTwist (p : sectionRing D) (n : ℕ) :
    ((sectionRingTwist hF σ u hD p : sectionRing D') : F[X]).coeff n =
      (u : F) ^ n * σ ((p : F[X]).coeff n) := by
  rw [sectionRingTwist, AlgHom.coe_codRestrict, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, ← comp_eq_aeval, comp_C_mul_X_coeff, coe_mapAlgHom, coeff_map,
    mul_comm, Subalgebra.coe_val, AlgEquiv.toAlgHom_toRingHom, RingHom.coe_coe]

/-- The twisted section ring map sends the monomial `f Xⁿ` to `uⁿ σ(f) Xⁿ`. -/
theorem coe_sectionRingTwist_of_coe_eq_monomial {p : sectionRing D} {n : ℕ} {f : F}
    (hp : (p : F[X]) = monomial n f) :
    ((sectionRingTwist hF σ u hD p : sectionRing D') : F[X]) = monomial n ((u : F) ^ n * σ f) := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ ?_)
  rw [coeff_sectionRingTwist, hp, coeff_monomial_apply, coeff_monomial_apply]
  split_ifs with hnm
  · rw [hnm]
  · rw [map_zero, mul_zero]

/-- The twisted section ring map preserves degrees. -/
theorem sectionRingTwist_mem_sectionRingGrade {n : ℕ} {p : sectionRing D}
    (hp : p ∈ sectionRingGrade D n) :
    sectionRingTwist hF σ u hD p ∈ sectionRingGrade D' n := by
  refine coeffSubalgebra.mem_grade_iff_monomial_coeff.mpr ?_
  rw [coe_sectionRingTwist_of_coe_eq_monomial hF σ u hD
    (coeffSubalgebra.mem_grade_iff_monomial_coeff.mp hp).symm, coeff_monomial_same]

/-- The twisted section ring map as a homomorphism of graded rings
`⨁ₙ L(nD) →+*ᵍ ⨁ₙ L(nD')`. -/
noncomputable def sectionRingTwistGraded : sectionRingGrade D →+*ᵍ sectionRingGrade D' where
  __ := (sectionRingTwist hF σ u hD).toRingHom
  map_mem hp := sectionRingTwist_mem_sectionRingGrade hF σ u hD hp

@[simp]
theorem sectionRingTwistGraded_apply (p : sectionRing D) :
    sectionRingTwistGraded hF σ u hD p = sectionRingTwist hF σ u hD p := (rfl)

/-- **The twist in degree one as a linear equivalence** `L(D) ≃ L(D')`, `f ↦ u σ(f)`: the
isomorphism `L(D) ≃ L(σ • D)` induced by `σ`, followed by multiplication by `u`, which identifies
`L(σ • D)` with `L(σ • D - div u) = L(D')`. Its inverse is `f ↦ σ⁻¹(u⁻¹ f)`. -/
noncomputable def riemannRochSpaceTwistEquiv : riemannRochSpace D ≃ₗ[k] riemannRochSpace D' :=
  (riemannRochSpaceEquivSmul σ D).trans ((riemannRochSpaceEquivSubPrincipal hF u (σ • D)).trans
    (LinearEquiv.ofEq _ _ (congrArg riemannRochSpace hD.symm)))

/-- The degree-one twist sends `f` to `u σ(f)`. -/
@[simp]
theorem coe_riemannRochSpaceTwistEquiv_apply (f : riemannRochSpace D) :
    (riemannRochSpaceTwistEquiv hF σ u hD f : F) = u * σ f := by
  simp [riemannRochSpaceTwistEquiv]

/-- The inverse of the degree-one twist sends `f` to `σ⁻¹(u⁻¹ f)`. -/
@[simp]
theorem coe_riemannRochSpaceTwistEquiv_symm_apply (f : riemannRochSpace D') :
    ((riemannRochSpaceTwistEquiv hF σ u hD).symm f : F) = σ.symm ((u : F)⁻¹ * f) := by
  obtain ⟨g, rfl⟩ := (riemannRochSpaceTwistEquiv hF σ u hD).surjective f
  rw [LinearEquiv.symm_apply_apply, coe_riemannRochSpaceTwistEquiv_apply,
    inv_mul_cancel_left₀ u.ne_zero, AlgEquiv.symm_apply_apply]

/-- **The twist in degree one**: for `D' = σ • D - div u`, the `k`-linear map
`f ↦ u σ(f)` from `L(D)` to `L(D')`. -/
noncomputable def riemannRochSpaceTwist : riemannRochSpace D →ₗ[k] riemannRochSpace D' :=
  (riemannRochSpaceTwistEquiv hF σ u hD).toLinearMap

@[simp]
theorem riemannRochSpaceTwistEquiv_toLinearMap :
    (riemannRochSpaceTwistEquiv hF σ u hD).toLinearMap = riemannRochSpaceTwist hF σ u hD :=
  (rfl)

@[simp]
theorem coe_riemannRochSpaceTwist_apply (f : riemannRochSpace D) :
    (riemannRochSpaceTwist hF σ u hD f : F) = u * σ f :=
  coe_riemannRochSpaceTwistEquiv_apply hF σ u hD f

/-- The twisted section ring map sends the element `s X` of degree one to `u σ(s) X`. -/
@[simp]
theorem sectionRingTwist_monomialDegreeOne {s : F} (hs : s ∈ riemannRochSpace D) :
    sectionRingTwist hF σ u hD (monomialDegreeOne hs) =
      monomialDegreeOne (riemannRochSpaceTwist hF σ u hD ⟨s, hs⟩).property :=
  Subtype.ext <| by
    rw [coe_sectionRingTwist_of_coe_eq_monomial hF σ u hD (coe_monomialDegreeOne hs),
      coe_monomialDegreeOne, coe_riemannRochSpaceTwist_apply, pow_one]

/-- **The twist is compatible with generation in degree one**: the graded lift
`Sym_k L(D) → ⨁ₙ L(nD)` followed by the twisted section ring map is the map of symmetric algebras
induced by `f ↦ u σ(f)` followed by the graded lift `Sym_k L(D') → ⨁ₙ L(nD')`. -/
theorem sectionRingTwistGraded_comp_gradedLift :
    (sectionRingTwistGraded hF σ u hD).comp
        (SymmetricAlgebra.gradedLift k (sectionRingGrade D)
          (sectionRingGradeOneEquiv D).toLinearMap) =
      (SymmetricAlgebra.gradedLift k (sectionRingGrade D')
          (sectionRingGradeOneEquiv D').toLinearMap).comp
        (SymmetricAlgebra.gradedMap k (riemannRochSpaceTwist hF σ u hD)) := by
  -- Both sides are `k`-algebra maps out of `Sym_k L(D)`, determined on the generators.
  have h : (sectionRingTwist hF σ u hD).comp
      (SymmetricAlgebra.lift ((sectionRingGrade D 1).subtype ∘ₗ
        (sectionRingGradeOneEquiv D).toLinearMap)) =
      (SymmetricAlgebra.lift ((sectionRingGrade D' 1).subtype ∘ₗ
        (sectionRingGradeOneEquiv D').toLinearMap)).comp
        (SymmetricAlgebra.map k (riemannRochSpaceTwist hF σ u hD)) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun f ↦ by
      simp)
  refine GradedRingHom.ext fun a ↦ ?_
  simpa only [GradedRingHom.comp_apply, sectionRingTwistGraded_apply, AlgHom.comp_apply,
    SymmetricAlgebra.gradedLift_apply, SymmetricAlgebra.gradedMap_apply] using
    congr($h a)

include hD in
/-- **The inverse twist**: if `D' = σ • D - div u`, then `D = σ⁻¹ • D' - div ((σ⁻¹ u)⁻¹)`, so the
twist by `σ⁻¹` and `(σ⁻¹ u)⁻¹` goes back from `D'` to `D`. -/
theorem eq_inv_smul_sub_principal :
    D = σ⁻¹ • D' - principal hF (Units.map ((σ⁻¹ : F ≃ₐ[k] F) : F →* F) u)⁻¹ := by
  rw [hD, principal_inv, principal_smul, smul_sub, inv_smul_smul, sub_neg_eq_add, sub_add_cancel]

/-- Elements of a section ring with the same coefficients are equal. -/
private theorem sectionRing_ext {E : Divisor k F} {p q : sectionRing E}
    (h : ∀ n, (p : F[X]).coeff n = (q : F[X]).coeff n) : p = q :=
  Subtype.ext (AddMonoidAlgebra.coeff_injective (Finsupp.ext h))

/-- Twisting by `σ⁻¹` and `(σ⁻¹ u)⁻¹` undoes the twist by `σ` and `u`. -/
@[simp]
theorem sectionRingTwist_inv_sectionRingTwist (p : sectionRing D) :
    sectionRingTwist hF σ⁻¹ (Units.map ((σ⁻¹ : F ≃ₐ[k] F) : F →* F) u)⁻¹
      (eq_inv_smul_sub_principal hF σ u hD)
      (sectionRingTwist hF σ u hD p) = p := by
  refine sectionRing_ext fun n ↦ ?_
  simp only [coeff_sectionRingTwist, Units.coe_map, Units.val_inv_eq_inv_val, MonoidHom.coe_ofClass,
    AlgEquiv.aut_inv, map_mul, map_pow, AlgEquiv.symm_apply_apply, ← mul_assoc,
    ← mul_pow, inv_mul_cancel₀ (σ.symm.injective.ne_iff.mpr u.ne_zero |>.trans_eq (map_zero _)),
    one_pow, one_mul]

/-- Twisting by `σ` and `u` undoes the twist by `σ⁻¹` and `(σ⁻¹ u)⁻¹`. -/
@[simp]
theorem sectionRingTwist_sectionRingTwist_inv (p : sectionRing D') :
    sectionRingTwist hF σ u hD (sectionRingTwist hF σ⁻¹ (Units.map ((σ⁻¹ : F ≃ₐ[k] F) : F →* F) u)⁻¹
      (eq_inv_smul_sub_principal hF σ u hD) p) = p := by
  refine sectionRing_ext fun n ↦ ?_
  simp only [coeff_sectionRingTwist, Units.coe_map, Units.val_inv_eq_inv_val, MonoidHom.coe_ofClass,
    AlgEquiv.aut_inv, map_mul, map_pow, map_inv₀, AlgEquiv.apply_symm_apply, ← mul_assoc,
    ← mul_pow, mul_inv_cancel₀ u.ne_zero, one_pow, one_mul]

variable {hF σ u hD}

/-- **On homogeneous localizations the twist is `σ`**: for a nonzero homogeneous element `f Xⁿ`
of the section ring of `D`, the map of homogeneous localizations induced by the twist sends the
function `g / fʳ` of `TauCeti.Divisor.sectionRingAwayEquiv` to `σ (g / fʳ)`. -/
theorem coe_sectionRingAwayEquiv_awayMap_sectionRingTwistGraded {n : ℕ} {f : sectionRing D}
    (hf : f ∈ sectionRingGrade D n) (hf0 : f ≠ 0)
    (hf' : sectionRingTwistGraded hF σ u hD f ∈ sectionRingGrade D' n)
    (hf0' : sectionRingTwistGraded hF σ u hD f ≠ 0) (w : Away (sectionRingGrade D) f) :
    (sectionRingAwayEquiv hF hf' hf0' (Away.map (sectionRingTwistGraded hF σ u hD) f w) : F) =
      σ (sectionRingAwayEquiv hF hf hf0 w) := by
  obtain ⟨r, g, hg, rfl⟩ := Away.mk_surjective _ hf w
  rw [Away.map_mk, sectionRingAwayEquiv_mk]
  simp only [sectionRingTwistGraded_apply, coeff_sectionRingTwist, sectionRingAwayEquiv_mk,
    map_mul, map_inv₀, map_pow, mul_pow, smul_eq_mul, pow_mul]
  have hu : ((u : F) ^ n) ^ r ≠ 0 := pow_ne_zero _ (pow_ne_zero _ u.ne_zero)
  field_simp
  ring

end Divisor

end TauCeti
