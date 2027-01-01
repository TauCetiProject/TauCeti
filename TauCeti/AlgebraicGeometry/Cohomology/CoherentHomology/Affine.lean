/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.CoherentHomology
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.RingTheory.QuotSMulTop

/-!
# Coherent homology of an affine scheme

Let `Y` be an affine scheme over a commutative ring `O` with fraction field `K`, and let `F` be a
sheaf of modules on `Y` whose Serre-dual coefficient `Hom(F, Ωᵈ_{Y/O})` is quasi-coherent, for
instance a finite locally free `F`. This file computes the coherent homology
`H_i(Y, F ⊗ O/(a)) = Hom_O(Hⁱ(Y, Hom(F, Ωᵈ_{Y/O}) ⊗ O/(a)), K/O)` of `Y`:

* it vanishes in positive degrees, by Serre's vanishing theorem for the quasi-coherent sheaf
  `Hom(F, Ωᵈ_{Y/O})/a` on the affine scheme `Y`;
* in degree zero it is the Matlis dual of `Γ(Y, Hom(F, Ωᵈ_{Y/O}))/a`, because on an affine scheme
  reduction identifies `H⁰(Y, M/aM)` with `Γ(Y, M)/aΓ(Y, M)` for quasi-coherent `M`.

For `Y = Spec O`, `d = 0` and `F = 𝒪`, the Serre-dual coefficient `Hom(𝒪, Ω⁰)` is `𝒪`, and the
Matlis self-duality of `O/(a)` for `a ≠ 0` gives `H_0(Spec O, O/(a)) ≃ O/(a)`. For a discrete
valuation ring `O` with uniformizer `ϖ` and `a = ϖⁿ`, this is the statement that the homology of
the point with coefficients in `Aₙ = O/(ϖⁿ)` is `Aₙ`, the basic normalization of the coherent
homology of Calegari–Geraghty.

## Main results

* `CoherentHomology.subsingleton_of_isAffine`: on an affine scheme, coherent homology vanishes in
  positive degrees.
* `CoherentHomology.zeroEquivOfIsAffine`: on an affine scheme, `H_0(Y, F ⊗ O/(a))` is the Matlis
  dual of `Γ(Y, Hom(F, Ωᵈ_{Y/O}))/a`; `CoherentHomology.zeroEquivOfIsAffine_apply_mk` evaluates it
  on residue classes of global sections.
* `CoherentHomology.specUnitDualCoefficientSectionsEquiv`: `Γ(Spec O, Hom(𝒪, Ω⁰)) ≃ O`.
* `CoherentHomology.specUnitEquiv`: for `a ≠ 0`, `H_0(Spec O, 𝒪 ⊗ O/(a)) ≃ O/(a)`;
  `CoherentHomology.divQuotient_specUnitEquiv_apply` says that a functional `λ` goes to the class
  `x` with `x/a = λ(1)` modulo `O`, and `CoherentHomology.specUnitEquiv_symm_apply_apply`
  evaluates the inverse.

## References

* [F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018)], Section 7.2, pp. 395–396 (definition of the homology).
* The Stacks Project, Lemma 30.2.2, Tag 01XB (vanishing of higher cohomology of quasi-coherent
  modules on affine schemes).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry Pointwise
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules.CoherentHomology

universe u v

section Affine

variable {O : Type u} [CommRing O] (K : Type v) [CommRing K] [Algebra O K]
  {Y : Scheme.{u}} [Y.Over (Spec (.of O))] [IsAffine Y] (d : ℕ) (F : Y.Modules)
  [((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)).IsQuasicoherent]

/-- **Coherent homology of an affine scheme vanishes in positive degrees**, when the Serre-dual
coefficient `Hom(F, Ωᵈ_{Y/O})` is quasi-coherent. -/
theorem subsingleton_of_isAffine (a : O) {i : ℕ} (hi : 0 < i) :
    Subsingleton (CoherentHomology O K d F a i) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have := subsingleton_cohomology_succ_of_isAffine
    (((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
      (baseRingToGlobalSections O Y a)) i
  exact MatlisDual.instSubsingleton _ _ _

/-- **Degree-zero coherent homology of an affine scheme.** When the Serre-dual coefficient
`Hom(F, Ωᵈ_{Y/O})` is quasi-coherent, `H_0(Y, F ⊗ O/(a))` is the Matlis dual
`Hom_O(Γ(Y, Hom(F, Ωᵈ_{Y/O}))/a, K/O)` of the global sections reduced modulo `a`. -/
def zeroEquivOfIsAffine (a : O) :
    CoherentHomology O K d F a 0 ≃ₗ[O]
      MatlisDual O (K ⧸ LinearMap.range (Algebra.linearMap O K))
        (QuotSMulTop a Γ((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d), ⊤)) :=
  (MatlisDual.congr (cohomologyZeroScalarQuotientEquivOfIsAffine _ O a).symm).restrictScalars O

/-- Under `zeroEquivOfIsAffine`, a functional `λ` evaluates on the residue class of a global
section `s` of `Hom(F, Ωᵈ_{Y/O})` as `λ` does on the reduction modulo `a` of the class of `s`. -/
@[simp]
theorem zeroEquivOfIsAffine_apply_mk (a : O) (l : CoherentHomology O K d F a 0)
    (s : Γ((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d), ⊤)) :
    MatlisDual.equivLinearMap _ _ _ (zeroEquivOfIsAffine K d F a l) (Submodule.Quotient.mk s) =
      MatlisDual.equivLinearMap _ _ _ l
        (cohomologyMap (cokernel.π (((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)
          ).globalSectionsSmul (baseRingToGlobalSections O Y a))) 0
          ((cohomologyZeroEquiv _).symm s)) := by
  rw [zeroEquivOfIsAffine, LinearEquiv.restrictScalars_apply, MatlisDual.congr_apply,
    cohomologyZeroScalarQuotientEquivOfIsAffine_symm_mk]

/-- Under the inverse of `zeroEquivOfIsAffine`, the functional attached to `φ` evaluates on the
reduction modulo `a` of the class of a global section `s` of `Hom(F, Ωᵈ_{Y/O})` as `φ` does on the
residue class of `s`. -/
@[simp]
theorem zeroEquivOfIsAffine_symm_apply_apply (a : O)
    (φ : MatlisDual O (K ⧸ LinearMap.range (Algebra.linearMap O K))
      (QuotSMulTop a Γ((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d), ⊤)))
    (s : Γ((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d), ⊤)) :
    MatlisDual.equivLinearMap _ _ _ ((zeroEquivOfIsAffine K d F a).symm φ)
        (cohomologyMap (cokernel.π (((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)
          ).globalSectionsSmul (baseRingToGlobalSections O Y a))) 0
          ((cohomologyZeroEquiv _).symm s)) =
      MatlisDual.equivLinearMap _ _ _ φ (Submodule.Quotient.mk s) := by
  rw [← zeroEquivOfIsAffine_apply_mk, LinearEquiv.apply_symm_apply]

end Affine

section Spec

variable {O : Type u} [CommRing O] (K : Type v) [Field K] [Algebra O K] [IsFractionRing O K]

/-- On `Spec O` over itself, the Serre-dual coefficient `Hom(𝒪, Ω⁰)` of the structure sheaf is
the structure sheaf, through `Ω⁰ ≅ 𝒪` and `Hom(𝒪, M) ≅ M`. -/
private def specUnitDualCoefficientIso :
    𝟙_ (Spec (.of O)).Modules ≅
      (ihom (𝟙_ (Spec (.of O)).Modules)).obj
        (differentialForms O (Spec (.of O) ↘ Spec (.of O)) 0) :=
  (differentialFormsZeroIso O (Spec (.of O) ↘ Spec (.of O))).symm ≪≫
    unitNatIso.app (differentialForms O (Spec (.of O) ↘ Spec (.of O)) 0)

/-- The global sections of the Serre-dual coefficient `Hom(𝒪, Ω⁰)` on `Spec O` are `O`, through
`Ω⁰ ≅ 𝒪`, `Hom(𝒪, M) ≅ M` and `Γ(Spec O, 𝒪) ≅ O`. -/
def specUnitDualCoefficientSectionsEquiv :
    Γ((ihom (𝟙_ (Spec (.of O)).Modules)).obj
      (differentialForms O (Spec (.of O) ↘ Spec (.of O)) 0), ⊤) ≃ₗ[O] O where
  -- The sections of `𝟙_` are the global functions by definition, so the two equivalences compose.
  __ := (sectionsLinearEquiv (specUnitDualCoefficientIso (O := O)).symm ⊤).toAddEquiv.trans
    (Scheme.ΓSpecIso (.of O)).commRingCatIsoToRingEquiv.toAddEquiv
  map_smul' r s := by
    rw [base_smul_globalSections,
      TauCeti.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_Spec_apply,
      Algebra.algebraMap_self_apply, RingHom.id_apply]
    -- By definition the composite sends `s` to `(ΓSpecIso O).hom (e s)`, where `e` is the
    -- `Γ(Spec O, ⊤)`-linear equivalence on sections and `e s`, a section of `𝟙_`, is read as a
    -- global function.
    change (Scheme.ΓSpecIso (.of O)).hom
        (sectionsLinearEquiv (specUnitDualCoefficientIso (O := O)).symm ⊤ (_ • s)) =
      r * (Scheme.ΓSpecIso (.of O)).hom
        (sectionsLinearEquiv (specUnitDualCoefficientIso (O := O)).symm ⊤ s)
    rw [LinearEquiv.map_smul]
    -- `Γ(Spec O, ⊤)` acts on the sections of `𝟙_` by multiplication. These sections are global
    -- functions only after unfolding `𝟙_`, which `rw` does not see through, so `map_mul` is
    -- applied as a term.
    refine (map_mul (Scheme.ΓSpecIso (.of O)).hom.hom _ _).trans ?_
    -- `algebraMap O Γ(Spec O, ⊤)` is `(ΓSpecIso O).inv` by definition (`Scheme.ΓSpecIso_inv`).
    exact congrArg (· * _) (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of O)) r)

/-- `specUnitDualCoefficientSectionsEquiv` sends a section to the function it corresponds to. -/
theorem specUnitDualCoefficientSectionsEquiv_apply
    (s : Γ((ihom (𝟙_ (Spec (.of O)).Modules)).obj
      (differentialForms O (Spec (.of O) ↘ Spec (.of O)) 0), ⊤)) :
    specUnitDualCoefficientSectionsEquiv s = (Scheme.ΓSpecIso (.of O)).hom
      (((unitNatIso.app (differentialForms O (Spec (.of O) ↘ Spec (.of O)) 0)).inv ≫
        (differentialFormsZeroIso O (Spec (.of O) ↘ Spec (.of O))).hom).app ⊤ s) := by
  -- By definition the composite sends `s` to `(ΓSpecIso O).hom (e s)`, where `e` is the
  -- equivalence on sections and `e s`, a section of `𝟙_`, is read as a global function.
  change (Scheme.ΓSpecIso (.of O)).hom
    (sectionsLinearEquiv (specUnitDualCoefficientIso (O := O)).symm ⊤ s) = _
  rw [sectionsLinearEquiv_apply, Iso.symm_hom, specUnitDualCoefficientIso, Iso.trans_inv,
    Iso.symm_inv]

/-- The inverse of `specUnitDualCoefficientSectionsEquiv` sends a function to the corresponding
section. -/
theorem specUnitDualCoefficientSectionsEquiv_symm_apply (r : O) :
    specUnitDualCoefficientSectionsEquiv.symm r =
      ((differentialFormsZeroIso O (Spec (.of O) ↘ Spec (.of O))).inv ≫
        (unitNatIso.app (differentialForms O (Spec (.of O) ↘ Spec (.of O)) 0)).hom).app ⊤
          ((Scheme.ΓSpecIso (.of O)).inv r) := by
  have h := sectionsLinearEquiv_symm_apply (specUnitDualCoefficientIso (O := O)).symm ⊤
    ((Scheme.ΓSpecIso (.of O)).inv r)
  rw [Iso.symm_inv, specUnitDualCoefficientIso, Iso.trans_hom, Iso.symm_hom] at h
  -- By definition the inverse of the composite sends `r` to `e.symm ((ΓSpecIso O).inv r)`, where
  -- `e` is the equivalence on sections, so this is `h`. The global function
  -- `(ΓSpecIso O).inv r` is a section of `𝟙_` only after unfolding `𝟙_`, which `rw` does not see
  -- through, so `h` is used by `exact` rather than rewritten into the goal.
  exact h

/-- `O/(a)` is the reduction modulo `a` of the global sections of `Hom(𝒪, Ω⁰)` on `Spec O`. -/
private def quotientEquivQuotSMulTop (a : O) :
    (O ⧸ Ideal.span {a}) ≃ₗ[O] QuotSMulTop a Γ((ihom (𝟙_ (Spec (.of O)).Modules)).obj
      (differentialForms O (Spec (.of O) ↘ Spec (.of O)) 0), ⊤) :=
  (QuotSMulTop.equivQuotSpanSingleton a).symm.trans
    (QuotSMulTop.congr a (specUnitDualCoefficientSectionsEquiv (O := O)).symm)

private theorem quotientEquivQuotSMulTop_mk (a r : O) :
    quotientEquivQuotSMulTop a (Ideal.Quotient.mk _ r) =
      Submodule.Quotient.mk (specUnitDualCoefficientSectionsEquiv.symm r) := by
  rw [quotientEquivQuotSMulTop, LinearEquiv.trans_apply,
    QuotSMulTop.equivQuotSpanSingleton_symm_mk, ← Ideal.Quotient.mk_eq_mk, QuotSMulTop.congr,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]

private theorem quotientEquivQuotSMulTop_symm_mk (a : O)
    (s : Γ((ihom (𝟙_ (Spec (.of O)).Modules)).obj
      (differentialForms O (Spec (.of O) ↘ Spec (.of O)) 0), ⊤)) :
    (quotientEquivQuotSMulTop a).symm (Submodule.Quotient.mk s) =
      Ideal.Quotient.mk _ (specUnitDualCoefficientSectionsEquiv s) := by
  rw [LinearEquiv.symm_apply_eq, quotientEquivQuotSMulTop_mk, LinearEquiv.symm_apply_apply]

/-- **The coherent homology of the point.** For `a ≠ 0`, the degree-zero coherent homology
`H_0(Spec O, 𝒪 ⊗ O/(a))` of `Spec O` over itself, in relative dimension `0`, is `O/(a)`: it is the
Matlis dual of `Γ(Spec O, Hom(𝒪, Ω⁰))/a = O/(a)`, which is self-dual. For a discrete valuation
ring `O` and `a = ϖⁿ` this is `H_0(Spec O, Aₙ) ≃ Aₙ`. -/
def specUnitEquiv {a : O} (ha : a ≠ 0) :
    CoherentHomology O K 0 (𝟙_ (Spec (.of O)).Modules) a 0 ≃ₗ[O] O ⧸ Ideal.span {a} :=
  (zeroEquivOfIsAffine K 0 _ a).trans <|
    ((MatlisDual.congr (quotientEquivQuotSMulTop a)).restrictScalars O).trans
      ((IsDiscreteValuationRing.quotientEquivMatlisDual ha).symm.restrictScalars O)

/-- `specUnitEquiv` sends a functional `λ` to the class `x ∈ O/(a)` with `x/a = λ(1)` modulo `O`,
where `1` is the reduction modulo `a` of the class of the global section of `Hom(𝒪, Ω⁰)`
corresponding to the function `1` on `Spec O`. -/
@[simp]
theorem divQuotient_specUnitEquiv_apply {a : O} (ha : a ≠ 0)
    (l : CoherentHomology O K 0 (𝟙_ (Spec (.of O)).Modules) a 0) :
    divQuotient a (specUnitEquiv K ha l) =
      MatlisDual.equivLinearMap _ _ _ l
        (cohomologyMap (cokernel.π (((ihom (𝟙_ (Spec (.of O)).Modules)).obj
          (differentialForms O (Spec (.of O) ↘ Spec (.of O)) 0)).globalSectionsSmul
            (baseRingToGlobalSections O (Spec (.of O)) a))) 0
          ((cohomologyZeroEquiv _).symm (specUnitDualCoefficientSectionsEquiv.symm 1))) := by
  have h : quotientEquivQuotSMulTop a 1 =
      Submodule.Quotient.mk (specUnitDualCoefficientSectionsEquiv.symm 1) := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {a})), quotientEquivQuotSMulTop_mk]
  simp [specUnitEquiv, h]

/-- The inverse of `specUnitEquiv` sends a class `x ∈ O/(a)` to the functional whose value on the
reduction modulo `a` of the class of a global section `s` of `Hom(𝒪, Ω⁰)` is `rx/a` modulo `O`,
where `r ∈ O` is the function corresponding to `s`. -/
@[simp]
theorem specUnitEquiv_symm_apply_apply {a : O} (ha : a ≠ 0) (x : O ⧸ Ideal.span {a})
    (s : Γ((ihom (𝟙_ (Spec (.of O)).Modules)).obj
      (differentialForms O (Spec (.of O) ↘ Spec (.of O)) 0), ⊤)) :
    MatlisDual.equivLinearMap _ _ _ ((specUnitEquiv K ha).symm x)
        (cohomologyMap (cokernel.π (((ihom (𝟙_ (Spec (.of O)).Modules)).obj
          (differentialForms O (Spec (.of O) ↘ Spec (.of O)) 0)).globalSectionsSmul
            (baseRingToGlobalSections O (Spec (.of O)) a))) 0
          ((cohomologyZeroEquiv _).symm s)) =
      divQuotient a (Ideal.Quotient.mk _ (specUnitDualCoefficientSectionsEquiv s) * x) := by
  simp [specUnitEquiv, quotientEquivQuotSMulTop_symm_mk]

end Spec

end AlgebraicGeometry.Scheme.Modules.CoherentHomology
