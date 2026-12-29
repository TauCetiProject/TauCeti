/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import TauCeti.Algebra.Polynomial.Splits
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Extension.ResidueField
import TauCeti.FieldTheory.FunctionField.AffineModel.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.Polynomial.Monic.Factorization
import TauCeti.RingTheory.Valuation.Root.Monic

/-!
# Kummer's theorem: places over a place, from a factorization modulo that place

Let `P` be a place of an algebraic function field `F / k`, let `F' / k'` be a finite extension of
`F / k`, and let `y : F'` be integral over the valuation ring `𝒪_P`, say `φ (y) = 0` for a monic
`φ ∈ 𝒪_P[X]` whose image in `F[X]` is the minimal polynomial of `y`.  Reducing `φ` modulo the
maximal ideal of `𝒪_P` gives a polynomial over the residue field `F_P`, and **each monic
irreducible factor `γ` of that reduction produces a place `P'` of `F' / k'` over `P`** at which
`γ (y)` vanishes and whose relative degree is at least `deg γ`; distinct factors produce distinct
places.  This is the unconditional half of Kummer's theorem, Stichtenoth, *Algebraic Function
Fields and Codes*, 2nd ed., Theorem 3.3.7.

The construction is direct.  A monic lift `g ∈ 𝒪_P[X]` of `γ` spans, together with the maximal
ideal of `𝒪_P`, an ideal of `𝒪_P[y]` whose quotient is `F_P[X] / (γ)`, a field; the ideal is
therefore proper, and it is nonzero because it contains a uniformizer of `P`.  Stichtenoth's
existence theorem for places dominates it by a place `P'` of `F'`.  The valuation ring of `P'`
then contains `𝒪_P`, so `P'` lies over `P`; and `g (y)` lies in the maximal ideal of `P'`, so the
residue of `y` is a root of `γ` in `F'_{P'}`.  Since `γ` is irreducible it is the minimal
polynomial of that residue over `F_P`, which both bounds the relative degree below by `deg γ` and
shows that `γ` is recovered from `P'` — whence the distinctness of the places attached to distinct
factors.

⚠ Kummer's theorem in this unconditional form **bounds** the splitting of `P` in `F'` but does not
determine it: the ramification indices are not computed and there may be places over `P` that no
factor of the reduction produces.  The complementary statement, that the places produced are all
of them with `e (P' ∣ P) = ε` the multiplicity of `γ` in the reduction and `f (P' ∣ P) = deg γ`,
needs the monogenicity hypothesis `𝒪'_P = 𝒪_P[y]` on the integral closure `𝒪'_P` of `𝒪_P` in
`F'` (Stichtenoth, Corollary 3.3.8).  Under that hypothesis it is proved in the last section, by
running the affine-model form of `TauCeti/FieldTheory/FunctionField/AffineModel/Kummer.lean` on
the local model `𝒪_P ⊆ 𝒪'_P`.  That model is a Dedekind domain with no separability hypothesis
(`TauCeti.integralClosure.isDedekindDomain`), and monogenicity makes it a finite `𝒪_P`-module and
its conductor trivial.  Unlike the affine-model form, only integrality of `y` at `P` is asked, not
at every place of a whole chart.

When `y` generates `F'` over `F` and the reduction of `φ` has no repeated factors, the splitting is
determined without monogenicity, by counting (Stichtenoth, Theorem 3.3.7): the relative degrees of
the places attached to the factors are at least their degrees, which add up to `[F' : F]`, so by
the fundamental inequality these places are all the places over `P`, each unramified with relative
degree the degree of its factor.

## Main definitions

* `TauCeti.Place.integersEval`: evaluation at `y : F'` of a polynomial over the valuation ring
  `𝒪_P` of a place `P` of `F / k`.
* `TauCeti.Place.restrictEquivNormalizedFactors`: under monogenicity, the places over `P` in
  bijection with the normalized irreducible factors of the reduction of `φ`.

## Main results

* `TauCeti.Place.exists_monic_map_residue_eq`: monic polynomials over the residue field `F_P` lift
  to monic polynomials over `𝒪_P`.
* `TauCeti.Place.exists_restrict_eq_of_irreducible_map_residue`: **Kummer's theorem** for a single
  irreducible factor (Stichtenoth, Theorem 3.3.7).
* `TauCeti.Place.associated_map_residue_of_valuation_lt_one` and
  `TauCeti.Place.map_residue_eq_of_valuation_lt_one`: a place over `P` sees at most one
  irreducible factor, which is what makes the places of distinct factors distinct.
* `TauCeti.Place.exists_injective_restrict_eq`: **Kummer's theorem**, packaged: an injective
  family of places over `P`, indexed by a family of monic irreducible factors of the reduction of
  `φ`, whose relative degrees are at least the degrees of the factors.
* `TauCeti.Place.splits_map_residue_of_forall_relativeDegree_eq_one`: if every place over `P` has
  relative degree one, the reduction of `φ` splits.
* `TauCeti.Place.exists_finset_card_eq_forall_exists_restrict_eq_valuation_sub_lt_one`: at a
  rational place, a separable split reduction of `φ` gives `deg φ` constants `a`, each with a
  place over `P` at which `y - a` vanishes.
* `TauCeti.Place.exists_restrict_eq_relativeDegree_eq_and_isSeparable`: for a generator `y` with
  squarefree reduction of `φ`, each separable irreducible factor `γ` of the reduction is attained by
  a place over `P` of relative degree exactly `deg γ` with separable residue field extension.
* `TauCeti.Place.exists_equiv_restrict_eq_of_prod_eq_map_residue` and
  `TauCeti.Place.ramificationIdx_eq_one_of_prod_eq_map_residue`: **Kummer's theorem for a
  reduction without repeated factors** (Stichtenoth, Theorem 3.3.7): if `F' = F(y)` and the
  reduction of `φ` is a product of pairwise distinct monic irreducible factors, the places over
  `P` correspond to these factors, are unramified, and have relative degree the degree of their
  factor.
* `TauCeti.Place.existsUnique_restrict_eq_and_valuation_integersEval_lt_one` and
  `TauCeti.Place.relativeDegree_eq_of_valuation_integersEval_lt_one`: if `F' = F(y)` and the
  reduction of `φ` is squarefree, any lift `g` of an irreducible factor of the reduction
  vanishes at `y` at exactly one place over `P`, of relative degree the degree of the factor.
* `TauCeti.Place.restrictEquivNormalizedFactors`: **Kummer's theorem under monogenicity**
  (Stichtenoth, Corollary 3.3.8): if `𝒪'_P = 𝒪_P[y]`, the places over `P` are in bijection with
  the normalized irreducible factors `γ` of the reduction of `φ`.
* `TauCeti.Place.relativeDegree_restrictEquivNormalizedFactors_symm_apply`,
  `TauCeti.Place.ramificationIdx_restrictEquivNormalizedFactors_symm_apply` and
  `TauCeti.Place.valuation_integersEval_restrictEquivNormalizedFactors_symm_apply_lt_one`: the
  place attached to `γ` has relative degree `deg γ`, ramification index the multiplicity of `γ`,
  and is a zero of any lift of `γ` evaluated at `y`.
* `TauCeti.Place.natCard_setOf_restrict_eq`: under monogenicity, the number of places over `P`
  is the number of distinct irreducible factors of the reduction of `φ`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 3.3.7 and Corollary 3.3.8.
-/

public section

open Polynomial

namespace TauCeti

namespace Place

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F']

/-! ### Evaluating a polynomial integral at a place -/

section IntegersEval

variable (P : Place k F)

/-- Evaluation at `y : F'` of a polynomial whose coefficients are integral at the place `P` of
`F / k`, along the inclusions `𝒪_P ⊆ F ⊆ F'`. -/
noncomputable def integersEval (y : F') : P.integers[X] →+* F' :=
  eval₂RingHom ((algebraMap F F').comp (algebraMap P.integers F)) y

variable {P}

theorem integersEval_eq_aeval_map (y : F') (g : P.integers[X]) :
    P.integersEval y g = aeval y (g.map (algebraMap P.integers F)) := by
  rw [aeval_def, eval₂_map]
  rfl

@[simp]
theorem integersEval_C (y : F') (a : P.integers) :
    P.integersEval y (C a) = algebraMap F F' (a : F) := by
  rw [integersEval, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply,
    ValuationSubring.algebraMap_apply]

@[simp]
theorem integersEval_X (y : F') : P.integersEval y (X : P.integers[X]) = y := by
  rw [integersEval, coe_eval₂RingHom, eval₂_X]

variable [Algebra k F'] [IsScalarTower k F F'] in
theorem integersEval_algebraMap (y : F') (c : k) :
    P.integersEval y (C (algebraMap k P.integers c)) = algebraMap k F' c := by
  rw [integersEval_C, coe_algebraMap_constants, ← IsScalarTower.algebraMap_apply]

/-- A polynomial over `𝒪_P` vanishing at `y` is divisible by any monic `φ` over `𝒪_P` whose image
in `F[X]` is the minimal polynomial of `y`: division by a monic polynomial does not leave
`𝒪_P[X]`, so divisibility may be tested over `F`. -/
theorem dvd_of_integersEval_eq_zero {y : F'} {φ : P.integers[X]} (hφ : φ.Monic)
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y) {q : P.integers[X]}
    (hq : P.integersEval y q = 0) : φ ∣ q := by
  refine (Polynomial.map_dvd_map (algebraMap P.integers F)
    (IsFractionRing.injective P.integers F) hφ).mp ?_
  rw [hmin]
  exact minpoly.dvd F y (by rw [← integersEval_eq_aeval_map, hq])

end IntegersEval

/-! ### Integrality of `y` at a place over `P` -/

section Integral

variable [FiniteDimensional F F']

/-- A polynomial over `𝒪_P` whose image in `F[X]` is the minimal polynomial of `y : F'` is monic,
because `𝒪_P → F` is injective. -/
theorem monic_of_map_eq_minpoly {P : Place k F} {y : F'} {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y) : φ.Monic :=
  Polynomial.monic_of_injective (IsFractionRing.injective P.integers F)
    (hmin ▸ minpoly.monic (IsIntegral.of_finite F y))

omit [FiniteDimensional F F'] in
/-- A polynomial over `𝒪_P` whose image in `F[X]` is the minimal polynomial of a generator `y` of
`F' / F` has degree `[F' : F]`. For a transcendental generator `y` the extension `F' / F` is
infinite, the minimal polynomial and hence `φ` are `0`, and both degrees are `0`. -/
theorem natDegree_eq_finrank_of_map_eq_minpoly {P : Place k F} {y : F'}
    (hy : IntermediateField.adjoin F {y} = ⊤) {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y) :
    φ.natDegree = Module.finrank F F' := by
  by_cases hint : IsIntegral F y
  · rw [← natDegree_map_eq_of_injective (IsFractionRing.injective P.integers F), hmin,
      ← IntermediateField.adjoin.finrank hint, hy, IntermediateField.finrank_top']
  · -- a transcendental generator has minimal polynomial `0`, and `F' / F` is infinite
    rw [minpoly.eq_zero hint] at hmin
    have hφ : φ = 0 := Polynomial.map_injective _ (IsFractionRing.injective P.integers F)
      (hmin.trans (Polynomial.map_zero _).symm)
    rw [hφ, natDegree_zero]
    exact (Module.finrank_of_not_finite fun _ ↦ hint (IsIntegral.of_finite F y)).symm

variable [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- A root `y : F'` of a polynomial over `𝒪_P` whose image in `F[X]` is the minimal polynomial of
`y` is integral at every place of `F' / k'` lying over `P`: that polynomial is monic, the
valuation ring of such a place contains `𝒪_P`, and valuation rings are integrally closed. -/
private theorem mem_integers_of_map_eq_minpoly {P : Place k F} {P' : Place k' F'}
    (hres : P'.restrict k F = P) {y : F'} {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y) : y ∈ P'.integers := by
  let _ : Algebra P.integers F' := ((algebraMap F F').comp (algebraMap P.integers F)).toAlgebra
  refine P'.mem_integers_of_isIntegral (fun r ↦ ?_) ⟨φ, monic_of_map_eq_minpoly hmin, ?_⟩
  · rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ValuationSubring.algebraMap_apply]
    exact (restrict_eq_iff_integers_le k F P' P).mp hres _ r.property
  · rw [RingHom.algebraMap_toAlgebra, ← coe_eval₂RingHom, ← integersEval,
      integersEval_eq_aeval_map, hmin]
    exact minpoly.aeval F y

end Integral

/-! ### The residue of `y` at a place over `P` -/

section Residue

variable (k F) [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

section IsIntegral

variable [Algebra.IsIntegral F F']

/-- If `g (y)` vanishes at a place `P'` of `F' / k'` over `P` at which `y` is integral, then the
residue of `y` at `P'` is a root of the reduction of `g` over the residue field `F_P`. -/
private theorem aeval_residue_eq_zero (P' : Place k' F') {y : F'} (hy : y ∈ P'.integers)
    {g : (P'.restrict k F).integers[X]}
    (hv : P'.valuation ((P'.restrict k F).integersEval y g) < 1) :
    aeval (IsLocalRing.residue P'.integers (⟨y, hy⟩ : P'.integers))
      (g.map (IsLocalRing.residue (P'.restrict k F).integers)) = 0 := by
  -- Evaluating `g` at `y` inside `𝒪_{P'}` and then including into `F'` is `integersEval`.
  have hcomp : (algebraMap P'.integers F').comp
      (algebraMap (P'.restrict k F).integers P'.integers) =
      (algebraMap F F').comp (algebraMap (P'.restrict k F).integers F) :=
    RingHom.ext fun a ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, ValuationSubring.algebraMap_apply,
        coe_algebraMap_integers, ValuationSubring.algebraMap_apply]
  have hcoe : algebraMap P'.integers F' (eval₂
      (algebraMap (P'.restrict k F).integers P'.integers) (⟨y, hy⟩ : P'.integers) g) =
      (P'.restrict k F).integersEval y g := by
    rw [hom_eval₂, hcomp, integersEval, coe_eval₂RingHom, ValuationSubring.algebraMap_apply]
  -- Hence its residue at `P'` vanishes, and that residue is `γ` evaluated at the residue of `y`.
  have hzero : IsLocalRing.residue P'.integers (eval₂
      (algebraMap (P'.restrict k F).integers P'.integers) (⟨y, hy⟩ : P'.integers) g) = 0 := by
    rw [P'.residue_eq_zero_iff_valuation_lt_one, ← ValuationSubring.algebraMap_apply, hcoe]
    exact hv
  have hres : (IsLocalRing.residue P'.integers).comp
      (algebraMap (P'.restrict k F).integers P'.integers) =
      (algebraMap (P'.restrict k F).ResidueField P'.ResidueField).comp
        (IsLocalRing.residue (P'.restrict k F).integers) :=
    RingHom.ext fun a ↦ (IsLocalRing.ResidueField.algebraMap_residue a).symm
  rw [aeval_def, eval₂_map, ← hres, ← hom_eval₂, hzero]

/-- **Integrality from a small value of a monic polynomial**: if a monic `g` over `𝒪_P` has
`P'`-valuation of `g (y)` less than one, at a place `P'` over `P`, then `y` is integral at `P'`:
otherwise the leading term of `g (y)` dominates its valuation. -/
private theorem mem_integers_of_valuation_integersEval_lt_one (P' : Place k' F') {y : F'}
    {g : (P'.restrict k F).integers[X]} (hg : g.Monic)
    (hv : P'.valuation ((P'.restrict k F).integersEval y g) < 1) : y ∈ P'.integers := by
  by_contra hy
  rw [mem_integers_iff, not_le] at hy
  have hcoeff (a : (P'.restrict k F).integers) :
      P'.valuation (algebraMap F F' (a : F)) ≤ 1 :=
    P'.mem_integers_iff.mp ((restrict_eq_iff_integers_le k F P' _).mp rfl _ a.property)
  set f := (algebraMap F F').comp (algebraMap (P'.restrict k F).integers F) with hf
  rw [integersEval, coe_eval₂RingHom, eval₂_eq_eval_map, ← hf] at hv
  rw [P'.valuation.map_eval_eq_of_one_lt (hg.map f) (fun i _ ↦ ?_) hy] at hv
  · exact not_lt.mpr (one_le_pow₀ hy.le) hv
  · rw [coeff_map]
    exact hcoeff _

/-- **Kummer's theorem at a single place, in residue-field form**: if `g` is a polynomial over
`𝒪_P` with irreducible reduction `γ` over the residue field `F_P`, and `g (y)` vanishes at a place
`P'` of `F' / k'` over `P` at which `y` is integral, then the minimal polynomial over `F_P` of the
residue of `y` at `P'` is the monic associate of `γ`. -/
private theorem associated_minpoly_residue (P' : Place k' F') {y : F'} (hy : y ∈ P'.integers)
    {g : (P'.restrict k F).integers[X]}
    (hirr : Irreducible (g.map (IsLocalRing.residue (P'.restrict k F).integers)))
    (hv : P'.valuation ((P'.restrict k F).integersEval y g) < 1) :
    Associated (minpoly (P'.restrict k F).ResidueField (IsLocalRing.residue P'.integers ⟨y, hy⟩))
      (g.map (IsLocalRing.residue (P'.restrict k F).integers)) := by
  rw [← minpoly.eq_of_irreducible hirr (aeval_residue_eq_zero k F P' hy hv)]
  exact associated_mul_unit_left _ _
    (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hirr.ne_zero)).isUnit)

/-- If a polynomial `g` over `𝒪_P` with irreducible **separable** reduction `γ` vanishes at `y`
modulo a place `P'` over `P`, and `f (P' ∣ P) = deg γ`, then the residue field `F'_{P'}` is
generated over `F_P` by the residue of `y`, a root of `γ`, so it is separable over `F_P`. -/
private theorem isSeparable_residueField_of_relativeDegree_eq (P' : Place k' F') {y : F'}
    (hy : y ∈ P'.integers) {g : (P'.restrict k F).integers[X]}
    (hirr : Irreducible (g.map (IsLocalRing.residue (P'.restrict k F).integers)))
    (hsep : (g.map (IsLocalRing.residue (P'.restrict k F).integers)).Separable)
    (hv : P'.valuation ((P'.restrict k F).integersEval y g) < 1)
    (hrel : relativeDegree k F P' =
      (g.map (IsLocalRing.residue (P'.restrict k F).integers)).natDegree) :
    Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField := by
  have hminres := associated_minpoly_residue k F P' hy hirr hv
  have hsepres : IsSeparable (P'.restrict k F).ResidueField
      (IsLocalRing.residue P'.integers ⟨y, hy⟩) := hsep.of_dvd hminres.dvd
  have : FiniteDimensional (P'.restrict k F).ResidueField P'.ResidueField :=
    Module.finite_of_finrank_pos (by rw [← relativeDegree_def, hrel]; exact hirr.natDegree_pos)
  have htop : IntermediateField.adjoin (P'.restrict k F).ResidueField
      {IsLocalRing.residue P'.integers ⟨y, hy⟩} = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    rw [IntermediateField.adjoin.finrank hsepres.isIntegral, IntermediateField.finrank_top',
      ← relativeDegree_def, hrel]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hminres)
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).mpr hsepres
  rw [htop] at this
  exact AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv

variable {k F}

/-- **A place sees one irreducible factor up to associates**: if two polynomials over `𝒪_P` with
irreducible reductions both vanish at `y` modulo a place `P'` over `P` at which `y` is integral,
then their reductions are associated, both being associated to the minimal polynomial of the
residue of `y`. For monic polynomials the reductions are equal
(`TauCeti.Place.map_residue_eq_of_valuation_lt_one`). -/
theorem associated_map_residue_of_valuation_lt_one {P : Place k F} {P' : Place k' F'}
    (hres : P'.restrict k F = P) {y : F'} (hy : y ∈ P'.integers) {g₁ g₂ : P.integers[X]}
    (hirr₁ : Irreducible (g₁.map (IsLocalRing.residue P.integers)))
    (hv₁ : P'.valuation (P.integersEval y g₁) < 1)
    (hirr₂ : Irreducible (g₂.map (IsLocalRing.residue P.integers)))
    (hv₂ : P'.valuation (P.integersEval y g₂) < 1) :
    Associated (g₁.map (IsLocalRing.residue P.integers))
      (g₂.map (IsLocalRing.residue P.integers)) := by
  subst hres
  exact (associated_minpoly_residue k F P' hy hirr₁ hv₁).symm.trans
    (associated_minpoly_residue k F P' hy hirr₂ hv₂)

/-- **Kummer's theorem sees one factor per place**: a place `P'` over `P` at which two monic
polynomials with irreducible reductions both vanish reduces them to the same irreducible
polynomial, namely the minimal polynomial of the residue of `y`.  This is what makes the places
attached to distinct irreducible factors of the reduction of `φ` distinct (Stichtenoth,
Theorem 3.3.7). -/
theorem map_residue_eq_of_valuation_lt_one {P : Place k F} {P' : Place k' F'}
    (hres : P'.restrict k F = P) {y : F'} {g₁ g₂ : P.integers[X]}
    (hg₁ : g₁.Monic) (hirr₁ : Irreducible (g₁.map (IsLocalRing.residue P.integers)))
    (hv₁ : P'.valuation (P.integersEval y g₁) < 1)
    (hg₂ : g₂.Monic) (hirr₂ : Irreducible (g₂.map (IsLocalRing.residue P.integers)))
    (hv₂ : P'.valuation (P.integersEval y g₂) < 1) :
    g₁.map (IsLocalRing.residue P.integers) = g₂.map (IsLocalRing.residue P.integers) := by
  subst hres
  exact eq_of_monic_of_associated (hg₁.map _) (hg₂.map _) <|
    associated_map_residue_of_valuation_lt_one rfl
      (mem_integers_of_valuation_integersEval_lt_one k F P' hg₁ hv₁) hirr₁ hv₁ hirr₂ hv₂

end IsIntegral

variable {k F} [FiniteDimensional F F']

/-- **The relative degree bound of Kummer's theorem** (Stichtenoth, Theorem 3.3.7): let `P'` be a
place over `P` at which `y` is integral, and let `g` be a polynomial over `𝒪_P` with irreducible
reduction `γ` such that `g (y)` vanishes at `P'`. Then `P'` has relative degree at least `deg γ`,
because `γ` is associated to the minimal polynomial of the residue of `y` at `P'`, and so has the
same degree. -/
theorem natDegree_map_residue_le_relativeDegree {P : Place k F} {P' : Place k' F'}
    (hres : P'.restrict k F = P) {y : F'} (hy : y ∈ P'.integers) {g : P.integers[X]}
    (hirr : Irreducible (g.map (IsLocalRing.residue P.integers)))
    (hv : P'.valuation (P.integersEval y g) < 1) :
    (g.map (IsLocalRing.residue P.integers)).natDegree ≤ relativeDegree k F P' := by
  subst hres
  have hroot := aeval_residue_eq_zero k F P' hy hv
  have hint : IsIntegral (P'.restrict k F).ResidueField
      (IsLocalRing.residue P'.integers (⟨y, hy⟩ : P'.integers)) :=
    IsAlgebraic.isIntegral ⟨_, hirr.ne_zero, hroot⟩
  rw [relativeDegree_def, ← natDegree_eq_of_degree_eq
    (degree_eq_degree_of_associated (associated_minpoly_residue k F P' hy hirr hv))]
  exact Nat.le_of_dvd Module.finrank_pos (minpoly.degree_dvd hint)

end Residue

/-! ### Kummer's theorem -/

section Kummer

/-- Every monic polynomial over the residue field `F_P` lifts to a monic polynomial over the
valuation ring `𝒪_P`. -/
theorem exists_monic_map_residue_eq (P : Place k F) {γ : P.ResidueField[X]} (hγ : γ.Monic) :
    ∃ g : P.integers[X], g.Monic ∧ g.map (IsLocalRing.residue P.integers) = γ := by
  obtain ⟨g, hmap, -, hmonic⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts γ).mpr fun n ↦ IsLocalRing.residue_surjective (γ.coeff n)) hγ
  exact ⟨g, hmonic, hmap⟩

variable [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
variable [FiniteDimensional F F'] [Algebra.IsIntegral k k']

omit [Algebra k F'] [IsScalarTower k F F'] in
/-- Let `φ` be a lift of the minimal polynomial of `y`, and let `g` be a polynomial whose reduction
is a nonunit dividing the reduction of `φ`.  Then the evaluations at `y` of the polynomials
whose reduction is divisible by the reduction of `g` lie in a proper ideal of `𝒪_P[y]`. -/
private theorem exists_ideal_ne_top_of_not_isUnit_map_residue (P : Place k F) (y : F')
    {φ g : P.integers[X]} (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hγ : ¬IsUnit (g.map (IsLocalRing.residue P.integers)))
    (hdvd : g.map (IsLocalRing.residue P.integers) ∣ φ.map (IsLocalRing.residue P.integers)) :
    ∃ J : Ideal (P.integersEval (F' := F') y).range, J ≠ ⊤ ∧
      ∀ q : P.integers[X], g.map (IsLocalRing.residue P.integers) ∣
        q.map (IsLocalRing.residue P.integers) →
        (P.integersEval (F' := F') y).rangeRestrict q ∈ J := by
  classical
  have hφ : φ.Monic := monic_of_map_eq_minpoly (F' := F') hmin
  set res := IsLocalRing.residue P.integers
  set γ := g.map res
  set ev := P.integersEval (F' := F') y
  have hspan : Ideal.span {γ} ≠ ⊤ := fun h ↦ hγ (Ideal.span_singleton_eq_top.mp h)
  have : Nontrivial (P.ResidueField[X] ⧸ Ideal.span {γ}) :=
    Ideal.Quotient.nontrivial_iff.mpr hspan
  set ψ : P.integers[X] →+* (P.ResidueField[X] ⧸ Ideal.span {γ}) :=
    (Ideal.Quotient.mk (Ideal.span {γ})).comp (mapRingHom res) with hψdef
  set K := RingHom.ker ψ with hKdef
  have hmemK : ∀ q : P.integers[X], q ∈ K ↔ γ ∣ q.map res := fun q ↦ by
    rw [hKdef, RingHom.mem_ker, hψdef, RingHom.comp_apply, coe_mapRingHom,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hKtop : K ≠ ⊤ := RingHom.ker_ne_top ψ
  -- The ideal of `𝒪_P[y]` induced by the kernel `K` of `ψ` is proper, because the
  -- kernel of the evaluation map is generated by `φ`, which lies in `K`.
  have hkerle : RingHom.ker ev ≤ K := fun q hq ↦
    (hmemK q).mpr (hdvd.trans (Polynomial.map_dvd res
      (dvd_of_integersEval_eq_zero hφ hmin (RingHom.mem_ker.mp hq))))
  set J : Ideal ev.range := K.map ev.rangeRestrict with hJdef
  have hJtop : J ≠ ⊤ := fun h ↦ by
    have hcomap : Ideal.comap ev.rangeRestrict J = ⊤ := by rw [h, Ideal.comap_top]
    rw [hJdef, Ideal.comap_map_of_surjective _ ev.rangeRestrict_surjective,
      ← RingHom.ker_eq_comap_bot, ev.ker_rangeRestrict, sup_eq_left.mpr hkerle] at hcomap
    exact hKtop hcomap
  exact ⟨J, hJtop, fun q hq ↦ Ideal.mem_map_of_mem _ ((hmemK q).mpr hq)⟩

/-- **Kummer's theorem** (Stichtenoth, Theorem 3.3.7), for one irreducible factor.  Let `P` be a
place of `F / k`, let `y : F'` be a root of a monic `φ ∈ 𝒪_P[X]` whose image in `F[X]` is the
minimal polynomial of `y`, and let `g ∈ 𝒪_P[X]` have irreducible reduction dividing the
reduction of `φ`.  Then some place `P'` of `F' / k'` lies over `P`, has `g (y)` in its maximal
ideal, and has relative degree at least the degree of the reduction of `g`.

The theorem bounds the splitting of `P` without determining it: nothing here says that every
place over `P` arises this way, and the ramification indices are not computed. -/
theorem exists_restrict_eq_of_irreducible_map_residue (hF : IsFunctionField k F) (P : Place k F)
    (y : F') {φ g : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hirr : Irreducible (g.map (IsLocalRing.residue P.integers)))
    (hdvd : g.map (IsLocalRing.residue P.integers) ∣ φ.map (IsLocalRing.residue P.integers)) :
    ∃ P' : Place k' F', P'.restrict k F = P ∧ P'.valuation (P.integersEval y g) < 1 ∧
      (g.map (IsLocalRing.residue P.integers)).natDegree ≤ relativeDegree k F P' := by
  set ev := P.integersEval (F' := F') y with hevdef
  -- `J` is a proper ideal of `𝒪_P[y]` containing the images of the polynomials whose reduction is
  -- divisible by that of `g`.
  obtain ⟨J, hJtop, hmemJ⟩ :=
    exists_ideal_ne_top_of_not_isUnit_map_residue P y hmin hirr.not_isUnit hdvd
  -- A uniformizer of `P` gives a nonzero element of `J`.
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  rw [P.isUniformizer_iff_ord_eq_one] at ht
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have htmem : t ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have htcoe : ((⟨t, htmem⟩ : P.integers) : F) = t := (rfl)
  have htK : ev.rangeRestrict (C (⟨t, htmem⟩ : P.integers)) ∈ J := by
    refine hmemJ _ ?_
    rw [Polynomial.map_C, (P.residue_eq_zero_iff_ord_pos (by rw [htcoe]; exact ht0)).mpr
      (by rw [htcoe]; omega), map_zero]
    exact dvd_zero _
  have hJbot : J ≠ ⊥ := fun h ↦ by
    rw [h, Ideal.mem_bot] at htK
    have : ev (C (⟨t, htmem⟩ : P.integers)) = 0 := congrArg Subtype.val htK
    rw [hevdef, integersEval_C] at this
    exact ht0 ((algebraMap F F').injective (by rwa [map_zero]))
  -- Stichtenoth's existence theorem dominates `J` by a place of `F'`.
  have hkA : ∀ c : k, algebraMap k F' c ∈ ev.range :=
    fun c ↦ ⟨C (algebraMap k P.integers c), integersEval_algebraMap y c⟩
  obtain ⟨Q, hQint, hQval⟩ := Place.exists_forall_mem_integers_and_valuation_lt_one
    (hF.finite_extension (E := F')) hkA hJtop hJbot
  set P' := constantsEquiv k k' F' Q with hP'def
  have hrestrict : P'.restrict k F = P := by
    refine (restrict_eq_iff_integers_le k F P' P).mpr fun f hf ↦ ?_
    rw [hP'def, integers_constantsEquiv]
    exact hQint ⟨algebraMap F F' f, C (⟨f, hf⟩ : P.integers), by rw [hevdef, integersEval_C]⟩
  have hvg : P'.valuation (P.integersEval y g) < 1 := by
    simpa [hP'def, hevdef] using hQval _ (hmemJ g dvd_rfl)
  -- `y` is integral over `𝒪_P`, hence lies in the valuation ring of `P'`.
  exact ⟨P', hrestrict, hvg, natDegree_map_residue_le_relativeDegree hrestrict
    (mem_integers_of_map_eq_minpoly hrestrict hmin) hirr hvg⟩

/-- **Kummer's theorem** (Stichtenoth, Theorem 3.3.7), packaged.  Let `P` be a place of `F / k`
and let `y : F'` be a root of a monic `φ ∈ 𝒪_P[X]` whose image in `F[X]` is the minimal
polynomial of `y`.  To a family of pairwise distinct monic irreducible factors `γ i` of the
reduction of `φ` modulo `P` there is an injective family of places of `F' / k'` over `P`, the
place attached to `γ i` having relative degree at least `deg (γ i)`, and the value at `y` of a
monic lift of `γ i` to `𝒪_P[X]` vanishing there.

The factorization of the reduction of `φ` therefore bounds the splitting of `P` in `F' / F` from
below.  It is determined when the reduction has no repeated factors and `y` generates `F'`
(`TauCeti.Place.exists_equiv_restrict_eq_of_prod_eq_map_residue`), and under the monogenicity
hypothesis of Stichtenoth's Corollary 3.3.8 (`TauCeti.Place.restrictEquivNormalizedFactors`). -/
theorem exists_injective_restrict_eq (hF : IsFunctionField k F) (P : Place k F) (y : F')
    {φ : P.integers[X]} (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    {ι : Type*} {γ : ι → P.ResidueField[X]} (hmonic : ∀ i, (γ i).Monic)
    (hirr : ∀ i, Irreducible (γ i))
    (hdvd : ∀ i, γ i ∣ φ.map (IsLocalRing.residue P.integers)) (hinj : Function.Injective γ) :
    ∃ Q : ι → Place k' F', Function.Injective Q ∧
      ∀ i, (Q i).restrict k F = P ∧ (γ i).natDegree ≤ relativeDegree k F (Q i) ∧
        ∃ g : P.integers[X], g.Monic ∧ g.map (IsLocalRing.residue P.integers) = γ i ∧
          (Q i).valuation (P.integersEval y g) < 1 := by
  choose g hgm hgmap using fun i ↦ P.exists_monic_map_residue_eq (hmonic i)
  choose Q hQres hQval hQdeg using fun i ↦ exists_restrict_eq_of_irreducible_map_residue
    (k' := k') hF P y hmin (hgmap i ▸ hirr i) (hgmap i ▸ hdvd i)
  refine ⟨Q, fun i j hij ↦ hinj ?_, fun i ↦
    ⟨hQres i, hgmap i ▸ hQdeg i, g i, hgm i, hgmap i, hQval i⟩⟩
  rw [← hgmap i, ← hgmap j]
  refine map_residue_eq_of_valuation_lt_one (hQres i) (hgm i) (hgmap i ▸ hirr i)
    (hQval i) (hgm j) (hgmap j ▸ hirr j) ?_
  rw [hij]
  exact hQval j

/-- **The reduction splits when every place above has relative degree one.**  Let `y : F'` be a
root of a monic `φ` over the valuation ring of a place `P` of `F / k`, whose image in `F[X]` is the
minimal polynomial of `y`.  If every place of `F' / k'` over `P` has relative degree one, then the
reduction of `φ` modulo `P` splits over the residue field `F_P`. -/
theorem splits_map_residue_of_forall_relativeDegree_eq_one (hF : IsFunctionField k F)
    (P : Place k F) (y : F') {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (h : ∀ P' : Place k' F', P'.restrict k F = P → relativeDegree k F P' = 1) :
    (φ.map (IsLocalRing.residue P.integers)).Splits := by
  -- By Kummer's theorem each irreducible factor of the reduction has degree at most the relative
  -- degree of some place over `P`. Lift the factor to `𝒪_P`.
  refine Splits.of_forall_irreducible_dvd_natDegree_le_one fun γ hγ hdvd ↦ ?_
  obtain ⟨g, rfl⟩ := Polynomial.map_surjective (IsLocalRing.residue P.integers)
    IsLocalRing.residue_surjective γ
  obtain ⟨P', hP', -, hdeg⟩ := exists_restrict_eq_of_irreducible_map_residue (k' := k') hF P y
    hmin hγ hdvd
  rwa [h P' hP'] at hdeg

/-- **Kummer's theorem at a rational place of split separable reduction.**  Let `y : F'` be a
root of a monic `φ` over the valuation ring of a rational place `P` of `F / k`, whose image in
`F[X]` is the minimal polynomial of `y`.  If the reduction of `φ` modulo `P` is separable and
splits over the residue field `F_P = k`, then there are `deg φ` constants `a`, the roots of the
reduction, each with a place of `F' / k'` over `P` at which `y - a` vanishes.

Over an algebraically closed `k` the rationality of `P` and the splitting are automatic
(`TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField`, `IsAlgClosed.splits`). -/
theorem exists_finset_card_eq_forall_exists_restrict_eq_valuation_sub_lt_one
    (hF : IsFunctionField k F) (P : Place k F) (hdeg : P.degree = 1) (y : F') {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hsep : (φ.map (IsLocalRing.residue P.integers)).Separable)
    (hsplit : (φ.map (IsLocalRing.residue P.integers)).Splits) :
    ∃ s : Finset k, s.card = φ.natDegree ∧ ∀ a ∈ s, ∃ P' : Place k' F',
      P'.restrict k F = P ∧ P'.valuation (y - algebraMap k F' a) < 1 := by
  classical
  -- Move the reduction of `φ` to `k` along the residue field `F_P ≃ k`.
  set e := P.residueFieldEquivOfDegreeEqOne hdeg
  set ψ := (φ.map (IsLocalRing.residue P.integers)).map (e.symm : P.ResidueField →+* k)
  have hmonic : φ.Monic := monic_of_map_eq_minpoly hmin
  have hψdeg : ψ.natDegree = φ.natDegree := by
    rw [(hmonic.map _).natDegree_map, hmonic.natDegree_map]
  refine ⟨ψ.roots.toFinset, ?_, fun a ha ↦ ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
      splits_iff_card_roots.mp (hsplit.map _), hψdeg]
  -- Each root `a` gives the factor `X - a` of the reduction, and Kummer's theorem a place.
  have hroot :
      (φ.map (IsLocalRing.residue P.integers)).IsRoot (algebraMap k P.ResidueField a) := by
    have h := isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)
    rw [← e.symm_apply_apply a] at h
    rw [← residueFieldEquivOfDegreeEqOne_apply P hdeg]
    exact (isRoot_map_iff (f := (e.symm : P.ResidueField →+* k)) e.symm.injective).mp h
  have hgmap : (X - C (algebraMap k P.integers a)).map (IsLocalRing.residue P.integers) =
      X - C (algebraMap k P.ResidueField a) := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq]
  obtain ⟨P', hP', hv, -⟩ := exists_restrict_eq_of_irreducible_map_residue (k' := k') hF P y hmin
    (hgmap ▸ irreducible_X_sub_C _) (hgmap ▸ dvd_iff_isRoot.mpr hroot)
  refine ⟨P', hP', ?_⟩
  rwa [map_sub, integersEval_X, integersEval_algebraMap] at hv

end Kummer

/-! ### Kummer's theorem for a reduction without repeated factors -/

section DistinctFactors

open scoped _root_.IntermediateField

variable [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
variable [FiniteDimensional F F'] [Algebra.IsIntegral k k']

/-- The counting behind Kummer's theorem for a reduction without repeated factors.  The places
attached to the factors `γ i` have relative degrees at least `deg (γ i)`, which add up to
`deg φ = [F' : F]`; by the fundamental inequality they therefore exhaust the places over `P`,
with ramification index one and relative degree exactly `deg (γ i)`. -/
private theorem exists_injective_restrict_eq_of_prod_eq (hF : IsFunctionField k F)
    (P : Place k F) {y : F'} (hy : F⟮y⟯ = ⊤) {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y) {ι : Type*} [Fintype ι]
    {γ : ι → P.ResidueField[X]} (hmonic : ∀ i, (γ i).Monic) (hirr : ∀ i, Irreducible (γ i))
    (hinj : Function.Injective γ) (hprod : ∏ i, γ i = φ.map (IsLocalRing.residue P.integers)) :
    ∃ Q : ι → Place k' F', Function.Injective Q ∧
      (∀ i, (Q i).restrict k F = P ∧ ramificationIdx F (Q i) = 1 ∧
        relativeDegree k F (Q i) = (γ i).natDegree ∧
        ∃ g : P.integers[X], g.Monic ∧ g.map (IsLocalRing.residue P.integers) = γ i ∧
          (Q i).valuation (P.integersEval y g) < 1) ∧
      ∀ P' : Place k' F', P'.restrict k F = P → P' ∈ Set.range Q := by
  classical
  obtain ⟨Q, hQinj, hQ⟩ := exists_injective_restrict_eq (k' := k') hF P y hmin hmonic hirr
    (fun i ↦ hprod ▸ Finset.dvd_prod_of_mem γ (Finset.mem_univ i)) hinj
  have hφ : φ.Monic := monic_of_map_eq_minpoly hmin
  -- The degrees of the factors add up to `deg φ = [F' : F]`.
  have hsum : ∑ i, (γ i).natDegree = Module.finrank F F' := by
    rw [← natDegree_prod_of_monic _ _ fun i _ ↦ hmonic i, hprod, hφ.natDegree_map,
      natDegree_eq_finrank_of_map_eq_minpoly hy hmin]
  have hle := sum_ramificationIdx_mul_relativeDegree_le_finrank (k' := k') (F' := F') k F P
  have himage := hle (Finset.univ.map ⟨Q, hQinj⟩) (by simpa using fun i ↦ (hQ i).1)
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at himage
  -- Each factor contributes at most `e · f` of its place, and the total is at most `[F' : F]`,
  -- so every contribution is exactly `deg (γ i)`.
  have hterm (i : ι) :
      (γ i).natDegree ≤ ramificationIdx F (Q i) * relativeDegree k F (Q i) :=
    (hQ i).2.1.trans (Nat.le_mul_of_pos_left _ (ramificationIdx_pos F (Q i)))
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ ↦ hterm i).mp
    (le_antisymm (Finset.sum_le_sum fun i _ ↦ hterm i) (hsum ▸ himage))
  refine ⟨Q, hQinj, fun i ↦ ⟨(hQ i).1, ?_, ?_, (hQ i).2.2⟩, fun P' hP' ↦ ?_⟩
  · have hf := (hQ i).2.1
    have hi := heq i (Finset.mem_univ i)
    have hpos := one_le_relativeDegree k F (Q i)
    refine Nat.eq_of_mul_eq_mul_right hpos (le_antisymm ?_ ?_)
    · rw [one_mul]
      exact hi ▸ hf
    · exact Nat.mul_le_mul_right _ (ramificationIdx_pos F (Q i))
  · have hi := heq i (Finset.mem_univ i)
    exact le_antisymm ((Nat.le_mul_of_pos_left _ (ramificationIdx_pos F (Q i))).trans hi.ge)
      (hQ i).2.1
  -- A place over `P` outside the family would push the total above `[F' : F]`.
  by_contra hnot
  have hnmem : P' ∉ Finset.univ.map ⟨Q, hQinj⟩ := by simpa using hnot
  have hins := hle (insert P' (Finset.univ.map ⟨Q, hQinj⟩))
    (by simpa [hP'] using fun i ↦ (hQ i).1)
  simp only [Finset.sum_insert hnmem, Finset.sum_map, Function.Embedding.coeFn_mk] at hins
  rw [← Finset.sum_congr rfl heq, hsum] at hins
  have := Nat.mul_le_mul (ramificationIdx_pos F P') (one_le_relativeDegree k F P')
  omega

/-- **Kummer's theorem for a reduction without repeated factors** (Stichtenoth, Theorem 3.3.7).
Let `P` be a place of an algebraic function field `F / k` and let `y` generate the finite
extension `F' / F`, a root of a monic `φ ∈ 𝒪_P[X]` whose image in `F[X]` is the minimal
polynomial of `y`.  If the reduction of `φ` modulo `P` is the product of pairwise distinct monic
irreducible polynomials `γ i`, then the places of `F' / k'` over `P` correspond to the factors
`γ i`: for every lift `g` of `γ i` to `𝒪_P[X]`, `g (y)` vanishes at the place attached to `γ i`,
and that place has relative degree `deg (γ i)`.  Every one of these places is unramified over `P`
(`TauCeti.Place.ramificationIdx_eq_one_of_prod_eq_map_residue`).

Unlike `TauCeti.Place.restrictEquivNormalizedFactors`, no monogenicity of the integral closure of
`𝒪_P` is assumed: the absence of repeated factors is what determines the splitting. -/
theorem exists_equiv_restrict_eq_of_prod_eq_map_residue (hF : IsFunctionField k F)
    (P : Place k F) {y : F'} (hy : F⟮y⟯ = ⊤) {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y) {ι : Type*} [Fintype ι]
    {γ : ι → P.ResidueField[X]} (hmonic : ∀ i, (γ i).Monic) (hirr : ∀ i, Irreducible (γ i))
    (hinj : Function.Injective γ) (hprod : ∏ i, γ i = φ.map (IsLocalRing.residue P.integers)) :
    ∃ e : ι ≃ {P' : Place k' F' // P'.restrict k F = P},
      ∀ i, relativeDegree k F (e i).val = (γ i).natDegree ∧
        ∀ g : P.integers[X], g.map (IsLocalRing.residue P.integers) = γ i →
          (e i).val.valuation (P.integersEval y g) < 1 := by
  obtain ⟨Q, hQinj, hQ, hsurj⟩ := exists_injective_restrict_eq_of_prod_eq (k' := k') hF P hy hmin
    hmonic hirr hinj hprod
  refine ⟨.ofBijective (fun i ↦ ⟨Q i, (hQ i).1⟩)
    ⟨fun i j h ↦ hQinj (congrArg Subtype.val h), fun P' ↦ ?_⟩,
    fun i ↦ ⟨(hQ i).2.2.1, fun g hg ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := hsurj P'.val P'.property
    exact ⟨i, Subtype.ext hi⟩
  -- `g (y)` vanishes at some place `Q j` over `P`, and a place sees only one factor.
  obtain ⟨P', hP', hv, -⟩ := exists_restrict_eq_of_irreducible_map_residue (k' := k') hF P y hmin
    (hg ▸ hirr i) (hg ▸ hprod ▸ Finset.dvd_prod_of_mem γ (Finset.mem_univ i))
  obtain ⟨j, rfl⟩ := hsurj P' hP'
  obtain ⟨-, -, -, g', -, hg', hv'⟩ := hQ j
  have hassoc := associated_map_residue_of_valuation_lt_one hP'
    (mem_integers_of_map_eq_minpoly hP' hmin) (hg' ▸ hirr j) hv' (hg ▸ hirr i) hv
  rw [hg', hg] at hassoc
  obtain rfl := hinj (eq_of_monic_of_associated (hmonic j) (hmonic i) hassoc)
  exact hv

/-- **A reduction without repeated factors is unramified** (Stichtenoth, Theorem 3.3.7): under the
hypotheses of `TauCeti.Place.exists_equiv_restrict_eq_of_prod_eq_map_residue`, every place of
`F' / k'` over `P` has ramification index one. -/
theorem ramificationIdx_eq_one_of_prod_eq_map_residue (hF : IsFunctionField k F)
    (P : Place k F) {y : F'} (hy : F⟮y⟯ = ⊤) {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y) {ι : Type*} [Fintype ι]
    {γ : ι → P.ResidueField[X]} (hmonic : ∀ i, (γ i).Monic) (hirr : ∀ i, Irreducible (γ i))
    (hinj : Function.Injective γ) (hprod : ∏ i, γ i = φ.map (IsLocalRing.residue P.integers))
    {P' : Place k' F'} (hP' : P'.restrict k F = P) : ramificationIdx F P' = 1 := by
  obtain ⟨Q, -, hQ, hsurj⟩ := exists_injective_restrict_eq_of_prod_eq (k' := k') hF P hy hmin
    hmonic hirr hinj hprod
  obtain ⟨i, rfl⟩ := hsurj P' hP'
  exact (hQ i).2.1

open UniqueFactorizationMonoid in
/-- The counting of `TauCeti.Place.exists_injective_restrict_eq_of_prod_eq` at a factor of a
squarefree reduction: a place over `P` at which `g (y)` vanishes, for `g` with irreducible
reduction, has relative degree the degree of that reduction, and is the only such place. -/
private theorem relativeDegree_eq_and_unique_of_valuation_integersEval_lt_one
    (hF : IsFunctionField k F) {P : Place k F} {y : F'} (hy : F⟮y⟯ = ⊤) {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hsq : Squarefree (φ.map (IsLocalRing.residue P.integers))) {g : P.integers[X]}
    (hirr : Irreducible (g.map (IsLocalRing.residue P.integers)))
    {P' : Place k' F'} (hP' : P'.restrict k F = P)
    (hv : P'.valuation (P.integersEval y g) < 1) :
    relativeDegree k F P' = (g.map (IsLocalRing.residue P.integers)).natDegree ∧
      ∀ P'' : Place k' F', P''.restrict k F = P →
        P''.valuation (P.integersEval y g) < 1 → P'' = P' := by
  classical
  set res := IsLocalRing.residue P.integers
  have hφ : (φ.map res).Monic := (monic_of_map_eq_minpoly hmin).map res
  -- The distinct monic irreducible factors of the reduction of `φ`, whose product it is.
  set S := (normalizedFactors (φ.map res)).toFinset
  have hS (q : S) : Irreducible (q : P.ResidueField[X]) ∧ (q : P.ResidueField[X]).Monic := by
    have hq := (Polynomial.mem_normalizedFactors_iff hφ.ne_zero).mp
      (Multiset.mem_toFinset.mp q.property)
    exact ⟨hq.1, hq.2.1⟩
  have hprod : ∏ q : S, (q : P.ResidueField[X]) = φ.map res :=
    (Finset.prod_coe_sort S fun q ↦ q).trans
      (hφ.prod_toFinset_normalizedFactors_of_squarefree hsq)
  obtain ⟨Q, -, hQ, hsurj⟩ := exists_injective_restrict_eq_of_prod_eq (k' := k') hF P hy hmin
    (fun q ↦ (hS q).2) (fun q ↦ (hS q).1) Subtype.val_injective hprod
  -- If `g (y)` vanishes at the place attached to `q`, then `q` is the monic associate of the
  -- reduction of `g`.
  have hassoc (q : S) (hvq : (Q q).valuation (P.integersEval y g) < 1) :
      Associated (q : P.ResidueField[X]) (g.map res) := by
    obtain ⟨hres, -, -, g', -, hg', hv'⟩ := hQ q
    exact hg' ▸ associated_map_residue_of_valuation_lt_one hres
      (mem_integers_of_map_eq_minpoly hres hmin) (hg' ▸ (hS q).1) hv' hirr hvq
  obtain ⟨q, rfl⟩ := hsurj P' hP'
  refine ⟨(hQ q).2.2.1.trans
    (natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (hassoc q hv))),
    fun P'' hP'' hv'' ↦ ?_⟩
  obtain ⟨q', rfl⟩ := hsurj P'' hP''
  exact congrArg Q (Subtype.ext (eq_of_monic_of_associated (hS q').2 (hS q).2
    ((hassoc q' hv'').trans (hassoc q hv).symm)))

/-- **Kummer's theorem at a factor of a squarefree reduction** (Stichtenoth, Theorem 3.3.7).  Let
`y` generate `F'` over `F` and let `φ ∈ 𝒪_P[X]` be monic, with image in `F[X]` the minimal
polynomial of `y` and with squarefree reduction modulo `P`.  If `g ∈ 𝒪_P[X]` has irreducible
reduction dividing that of `φ`, then `g (y)` vanishes at exactly one place of `F' / k'` over `P`.
Its relative degree is computed by
`TauCeti.Place.relativeDegree_eq_of_valuation_integersEval_lt_one`. -/
theorem existsUnique_restrict_eq_and_valuation_integersEval_lt_one (hF : IsFunctionField k F)
    (P : Place k F) {y : F'} (hy : F⟮y⟯ = ⊤) {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hsq : Squarefree (φ.map (IsLocalRing.residue P.integers))) {g : P.integers[X]}
    (hirr : Irreducible (g.map (IsLocalRing.residue P.integers)))
    (hdvd : g.map (IsLocalRing.residue P.integers) ∣ φ.map (IsLocalRing.residue P.integers)) :
    ∃! P' : Place k' F', P'.restrict k F = P ∧ P'.valuation (P.integersEval y g) < 1 := by
  obtain ⟨P', hP', hv, -⟩ := exists_restrict_eq_of_irreducible_map_residue (k' := k') hF P y
    hmin hirr hdvd
  exact ⟨P', ⟨hP', hv⟩, fun P'' h ↦ (relativeDegree_eq_and_unique_of_valuation_integersEval_lt_one
    hF hy hmin hsq hirr hP' hv).2 P'' h.1 h.2⟩

/-- **The relative degree at a factor of a squarefree reduction** (Stichtenoth, Theorem 3.3.7).
Let `y` generate `F'` over `F` and let `φ ∈ 𝒪_P[X]` be monic, with image in `F[X]` the minimal
polynomial of `y` and with squarefree reduction modulo `P`.  If `g ∈ 𝒪_P[X]` has irreducible
reduction, then a place of `F' / k'` over `P` at which `g (y)` vanishes has relative degree the
degree of the reduction of `g`.  By
`TauCeti.Place.existsUnique_restrict_eq_and_valuation_integersEval_lt_one` there is exactly one
such place when the reduction of `g` divides that of `φ`. -/
theorem relativeDegree_eq_of_valuation_integersEval_lt_one (hF : IsFunctionField k F)
    {P : Place k F} {y : F'} (hy : F⟮y⟯ = ⊤) {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hsq : Squarefree (φ.map (IsLocalRing.residue P.integers))) {g : P.integers[X]}
    (hirr : Irreducible (g.map (IsLocalRing.residue P.integers)))
    {P' : Place k' F'} (hP' : P'.restrict k F = P)
    (hv : P'.valuation (P.integersEval y g) < 1) :
    relativeDegree k F P' = (g.map (IsLocalRing.residue P.integers)).natDegree :=
  (relativeDegree_eq_and_unique_of_valuation_integersEval_lt_one hF hy hmin hsq hirr hP' hv).1

/-- **Kummer's theorem at a separable factor of a squarefree reduction.**  Let `y` generate `F'`
over `F`, and let `φ ∈ 𝒪_P[X]` be monic, with image in `F[X]` the minimal polynomial of `y` and
with squarefree reduction modulo `P`.  If `g ∈ 𝒪_P[X]` has irreducible **separable** reduction `γ`
dividing that of `φ`, then `g (y)` vanishes at a place `P'` of `F' / k'` over `P` whose relative
degree is exactly `deg γ` and whose residue field is separable over `F_P`.

There is only one such place, by
`TauCeti.Place.existsUnique_restrict_eq_and_valuation_integersEval_lt_one`. -/
theorem exists_restrict_eq_relativeDegree_eq_and_isSeparable (hF : IsFunctionField k F)
    (P : Place k F) {y : F'} (hy : F⟮y⟯ = ⊤) {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hsq : Squarefree (φ.map (IsLocalRing.residue P.integers))) {g : P.integers[X]}
    (hirr : Irreducible (g.map (IsLocalRing.residue P.integers)))
    (hsep : (g.map (IsLocalRing.residue P.integers)).Separable)
    (hdvd : g.map (IsLocalRing.residue P.integers) ∣ φ.map (IsLocalRing.residue P.integers)) :
    ∃ P' : Place k' F', P'.restrict k F = P ∧ P'.valuation (P.integersEval y g) < 1 ∧
      relativeDegree k F P' = (g.map (IsLocalRing.residue P.integers)).natDegree ∧
      Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField := by
  obtain ⟨P', rfl, hv, -⟩ := exists_restrict_eq_of_irreducible_map_residue (k' := k') hF P y
    hmin hirr hdvd
  have hrel := relativeDegree_eq_of_valuation_integersEval_lt_one hF hy hmin hsq hirr rfl hv
  exact ⟨P', rfl, hv, hrel, isSeparable_residueField_of_relativeDegree_eq k F P'
    (mem_integers_of_map_eq_minpoly rfl hmin) hirr hsep hv hrel⟩

end DistinctFactors

/-! ### Kummer's theorem under monogenicity -/

section Monogenic

open IsDedekindDomain UniqueFactorizationMonoid

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

variable (k) in
/-- The place of the maximal ideal of `𝒪_P` is `P`. -/
private theorem ofPrime_maximalIdeal (P : Place k F) :
    ofPrime k F (IsDiscreteValuationRing.maximalIdeal P.integers) = P := by
  have hR : ∀ r : P.integers, algebraMap P.integers F r ∈ P.integers := fun r ↦ by
    rw [ValuationSubring.algebraMap_apply]
    exact r.property
  have h : IsDiscreteValuationRing.maximalIdeal P.integers = P.center hR :=
    HeightOneSpectrum.ext (P.center_integers_asIdeal hR).symm
  rw [h, ofPrime_center]

variable {P : Place k F} {y : F'}

/-- Under monogenicity, `y` lies in the local model `𝒪'_P`. -/
private theorem mem_integralClosure_of_adjoin_eq
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F') :
    y ∈ integralClosure P.integers F' :=
  hy ▸ Algebra.subset_adjoin rfl

/-- Under monogenicity, `𝒪'_P = 𝒪_P[y]` as an algebra over itself. -/
private theorem adjoin_eq_top_of_adjoin_eq
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F') :
    Algebra.adjoin P.integers
        {(⟨y, mem_integralClosure_of_adjoin_eq hy⟩ : integralClosure P.integers F')} = ⊤ := by
  refine Subalgebra.map_injective (f := (integralClosure P.integers F').val)
    Subtype.val_injective ?_
  rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
  exact hy

/-- Under monogenicity, `𝒪'_P` is a finite `𝒪_P`-module. -/
private theorem moduleFinite_integralClosure_of_adjoin_eq
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F') :
    Module.Finite P.integers (integralClosure P.integers F') :=
  hy ▸ Algebra.finite_adjoin_simple_of_isIntegral (mem_integralClosure_of_adjoin_eq hy)

/-- The monic polynomial `φ` over `𝒪_P` lifting the minimal polynomial of `y` over `F` is the
minimal polynomial of `y` over `𝒪_P`, viewed in the local model `𝒪'_P`. -/
private theorem minpoly_eq_of_adjoin_eq {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F') :
    minpoly P.integers
        (⟨y, mem_integralClosure_of_adjoin_eq hy⟩ : integralClosure P.integers F') = φ := by
  rw [← minpoly.algebraMap_eq Subtype.val_injective]
  refine Polynomial.map_injective _ (IsFractionRing.injective P.integers F) ?_
  rw [hmin]
  exact (minpoly.isIntegrallyClosed_eq_field_fractions' F
    (mem_integralClosure_of_adjoin_eq hy)).symm

/-- Under monogenicity, `P` is prime to the conductor of `𝒪_P[y]` in `𝒪'_P`: that conductor is
the unit ideal. -/
private theorem conductor_sup_eq_top_of_adjoin_eq
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F') :
    (conductor P.integers
        (⟨y, mem_integralClosure_of_adjoin_eq hy⟩ : integralClosure P.integers F')).comap
        (algebraMap P.integers (integralClosure P.integers F')) ⊔
      (IsDiscreteValuationRing.maximalIdeal P.integers).asIdeal = ⊤ := by
  rw [conductor_eq_top_of_adjoin_eq_top (adjoin_eq_top_of_adjoin_eq hy), Ideal.comap_top,
    top_sup_eq]

attribute [local instance] Ideal.Quotient.field

open scoped Classical in
/-- Under monogenicity, the normalized factors of `minpoly 𝒪_P y` modulo the maximal ideal of
`𝒪_P` are the normalized factors of the reduction of `φ` over the residue field `F_P`. -/
private def normalizedFactorsEquiv {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F') :
    {d : (P.integers ⧸ (IsDiscreteValuationRing.maximalIdeal P.integers).asIdeal)[X] |
        d ∈ normalizedFactors ((minpoly P.integers
          (⟨y, mem_integralClosure_of_adjoin_eq hy⟩ : integralClosure P.integers F')).map
            (Ideal.Quotient.mk (IsDiscreteValuationRing.maximalIdeal P.integers).asIdeal))} ≃
      {γ : P.ResidueField[X] // γ ∈ normalizedFactors (φ.map (IsLocalRing.residue P.integers))} :=
  Equiv.subtypeEquivRight fun γ ↦ by
    rw [Set.mem_ofPred_eq, minpoly_eq_of_adjoin_eq hmin hy]
    rfl

variable [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [Algebra.IsIntegral k k']

attribute [local instance] algebraConstantsIntegralClosure isScalarTower_constants_integralClosure

variable [FiniteDimensional F F']
variable (k k' F) (P)

open scoped Classical in
/-- **Kummer's theorem under monogenicity** (Stichtenoth, Corollary 3.3.8).  Let `P` be a place of
`F / k` and let `y : F'` generate the integral closure `𝒪'_P` of `𝒪_P` in `F'` as an
`𝒪_P`-algebra, `𝒪'_P = 𝒪_P[y]`; let `φ ∈ 𝒪_P[X]` have image the minimal polynomial of `y` over
`F`, so that `φ` is the minimal polynomial of `y` over `𝒪_P`.  Then the places of `F' / k'` over
`P` are in bijection with the monic irreducible factors of the reduction of `φ` modulo `P`.  The
place attached to a factor `γ` has relative degree `deg γ` and ramification index the multiplicity
of `γ` (`TauCeti.Place.relativeDegree_restrictEquivNormalizedFactors_symm_apply` and
`TauCeti.Place.ramificationIdx_restrictEquivNormalizedFactors_symm_apply`), and `γ (y)` vanishes
there (`TauCeti.Place.valuation_integersEval_restrictEquivNormalizedFactors_symm_apply_lt_one`).

No separability of `F' / F` and no hypothesis on the constant fields beyond integrality of
`k' / k` is needed. -/
noncomputable def restrictEquivNormalizedFactors {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F') :
    {P' : Place k' F' // P'.restrict k F = P} ≃
      {γ : P.ResidueField[X] // γ ∈ normalizedFactors (φ.map (IsLocalRing.residue P.integers))} :=
  have := TauCeti.integralClosure.isDedekindDomain P.integers F F'
  have := moduleFinite_integralClosure_of_adjoin_eq hy
  (Equiv.subtypeEquivRight fun P' ↦ by rw [ofPrime_maximalIdeal]).trans <|
    (restrictOfPrimeEquivNormalizedFactors k F (IsDiscreteValuationRing.maximalIdeal P.integers)
      (conductor_sup_eq_top_of_adjoin_eq hy)
      (integralClosure.isIntegral ⟨y, mem_integralClosure_of_adjoin_eq hy⟩)).trans
      (normalizedFactorsEquiv hmin hy)

variable {k k' F P}

open scoped Classical in
/-- The place attached by `TauCeti.Place.restrictEquivNormalizedFactors` to a factor is the one
attached to it by the affine-model form of Kummer's theorem, for the model `𝒪_P ⊆ 𝒪'_P`. -/
private theorem coe_restrictEquivNormalizedFactors_symm_apply {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F')
    (γ : {γ : P.ResidueField[X] //
      γ ∈ normalizedFactors (φ.map (IsLocalRing.residue P.integers))}) :
    haveI := TauCeti.integralClosure.isDedekindDomain P.integers F F'
    haveI := moduleFinite_integralClosure_of_adjoin_eq hy
    ((restrictEquivNormalizedFactors k k' F P hmin hy).symm γ).val =
      ((restrictOfPrimeEquivNormalizedFactors k F (IsDiscreteValuationRing.maximalIdeal P.integers)
        (conductor_sup_eq_top_of_adjoin_eq hy)
        (integralClosure.isIntegral ⟨y, mem_integralClosure_of_adjoin_eq hy⟩)).symm
          ((normalizedFactorsEquiv hmin hy).symm γ)).val :=
  rfl

open scoped Classical in
/-- **The relative degree of a Kummer factor is its degree** (Stichtenoth, Corollary 3.3.8): under
monogenicity, the place of `F' / k'` over `P` attached to a normalized irreducible factor `γ` of
the reduction of `φ` has relative degree `deg γ`. -/
@[simp]
theorem relativeDegree_restrictEquivNormalizedFactors_symm_apply {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F')
    (γ : {γ : P.ResidueField[X] //
      γ ∈ normalizedFactors (φ.map (IsLocalRing.residue P.integers))}) :
    relativeDegree k F ((restrictEquivNormalizedFactors k k' F P hmin hy).symm γ).val =
      γ.val.natDegree := by
  have := TauCeti.integralClosure.isDedekindDomain P.integers F F'
  have := moduleFinite_integralClosure_of_adjoin_eq hy
  rw [coe_restrictEquivNormalizedFactors_symm_apply,
    relativeDegree_restrictOfPrimeEquivNormalizedFactors_symm_apply]
  rfl

open scoped Classical in
/-- **The ramification index of a Kummer factor is its multiplicity** (Stichtenoth,
Corollary 3.3.8): under monogenicity, the place of `F' / k'` over `P` attached to a normalized
irreducible factor `γ` of the reduction of `φ` has ramification index the multiplicity of `γ` in
that reduction. -/
@[simp]
theorem ramificationIdx_restrictEquivNormalizedFactors_symm_apply {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F')
    (γ : {γ : P.ResidueField[X] //
      γ ∈ normalizedFactors (φ.map (IsLocalRing.residue P.integers))}) :
    ramificationIdx F ((restrictEquivNormalizedFactors k k' F P hmin hy).symm γ).val =
      multiplicity γ.val (φ.map (IsLocalRing.residue P.integers)) := by
  have := TauCeti.integralClosure.isDedekindDomain P.integers F F'
  have := moduleFinite_integralClosure_of_adjoin_eq hy
  rw [coe_restrictEquivNormalizedFactors_symm_apply,
    ramificationIdx_restrictOfPrimeEquivNormalizedFactors_symm_apply]
  conv_lhs => arg 2; rw [minpoly_eq_of_adjoin_eq hmin hy]
  rfl

open scoped Classical in
/-- **The place attached to a Kummer factor is the one where that factor vanishes**: under
monogenicity, if `Q ∈ 𝒪_P[X]` reduces to a normalized irreducible factor of the reduction of
`φ`, then `Q (y)` has a zero at the place of `F' / k'` attached to that factor. -/
theorem valuation_integersEval_restrictEquivNormalizedFactors_symm_apply_lt_one
    {φ : P.integers[X]} (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F') {Q : P.integers[X]}
    (hQ : Q.map (IsLocalRing.residue P.integers) ∈
      normalizedFactors (φ.map (IsLocalRing.residue P.integers))) :
    ((restrictEquivNormalizedFactors k k' F P hmin hy).symm
        ⟨Q.map (IsLocalRing.residue P.integers), hQ⟩).val.valuation (P.integersEval y Q) < 1 := by
  have := TauCeti.integralClosure.isDedekindDomain P.integers F F'
  have := moduleFinite_integralClosure_of_adjoin_eq hy
  have h := valuation_restrictOfPrimeEquivNormalizedFactors_symm_apply_lt_one (k' := k')
    (F' := F') k F (IsDiscreteValuationRing.maximalIdeal P.integers)
    (conductor_sup_eq_top_of_adjoin_eq hy)
    (integralClosure.isIntegral ⟨y, mem_integralClosure_of_adjoin_eq hy⟩) (Q := Q)
    ((normalizedFactorsEquiv hmin hy).symm ⟨Q.map (IsLocalRing.residue P.integers), hQ⟩).property
  -- `Q (y)` computed in `F'` is the image of `Q (y)` computed in `𝒪'_P`.
  have heval : algebraMap (integralClosure P.integers F') F'
      (aeval (⟨y, mem_integralClosure_of_adjoin_eq hy⟩ : integralClosure P.integers F') Q) =
        P.integersEval y Q := by
    rw [← aeval_algebraMap_apply, integersEval_eq_aeval_map, aeval_map_algebraMap]
    rfl
  rw [heval] at h
  rwa [coe_restrictEquivNormalizedFactors_symm_apply]

open scoped Classical in
/-- **The number of places over a place, under monogenicity** (Stichtenoth, Corollary 3.3.8):
when `𝒪'_P = 𝒪_P[y]`, the places of `F' / k'` over `P` are as many as the distinct monic
irreducible factors of the reduction of `φ` modulo `P`. -/
theorem natCard_setOf_restrict_eq {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hy : Algebra.adjoin P.integers {y} = integralClosure P.integers F') :
    Nat.card {P' : Place k' F' | P'.restrict k F = P} =
      (normalizedFactors (φ.map (IsLocalRing.residue P.integers))).toFinset.card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr ((restrictEquivNormalizedFactors k k' F P hmin hy).trans
    (Equiv.subtypeEquivRight fun _ ↦ Multiset.mem_toFinset.symm))

end Monogenic

end Place

end TauCeti
