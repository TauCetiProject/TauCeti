/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.EulerCharacteristic.Fiber
public import TauCeti.Algebra.Homology.LinearHomComplex.Bidual
public import TauCeti.LinearAlgebra.Dual.Rank

/-!
# Strongly even complexes of modules

A complex `C` of modules over a commutative ring `R` is *strongly even*
(`HomologicalComplex.IsStronglyEven`) when every term `Cⁱ` has even rank at every prime of `R`,
that is, when the localization of `Cⁱ` at every prime has even `finrank`. As `finrank` is `0`
for a module that is not finite, a term that is not finitely generated counts as even; the
predicate is meant for complexes of finite modules. For a complex of finite projective modules
it says that each term has locally constant even rank; over a field it says that every term has
even `finrank`, which for finite-dimensional terms is even dimension
(`HomologicalComplex.isStronglyEven_iff_forall_even_finrank`).

Strong evenness concerns the terms only. In determinant computations it is the condition under
which the termwise determinant lines `det Cⁱ` all have even parity, so that rearranging them
introduces no Koszul signs. It is neither implied by nor implies even dimension of every
cohomology group: the acyclic complex `K → K` with identity differential is not strongly even,
while `K² → K²` with differential `diag(1, 0)` is strongly even but has one-dimensional
cohomology in both degrees.

## Main results

* `HomologicalComplex.isStronglyEven_iff_of_iso`: strong evenness depends only on the terms up to
  isomorphism.
* `HomologicalComplex.isStronglyEven_single_iff`, `HomologicalComplex.isStronglyEven_double_iff`:
  one- and two-term complexes.
* `HomologicalComplex.IsStronglyEven.biprod`: direct sums of complexes of finite flat modules.
* `HomologicalComplex.IsStronglyEven.mapExtendScalars`: extension of scalars.
* `CochainComplex.isStronglyEven_shift_iff`: every shift `C⟦n⟧` of a cochain complex is strongly
  even exactly when `C` is.
* `CochainComplex.isStronglyEven_linearDual_iff`: for complexes of finite projective modules,
  the dual complex `C∨` is strongly even exactly when `C` is.
* `HomologicalComplex.IsStronglyEven.even_eulerChar`: a strongly even complex of free modules has
  even Euler characteristic.
* `HomologicalComplex.IsStronglyEven.even_homologyEulerChar` and
  `HomologicalComplex.IsStronglyEven.even_homologyEulerChar_fiber`: a bounded strongly even complex
  has even cohomological Euler characteristic over a field, and over every residue field of the
  base ring.

The value of the Euler characteristic is not invariant under shifts, only its parity:
`K²` in degree `-1` has Euler characteristic `-2` and its shift to degree `0` has `2`.

## References

* A. Abdurrahman, A. Venkatesh, *Symplectic L-functions and symplectic Reidemeister torsion
  (mod squares)*, Invent. Math. 241 (2025); arXiv:2303.13436v1, Appendix B.4.1, where strongly
  even complexes are introduced for their termwise determinants.
-/

public section

open CategoryTheory CategoryTheory.Limits Module

universe u v

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- A complex of `R`-modules is **strongly even** when each of its terms has even rank at every
prime of `R`: for every index `i` and every prime `p`, the localization of `Cⁱ` at `p` has even
`finrank`. Since `finrank` is `0` for modules that are not finite, a term that is not finitely
generated counts as even. Over a field this says that every term has even `finrank`, that is,
even dimension when the terms are finite-dimensional. -/
def IsStronglyEven (C : HomologicalComplex (ModuleCat.{v} R) c) : Prop :=
  ∀ i (p : PrimeSpectrum R), Even (rankAtStalk (C.X i) p)

variable {C D : HomologicalComplex (ModuleCat.{v} R) c}

/-- The defining property of a strongly even complex. -/
theorem isStronglyEven_iff : C.IsStronglyEven ↔ ∀ i (p : PrimeSpectrum R),
    Even (rankAtStalk (C.X i) p) :=
  Iff.rfl

/-- Each term of a strongly even complex has even rank at each prime. -/
theorem IsStronglyEven.even_rankAtStalk (hC : C.IsStronglyEven) (i : ι) (p : PrimeSpectrum R) :
    Even (rankAtStalk (C.X i) p) :=
  hC i p

/-- Strong evenness depends only on the terms, up to isomorphism in each degree. -/
theorem isStronglyEven_iff_of_iso_X (e : ∀ i, C.X i ≅ D.X i) :
    C.IsStronglyEven ↔ D.IsStronglyEven := by
  have h (i : ι) : rankAtStalk (R := R) (C.X i) = rankAtStalk (D.X i) :=
    rankAtStalk_eq_of_equiv (e i).toLinearEquiv
  simp only [isStronglyEven_iff, h]

/-- Isomorphic complexes are simultaneously strongly even. -/
theorem isStronglyEven_iff_of_iso (e : C ≅ D) : C.IsStronglyEven ↔ D.IsStronglyEven :=
  isStronglyEven_iff_of_iso_X fun i ↦ (eval _ c i).mapIso e

/-- A complex all of whose terms are zero, such as the zero complex, is strongly even. -/
theorem isStronglyEven_of_forall_isZero (h : ∀ i, IsZero (C.X i)) : C.IsStronglyEven := by
  intro i p
  have := ModuleCat.isZero_iff_subsingleton.1 (h i)
  simp

/-- The zero complex is strongly even. -/
theorem isStronglyEven_of_isZero (h : IsZero C) : C.IsStronglyEven :=
  isStronglyEven_of_forall_isZero fun i ↦ (eval _ c i).map_isZero h

/-- A complex of free modules is strongly even exactly when every term has even `finrank`. In
particular, a complex of finite-dimensional vector spaces is strongly even exactly when every
term has even dimension. -/
theorem isStronglyEven_iff_forall_even_finrank [Nontrivial R] [∀ i, Module.Free R (C.X i)] :
    C.IsStronglyEven ↔ ∀ i, Even (finrank R (C.X i)) := by
  simp only [isStronglyEven_iff, rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
    forall_const]

section single

variable [DecidableEq ι]

/-- A module placed in a single degree is a strongly even complex exactly when it has even rank
at every prime. -/
@[simp]
theorem isStronglyEven_single_iff (j : ι) (M : ModuleCat.{v} R) :
    ((single (ModuleCat.{v} R) c j).obj M).IsStronglyEven ↔
      ∀ p : PrimeSpectrum R, Even (rankAtStalk M p) := by
  refine ⟨fun h p ↦ ?_, fun h i p ↦ ?_⟩
  · simpa [rankAtStalk_eq_of_equiv (singleObjXSelf c j M).toLinearEquiv] using h j p
  · by_cases hij : i = j
    · subst hij
      simpa [rankAtStalk_eq_of_equiv (singleObjXSelf c i M).toLinearEquiv] using h p
    · have := ModuleCat.isZero_iff_subsingleton.1 (isZero_single_obj_X c j M i hij)
      simp

end single

/-- The two-term complex `f : X₀ ⟶ X₁` in distinct degrees `i₀` and `i₁` is strongly even exactly
when both `X₀` and `X₁` have even rank at every prime; the map `f` plays no role. -/
theorem isStronglyEven_double_iff {X₀ X₁ : ModuleCat.{v} R} (f : X₀ ⟶ X₁) {i₀ i₁ : ι}
    (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) :
    (double f hi₀₁).IsStronglyEven ↔ (∀ p : PrimeSpectrum R, Even (rankAtStalk X₀ p)) ∧
      ∀ p : PrimeSpectrum R, Even (rankAtStalk X₁ p) := by
  have h₀ := rankAtStalk_eq_of_equiv (R := R) (doubleXIso₀ f hi₀₁).toLinearEquiv
  have h₁ := rankAtStalk_eq_of_equiv (R := R) (doubleXIso₁ f hi₀₁ h).toLinearEquiv
  refine ⟨fun hC ↦ ⟨fun p ↦ h₀ ▸ hC i₀ p, fun p ↦ h₁ ▸ hC i₁ p⟩, fun ⟨hX₀, hX₁⟩ i p ↦ ?_⟩
  by_cases hi₀ : i = i₀
  · subst hi₀
    exact h₀ ▸ hX₀ p
  by_cases hi₁ : i = i₁
  · subst hi₁
    exact h₁ ▸ hX₁ p
  have := ModuleCat.isZero_iff_subsingleton.1 (isZero_double_X f hi₀₁ i hi₀ hi₁)
  simp

/-- The direct sum of two strongly even complexes of finite flat modules is strongly even. -/
theorem IsStronglyEven.biprod [∀ i, Module.Finite R (C.X i)] [∀ i, Module.Flat R (C.X i)]
    [∀ i, Module.Finite R (D.X i)] [∀ i, Module.Flat R (D.X i)]
    (hC : C.IsStronglyEven) (hD : D.IsStronglyEven) : (C ⊞ D).IsStronglyEven := by
  intro i p
  rw [rankAtStalk_eq_of_equiv
      ((biprodXIso C D i).trans (ModuleCat.biprodIsoProd (C.X i) (D.X i))).toLinearEquiv,
    rankAtStalk_prod, Pi.add_apply]
  exact (hC i p).add (hD i p)

/-- Extension of scalars along an algebra `R → S` preserves strong evenness of complexes of
finite flat modules: the rank of `S ⊗[R] M` at a prime of `S` is the rank of `M` at its
contraction. -/
theorem IsStronglyEven.mapExtendScalars {S : Type*} [CommRing S] [Algebra R S]
    [∀ i, Module.Finite R (C.X i)] [∀ i, Module.Flat R (C.X i)] (hC : C.IsStronglyEven) :
    (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj C).IsStronglyEven :=
  by
  intro i p
  rw [Functor.mapHomologicalComplex_obj_X,
    rankAtStalk_eq_of_equiv (ModuleCat.extendScalarsAlgebraMapIso (C.X i)).toLinearEquiv,
    rankAtStalk_baseChange]
  exact hC i _

/-- A strongly even complex of free modules has even Euler characteristic. No boundedness is
needed: Mathlib's Euler characteristic is a `finsum`, which is `0` when infinitely many terms
are nonzero. -/
theorem IsStronglyEven.even_eulerChar [c.EulerCharSigns] [Nontrivial R]
    [∀ i, Module.Free R (C.X i)]
    (hC : C.IsStronglyEven) : Even C.eulerChar := by
  rw [isStronglyEven_iff_forall_even_finrank] at hC
  rw [eulerChar, GradedObject.eulerChar]
  exact finsum_induction _ Even.zero (fun _ _ ↦ Even.add) fun i ↦ (hC i).natCast.mul_left _

end HomologicalComplex

namespace CochainComplex

open HomologicalComplex

section shift

variable {R : Type u} [CommRing R]

/-- A shift of a cochain complex is strongly even exactly when the complex is: the terms of
`C⟦n⟧` are those of `C`, moved across `n` degrees. -/
@[simp]
theorem isStronglyEven_shift_iff (C : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    (C⟦n⟧).IsStronglyEven ↔ C.IsStronglyEven := by
  have h (i m : ℤ) (hm : m = i + n) : rankAtStalk (R := R) ((C⟦n⟧).X i) = rankAtStalk (C.X m) :=
    rankAtStalk_eq_of_equiv (C.shiftFunctorObjXIso n i m hm).toLinearEquiv
  exact ⟨fun hC i ↦ h (i - n) i (by lia) ▸ hC (i - n), fun hC i ↦ h i (i + n) rfl ▸ hC (i + n)⟩

end shift

section dual

variable {R : Type u} [CommRing R] (C : CochainComplex (ModuleCat.{u} R) ℤ)

/-- For a complex of finite projective modules, the dual complex `C∨` is strongly even exactly
when `C` is: its term in degree `n` is the dual of the term of `C` in degree `-n`, which has the
same rank at every prime. -/
@[simp]
theorem isStronglyEven_linearDual_iff [∀ i, Module.Finite R (C.X i)]
    [∀ i, Module.Projective R (C.X i)] :
    (linearDual R C).IsStronglyEven ↔ C.IsStronglyEven := by
  have h (p n : ℤ) (hpn : p + n = 0) :
      rankAtStalk (R := R) ((linearDual R C).X n) = rankAtStalk (C.X p) :=
    (rankAtStalk_eq_of_equiv (linearDualXEquiv C hpn)).trans
      (TauCeti.Module.rankAtStalk_dual R (C.X p))
  exact ⟨fun hC i ↦ h i (-i) (add_neg_cancel i) ▸ hC (-i),
    fun hC n ↦ h (-n) n (neg_add_cancel n) ▸ hC (-n)⟩

end dual


end CochainComplex

namespace HomologicalComplex

/-- **Even cohomological Euler characteristic.** A bounded strongly even complex of
finite-dimensional vector spaces has even cohomological Euler characteristic. The individual
cohomology groups may be odd-dimensional, as for `K² → K²` with differential `diag(1, 0)`; only
their alternating sum is even. -/
theorem IsStronglyEven.even_homologyEulerChar {K : Type u} [Field K]
    {C : CochainComplex (ModuleCat.{v} K) ℤ} (hC : C.IsStronglyEven)
    [∀ i, Module.Finite K (C.X i)] (a b : ℤ) [C.IsStrictlyGE a] [C.IsStrictlyLE b] :
    Even C.homologyEulerChar := by
  rw [← CochainComplex.eulerChar_eq_homologyEulerChar C (fun _ ↦ inferInstance) a b]
  exact hC.even_eulerChar

/-- **Even cohomological Euler characteristic on every fibre.** For a bounded strongly even
complex `C` of finite flat modules over a commutative ring `R`, and every prime `p` of `R`, the
cohomology of `κ(p) ⊗ C` has even Euler characteristic. The cohomology groups themselves need
not have constant or even dimension. -/
theorem IsStronglyEven.even_homologyEulerChar_fiber {R : Type u} [CommRing R]
    {C : CochainComplex (ModuleCat.{u} R) ℤ} (hC : C.IsStronglyEven)
    [∀ i, Module.Finite R (C.X i)] [∀ i, Module.Flat R (C.X i)] (a b : ℤ)
    [C.IsStrictlyGE a] [C.IsStrictlyLE b] (p : PrimeSpectrum R) :
    Even (((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj C).homologyEulerChar := by
  rw [CochainComplex.homologyEulerChar_extendScalars_eq_sum_finrank C (fun _ ↦ inferInstance) a b]
  refine Finset.even_sum _ fun i _ ↦ Even.mul_left ?_ _
  rw [p.asIdeal.finrank_fiber_eq_rankAtStalk]
  exact (hC i p).natCast

end HomologicalComplex
