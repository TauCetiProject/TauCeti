/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.FiniteField
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.TotallyIsotropic
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Quaternary quadratic forms over finite fields

A quadric surface in `ℙ³` over a field `K` is the zero locus of a nonzero quadratic form `Q` on a
four-dimensional space `V`, and `Q` is determined by the surface up to a nonzero scalar. The group
`PGL(V)` therefore acts on quadric surfaces through *similarity* of their equations: `Q₁` and `Q₂`
cut out surfaces in the same orbit exactly when `c • Q₁` is isometric to `Q₂` for some unit `c`.
When two is invertible in `K`, the quadric surface is geometrically irreducible exactly when `Q`
has rank at least three, that is, when the radical of `Q` has dimension at most one; this
comparison is standard and is not formalized here.

Over a finite field `K` in which two is invertible, this file shows that these forms fall into
exactly three similarity classes, according to two invariants: the dimension of the radical, and
the existence of a two-dimensional totally isotropic subspace, that is, of a line on the surface
defined over `K`.

* **The cone.** A form with a radical line is similar to every other such form, because any two
  regular ternary forms over `K` are similar. Its surface is the cone over a smooth conic.
* **The split smooth quadric.** A regular form with a totally isotropic plane is isometric to the
  sum of two hyperbolic planes, the equation `x₀ x₁ - x₂ x₃` of `ℙ¹ × ℙ¹`.
* **The non-split smooth quadric.** A regular form without a totally isotropic plane is isometric
  to the sum of a hyperbolic plane and the anisotropic binary form, which is unique over `K`.

For regular forms the split case is also detected by the discriminant: a totally isotropic plane
exists exactly when the discriminant is trivial. Similar regular quaternary forms are isometric,
since scaling a form of even dimension does not change its discriminant.

## Main results

* `QuadraticForm.exists_isTotallyIsotropic_finrank_eq_two_iff_discr_eq_zero`: a regular
  quaternary form over a finite field has a totally isotropic plane exactly when its discriminant
  is trivial.
* `QuadraticForm.equivalent_iff_exists_isTotallyIsotropic_finrank_eq_two_iff`: two regular
  quaternary forms over a finite field are isometric exactly when both or neither have a totally
  isotropic plane.
* `QuadraticForm.exists_units_smul_equivalent_iff_of_finrank_eq_four`: **the three orbits**. A
  quaternary form whose radical has dimension at most one is similar to another quaternary form
  exactly when their radicals have the same dimension and both or neither have a totally isotropic
  plane.
* `QuadraticForm.exists_units_smul_equivalent_zero_prod_iff`,
  `QuadraticForm.exists_units_smul_equivalent_hyperbolicPlane_prod_self_iff` and
  `QuadraticForm.exists_units_smul_equivalent_hyperbolicPlane_prod_iff`: the orbits of the cone,
  of the split quadric and of the non-split quadric, through representatives.

## References

* J. Bergström, C. Faber and S. Payne, *Polynomial point counts and odd cohomology vanishing on
  moduli spaces of stable curves*, Ann. of Math. (2) **199** (2024), §6.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society (2005), Chapter II, §3.
-/

public section

open Module QuadraticMap TauCeti

namespace QuadraticForm

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [Invertible (2 : K)] in
/-- Similar quadratic forms have totally isotropic subspaces of the same dimensions. -/
private theorem exists_isTotallyIsotropic_finrank_eq_iff_of_equivalent_smul
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} {c : Kˣ}
    (h : ((c : K) • Q₁).Equivalent Q₂) (k : ℕ) :
    (∃ U : Submodule K V, Q₁.IsTotallyIsotropic U ∧ finrank K U = k) ↔
      ∃ U : Submodule K W, Q₂.IsTotallyIsotropic U ∧ finrank K U = k := by
  simpa only [isTotallyIsotropic_smul_iff c.isUnit] using
    h.exists_isTotallyIsotropic_finrank_eq_iff k

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- A regular quaternary form has a totally isotropic plane exactly when its Witt index is two. -/
private theorem exists_isTotallyIsotropic_finrank_eq_two_iff_wittIndex_eq_two
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) (hV : finrank K V = 4) :
    (∃ U : Submodule K V, Q.IsTotallyIsotropic U ∧ finrank K U = 2) ↔
      (formClass Q hQ).wittIndex = 2 := by
  have hle := (formClass Q hQ).two_mul_wittIndex_le_rank
  rw [rank_formClass, hV] at hle
  constructor
  · rintro ⟨U, hU, hU2⟩
    have := hU.finrank_le_wittIndex hQ
    omega
  · intro h
    obtain ⟨U, -, hU, hUrank⟩ := isTotallyIsotropic_bot.exists_le_finrank_eq_wittIndex hQ
    exact ⟨U, hU, hUrank.trans h⟩

variable [Finite K]

/-- Over a finite field a regular quaternary form has Witt index one or two, and in the first case
its anisotropic part has rank two. -/
private theorem wittIndex_formClass_eq_two_or_of_finrank_eq_four {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hV : finrank K V = 4) :
    (formClass Q hQ).wittIndex = 2 ∨
      ((formClass Q hQ).wittIndex = 1 ∧ (formClass Q hQ).anisotropicPart.rank = 2) := by
  have hrank := (formClass Q hQ).rank_eq_two_mul_wittIndex_add
  have ha := (formClass Q hQ).rank_anisotropicPart_le_two_of_finite
  rw [rank_formClass, hV] at hrank
  omega

/-- **Split quaternary forms over a finite field.** A regular quaternary form over a finite field
in which two is invertible has a totally isotropic plane exactly when its discriminant is
trivial. -/
theorem exists_isTotallyIsotropic_finrank_eq_two_iff_discr_eq_zero {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (hV : finrank K V = 4) :
    (∃ U : Submodule K V, Q.IsTotallyIsotropic U ∧ finrank K U = 2) ↔
      RegularFormClass.discr (formClass Q hQ) = 0 := by
  rw [exists_isTotallyIsotropic_finrank_eq_two_iff_wittIndex_eq_two hQ hV]
  have hdec := (formClass Q hQ).wittDecomposition
  have h2 : (2 : ℕ) • squareClass (-1 : Kˣ) = 0 :=
    ZModModule.char_nsmul_eq_zero 2 (squareClass (-1 : Kˣ) : SquareClassGroup K)
  rcases wittIndex_formClass_eq_two_or_of_finrank_eq_four hQ hV with hw | ⟨hw, ha⟩
  · have ha0 : (formClass Q hQ).anisotropicPart = 0 := by
      have hrank := (formClass Q hQ).rank_eq_two_mul_wittIndex_add
      rw [rank_formClass, hV, hw] at hrank
      exact RegularFormClass.rank_eq_zero_iff.mp (by omega)
    refine iff_of_true hw ?_
    rw [hdec, hw, ha0, add_zero, RegularFormClass.discr_nsmul,
      RegularFormClass.discr_hyperbolicClass, h2]
  · -- With Witt index one the class is `ℍ + a`, with `a` anisotropic binary of discriminant
    -- different from `[-1]`.
    refine iff_of_false (by omega) fun h ↦ ?_
    rw [hdec, hw, one_nsmul, RegularFormClass.discr_add,
      RegularFormClass.discr_hyperbolicClass] at h
    refine (RegularFormClass.not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two ha).mpr ?_
      (formClass Q hQ).anisotropic_anisotropicPart
    rw [← ZModModule.neg_eq_self (squareClass (-1 : Kˣ))]
    exact eq_neg_of_add_eq_zero_right h

/-- **Isometry of regular quaternary forms over a finite field.** Two regular quaternary forms over
a finite field in which two is invertible are isometric exactly when both or neither have a
totally isotropic plane. -/
theorem equivalent_iff_exists_isTotallyIsotropic_finrank_eq_two_iff {Q₁ : QuadraticForm K V}
    {Q₂ : QuadraticForm K W} (h₁ : Q₁.Nondegenerate) (h₂ : Q₂.Nondegenerate)
    (hV : finrank K V = 4) (hW : finrank K W = 4) :
    Q₁.Equivalent Q₂ ↔
      ((∃ U : Submodule K V, Q₁.IsTotallyIsotropic U ∧ finrank K U = 2) ↔
        ∃ U : Submodule K W, Q₂.IsTotallyIsotropic U ∧ finrank K U = 2) := by
  rw [← formClass_eq_iff Q₁ h₁ Q₂ h₂, RegularFormClass.eq_iff_rank_eq_and_wittIndex_eq_of_finite
      (by rw [rank_formClass, hV]; decide),
    rank_formClass, rank_formClass, hV, hW,
    exists_isTotallyIsotropic_finrank_eq_two_iff_wittIndex_eq_two h₁ hV,
    exists_isTotallyIsotropic_finrank_eq_two_iff_wittIndex_eq_two h₂ hW]
  have := wittIndex_formClass_eq_two_or_of_finrank_eq_four h₁ hV
  have := wittIndex_formClass_eq_two_or_of_finrank_eq_four h₂ hW
  omega

/-- **The orbits of quadric surfaces over a finite field.** Let `Q₁` and `Q₂` be quaternary forms
over a finite field in which two is invertible, and let the radical of `Q₁` have dimension at most
one. Then `c • Q₁` is isometric to `Q₂` for some unit `c` exactly when the radicals have the same
dimension and both or neither of the forms have a totally isotropic plane. There are thus three
orbits: the cone (a radical line), the split smooth quadric and the non-split smooth quadric. -/
theorem exists_units_smul_equivalent_iff_of_finrank_eq_four {Q₁ : QuadraticForm K V}
    {Q₂ : QuadraticForm K W} (hV : finrank K V = 4) (hW : finrank K W = 4)
    (h₁ : finrank K Q₁.radical ≤ 1) :
    (∃ c : Kˣ, ((c : K) • Q₁).Equivalent Q₂) ↔
      finrank K Q₁.radical = finrank K Q₂.radical ∧
        ((∃ U : Submodule K V, Q₁.IsTotallyIsotropic U ∧ finrank K U = 2) ↔
          ∃ U : Submodule K W, Q₂.IsTotallyIsotropic U ∧ finrank K U = 2) := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨?_, exists_isTotallyIsotropic_finrank_eq_iff_of_equivalent_smul h 2⟩
    rw [← radical_smul c.isUnit Q₁]
    exact h.rank_radical_eq
  rintro ⟨hrad, hiso⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₁ with h0 | h1
  · -- Both forms are regular, and regular quaternary forms are similar exactly when isometric.
    have hQ₁ : Q₁.Nondegenerate := by
      rwa [nondegenerate_iff_radical_eq_bot, ← Submodule.finrank_eq_zero]
    have hQ₂ : Q₂.Nondegenerate := by
      rwa [nondegenerate_iff_radical_eq_bot, ← Submodule.finrank_eq_zero, ← hrad]
    refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul]
    exact (equivalent_iff_exists_isTotallyIsotropic_finrank_eq_two_iff hQ₁ hQ₂ hV hW).mpr hiso
  · -- Both forms have a radical line, and their regular parts are ternary.
    exact exists_units_smul_equivalent_of_finrank_radical_eq Q₁ Q₂ (hV.trans hW.symm) hrad
      (by rw [hV, h1]; decide)

/-- **The cone.** A quaternary form over a finite field in which two is invertible is similar to
the sum of the zero form on a line and a regular ternary form `N` exactly when its radical is a
line. -/
theorem exists_units_smul_equivalent_zero_prod_iff {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] {Q : QuadraticForm K V} (hV : finrank K V = 4)
    {N : QuadraticForm K U} (hN : N.Nondegenerate) (hU : finrank K U = 3) :
    (∃ c : Kˣ, ((c : K) • Q).Equivalent ((0 : QuadraticForm K K).prod N)) ↔
      finrank K Q.radical = 1 := by
  have hrad : finrank K ((0 : QuadraticForm K K).prod N).radical = 1 := by
    rw [radical_zero_prod, nondegenerate_iff_radical_eq_bot.mp hN, ← Submodule.map_inl,
      (Submodule.equivMapOfInjective _ LinearMap.inl_injective ⊤).finrank_eq.symm, finrank_top,
      finrank_self]
  have hdim : finrank K (K × U) = 4 := by rw [finrank_prod, finrank_self, hU]
  constructor
  · rintro ⟨c, h⟩
    rw [← radical_smul c.isUnit Q, h.rank_radical_eq, hrad]
  · intro h
    exact exists_units_smul_equivalent_of_finrank_radical_eq Q _ (hV.trans hdim.symm)
      (h.trans hrad.symm) (by rw [hV, h]; decide)

/-- **The split smooth quadric.** A quaternary form over a finite field in which two is invertible
is similar to the sum of two hyperbolic planes, the equation of `ℙ¹ × ℙ¹`, exactly when it is
regular and has a totally isotropic plane. -/
theorem exists_units_smul_equivalent_hyperbolicPlane_prod_self_iff {Q : QuadraticForm K V}
    (hV : finrank K V = 4) :
    (∃ c : Kˣ, ((c : K) • Q).Equivalent ((hyperbolicPlane K).prod (hyperbolicPlane K))) ↔
      Q.Nondegenerate ∧ ∃ U : Submodule K V, Q.IsTotallyIsotropic U ∧ finrank K U = 2 := by
  have hH := nondegenerate_hyperbolicPlane (R := K)
  have hHH := hH.prod hH
  have hdim : finrank K ((Fin 2 → K) × (Fin 2 → K)) = 4 := by simp
  have hiso : ∃ U : Submodule K ((Fin 2 → K) × (Fin 2 → K)),
      ((hyperbolicPlane K).prod (hyperbolicPlane K)).IsTotallyIsotropic U ∧ finrank K U = 2 := by
    rw [exists_isTotallyIsotropic_finrank_eq_two_iff_wittIndex_eq_two hHH hdim,
      formClass_prod _ hH _ hH, formClass_hyperbolicPlane, ← two_nsmul,
      ← add_zero (2 • hyperbolicClass K), RegularFormClass.wittIndex_nsmul_hyperbolicClass_add,
      RegularFormClass.wittIndex_zero]
  constructor
  · rintro ⟨c, h⟩
    refine ⟨?_, (exists_isTotallyIsotropic_finrank_eq_iff_of_equivalent_smul h 2).mpr hiso⟩
    obtain ⟨e⟩ := h
    rw [← nondegenerate_smul_iff c.isUnit Q]
    exact e.symm.nondegenerate_iff.mp hHH
  · rintro ⟨hQ, hU⟩
    refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul]
    exact (equivalent_iff_exists_isTotallyIsotropic_finrank_eq_two_iff hQ hHH hV hdim).mpr
      (iff_of_true hU hiso)

/-- **The non-split smooth quadric.** Let `A` be an anisotropic binary form over a finite field in
which two is invertible. A quaternary form is similar to the sum of a hyperbolic plane and `A`
exactly when it is regular and has no totally isotropic plane. -/
theorem exists_units_smul_equivalent_hyperbolicPlane_prod_iff {U : Type*} [AddCommGroup U]
    [Module K U] [FiniteDimensional K U] {Q : QuadraticForm K V} (hV : finrank K V = 4)
    {A : QuadraticForm K U} (hA : A.Anisotropic) (hU : finrank K U = 2) :
    (∃ c : Kˣ, ((c : K) • Q).Equivalent ((hyperbolicPlane K).prod A)) ↔
      Q.Nondegenerate ∧ ¬∃ U : Submodule K V, Q.IsTotallyIsotropic U ∧ finrank K U = 2 := by
  have hH := nondegenerate_hyperbolicPlane (R := K)
  have hHA := hH.prod hA.nondegenerate
  have hdim : finrank K ((Fin 2 → K) × U) = 4 := by simp [hU]
  have hiso : ¬∃ U' : Submodule K ((Fin 2 → K) × U),
      ((hyperbolicPlane K).prod A).IsTotallyIsotropic U' ∧ finrank K U' = 2 := by
    rw [exists_isTotallyIsotropic_finrank_eq_two_iff_wittIndex_eq_two hHA hdim,
      formClass_prod _ hH _ hA.nondegenerate, formClass_hyperbolicPlane,
      ← one_nsmul (hyperbolicClass K), RegularFormClass.wittIndex_nsmul_hyperbolicClass_add,
      RegularFormClass.wittIndex_eq_zero_iff.mpr ((anisotropic_formClass A _).mpr hA)]
    decide
  constructor
  · rintro ⟨c, h⟩
    refine ⟨?_, fun hQ ↦ hiso ((exists_isTotallyIsotropic_finrank_eq_iff_of_equivalent_smul h 2).mp
      hQ)⟩
    obtain ⟨e⟩ := h
    rw [← nondegenerate_smul_iff c.isUnit Q]
    exact e.symm.nondegenerate_iff.mp hHA
  · rintro ⟨hQ, hU⟩
    refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul]
    exact (equivalent_iff_exists_isTotallyIsotropic_finrank_eq_two_iff hQ hHA hV hdim).mpr
      (iff_of_false hU hiso)

end QuadraticForm
