/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Bivariate
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
import Mathlib.RingTheory.Localization.Integral
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Relation
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Degree

/-!
# Algebraic relations between two meromorphic functions

Let `X` be a compact connected Riemann surface and `f`, `g` meromorphic functions on `X`. If `f`
takes two distinct values, then `f : X → OnePoint ℂ` is a finite holomorphic map of some degree
`deg f`, and `g` is a root of a monic polynomial of degree `deg f` whose coefficients are
rational functions of `f`
(`TauCeti.RiemannSurface.MeromorphicFunction.exists_monic_natDegree_eq_degree_eval₂_eq_zero`).
Clearing denominators gives a nonzero bivariate polynomial `P ∈ ℂ[X][Y]` with `P(f, g) = 0` whose
degree in `Y` is at most `deg f`; for constant `f = c` the polynomial `X - c` will do
(`TauCeti.RiemannSurface.MeromorphicFunction.exists_aevalAeval_eq_zero_natDegree_le_degree`).

A meromorphic function on a connected Riemann surface taking two distinct values is transcendental
over `ℂ`: a root of a nonzero polynomial would take values in the finite set of its roots together
with `∞`, hence be constant
(`TauCeti.RiemannSurface.MeromorphicFunction.transcendental_of_exists_apply_ne`). When both
`f` and `g` take two distinct values, there are two relations, read as polynomials in two
variables: one of degree at most `deg f` in `g`, and, exchanging the roles of `f` and `g`, one of
degree at most `deg g` in `f`. A common irreducible factor of the two is again a relation
(`TauCeti.exists_aeval_eq_zero_degreeOf_le`), and it has **both** bounds. If only one of `f`, `g`
takes two distinct values, the other is a constant `c`, and `X₁ - c` or `X₀ - c` is such a
relation. So `f` and `g`, one of them nonconstant, satisfy a nonzero relation `P(f, g) = 0` of
degree at most `deg f` in the second variable and at most `deg g` in the first
(`TauCeti.RiemannSurface.MeromorphicFunction.exists_aeval_eq_zero_degreeOf_le_degree`). For two
elliptic functions, read on the torus, this is Whittaker and Watson's algebraic relation between
two elliptic functions.

## Main results

* `TauCeti.RiemannSurface.MeromorphicFunction.transcendental_of_exists_apply_ne`: a nonconstant
  meromorphic function on a connected Riemann surface is transcendental over `ℂ`.
* `TauCeti.RiemannSurface.MeromorphicFunction.exists_aevalAeval_eq_zero_natDegree_le_degree`:
  `g` satisfies a nonzero relation `P(f, g) = 0` of degree at most `deg f` in `g`.
* `TauCeti.RiemannSurface.MeromorphicFunction.exists_aeval_eq_zero_degreeOf_le_degree`: if `f` or
  `g` is nonconstant, they satisfy a nonzero relation `P(f, g) = 0` of degree at most `deg f` in
  the second variable and at most `deg g` in the first.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §20.54.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §8.
-/

public section

open Polynomial Set OnePoint
open scoped Manifold Polynomial.Bivariate

namespace TauCeti.RiemannSurface.MeromorphicFunction

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ConnectedSpace X] [CompactSpace X] [T2Space X] {f g : MeromorphicFunction X}

omit [CompactSpace X] [T2Space X] in
/-- **A nonconstant meromorphic function is transcendental.** A meromorphic function on a
connected Riemann surface which takes two distinct values is not a root of a nonzero polynomial
over `ℂ`: otherwise it would take values in the finite set of roots together with `∞`, hence be
constant. -/
theorem transcendental_of_exists_apply_ne (hf : ∃ x₁ x₂, f x₁ ≠ f x₂) : Transcendental ℂ f := by
  obtain ⟨x₁, x₂, hne⟩ := hf
  refine fun ⟨p, hp, hpf⟩ ↦ hne ?_
  let T : Set (OnePoint ℂ) := insert ∞ ((↑) '' (p.roots.toFinset : Set ℂ))
  have hT : T.Finite := (p.roots.toFinset.finite_toSet.image _).insert ∞
  have hmaps : MapsTo f univ T := fun x _ ↦ by
    induction h : f x using OnePoint.rec with
    | infty => exact mem_insert ∞ _
    | coe c =>
      have h' := congrArg (fun φ : MeromorphicFunction X ↦ φ x) hpf
      simp only [aeval_apply_of_eq_coe h, coe_zero, OnePoint.coe_eq_coe] at h'
      exact mem_insert_of_mem _ ⟨c, by simpa [Polynomial.mem_roots hp] using h', rfl⟩
  exact isPreconnected_univ.constant_of_mapsTo hT.isDiscrete f.continuous.continuousOn hmaps
    (mem_univ x₁) (mem_univ x₂)

/-- **A relation of degree `deg f` in `g`.** Any two meromorphic functions `f`, `g` on a compact
connected Riemann surface satisfy a nonzero bivariate relation `P(f, g) = 0` whose degree in `g` is
at most the degree of `f` as a map to the Riemann sphere. For constant `f = c` this is the relation
`X - c`, of degree `0` in `g`. -/
theorem exists_aevalAeval_eq_zero_natDegree_le_degree (f g : MeromorphicFunction X) :
    ∃ P : ℂ[X][Y], P ≠ 0 ∧ aevalAeval f g P = 0 ∧ P.natDegree ≤ RiemannSurface.degree f := by
  by_cases hf : ∃ x₁ x₂, f x₁ ≠ f x₂
  swap
  · obtain ⟨c, hc⟩ : f ∈ range (algebraMap ℂ (MeromorphicFunction X)) := by
      by_contra h
      exact hf (exists_apply_ne_of_notMem_range_algebraMap h)
    refine ⟨Polynomial.C (Polynomial.X - Polynomial.C c), C_ne_zero.2 (X_sub_C_ne_zero c), ?_,
      by simp⟩
    simp [aevalAeval, ← hc]
  let β := FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable hf
  have hβ : ⇑β = ⇑f := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  obtain ⟨p, hpm, hpdeg, hpg, -⟩ := exists_monic_natDegree_eq_degree_eval₂_eq_zero β g
  -- The coefficients of `p` are rational functions of the coordinate, pulled back along `β = f`.
  let ψ : RatFunc ℂ →+* MeromorphicFunction X :=
    ((comap β β.holomorphic β.nonconstant).comp ratFuncEquiv.toAlgHom).toRingHom
  have hcoord : comap β β.holomorphic β.nonconstant coordinate = f :=
    ext fun x ↦ by rw [comap_apply, coordinate_apply, hβ]
  have hψ : ψ.comp (algebraMap ℂ[X] (RatFunc ℂ)) = (aeval f).toRingHom := RingHom.ext fun r ↦ by
    simp [ψ, ← aeval_algHom_apply, hcoord]
  let p' : (RatFunc ℂ)[X] := p.map ratFuncEquiv.symm.toRingEquiv.toRingHom
  have hp'g : eval₂ ψ g p' = 0 := by
    rw [eval₂_map, ← hpg]
    congr 1
    exact RingHom.ext fun r ↦ by simp [ψ]
  have hp' : p' ≠ 0 := (hpm.map _).ne_zero
  -- Clearing the denominators of `p'` gives the relation.
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) p',
    IsFractionRing.integerNormalization_eq_zero_iff.not.2 hp', ?_, ?_⟩
  · rw [aevalAeval_eq_eval₂, ← hψ]
    exact IsLocalization.integerNormalization_eval₂_eq_zero _ ψ p' hp'g
  · refine natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦
      (IsFractionRing.coeff_integerNormalization_eq_zero_iff p' n).2 <|
        coeff_eq_zero_of_natDegree_lt ?_
    rwa [natDegree_map_eq_of_injective (RingHom.injective _), hpdeg, hβ]

/-- A meromorphic function `f` with two distinct values and a constant `c` satisfy the relation
`X₁ - c`, of degree `1 ≤ deg f` in the second variable and `0` in the first. -/
private theorem exists_aeval_eq_zero_of_eq_algebraMap (hf : ∃ x₁ x₂, f x₁ ≠ f x₂) {c : ℂ}
    (hg : algebraMap ℂ (MeromorphicFunction X) c = g) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ MvPolynomial.aeval ![f, g] P = 0 ∧
      P.degreeOf 1 ≤ RiemannSurface.degree f ∧ P.degreeOf 0 ≤ RiemannSurface.degree g := by
  let β := FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable hf
  obtain ⟨x, -⟩ := id hf
  have hβ := (localMultiplicity_pos β x).trans_le (localMultiplicity_le_degree β x)
  rw [FiniteHolomorphicMap.coe_ofMDifferentiable] at hβ
  refine ⟨MvPolynomial.X 1 - MvPolynomial.C c, fun h ↦ ?_, by simp [← hg], ?_, ?_⟩
  · simpa using congrArg (MvPolynomial.eval fun _ ↦ c + 1) h
  · refine (MvPolynomial.degreeOf_sub_le 1 _ _).trans ?_
    simp only [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C, ite_true]
    omega
  · refine (MvPolynomial.degreeOf_sub_le 0 _ _).trans ?_
    simp [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]

/-- The relation of degree `deg f` in `g` given by
`TauCeti.RiemannSurface.MeromorphicFunction.exists_aevalAeval_eq_zero_natDegree_le_degree`, as a
polynomial in two variables. -/
private theorem exists_aeval_eq_zero_degreeOf_one_le_degree (f g : MeromorphicFunction X) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ MvPolynomial.aeval ![f, g] P = 0 ∧
      P.degreeOf 1 ≤ RiemannSurface.degree f := by
  obtain ⟨p, hp, hpfg, hpdeg⟩ := exists_aevalAeval_eq_zero_natDegree_le_degree f g
  refine ⟨Bivariate.equivMvPolynomial ℂ p, by simpa using hp, ?_,
    (Bivariate.degreeOf_one_equivMvPolynomial_le p).trans hpdeg⟩
  rw [← Bivariate.aevalAeval_comp_equivMvPolynomial_symm, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, hpfg]

/-- **Algebraic relation between two meromorphic functions.** If one of the meromorphic functions
`f`, `g` on a compact connected Riemann surface takes two distinct values, they satisfy a nonzero
relation `P(f, g) = 0`, for a polynomial `P` in two variables whose degree in the second variable
is at most the degree of `f`, and whose degree in the first is at most the degree of `g`, as maps
to the Riemann sphere. -/
theorem exists_aeval_eq_zero_degreeOf_le_degree
    (hfg : (∃ x₁ x₂, f x₁ ≠ f x₂) ∨ ∃ x₁ x₂, g x₁ ≠ g x₂) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ MvPolynomial.aeval ![f, g] P = 0 ∧
      P.degreeOf 1 ≤ RiemannSurface.degree f ∧ P.degreeOf 0 ≤ RiemannSurface.degree g := by
  -- Exchanging the two variables exchanges the roles of `f` and `g`, and the two degrees.
  have hswap (u v : MeromorphicFunction X) (P : MvPolynomial (Fin 2) ℂ) :
      MvPolynomial.aeval ![u, v] (MvPolynomial.rename (Equiv.swap 0 1) P) =
        MvPolynomial.aeval ![v, u] P := by
    have h : ![u, v] ∘ Equiv.swap 0 1 = ![v, u] := funext fun i ↦ by fin_cases i <;> simp
    rw [MvPolynomial.aeval_rename, h]
  have hdeg (P : MvPolynomial (Fin 2) ℂ) (i : Fin 2) :
      (MvPolynomial.rename (Equiv.swap 0 1) P).degreeOf (Equiv.swap 0 1 i) = P.degreeOf i :=
    MvPolynomial.degreeOf_rename_of_injective (Equiv.injective _) i
  have hne {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) :
      MvPolynomial.rename (Equiv.swap 0 1) P ≠ 0 :=
    (MvPolynomial.rename_injective _ (Equiv.injective _)).ne_iff' (map_zero _) |>.2 hP
  -- The case where `f` takes two distinct values.
  have key (f g : MeromorphicFunction X) (hf : ∃ x₁ x₂, f x₁ ≠ f x₂) :
      ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ MvPolynomial.aeval ![f, g] P = 0 ∧
        P.degreeOf 1 ≤ RiemannSurface.degree f ∧ P.degreeOf 0 ≤ RiemannSurface.degree g := by
    by_cases hg : ∃ x₁ x₂, g x₁ ≠ g x₂
    · -- Combine a relation of degree `deg f` in `g` with one of degree `deg g` in `f`.
      obtain ⟨p, hp, hpfg, hpdeg⟩ := exists_aeval_eq_zero_degreeOf_one_le_degree f g
      obtain ⟨q, hq, hqgf, hqdeg⟩ := exists_aeval_eq_zero_degreeOf_one_le_degree g f
      obtain ⟨P, hP, hPfg, hPdeg⟩ := exists_aeval_eq_zero_degreeOf_le
        (transcendental_of_exists_apply_ne hf) hp hpfg
        (hne hq) (by rw [hswap, hqgf])
      exact ⟨P, hP, hPfg, (hPdeg 1).1.trans hpdeg, (hPdeg 0).2.trans ((hdeg q 1).le.trans hqdeg)⟩
    · obtain ⟨c, hc⟩ : g ∈ Set.range (algebraMap ℂ (MeromorphicFunction X)) := by
        by_contra h
        exact hg (exists_apply_ne_of_notMem_range_algebraMap h)
      exact exists_aeval_eq_zero_of_eq_algebraMap hf hc
  rcases hfg with hf | hg
  · exact key f g hf
  -- Otherwise exchange the roles of `f` and `g`, and the two variables.
  obtain ⟨P, hP, hPgf, hP₁, hP₀⟩ := key g f hg
  exact ⟨MvPolynomial.rename (Equiv.swap 0 1) P, hne hP, by rw [hswap, hPgf],
    (hdeg P 0).le.trans hP₀, (hdeg P 1).le.trans hP₁⟩

end TauCeti.RiemannSurface.MeromorphicFunction
