/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Order
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.PointSeparation
import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Degree
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Bidegree

/-!
# The algebraic relation between two elliptic functions

Any two elliptic functions `f` and `g` for the same period pair `L` satisfy a polynomial relation
`P(f(z), g(z)) = 0` with constant coefficients. If `f` has order `m` and `g` has order `n`, and they
are not both constant, then `P ≠ 0` can be chosen of degree at most `m` in the second variable and
at most `n` in the first. The equation holds off a discrete set, since the values of `f` and `g` at
their poles, and at removable singularities, are arbitrary.

The functions `f` and `g` descend to elements `F` and `G` of the field `M(ℂ / L)` of meromorphic
functions on the torus `ℂ / L`, an algebraic function field of one variable over `ℂ`. If neither is
constant, `F` and `G` are transcendental over `ℂ` and satisfy an irreducible relation of degree at
most `[M(ℂ / L) : ℂ(F)]` in the second variable and at most `[M(ℂ / L) : ℂ(G)]` in the first
(`TauCeti.IsFunctionField.exists_irreducible_aeval_eq_zero_degreeOf_le`). These degrees are the
orders of `f` and `g` (`PeriodPair.IsEllipticFunction.finrank_adjoin_toMeromorphicFunction`). If
`f` is a constant `c`, the relation `X₀ - c` has degree `1`, and `g` has order at least `2`. Two
constants have order `0` and satisfy no relation of degree `0`, so they have to be excluded.

## Main results

* `PeriodPair.IsEllipticFunction.exists_irreducible_eval_eq_zero`: two nonconstant elliptic
  functions satisfy an irreducible relation of degrees bounded by their orders.
* `PeriodPair.IsEllipticFunction.exists_mvPolynomial_eval_eq_zero`: two elliptic functions, not both
  constant, satisfy a nonzero relation of degrees bounded by their orders.
* `PeriodPair.IsEllipticFunction.exists_mvPolynomial_eval_deriv_eq_zero`: a nonconstant elliptic
  function satisfies an algebraic differential equation of the first order.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §20.54 (the algebraic relation connecting two elliptic functions).
-/

public section

open Filter TauCeti TauCeti.RiemannSurface

namespace PeriodPair.IsEllipticFunction

variable {L : PeriodPair} {f g : ℂ → ℂ}

/-- The equation `Xᵢ = c` is a nonzero polynomial relation, linear in `Xᵢ` and of degree `0` in the
other variables. -/
private theorem exists_eval_eq_sub {ι : Type*} [DecidableEq ι] (i : ι) (c : ℂ) :
    ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ (∀ j, P.degreeOf j ≤ if j = i then 1 else 0) ∧
      ∀ v, MvPolynomial.eval v P = v i - c := by
  refine ⟨MvPolynomial.X i - MvPolynomial.C c, fun h ↦ ?_, fun j ↦ ?_, fun v ↦ by simp⟩
  · simpa using congrArg (MvPolynomial.eval fun _ ↦ c + 1) h
  · simpa [MvPolynomial.degreeOf_X] using
      MvPolynomial.degreeOf_sub_le j (MvPolynomial.X i) (MvPolynomial.C c)

/-- **The irreducible relation between two nonconstant elliptic functions.** If neither `f` nor `g`
is constant off a discrete set, there is an irreducible `P ∈ ℂ[X₀, X₁]` with `P(f(z), g(z)) = 0` off
a discrete set, of degree at most the order of `f` in `X₁` and at most the order of `g` in `X₀`. -/
theorem exists_irreducible_eval_eq_zero (hf : L.IsEllipticFunction f)
    (hg : L.IsEllipticFunction g) (hfc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hgc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    ∃ P : MvPolynomial (Fin 2) ℂ, Irreducible P ∧ P.degreeOf 1 ≤ L.ellipticOrder f ∧
      P.degreeOf 0 ≤ L.ellipticOrder g ∧
      (fun z ↦ MvPolynomial.eval ![f z, g z] P) =ᶠ[codiscrete ℂ] 0 := by
  obtain ⟨P, hP, h, h1, h0⟩ := MeromorphicFunction.isFunctionField
    |>.exists_irreducible_aeval_eq_zero_degreeOf_le
      (hf.isAlgebraic_toMeromorphicFunction_iff.not.2 hfc)
      (hg.isAlgebraic_toMeromorphicFunction_iff.not.2 hgc)
  rw [finrank_adjoin_toMeromorphicFunction] at h1 h0
  refine ⟨P, hP, h1, h0, ?_⟩
  -- the relation between the descents is the descent of `P(f, g)`
  have hfg : ∀ i, L.IsEllipticFunction (![f, g] i) := Fin.forall_fin_two.2 ⟨hf, hg⟩
  have hv : (fun i ↦ (hfg i).toMeromorphicFunction) =
      ![hf.toMeromorphicFunction, hg.toMeromorphicFunction] := by
    ext i : 1
    fin_cases i <;> rfl
  have key : (IsEllipticFunction.mvPolynomial_eval hfg P).toMeromorphicFunction =
      algebraMap ℂ _ 0 := by
    rw [toMeromorphicFunction_mvPolynomial_eval hfg, hv, h, map_zero]
  rw [← toMeromorphicFunction_const (L := L), toMeromorphicFunction_eq_iff] at key
  filter_upwards [key] with z hz
  rw [Pi.zero_apply, ← hz]
  congr 2
  ext i
  fin_cases i <;> rfl

/-- **The algebraic relation between two elliptic functions** (Whittaker–Watson, §20.54). If `f` and
`g` are elliptic for `L` and not both constant off a discrete set, there is a nonzero
`P ∈ ℂ[X₀, X₁]` with `P(f(z), g(z)) = 0` off a discrete set, of degree at most the order of `f` in
`X₁` and at most the order of `g` in `X₀`. -/
theorem exists_mvPolynomial_eval_eq_zero (hf : L.IsEllipticFunction f)
    (hg : L.IsEllipticFunction g)
    (hc : (¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) ∨ ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 1 ≤ L.ellipticOrder f ∧
      P.degreeOf 0 ≤ L.ellipticOrder g ∧
      (fun z ↦ MvPolynomial.eval ![f z, g z] P) =ᶠ[codiscrete ℂ] 0 := by
  -- if one of the functions is a constant `c`, the relation is `X₀ = c` or `X₁ = c`
  by_cases hfc : ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c
  · have h2 := hg.two_le_ellipticOrder (hc.resolve_left (not_not.2 hfc))
    obtain ⟨c, hfc⟩ := hfc
    obtain ⟨P, hP, hdeg, heval⟩ := exists_eval_eq_sub (0 : Fin 2) c
    refine ⟨P, hP, (hdeg 1).trans (by simp), (hdeg 0).trans (by rw [ite_eq_left rfl]; omega), ?_⟩
    filter_upwards [hfc] with z hz
    simp [heval, hz]
  by_cases hgc : ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c
  · have h2 := hf.two_le_ellipticOrder hfc
    obtain ⟨c, hgc⟩ := hgc
    obtain ⟨P, hP, hdeg, heval⟩ := exists_eval_eq_sub (1 : Fin 2) c
    refine ⟨P, hP, (hdeg 1).trans (by rw [ite_eq_left rfl]; omega), (hdeg 0).trans (by simp), ?_⟩
    filter_upwards [hgc] with z hz
    simp [heval, hz]
  obtain ⟨P, hP, h⟩ := hf.exists_irreducible_eval_eq_zero hg hfc hgc
  exact ⟨P, hP.ne_zero, h⟩

/-- **An elliptic function satisfies an algebraic differential equation of the first order.** If `f`
is elliptic for `L` of order `m` and not constant off a discrete set, there is a nonzero
`P ∈ ℂ[X₀, X₁]` with `P(f(z), f'(z)) = 0` off a discrete set, of degree at most `m` in `X₁` and at
most `2 m` in `X₀`. For `f = ℘` this is the shape of `℘'² = 4 ℘³ - g₂ ℘ - g₃`, of degree
`2` in `℘'` and `3` in `℘`. -/
theorem exists_mvPolynomial_eval_deriv_eq_zero (hf : L.IsEllipticFunction f)
    (hc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 1 ≤ L.ellipticOrder f ∧
      P.degreeOf 0 ≤ 2 * L.ellipticOrder f ∧
      (fun z ↦ MvPolynomial.eval ![f z, deriv f z] P) =ᶠ[codiscrete ℂ] 0 := by
  obtain ⟨P, hP, h1, h0, h⟩ := hf.exists_mvPolynomial_eval_eq_zero hf.deriv (.inl hc)
  exact ⟨P, hP, h1, h0.trans (L.ellipticOrder_deriv_le_two_mul hf.meromorphic), h⟩

end PeriodPair.IsEllipticFunction
