/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Order
import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.AlgebraicRelation
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor

/-!
# The algebraic relation between two elliptic functions

Let `L` be a period pair and `X = ℂ / L` its torus. The projection `ℂ → X` maps every half-open
period parallelogram bijectively onto `X`
(`PeriodPair.bijOn_orbitRelQuotient_mk_periodParallelogram`). The descent `F` of an elliptic
function `f` to `X` (`PeriodPair.IsEllipticFunction.toMeromorphicFunction`) has the order of `f` at
the class of each point, so its poles on `X` are those of `f` in the parallelogram, with the same
multiplicities. Counting the fibre of `F : X → OnePoint ℂ` over `∞`, the **degree of the descent is
the order of `f`** (`PeriodPair.IsEllipticFunction.degree_toMeromorphicFunction`).

Two meromorphic functions on a compact connected Riemann surface, one of them nonconstant, satisfy
a nonzero polynomial relation of degree at most the degree of the first in the second variable and
at most the degree of the second in the first
(`TauCeti.RiemannSurface.MeromorphicFunction.exists_aeval_eq_zero_degreeOf_le_degree`).
Read through the descent this is Whittaker and Watson's **algebraic relation between two elliptic
functions** (`PeriodPair.IsEllipticFunction.exists_mvPolynomial_eval_eq_zero`): elliptic functions
`f`, `g` of orders `m`, `n`, not both constant off a discrete set, satisfy `P(f, g) = 0` off a
discrete set for a nonzero polynomial `P` of degree at most `n` in the first variable and at most
`m` in the second. For instance `℘` and `℘'`, of orders `2` and `3`, satisfy
`Y² - 4X³ + g₂X + g₃ = 0`, which attains both bounds.

## Main results

* `PeriodPair.bijOn_orbitRelQuotient_mk_periodParallelogram`: a half-open period parallelogram is
  a fundamental domain for the torus.
* `PeriodPair.IsEllipticFunction.degree_toMeromorphicFunction`: the degree of the descent of an
  elliptic function to the torus, as a map to the Riemann sphere, is its order.
* `PeriodPair.IsEllipticFunction.exists_mvPolynomial_eval_eq_zero`: two elliptic functions, one
  of them not constant off a discrete set, satisfy an algebraic relation with the degree bounds of
  Whittaker and Watson.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §20.54, p. 452.
-/

public section

open Filter MeromorphicOn Polynomial Set TauCeti.RiemannSurface
open scoped OnePoint

namespace PeriodPair

variable {L : PeriodPair} {f g : ℂ → ℂ}

/-- The orbit projection `ℂ → ℂ / L`. -/
local notation "mk" => Quotient.mk (AddAction.orbitRel L.lattice ℂ)

variable (L) in
/-- **A period parallelogram is a fundamental domain for the torus:** the projection `ℂ → ℂ / L`
maps the half-open period parallelogram with corner `a` bijectively onto `ℂ / L`. -/
theorem bijOn_orbitRelQuotient_mk_periodParallelogram (a : ℂ) :
    BijOn mk (L.periodParallelogram a) univ := by
  refine ⟨mapsTo_univ _ _, fun z hz w hw h ↦ ?_, fun x _ ↦ ?_⟩
  · exact eq_of_mem_periodParallelogram_of_sub_mem_lattice hz hw
      (L.lattice.orbitRelQuotient_mk_eq_mk_iff.1 h)
  · obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨l, hl, -⟩ := L.existsUnique_add_mem_periodParallelogram a z
    exact ⟨z + l, hl, L.lattice.orbitRelQuotient_mk_eq_mk_iff.2 (by simp)⟩

namespace IsEllipticFunction

/-- **The degree of the descent is the order.** The descent of an elliptic function `f` to the
torus `ℂ / L`, as a map to the Riemann sphere, has degree the order of `f`: its fibre over `∞`
consists of the classes of the poles of `f`, with their multiplicities. -/
theorem degree_toMeromorphicFunction (hf : L.IsEllipticFunction f) :
    TauCeti.RiemannSurface.degree hf.toMeromorphicFunction = L.ellipticOrder f := by
  set F := hf.toMeromorphicFunction
  -- The pole order of `F` at a point of the torus.
  let h : AddAction.orbitRel.Quotient L.lattice ℂ → ℕ := fun x ↦
    (-(MeromorphicFunction.order x F).untop₀).toNat
  have hmk (z : ℂ) : (-divisor f univ z).toNat = h (mk z) := by
    rw [divisor_apply (meromorphicOn_univ.2 hf.meromorphic) (mem_univ z),
      ← order_toMeromorphicFunction_mk]
  have hsupp : Function.support h ⊆ F ⁻¹' {∞} := fun x hx ↦ by
    by_contra hx'
    refine hx ?_
    have h0 := WithTop.untop₀_nonneg.2 (MeromorphicFunction.order_nonneg_iff.2 hx')
    simp only [h]
    omega
  -- The order of `f` is the sum of the pole orders of `F` over the poles of `F`.
  have hsum : L.ellipticOrder f = ∑ᶠ x ∈ F ⁻¹' {∞}, h x := by
    rw [ellipticOrder_def, finsum_mem_def (s := F ⁻¹' {∞}), indicator_eq_self.2 hsupp,
      ← finsum_mem_univ h]
    exact finsum_mem_eq_of_bijOn _ (L.bijOn_orbitRelQuotient_mk_periodParallelogram 0)
      fun z _ ↦ hmk z
  rw [hsum]
  by_cases hne : ∃ x₁ x₂, F x₁ ≠ F x₂
  · -- At a pole, the pole order of `F` is its local multiplicity.
    let β := FiniteHolomorphicMap.ofMDifferentiable F.mdifferentiable hne
    have hdeg := fiberMultiplicitySum_eq_degree β.holomorphic β.not_eventuallyConst ∞
    rw [FiniteHolomorphicMap.coe_ofMDifferentiable] at hdeg
    rw [← hdeg, fiberMultiplicitySum_def]
    refine finsum_mem_congr rfl fun x hx ↦ ?_
    simp [h, MeromorphicFunction.order_eq_neg_localMultiplicity hne hx]
  · -- A constant `F` is not the constant `∞`, so it has no poles and degree `0`.
    push Not at hne
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (AddAction.orbitRel.Quotient L.lattice ℂ))
    have hF : ⇑F = fun _ ↦ F x₀ := funext fun x ↦ hne x x₀
    have hpole : F ⁻¹' {∞} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      F.coe_ne_infty (funext fun y ↦ (hne y x).trans hx)
    rw [hpole, finsum_mem_empty, hF, degree_const]

/-- The descent of an elliptic function that is not constant off a discrete set takes two
distinct values on the torus. -/
private theorem exists_toMeromorphicFunction_ne (hf : L.IsEllipticFunction f)
    (hc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    ∃ x₁ x₂, hf.toMeromorphicFunction x₁ ≠ hf.toMeromorphicFunction x₂ := by
  refine MeromorphicFunction.exists_apply_ne_of_notMem_range_algebraMap fun ⟨c, hc'⟩ ↦ hc ⟨c, ?_⟩
  rw [← toMeromorphicFunction_eq_iff hf (.const L c), toMeromorphicFunction_const, hc']

/-- A polynomial in two elliptic functions descends to the same polynomial in their descents, so
it vanishes off a discrete set when the latter vanishes. -/
private theorem eventuallyEq_eval_zero (hf : L.IsEllipticFunction f)
    (hg : L.IsEllipticFunction g) {P : MvPolynomial (Fin 2) ℂ}
    (hP : MvPolynomial.aeval ![hf.toMeromorphicFunction, hg.toMeromorphicFunction] P = 0) :
    (fun z ↦ MvPolynomial.eval ![f z, g z] P) =ᶠ[codiscrete ℂ] 0 := by
  let a : L.ellipticSubalgebra := ⟨f, mem_ellipticSubalgebra.2 hf⟩
  let b : L.ellipticSubalgebra := ⟨g, mem_ellipticSubalgebra.2 hg⟩
  -- The function `z ↦ P(f z, g z)` is the elliptic function `P(a, b)`.
  have hab : ((MvPolynomial.aeval ![a, b] P : L.ellipticSubalgebra) : ℂ → ℂ) =
      fun z ↦ MvPolynomial.eval ![f z, g z] P := funext fun z ↦ by
    have hz : (fun i ↦ ((Pi.evalAlgHom ℂ (fun _ ↦ ℂ) z).comp L.ellipticSubalgebra.val)
        (![a, b] i)) = ![f z, g z] := funext fun i ↦ by fin_cases i <;> simp [a, b]
    have h := MvPolynomial.comp_aeval_apply (f := ![a, b])
      ((Pi.evalAlgHom ℂ (fun _ ↦ ℂ) z).comp L.ellipticSubalgebra.val) P
    rw [hz, AlgHom.comp_apply, Pi.evalAlgHom_apply, Subalgebra.coe_val] at h
    simpa [MvPolynomial.coe_aeval_eq_eval] using h
  have h := (mem_ellipticSubalgebra.1 (MvPolynomial.aeval ![a, b] P).property)
  have hzero : h.toMeromorphicFunction = (IsEllipticFunction.const L 0).toMeromorphicFunction := by
    have hab' : (fun i ↦ L.toMeromorphicFunctionAlgHom (![a, b] i)) =
        ![hf.toMeromorphicFunction, hg.toMeromorphicFunction] := funext fun i ↦ by
      fin_cases i <;> simp [a, b]
    rw [toMeromorphicFunction_const, map_zero, ← toMeromorphicFunctionAlgHom_apply,
      MvPolynomial.comp_aeval_apply, hab', hP]
  have := (toMeromorphicFunction_eq_iff h _).1 hzero
  rwa [hab] at this

/-- **The algebraic relation between two elliptic functions** (Whittaker–Watson §20.54). Two
elliptic functions `f` and `g` for `L`, not both constant off a discrete set, satisfy
`P(f, g) = 0` off a discrete set for a nonzero polynomial `P` in two variables whose degree in the
second variable is at most the order of `f`, and whose degree in the first is at most the order of
`g`. -/
theorem exists_mvPolynomial_eval_eq_zero (hf : L.IsEllipticFunction f)
    (hg : L.IsEllipticFunction g)
    (hc : (¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) ∨ ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 1 ≤ L.ellipticOrder f ∧
      P.degreeOf 0 ≤ L.ellipticOrder g ∧
      (fun z ↦ MvPolynomial.eval ![f z, g z] P) =ᶠ[codiscrete ℂ] 0 := by
  obtain ⟨P, hP, hPfg, hP₁, hP₀⟩ := MeromorphicFunction.exists_aeval_eq_zero_degreeOf_le_degree
    (hc.imp hf.exists_toMeromorphicFunction_ne hg.exists_toMeromorphicFunction_ne)
  rw [degree_toMeromorphicFunction] at hP₁ hP₀
  exact ⟨P, hP, hP₁, hP₀, eventuallyEq_eval_zero hf hg hPfg⟩

end IsEllipticFunction

end PeriodPair
