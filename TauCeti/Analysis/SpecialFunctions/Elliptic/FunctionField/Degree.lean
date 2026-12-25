/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Genus
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# The order of an elliptic function is a field degree

Let `L` be a period pair and `M(ℂ / L)` the field of meromorphic functions on the complex torus
`ℂ / L`. An elliptic function `f` for `L` descends to an element `F` of `M(ℂ / L)`
(`PeriodPair.IsEllipticFunction.toMeromorphicFunction`). This file shows that the order of `f`,
the number of its poles in a period parallelogram counted with multiplicity
(`PeriodPair.ellipticOrder`), is the degree `[M(ℂ / L) : ℂ(F)]`. For `f = ℘`, of order `2`, this is
`PeriodPair.finrank_adjoin_weierstrassPMeromorphicFunction`.

The points of `ℂ / L` are the places of `M(ℂ / L)`, and the pole order of `F` at the class of `z`
is that of `f` at `z`. A period parallelogram contains exactly one representative of each class,
so the order of `f` is the degree of the pole divisor of `F`, which is `[M(ℂ / L) : ℂ(F)]` when
`F` is transcendental over `ℂ`. Since `ℂ` is algebraically closed, `F` is algebraic only if it is a
constant, that is, if `f` is constant off a discrete set. In that case `f` has order `0`, and so
does the degree, by the convention for infinite extensions.

## Main results

* `PeriodPair.IsEllipticFunction.isAlgebraic_toMeromorphicFunction_iff`: the descent of `f` is
  algebraic over `ℂ` exactly when `f` is constant off a discrete set.
* `PeriodPair.IsEllipticFunction.finrank_adjoin_toMeromorphicFunction`: `[M(ℂ / L) : ℂ(F)]` is the
  order of `f`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §20.13 (the order of an elliptic function).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.4.11 (the degree of the pole divisor).
-/

public section

open Filter Set TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open MeromorphicOn (divisor)
open scoped IntermediateField

namespace PeriodPair

variable {L : PeriodPair} {f : ℂ → ℂ}

/-- The orbit projection `ℂ → ℂ / L`. -/
local notation "mk" => Quotient.mk (AddAction.orbitRel L.lattice ℂ)

namespace IsEllipticFunction

/-- **The descent of `f` to `ℂ / L` is algebraic over `ℂ` exactly when `f` is constant** off a
discrete set, since `ℂ` is algebraically closed. -/
theorem isAlgebraic_toMeromorphicFunction_iff (hf : L.IsEllipticFunction f) :
    IsAlgebraic ℂ hf.toMeromorphicFunction ↔ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  have := isIntegrallyClosedIn_of_isAlgClosed (k := ℂ)
    (A := MeromorphicFunction (AddAction.orbitRel.Quotient L.lattice ℂ))
  rw [isAlgebraic_iff_isIntegral, IsIntegrallyClosedIn.isIntegral_iff]
  refine exists_congr fun c ↦ ?_
  rw [← toMeromorphicFunction_const (L := L) c, eq_comm, toMeromorphicFunction_eq_iff]

/-- A divisor on `ℂ / L` whose multiplicity at the class of `z` is the pole order of `f` at `z` has
degree the order of `f`: the period parallelogram contains one representative of each class. -/
private theorem degree_eq_ellipticOrder (D : WeilDivisor (AddAction.orbitRel.Quotient L.lattice ℂ))
    (hD : ∀ z, D (mk z) = (-divisor f univ z).toNat) :
    WeilDivisor.degree D = L.ellipticOrder f := by
  classical
  have hfin := L.finite_support_divisor_inter_periodParallelogram f 0
  have hinj : InjOn mk (hfin.toFinset : Set ℂ) := fun z hz w hw hzw ↦ by
    rw [Finite.coe_toFinset] at hz hw
    exact L.eq_of_mem_periodParallelogram_of_sub_mem_lattice hz.2 hw.2
      (Submodule.orbitRelQuotient_mk_eq_mk_iff _ |>.1 hzw)
  have hsub : D.support ⊆ hfin.toFinset.image mk := fun x hx ↦ by
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨⟨l, hl⟩, hzl, -⟩ := L.existsUnique_add_mem_periodParallelogram 0 z
    have hmk : mk (z + l) = mk z :=
      (Submodule.orbitRelQuotient_mk_eq_mk_iff _).2 (by simpa using hl)
    rw [Finsupp.mem_support_iff, ← hmk, hD] at hx
    refine Finset.mem_image.2 ⟨z + l, hfin.mem_toFinset.2 ⟨fun h0 ↦ hx ?_, hzl⟩, hmk⟩
    simp [h0]
  rw [WeilDivisor.degree_apply, Finset.sum_subset hsub fun x _ hx ↦ Finsupp.notMem_support_iff.1 hx,
    Finset.sum_image hinj, L.ellipticOrder_eq_sum f hfin, Nat.cast_sum]
  exact Finset.sum_congr rfl fun z _ ↦ hD z

/-- **The order of an elliptic function is a field degree**: if `F` is the descent of `f` to
`ℂ / L`, then `[M(ℂ / L) : ℂ(F)]` is the order of `f`. If `f` is constant off a discrete set, both
sides are `0`. -/
theorem finrank_adjoin_toMeromorphicFunction (hf : L.IsEllipticFunction f) :
    Module.finrank ℂ⟮hf.toMeromorphicFunction⟯
      (MeromorphicFunction (AddAction.orbitRel.Quotient L.lattice ℂ)) = L.ellipticOrder f := by
  have hF := MeromorphicFunction.isFunctionField
    (X := AddAction.orbitRel.Quotient L.lattice ℂ)
  by_cases hc : ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c
  · have : Algebra.Transcendental ℂ
        (MeromorphicFunction (AddAction.orbitRel.Quotient L.lattice ℂ)) :=
      ⟨hF.exists_transcendental⟩
    rw [(hf.isAlgebraic_toMeromorphicFunction_iff.2 hc).finrank_adjoin_eq_zero,
      hf.ellipticOrder_eq_zero_iff.2 hc]
  · have ht : Transcendental ℂ hf.toMeromorphicFunction :=
      hf.isAlgebraic_toMeromorphicFunction_iff.not.2 hc
    have hdeg := Divisor.degree_poles hF (Units.mk0 _ ht.ne_zero) ht
    obtain ⟨D, hD⟩ := (MeromorphicFunction.divisorEquiv _).surjective
      (Divisor.poles hF (Units.mk0 _ ht.ne_zero))
    rw [← hD, MeromorphicFunction.degree_divisorEquiv] at hdeg
    refine Nat.cast_injective (R := ℤ) (hdeg.symm.trans ?_)
    refine degree_eq_ellipticOrder D fun z ↦ ?_
    rw [← MeromorphicFunction.divisorEquiv_apply_place, hD, ← WeilDivisor.coeff_eq_apply,
      Divisor.coeff_poles, Units.val_mk0, MeromorphicFunction.ord_place,
      order_toMeromorphicFunction_mk, MeromorphicOn.divisor_apply
        (meromorphicOn_univ.2 hf.meromorphic) (mem_univ z), Int.toNat_eq_max,
      WithTop.untop₀]

end IsEllipticFunction

end PeriodPair
