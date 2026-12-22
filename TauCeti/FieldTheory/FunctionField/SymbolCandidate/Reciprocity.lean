/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.TameReciprocity.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.TameReciprocity.General

/-!
# Reciprocity for symbol candidates, and the last rational place

Let `K / k` be an algebraic function field and `α = ∑ n_{(f, g)} {f, g}` a symbol candidate.
Weil reciprocity for the tame symbol (`TauCeti.Place.finprod_normUnits_tameValue_eq_one`) and the
multiplicativity of the tame value in the candidate give

`∏_P N_{k(P)/k} (tame P α) = 1`,

the product running over all places of `K / k`. Hence reciprocity makes one place free: if `α`
has tame value one at every place other than `P₀`, then `N_{k(P₀)/k} (tame P₀ α) = 1`, and if
`P₀` has degree one, the norm is the identity and `tame P₀ α = 1`. A certificate for `α` thus
need not record the tame value at one place of degree one, such as the origin of an elliptic
curve.

At a place of degree greater than one only the norm is forced. On `y² = x³ + 1` over `ℚ`, the
candidate `{x - 1, -1}` has tame value one at every place except the place `x = 1` of degree two,
where its tame value is `-1` in `ℚ(√2)`, of norm one.

## Main results

* `TauCeti.SymbolCandidate.finprod_normUnits_tame_eq_one`: Weil reciprocity for a candidate.
* `TauCeti.SymbolCandidate.normUnits_tame_eq_one_of_forall_ne`: the norm of the tame value at
  the remaining place is one.
* `TauCeti.SymbolCandidate.tame_eq_one_of_forall_ne`: at a remaining place of degree one the tame
  value itself is one.

## References

* T. Dokchitser, R. de Jeu and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, proof of Lemma 4.2.
* C. Weibel, *The K-book*, Weil Reciprocity Formula V.6.12.1.
-/

public section

namespace TauCeti.SymbolCandidate

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **Weil reciprocity for a symbol candidate**: on an algebraic function field `K / k`, the
normed tame values of a candidate `α` multiply to one, `∏_P N_{k(P)/k} (tame P α) = 1`. -/
theorem finprod_normUnits_tame_eq_one (hK : IsFunctionField k K) (α : SymbolCandidate K) :
    ∏ᶠ P : Place k K, Algebra.normUnits k (tame P α) = 1 := by
  simp_rw [tame_def, Finsupp.prod, map_prod, map_zpow]
  rw [finprod_prod_comm _ _ fun fg _ ↦
    (Place.finite_mulSupport_normUnits_tameValue hK fg.1 fg.2).subset fun P hP ↦
      Function.mem_mulSupport.2 fun h ↦ Function.mem_mulSupport.1 hP (by simp only [h, one_zpow])]
  refine Finset.prod_eq_one fun fg _ ↦ ?_
  have := map_finprod (zpowGroupHom (α fg))
    (Place.finite_mulSupport_normUnits_tameValue hK fg.1 fg.2)
  simp only [zpowGroupHom_apply, Place.finprod_normUnits_tameValue_eq_one hK, one_zpow] at this
  exact this.symm

/-- **Reciprocity fixes the norm at the last place**: if a candidate has tame value one at every
place other than `P₀`, the norm to `k` of its tame value at `P₀` is one. -/
theorem normUnits_tame_eq_one_of_forall_ne (hK : IsFunctionField k K) (α : SymbolCandidate K)
    {P₀ : Place k K} (h : ∀ P : Place k K, P ≠ P₀ → tame P α = 1) :
    Algebra.normUnits k (tame P₀ α) = 1 := by
  rw [← finprod_normUnits_tame_eq_one hK α,
    finprod_eq_single _ P₀ fun P hP ↦ by rw [h P hP, map_one]]

/-- **Reciprocity fixes the last rational place**: if a candidate has tame value one at every
place other than a place `P₀` of degree one, it has tame value one at `P₀` as well. -/
theorem tame_eq_one_of_forall_ne (hK : IsFunctionField k K) (α : SymbolCandidate K)
    {P₀ : Place k K} (hP₀ : P₀.degree = 1) (h : ∀ P : Place k K, P ≠ P₀ → tame P α = 1) :
    tame P₀ α = 1 := by
  -- the residue field of `P₀` is `k`, on which the norm is the identity
  obtain ⟨c, hc⟩ := (Module.Free.bijective_algebraMap_of_finrank_eq_one
    (R := k) (S := P₀.ResidueField) (P₀.degree_eq_finrank ▸ hP₀)).2 (tame P₀ α : P₀.ResidueField)
  have hc1 : c = 1 := by
    have := congrArg Units.val (normUnits_tame_eq_one_of_forall_ne hK α h)
    rwa [Algebra.coe_normUnits, ← hc, Algebra.norm_algebraMap, ← Place.degree_eq_finrank, hP₀,
      pow_one, Units.val_one] at this
  ext
  rw [← hc, hc1, map_one, Units.val_one]

end TauCeti.SymbolCandidate
