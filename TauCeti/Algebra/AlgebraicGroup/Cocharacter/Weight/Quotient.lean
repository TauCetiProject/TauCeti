/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Module.Filtration.Splitting
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Consecutive quotients of the weight filtration

A cocharacter `l` with coordinate map `H →ₐc[R] LaurentPolynomial R` filters each `H`-comodule
`V` by the sums `Fᵃ V` of the weight spaces `Vₙ` with `n ≥ a`. The weight spaces split this
filtration (`BialgHom.isFiltrationSplitting_weightFiltration`), so `Vₐ` is identified with
the consecutive quotient `Fᵃ V / Fᵃ⁺¹ V` (`BialgHom.weightFiltrationQuotientEquiv`). The class of
`x` goes to its component of weight `a`. All results hold for a bialgebra over any commutative
ring, with no flatness or finiteness assumption on `V`.

A linear map that sends `Fᵃ V` into `Fᵇ W` and `Fᵃ⁺¹ V` into `Fᵇ⁺¹ W` induces a map of quotients.
On weight spaces it is the given map followed by the projection to weight `b`
(`BialgHom.weightFiltrationQuotientEquiv_map`). The map need not be one of comodules, so this
applies to the action of a group element that preserves the filtration.

`TauCeti.IsFiltrationSplitting` concerns increasing filtrations. The step of index `p` of the
increasing filtration used here is `F⁻ᵖ V`.

## References

* J. S. Milne, *Algebraic Groups*, corrected printing (2022), p. 550, for the decreasing
  filtration attached to a cocharacter over a field.
-/

public section

open TauCeti

namespace BialgHom

variable {R H : Type*} [CommRing R] [Semiring H] [Bialgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)
  (V : Type*) [AddCommGroup V] [Module R V] [Comodule R H V]

/-- The weight spaces of a cocharacter split its weight filtration: `Vₙ` is a complement of
`Fⁿ⁺¹ V` in `Fⁿ V`. Here `p = -n` is the index in the increasing filtration. -/
theorem isFiltrationSplitting_weightFiltration :
    IsFiltrationSplitting (fun p ↦ l.cocharacterWeightSpace V (-p))
      (fun p ↦ l.weightFiltration V (-p)) where
  le _ := by
    rw [Submodule.restrictScalars_self]
    exact l.cocharacterWeightSpace_le_weightFiltration V le_rfl
  le_sup p v hv := by
    rw [Submodule.restrictScalars_mem] at hv
    obtain ⟨w, hw, h⟩ := l.exists_eq_cocharacterWeightProj_add hv
    rw [h]
    refine Submodule.add_mem_sup (l.cocharacterWeightProj_mem _ v) ?_
    rwa [Submodule.restrictScalars_mem, neg_sub', sub_neg_eq_add]
  disjoint p := by
    rw [Submodule.disjoint_def]
    intro v hv hw
    rw [Submodule.restrictScalars_mem] at hw
    rw [← l.cocharacterWeightProj_of_mem hv]
    exact l.mem_weightFiltration_iff.mp hw _ (neg_lt_neg (sub_one_lt p))

/-- The consecutive quotient `Fᵃ V / Fᵃ⁺¹ V` of the weight filtration is the weight space `Vₐ`.
The class of `x` goes to its component of weight `a`. -/
noncomputable def weightFiltrationQuotientEquiv (a : ℤ) :
    (l.weightFiltration V a).Subquotient (l.weightFiltration V (a + 1)) ≃ₗ[R]
      l.cocharacterWeightSpace V a :=
  -- The increasing index of `Fᵃ V` is `-a`, and the preceding step `-a - 1` is `Fᵃ⁺¹ V`.
  (Submodule.subquotientEquivOfEq _ _ _ _
      (congrArg (l.weightFiltration V) (by rw [neg_sub', neg_neg, sub_neg_eq_add]))
      (congrArg (l.weightFiltration V) (neg_neg a).symm)).trans <|
    ((l.isFiltrationSplitting_weightFiltration V).gradedPieceEquiv (-a)).trans <|
      LinearEquiv.ofEq _ _ (congrArg (l.cocharacterWeightSpace V) (neg_neg a))

variable {V}

/-- The inverse sends a weight vector to its class. -/
@[simp]
theorem weightFiltrationQuotientEquiv_symm_apply {a : ℤ} (v : l.cocharacterWeightSpace V a) :
    (l.weightFiltrationQuotientEquiv V a).symm v = Submodule.Quotient.mk
      ⟨v, l.cocharacterWeightSpace_le_weightFiltration V le_rfl v.property⟩ := by
  rw [weightFiltrationQuotientEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply,
    IsFiltrationSplitting.gradedPieceEquiv_symm_apply, Submodule.subquotientEquivOfEq_symm_mk]
  simp

/-- The class of a weight vector corresponds to that vector. -/
@[simp]
theorem weightFiltrationQuotientEquiv_mk {a : ℤ} (v : l.cocharacterWeightSpace V a) :
    l.weightFiltrationQuotientEquiv V a (Submodule.Quotient.mk
      ⟨v, l.cocharacterWeightSpace_le_weightFiltration V le_rfl v.property⟩) = v := by
  rw [← weightFiltrationQuotientEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- The class of `x` corresponds to the component of `x` of weight `a`. -/
@[simp]
theorem coe_weightFiltrationQuotientEquiv_mk {a : ℤ} (x : l.weightFiltration V a) :
    (l.weightFiltrationQuotientEquiv V a (Submodule.Quotient.mk x) : V) =
      l.cocharacterWeightProj V a x := by
  have hx := l.cocharacterWeightProj_mem a (x : V)
  suffices h : l.weightFiltrationQuotientEquiv V a (Submodule.Quotient.mk x) =
      ⟨l.cocharacterWeightProj V a x, hx⟩ from congrArg Subtype.val h
  rw [← LinearEquiv.eq_symm_apply, weightFiltrationQuotientEquiv_symm_apply,
    Submodule.Subquotient.mk_eq_mk_iff]
  obtain ⟨w, hw, h⟩ := l.exists_eq_cocharacterWeightProj_add x.property
  rwa [sub_eq_iff_eq_add'.mpr h]

/-- A linear map `f` that sends two consecutive filtration steps of `V` into two consecutive steps
of `W` induces a map of quotients. On weight spaces the induced map is `f` followed by the
projection to the weight space of `W`. The filtrations may come from different cocharacters. -/
theorem weightFiltrationQuotientEquiv_map {H' W : Type*} [Semiring H'] [Bialgebra R H']
    (l' : H' →ₐc[R] LaurentPolynomial R) [AddCommGroup W] [Module R W] [Comodule R H' W]
    (f : V →ₗ[R] W) {a b : ℤ}
    (h : l.weightFiltration V a ≤ (l'.weightFiltration W b).comap f)
    (h' : l.weightFiltration V (a + 1) ≤ (l'.weightFiltration W (b + 1)).comap f)
    (q : (l.weightFiltration V a).Subquotient (l.weightFiltration V (a + 1))) :
    (l'.weightFiltrationQuotientEquiv W b (Submodule.Subquotient.map f h h' q) : W) =
      l'.cocharacterWeightProj W b (f (l.weightFiltrationQuotientEquiv V a q)) := by
  obtain ⟨v, rfl⟩ := (l.weightFiltrationQuotientEquiv V a).symm.surjective q
  rw [LinearEquiv.apply_symm_apply, weightFiltrationQuotientEquiv_symm_apply,
    Submodule.Subquotient.map_mk, coe_weightFiltrationQuotientEquiv_mk]

end BialgHom
