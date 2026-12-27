/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.RadicalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.InflatedTestFunction

/-!
# Inflated idempotents of irreducible labels are cuspidal

Let `E` be a CM field, `w` a finite family of finite places of `E` and `x` an index with `w j ≠ w x`
for `j ≠ x` and `conj (w x) ≠ w j` for all `j`. Take multiplicative characters `T j` of field
extensions `K j` of the residue fields, with `K x` algebraically closed, and a tuple `c` of
polynomials over the residue fields, with `c x` irreducible and `T x` injective on the relevant
roots of unity. Then the tuple idempotent `⊗_j e_{c_j}` lifted to the integral points by a section
of the reduction, multiplied on the left by any `b ∈ ℂ[G_f]` and convolved with the indicator of
the reduction kernel, is a test function cuspidal at the split place `w x`
(`TauCeti.IsCuspidalAt`).

## Main results

* `TauCeti.isCuspidalAt_convIndicator_tupleIdempotent`: under these hypotheses, the test functions
  `(b · s_*(e_c)) ⋆ 1_{K(⊥)}`, with `s_*(e_c)` the lift of `e_c` by a section `s` of the
  reduction, are cuspidal at `w x`.

## References

* Adapted from `New.isCuspidalAt_convIndicator_tupleIdem` in
  `src/Lib/Adelic/TraceFormula/CuspidalType.lean` of leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC).
-/

public section

open IsDedekindDomain NumberField IsLocalRing MonoidAlgebra Polynomial

namespace TauCeti

open integralAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {σ : Type*} [Fintype σ] {w : σ → HeightOneSpectrum (𝓞 E)}
  {K : σ → Type*} [∀ j, Field (K j)]
  [∀ j, Algebra (ResidueField ((w j).adicCompletionIntegers E)) (K j)]

/-- **The inflated tuple idempotent is cuspidal.** If the member `c x` of a tuple of polynomials
over the residue fields is irreducible and `T x` is injective on the relevant roots of unity, then
the tuple idempotent `tupleIdempotent T ι c`, lifted by a section `s` of the reduction, multiplied
on the left by `b` and convolved with the indicator of the reduction kernel `U`, is cuspidal at the
split place `w x`. -/
theorem isCuspidalAt_convIndicator_tupleIdempotent {x : σ} [IsAlgClosed (K x)]
    (hw : ∀ j ≠ x, w j ≠ w x) (hc : ∀ j, (w x).conjPlace ≠ w j)
    {U : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
    (hU : IsCompact (U : Set (finiteAdelicUnitaryGroup E ι)))
    (hUeq : (U : Subgroup _) = residueLevel E ι w ⊥)
    {s : ((j : σ) → GL ι (ResidueField ((w j).adicCompletionIntegers E))) →
      integralAdelicUnitaryGroup E ι} (hs : Function.RightInverse s (residuePi E ι w))
    (T : ∀ j, MulChar (K j) ℂ) {c : ∀ j, (ResidueField ((w j).adicCompletionIntegers E))[X]}
    (hirr : Irreducible (c x))
    (hT : ∀ P : (ResidueField ((w x).adicCompletionIntegers E))[X], Irreducible P → P ∣ c x →
      Set.InjOn (T x)
        {z | z ^ (Nat.card (ResidueField ((w x).adicCompletionIntegers E)) ^ P.natDegree - 1) = 1})
    (b : ℂ[finiteAdelicUnitaryGroup E ι]) :
    IsCuspidalAt (hc x) ⇑(convIndicator ℂ U hU
      (b * mapDomain ((integralAdelicUnitaryGroup E ι).subtype ∘ s)
        (HallAlgebra.tupleIdempotent T ι c))).val := by
  classical
  let _ := fun j ↦ Fintype.ofFinite (ResidueField ((w j).adicCompletionIntegers E))
  refine isCuspidalAt_convIndicator_tuple hw hc hU hUeq hs _
    (fun j y ↦ (HallAlgebra.labelIdempotent (T j) ι (c j)).coeff y)
    (HallAlgebra.coeff_tupleIdempotent T ι c)
    (HallAlgebra.labelIdempotent_coeff_mul_comm (T x) (c x)) (fun S hS hS' t ↦ ?_) b
  rw [finsum_eq_sum_of_fintype]
  simpa only [one_mul] using HallAlgebra.sum_labelIdempotent_coeff_mul_radicalHom_mul_eq_zero
    (T x) hirr hT S hS (Set.nonempty_compl.mpr hS') 1 t

end TauCeti
