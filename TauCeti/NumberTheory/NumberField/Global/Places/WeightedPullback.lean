/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import TauCeti.LinearAlgebra.Finsupp.WeightedPullback
public import TauCeti.NumberTheory.NumberField.Global.Places.LocalDegree

/-!
# Weighted pullback of integral families on global places

For a number field extension, the sum of the local degrees above each finite or infinite
place is the extension degree (`mapDomain_localDegree`). Thus weighted pullback multiplies
total degree by the extension degree and restricts to the injective map
`degreeZeroPullback` on integral families of degree zero.

In Kottwitz’s global construction the degree-zero integral families form the character
group. For an extension `L/K`, `degreeZeroPullback` is the transition map used in inflation.
Its source and target are the domains of `TauCeti.GlobalNumberFields.integralWeight`
for `K` and `L` respectively.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §8.3, p. 37 and §10.3, p. 47.
-/

public section

open Filter.TendstoCofinite

namespace TauCeti.GlobalNumberFields.Place

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable [NumberField L] (K L)

/-- Pullback with local degrees multiplies total degree by the extension degree. -/
@[simp] theorem degree_weightedPullback {R : Type*} [Semiring R] (x : Place K →₀ R) :
    Finsupp.degree (weightedPullback R (under K : Place L → Place K) (localDegree K) x) =
      (Module.finrank K L : R) * Finsupp.degree x := by
  simpa only [Finsupp.degree_apply, Finsupp.sum] using
    sum_weightedPullback R _ _ (mapDomain_localDegree K L) x

/-- For an extension `L/K` of number fields, pull back integral families of degree zero
from the places of `K` to those of `L`. At a place `w` above `v`, the new coefficient is
the old coefficient at `v` multiplied by `[L_w : K_v]` (Kottwitz 2014, §10.3). -/
noncomputable def degreeZeroPullback :
    (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker →+
      (Finsupp.degree : (Place L →₀ ℤ) →+ ℤ).ker :=
  ((weightedPullback ℤ (under K : Place L → Place K) (localDegree K)).toAddMonoidHom.comp
    (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker.subtype).codRestrict _ fun x ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
        LinearMap.toAddMonoidHom_coe]
      rw [degree_weightedPullback, AddMonoidHom.mem_ker.mp x.property, mul_zero]

/-- At a place upstairs, multiply the coefficient below by the local degree. -/
@[simp] theorem degreeZeroPullback_apply
    (x : (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker) (w : Place L) :
    (degreeZeroPullback K L x).val w = (localDegree K w : ℤ) * x.val (under K w) := by
  simp [degreeZeroPullback, AddMonoidHom.codRestrict_apply]

/-- Pullback on the degree-zero integral families is injective. -/
theorem degreeZeroPullback_injective : Function.Injective (degreeZeroPullback K L) := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  have h := weightedPullback_injective ℤ (under K : Place L → Place K) (localDegree K)
    (fun v ↦ by rw [mapDomain_localDegree]; exact Module.finrank_pos)
  rw [degreeZeroPullback, AddMonoidHom.injective_codRestrict]
  exact h.comp Subtype.val_injective

end TauCeti.GlobalNumberFields.Place
