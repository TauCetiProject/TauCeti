/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Separating families of linear forms with few nonzero members

Let `βₖ` be a finite family of linear forms on a vector space `V` which separates the points of `V`.
Then `V` is finite-dimensional, and at least `dim V` of the forms are nonzero. If at most `dim V` of
them are nonzero, then the nonzero ones are exactly the coordinates of a basis of `V`, and form the
dual basis of the dual space. Further facts about bases and linear forms are in
`TauCeti.LinearAlgebra.Dual.Basis`.

## Main definitions

* `TauCeti.nonzeroEval`: the isomorphism `V ≃ K^{k | βₖ ≠ 0}` given by the values of the nonzero
  forms.
* `TauCeti.nonzeroBasis`: the basis of the dual space `V*` consisting of the nonzero forms.

## Main statements

* `TauCeti.injective_pi_nonzero`: the nonzero forms already separate the points of `V`.
* `TauCeti.apply_nonzeroEval_symm_single`, `TauCeti.nonzeroBasis_repr_apply`: the vectors on which
  one nonzero form is `1` and the others vanish, and the coordinates in `nonzeroBasis` as the values
  at these vectors.
* `TauCeti.exists_basis_repr_eq_of_separating`: the basis whose coordinates are the nonzero forms.
-/

public section

open Function Module Set

namespace TauCeti

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] {β : ι → Dual K V}

/-- A family of linear forms which separates points is already separated by its nonzero members. -/
theorem injective_pi_nonzero (hsep : ∀ v, (∀ k, β k v = 0) → v = 0) :
    Injective (LinearMap.pi fun k : {k // β k ≠ 0} ↦ β k) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ hsep v fun k ↦ ?_
  by_cases hk : β k = 0
  · rw [hk, LinearMap.zero_apply]
  · exact congrFun hv ⟨k, hk⟩

/-- The values `v ↦ (β k v)ₖ` of the nonzero members of a finite family of linear forms which
separates points and has at most `dim V` nonzero members form a linear isomorphism
`V ≃ K^{k | β k ≠ 0}`. -/
noncomputable def nonzeroEval [Finite ι] (hsep : ∀ v, (∀ k, β k v = 0) → v = 0)
    (hcard : Nat.card {k // β k ≠ 0} ≤ finrank K V) : V ≃ₗ[K] ({k // β k ≠ 0} → K) :=
  LinearEquiv.ofInjectiveOfFinrankEq _ (injective_pi_nonzero hsep) <|
    le_antisymm (LinearMap.finrank_le_finrank_of_injective (injective_pi_nonzero hsep)) <| by
      have := Fintype.ofFinite {k // β k ≠ 0}
      rwa [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]

/-- The coordinates of `nonzeroEval` are the values of the nonzero forms. -/
@[simp]
theorem nonzeroEval_apply [Finite ι] (hsep : ∀ v, (∀ k, β k v = 0) → v = 0)
    (hcard : Nat.card {k // β k ≠ 0} ≤ finrank K V) (v : V) (k : {k // β k ≠ 0}) :
    nonzeroEval hsep hcard v k = β k v := by
  rw [nonzeroEval, ← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofInjectiveOfFinrankEq,
    LinearMap.pi_apply]

/-- The nonzero form `β s` takes the value `1` on the vector `(nonzeroEval hsep hcard).symm
(Pi.single s 1)`, and every other member of the family vanishes on it. -/
theorem apply_nonzeroEval_symm_single [Finite ι] [DecidableEq ι]
    (hsep : ∀ v, (∀ k, β k v = 0) → v = 0) (hcard : Nat.card {k // β k ≠ 0} ≤ finrank K V)
    (s : {k // β k ≠ 0}) (k : ι) :
    β k ((nonzeroEval hsep hcard).symm (Pi.single s 1)) = if k = s then 1 else 0 := by
  by_cases hk : β k = 0
  · rw [hk, LinearMap.zero_apply, ite_eq_right_iff.2]
    rintro rfl
    exact absurd hk s.property
  · have h := congrFun ((nonzeroEval hsep hcard).apply_symm_apply (Pi.single s 1)) ⟨k, hk⟩
    rw [nonzeroEval_apply] at h
    rw [h, Pi.single_apply]
    exact if_congr Subtype.ext_iff rfl rfl

open Classical in
/-- The nonzero members of a finite family of linear forms which separates points and has at most
`dim V` nonzero members form a basis of the dual space. It is the dual basis of the basis of `V`
which corresponds to the standard basis under `nonzeroEval`. -/
noncomputable def nonzeroBasis [Finite ι] (hsep : ∀ v, (∀ k, β k v = 0) → v = 0)
    (hcard : Nat.card {k // β k ≠ 0} ≤ finrank K V) : Basis {k // β k ≠ 0} K (Dual K V) :=
  ((Pi.basisFun K _).map (nonzeroEval hsep hcard).symm).dualBasis

/-- The members of `nonzeroBasis` are the nonzero forms. -/
@[simp]
theorem nonzeroBasis_apply [Finite ι] (hsep : ∀ v, (∀ k, β k v = 0) → v = 0)
    (hcard : Nat.card {k // β k ≠ 0} ≤ finrank K V) (k : {k // β k ≠ 0}) :
    nonzeroBasis hsep hcard k = β k := by
  ext v
  simp [nonzeroBasis]

/-- The coordinate of a linear form `φ` along the nonzero form `β k` is the value of `φ` at the
vector on which `β k` is `1` and the other members of the family vanish. -/
theorem nonzeroBasis_repr_apply [Finite ι] [DecidableEq ι]
    (hsep : ∀ v, (∀ k, β k v = 0) → v = 0) (hcard : Nat.card {k // β k ≠ 0} ≤ finrank K V)
    (φ : Dual K V) (k : {k // β k ≠ 0}) :
    (nonzeroBasis hsep hcard).repr φ k = φ ((nonzeroEval hsep hcard).symm (Pi.single k 1)) := by
  rw [← Pi.basisFun_apply, ← Basis.map_apply, nonzeroBasis]
  convert Basis.dualBasis_repr _ φ k

/-- If at most `dim V` linear forms `βₖ` on `V` are nonzero and together they separate the points
of `V`, then the nonzero ones are the coordinates of a basis of `V`. -/
theorem exists_basis_repr_eq_of_separating [Finite ι]
    (hcard : {k | β k ≠ 0}.ncard ≤ finrank K V) (hsep : ∀ ξ, (∀ k, β k ξ = 0) → ξ = 0) :
    ∃ (κ : Fin (finrank K V) → ι) (b : Basis (Fin (finrank K V)) K V),
      Injective κ ∧ (∀ k ∉ range κ, β k = 0) ∧ ∀ ξ i, b.repr ξ i = β (κ i) ξ := by
  rw [← Nat.card_coe_set_eq, coe_ofPred] at hcard
  let b := Basis.ofEquivFun (nonzeroEval hsep hcard)
  let ε : Fin (finrank K V) ≃ {k // β k ≠ 0} :=
    (finCongr (finrank_eq_nat_card_basis b)).trans (Finite.equivFin _).symm
  refine ⟨fun i ↦ ε i, b.reindex ε.symm, Subtype.val_injective.comp ε.injective, fun k hk ↦ ?_,
    fun ξ i ↦ ?_⟩
  · by_contra hk0
    exact hk ⟨ε.symm ⟨k, hk0⟩, congrArg Subtype.val (ε.apply_symm_apply _)⟩
  · rw [Basis.repr_reindex_apply, Equiv.symm_symm, Basis.ofEquivFun_repr_apply, nonzeroEval_apply]

end TauCeti
