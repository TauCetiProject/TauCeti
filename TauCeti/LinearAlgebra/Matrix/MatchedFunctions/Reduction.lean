/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
public import TauCeti.LinearAlgebra.Matrix.SubringLift
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift

/-!
# Lifting matched functions along a local homomorphism

Let `O` be a subring of a commutative ring `A`. A function of matrices over `R` lifts along a map
`π : O → R` to a function of matrices over `A`, zero at the matrices with an entry outside `O`
(`Subring.matrixLift`). If `π` is a surjective ring homomorphism that reflects units, such as the
reduction of a product of complete local rings modulo an ideal contained in every maximal ideal,
then the lifts of matched functions (`Subring.AreMatrixPartners`) are matched, for the character
`χ ∘ π`. The point is the support condition: if the reduction of a matrix `M` over `O` consists of
the first columns of an invertible matrix, then so does `M`.

## Main results

* `Subring.AreMatrixPartners.matrixLift`: lifts of matched functions are matched.
* `Subring.AreMatrixPartners.matrixLift_of_top`: the case of functions matched over all of `R`.

## References

Adapted from `New.AreMatched.lift_of_reduction` in
`src/Lib/General/LinearAlgebra/PartnerAlgebra.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the functions are complex valued and
matched over the whole ring `R`; here the values lie in any commutative monoid with zero, and the
functions are matched over any subring of `R`.
-/

public section

open Matrix

namespace Subring

variable {A R C a b : Type*} [CommRing A] [CommRing R] [CommMonoidWithZero C] [Fintype a]
  [Fintype b] [DecidableEq a] [DecidableEq b] {O : Subring A} {O' : Subring R} {χ : MulChar O' C}
  {Φ : Matrix a (b ⊕ a) R → C} {Ψ : Matrix (b ⊕ a) b R → C}

/-- **Lifts of matched functions are matched.** Let `π : O → O'` be a surjective ring homomorphism
that reflects units, between subrings of `A` and of `R`. If `Φ` and `Ψ` are matched over `O'` for
the character `χ`, then their lifts along `π` are matched over `O` for `χ ∘ π`. -/
theorem AreMatrixPartners.matrixLift (h : O'.AreMatrixPartners χ Φ Ψ) (π : O →+* O')
    [IsLocalHom π] (hπ : Function.Surjective π) :
    O.AreMatrixPartners (χ.compLocalHom π) (O.matrixLift (Subtype.val ∘ π) Φ)
      (O.matrixLift (Subtype.val ∘ π) Ψ) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨M, rfl, hM⟩ := exists_map_eq_of_matrixLift_ne_zero hx
    rw [← Matrix.map_map] at hM
    obtain ⟨k, hk⟩ := h.row_support _ hM
    obtain ⟨g, hg, -⟩ := GeneralLinearGroup.exists_toRows₂_eq_and_map_eq π hπ
      (Matrix.map_injective O'.subtype_injective hk)
    exact ⟨g⁻¹, by rw [inv_inv, hg]⟩
  · obtain ⟨M, rfl, hM⟩ := exists_map_eq_of_matrixLift_ne_zero hy
    rw [← Matrix.map_map] at hM
    obtain ⟨k, hk⟩ := h.col_support _ hM
    obtain ⟨g, hg, -⟩ := GeneralLinearGroup.exists_toCols₁_eq_and_map_eq π hπ
      (Matrix.map_injective O'.subtype_injective hk)
    exact ⟨g, by rw [hg]⟩
  · have hk := h.apply_toRows₂_inv_eq (GeneralLinearGroup.map π k)
    rw [← map_inv, GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply,
      toRows₂_map, toCols₁_map] at hk
    rw [matrixLift_map, matrixLift_map, ← Matrix.map_map, ← Matrix.map_map,
      MulChar.compLocalHom_apply, RingHom.map_det, RingHom.mapMatrix_apply, hk]

/-- Let `π : O → R` be a surjective ring homomorphism that reflects units. If `Φ` and `Ψ` are
matched over all of `R` for the character `χ`, then their lifts along `π` are matched over `O` for
`χ ∘ π`. -/
theorem AreMatrixPartners.matrixLift_of_top {χ : MulChar R C}
    (h : (⊤ : Subring R).AreMatrixPartners (χ.domRestrict ⊤) Φ Ψ) (π : O →+* R)
    [IsLocalHom π] (hπ : Function.Surjective π) :
    O.AreMatrixPartners (χ.compLocalHom π) (O.matrixLift π Φ) (O.matrixLift π Ψ) := by
  let e : R ≃+* (⊤ : Subring R) := Subring.topEquiv.symm
  have : IsLocalHom e.toRingHom := isLocalHom_toRingHom e
  have : IsLocalHom (e.toRingHom.comp π) := RingHom.isLocalHom_comp _ _
  have hχ : (χ.domRestrict (⊤ : Subring R)).compLocalHom (e.toRingHom.comp π) =
      χ.compLocalHom π := by
    ext u
    simp [e, MulChar.domRestrict_apply]
  have hπ' : Subtype.val ∘ ⇑(e.toRingHom.comp π) = π := by
    ext x
    simp [e]
  have h' := h.matrixLift (e.toRingHom.comp π) (e.surjective.comp hπ)
  rwa [hχ, hπ'] at h'

end Subring
