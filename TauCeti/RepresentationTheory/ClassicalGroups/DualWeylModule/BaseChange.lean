/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basis
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change of the dual Weyl module

For column degrees given by the row lengths of a Young diagram with at most `n` rows,
changing coefficients identifies `S ⊗[R] ∇_R` with `∇_S` over every commutative `R`-algebra `S`.
The comparison sends each standard bideterminant to its counterpart over `S`.
For `R = ℤ`, this identifies the module with the scalar extension of its integral lattice.

The construction uses `Module.Basis.isBaseChange_of_map_basis` and `IsBaseChange.equiv`.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.
* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., II.8.8.
-/

public section

open MvPolynomial
open scoped TensorProduct

namespace TauCeti

namespace DualWeylModule

section Ring

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (N : ℕ) {n : ℕ}
  {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)

include hμ in
/-- **Base change of the dual Weyl module.** For the row lengths of a Young diagram `μ` with at
most `n` rows, the dual Weyl module over an `R`-algebra `S` is the base change of the dual Weyl
module over `R`, along the change of coefficients. For `R = ℤ`: the dual Weyl module over every
commutative ring is the base change of the dual Weyl lattice. -/
theorem isBaseChange_baseChangeMap :
    IsBaseChange S (baseChangeMap R S N fun s : Fin n => μ.rowLen s) :=
  (standardBasis R N hμ).isBaseChange_of_map_basis (standardBasis S N hμ) _
    (baseChangeMap_standardBasis R S N hμ)

/-- **The base change isomorphism** `S ⊗[R] ∇_R ≃ₗ[S] ∇_S` of the dual Weyl modules of the row
lengths of a Young diagram `μ` with at most `n` rows, sending `s ⊗ f` to `s` times the image of
`f`. -/
noncomputable def baseChangeEquiv :
    S ⊗[R] dualWeylModule R N (fun s : Fin n => μ.rowLen s) ≃ₗ[S]
      dualWeylModule S N (fun s : Fin n => μ.rowLen s) :=
  (isBaseChange_baseChangeMap R S N hμ).equiv

variable {R S N}

/-- The base change isomorphism sends `s ⊗ₜ f` to `s` times the coefficient image of `f`. -/
@[simp]
theorem baseChangeEquiv_tmul (s : S) (f : dualWeylModule R N fun s : Fin n => μ.rowLen s) :
    baseChangeEquiv R S N hμ (s ⊗ₜ f) = s • baseChangeMap R S N _ f :=
  IsBaseChange.equiv_tmul _ s f

/-- The tensor comparison is the linear map induced by coefficient extension. -/
@[simp]
theorem baseChangeEquiv_toLinearMap :
    (baseChangeEquiv R S N hμ).toLinearMap =
      (baseChangeMap R S N (fun s : Fin n => μ.rowLen s)).liftBaseChange S :=
  (isBaseChange_baseChangeMap R S N hμ).equiv_toLinearMap

/-- The inverse comparison sends the standard basis vector over `S` indexed by `T` to
`1 ⊗ₜ[R]` the standard basis vector over `R` indexed by `T`. -/
@[simp]
theorem baseChangeEquiv_symm_standardBasis (T : BoundedSSYT N μ) :
    (baseChangeEquiv R S N hμ).symm (standardBasis S N hμ T) =
      1 ⊗ₜ[R] standardBasis R N hμ T := by
  rw [← baseChangeMap_standardBasis R S N hμ T]
  exact IsBaseChange.equiv_symm_apply _ _

end Ring

end DualWeylModule

end TauCeti
