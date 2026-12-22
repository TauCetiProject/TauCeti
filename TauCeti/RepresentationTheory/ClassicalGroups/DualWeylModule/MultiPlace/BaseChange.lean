/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change at finitely many places

For a finite family of Young diagrams whose row lengths give the column degrees and whose
numbers of rows fit the available columns, the multi-place dual Weyl module commutes with
scalar extension. The product standard basis is carried to the corresponding basis.
The linear dual also commutes with scalar extension. This uses
`Module.Basis.isBaseChange_of_map_basis`, `IsBaseChange.equiv`, `IsBaseChange.toDual`
and `IsBaseChange.dual`.
-/

public section

open scoped TensorProduct

namespace TauCeti.DualWeylModule

variable (R S : Type*) {Φ : Type*} [DecidableEq Φ] (N : Φ → ℕ) {n : Φ → ℕ}
  [CommRing R] [CommRing S] [Algebra R S] {μ : Φ → YoungDiagram}
  (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)

include hμ in
/-- **Base change of the multi-place dual Weyl module.** For finitely many places and the row
lengths of Young diagrams `μ τ` with at most `n τ` rows, the multi-place dual Weyl module
over an `R`-algebra `S` is the
base change of the one over `R`, along the change of coefficients. -/
theorem isBaseChange_multiBaseChangeMap [Finite Φ] :
    IsBaseChange S (multiBaseChangeMap R S N (n := n) fun τ s ↦ (μ τ).rowLen s) :=
  have := Fintype.ofFinite Φ
  (multiStandardBasis R N hμ).isBaseChange_of_map_basis (multiStandardBasis S N hμ) _
    (multiBaseChangeMap_multiStandardBasis R S N hμ)

/-- **The multi-place base change isomorphism** `S ⊗[R] ∇_R ≃ₗ[S] ∇_S` of the multi-place dual
Weyl modules at finitely many places, of diagrams `μ τ` with at most `n τ` rows,
sending `s ⊗ f` to `s` times the image of `f`. -/
noncomputable def multiBaseChangeEquiv [Finite Φ] :
    S ⊗[R] multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s) ≃ₗ[S]
      multiDualWeylModule (n := n) S N (fun τ s ↦ (μ τ).rowLen s) :=
  (isBaseChange_multiBaseChangeMap R S N hμ).equiv

variable {R S N}

/-- The multi-place base change isomorphism sends `s ⊗ₜ f` to `s` times the coefficient image
of `f`. -/
@[simp]
theorem multiBaseChangeEquiv_tmul [Finite Φ] (s : S)
    (f : multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s) :
    multiBaseChangeEquiv R S N hμ (s ⊗ₜ f) = s • multiBaseChangeMap R S N _ f :=
  IsBaseChange.equiv_tmul _ s f

/-- The multi-place tensor comparison is the linear map induced by coefficient extension. -/
@[simp]
theorem multiBaseChangeEquiv_toLinearMap [Finite Φ] :
    (multiBaseChangeEquiv R S N hμ).toLinearMap =
      (multiBaseChangeMap R S N (n := n) fun τ s ↦ (μ τ).rowLen s).liftBaseChange S :=
  (isBaseChange_multiBaseChangeMap R S N hμ).equiv_toLinearMap

/-- The inverse comparison sends the product standard basis vector over `S` indexed by `T` to
`1 ⊗ₜ[R]` the product standard basis vector over `R` indexed by `T`. -/
@[simp]
theorem multiBaseChangeEquiv_symm_multiStandardBasis [Fintype Φ]
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    (multiBaseChangeEquiv R S N hμ).symm (multiStandardBasis S N hμ T) =
      1 ⊗ₜ[R] multiStandardBasis R N hμ T := by
  rw [← multiBaseChangeMap_multiStandardBasis R S N hμ T]
  exact IsBaseChange.equiv_symm_apply _ _

variable (R S N)

/-- Extension of linear forms on the multi-place dual Weyl module for a finite family of
Young diagrams `μ τ` with at most `n τ` rows, using `IsBaseChange.toDual`: a form `φ` over `R`
extends to the unique `S`-linear form taking the value `algebraMap R S (φ f)` at the coefficient
image of each `f`
(`TauCeti.DualWeylModule.multiWeylBaseChangeMap_apply_multiBaseChangeMap`). -/
noncomputable def multiWeylBaseChangeMap [Finite Φ] :
    Module.Dual R (multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s)) →ₗ[R]
      Module.Dual S (multiDualWeylModule (n := n) S N (fun τ s ↦ (μ τ).rowLen s)) :=
  (isBaseChange_multiBaseChangeMap R S N hμ).toDual

variable {R S N}

/-- Evaluating the extension of a form `φ` at the coefficient image of `f` gives
`algebraMap R S (φ f)`. -/
@[simp]
theorem multiWeylBaseChangeMap_apply_multiBaseChangeMap [Finite Φ]
    (φ : Module.Dual R (multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s)))
    (f : multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s)) :
    multiWeylBaseChangeMap R S N hμ φ (multiBaseChangeMap R S N _ f) =
      algebraMap R S (φ f) :=
  IsBaseChange.toDual_comp_apply _ φ f

variable (R S N) in
/-- The linear dual of the multi-place dual Weyl module commutes with base change for finitely
many places and diagrams `μ τ` with at most `n τ` rows, by `IsBaseChange.dual`. -/
theorem isBaseChange_multiWeylBaseChangeMap [Finite Φ] :
    IsBaseChange S (multiWeylBaseChangeMap R S N hμ) :=
  have := Fintype.ofFinite Φ
  haveI := Module.Free.of_basis (multiStandardBasis R N hμ)
  haveI := Module.Finite.of_basis (multiStandardBasis R N hμ)
  (isBaseChange_multiBaseChangeMap R S N hμ).dual

end TauCeti.DualWeylModule
