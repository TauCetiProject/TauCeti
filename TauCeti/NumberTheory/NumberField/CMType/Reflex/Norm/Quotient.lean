/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Representation.Quotient

/-!
# The components of the reflex norm of a CM algebra

Let `Φ` be a CM type on a CM algebra `E`, that is, on a finite product of CM fields, or more
generally on a finite-dimensional formally unramified `ℚ`-algebra. For a surjection `f : E → F`,
such as the projection to one of the factors, the embeddings `ψ` of `F` with `ψ ∘ f ∈ Φ` form a CM
type `Φ_F` on `F` (`TauCeti.CMType.induced`). For a subfield `k ⊆ ℂ` containing the reflex field of
`Φ`,

`f (N_{k,Φ}(a)) = N_{k,Φ_F}(a)`, for `a ∈ k`,

and the same holds on `R`-points for every commutative `ℚ`-algebra `R`. So the reflex norm of
`E = ∏ F_j` is the tuple of the reflex norms of the types induced on the factors (Milne, *Complex
Multiplication*, p.16).

If `V` is the representation of `E` over `k` with the type trace of `Φ`, then `F ⊗_E V` has the type
trace of `Φ_F` (`TauCeti.CMType.trace_baseChangeModule_eq_typeTrace_induced`). If `k` has
finite degree, then `V` is free over `E` (`TauCeti.CMType.free_of_trace_eq_typeTrace`), so the
determinant is compatible with the base change along `f`. Otherwise all these reflex norms are the
junk value `1`.

## Main results

* `TauCeti.CMType.map_reflexNorm`: `f (N_{k,Φ}(a)) = N_{k,Φ_F}(a)`.
* `TauCeti.CMType.map_reflexNormBaseChange`: the same on `R`-points.

## References

* J. S. Milne, *Complex Multiplication*, §1, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

variable {E F : Type*} [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E]
  [Algebra.FormallyUnramified ℚ E] [CommRing F] [Algebra ℚ F] [Module.Finite ℚ F]
  [Algebra.FormallyUnramified ℚ F] {k : IntermediateField ℚ ℂ}

attribute [local instance 100] baseChangeModule smulCommClass_baseChangeModule_symm
  isScalarTower_baseChangeModule

/-- **The components of the reflex norm.** Let `f : E → F` be surjective, such as the projection of
a CM algebra to one of its factors. Then `f (N_{k,Φ}(a))` is the reflex norm of `a` for the CM type
of the embeddings `ψ` of `F` with `ψ ∘ f ∈ Φ`. -/
theorem map_reflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) {f : E →+* F}
    (hf : Function.Surjective f) (a : k) :
    f (Φ.reflexNorm hk a) = (Φ.induced f).reflexNorm
      ((Φ.reflexField_induced_le_of_surjective hf).trans hk) a := by
  by_cases hfin : FiniteDimensional ℚ k
  · let := f.toAlgebra
    obtain ⟨V, _, _, _, _, _, _, _, hV, _, _, hN⟩ := Φ.exists_free_reflexNorm_eq_smulDet hk
    have : SMulCommClass k E V := .symm E k V
    have := finite_baseChangeModule_of_surjective (E := k) (V := V) (C := E) (k := F) hf
    rw [hN, reflexNorm_eq_smulDet (Φ.induced f) _ (F ⊗[E] V)
      (Φ.trace_baseChangeModule_eq_typeTrace_induced hf hV)]
    exact algebraMap_smulDet a
  · rw [reflexNorm_eq_one_of_not_finiteDimensional hfin,
      reflexNorm_eq_one_of_not_finiteDimensional hfin, map_one]

/-- **The components of the reflex norm on `R`-points.** Let `f : E → F` be surjective and
`R` a commutative `ℚ`-algebra. For `a ∈ k ⊗_ℚ R`, the image of `N_{k,Φ}(a)` in
`F ⊗_ℚ R` is the reflex norm of `a` for the CM type of the embeddings `ψ` of `F` with
`ψ ∘ f ∈ Φ`. -/
theorem map_reflexNormBaseChange (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {f : E →+* F} (hf : Function.Surjective f) (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : k ⊗[ℚ] R) :
    Algebra.TensorProduct.map f.toRatAlgHom (AlgHom.id ℚ R) (Φ.reflexNormBaseChange hk R a) =
      (Φ.induced f).reflexNormBaseChange
        ((Φ.reflexField_induced_le_of_surjective hf).trans hk) R a := by
  by_cases hfin : FiniteDimensional ℚ k
  · let := f.toAlgebra
    have : IsScalarTower ℚ E F := .of_algebraMap_eq fun x ↦ (f.toRatAlgHom.commutes x).symm
    obtain ⟨V, _, _, _, _, _, _, _, hV, _, _, -⟩ := Φ.exists_free_reflexNorm_eq_smulDet hk
    have : SMulCommClass k E V := .symm E k V
    have := finite_baseChangeModule_of_surjective (E := k) (V := V) (C := E) (k := F) hf
    rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV,
      reflexNormBaseChange_eq_smulDetBaseChange (Φ.induced f) _ R (F ⊗[E] V)
        (Φ.trace_baseChangeModule_eq_typeTrace_induced hf hV)]
    exact map_smulDetBaseChange a
  · rw [reflexNormBaseChange_eq_one_of_not_finiteDimensional hfin,
      reflexNormBaseChange_eq_one_of_not_finiteDimensional hfin, map_one]

end TauCeti.CMType
