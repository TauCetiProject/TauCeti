/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.SMul
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Representation
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.RingTheory.Unramified.Field

/-!
# Representations with the type trace over the quotients of a CM algebra

Let `E` be a finite-dimensional formally unramified `ℚ`-algebra, such as a finite product of CM
fields, and `Φ` a CM type on `E`. Let `E → F` be a surjective homomorphism, such as the projection
to one of the factors. The embeddings `ψ` of `F` whose composite with `E → F` lies in `Φ` form a CM
type `Φ_F` on `F` (`TauCeti.CMType.induced`). If a representation `V` of `E` over a subfield `k ⊆ ℂ`
has the type trace of `Φ`, then `F ⊗_E V` has the type trace of `Φ_F`: the ring `E` is semisimple,
so `F` is a direct factor of `E`, and both traces are computed on this factor.

If `F` is a field and `k` has finite degree, then `F ⊗_E V` has dimension `[k : ℚ] / 2` over `F`.
This does not depend on `F`, so `V` is free over `E`. Hence the determinants over `E` defining the
reflex norm of `Φ` are determinants on a free module, although `E` need not be a field.

## Main results

* `TauCeti.CMType.trace_baseChangeModule_eq_typeTrace_induced`: `F ⊗_E V` has the type trace of
  `Φ_F`.
* `TauCeti.CMType.finrank_tensorProduct_mul_two_eq_finrank`: if `F` is a field, then `F ⊗_E V` has
  dimension `[k : ℚ] / 2` over `F`.
* `TauCeti.CMType.free_of_trace_eq_typeTrace`: `V` is free over `E`.

## References

* J. S. Milne, *Complex Multiplication*, §1, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

variable {E F : Type*} [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E]
  [Algebra.FormallyUnramified ℚ E]

variable {k : IntermediateField ℚ ℂ} {V : Type*} [AddCommGroup V] [Module E V] [Module k V]
  [SMulCommClass E k V]

attribute [local instance] baseChangeModule smulCommClass_baseChangeModule_symm in
/-- **The type trace on a factor.** Let `E → F` be surjective, and `V` a representation of `E` over
`k` with the type trace of `Φ`. Then `F ⊗_E V` has the type trace of the CM type of the
embeddings of `F` whose composite with `E → F` lies in `Φ`. -/
theorem trace_baseChangeModule_eq_typeTrace_induced [CommRing F] [Algebra E F]
    [Finite (F →+* ℂ)] (Φ : CMType E) (h : Function.Surjective (algebraMap E F))
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c)
    (x : F) :
    haveI : SMulCommClass k E V := .symm E k V
    (LinearMap.trace k (F ⊗[E] V) (DistribSMul.toLinearMap k (F ⊗[E] V) x) : ℂ) =
      (Φ.induced (algebraMap E F)).typeTrace x := by
  have : SMulCommClass k E V := .symm E k V
  have := Φ.finiteDimensional_of_trace_eq_typeTrace hV
  obtain ⟨s, hs⟩ := Algebra.FormallyUnramified.exists_linearMap_section ℚ h
  rw [LinearMap.trace_baseChangeModule_eq_trace_of_section s hs, hV,
    typeTrace_induced_eq_typeTrace_of_section Φ s hs]

variable [FiniteDimensional ℚ k]

attribute [local instance] baseChangeModule smulCommClass_baseChangeModule_symm in
/-- **The dimension on a factor.** Let `E → F` be a surjection onto a field, `k` of finite degree
and `V` a representation of `E` over `k` with the type trace of `Φ`. Then `F ⊗_E V` has dimension
`[k : ℚ] / 2` over `F`. For `F = E` this is `TauCeti.CMType.finrank_mul_two_eq_finrank`. -/
theorem finrank_tensorProduct_mul_two_eq_finrank [Field F] [Algebra E F] (Φ : CMType E)
    (h : Function.Surjective (algebraMap E F))
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c) :
    Module.finrank F (F ⊗[E] V) * 2 = Module.finrank ℚ k := by
  have : SMulCommClass k E V := .symm E k V
  have : CharZero F :=
    charZero_of_injective_ringHom ((algebraMap E F).comp (algebraMap ℚ E)).injective
  have : NumberField F :=
    { to_finiteDimensional := .of_surjective (algebraMap E F).toRatAlgHom.toLinearMap h }
  exact (Φ.induced (algebraMap E F)).finrank_mul_two_eq_finrank
    (Φ.trace_baseChangeModule_eq_typeTrace_induced h hV)

/-- **Representations with the type trace are free.** Let `k` have finite degree. A representation
of `E` over `k` with the type trace of `Φ` is a free `E`-module, since it has the same rank
`[k : ℚ] / 2` at every maximal ideal of `E`. -/
theorem free_of_trace_eq_typeTrace (Φ : CMType E)
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c) :
    Module.Free E V := by
  have := Φ.finiteDimensional_of_trace_eq_typeTrace hV
  have : IsArtinianRing E := .of_finite ℚ E
  have := Algebra.FormallyUnramified.isReduced_of_field ℚ E
  have := IsArtinianRing.isSemisimpleRing_of_isReduced E
  have := Module.projective_of_isSemisimpleRing E V
  let : Module ℚ V := Module.compHom V (algebraMap ℚ k)
  have : Module.Finite ℚ V := .trans k V
  have : Module.Finite E V := .of_restrictScalars_finite ℚ E V
  refine Module.free_of_flat_of_finrank_eq E V (Module.finrank ℚ k / 2) fun P ↦ ?_
  let := Ideal.Quotient.field P.asIdeal
  have := Φ.finrank_tensorProduct_mul_two_eq_finrank (F := E ⧸ P.asIdeal)
    Ideal.Quotient.mk_surjective hV
  omega

end TauCeti.CMType
