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
This does not depend on `F`, so `V` is free over `E`, of rank `[k : ℚ] / 2` if `E ≠ 0`. Hence the
determinants over `E` defining the reflex norm of `Φ` are determinants on a free module, although
`E` need not be a field.

## Main results

* `TauCeti.CMType.trace_baseChangeModule_eq_typeTrace_induced`: `F ⊗_E V` has the type trace of
  `Φ_F`.
* `TauCeti.CMType.finrank_tensorProduct_mul_two_eq_finrank`: if `F` is a field, then `F ⊗_E V` has
  dimension `[k : ℚ] / 2` over `F`.
* `TauCeti.CMType.free_of_trace_eq_typeTrace`: if `k` has finite degree, then `V` is free over `E`.
* `TauCeti.CMType.finrank_mul_two_eq_finrank`: if `E ≠ 0` and `k` has finite degree, then `V` has
  rank `[k : ℚ] / 2` over `E`.

## References

* J. S. Milne, *Complex Multiplication*, §1, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

/-- `finrank_mul_two_eq_finrank` for a number field `K`: the representation has dimension `|Φ|` over
`k`, and `2 |Φ| = [K : ℚ]`. -/
private theorem finrank_mul_two_eq_finrank_of_field {K : Type*} [Field K] [NumberField K]
    (Φ : CMType K) {k : IntermediateField ℚ ℂ} {V : Type*} [AddCommGroup V] [Module K V]
    [Module k V] [SMulCommClass K k V] [Module ℚ V] [IsScalarTower ℚ K V] [IsScalarTower ℚ k V]
    (hV : ∀ c : K, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c) :
    Module.finrank K V * 2 = Module.finrank ℚ k := by
  have := Φ.finiteDimensional_of_trace_eq_typeTrace hV
  -- `dim_k V = |Φ|`: the trace of `1` is the dimension.
  have hk : Module.finrank k V = Nat.card Φ := by
    have h := hV 1
    rw [typeTrace_one, show DistribSMul.toLinearMap k V (1 : K) = LinearMap.id from
      LinearMap.ext fun v ↦ one_smul K v, LinearMap.trace_id] at h
    exact_mod_cast h
  have hE := Module.finrank_mul_finrank ℚ K V
  have hK := Module.finrank_mul_finrank ℚ k V
  have h2 := Φ.two_mul_card_eq_finrank
  have hpos : 0 < Nat.card Φ := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    omega
  rw [← hK, hk, ← h2] at hE
  -- `2 |Φ| dim_K V = [k : ℚ] |Φ|`.
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  linarith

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

attribute [local instance] baseChangeModule smulCommClass_baseChangeModule_symm in
/-- **The dimension on a factor.** Let `E → F` be a surjection onto a field and `V` a
representation of `E` over `k` with the type trace of `Φ`. Then `F ⊗_E V` has dimension
`[k : ℚ] / 2` over `F`. If `k` has infinite degree, both sides of the formula are the junk
value `0`. -/
theorem finrank_tensorProduct_mul_two_eq_finrank [Field F] [Algebra E F] (Φ : CMType E)
    (h : Function.Surjective (algebraMap E F))
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c) :
    Module.finrank F (F ⊗[E] V) * 2 = Module.finrank ℚ k := by
  have : SMulCommClass k E V := .symm E k V
  have : CharZero F :=
    charZero_of_injective_ringHom ((algebraMap E F).comp (algebraMap ℚ E)).injective
  have : NumberField F :=
    { to_finiteDimensional := .of_surjective (algebraMap E F).toRatAlgHom.toLinearMap h }
  exact (Φ.induced (algebraMap E F)).finrank_mul_two_eq_finrank_of_field
    (Φ.trace_baseChangeModule_eq_typeTrace_induced h hV)

variable [FiniteDimensional ℚ k]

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

/-- **The rank of the representation with the type trace.** Let `E ≠ 0` and let `k` have finite
degree. A representation of `E` over `k` with the type trace of `Φ` has rank `[k : ℚ] / 2` over
`E`. -/
theorem finrank_mul_two_eq_finrank [Nontrivial E] (Φ : CMType E)
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c) :
    Module.finrank E V * 2 = Module.finrank ℚ k := by
  have := Φ.free_of_trace_eq_typeTrace hV
  -- `V` is free, so its rank is the dimension of `F ⊗_E V` for a residue field `F` of `E`.
  obtain ⟨m, _⟩ := Ideal.exists_maximal E
  let := Ideal.Quotient.field m
  rw [← Module.finrank_baseChange (R := E ⧸ m)]
  exact Φ.finrank_tensorProduct_mul_two_eq_finrank Ideal.Quotient.mk_surjective hV

end TauCeti.CMType
