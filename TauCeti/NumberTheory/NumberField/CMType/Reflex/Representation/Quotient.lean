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
import Mathlib.RingTheory.Unramified.Field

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
* `TauCeti.CMType.reflexField_induced_le_of_surjective`: the reflex field of `Φ_F` lies in the
  reflex field of `Φ`.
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

/-- The type trace of `Φ_F` through a section `s` of `E → F`: an embedding `φ` of `E` factors
through `F` if `φ (s 1) ≠ 0`, and vanishes on the image of `s` otherwise. -/
private theorem typeTrace_induced_eq_typeTrace_of_section {E F : Type*} [CommRing E] [CommRing F]
    [Finite (E →+* ℂ)] [Finite (F →+* ℂ)] [Algebra E F] (Φ : CMType E) (s : F →ₗ[E] E)
    (hs : ∀ x, algebraMap E F (s x) = x) (x : F) :
    (Φ.induced (algebraMap E F)).typeTrace x = Φ.typeTrace (s x) := by
  have hsurj : Function.Surjective (algebraMap E F) := fun y ↦ ⟨s y, hs y⟩
  have hinj : Function.Injective fun ψ : F →+* ℂ ↦ ψ.comp (algebraMap E F) :=
    fun _ _ ↦ (RingHom.cancel_right hsurj).mp
  have hsc (c : E) : s (algebraMap E F c) = c * s 1 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
  rw [typeTrace_apply, typeTrace_apply]
  trans ∑ᶠ φ ∈ (fun ψ : F →+* ℂ ↦ ψ.comp (algebraMap E F)) ''
      (Φ.induced (algebraMap E F) : Set (F →+* ℂ)), φ (s x)
  · rw [finsum_mem_image hinj.injOn]
    simp [hs]
  · refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun φ ↦ and_congr_left fun hφ ↦ ?_)
    have h1 : φ (s 1) ≠ 0 := fun h ↦ hφ <| by
      dsimp only
      rw [← hs x, hsc, map_mul, h, mul_zero]
    have hker : ∀ c ∈ RingHom.ker (algebraMap E F), φ c = 0 := fun c hc ↦ by
      have h := congrArg φ (hsc c)
      rw [RingHom.mem_ker.mp hc, map_zero, map_zero, map_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_right h1
    obtain ⟨ψ, rfl⟩ : ∃ ψ : F →+* ℂ, ψ.comp (algebraMap E F) = φ :=
      ⟨(algebraMap E F).liftOfSurjective hsurj ⟨φ, hker⟩, RingHom.liftOfRightInverse_comp ..⟩
    simp [hinj.eq_iff]

/-- The ring `E` is semisimple, so a surjection `E → F` has an `E`-linear section. -/
private theorem exists_section [CommRing F] [Algebra E F]
    (h : Function.Surjective (algebraMap E F)) :
    ∃ s : F →ₗ[E] E, ∀ x, algebraMap E F (s x) = x := by
  have : IsArtinianRing E := .of_finite ℚ E
  have := Algebra.FormallyUnramified.isReduced_of_field ℚ E
  have := IsArtinianRing.isSemisimpleRing_of_isReduced E
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property (Algebra.linearMap E F) h .id
  exact ⟨s, LinearMap.congr_fun hs⟩

/-- **The reflex field of a factor.** For a surjection `f : E → F`, the reflex field of the CM type
of the embeddings `ψ` of `F` with `ψ ∘ f ∈ Φ` lies in the reflex field of `Φ`. -/
theorem reflexField_induced_le_of_surjective [CommRing F] [Finite (F →+* ℂ)] (Φ : CMType E)
    {f : E →+* F} (hf : Function.Surjective f) : (Φ.induced f).reflexField ≤ Φ.reflexField := by
  let := f.toAlgebra
  obtain ⟨s, hs⟩ := exists_section (E := E) (F := F) hf
  refine reflexField_le_iff.mpr fun x ↦ ?_
  have h := typeTrace_induced_eq_typeTrace_of_section Φ s hs x
  rw [RingHom.algebraMap_toAlgebra] at h
  exact h ▸ Φ.typeTrace_mem_reflexField _

section Representation

variable {k : IntermediateField ℚ ℂ} {V : Type*} [AddCommGroup V] [Module E V] [Module k V]
  [SMulCommClass E k V] [FiniteDimensional k V]

attribute [local instance] baseChangeModule in
/-- **The type trace on a factor.** Let `E → F` be surjective, and `V` a representation of `E` over
`k` with the type trace of `Φ`. Then `F ⊗_E V` has the type trace of the CM type of the
embeddings of `F` whose composite with `E → F` lies in `Φ`. -/
theorem trace_baseChangeModule_eq_typeTrace_induced [CommRing F] [Algebra E F]
    [Finite (F →+* ℂ)] [SMulCommClass k E V] [SMulCommClass F k (F ⊗[E] V)] (Φ : CMType E)
    (h : Function.Surjective (algebraMap E F))
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c)
    (x : F) :
    (LinearMap.trace k (F ⊗[E] V) (DistribSMul.toLinearMap k (F ⊗[E] V) x) : ℂ) =
      (Φ.induced (algebraMap E F)).typeTrace x := by
  obtain ⟨s, hs⟩ := exists_section h
  rw [trace_baseChangeModule_eq_trace_of_section s hs, hV,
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
  have := finite_baseChangeModule_of_surjective (E := k) (V := V) h
  exact (Φ.induced (algebraMap E F)).finrank_mul_two_eq_finrank
    (Φ.trace_baseChangeModule_eq_typeTrace_induced h hV)

/-- **Representations with the type trace are free.** Let `k` have finite degree. A representation
of `E` over `k` with the type trace of `Φ` is a free `E`-module, since it has the same rank
`[k : ℚ] / 2` at every maximal ideal of `E`. -/
theorem free_of_trace_eq_typeTrace (Φ : CMType E)
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c) :
    Module.Free E V := by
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

end Representation

end TauCeti.CMType
