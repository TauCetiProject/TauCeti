/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Quaternion.BaseChange

/-!
# Totally definite quaternion algebras

A quaternion algebra is `IsTotallyDefinite` if its scalar extension at every real embedding
is isomorphic to the Hamilton quaternions. Over a field with a real embedding, a totally definite
quaternion algebra is a domain and admits a division-ring structure.
-/

public section

open scoped Quaternion TensorProduct

namespace TauCeti.QuaternionAlgebra

/-- A quaternion algebra is totally definite if at every real embedding `σ` the real quaternion
algebra with parameters `σ a`, `σ b`, and `σ c` is isomorphic to `ℍ[ℝ]`. This condition alone
does not assert that there is a real embedding. -/
abbrev IsTotallyDefinite {R : Type*} [CommRing R] (a b c : R) : Prop :=
  ∀ σ : R →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ])

@[simp] theorem isTotallyDefinite_iff {R : Type*} [CommRing R] {a b c : R} :
    IsTotallyDefinite a b c ↔ ∀ σ : R →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ]) :=
  Iff.rfl

variable {K : Type*} [Field K]

/-- A totally definite quaternion algebra over a field with a real embedding has no zero
divisors: it embeds into the Hamilton quaternions at that embedding. -/
theorem isDomain_of_isTotallyDefinite [Nonempty (K →+* ℝ)] {a b c : K}
    (h : IsTotallyDefinite a b c) : IsDomain ℍ[K,a,b,c] := by
  obtain ⟨σ⟩ := ‹Nonempty (K →+* ℝ)›
  obtain ⟨e⟩ := h σ
  let _ : Algebra K ℝ := σ.toAlgebra
  let eσ : ℝ ⊗[K] ℍ[K,a,b,c] ≃ₐ[ℝ] ℍ[ℝ] := (baseChange K ℝ a b c).trans e
  let ι : ℍ[K,a,b,c] →ₐ[K] ℝ ⊗[K] ℍ[K,a,b,c] := Algebra.TensorProduct.includeRight
  have hι : Function.Injective ι :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K ℝ).injective
  exact Function.Injective.isDomain (eσ.toRingEquiv.toRingHom.comp ι.toRingHom)
    (eσ.injective.comp hι)

/-- A totally definite quaternion algebra over a field with a real embedding is a division ring:
it is a finite-dimensional algebra without zero divisors. -/
noncomputable abbrev divisionRingOfIsTotallyDefinite [Nonempty (K →+* ℝ)] {a b c : K}
    (h : IsTotallyDefinite a b c) : DivisionRing ℍ[K,a,b,c] :=
  letI : IsDomain ℍ[K,a,b,c] := isDomain_of_isTotallyDefinite h
  divisionRingOfFiniteDimensional K ℍ[K,a,b,c]

end TauCeti.QuaternionAlgebra
