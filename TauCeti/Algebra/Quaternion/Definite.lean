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
# Quaternion algebras at real embeddings

Using `baseChange`, `isDomain_of_algEquiv_quaternion` descends the domain property from the
Hamilton quaternions at one real embedding, and `divisionRingOfAlgEquivQuaternion` uses finite
dimensionality to construct a division ring. The criterion `IsHamiltonAtAllRealEmbeddings`
is defined over any commutative ring using all ring homomorphisms to `ℝ`. Over a field
with a real embedding, it gives the same domain and division-ring consequences.
-/

public section

open scoped Quaternion TensorProduct

namespace TauCeti.QuaternionAlgebra

/-- For every ring homomorphism `σ : R →+* ℝ`, the quaternion algebra with parameters
`σ a`, `σ b`, and `σ c` is isomorphic to `ℍ[ℝ]` as an `ℝ`-algebra. This condition
does not assert that any such homomorphism exists. -/
def IsHamiltonAtAllRealEmbeddings {R : Type*} [CommRing R] (a b c : R) : Prop :=
  ∀ σ : R →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ])

/- Keep the named predicate in simp normal forms rather than expanding it into a quantifier. -/
/-- The all-real Hamilton condition holds if and only if, for every ring homomorphism
`σ : R →+* ℝ`, the quaternion algebra with parameters `σ a`, `σ b`, and `σ c` is
isomorphic to the Hamilton quaternions as an `ℝ`-algebra. -/
theorem isHamiltonAtAllRealEmbeddings_iff {R : Type*} [CommRing R] {a b c : R} :
    IsHamiltonAtAllRealEmbeddings a b c ↔
      ∀ σ : R →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ]) :=
  Iff.rfl

variable {K : Type*} [Field K]

/-- If a quaternion algebra becomes Hamilton at one real embedding, then it has no zero
divisors, by injection into the Hamilton quaternions. -/
theorem isDomain_of_algEquiv_quaternion {a b c : K} (σ : K →+* ℝ)
    (e : ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ]) : IsDomain ℍ[K,a,b,c] := by
  let _ : Algebra K ℝ := σ.toAlgebra
  let eσ : ℝ ⊗[K] ℍ[K,a,b,c] ≃ₐ[ℝ] ℍ[ℝ] := (baseChange K ℝ a b c).trans e
  let ι : ℍ[K,a,b,c] →ₐ[K] ℝ ⊗[K] ℍ[K,a,b,c] := Algebra.TensorProduct.includeRight
  have hι : Function.Injective ι :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K ℝ).injective
  exact Function.Injective.isDomain (eσ.toRingEquiv.toRingHom.comp ι.toRingHom)
    (eσ.injective.comp hι)

/-- If a quaternion algebra becomes Hamilton at one real embedding, then it is a division ring
by finite dimensionality. -/
noncomputable abbrev divisionRingOfAlgEquivQuaternion {a b c : K} (σ : K →+* ℝ)
    (e : ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ]) : DivisionRing ℍ[K,a,b,c] :=
  letI : IsDomain ℍ[K,a,b,c] := isDomain_of_algEquiv_quaternion σ e
  divisionRingOfFiniteDimensional K ℍ[K,a,b,c]

/-- Over a field with a real embedding, a quaternion algebra that is Hamilton at every real
embedding has no zero divisors. -/
theorem isDomain_of_isHamiltonAtAllRealEmbeddings [Nonempty (K →+* ℝ)] {a b c : K}
    (h : IsHamiltonAtAllRealEmbeddings a b c) : IsDomain ℍ[K,a,b,c] := by
  obtain ⟨σ⟩ := ‹Nonempty (K →+* ℝ)›
  obtain ⟨e⟩ := isHamiltonAtAllRealEmbeddings_iff.mp h σ
  exact isDomain_of_algEquiv_quaternion σ e

/-- Over a field with a real embedding, a quaternion algebra that is Hamilton at every real
embedding is a division ring. -/
noncomputable abbrev divisionRingOfIsHamiltonAtAllRealEmbeddings
    [Nonempty (K →+* ℝ)] {a b c : K}
    (h : IsHamiltonAtAllRealEmbeddings a b c) : DivisionRing ℍ[K,a,b,c] :=
  let σ : K →+* ℝ := Classical.choice ‹Nonempty (K →+* ℝ)›
  divisionRingOfAlgEquivQuaternion σ
    (Classical.choice (isHamiltonAtAllRealEmbeddings_iff.mp h σ))

end TauCeti.QuaternionAlgebra
