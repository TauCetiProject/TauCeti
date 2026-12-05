/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Quaternion.BaseChange

/-!
# Quaternion algebras at real embeddings

Using `baseChange`, `isDomain_of_algEquiv_quaternion` descends the domain property from the
Hamilton quaternions at one real embedding. The criterion `IsHamiltonAtAllRealEmbeddings`
requires the quaternion algebra over a field to become Hamilton at each real embedding.
If the field has a real embedding, `isDomain_of_isHamiltonAtAllRealEmbeddings` gives the
domain property.
-/

public section

open scoped Quaternion TensorProduct

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K]

/-- At every real embedding `σ : K →+* ℝ`, the quaternion algebra with parameters
`σ a`, `σ b`, and `σ c` is isomorphic to `ℍ[ℝ]` as an `ℝ`-algebra. This condition
does not assert that a real embedding exists. -/
def IsHamiltonAtAllRealEmbeddings (a b c : K) : Prop :=
  ∀ σ : K →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ])

/- Keep the named predicate in simp normal forms rather than expanding it into a quantifier. -/
/-- The all-real Hamilton condition holds if and only if the quaternion algebra at each real
embedding is isomorphic to the Hamilton quaternions as an `ℝ`-algebra. -/
theorem isHamiltonAtAllRealEmbeddings_iff {a b c : K} :
    IsHamiltonAtAllRealEmbeddings a b c ↔
      ∀ σ : K →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ]) :=
  Iff.rfl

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

/-- Over a field with a real embedding, a quaternion algebra that is Hamilton at every real
embedding has no zero divisors. -/
theorem isDomain_of_isHamiltonAtAllRealEmbeddings [Nonempty (K →+* ℝ)] {a b c : K}
    (h : IsHamiltonAtAllRealEmbeddings a b c) : IsDomain ℍ[K,a,b,c] := by
  obtain ⟨σ⟩ := ‹Nonempty (K →+* ℝ)›
  obtain ⟨e⟩ := isHamiltonAtAllRealEmbeddings_iff.mp h σ
  exact isDomain_of_algEquiv_quaternion σ e

end TauCeti.QuaternionAlgebra
