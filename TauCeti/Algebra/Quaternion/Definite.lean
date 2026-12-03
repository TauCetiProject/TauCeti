/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Quaternion.BaseChange

/-!
# Totally definite quaternion algebras

Total definiteness (`IsTotallyDefinite`) combines Mathlib’s `NumberField.IsTotallyReal`
with the condition `IsHamiltonAtAllRealEmbeddings`. The latter condition alone gives a domain
and, by finite dimensionality, a division-ring structure if the field has a real embedding.
For a totally definite algebra over a number field, `isDomain_of_isTotallyDefinite` and
`divisionRingOfIsTotallyDefinite` need no separate real-embedding hypothesis.
-/

public section

open scoped Quaternion TensorProduct

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K]

/-- At every real embedding `σ`, the quaternion algebra with parameters `σ a`, `σ b`, and
`σ c` is isomorphic to `ℍ[ℝ]`. This condition does not assert that there is a real embedding. -/
abbrev IsHamiltonAtAllRealEmbeddings (a b c : K) : Prop :=
  ∀ σ : K →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ])

/-- A quaternion algebra over a number field is totally definite if the field has no complex
places and the algebra becomes the Hamilton quaternions at every real embedding. -/
abbrev IsTotallyDefinite [NumberField K] (a b c : K) : Prop :=
  NumberField.InfinitePlace.nrComplexPlaces K = 0 ∧ IsHamiltonAtAllRealEmbeddings a b c

/-- Total definiteness requires both total reality and an equivalence with the Hamilton
quaternions at each real embedding. -/
@[simp] theorem isTotallyDefinite_iff [NumberField K] {a b c : K} :
    IsTotallyDefinite a b c ↔ NumberField.IsTotallyReal K ∧
      ∀ σ : K →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ]) := by
  rw [IsTotallyDefinite, NumberField.nrComplexPlaces_eq_zero_iff]

/-- If there is a real embedding and the quaternion algebra is Hamilton at every real embedding,
then it has no zero divisors: it embeds into the Hamilton quaternions at a real embedding. -/
theorem isDomain_of_isHamiltonAtAllRealEmbeddings [Nonempty (K →+* ℝ)] {a b c : K}
    (h : IsHamiltonAtAllRealEmbeddings a b c) : IsDomain ℍ[K,a,b,c] := by
  obtain ⟨σ⟩ := ‹Nonempty (K →+* ℝ)›
  obtain ⟨e⟩ := h σ
  let _ : Algebra K ℝ := σ.toAlgebra
  let eσ : ℝ ⊗[K] ℍ[K,a,b,c] ≃ₐ[ℝ] ℍ[ℝ] := (baseChange K ℝ a b c).trans e
  let ι : ℍ[K,a,b,c] →ₐ[K] ℝ ⊗[K] ℍ[K,a,b,c] := Algebra.TensorProduct.includeRight
  have hι : Function.Injective ι :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K ℝ).injective
  exact Function.Injective.isDomain (eσ.toRingEquiv.toRingHom.comp ι.toRingHom)
    (eσ.injective.comp hι)

/-- Over a field with a real embedding, a quaternion algebra that is Hamilton at every real
embedding is a division ring, since it is finite-dimensional and has no zero divisors. -/
noncomputable abbrev divisionRingOfIsHamiltonAtAllRealEmbeddings
    [Nonempty (K →+* ℝ)] {a b c : K}
    (h : IsHamiltonAtAllRealEmbeddings a b c) : DivisionRing ℍ[K,a,b,c] :=
  letI : IsDomain ℍ[K,a,b,c] := isDomain_of_isHamiltonAtAllRealEmbeddings h
  divisionRingOfFiniteDimensional K ℍ[K,a,b,c]

/-- A totally definite quaternion algebra over a number field has no zero divisors. -/
theorem isDomain_of_isTotallyDefinite [NumberField K] {a b c : K}
    (h : IsTotallyDefinite a b c) : IsDomain ℍ[K,a,b,c] := by
  obtain ⟨hreal, hhamilton⟩ := isTotallyDefinite_iff.mp h
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  let _ : Nonempty (K →+* ℝ) :=
    ⟨NumberField.InfinitePlace.embedding_of_isReal (hreal.isReal w)⟩
  exact isDomain_of_isHamiltonAtAllRealEmbeddings hhamilton

/-- A totally definite quaternion algebra over a number field is a division ring. -/
noncomputable abbrev divisionRingOfIsTotallyDefinite [NumberField K] {a b c : K}
    (h : IsTotallyDefinite a b c) : DivisionRing ℍ[K,a,b,c] :=
  letI : IsDomain ℍ[K,a,b,c] := isDomain_of_isTotallyDefinite h
  divisionRingOfFiniteDimensional K ℍ[K,a,b,c]

end TauCeti.QuaternionAlgebra
