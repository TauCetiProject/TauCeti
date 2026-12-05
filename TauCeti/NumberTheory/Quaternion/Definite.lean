/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.Algebra.Quaternion.Definite

/-!
# Totally definite quaternion algebras

`IsTotallyDefinite` requires Mathlib’s `NumberField.IsTotallyReal`, existence of a real
embedding, and `IsHamiltonAtAllRealEmbeddings`.
The results `isDomain_of_isTotallyDefinite` and `divisionRingOfIsTotallyDefinite`
give the domain and division-ring consequences.
-/

public section

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K]

/-- A quaternion algebra is totally definite if its base field is totally real, has a real
embedding, and the algebra is Hamilton at every real embedding. -/
def IsTotallyDefinite (a b c : K) : Prop :=
  NumberField.IsTotallyReal K ∧ Nonempty (K →+* ℝ) ∧ IsHamiltonAtAllRealEmbeddings a b c

/- Keep the named predicate in simp normal forms rather than expanding it into a conjunction. -/
/-- Total definiteness combines total reality, existence of a real embedding, and the Hamilton
condition at all real embeddings. -/
theorem isTotallyDefinite_iff {a b c : K} :
    IsTotallyDefinite a b c ↔ NumberField.IsTotallyReal K ∧
      Nonempty (K →+* ℝ) ∧ IsHamiltonAtAllRealEmbeddings a b c :=
  Iff.rfl

/-- The base field of a totally definite quaternion algebra is totally real. -/
theorem IsTotallyDefinite.isTotallyReal {a b c : K} (h : IsTotallyDefinite a b c) :
    NumberField.IsTotallyReal K :=
  (isTotallyDefinite_iff.mp h).1

/-- A totally definite quaternion algebra is Hamilton at every real embedding. -/
theorem IsTotallyDefinite.isHamiltonAtAllRealEmbeddings {a b c : K}
    (h : IsTotallyDefinite a b c) : IsHamiltonAtAllRealEmbeddings a b c :=
  (isTotallyDefinite_iff.mp h).2.2

/-- A totally definite quaternion algebra is a domain. -/
theorem isDomain_of_isTotallyDefinite {a b c : K}
    (h : IsTotallyDefinite a b c) : IsDomain ℍ[K,a,b,c] := by
  let _ : Nonempty (K →+* ℝ) := (isTotallyDefinite_iff.mp h).2.1
  exact isDomain_of_isHamiltonAtAllRealEmbeddings h.isHamiltonAtAllRealEmbeddings

/-- A totally definite quaternion algebra is a division ring. -/
noncomputable abbrev divisionRingOfIsTotallyDefinite {a b c : K}
    (h : IsTotallyDefinite a b c) : DivisionRing ℍ[K,a,b,c] :=
  letI : IsDomain ℍ[K,a,b,c] := isDomain_of_isTotallyDefinite h
  divisionRingOfFiniteDimensional K ℍ[K,a,b,c]

end TauCeti.QuaternionAlgebra
