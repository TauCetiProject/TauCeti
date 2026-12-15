/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Over

/-!
# Pullbacks along field-valued points

Given a field-valued point `s : Spec k ⟶ S` and a morphism `f : X ⟶ S`, the first
projection makes `Spec k ×_S X` a scheme over `k`. The scope
`TauCeti.AlgebraicGeometry.FieldValuedPullback` supplies this structure and the
properties inherited by the fibre from `f`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FieldValuedPullback

universe u

variable {S X : Scheme.{u}} {k : Type u} [Field k] (s : Spec (.of k) ⟶ S) (f : X ⟶ S)

/-- The first projection gives a field-valued pullback its structure over the field. -/
noncomputable scoped instance over : (pullback s f).Over (Spec (.of k)) :=
  ⟨pullback.fst s f⟩

/-- A field-valued pullback of a proper morphism is proper over the field. -/
scoped instance isProper [IsProper f] : IsProper (pullback s f ↘ Spec (.of k)) :=
  inferInstanceAs (IsProper (pullback.fst s f))

/-- The field-valued pullback retains the smooth relative dimension of the original morphism. -/
scoped instance smoothOfRelativeDimension {n : ℕ} [SmoothOfRelativeDimension n f] :
    SmoothOfRelativeDimension n (pullback s f ↘ Spec (.of k)) :=
  inferInstanceAs (SmoothOfRelativeDimension n (pullback.fst s f))

/-- A field-valued fibre of a quasi-separated morphism is a quasi-separated space. -/
scoped instance quasiSeparatedSpace [QuasiSeparated f] : QuasiSeparatedSpace ↥(pullback s f) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.fst s f)

end TauCeti.AlgebraicGeometry.FieldValuedPullback
