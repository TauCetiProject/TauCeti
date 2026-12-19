/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.Dynamical
public import TauCeti.AlgebraicGeometry.Compactification.Correspondence.Projections

/-!
# The identity dynamical compactification

A point of the compactified space of a dynamical compactification lies in the interior exactly
when it lies on neither boundary. The identity correspondence of `X`, compactified by the identity
of a compactification `K` of `X`, is dynamical for any two ideal sheaves on `K` whose supports
together form the boundary.

## Main definitions

* `TauCeti.DynamicalCompactification.identity`: the identity correspondence, which is dynamical for
  all boundaries.

## Main results

* `TauCeti.DynamicalCompactification.mem_opensRange_space_j_iff`: a point of the compactified space
  lies in the interior exactly when it lies on neither boundary.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.DynamicalCompactification

variable {C X S : Scheme.{u}} {f : X ⟶ S} {p₁ p₂ : C ⟶ X} {hp : p₁ ≫ f = p₂ ≫ f}

/-- A point of the compactified space lies in the interior exactly when it lies on neither
boundary. -/
theorem mem_opensRange_space_j_iff (A : DynamicalCompactification p₁ p₂ hp) {x : A.space.Xbar} :
    x ∈ A.space.j.opensRange ↔ x ∉ A.positive.support ∧ x ∉ A.negative.support := by
  simp only [← A.boundary, ← SetLike.mem_coe, TopologicalSpace.Closeds.coe_compl, support_mul,
    TopologicalSpace.Closeds.coe_sup, Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff]

section Identity

variable (K : Compactification f) (I J : K.Xbar.IdealSheafData)
  (h : (I * J).support.compl = K.j.opensRange)

/-- The identity correspondence of `X`, compactified by the identity of a compactification `K` of
`X`. It is dynamical for any two ideal sheaves on `K` whose supports together form the boundary. -/
-- The space and the ambient scheme must compute in the types of the projections.
@[expose, implicit_reducible]
noncomputable def identity : DynamicalCompactification (f := f) (𝟙 X) (𝟙 X) rfl where
  toCorrespondenceCompactification :=
    .ofProjections K (a₁ := 𝟙 K.Xbar) (a₂ := 𝟙 K.Xbar) rfl (i := K.j) (by simp) (by simp) (by simp)
  positive := I
  negative := J
  boundary := h
  expanded := by
    rw [CorrespondenceCompactification.ofProjections_fst,
      CorrespondenceCompactification.ofProjections_snd]
  contracted := by
    rw [CorrespondenceCompactification.ofProjections_fst,
      CorrespondenceCompactification.ofProjections_snd]

@[simp]
theorem identity_space : (identity K I J h).space = K :=
  rfl

@[simp]
theorem identity_ambient : (identity K I J h).ambient = K.Xbar :=
  rfl

@[simp]
theorem identity_j : (identity K I J h).j = K.j :=
  rfl

@[simp]
theorem identity_fst : (identity K I J h).fst = 𝟙 K.Xbar := by
  simp only [identity, CorrespondenceCompactification.ofProjections_fst]

@[simp]
theorem identity_snd : (identity K I J h).snd = 𝟙 K.Xbar := by
  simp only [identity, CorrespondenceCompactification.ofProjections_snd]

@[simp]
theorem identity_positive : (identity K I J h).positive = I :=
  rfl

@[simp]
theorem identity_negative : (identity K I J h).negative = J :=
  rfl

end Identity

end TauCeti.DynamicalCompactification
