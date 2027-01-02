/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Envelope.Basic
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Pivotal

/-!
# Traces in the additive and idempotent envelope

Let `C` be a pivotal category that is monoidal preadditive. Its idempotent completion `Karoubi C`
and its additive and idempotent envelope `Karoubi (Mat_ C)` are pivotal. The functor
`CategoryTheory.Idempotents.Karoubi.toEnvelope C` between them preserves traces: both the trace of
an endomorphism of `(X, p)` and the trace of its image are the trace of the underlying endomorphism
of `X`. So the image of `(X, p)` has the quantum dimension `tr(p)`, if `C` is spherical.

The endomorphisms of the unit of the envelope are matrices with one entry, and the statements are
about this entry.

## Main results

* `CategoryTheory.Idempotents.Karoubi.leftTrace_toEnvelope_map_f_apply`,
  `CategoryTheory.Idempotents.Karoubi.rightTrace_toEnvelope_map_f_apply` and
  `CategoryTheory.Idempotents.Karoubi.trace_toEnvelope_map_f_apply`: the traces.
* `CategoryTheory.Idempotents.Karoubi.quantumDim_toEnvelope_obj_f_apply`: the quantum dimension of
  the image of `(X, p)` is the trace of `p`.
-/

public section

namespace CategoryTheory.Idempotents.Karoubi

open MonoidalCategory TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategory C]

/-- The left trace of the image of an endomorphism of `(X, p)` in the envelope is the left trace of
the underlying endomorphism of `X`. -/
theorem leftTrace_toEnvelope_map_f_apply {P : Karoubi C} (f : P ⟶ P) (u v : (𝟙_ (Mat_ C)).ι) :
    ((leftTrace ((toEnvelope C).map f)).f : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)) u v = leftTrace f.f := by
  rw [leftTrace_f, Mat_.leftTrace_apply]
  -- The image of `f` is the matrix with the one entry `f.f`, by definition of the embedding.
  exact Fintype.sum_subsingleton _ PUnit.unit

/-- The right trace of the image of an endomorphism of `(X, p)` in the envelope is the right trace
of the underlying endomorphism of `X`. -/
theorem rightTrace_toEnvelope_map_f_apply {P : Karoubi C} (f : P ⟶ P) (u v : (𝟙_ (Mat_ C)).ι) :
    ((rightTrace ((toEnvelope C).map f)).f : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)) u v = rightTrace f.f := by
  rw [rightTrace_f, Mat_.rightTrace_apply]
  -- The image of `f` is the matrix with the one entry `f.f`, by definition of the embedding.
  exact Fintype.sum_subsingleton _ PUnit.unit

variable [SphericalCategory C]

/-- **The functor to the envelope preserves traces**: the trace of the image of an endomorphism of
`(X, p)` is the trace of the underlying endomorphism of `X`. -/
theorem trace_toEnvelope_map_f_apply {P : Karoubi C} (f : P ⟶ P) (u v : (𝟙_ (Mat_ C)).ι) :
    ((trace ((toEnvelope C).map f)).f : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)) u v = trace f.f := by
  rw [trace_eq_leftTrace, leftTrace_toEnvelope_map_f_apply, trace_eq_leftTrace]

/-- **The quantum dimension of the image of `(X, p)` in the envelope is the trace of `p`.** -/
theorem quantumDim_toEnvelope_obj_f_apply (P : Karoubi C) (u v : (𝟙_ (Mat_ C)).ι) :
    ((quantumDim ((toEnvelope C).obj P)).f : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)) u v = trace P.p := by
  rw [← trace_id, ← (toEnvelope C).map_id, trace_toEnvelope_map_f_apply, id_f]

end CategoryTheory.Idempotents.Karoubi
