/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Geometry.Hodge.Conjugation

/-!
# Direct sums of conjugations

The direct sum of a family of complex vector spaces with conjugation carries the conjugation that
acts on each summand by the given one. It is the counterpart for direct sums of
`TauCeti.Hodge.Conjugation.pi`.

## Main definitions

* `TauCeti.Hodge.Conjugation.directSum`: the direct sum of a family of conjugations.
-/

public section

open scoped DirectSum

namespace TauCeti.Hodge.Conjugation

variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- The direct sum of a family of conjugations, acting on each summand by the given one. -/
noncomputable def directSum (ω : ∀ i, Conjugation (W i)) : Conjugation (⨁ i, W i) where
  toEquiv := LinearEquiv.ofInvolutive
    { DirectSum.map fun i ↦ (ω i).toEquiv.toLinearMap.toAddMonoidHom with
      map_smul' := fun c x ↦ DFinsupp.ext fun i ↦ by simp [DirectSum.smul_apply] }
    fun x ↦ DFinsupp.ext fun i ↦ by simp
  involutive x := DFinsupp.ext fun i ↦ by simp

/-- The underlying additive map of a direct sum of conjugations is the map of direct sums that
they induce. -/
theorem directSum_toEquiv_eq_map (ω : ∀ i, Conjugation (W i)) (x : ⨁ i, W i) :
    (directSum ω).toEquiv x =
      DirectSum.map (fun i ↦ (ω i).toEquiv.toLinearMap.toAddMonoidHom) x :=
  (rfl)

/-- A direct sum of conjugations acts componentwise. -/
@[simp]
theorem directSum_toEquiv_apply (ω : ∀ i, Conjugation (W i)) (x : ⨁ i, W i) (i : ι) :
    (directSum ω).toEquiv x i = (ω i).toEquiv (x i) :=
  (rfl)

/-- A direct sum of conjugations acts on each summand by the given conjugation. -/
@[simp]
theorem directSum_toEquiv_of [DecidableEq ι] (ω : ∀ i, Conjugation (W i)) (i : ι) (x : W i) :
    (directSum ω).toEquiv (DirectSum.of W i x) = DirectSum.of W i ((ω i).toEquiv x) :=
  DirectSum.map_of _ i x

end TauCeti.Hodge.Conjugation
