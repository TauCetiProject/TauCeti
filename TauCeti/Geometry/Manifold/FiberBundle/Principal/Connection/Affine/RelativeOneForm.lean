/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action

/-!
# The one-form of a circle connection relative to a reference connection

Two connection forms `A₀` and `A` on a principal circle bundle over a boundaryless base `B` differ
by `π^* (i θ)` for a unique real one-form `θ` on `B`
(`TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_eq_add_mpullback_proj_mapCoeff`). This file
names `θ` and gives its behaviour when one of the connections changes. So a choice of `A₀`
identifies the connections with the real one-forms on `B`.

## Main definitions

* `TauCeti.PrincipalBundle.relativeOneForm`: the one-form `θ` with `A = A₀ + π^* (i θ)`.

## Main results

* `TauCeti.PrincipalBundle.relativeOneForm_eq_iff`: the characterization of `θ`.
* `TauCeti.PrincipalBundle.relativeOneForm_add_relativeOneForm`: the cocycle identity.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §2.1.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]

/-- The real one-form `θ` on the base with `A = A₀ + π^* (i θ)`, for two connections `A₀` and `A` on
a principal circle bundle. -/
def relativeOneForm (A₀ A : connectionForms Circle P IB (𝓡 1)) : SmoothForm IB B ℝ 1 :=
  ((mem_connectionForms_iff.1 A₀.property).existsUnique_eq_add_mpullback_proj_mapCoeff
    (mem_connectionForms_iff.1 A.property)).choose

variable {A₀ A A' : connectionForms Circle P IB (𝓡 1)} {θ : SmoothForm IB B ℝ 1}

/-- The one-form of `A` relative to `A₀` is characterized by `A = A₀ + π^* (i θ)`. -/
theorem relativeOneForm_eq_iff :
    relativeOneForm A₀ A = θ ↔ A.val = A₀.val +
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ) := by
  have h := (mem_connectionForms_iff.1 A₀.property).existsUnique_eq_add_mpullback_proj_mapCoeff
    (mem_connectionForms_iff.1 A.property)
  exact ⟨fun hθ ↦ hθ ▸ h.choose_spec.1, fun hθ ↦ (h.choose_spec.2 θ hθ).symm⟩

variable (A₀ A) in
/-- The connection `A` is `A₀ + π^* (i θ)` for `θ` its one-form relative to `A₀`. -/
theorem coe_eq_add_mpullback_relativeOneForm :
    A.val = A₀.val +
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra (relativeOneForm A₀ A)) :=
  relativeOneForm_eq_iff.1 rfl

variable (A) in
/-- The one-form of a connection relative to itself is zero. -/
@[simp]
theorem relativeOneForm_self : relativeOneForm A A = 0 :=
  relativeOneForm_eq_iff.2 (by simp)

/-- If `A' = A + π^* (i θ)`, the one-forms of `A'` and `A` relative to any reference connection
differ by `θ`. -/
theorem relativeOneForm_eq_add
    (h : A'.val = A.val +
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ)) :
    relativeOneForm A₀ A' = relativeOneForm A₀ A + θ := by
  rw [relativeOneForm_eq_iff, h, coe_eq_add_mpullback_relativeOneForm A₀ A]
  simp only [map_add, add_assoc]

variable (A₀ A A') in
/-- **The cocycle identity.** Changing the reference connection translates the one-form of a
connection. -/
theorem relativeOneForm_add_relativeOneForm :
    relativeOneForm A₀ A + relativeOneForm A A' = relativeOneForm A₀ A' :=
  (relativeOneForm_eq_add (coe_eq_add_mpullback_relativeOneForm A A')).symm

end TauCeti.PrincipalBundle
