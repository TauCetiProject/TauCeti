/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.RingTheory.Nagata
import TauCeti.AlgebraicGeometry.Scheme.LocalProperty

/-!
# The projective line over a ring with Nagata polynomial ring

If `R[X]` is a Nagata ring, then so is the ring of functions on every affine open of `ℙ¹_R`
(`TauCeti.AlgebraicGeometry.projectiveLine.isNagata_of_isAffineOpen`).
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R]

/-- If `R[X]` is a Nagata ring, then so is the ring of functions on every affine open of the
projective line over `R`. -/
theorem isNagata_of_isAffineOpen [Ring.IsNagata R[X]] {U : (projectiveLine R).Opens}
    (hU : IsAffineOpen U) : Ring.IsNagata Γ(projectiveLine R, U) :=
  (Scheme.forall_affineOpens_iff_of_iSup_eq_top (fun A _ ↦ Ring.IsNagata A)
    (fun e _ ↦ e.isNagata) (fun _ _ ↦ inferInstance)
    (fun hs h ↦ .of_span_eq_top hs fun f hf ↦ h ⟨f, hf⟩)
    (fun i : Fin 2 ↦ ⟨awayι R i ''ᵁ ⊤, isAffineOpen_image_awayι_top R i⟩)
    ((iSup_congr fun i ↦ image_awayι_top R i).trans (iSup_basicOpen_coord_eq_top R))).mpr
    (fun i ↦ (chartSectionsEquiv R i).symm.isNagata) ⟨U, hU⟩

end TauCeti.AlgebraicGeometry.projectiveLine
