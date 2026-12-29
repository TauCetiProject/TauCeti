/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.RingTheory.Nagata
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.LocalProperty

/-!
# Affine opens of the projective line

The standard charts `𝔸¹_R ⟶ ℙ¹_R` are affine morphisms, and if `R[X]` is a Nagata ring then so is
the ring of functions on every affine open of `ℙ¹_R`.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLine.isAffineHom_polynomialChartι`: the standard charts are
  affine morphisms.
* `TauCeti.AlgebraicGeometry.projectiveLine.isNagata_of_isAffineOpen`: the functions on an affine
  open form a Nagata ring if `R[X]` is Nagata.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

/-- The standard charts of the projective line are affine morphisms: `𝔸¹_R` is affine over
`Spec R`, and `ℙ¹_R` is separated over `Spec R`. -/
instance isAffineHom_polynomialChartι (i : Fin 2) : IsAffineHom (polynomialChartι R i) := by
  have : IsAffineHom (polynomialChartι R i ≫ (projectiveLine R ↘ Spec (.of R))) := by
    rw [polynomialChartι_over]
    infer_instance
  exact .of_comp _ (projectiveLine R ↘ Spec (.of R))

variable {R}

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
