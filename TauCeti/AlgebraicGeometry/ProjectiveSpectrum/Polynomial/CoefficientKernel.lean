/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoefficientKernel
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Quotient

/-!
# The scheme-theoretic image of projective equations

Let `I` be a homogeneous ideal in a polynomial ring over `R` in finitely many variables.
The image ideal in `R` is the contraction of the saturation of `I` by the variable ideal.
We give this both for the map on global sections and as an ideal sheaf on `Spec R`.

## References

For the coefficient kernel of the generic equations and the definition of inertia forms,
see J.-P. Jouanolou, *Le formalisme du résultant*, Adv. Math. 90 (1991), 117–263,
(1.1)–(1.2) and (4.1.2)–(4.1.3).
-/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HomogeneousIdeal

variable {R : Type (max u v)} [CommRing R] {σ : Type u} [Finite σ]
  (I : HomogeneousIdeal (homogeneousSubmodule σ R))

/-- For a projective quotient in finitely many variables the kernel of the map on global
sections from the coefficient ring is the contraction of the irrelevant saturation. -/
theorem ker_toSpecCoeff_appTop_eq_comap :
    RingHom.ker ((Proj.toSpecCoeff I.quotientGrading).appTop.hom.comp
      (Scheme.ΓSpecIso (.of R)).inv.hom) =
      (⨆ m : ℕ, I.toIdeal.colon (↑(idealOfVars σ R ^ m) : Set _)).comap C := by
  have hfg := (fg_idealOfVars σ R).map (Ideal.Quotient.mk I.toIdeal)
  rw [idealOfVars] at hfg ⊢
  rw [C_eq_algebraMap]
  exact I.ker_toSpecCoeff_appTop_eq_comap_of_iSup_basicOpen_eq_top X (d := fun _ ↦ 1)
    I.mk_X_mem_quotientGrading (fun _ ↦ Nat.one_pos)
    (Proj.iSup_basicOpen_eq_top _ _ I.irrelevant_le_span_range_mk_X) hfg

/-- The scheme-theoretic image in coefficient space of the closed subscheme defined
by homogeneous equations in finitely many variables is cut out by the degree-zero
part of their saturation. -/
theorem map_ker_projι_toSpecCoeff :
    I.projι.ker.map (Proj.toSpecCoeff (homogeneousSubmodule σ R)) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of R)
        ((⨆ m : ℕ, I.toIdeal.colon (↑(idealOfVars σ R ^ m) : Set _)).comap C) := by
  have hfg := (fg_idealOfVars σ R).map (Ideal.Quotient.mk I.toIdeal)
  rw [idealOfVars] at hfg ⊢
  rw [C_eq_algebraMap]
  exact I.map_ker_projι_toSpecCoeff_of_iSup_basicOpen_eq_top X (d := fun _ ↦ 1)
    I.mk_X_mem_quotientGrading (fun _ ↦ Nat.one_pos)
    (Proj.iSup_basicOpen_eq_top _ _ I.irrelevant_le_span_range_mk_X) hfg

end HomogeneousIdeal
