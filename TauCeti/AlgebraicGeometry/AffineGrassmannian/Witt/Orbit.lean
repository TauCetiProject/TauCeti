/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.LocalProperties.Reduced
public import TauCeti.Algebra.Module.ProjectiveLattice.AwayNatCast
public import TauCeti.RingTheory.WittVector.Units
import TauCeti.RingTheory.WittVector.LocallyFree

/-!
# The orbit of the standard Witt vector lattice

Let `R` be a reduced ring in which the prime `p` vanishes, and consider the finite projective
`W(R)`-lattices in `W(R)[1/p]^ι`, the points of the Witt vector affine Grassmannian of `GL_ι` for
`R` perfect. The lattices that are free over `W(R)` are the translates `g • W(R)^ι` of the standard
lattice by `g ∈ GL ι (W(R)[1/p])`, and correspond to the cosets of `GL ι (W(R))`
(`TauCeti.ProjectiveLattice.quotientEquivFree`).

A general lattice need not be free. This file proves that it is free *locally on `Spec R`*: there
are `f₁, …, f_r` generating the unit ideal of `R` such that the base change of `Λ` to each
`W(R_{f_i})` is free, and so is a translate of the standard lattice. In other words, the quotient of
`GL_ι(W(-)[1/p])` by `GL_ι(W(-))` is, locally for the Zariski topology, the Witt vector affine
Grassmannian. The corresponding statement for lattices in Laurent series is
`TauCeti.ProjectiveLattice.exists_finset_span_eq_top_GL_smul_standard_eq_baseChange`.

## Main results

* `TauCeti.AffineGrassmannian.exists_finset_span_eq_top_free_awayNatCastBaseChange`: every Witt
  vector lattice is free locally on `Spec R`.
* `TauCeti.AffineGrassmannian.exists_finset_span_eq_top_GL_smul_standard_eq`: every Witt vector
  lattice is a translate of the standard lattice locally on `Spec R`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.
-/

public section

open Matrix

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsReduced R] {ι : Type*}

/-- **Witt vector lattices are free locally on `Spec R`.** Let `R` be a reduced ring with `p = 0`.
For every lattice `Λ` in `W(R)[1/p]^ι` there are finitely many `f_i ∈ R` generating the unit ideal
such that the base change of `Λ` to each `W(R_{f_i})` is free. -/
theorem exists_finset_span_eq_top_free_awayNatCastBaseChange [Finite ι] (hR : (p : R) = 0)
    (Λ : ProjectiveLattice (WittVector p R) (Localization.Away (p : WittVector p R))
      (ι → Localization.Away (p : WittVector p R))) :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧ ∀ f ∈ s,
      Module.Free (WittVector p (Localization.Away f)) (Λ.awayNatCastBaseChange
        (WittVector.map (algebraMap R (Localization.Away f)))).toSubmodule := by
  obtain ⟨s, hs, hfree⟩ :=
    WittVector.exists_finset_span_eq_top_free_tensorProduct hR Λ.toSubmodule
  refine ⟨s, hs, fun f hf ↦ ?_⟩
  have := hfree f hf
  let := (WittVector.map (p := p) (algebraMap R (Localization.Away f))).toAlgebra
  exact .of_equiv (Λ.awayNatCastBaseChangeEquiv _)

/-- **Witt vector lattices are translates of the standard lattice locally on `Spec R`.** Let `R` be
a reduced ring with `p = 0`. For every lattice `Λ` in `W(R)[1/p]^ι` there are finitely many
`f_i ∈ R` generating the unit ideal such that the base change of `Λ` to each `W(R_{f_i})` is
`g_i • W(R_{f_i})^ι` for some `g_i ∈ GL ι (W(R_{f_i})[1/p])`. -/
theorem exists_finset_span_eq_top_GL_smul_standard_eq [Fintype ι] [DecidableEq ι]
    (hR : (p : R) = 0)
    (Λ : ProjectiveLattice (WittVector p R) (Localization.Away (p : WittVector p R))
      (ι → Localization.Away (p : WittVector p R))) :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧ ∀ f ∈ s,
      ∃ g : GL ι (Localization.Away (p : WittVector p (Localization.Away f))),
        g • ProjectiveLattice.standard (WittVector p (Localization.Away f)) _ ι =
          Λ.awayNatCastBaseChange (WittVector.map (algebraMap R (Localization.Away f))) := by
  obtain ⟨s, hs, hfree⟩ := exists_finset_span_eq_top_free_awayNatCastBaseChange hR Λ
  exact ⟨s, hs, fun f hf ↦ (ProjectiveLattice.exists_GL_smul_standard_eq_iff
    (Submonoid.powers (p : WittVector p (Localization.Away f))) _).mpr (hfree f hf)⟩

end TauCeti.AffineGrassmannian
