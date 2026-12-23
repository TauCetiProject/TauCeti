/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Reynolds
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Exact

/-!
# Linear reductivity and normalized cointegrals

Let `H` be a commutative Hopf algebra over a field `k`, the coordinate ring of an affine group `G`.
This file proves that `G` is linearly reductive exactly when there is a linear form `φ` on `H` which
is a left cointegral and satisfies `φ 1 = 1`. Such a form averages the functions on `G`.

## Main results

* `TauCeti.Coalgebra.isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one`: the
  criterion by normalized left cointegrals.

## References

* [J. S. Milne, *Algebraic Groups*, §12.l](https://www.jmilne.org/math/CourseNotes/iAG200.pdf)
* M. E. Sweedler, *Integrals for Hopf algebras*, Ann. of Math. 89 (1969), 323-335.
-/

public section

namespace TauCeti.Coalgebra

universe u v

variable {k : Type u} [Field k] {H : Type v} [CommSemiring H] [HopfAlgebra k H]

/-- **Linear reductivity by averaging.** A commutative Hopf algebra over a field is linearly
reductive exactly when it has a left cointegral with value `1` at the unit. -/
theorem isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one :
    IsLinearlyReductive.{u, v, u} k H ↔
      ∃ φ : Module.Dual k H, IsLeftCointegral φ ∧ φ 1 = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ, h1⟩ ↦ ?_⟩
  · let : Ring H := Algebra.semiringToRing k
    exact ⟨sweedlerIntegral h.sSup_simpleCoefficientSubmodules_eq_top,
      LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
        (isLeftInvariantIntegral_sweedlerIntegral _), sweedlerIntegral_one _⟩
  · refine isLinearlyReductive_iff_forall_fixedMap_surjective_of_surjective.mpr
      fun M N f hf ⟨n, hn⟩ ↦ ?_
    obtain ⟨m, rfl⟩ := hf n
    exact ⟨(hφ.isProj_coactComponent h1 M).codRestrict m,
      (LinearMap.congr_fun (hφ.fixedMap_comp_codRestrict_coactComponent h1 f.hom) m).trans
        ((hφ.isProj_coactComponent h1 N).codRestrict_apply_cod ⟨_, hn⟩)⟩

end TauCeti.Coalgebra
