/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.RingTheory.ReesAlgebra.Grading

/-!
# Projectivity of the projective spectrum of the Rees algebra

For a finitely generated ideal `I` of a commutative ring `R`, the scheme `Proj R[It]` is
projective over `R` through its coefficient structure morphism
(`Ideal.FG.isProjectiveOver_proj_reesAlgebra`).

## References

* The projectivity theorem for `Proj R[It]` is adapted from the QPainleve project
  (<https://github.com/q-painleve-lean/QPainleve>, Apache-2.0), file
  `QPainleve/AlgebraicGeometry/Blowup/Projective/Basic.lean`.
-/

public section

open CategoryTheory reesAlgebra

universe u

namespace Ideal

open AlgebraicGeometry

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- **The blowup of an affine scheme along a finitely generated ideal is projective.** For a
finitely generated ideal `I` of `R`, the projective spectrum `Proj R[It]` of the Rees algebra, a
scheme over `R` through its coefficient morphism `Proj.toSpecCoeff`, is projective over `R`. The
statement applies to any `Over` instance whose structure morphism agrees with `Proj.toSpecCoeff`. -/
theorem FG.isProjectiveOver_proj_reesAlgebra (hI : I.FG)
    [(Proj (grade I)).Over (Spec (.of R))]
    (h : Proj (grade I) ↘ Spec (.of R) = Proj.toSpecCoeff (grade I)) :
    (Proj (grade I)).IsProjectiveOver R := by
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  rw [Ideal.submodule_span_eq] at hs
  refine Scheme.isProjectiveOver_proj_of_subset_adjoin R _ h
    (s := Set.range fun i : Fin n ↦ monomialDegreeOne (hs ▸ Ideal.subset_span ⟨i, rfl⟩ : s i ∈ I))
    (Set.finite_range _) ?_ fun i _ ↦ ?_
  · rintro _ ⟨f, rfl⟩
    exact monomialDegreeOne_mem_grade _
  · rw [adjoin_range_monomialDegreeOne_eq_top hs]
    exact Set.subset_univ _

end Ideal
