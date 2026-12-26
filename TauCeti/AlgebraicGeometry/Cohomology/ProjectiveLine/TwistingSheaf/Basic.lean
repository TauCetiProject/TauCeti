/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.NegativeTwist
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing

/-!
# Cohomology of twists on the projective line

The cohomology of the twisting sheaf `𝒪(m)` on the projective line is free over the
coefficient ring. The free models have the nonnegative parts of `m + 1` summands in degree zero
and `-m - 1` summands in degree one, and zero summands in higher degrees. Over a nontrivial
ring these numbers are the corresponding values of `Module.finrank`.

## References

* [The Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.5.1.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

/-- The cohomology of a twist on the projective line is finitely generated in every degree. -/
instance finite_cohomology_twistingSheaf {m : ℤ} {q : ℕ} :
    Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 m) q) :=
  (Pi.basisFun R (Fin 2)).finite_cohomology_twistingSheaf m q

/-- Over a nontrivial ring the zeroth cohomology of `𝒪(n)` on the projective line has rank
`max (n + 1) 0`. -/
theorem finrank_cohomology_zero_twistingSheaf [Nontrivial R] (n : ℤ) :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 n) 0) = (n + 1).toNat := by
  rcases lt_or_ge n 0 with hn | hn
  · have := SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg (R := R) hn
      (Pi.basisFun R (Fin 2))
    rw [Module.finrank_zero_of_subsingleton]
    omega
  · lift n to ℕ using hn
    rw [SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf n (Pi.basisFun R (Fin 2)),
      Fintype.card_fin, Nat.multichoose_two]
    omega

/-- Number of summands in a free model of degree `q` cohomology of `𝒪(m)` on the
projective line. This is the `Module.finrank` when the coefficient ring is nontrivial. -/
def twistingSheafCohomologyRankFormula (m : ℤ) (q : ℕ) : ℕ :=
  match q with
  | 0 => (m + 1).toNat
  | 1 => (-m - 1).toNat
  | _ + 2 => 0

/-- The coefficient count in degree zero is the nonnegative part of `m + 1`. -/
@[simp]
theorem twistingSheafCohomologyRankFormula_zero (m : ℤ) :
    twistingSheafCohomologyRankFormula m 0 = (m + 1).toNat :=
  (rfl)

/-- The coefficient count in degree one is the nonnegative part of `-m - 1`. -/
@[simp]
theorem twistingSheafCohomologyRankFormula_one (m : ℤ) :
    twistingSheafCohomologyRankFormula m 1 = (-m - 1).toNat :=
  (rfl)

/-- The coefficient count in degree at least two is zero. -/
@[simp]
theorem twistingSheafCohomologyRankFormula_succ_succ (m : ℤ) (q : ℕ) :
    twistingSheafCohomologyRankFormula m (q + 2) = 0 :=
  (rfl)

/-- Over a nontrivial ring, the cohomology of a twist on the projective line has the
rank given by `twistingSheafCohomologyRankFormula`. -/
theorem finrank_cohomology_twistingSheaf [Nontrivial R] (m : ℤ) (q : ℕ) :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 m) q) =
      twistingSheafCohomologyRankFormula m q := by
  match q with
  | 0 => exact finrank_cohomology_zero_twistingSheaf R m
  | 1 =>
    by_cases hm : m ≤ -2
    · have h := finrank_cohomology_one_twistingSheaf R hm
      simp only [twistingSheafCohomologyRankFormula]
      omega
    · let : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) 1) :=
        (Pi.basisFun R (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          (by rw [Fintype.card_fin]; omega) Nat.one_pos
      rw [Module.finrank_zero_of_subsingleton]
      simp only [twistingSheafCohomologyRankFormula]
      omega
  | q + 2 =>
    let := (Pi.basisFun R (Fin 2)).subsingleton_cohomology_proj_of_card_le
      (Proj.twistingSheaf 𝒜 m) (q + 2) (by simp)
    exact Module.finrank_zero_of_subsingleton

/-- The cohomology of a twist on the projective line is free over the coefficient ring. -/
instance free_cohomology_twistingSheaf {m : ℤ} {q : ℕ} :
    Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 m) q) :=
  (Pi.basisFun R (Fin 2)).free_cohomology_twistingSheaf m q

/-- The cohomology of a twist on the projective line admits a trivialization of the
specified rank. -/
theorem nonempty_linearEquiv_cohomology_twistingSheaf (m : ℤ) (q : ℕ) :
    Nonempty (Cohomology (Proj.twistingSheaf 𝒜 m) q ≃ₗ[R]
      (Fin (twistingSheafCohomologyRankFormula m q) → R)) := by
  classical
  by_cases hR : Subsingleton R
  · let := Module.subsingleton R (Cohomology (Proj.twistingSheaf 𝒜 m) q)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · let := not_subsingleton_iff_nontrivial.mp hR
    exact ⟨(Module.finBasisOfFinrankEq R _ (finrank_cohomology_twistingSheaf R m q)).equivFun⟩

end TauCeti.AlgebraicGeometry.projectiveLine

end
