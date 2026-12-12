/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.NegativeTwist
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing

/-!
# Higher direct images of twists on the projective line

For the structure morphism of the projective line over a commutative ring, the higher direct
images of the twisting sheaves are free. The ranks are the nonnegative parts of `m + 1`
in degree zero and `-m - 1` in degree one, and zero in higher degrees.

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

/-- Number of generators of the `q`th higher direct image of the twist `𝒪(m)` on the
projective line. -/
def twistingSheafCohomologyRank (m : ℤ) (q : ℕ) : ℕ :=
  match q with
  | 0 => (m + 1).toNat
  | 1 => (-m - 1).toNat
  | _ + 2 => 0

/-- The coefficient count in degree zero is the nonnegative part of `m + 1`. -/
@[simp]
theorem twistingSheafCohomologyRank_zero (m : ℤ) :
    twistingSheafCohomologyRank m 0 = (m + 1).toNat :=
  (rfl)

/-- The coefficient count in degree one is the nonnegative part of `-m - 1`. -/
@[simp]
theorem twistingSheafCohomologyRank_one (m : ℤ) :
    twistingSheafCohomologyRank m 1 = (-m - 1).toNat :=
  (rfl)

/-- The coefficient count in degree at least two is zero. -/
@[simp]
theorem twistingSheafCohomologyRank_succ_succ (m : ℤ) (q : ℕ) :
    twistingSheafCohomologyRank m (q + 2) = 0 :=
  (rfl)

/-- The first cohomology of a twist of degree at least `-1` vanishes. -/
theorem subsingleton_cohomology_one_twistingSheaf_of_neg_one_le {m : ℤ}
    (hm : -1 ≤ m) : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) 1) :=
  (Pi.basisFun R (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
    (by simp; omega) Nat.one_pos

/-- The cohomology of a twist vanishes in degrees greater than one. -/
theorem subsingleton_cohomology_succ_succ_twistingSheaf (m : ℤ) (q : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) (q + 2)) :=
  (Pi.basisFun R (Fin 2)).subsingleton_cohomology_proj_of_card_le
    (Proj.twistingSheaf 𝒜 m) (q + 2) (by simp)

/-- Over a nontrivial ring, the cohomology of a twist on the projective line has the
rank given by `twistingSheafCohomologyRank`. -/
theorem finrank_cohomology_twistingSheaf [Nontrivial R] (m : ℤ) (q : ℕ) :
    Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 m) q) = twistingSheafCohomologyRank m q := by
  match q with
  | 0 => exact finrank_cohomology_zero_twistingSheaf R m
  | 1 =>
    by_cases hm : m ≤ -2
    · have h := finrank_cohomology_one_twistingSheaf R hm
      simp only [twistingSheafCohomologyRank]
      omega
    · let := subsingleton_cohomology_one_twistingSheaf_of_neg_one_le R (by omega : -1 ≤ m)
      rw [Module.finrank_zero_of_subsingleton]
      simp only [twistingSheafCohomologyRank]
      omega
  | q + 2 =>
    let := subsingleton_cohomology_succ_succ_twistingSheaf R m q
    exact Module.finrank_zero_of_subsingleton

/-- The cohomology of a twist on the projective line is free over the coefficient ring. -/
theorem free_cohomology_twistingSheaf (m : ℤ) (q : ℕ) :
    Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 m) q) := by
  match q with
  | 0 => infer_instance
  | 1 =>
    exact (Pi.basisFun R (Fin 2)).free_cohomology_top_twistingSheaf m (n := 0) (by simp)
  | q + 2 =>
    let := subsingleton_cohomology_succ_succ_twistingSheaf R m q
    exact Module.Free.of_subsingleton _ _

/-- The cohomology of a twist on the projective line admits a trivialization of the
specified rank. -/
theorem nonempty_cohomologyTwistingSheafLinearEquiv (m : ℤ) (q : ℕ) :
    Nonempty (Cohomology (Proj.twistingSheaf 𝒜 m) q ≃ₗ[R]
      (Fin (twistingSheafCohomologyRank m q) → R)) := by
  classical
  by_cases hR : Subsingleton R
  · let := Module.subsingleton R (Cohomology (Proj.twistingSheaf 𝒜 m) q)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · let := not_subsingleton_iff_nontrivial.mp hR
    let := free_cohomology_twistingSheaf R m q
    let := (Pi.basisFun R (Fin 2)).finite_cohomology_twistingSheaf m q
    exact ⟨(Module.finBasisOfFinrankEq R _ (finrank_cohomology_twistingSheaf R m q)).equivFun⟩

/-- The `q`th higher direct image of `𝒪(m)` on the projective line admits a trivialization
of the corresponding cohomology rank. -/
theorem nonempty_higherDirectImageTwistingSheafIsoFree (m : ℤ) (q : ℕ) :
    Nonempty (((projectiveLine R ↘ Spec (.of R)).higherDirectImage q).obj
      (Proj.twistingSheaf 𝒜 m) ≅ (FiniteLocallyFreeSheaf.free (Spec (.of R))
        (ULift.{u} (Fin (twistingSheafCohomologyRank m q)))).obj) := by
  obtain ⟨e⟩ := nonempty_cohomologyTwistingSheafLinearEquiv R m q
  exact ⟨((Proj.twistingSheaf 𝒜 m).tildeCohomologyIsoHigherDirectImage R q).symm ≪≫
    (tilde.functor (.of R)).mapIso e.toModuleIso ≪≫ FiniteLocallyFreeSheaf.tildePiIsoFree (.of R) _⟩

end TauCeti.AlgebraicGeometry.projectiveLine

end
