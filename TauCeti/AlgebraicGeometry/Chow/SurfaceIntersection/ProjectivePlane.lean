/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.EulerCharacteristic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# The intersection form of the projective plane

Let `V` be a three-dimensional vector space over a field `k` and `ℙ² = Proj (Sym V)`. The Euler
characteristic of a twisting sheaf on the projective plane is the quadratic polynomial
`χ(𝒪(m)) = (m + 1)(m + 2)/2`, and the class of `𝒪(m)` in the Picard group is the `m`-th power of
the hyperplane class `h = [𝒪(1)]`. The second mixed difference of `χ` therefore identifies the
surface intersection pairing on the powers of `h` with multiplication of the exponents:

`𝒪(a) · 𝒪(b) = χ(𝒪) − χ(𝒪(−a)) − χ(𝒪(−b)) + χ(𝒪(−a − b)) = ab`.

In particular `h · h = 1`: two lines in the plane meet in one point. This is the basic example of
the Euler-characteristic intersection pairing on a surface, and the starting point for computing
the intersection forms of blowups of the plane.

## Main declarations

* `TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_zpow_twistingSheaf_one`:
  `hᵃ · hᵇ = ab` for the hyperplane class `h` of the projective plane.
* `TauCeti.AlgebraicGeometry.Chow.intersectionNumber_twistingSheaf`: `𝒪(a) · 𝒪(b) = ab`.
* `TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_twistingSheaf_one_self`: `h · h = 1`.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise V.1.1 and Example V.1.4.1.
* [The Stacks Project, Definition 33.45.3, Tag 0BEP](https://stacks.math.columbia.edu/tag/0BEP).
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/Chow/ProjectivePlane/Basic.lean`
  (`Chow.classIntersectionNumber_projectivePlane`).
-/

public section

open AlgebraicGeometry TauCeti.SymmetricAlgebra

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

local notation "𝒮" => homogeneousSubmodule k V

/-- On the projective plane, twice the Euler characteristic of the `m`-th power of the
hyperplane class is `(m + 1)(m + 2)`. -/
private theorem two_mul_eulerCharBelow_zpow_twistingSheaf_one (hV : Module.finrank k V = 3)
    (m : ℤ) :
    2 * LineBundleClass.eulerCharBelow k
        (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ m) 3 =
      (m + 1) * (m + 2) := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  rw [← lineBundleClass_twistingSheaf_eq_zpow k V, LineBundleClass.eulerCharBelow_mk]
  exact (Module.finBasisOfFinrankEq k V hV).two_mul_eulerCharBelow_twistingSheaf_of_card_eq_three
    (Fintype.card_fin 3) m

/-- **The intersection form of the projective plane.** For the hyperplane class `h = [𝒪(1)]` of
the projective plane `Proj (Sym V)`, with `V` of dimension three over `k`, the surface
intersection number of `hᵃ` and `hᵇ` is `ab`. -/
theorem classIntersectionNumber_zpow_twistingSheaf_one (hV : Module.finrank k V = 3) (a b : ℤ) :
    classIntersectionNumber k (Proj 𝒮)
        (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ a)
        (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ b) = a * b := by
  have h := two_mul_eulerCharBelow_zpow_twistingSheaf_one hV
  have h₀ := h 0
  have ha := h (-a)
  have hb := h (-b)
  have hab := h (-a + -b)
  rw [zpow_zero] at h₀
  rw [zpow_neg] at ha hb
  rw [zpow_add, zpow_neg, zpow_neg] at hab
  rw [classIntersectionNumber_eq]
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  linear_combination h₀ - ha - hb + hab

/-- **Twisting sheaves on the projective plane.** On the projective plane `Proj (Sym V)`, with
`V` of dimension three over `k`, the surface intersection number of `𝒪(a)` and `𝒪(b)` is `ab`. -/
theorem intersectionNumber_twistingSheaf (hV : Module.finrank k V = 3) (a b : ℤ) :
    intersectionNumber k (Proj 𝒮) ⟨Proj.twistingSheaf 𝒮 a, inferInstance⟩
        ⟨Proj.twistingSheaf 𝒮 b, inferInstance⟩ = a * b := by
  rw [← classIntersectionNumber_mk_mk, lineBundleClass_twistingSheaf_eq_zpow k V a,
    lineBundleClass_twistingSheaf_eq_zpow k V b, classIntersectionNumber_zpow_twistingSheaf_one hV]

/-- **Two lines in the projective plane meet in one point.** The hyperplane class `[𝒪(1)]` of the
projective plane `Proj (Sym V)`, with `V` of dimension three over `k`, has self-intersection
number one. -/
theorem classIntersectionNumber_twistingSheaf_one_self (hV : Module.finrank k V = 3) :
    classIntersectionNumber k (Proj 𝒮) (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩)
      (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩) = 1 := by
  simpa only [zpow_one, mul_one] using classIntersectionNumber_zpow_twistingSheaf_one hV 1 1

end TauCeti.AlgebraicGeometry.Chow
