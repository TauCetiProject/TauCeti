/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Divisor.Hyperplane
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Prime
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections.RegularPair

/-!
# Global sections of the twisting sheaves of a projective Weierstrass model

Let `W` be a Weierstrass curve over a commutative ring `R`, with projective model
`E = projModel W = Proj A` for the homogeneous coordinate ring
`A = R[X, Y, Z] ⧸ (Y²Z + a₁XYZ + a₃YZ² - X³ - a₂X²Z - a₄XZ² - a₆Z³)`. This file computes the global
sections of the twisting sheaves `𝒪_E(m)` over any commutative ring `R` and for any `W`:

* for `m : ℕ`, the map `A_m → Γ(E, 𝒪_E(m))`, `r ↦ r / 1`, is an `R`-linear bijection
  (`WeierstrassCurve.bijective_toTwistingSheaf_top`,
  `WeierstrassCurve.gradingLinearEquivTwistingSheafTop`), so the global sections of `𝒪_E(m)` are
  the forms of degree `m` modulo the Weierstrass equation;
* for `m < 0`, `𝒪_E(m)` has no nonzero global section
  (`WeierstrassCurve.twistingSheaf_top_eq_zero_of_neg`).

The coordinate `Z` is a nonzerodivisor of `A`
(`WeierstrassCurve.Projective.coord_two_mem_nonZeroDivisors`) and `Y` is a nonzerodivisor modulo
`Z` (`WeierstrassCurve.Projective.coord_two_dvd_of_dvd_coord_one_mul`), so this is the criterion
`AlgebraicGeometry.Proj.bijective_toTwistingSheaf_top_of_regular_pair` for a `Proj` whose
homogeneous coordinate ring has a regular sequence of two forms of positive degree.

For an elliptic `W`, the line bundle `𝒪_E(3m[0])` of the multiple `3m[0]` of the zero section has
the class of `𝒪_E(m)` (`WeierstrassCurve.mk_sectionDivisorLineBundle_three_mul`). Hence its global
sections are, as an `R`-module, the degree-`m` part of `A`
(`WeierstrassCurve.nonempty_linearEquiv_sectionDivisorLineBundle_three_mul`): degree by degree,
the sections of the pole sheaves of orders divisible by three are the graded pieces of `A`, as
`R`-modules; compatibility with multiplication is not proved here. This isomorphism is not
canonical: it is induced by an isomorphism of line bundles `𝒪_E(3m[0]) ≅ 𝒪_E(m)`, which is only
determined up to a unit, and no comparison of the form `X / Z` with the function `x` is made here.

## Main results

* `WeierstrassCurve.bijective_toTwistingSheaf_top`: `A_m → Γ(E, 𝒪_E(m))` is bijective.
* `WeierstrassCurve.twistingSheaf_top_eq_zero_of_neg`: `Γ(E, 𝒪_E(m)) = 0` for `m < 0`.
* `WeierstrassCurve.gradingLinearEquivTwistingSheafTop`: the `R`-linear isomorphism
  `A_m ≃ₗ[R] Γ(E, 𝒪_E(m))`.
* `WeierstrassCurve.nonempty_linearEquiv_sectionDivisorLineBundle_three_mul`: for elliptic `W`,
  `Γ(E, 𝒪_E(3m[0])) ≅ A_m` as `R`-modules.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition II.5.13 and
  Exercise III.5.5.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1 and III.3.1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- **The global sections of `𝒪(m)` on a projective Weierstrass model are the forms of degree
`m`**: the map `r ↦ r / 1` from the degree-`m` part of the homogeneous coordinate ring to
`Γ(projModel W, 𝒪(m))` is bijective. No hypothesis on `W` or `R` is needed. -/
theorem bijective_toTwistingSheaf_top (m : ℕ) :
    Function.Bijective (Proj.toTwistingSheaf W.toProjective.grading (rfl : (m : ℤ) = m) ⊤) :=
  Proj.bijective_toTwistingSheaf_top_of_regular_pair
    (W.toProjective.coord_mem_grading 2) one_pos (W.toProjective.coord_mem_grading 1) one_pos
    W.toProjective.coord_two_mem_nonZeroDivisors
    (fun _ ↦ W.toProjective.coord_two_dvd_of_dvd_coord_one_mul) m

/-- **Twisting sheaves of negative degree have no global sections** on a projective Weierstrass
model. -/
theorem twistingSheaf_top_eq_zero_of_neg {m : ℤ} (hm : m < 0)
    (s : Γ(Proj.twistingSheaf W.toProjective.grading m, ⊤)) : s = 0 :=
  Proj.twistingSheaf_top_eq_zero_of_regular_pair_of_neg
    (W.toProjective.coord_mem_grading 2) one_pos (W.toProjective.coord_mem_grading 1) one_pos
    W.toProjective.coord_two_mem_nonZeroDivisors
    (fun _ ↦ W.toProjective.coord_two_dvd_of_dvd_coord_one_mul) hm s

/-- The global sections `r / 1` of `𝒪(n)` on a projective Weierstrass model are linear over the
base ring, which acts on global sections through the structure morphism `projModelOver`. -/
theorem toTwistingSheaf_top_smul {n : ℤ} {m : ℕ} (h : (m : ℤ) = n) (c : R)
    (r : W.toProjective.grading m) :
    Proj.toTwistingSheaf W.toProjective.grading h ⊤ (c • r) =
      c • Proj.toTwistingSheaf W.toProjective.grading h ⊤ r := by
  rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.baseRingToGlobalSections_apply,
    over_projModel, projModelOver_eq_toSpecCoeff, Proj.toSpecCoeff_appTop_smul_toTwistingSheaf]

/-- **The global sections of `𝒪(m)` on a projective Weierstrass model are the forms of degree
`m`**, as an `R`-linear isomorphism `A_m ≃ₗ[R] Γ(projModel W, 𝒪(m))` sending `r` to `r / 1`, where
`A` is the homogeneous coordinate ring. -/
def gradingLinearEquivTwistingSheafTop (m : ℕ) :
    W.toProjective.grading m ≃ₗ[R] Γ(Proj.twistingSheaf W.toProjective.grading m, ⊤) :=
  LinearEquiv.ofBijective
    { toFun := Proj.toTwistingSheaf W.toProjective.grading (rfl : (m : ℤ) = m) ⊤
      map_add' := map_add _
      map_smul' := W.toTwistingSheaf_top_smul rfl }
    (W.bijective_toTwistingSheaf_top m)

@[simp]
theorem gradingLinearEquivTwistingSheafTop_apply (m : ℕ) (r : W.toProjective.grading m) :
    W.gradingLinearEquivTwistingSheafTop m r =
      Proj.toTwistingSheaf W.toProjective.grading (rfl : (m : ℤ) = m) ⊤ r :=
  (rfl)

/-- The inverse of `gradingLinearEquivTwistingSheafTop` recovers the form `r` from the global
section `r / 1`. -/
@[simp]
theorem gradingLinearEquivTwistingSheafTop_symm_toTwistingSheaf (m : ℕ)
    (r : W.toProjective.grading m) :
    (W.gradingLinearEquivTwistingSheafTop m).symm
      (Proj.toTwistingSheaf W.toProjective.grading (rfl : (m : ℤ) = m) ⊤ r) = r :=
  (W.gradingLinearEquivTwistingSheafTop m).symm_apply_apply r

/-- Every global section `s` of `𝒪(m)` is the section `r / 1` of the form `r` that the inverse of
`gradingLinearEquivTwistingSheafTop` assigns to it. -/
@[simp]
theorem toTwistingSheaf_gradingLinearEquivTwistingSheafTop_symm (m : ℕ)
    (s : Γ(Proj.twistingSheaf W.toProjective.grading m, ⊤)) :
    Proj.toTwistingSheaf W.toProjective.grading (rfl : (m : ℤ) = m) ⊤
      ((W.gradingLinearEquivTwistingSheafTop m).symm s) = s :=
  (W.gradingLinearEquivTwistingSheafTop m).apply_symm_apply s

/-- **The sections of `𝒪(3m[0])` are the forms of degree `m`.** On the projective model of an
elliptic Weierstrass curve, the global sections of the line bundle of the divisor `3m[0]` are, as
an `R`-module, the degree-`m` part of the homogeneous coordinate ring: the line bundle has the class
of `𝒪(m)`. -/
theorem nonempty_linearEquiv_sectionDivisorLineBundle_three_mul [W.IsElliptic] (m : ℕ) :
    Nonempty (Γ((sectionDivisorLineBundle W.projModelZero_projModelOver (3 * m)).obj, ⊤) ≃ₗ[R]
      W.toProjective.grading m) := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (W.mk_sectionDivisorLineBundle_three_mul m)
  -- an isomorphism of sheaves of modules is linear on global sections over the base ring, by
  -- functoriality of the global sections as `R`-modules
  let eR : Γ((sectionDivisorLineBundle W.projModelZero_projModelOver (3 * m)).obj, ⊤) ≃ₗ[R]
      Γ(Proj.twistingSheaf W.toProjective.grading m, ⊤) :=
    (Scheme.Modules.globalSectionsLinearEquivSectionsBaseTop R _).trans
      (((Scheme.Modules.globalSectionsBaseFunctor R W.projModel).mapIso e).toLinearEquiv.trans
        (Scheme.Modules.globalSectionsLinearEquivSectionsBaseTop R _).symm)
  exact ⟨eR.trans (W.gradingLinearEquivTwistingSheafTop m).symm⟩

end WeierstrassCurve
