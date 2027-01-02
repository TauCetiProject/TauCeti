/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Quotient
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import TauCeti.RingTheory.Ideal.ArtinRees
import TauCeti.RingTheory.Ideal.Colon

/-!
# Recovering high-degree equations from a projective family

For a homogeneous ideal `I` with Noetherian quotient `R[X] ⧸ I`, high-degree homogeneous
classes are determined by their sections of the corresponding twist on `Proj (R[X] ⧸ I)`.
This includes a polynomial ring in finitely many variables over a Noetherian base, but
neither finiteness of the variable set nor Noetherianity of the base is required separately.
In particular the kernel of restriction on ambient forms recovers the equations in each
sufficiently large degree, even if `I` is not saturated and the base is nonreduced.

Vanishing on each standard open says that a power of each variable kills the class.
Artin-Rees bounds the degrees in which such irrelevant torsion can occur.
-/

public section

open AlgebraicGeometry CategoryTheory Filter MvPolynomial TauCeti

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HomogeneousIdeal

variable {σ R : Type*} [CommRing R]
  (I : HomogeneousIdeal (homogeneousSubmodule σ R))
  [IsNoetherianRing (MvPolynomial σ R ⧸ I.toIdeal)]

/-- In high degree the section of the twist represented by a homogeneous class on the
projective quotient determines that class. No saturation of the ideal is required. -/
theorem eventually_injective_toTwistingSheaf_quotientGrading :
    ∀ᶠ n : ℕ in atTop, Function.Injective
      (Proj.toTwistingSheaf I.quotientGrading (rfl : (n : ℤ) = n) ⊤) := by
  filter_upwards [Ideal.eventually_inf_saturation_le ⊥
    ((idealOfVars σ R).map (Ideal.Quotient.mk I.toIdeal))] with n hn
  refine (injective_iff_map_eq_zero _).mpr fun r hr ↦ ?_
  refine Subtype.ext (Ideal.mem_bot.mp (hn ⟨?_, ?_⟩))
  · rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    refine (Ideal.mem_iSup_colon_pow_span_range_iff_forall_exists _ _ _
      (IsNoetherian.noetherian _)).mpr fun i ↦ ?_
    have hi := HomogeneousIdeal.mem_irrelevant_of_mem I.quotientGrading Nat.zero_lt_one
      (I.mk_X_mem_quotientGrading i)
    have hU := homOfLE (le_top : Proj.basicOpen I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (X i)) ≤ ⊤)
    have e := congrArg ((Proj.twistingSheaf I.quotientGrading n).presheaf.map hU.op) hr
    rw [Proj.res_toTwistingSheaf, map_zero, Proj.toTwistingSheaf_eq_const,
      Proj.twistingSheaf.const_eq_zero_iff hi] at e
    simpa only [Function.comp_apply, Ideal.mem_bot] using e
  · obtain ⟨p, hp, he⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp r.property
    rw [← he, ← Ideal.map_pow]
    refine Ideal.mem_map_of_mem _ ((mem_pow_idealOfVars_iff n p).mpr fun d hd ↦ ?_)
    rw [Finsupp.degree_eq_weight_one]
    exact ((mem_homogeneousSubmodule _ _).mp hp (mem_support_iff.mp hd)).ge

/-- The forms whose global sections restrict to zero on the projective quotient are exactly
the forms belonging to its defining ideal, in all sufficiently large degrees. -/
theorem eventually_twistingSheafMap_app_top_eq_zero_iff_mem :
    ∀ᶠ n : ℕ in atTop, ∀ p : homogeneousSubmodule σ R n,
      (Proj.twistingSheafMap I.quotientGradingMk
        (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective) n).app ⊤
          (Proj.toTwistingSheaf (homogeneousSubmodule σ R)
            (rfl : (n : ℤ) = n) ⊤ p) = 0 ↔ p.val ∈ I.toIdeal := by
  filter_upwards [I.eventually_injective_toTwistingSheaf_quotientGrading] with n hinj p
  rw [Proj.twistingSheafMap_app_toTwistingSheaf]
  -- The preimage of the top open is definitionally top, including the type of its sections.
  refine Iff.trans (map_eq_zero_iff
    (Proj.toTwistingSheaf I.quotientGrading (rfl : (n : ℤ) = n) ⊤) hinj) ?_
  simp only [Subtype.ext_iff, Submodule.coe_zero, quotientGradingMk_apply,
    Ideal.Quotient.eq_zero_iff_mem]

end HomogeneousIdeal
