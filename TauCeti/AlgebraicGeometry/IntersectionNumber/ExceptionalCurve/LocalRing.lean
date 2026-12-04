/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Thickening

import TauCeti.RingTheory.LocalRing.HilbertSamuel

/-!
# Local ring regularity from exceptional thickenings

If `E` is an exceptional curve of the first kind over a ring `R`, the length over `R` of the
global functions on `nE` is `(n + 1).choose 2` times the length of the global functions on `E`.
Each successive layer contributes the sections of a power of the conormal bundle.

When `R` is Noetherian local and the thickenings compute the quotients by the powers of its
maximal ideal, this length formula gives the Hilbert–Samuel function of a regular surface point.
Consequently `R` is regular of dimension two.

## References

* The Stacks Project, [Lemmas 54.16.3](https://stacks.math.columbia.edu/tag/0C2K)
  and [54.16.4](https://stacks.math.columbia.edu/tag/0C2L).
* Adapted from
  [QPainleve's completed local ring calculation](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/CompletedStalk.lean)
  (Apache-2.0), using lengths in place of dimensions over a ground field.
-/

public section

open CategoryTheory IsLocalRing AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

variable {X : Scheme.{u}} {I : X.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
include hE

/-- The sections of the `d`-th conormal power have length `d + 1` times the length of the
constant field of the exceptional curve. -/
theorem length_cohomology_zero_pullback_pow (d : ℕ) :
    Module.length R (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) =
      (d + 1) * Module.length R (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  let K : Type u := Γ(I.subscheme, ⊤)
  let : Field K := hE.isField_globalSections.toField
  let : Algebra R K := (baseRingToGlobalSections R I.subscheme).toAlgebra
  have hlength (M : I.subscheme.Modules) (hM : 0 < Module.finrank K (Cohomology M 0)) :
      Module.length R (Cohomology M 0) =
        (Module.finrank K (Cohomology M 0) : ℕ∞) * Module.length R K := by
    have := Module.finite_of_finrank_pos hM
    -- The base ring acts through the global functions on the curve.
    have : IsScalarTower R K (Cohomology M 0) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    rw [((Module.finBasis K (Cohomology M 0)).equivFun.restrictScalars R).length_eq,
      Module.length_pi_of_fintype]
    simp [nsmul_eq_mul]
  have hdim := hE.finrank_globalSections_cohomology_zero_pullback_pow d
  have := hE.isIntegral_subscheme
  rw [hlength _ (hdim.symm ▸ Nat.succ_pos d), hlength _ (by simp [K]),
    hdim, finrank_globalSections_cohomology_zero_trivial_eq_one, Nat.cast_one, one_mul,
    Nat.cast_add, Nat.cast_one]

private theorem length_cohomology_zero_trivial_thickening_succ (n : ℕ) :
    Module.length R (Cohomology (InvertibleSheaf.trivial (I ^ (n + 1)).subscheme).obj 0) =
      (n + 1) * Module.length R (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) +
        Module.length R (Cohomology (InvertibleSheaf.trivial (I ^ n).subscheme).obj 0) := by
  let hJ := isEffectiveCartier_pow hE.isEffectiveCartier n
  let e := eqToIso (InvertibleSheaf.pullback_obj_obj I.subschemeι _) ≪≫
    (Scheme.Modules.pullback I.subschemeι).mapIso
      (InvertibleSheaf.tensorTrivialLeftIsoSheaf hJ.toInvertibleSheaf) ≪≫
    eqToIso (InvertibleSheaf.pullback_obj_obj I.subschemeι hJ.toInvertibleSheaf).symm
  have hvan := (subsingleton_cohomology_congr e 2).mpr
    (hE.subsingleton_cohomology_succ_pullback_pow n 1)
  have h := InvertibleSheaf.length_cohomology_pullback_subschemeι_mul
    (InvertibleSheaf.trivial X) I hJ R hvan
  rw [← pow_succ'] at h
  -- The terms of the divisor sequence reduce to the conormal power and the two structure sheaves.
  have hl (j q : ℕ) :=
    (cohomologyBaseLinearEquivOfIso R
      (eqToIso (InvertibleSheaf.pullback_obj_obj (I ^ j).subschemeι (InvertibleSheaf.trivial X)) ≪≫
        InvertibleSheaf.pullbackTrivialObjIso (I ^ j).subschemeι) q).length_eq
  rw [(cohomologyBaseLinearEquivOfIso R e 0).length_eq,
    (cohomologyBaseLinearEquivOfIso R e 1).length_eq, hl n 0, hl (n + 1) 0,
    hl n 1, hl (n + 1) 1] at h
  have := hE.subsingleton_cohomology_succ_pullback_pow n 0
  have := hE.subsingleton_cohomology_succ_trivial_thickening n 0
  have := hE.subsingleton_cohomology_succ_trivial_thickening (n + 1) 0
  simpa only [Module.length_eq_zero, add_zero, hE.length_cohomology_zero_pullback_pow R]
    using h.symm

/-- The global functions on the `n`-th thickening of an exceptional curve have length over the
base ring `R` equal to `(n + 1).choose 2` times the length of the global functions on the curve. -/
theorem length_cohomology_zero_trivial_thickening (n : ℕ) :
    Module.length R (Cohomology (InvertibleSheaf.trivial (I ^ n).subscheme).obj 0) =
      ((n + 1).choose 2 : ℕ) *
        Module.length R (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_top]
    have := subsingleton_cohomology_of_isEmpty
      (InvertibleSheaf.trivial (⊤ : X.IdealSheafData).subscheme).obj 0
    simp
  | succ n ih =>
    rw [hE.length_cohomology_zero_trivial_thickening_succ R n, ih,
      Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]
    simp only [Nat.cast_add, Nat.cast_one, add_mul]

/-- If the quotients of a Noetherian local base ring by powers of its maximal ideal are the
modules of global functions on the corresponding thickenings of an exceptional curve, then the
base ring is regular of dimension two. -/
theorem isRegularLocalRing_and_ringKrullDim_eq_two_of_quotient_equiv
    [IsLocalRing R] [IsNoetherianRing R]
    (e : ∀ n : ℕ, (R ⧸ maximalIdeal R ^ (n + 1)) ≃ₗ[R]
      Cohomology (InvertibleSheaf.trivial (I ^ (n + 1)).subscheme).obj 0) :
    IsRegularLocalRing R ∧ ringKrullDim R = 2 := by
  have hweight : Module.length R (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) = 1 := by
    have h₀ := congrArg (fun J : Ideal R ↦ Module.length R (R ⧸ J))
      (pow_one (maximalIdeal R))
    have h₁ := congrArg (fun J : X.IdealSheafData ↦
      Module.length R (Cohomology (InvertibleSheaf.trivial J.subscheme).obj 0)) (pow_one I)
    exact h₁.symm.trans ((e 0).length_eq.symm.trans
      (h₀.trans (Ideal.length_quotient_eq_one (maximalIdeal R))))
  refine Ideal.isRegularLocalRing_and_ringKrullDim_eq_two_of_hilbertSamuel fun n ↦ ?_
  rw [Ideal.localQuotientHilbertSamuel_bot, (e n).length_eq,
    hE.length_cohomology_zero_trivial_thickening R, hweight, mul_one]

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
