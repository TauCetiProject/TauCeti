/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Dominant
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Induced
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.BigCell.LeadingMinor
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.SmoothConnected

/-!
# Highest weight vectors of lower Borel induced modules

For an integer weight `d`, the induced module `∇(d)` is
`TauCeti.GeneralLinear.lowerInduced R d`, the regular functions with
`F(b g) = χ_d(b) F(g)` for lower triangular `b`, where `χ_d(b) = ∏ᵢ bᵢᵢ ^ dᵢ`.
For dominant `d`, its canonical vector `F_d` is
`TauCeti.GeneralLinear.lowerInduced.highestWeightVector` at `d`.

Over any commutative ring `R`, the vectors of `∇(e)` on which the upper triangular Borel
subgroup acts through `χ_d` are the multiples of `F_e` if `d = e` is dominant, and form the
zero submodule if `d ≠ e`. The universal property of the Weyl module `Δ(d)` uses these weight
spaces to compute `Hom(Δ(d), ∇(e))`.

* `TauCeti.GeneralLinear.lowerInduced.highestWeightVector_mem_weightSpace`: the canonical
  vector of `∇(d)` has upper triangular weight `d`.
* `TauCeti.GeneralLinear.lowerInduced.eq_counit_smul_highestWeightVector`: the upper triangular
  semi-invariant vectors of `∇(d)` are multiples of the canonical vector.
* `TauCeti.GeneralLinear.lowerInduced.weightSpace_eq_bot_of_ne`: the other upper triangular
  weight spaces of `∇(d)` vanish.
-/

public section

open TauCeti.DiagonalizableGroup

namespace TauCeti.GeneralLinear

universe u

namespace lowerInduced

variable (R : Type u) [CommRing R] {n : ℕ}

variable {R}

/-- **The highest weight vector of `∇(d)` has weight `d`**: the upper triangular subgroup acts on
it through the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ`. -/
theorem highestWeightVector_mem_weightSpace (d : DominantWeight n) :
    highestWeightVector R d ∈ (UpperTriangular.definingHopfIdeal R n).weightSpace
      (lowerInduced R d.val) (UpperTriangular.weightGroupLike R n d.val) := by
  have h := leadingMinorFunction_mem_rightWeightSubcomodule_weightGroupLike R
    (leadingMinorExponent fun j : Fin n ↦ d.detShiftShape.rowLen j) d.detShift
  rw [funext d.natCast_leadingMinorWeight_detShiftShape_add_detShift] at h
  rw [HopfIdeal.weightSpace_subcomodule, Submodule.mem_comap, SMulMemClass.subtype_apply,
    coe_highestWeightVector]
  exact UpperTriangular.mem_weightSpace_self_iff.mpr h

/-- **The highest weight vectors of an induced module.** If the upper triangular subgroup acts
on a function `v` in `∇(e)`, for a dominant weight `e`, through a character `χ_d`, then `v` is the
multiple `v(1) • F_e` of the highest weight vector of `∇(e)`. -/
theorem eq_counit_smul_highestWeightVector {d : Fin n → ℤ} {e : DominantWeight n}
    {v : lowerInduced R e.val}
    (hv : v ∈ (UpperTriangular.definingHopfIdeal R n).weightSpace (lowerInduced R e.val)
      (UpperTriangular.weightGroupLike R n d)) :
    v = Coalgebra.counit (R := R) (v : coordinateHopfAlgebra R n) • highestWeightVector R e := by
  apply Subtype.ext
  rw [SetLike.val_smul, coe_highestWeightVector]
  refine eq_counit_smul_leadingMinorFunction R (strictMono_id (α := Fin n)) _ _ ?_
    (GroupLike.mem_rightWeightSubcomodule.mpr ?_)
  · rw [funext e.natCast_leadingMinorWeight_detShiftShape_add_detShift,
      leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_lowerInduced R _ strictMono_id]
    exact v.property
  · rw [GroupLike.val_one, ← Comodule.instSelf_coact]
    rw [HopfIdeal.weightSpace_subcomodule, Submodule.mem_comap, SMulMemClass.subtype_apply] at hv
    exact UpperTriangular.lTensor_coact_eq_tmul_one_of_mem_weightSpace hv

/-- **An induced module has no highest weight vectors of other weights.** If the upper triangular
subgroup acts on a function `v` in `∇(e)` through the character `χ_d` with `d ≠ e`, then
`v = 0`. -/
theorem weightSpace_eq_bot_of_ne {d e : Fin n → ℤ} (hde : d ≠ e) :
    (UpperTriangular.definingHopfIdeal R n).weightSpace (lowerInduced R e)
      (UpperTriangular.weightGroupLike R n d) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  by_cases he : Antitone e
  · -- The vector `v` is a multiple of `F_e`, so it has both weights `d` and `e` for the torus.
    have hve : v ∈ (UpperTriangular.definingHopfIdeal R n).weightSpace (lowerInduced R e)
        (UpperTriangular.weightGroupLike R n e) := by
      rw [eq_counit_smul_highestWeightVector (e := ⟨e, he⟩) hv]
      exact Submodule.smul_mem _ _ (highestWeightVector_mem_weightSpace ⟨e, he⟩)
    by_contra hv₀
    have h := SplitTorus.weightCharacter_injective
      (eq_of_mem_weightSpace hv₀
        (UpperTriangular.mem_weightSpace_diagonalTorus_of_mem_weightSpace_weightGroupLike hv)
        (UpperTriangular.mem_weightSpace_diagonalTorus_of_mem_weightSpace_weightGroupLike hve))
    exact hde (funext fun i ↦ congrFun h (ULift.up i))
  · exact Subtype.ext (Subcomodule.mem_bot.mp
      ((lowerInduced_eq_bot_of_not_antitone R he).le v.property))

end lowerInduced

end TauCeti.GeneralLinear
