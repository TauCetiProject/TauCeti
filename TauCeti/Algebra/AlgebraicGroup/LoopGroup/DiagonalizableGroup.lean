/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# The loop group of a diagonalizable group

Let `D(M)` be the diagonalizable group with character group `M`, and let `R` be an integral domain.
A loop `g` in `D(M)(R⸨t⸩)` gives a Laurent unit `g(m)` for each character `m`. The order of this
unit is additive in `m`, so it defines a cocharacter `M →* ℤ`, the order of the loop.

The loops of order zero are the positive loops, and each cocharacter is the order of a loop. Hence
`LD(M)(R) / L⁺D(M)(R)` is the group of cocharacters of `D(M)`. This is the Cartan decomposition for
`D(M)`: the group is commutative, so the double cosets of the positive loops are the cosets. A split
torus of rank `n` is the case `M = ℤⁿ`. No finiteness or freeness condition on `M` is necessary.

The condition on `R` is necessary. For a nonzero nilpotent `ε`, the loop `1 + ε t⁻¹` of `𝔾ₘ` is
not a power of `t` times a positive loop
(`TauCeti.MultiplicativeGroup.not_exists_eq_single_mul_ofPowerSeries`).

## Main definitions

* `TauCeti.DiagonalizableGroup.loopOrder`: the order of a loop, as a homomorphism to cocharacters.
* `TauCeti.DiagonalizableGroup.loopQuotientEquiv`: loops modulo positive loops are the cocharacters.

## Main results

* `TauCeti.DiagonalizableGroup.ker_loopOrder_eq_range_positiveLoopToLoop`: the loops of order zero
  are the positive loops.
* `TauCeti.DiagonalizableGroup.loopOrder_surjective`: each cocharacter is the order of a loop.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  arXiv:1603.05593, Section 1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Chapter VI.1.
-/

public section

open CategoryTheory WithConv PowerSeries LaurentSeries TauCeti.HopfAlgebra

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

namespace DiagonalizableGroup

variable (k : Type u) [CommRing k] (M : Type v) [CommGroup M]

section Points

variable (R : Type w) [CommRing R] [IsDomain R] [Algebra k R]

/-- The **order of a loop** in the diagonalizable group with character group `M`: the cocharacter
which sends a character `m` to the order of the Laurent series `g(m)`. -/
noncomputable def loopOrder :
    WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩) →* (M →* Multiplicative ℤ) :=
  (MonoidHom.compHom (LaurentSeries.unitOrderHom R)).comp (pointsMulEquiv (R := k)).toMonoidHom

variable {k M R}

/-- The value of the order of a loop at a character is the order of a Laurent series. -/
@[simp]
theorem loopOrder_apply (g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)) (m : M) :
    loopOrder k M R g m =
      Multiplicative.ofAdd (pointsMulEquiv (R := k) g m : R⸨X⸩).order :=
  LaurentSeries.unitOrderHom_apply _

/-- Each cocharacter `χ` is the order of a loop, namely of the loop `m ↦ t ^ χ(m)`. -/
theorem loopOrder_surjective : Function.Surjective (loopOrder k M R) := fun χ ↦ by
  refine ⟨(pointsMulEquiv (R := k)).symm
    (((zpowersHom R⸨X⸩ˣ) LaurentSeries.unitX).comp χ), MonoidHom.ext fun m ↦ ?_⟩
  rw [loopOrder_apply, MulEquiv.apply_symm_apply, MonoidHom.comp_apply, zpowersHom_apply,
    LaurentSeries.val_unitX_zpow, HahnSeries.order_single one_ne_zero, ofAdd_toAdd]

/-- A loop has order zero exactly when it extends to the formal disc. -/
theorem ker_loopOrder :
    (loopOrder k M R).ker =
      (AlgHom.mapValue (H := MonoidAlgebra k M)
        (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩)).range := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have hg (m : M) : (pointsMulEquiv (R := k) g m : R⸨X⸩).order = 0 := by
      simpa using DFunLike.congr_fun h m
    have hinj : Function.Injective
        (Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩)) :=
      Units.map_injective HahnSeries.ofPowerSeries_injective
    have hrange (m : M) : pointsMulEquiv (R := k) g m ∈
        (Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩)).range := by
      obtain ⟨v, hv⟩ := LaurentSeries.exists_eq_unitX_zpow_mul (pointsMulEquiv (R := k) g m)
      rw [hg, zpow_zero, one_mul] at hv
      exact ⟨v, hv.symm⟩
    refine ⟨(pointsMulEquiv (R := k)).symm ((MonoidHom.ofInjective hinj).symm.toMonoidHom.comp
      ((pointsMulEquiv (R := k) g).codRestrict _ hrange)), ?_⟩
    refine (pointsMulEquiv (R := k)).injective (MonoidHom.ext fun m ↦ Units.ext ?_)
    rw [pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
    exact congrArg (fun x ↦ ((x : R⸨X⸩ˣ) : R⸨X⸩))
      (MonoidHom.apply_ofInjective_symm hinj ⟨_, hrange m⟩)
  · rintro ⟨p, rfl⟩
    ext m
    rw [loopOrder_apply, pointsMulEquiv_mapValue]
    -- The inclusion `ofPowerSeriesAlg` has the same values as `ofPowerSeries`.
    change (HahnSeries.ofPowerSeries ℤ R (pointsMulEquiv (R := k) p m : R⟦X⟧)).order = 0
    rw [PowerSeries.order_coe, PowerSeries.order_zero_of_isUnit (Units.isUnit _)]
    rfl

variable (k M R) in
/-- **The Cartan decomposition for diagonalizable groups.** Over an integral domain, the loops
modulo the positive loops are the cocharacters. -/
noncomputable def loopQuotientEquiv :
    WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩) ⧸
        (AlgHom.mapValue (H := MonoidAlgebra k M)
          (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩)).range ≃*
      (M →* Multiplicative ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_loopOrder (k := k) (M := M) (R := R)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (loopOrder k M R) loopOrder_surjective)

/-- The bijection sends the class of a loop to its order. -/
@[simp]
theorem loopQuotientEquiv_mk (g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)) :
    loopQuotientEquiv k M R (QuotientGroup.mk g) = loopOrder k M R g :=
  QuotientGroup.kerLift_mk (loopOrder k M R) g

end Points

variable (R : CommAlgCat.{w} k) [IsDomain R]

/-- A loop has order zero exactly when it is a positive loop. -/
theorem ker_loopOrder_eq_range_positiveLoopToLoop :
    (loopOrder k M R).ker =
      ((positiveLoopToLoop k (MonoidAlgebra k M)).app R).hom.range := by
  rw [ker_loopOrder, positiveLoopToLoop_app_hom]
  -- The two sides differ only in the bundling of the coefficient algebra `R`.
  rfl

end DiagonalizableGroup

end TauCeti
