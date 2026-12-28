/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic

/-!
# The loop group of a diagonalizable group

Let `D(M)` be the diagonalizable group with character group `M`, and let `R` be an integral domain.
A loop `g` in `D(M)(R⸨t⸩)` gives a Laurent unit `g(m)` for each character `m`. The order of this
unit is additive in `m`, so it defines a cocharacter `M →* ℤ`, the order of the loop.

The loops of order zero are the positive loops; this holds for each commutative semiring `R` without
zero divisors. Each cocharacter is the order of a loop. Hence `LD(M)(R) / L⁺D(M)(R)` is the group of
cocharacters of `D(M)`. This is the Cartan decomposition for `D(M)`: the group is commutative, so
the double cosets of the positive loops are the cosets. A split torus of rank `n` is the case
`M = ℤⁿ`. No finiteness or freeness condition on `M` is necessary.

Some condition on `R` is necessary: over a nonreduced ring existence fails. For a nonzero nilpotent
`ε`, the loop `1 + ε t⁻¹` of `𝔾ₘ` is not a power of `t` times a positive loop
(`TauCeti.MultiplicativeGroup.not_exists_eq_single_mul_ofPowerSeries`).

## Main definitions

* `TauCeti.DiagonalizableGroup.loopOrder`: the order of a loop, as a homomorphism to cocharacters.
* `TauCeti.DiagonalizableGroup.loopQuotientEquiv`: loops modulo positive loops are the cocharacters.

## Main results

* `TauCeti.DiagonalizableGroup.ker_loopOrder_eq_range_positiveLoopToLoop`: the loops of order zero
  are the positive loops.
* `TauCeti.DiagonalizableGroup.loopOrder_loopPoint`: the order of the loop `t^ψ` is `ψ`, so each
  cocharacter is the order of a loop.
* `TauCeti.DiagonalizableGroup.exists_eq_loopPoint_mul`: each loop is `t^ψ g` for a cocharacter `ψ`
  and a positive loop `g`. The pair is unique by
  `TauCeti.DiagonalizableGroup.loopPoint_mul_eq_loopPoint_mul_iff`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  arXiv:1603.05593, Section 1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Chapter VI.1.
-/

public section

open CategoryTheory WithConv PowerSeries LaurentSeries TauCeti.HopfAlgebra TauCeti.Cocharacter

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

namespace DiagonalizableGroup

section Order

variable (k : Type u) [CommSemiring k] (M : Type v) [CommGroup M]
variable (R : Type w) [CommSemiring R] [NoZeroDivisors R] [Algebra k R]

/-- The **order of a loop** in the diagonalizable group with character group `M`: the cocharacter
which sends a character `m` to the order of the Laurent series `g(m)`. -/
noncomputable def loopOrder :
    WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩) →* (M →* Multiplicative ℤ) :=
  (pointsMulEquiv (R := k)).toMonoidHom.compr₂ (LaurentSeries.unitOrderHom R)

variable {k M R}

/-- The value of the order of a loop at a character is the order of a Laurent series. -/
@[simp]
theorem loopOrder_apply (g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)) (m : M) :
    loopOrder k M R g m =
      Multiplicative.ofAdd (pointsMulEquiv (R := k) g m : R⸨X⸩).order :=
  LaurentSeries.unitOrderHom_apply _

/-- A loop has order zero exactly when it extends to the formal disc. -/
theorem ker_loopOrder :
    (loopOrder k M R).ker =
      (AlgHom.mapValue (H := MonoidAlgebra k M)
        (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩)).range := by
  ext g
  constructor
  · intro h
    rw [MonoidHom.mem_range, ← MonoidHom.mem_mrange,
      AlgHom.mem_mrange_mapValue_iff HahnSeries.ofPowerSeries_injective]
    intro x
    rw [MonoidAlgebra.lift_unique g.ofConv x, Finsupp.sum]
    refine Subalgebra.sum_mem _ fun m _ ↦ Subalgebra.smul_mem _ ?_ _
    have hm : pointsMulEquiv (R := k) g m ∈ (LaurentSeries.unitOrderHom R).ker := by
      rw [MonoidHom.mem_ker, LaurentSeries.unitOrderHom_apply, ← loopOrder_apply,
        MonoidHom.mem_ker.1 h, one_apply]
    rw [LaurentSeries.ker_unitOrderHom] at hm
    obtain ⟨v, hv⟩ := hm
    have hv' := congrArg Units.val hv
    simp only [Units.coe_map, MonoidHom.coe_ofClass, pointsMulEquiv_apply,
      charOfPoint_apply_coe] at hv'
    exact ⟨v, by simpa [HahnSeries.coe_ofPowerSeriesAlg] using hv'⟩
  · rintro ⟨p, rfl⟩
    refine MonoidHom.mem_ker.2 (MonoidHom.ext fun m ↦ ?_)
    rw [loopOrder_apply, ← LaurentSeries.unitOrderHom_apply,
      pointsMulEquiv_mapValue_ofPowerSeriesAlg, one_apply, ← MonoidHom.mem_ker,
      LaurentSeries.ker_unitOrderHom]
    exact ⟨_, rfl⟩

end Order

variable {k : Type u} {M : Type v} [CommGroup M]

section Points

variable {R : Type w} [CommRing R] [IsDomain R]

variable [CommRing k] [Algebra k R]

/-- The order of the loop `t^ψ` of a cocharacter `ψ` is `ψ`. -/
@[simp]
theorem loopOrder_loopPoint (ψ : M →* Multiplicative ℤ) :
    loopOrder k M R (loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ)) = ψ := by
  ext1 m
  rw [loopOrder_apply, ← LaurentSeries.unitOrderHom_apply, pointsMulEquiv_loopPoint,
    LaurentSeries.unitOrderHom_unitX_zpow, pairing_def, ofAdd_toAdd]

/-- Each cocharacter is the order of a loop. -/
theorem loopOrder_surjective : Function.Surjective (loopOrder k M R) :=
  fun ψ ↦ ⟨_, loopOrder_loopPoint ψ⟩

/-- **Loops of a diagonalizable group over a domain.** Every loop is `t^ψ g` for a cocharacter `ψ`
and a positive loop `g`. -/
theorem exists_eq_loopPoint_mul (g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)) :
    ∃ (ψ : M →* Multiplicative ℤ) (p : WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧)),
      g = loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ) *
        AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p := by
  have h : (loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter (loopOrder k M R g)))⁻¹ *
      g ∈ (loopOrder k M R).ker := by
    rw [← MonoidHom.eq_iff, loopOrder_loopPoint]
  rw [ker_loopOrder] at h
  obtain ⟨p, hp⟩ := h
  exact ⟨_, p, by rw [hp, mul_inv_cancel_left]⟩

end Points

variable (k M) [CommRing k] (R : CommAlgCat.{w} k)

/-- A loop has order zero exactly when it is a positive loop. -/
theorem ker_loopOrder_eq_range_positiveLoopToLoop [NoZeroDivisors R] :
    (loopOrder k M R).ker =
      ((positiveLoopToLoop k (MonoidAlgebra k M)).app R).hom.range := by
  rw [ker_loopOrder, positiveLoopToLoop_app_hom]
  -- The two sides differ only in the bundling of the coefficient algebra `R`.
  rfl

variable [IsDomain R]

/-- **The Cartan decomposition for diagonalizable groups.** Over an integral domain, the loops
modulo the positive loops are the cocharacters. -/
noncomputable def loopQuotientEquiv :
    (loopGroup k (MonoidAlgebra k M)).obj R ⧸
        ((positiveLoopToLoop k (MonoidAlgebra k M)).app R).hom.range ≃*
      (M →* Multiplicative ℤ) :=
  QuotientGroup.liftEquiv _ (loopOrder_surjective (k := k) (M := M) (R := R))
    (ker_loopOrder_eq_range_positiveLoopToLoop k M R).symm

/-- The bijection sends the class of a loop to its order. -/
-- Not `@[simp]`: `Functor.comp_obj` already rewrites the type of the left-hand side.
theorem loopQuotientEquiv_mk (g : (loopGroup k (MonoidAlgebra k M)).obj R) :
    loopQuotientEquiv k M R (QuotientGroup.mk g) = loopOrder k M R g :=
  QuotientGroup.liftEquiv_mk _ _ _ g

/-- The inverse of the bijection sends a cocharacter `ψ` to the class of the loop `t^ψ`. -/
-- Not `@[simp]`: `Functor.comp_obj` already rewrites the type of the left-hand side.
theorem loopQuotientEquiv_symm_apply (ψ : M →* Multiplicative ℤ) :
    (loopQuotientEquiv k M R).symm ψ =
      QuotientGroup.mk (loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ)) :=
  (MulEquiv.symm_apply_eq _).mpr
    ((loopQuotientEquiv_mk k M R _).trans (loopOrder_loopPoint ψ)).symm

end DiagonalizableGroup

end TauCeti
