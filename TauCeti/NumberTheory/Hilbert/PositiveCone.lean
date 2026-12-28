/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TotalMonoidAlgebra.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.Algebra.Order.Antidiag.FiniteSublevels
public import TauCeti.Algebra.TotalMonoidAlgebra.NovikovSeries
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import Mathlib.Algebra.AffineMonoid.Irreducible
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import TauCeti.NumberTheory.NumberField.FractionalIdeal.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.BoundedConjugates
import TauCeti.NumberTheory.NumberField.Units.Dirichlet

/-!
# The totally positive cone of a lattice in a totally real field

Let `K` be a field and `Λ ⊆ K` a `ℤ`-submodule. Its **totally positive cone** is
`P_Λ = Λ_+ ∪ {0}`, where `Λ_+` is the set of totally positive elements of `Λ`
(`NumberField.IsTotallyPositive`: positive under every real embedding `τ_w`). At a cusp of a
Hilbert modular variety for a totally real field `K`, `Λ` is the character lattice and the
`q`-expansion of a holomorphic Hilbert modular form is a series in the monomials `q^ξ`, `ξ ∈ P_Λ`
(Koecher's principle). This file records the arithmetic of the exponent monoid `P_Λ`.

* `P_Λ` is an additive submonoid of `K`. When `K` is a totally real number field, it has no nonzero
  additive unit: a totally positive element is nonzero, and `ξ` and `-ξ` are never both totally
  positive.
* The trace `Tr_{K/ℚ}` is additive, positive on `Λ_+`, and, for finitely generated `Λ`, has finite
  sublevel sets on `P_Λ`: every `ξ ∈ P_Λ` with `Tr(ξ) ≤ c` has absolute value at most `c` at every
  infinite place, and lies in a finitely generated `𝓞 K`-submodule. This is the finiteness that
  lets formal series with exponents in `P_Λ` be multiplied, since both terms of a decomposition
  `ξ = a + b` in `P_Λ` have trace at most `Tr(ξ)`.
* Hence, for finitely generated `Λ` over a totally real number field `K`, every element of `P_Λ`
  has only finitely many decompositions `ξ = a + b` in `P_Λ`, so the formal series `R⟦P_Λ⟧` of all
  functions `P_Λ → R` (Mathlib's `TotalAddMonoidAlgebra`) form a ring under convolution: the ring
  of formal series in which the `q`-expansions at the cusp lie. Over a ring `R`, its units are the
  series whose constant coefficient is a unit, and it is local, or a domain, when `R` is. Extension
  by zero identifies it with the Novikov series for the trace on `Λ` that are supported in `P_Λ`.
* Multiplication by a nonzero `x` with `x Λ ⊆ Λ` maps `P_Λ` into itself exactly when `x` is totally
  positive, as soon as `Λ_+` is nonempty. The totally positive multiplier units of `Λ` therefore act
  on `P_Λ` by additive automorphisms.
* For a nonzero fractional ideal `Λ` of a totally real field of degree greater than `1`, `P_Λ` is
  not finitely generated. If it were, it would be the cone of a finitely generated sublattice
  stable under the totally positive units. An element `ξ₀` of least trace in its totally positive
  part is irreducible, and so is every `v^n ξ₀` for a totally positive unit `v`. A unit large at
  one place has infinite order, so these are infinitely many irreducible elements, while a
  finitely generated monoid with no nontrivial unit has only finitely many.

## Main definitions

* `Submodule.totallyPositiveCone`: the cone `P_Λ = Λ_+ ∪ {0}` of a `ℤ`-submodule `Λ` of `K`, as an
  additive submonoid of `K`.
* `Submodule.instDistribMulActionMultiplierUnits`: the action of the totally positive multiplier
  units of `Λ` on `P_Λ` by additive automorphisms.
* `Submodule.totallyPositiveConeTrace`: the trace, as a real-valued additive map on `P_Λ`.
* `Submodule.instHasAntidiagonalTotallyPositiveCone`: for finitely generated `Λ` over a totally
  real number field, the finitely many decompositions of each element of `P_Λ`, which make
  `R⟦P_Λ⟧` a ring.
* `Submodule.totallyPositiveConeSeriesEquiv`: for finitely generated `Λ` over a totally real
  number field, extension by zero, an `R`-algebra isomorphism from `R⟦P_Λ⟧` onto the Novikov
  series for the trace on `Λ` supported in `P_Λ`.

## Main results

* `Submodule.instSubsingletonAddUnitsTotallyPositiveCone`: over a totally real number field, `0` is
  the only additive unit of `P_Λ`.
* `Submodule.finite_setOf_mem_totallyPositiveCone_trace_le`: for finitely generated `Λ`, only
  finitely many elements of `P_Λ` have trace at most a given real number.
* `Submodule.instIsDomainTotalAddMonoidAlgebraTotallyPositiveCone`: for finitely generated `Λ` over
  a totally real number field and a domain `R`, `R⟦P_Λ⟧` is a domain.
* `Submodule.forall_mul_mem_totallyPositiveCone_iff`: if `Λ_+` is nonempty, a nonzero `x` with
  `x Λ ⊆ Λ` maps `P_Λ` into itself exactly when `x` is totally positive.
* `Submodule.addIrreducible_of_forall_trace_le`: an element of `Λ_+` of least trace is irreducible
  in `P_Λ`.
* `Submodule.not_isAddFG_totallyPositiveCone_of_not_isOfFinOrder`: `P_Λ` is not finitely generated
  when `Λ_+` is nonempty and `Λ` has a totally positive multiplier unit of infinite order.
* `Submodule.not_isAddFG_totallyPositiveCone`: for a totally real field of degree greater than `1`
  and a nonzero `𝓞 K`-submodule `I` of `K`, such as a nonzero fractional ideal, `P_I` is not
  finitely generated.

## References

* M. Dimitrov, *Compactifications arithmétiques des variétés de Hilbert et formes modulaires de
  Hilbert pour Γ₁(c, n)*, in *Geometric Aspects of Dwork Theory*, de Gruyter, 2004, §2,
  pp. 529–530, and the proof of Théorème 8.3, p. 547.
-/

public section

open NumberField NumberField.InfinitePlace
open scoped NumberField

namespace Submodule

variable {K : Type*} [Field K]

/-! ### The cone and its monoid structure -/

/-- The **totally positive cone** `P_Λ = Λ_+ ∪ {0}` of a `ℤ`-submodule `Λ` of a field `K`: the
elements of `Λ` that are `0` or totally positive. It is an additive submonoid of `K`, the monoid
of exponents of `q`-expansions at a Hilbert cusp with character lattice `Λ`. -/
def totallyPositiveCone (Λ : Submodule ℤ K) : AddSubmonoid K where
  carrier := {ξ | ξ ∈ Λ ∧ (ξ = 0 ∨ IsTotallyPositive ξ)}
  add_mem' := by
    rintro ξ η ⟨hξΛ, hξ⟩ ⟨hηΛ, hη⟩
    refine ⟨Λ.add_mem hξΛ hηΛ, ?_⟩
    rcases hξ with rfl | hξ
    · simpa using hη
    rcases hη with rfl | hη
    · simpa using Or.inr hξ
    exact Or.inr (hξ.add hη)
  zero_mem' := ⟨Λ.zero_mem, Or.inl rfl⟩

variable {Λ Λ' : Submodule ℤ K} {ξ x : K}

@[simp]
theorem mem_totallyPositiveCone :
    ξ ∈ Λ.totallyPositiveCone ↔ ξ ∈ Λ ∧ (ξ = 0 ∨ IsTotallyPositive ξ) :=
  Iff.rfl

/-- A totally positive element of `Λ` lies in `P_Λ`. -/
theorem mem_totallyPositiveCone_of_isTotallyPositive (hξΛ : ξ ∈ Λ) (hξ : IsTotallyPositive ξ) :
    ξ ∈ Λ.totallyPositiveCone :=
  ⟨hξΛ, Or.inr hξ⟩

theorem totallyPositiveCone_le_toAddSubmonoid (Λ : Submodule ℤ K) :
    Λ.totallyPositiveCone ≤ Λ.toAddSubmonoid :=
  fun _ hξ ↦ hξ.1

/-- A larger lattice has a larger totally positive cone. -/
@[gcongr]
theorem totallyPositiveCone_mono (h : Λ ≤ Λ') : Λ.totallyPositiveCone ≤ Λ'.totallyPositiveCone :=
  fun _ hξ ↦ ⟨h hξ.1, hξ.2⟩

/-- A nonzero element of `P_Λ` is totally positive. -/
theorem isTotallyPositive_of_mem_totallyPositiveCone (hξ : ξ ∈ Λ.totallyPositiveCone)
    (hξ₀ : ξ ≠ 0) : IsTotallyPositive ξ :=
  hξ.2.resolve_left hξ₀

section TotallyReal

variable [NumberField K] [IsTotallyReal K]

/-- `P_Λ` contains no pair `ξ, -ξ` except `0, 0`: at a real place `ξ` and `-ξ` cannot both be
positive. -/
theorem eq_zero_of_mem_totallyPositiveCone_of_neg_mem (hξ : ξ ∈ Λ.totallyPositiveCone)
    (hneg : -ξ ∈ Λ.totallyPositiveCone) : ξ = 0 := by
  by_contra hξ₀
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h₁ := isTotallyPositive_iff.mp (isTotallyPositive_of_mem_totallyPositiveCone hξ hξ₀) w
    (IsTotallyReal.isReal w)
  have h₂ := isTotallyPositive_iff.mp
    (isTotallyPositive_of_mem_totallyPositiveCone hneg (neg_ne_zero.mpr hξ₀)) w
    (IsTotallyReal.isReal w)
  rw [map_neg] at h₂
  linarith

/-- Over a totally real number field, `0` is the only additive unit of `P_Λ`. -/
instance instSubsingletonAddUnitsTotallyPositiveCone (Λ : Submodule ℤ K) :
    Subsingleton (AddUnits Λ.totallyPositiveCone) := by
  suffices h : ∀ u : AddUnits Λ.totallyPositiveCone, u = 0 from
    ⟨fun u v ↦ by rw [h u, h v]⟩
  intro u
  have hsum : ((u : Λ.totallyPositiveCone) : K) + ((↑(-u) : Λ.totallyPositiveCone) : K) = 0 := by
    rw [← AddSubmonoid.coe_add, AddUnits.add_neg, AddSubmonoid.coe_zero]
  have hneg : -((u : Λ.totallyPositiveCone) : K) ∈ Λ.totallyPositiveCone := by
    rw [neg_eq_of_add_eq_zero_right hsum]
    exact (↑(-u) : Λ.totallyPositiveCone).property
  exact AddUnits.ext (Subtype.ext (eq_zero_of_mem_totallyPositiveCone_of_neg_mem
    (u : Λ.totallyPositiveCone).property hneg))

/-! ### Finiteness of trace sublevel sets -/

/-- For a finitely generated `Λ`, only finitely many elements of `P_Λ` have trace at most `c`.
With the trace, which is additive and positive on `Λ_+` (`NumberField.IsTotallyPositive.trace_pos`),
this makes the trace a degree function with finite sublevel sets on `P_Λ`. -/
theorem finite_setOf_mem_totallyPositiveCone_trace_le (hΛ : Λ.FG) (c : ℝ) :
    {ξ | ξ ∈ Λ.totallyPositiveCone ∧ (Algebra.trace ℚ K ξ : ℝ) ≤ c}.Finite := by
  -- `Λ` lies in the finitely generated `𝓞 K`-submodule spanned by its generators, and on `P_Λ` the
  -- trace bounds the absolute value at every infinite place.
  obtain ⟨s, rfl⟩ := hΛ
  refine (FG.finite_setOf_forall_infinitePlace_le (M := span (𝓞 K) (s : Set K))
    (fg_span s.finite_toSet) fun _ ↦ c).subset ?_
  rintro ξ ⟨⟨hξΛ, hξ⟩, hc⟩
  refine ⟨span_le_restrictScalars ℤ (𝓞 K) _ hξΛ, fun w ↦ ?_⟩
  rcases hξ with rfl | hξ
  · simpa using hc
  · rw [← norm_embedding_eq]
    exact (hξ.norm_le_trace _).trans hc

end TotallyReal

/-! ### Formal series with exponents in the cone -/

section Series

/-- The inclusion `P_Λ → Λ`, as an additive monoid homomorphism: Mathlib's
`AddSubmonoid.inclusion` for `P_Λ ≤ Λ`, so `AddSubmonoid.coe_inclusion` and
`AddSubmonoid.inclusion_injective` apply to it. -/
abbrev totallyPositiveConeInclusion (Λ : Submodule ℤ K) : Λ.totallyPositiveCone →+ Λ :=
  AddSubmonoid.inclusion Λ.totallyPositiveCone_le_toAddSubmonoid

/-- The coercion lemma `AddSubmonoid.coe_inclusion`, stated through the `→+ Λ` ascription, where
`simp` cannot apply it directly. -/
@[simp]
theorem coe_totallyPositiveConeInclusion (ξ : Λ.totallyPositiveCone) :
    (Λ.totallyPositiveConeInclusion ξ : K) = ξ :=
  AddSubmonoid.coe_inclusion _ ξ

/-- The image of `P_Λ` in `Λ` consists of the elements of `Λ` lying in `P_Λ`. -/
@[simp]
theorem range_totallyPositiveConeInclusion :
    Set.range Λ.totallyPositiveConeInclusion = {ξ : Λ | (ξ : K) ∈ Λ.totallyPositiveCone} :=
  Set.ext fun ξ ↦ ⟨fun ⟨η, hη⟩ ↦ hη ▸ η.property, fun h ↦ ⟨⟨ξ, h⟩, rfl⟩⟩

/-- An element of `Λ` is in the image of `P_Λ` exactly when it lies in `P_Λ`. -/
theorem mem_range_totallyPositiveConeInclusion {ξ : Λ} :
    ξ ∈ Set.range Λ.totallyPositiveConeInclusion ↔ (ξ : K) ∈ Λ.totallyPositiveCone := by
  rw [range_totallyPositiveConeInclusion, Set.mem_ofPred_eq]

variable [NumberField K]

/-- The trace `Tr_{K/ℚ}`, as a real-valued additive map on `Λ`: the period map of Novikov series
with exponents in `Λ`. -/
noncomputable def realTrace (Λ : Submodule ℤ K) : Λ →+ ℝ :=
  (Rat.castHom ℝ).toAddMonoidHom.comp
    ((Algebra.trace ℚ K).toAddMonoidHom.comp Λ.subtype.toAddMonoidHom)

@[simp]
theorem realTrace_apply (ξ : Λ) : Λ.realTrace ξ = (Algebra.trace ℚ K ξ : ℝ) :=
  (rfl)

/-- The trace `Tr_{K/ℚ}`, as a real-valued additive map on `P_Λ`. For `K` totally real and `Λ`
finitely generated, its sublevel sets are finite
(`Submodule.finite_setOf_totallyPositiveConeTrace_le`). -/
noncomputable def totallyPositiveConeTrace (Λ : Submodule ℤ K) : Λ.totallyPositiveCone →+ ℝ :=
  Λ.realTrace.comp Λ.totallyPositiveConeInclusion

@[simp]
theorem totallyPositiveConeTrace_apply (ξ : Λ.totallyPositiveCone) :
    Λ.totallyPositiveConeTrace ξ = (Algebra.trace ℚ K ξ : ℝ) :=
  (rfl)

variable [IsTotallyReal K]

/-- For a finitely generated `Λ`, only finitely many elements of `P_Λ` have trace at most `c`;
this is `Submodule.finite_setOf_mem_totallyPositiveCone_trace_le` on the subtype `P_Λ`. -/
theorem finite_setOf_totallyPositiveConeTrace_le (hΛ : Λ.FG) (c : ℝ) :
    {ξ | Λ.totallyPositiveConeTrace ξ ≤ c}.Finite :=
  ((finite_setOf_mem_totallyPositiveCone_trace_le hΛ c).preimage
    Subtype.val_injective.injOn).subset fun ξ hξ ↦ by
    rw [Set.mem_ofPred_eq, totallyPositiveConeTrace_apply] at hξ
    exact ⟨ξ.property, hξ⟩

/-- For a finitely generated `Λ`, every element of `P_Λ` is a sum of two elements of `P_Λ` in only
finitely many ways. So the formal series `R⟦P_Λ⟧` of all functions `P_Λ → R` (Mathlib's
`TotalAddMonoidAlgebra`) form a ring under convolution, the ring of formal series in which the
`q`-expansions at a Hilbert cusp with character lattice `Λ` lie. Over a ring `R`, a series is a
unit exactly when its constant coefficient is (`TotalAddMonoidAlgebra.isUnit_iff_constantCoeff`),
and `R⟦P_Λ⟧` is local when `R` is (`TotalAddMonoidAlgebra.instIsLocalRing`). -/
noncomputable instance instHasAntidiagonalTotallyPositiveCone [Module.Finite ℤ Λ] :
    Finset.HasAntidiagonal Λ.totallyPositiveCone :=
  -- Both summands have trace at most the trace of their sum.
  Finset.antidiagonalOfFiniteSublevels Λ.totallyPositiveConeTrace
    (finite_setOf_totallyPositiveConeTrace_le (Module.Finite.iff_fg.mp ‹_›))

/-- For a finitely generated `Λ` and a domain `R`, the ring `R⟦P_Λ⟧` of formal series with
exponents in `P_Λ` is a domain. -/
instance instIsDomainTotalAddMonoidAlgebraTotallyPositiveCone {R : Type*} [Ring R] [IsDomain R]
    [DecidableEq K] [Module.Finite ℤ Λ] :
    IsDomain (TotalAddMonoidAlgebra R Λ.totallyPositiveCone) :=
  -- `R⟦P_Λ⟧` is isomorphic to a ring of Novikov series for the trace, and `R[P_Λ]` has no zero
  -- divisors because `P_Λ` lies in the `ℚ`-vector space `K` and so has unique sums.
  have : UniqueSums Λ.totallyPositiveCone := UniqueSums.of_injective_addHom
    Λ.totallyPositiveCone.subtype.toAddHom Subtype.val_injective inferInstance
  TotalAddMonoidAlgebra.isDomain_of_finite_setOf_le
    (finite_setOf_totallyPositiveConeTrace_le (Module.Finite.iff_fg.mp ‹_›))

variable (R : Type*) [CommSemiring R] [DecidableEq K] (Λ) [Module.Finite ℤ Λ] in
/-- For a finitely generated `Λ`, extension by zero identifies the formal series `R⟦P_Λ⟧` with the
Novikov series in `TauCeti.NovikovSeries R Λ Tr` (for the period map `Tr = Submodule.realTrace Λ`)
that are supported in `P_Λ`, as `R`-algebras. -/
noncomputable def totallyPositiveConeSeriesEquiv :
    TotalAddMonoidAlgebra R Λ.totallyPositiveCone ≃ₐ[R]
      TauCeti.NovikovSeries.supportedSubalgebra R R Λ.realTrace
        (AddMonoidHom.mrange Λ.totallyPositiveConeInclusion) :=
  TotalAddMonoidAlgebra.toSupportedNovikovSeries R _
    (AddSubmonoid.inclusion_injective Λ.totallyPositiveCone_le_toAddSubmonoid)
    fun c ↦ (finite_setOf_totallyPositiveConeTrace_le (Module.Finite.iff_fg.mp ‹_›) c).subset
      fun ξ hξ ↦ by
        rw [Set.mem_ofPred_eq, realTrace_apply, coe_totallyPositiveConeInclusion] at hξ
        rwa [Set.mem_ofPred_eq, totallyPositiveConeTrace_apply]

section SeriesEquiv

variable {R : Type*} [CommSemiring R] [DecidableEq K] [Module.Finite ℤ Λ]

/-- The extension by zero of `x ∈ R⟦P_Λ⟧` has the coefficients of `x` on `P_Λ`. -/
@[simp]
theorem coeff_totallyPositiveConeSeriesEquiv (x : TotalAddMonoidAlgebra R Λ.totallyPositiveCone)
    (ξ : Λ.totallyPositiveCone) :
    (Λ.totallyPositiveConeSeriesEquiv R x : TauCeti.NovikovSeries R Λ Λ.realTrace).coeff
      (Λ.totallyPositiveConeInclusion ξ) = x.coeff ξ :=
  TotalAddMonoidAlgebra.coeff_toSupportedNovikovSeries _ _ x ξ

/-- The inverse of extension by zero restricts a supported Novikov series to `P_Λ`. -/
@[simp]
theorem coeff_totallyPositiveConeSeriesEquiv_symm
    (a : TauCeti.NovikovSeries.supportedSubalgebra R R Λ.realTrace
      (AddMonoidHom.mrange Λ.totallyPositiveConeInclusion)) (ξ : Λ.totallyPositiveCone) :
    ((Λ.totallyPositiveConeSeriesEquiv R).symm a).coeff ξ =
      (a : TauCeti.NovikovSeries R Λ Λ.realTrace).coeff (Λ.totallyPositiveConeInclusion ξ) :=
  TotalAddMonoidAlgebra.coeff_toSupportedNovikovSeries_symm _ _ a ξ

/-- Extension by zero sends the monomial `r q^ξ` of `R⟦P_Λ⟧` to the monomial `r q^ξ` on `Λ`. -/
@[simp]
theorem totallyPositiveConeSeriesEquiv_single (ξ : Λ.totallyPositiveCone) (r : R) :
    (Λ.totallyPositiveConeSeriesEquiv R (TotalAddMonoidAlgebra.single ξ r) :
      TauCeti.NovikovSeries R Λ Λ.realTrace) =
      TauCeti.NovikovSeries.single (Λ.totallyPositiveConeInclusion ξ) r :=
  TotalAddMonoidAlgebra.toSupportedNovikovSeries_single _ _ ξ r

/-- The extension by zero of `x ∈ R⟦P_Λ⟧` vanishes outside `P_Λ`. -/
theorem coeff_totallyPositiveConeSeriesEquiv_of_notMem
    (x : TotalAddMonoidAlgebra R Λ.totallyPositiveCone) {ξ : Λ}
    (hξ : (ξ : K) ∉ Λ.totallyPositiveCone) :
    (Λ.totallyPositiveConeSeriesEquiv R x : TauCeti.NovikovSeries R Λ Λ.realTrace).coeff ξ = 0 :=
  TotalAddMonoidAlgebra.coeff_toSupportedNovikovSeries_of_notMem_range _ _ x
    (mt mem_range_totallyPositiveConeInclusion.1 hξ)

end SeriesEquiv

end Series

/-! ### Multiplication by elements of `K` -/

/-- Multiplication by a totally positive `x` with `x Λ ⊆ Λ` maps `P_Λ` into itself. -/
theorem mul_mem_totallyPositiveCone (hx : IsTotallyPositive x) (hxΛ : ∀ η ∈ Λ, x * η ∈ Λ)
    (hξ : ξ ∈ Λ.totallyPositiveCone) : x * ξ ∈ Λ.totallyPositiveCone := by
  refine ⟨hxΛ ξ hξ.1, ?_⟩
  rcases hξ.2 with rfl | hξ
  · exact Or.inl (mul_zero x)
  · exact Or.inr (hx.mul hξ)

/-- Multiplication by a nonzero `x` that is not totally positive moves every totally positive
element out of every cone: `x ξ` is negative at a real place where `x` is negative. -/
theorem mul_notMem_totallyPositiveCone (Λ : Submodule ℤ K) (hx₀ : x ≠ 0)
    (hx : ¬IsTotallyPositive x) (hξ : IsTotallyPositive ξ) : x * ξ ∉ Λ.totallyPositiveCone := by
  rintro ⟨-, h⟩
  obtain ⟨w, hw, hneg⟩ := (not_isTotallyPositive_iff_exists_lt_zero hx₀).mp hx
  have hxξ : embedding_of_isReal hw (x * ξ) < 0 := by
    rw [map_mul]
    exact mul_neg_of_neg_of_pos hneg (isTotallyPositive_iff.mp hξ w hw)
  rcases h with h | h
  · rw [h, map_zero] at hxξ
    exact hxξ.false
  · exact (isTotallyPositive_iff.mp h w hw).not_gt hxξ

/-- Let `Λ` contain a totally positive element. A nonzero `x` with `x Λ ⊆ Λ` maps `P_Λ` into
itself exactly when `x` is totally positive. Each hypothesis is needed: `x = 0` maps `P_Λ` to
`{0}`; for `Λ = 0` multiplication by `-1` preserves `P_Λ = {0}`; and multiplication by the totally
positive `1/2` does not preserve `P_ℤ = ℕ`. -/
theorem forall_mul_mem_totallyPositiveCone_iff (hx₀ : x ≠ 0)
    (hxΛ : ∀ η ∈ Λ, x * η ∈ Λ) (hΛ : ∃ η ∈ Λ, IsTotallyPositive η) :
    (∀ ξ ∈ Λ.totallyPositiveCone, x * ξ ∈ Λ.totallyPositiveCone) ↔ IsTotallyPositive x := by
  refine ⟨fun h ↦ ?_, fun hx ξ hξ ↦ mul_mem_totallyPositiveCone hx hxΛ hξ⟩
  obtain ⟨η, hηΛ, hη⟩ := hΛ
  by_contra hx
  exact mul_notMem_totallyPositiveCone Λ hx₀ hx hη
    (h η (mem_totallyPositiveCone_of_isTotallyPositive hηΛ hη))

/-- The totally positive multiplier units of `Λ` (the totally positive `u ∈ Kˣ` with `u Λ = Λ`) act
on `P_Λ` by additive automorphisms, through multiplication in `K`. -/
instance instDistribMulActionMultiplierUnits (Λ : Submodule ℤ K) :
    DistribMulAction Λ.multiplierUnits Λ.totallyPositiveCone where
  smul u ξ := ⟨((u : Kˣ) : K) * ξ,
    mul_mem_totallyPositiveCone (mem_multiplierUnits.mp u.property).1
      (fun η hη ↦ ((mem_multiplierUnits.mp u.property).2 η).mp hη) ξ.property⟩
  one_smul ξ := Subtype.ext (one_mul (ξ : K))
  mul_smul u v ξ := Subtype.ext (mul_assoc ((u : Kˣ) : K) ((v : Kˣ) : K) ξ)
  smul_zero u := Subtype.ext (mul_zero ((u : Kˣ) : K))
  smul_add u ξ η := Subtype.ext (mul_add ((u : Kˣ) : K) ξ η)

@[simp]
theorem coe_multiplierUnits_smul (u : Λ.multiplierUnits) (ξ : Λ.totallyPositiveCone) :
    ((u • ξ : Λ.totallyPositiveCone) : K) = ((u : Kˣ) : K) * ξ :=
  rfl

/-! ### Fractional ideals: infinite generation -/

variable [NumberField K] [IsTotallyReal K]

/-- An element of `Λ_+` whose trace is least among the elements of `Λ_+` is irreducible in `P_Λ`:
in a decomposition into two nonzero elements of `P_Λ`, each summand would have smaller trace. -/
theorem addIrreducible_of_forall_trace_le {ξ : Λ.totallyPositiveCone}
    (hξ : IsTotallyPositive (ξ : K))
    (hmin : ∀ η ∈ Λ, IsTotallyPositive η → Algebra.trace ℚ K ξ ≤ Algebra.trace ℚ K η) :
    AddIrreducible ξ := by
  refine ⟨fun h ↦ hξ.ne_zero ?_, fun a b hab ↦ ?_⟩
  · rw [isAddUnit_iff_eq_zero.mp h, AddSubmonoid.coe_zero]
  simp only [isAddUnit_iff_eq_zero]
  by_contra! h
  have ha := isTotallyPositive_of_mem_totallyPositiveCone a.property
    (mt ZeroMemClass.coe_eq_zero.mp h.1)
  have hb := isTotallyPositive_of_mem_totallyPositiveCone b.property
    (mt ZeroMemClass.coe_eq_zero.mp h.2)
  have hsum := congrArg (fun η : Λ.totallyPositiveCone ↦ Algebra.trace ℚ K η) hab
  simp only [AddSubmonoid.coe_add, map_add] at hsum
  linarith [hmin a a.property.1 ha, hb.trace_pos]

/-- The case of `not_isAddFG_totallyPositiveCone_of_not_isOfFinOrder` for finitely generated `Λ`:
an element `ξ₀` of `Λ_+` of least trace and its translates `v^n ξ₀` are infinitely many irreducible
elements of `P_Λ`. -/
private theorem not_isAddFG_totallyPositiveCone_of_fg (hΛ : Λ.FG)
    (hpos : ∃ ξ ∈ Λ, IsTotallyPositive ξ) {v : Kˣ} (hv : v ∈ Λ.multiplierUnits)
    (hv' : ¬IsOfFinOrder v) : ¬IsAddFG Λ.totallyPositiveCone := by
  intro hfg
  obtain ⟨ξ₁, hξ₁Λ, hξ₁⟩ := hpos
  -- An element of `Λ_+` of least trace, among the finitely many of trace at most `Tr ξ₁`.
  obtain ⟨ξ₀, ⟨⟨hξ₀Λ, hξ₀⟩, -⟩, hmin⟩ := Set.exists_min_image
    {ξ | (ξ ∈ Λ ∧ IsTotallyPositive ξ) ∧ (Algebra.trace ℚ K ξ : ℝ) ≤ Algebra.trace ℚ K ξ₁}
    (Algebra.trace ℚ K)
    ((finite_setOf_mem_totallyPositiveCone_trace_le hΛ _).subset fun ξ hξ ↦
      ⟨mem_totallyPositiveCone_of_isTotallyPositive hξ.1.1 hξ.1.2, hξ.2⟩)
    ⟨ξ₁, ⟨hξ₁Λ, hξ₁⟩, le_rfl⟩
  have hmin' (η : K) (hηΛ : η ∈ Λ) (hη : IsTotallyPositive η) :
      Algebra.trace ℚ K ξ₀ ≤ Algebra.trace ℚ K η := by
    rcases le_total (Algebra.trace ℚ K η : ℝ) (Algebra.trace ℚ K ξ₁) with h | h
    · exact hmin η ⟨⟨hηΛ, hη⟩, h⟩
    · exact (hmin ξ₁ ⟨⟨hξ₁Λ, hξ₁⟩, le_rfl⟩).trans (by exact_mod_cast h)
  set p : Λ.totallyPositiveCone := ⟨ξ₀, mem_totallyPositiveCone_of_isTotallyPositive hξ₀Λ hξ₀⟩
  have hp : AddIrreducible p := addIrreducible_of_forall_trace_le hξ₀ hmin'
  -- The translates `v^n ξ₀` are irreducible and pairwise distinct.
  set u : Λ.multiplierUnits := ⟨v, hv⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ u ^ n • p) (fun m n hmn ↦ ?_)
    (fun n ↦ hp.map (DistribMulAction.toAddEquiv Λ.totallyPositiveCone (u ^ n)))
    finite_addIrreducible
  have h := congrArg (fun η : Λ.totallyPositiveCone ↦ (η : K)) hmn
  simp only [coe_multiplierUnits_smul, SubgroupClass.coe_pow, u] at h
  exact injective_pow_iff_not_isOfFinOrder.mpr hv' (Units.ext (mul_right_cancel₀ hξ₀.ne_zero h))

/-- Let `Λ_+` be nonempty, and let `v` be a totally positive multiplier unit of `Λ` of infinite
order. Then `P_Λ` is not finitely generated. If it were, generated by a finite set `S`, the
sublattice `Λ'` spanned by `S` would be finitely generated with `P_Λ' = P_Λ` and `v Λ' = Λ'`;
an element `ξ₀` of `Λ'_+` of least trace and its translates `v^n ξ₀` would be infinitely many
irreducible elements, whereas a finitely generated monoid without nontrivial additive units has
only finitely many. -/
theorem not_isAddFG_totallyPositiveCone_of_not_isOfFinOrder
    (hpos : ∃ ξ ∈ Λ, IsTotallyPositive ξ) {v : Kˣ} (hv : v ∈ Λ.multiplierUnits)
    (hv' : ¬IsOfFinOrder v) : ¬IsAddFG Λ.totallyPositiveCone := by
  intro hfg
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hfg
  have hSΛ (s : K) (hs : s ∈ (S : Set K)) : s ∈ Λ.totallyPositiveCone :=
    hS ▸ AddSubmonoid.subset_closure hs
  -- The sublattice spanned by the generators has the same cone.
  set Λ' := span ℤ (S : Set K)
  have hcone : Λ'.totallyPositiveCone = Λ.totallyPositiveCone :=
    le_antisymm (totallyPositiveCone_mono (span_le.mpr fun s hs ↦ (hSΛ s hs).1))
      (hS ▸ AddSubmonoid.closure_le.mpr fun s hs ↦ ⟨subset_span hs, (hSΛ s hs).2⟩)
  -- Every multiplier unit of `Λ` maps `Λ'` into itself, since it permutes `P_Λ = P_Λ'`.
  have hmul (u : Λ.multiplierUnits) (m : K) (hm : m ∈ Λ') : ((u : Kˣ) : K) * m ∈ Λ' :=
    (span_le (p := Λ'.comap (LinearMap.mulLeft ℤ ((u : Kˣ) : K)))).mpr (fun s hs ↦ by
      have h : ((u : Kˣ) : K) * s ∈ Λ'.totallyPositiveCone := by
        rw [hcone]
        exact (u • (⟨s, hSΛ s hs⟩ : Λ.totallyPositiveCone)).property
      exact h.1) hm
  have hv'' : v ∈ Λ'.multiplierUnits := by
    refine mem_multiplierUnits.mpr ⟨(mem_multiplierUnits.mp hv).1, fun m ↦ ⟨hmul ⟨v, hv⟩ m,
      fun hm ↦ ?_⟩⟩
    simpa [← mul_assoc] using hmul ⟨v, hv⟩⁻¹ _ hm
  obtain ⟨ξ₁, hξ₁Λ, hξ₁⟩ := hpos
  have hξ₁' : ξ₁ ∈ Λ'.totallyPositiveCone :=
    hcone ▸ mem_totallyPositiveCone_of_isTotallyPositive hξ₁Λ hξ₁
  exact not_isAddFG_totallyPositiveCone_of_fg (fg_span S.finite_toSet) ⟨ξ₁, hξ₁'.1, hξ₁⟩ hv'' hv'
    (hcone ▸ hfg)

/-- **The totally positive cone of a fractional ideal is not finitely generated.** Let `K` be a
totally real field of degree greater than `1`, and let `I` be a nonzero `𝓞 K`-submodule of `K`,
such as a nonzero fractional ideal. Then `P_I` is not finitely generated as an additive monoid.
For `K = ℚ` it can be: `P_{aℤ} = aℕ` for `a > 0`. -/
theorem not_isAddFG_totallyPositiveCone (hK : 1 < Fintype.card (InfinitePlace K))
    {I : Submodule (𝓞 K) K} (hI : I ≠ ⊥) :
    ¬IsAddFG (I.restrictScalars ℤ).totallyPositiveCone := by
  obtain ⟨n, hn, hnI⟩ := exists_pos_natCast_mem_of_ne_bot hI
  have hpos : ∃ ξ ∈ I.restrictScalars ℤ, IsTotallyPositive ξ :=
    ⟨n, hnI, by exact_mod_cast isTotallyPositive_intCast (K := K) (Int.natCast_pos.mpr hn)⟩
  -- A totally positive unit which is large at one place has infinite order.
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  obtain ⟨u, hu, hu₀, -⟩ := NumberField.Units.exists_mem_one_lt_and_forall_ne_lt_one
    (totallyPositiveIntegerUnits (K := K)).index_ne_zero_of_finite hK w₀
  refine not_isAddFG_totallyPositiveCone_of_not_isOfFinOrder hpos
    (units_map_mem_multiplierUnits_restrictScalars I hu) fun hfin ↦ ?_
  obtain ⟨k, hk, huk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have h := congrArg (fun y : Kˣ ↦ w₀ (y : K)) huk
  simp only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one, Units.coe_map,
    MonoidHom.coe_ofClass] at h
  exact (one_lt_pow₀ hu₀ hk.ne').ne' h

end Submodule
