/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.Algebra.Order.Group.Finset

/-!
# Minimum-zero representatives modulo the diagonal

Let `G` be a linearly ordered additive commutative group and `ι` a type. The **diagonal
quotient** `TauCeti.DiagonalQuotient ι G` is the quotient of `ι → G` by the constant functions.
An additive homomorphism `G →+ H` applied coordinatewise induces
`TauCeti.DiagonalQuotient.map : DiagonalQuotient ι G →+ DiagonalQuotient ι H`; these two need no
order on `G`.

When `ι` is finite and nonempty, every class `χ` contains exactly one function that is nonnegative
and vanishes at some point, its **minimum-zero representative**
`TauCeti.DiagonalQuotient.minZeroRep χ`. For a representative `v` of `χ` it is
`v - (m, …, m)` with `m = min_i v i` (`TauCeti.DiagonalQuotient.minZeroRep_mk`), and it is
characterized by `TauCeti.DiagonalQuotient.minZeroRep_eq_iff`. The representatives of a sum and of
opposite classes are computed by `TauCeti.DiagonalQuotient.minZeroRep_add_minZeroRep` and
`TauCeti.DiagonalQuotient.minZeroRep_add_minZeroRep_neg`.

For `G = ℤ` the diagonal quotient is the character lattice `L = ℤ^ι / ℤ·(1, …, 1)` of the torus
`{t ∈ 𝔾_m^ι | ∏ tᵢ = 1}`, and for an additive subgroup of `ℚ` such as `ℤ[1/p]` it is the group
`L[1/p]` of rational weights. For `G = ℤ/n` it is the character group `(ℤ/n)^ι / ℤ/n·(1, …, 1)`
of the `n`-th root stage of a polystable block. The minimum-zero representative of a weight is
the exponent vector of the normalized monomial of that weight on the block `∏ᵢ Xᵢ = ϖ` of a
polystable chart, the monomial whose exponents have minimum zero.

## References

* B. Zavyalov, *Mod-p Poincaré Duality in p-adic Analytic Geometry*,
  [arXiv:2111.01830v3](https://arxiv.org/abs/2111.01830v3), Remark 4.2.14 (the normalized
  representatives of rational weights).
-/

public section

namespace TauCeti

/-- The **diagonal quotient** of `ι → G`: the quotient by the subgroup of constant functions. -/
abbrev DiagonalQuotient (ι G : Type*) [AddCommGroup G] : Type _ :=
  (ι → G) ⧸ (Pi.constAddMonoidHom ι G).range

namespace DiagonalQuotient

variable {ι G : Type*} [AddCommGroup G]

/-- Two functions have the same class modulo the diagonal exactly when their difference is
constant. -/
theorem mk_eq_mk_iff {v w : ι → G} :
    (v : DiagonalQuotient ι G) = w ↔ ∃ c : G, w - v = Function.const ι c := by
  rw [QuotientAddGroup.eq, AddMonoidHom.mem_range, neg_add_eq_sub]
  exact exists_congr fun c ↦ eq_comm

/-- Adding a constant function does not change the class modulo the diagonal. -/
theorem mk_add_const (v : ι → G) (c : G) :
    ((v + Function.const ι c : ι → G) : DiagonalQuotient ι G) = v :=
  mk_eq_mk_iff.2 ⟨-c, by rw [sub_add_cancel_left, Function.const_neg]⟩

/-- The map of diagonal quotients induced by an additive homomorphism of the coefficients,
applied to every coordinate. -/
def map {H : Type*} [AddCommGroup H] (f : G →+ H) :
    DiagonalQuotient ι G →+ DiagonalQuotient ι H :=
  QuotientAddGroup.map _ _ (f.compLeft ι) <| by
    rintro _ ⟨c, rfl⟩
    exact ⟨f c, rfl⟩

/-- The induced map sends the class of `v` to the class of `f ∘ v`. -/
@[simp]
theorem map_mk {H : Type*} [AddCommGroup H] (f : G →+ H) (v : ι → G) :
    map f (v : DiagonalQuotient ι G) = ((fun i ↦ f (v i) : ι → H) : DiagonalQuotient ι H) :=
  (rfl)

variable [Fintype ι] [Nonempty ι] [LinearOrder G] [IsOrderedAddMonoid G]

/-- `v - (m, …, m)` with `m` the minimum of `v`. -/
private def subInf (v : ι → G) : ι → G :=
  v - Function.const ι (Finset.univ.inf' Finset.univ_nonempty v)

private theorem subInf_add_const (v : ι → G) (c : G) :
    subInf (v + Function.const ι c) = subInf v := by
  have h : Finset.univ.inf' Finset.univ_nonempty (v + Function.const ι c) =
      Finset.univ.inf' Finset.univ_nonempty v + c :=
    (Finset.inf'_add _ v c _).symm
  ext i
  simp [subInf, h]

/-- The **minimum-zero representative** of a class modulo the diagonal: its unique
representative that is nonnegative and vanishes at some point
(`TauCeti.DiagonalQuotient.minZeroRep_eq_iff`). -/
def minZeroRep (χ : DiagonalQuotient ι G) : ι → G :=
  Quotient.liftOn' χ subInf fun v w h ↦ by
    obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 (Quotient.sound' h : (v : DiagonalQuotient ι G) = w)
    rw [sub_eq_iff_eq_add'] at hc
    rw [hc, subInf_add_const]

/-- The minimum-zero representative of the class of `v` is `v` minus its minimum. -/
theorem minZeroRep_mk (v : ι → G) :
    minZeroRep (v : DiagonalQuotient ι G) =
      v - Function.const ι (Finset.univ.inf' Finset.univ_nonempty v) :=
  (rfl)

/-- The minimum-zero representative represents its class. -/
@[simp]
theorem mk_minZeroRep (χ : DiagonalQuotient ι G) : (minZeroRep χ : DiagonalQuotient ι G) = χ := by
  induction χ using QuotientAddGroup.induction_on with | H v => ?_
  exact mk_eq_mk_iff.2 ⟨_, by rw [minZeroRep_mk, sub_sub_cancel]⟩

/-- The minimum-zero representative is nonnegative. -/
theorem minZeroRep_nonneg (χ : DiagonalQuotient ι G) : 0 ≤ minZeroRep χ := by
  induction χ using QuotientAddGroup.induction_on with | H v => ?_
  intro i
  rw [minZeroRep_mk, Pi.zero_apply, Pi.sub_apply, Function.const_apply, sub_nonneg]
  exact Finset.inf'_le v (Finset.mem_univ i)

/-- The minimum-zero representative vanishes at some point. -/
theorem exists_minZeroRep_eq_zero (χ : DiagonalQuotient ι G) : ∃ i, minZeroRep χ i = 0 := by
  induction χ using QuotientAddGroup.induction_on with | H v => ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  exact ⟨i, by simp [minZeroRep_mk, hi]⟩

/-- A function that is nonnegative and vanishes at some point is the minimum-zero
representative of its class. -/
theorem minZeroRep_mk_of_nonneg {v : ι → G} (hv : 0 ≤ v) (h : ∃ i, v i = 0) :
    minZeroRep (v : DiagonalQuotient ι G) = v := by
  obtain ⟨i, hi⟩ := h
  have hinf : Finset.univ.inf' Finset.univ_nonempty v = 0 :=
    le_antisymm (hi ▸ Finset.inf'_le v (Finset.mem_univ i))
      (Finset.le_inf' _ _ fun j _ ↦ hv j)
  rw [minZeroRep_mk, hinf, Function.const_zero, sub_zero]

/-- **Uniqueness of minimum-zero representatives.** The minimum-zero representative of `χ` is the
only representative of `χ` that is nonnegative and vanishes at some point. -/
theorem minZeroRep_eq_iff {χ : DiagonalQuotient ι G} {v : ι → G} :
    minZeroRep χ = v ↔ (v : DiagonalQuotient ι G) = χ ∧ 0 ≤ v ∧ ∃ i, v i = 0 := by
  refine ⟨?_, fun ⟨hχ, hv, h⟩ ↦ hχ ▸ minZeroRep_mk_of_nonneg hv h⟩
  rintro rfl
  exact ⟨mk_minZeroRep χ, minZeroRep_nonneg χ, exists_minZeroRep_eq_zero χ⟩

/-- Classes modulo the diagonal are determined by their minimum-zero representatives. -/
theorem minZeroRep_injective : Function.Injective (minZeroRep (ι := ι) (G := G)) :=
  Function.LeftInverse.injective mk_minZeroRep

/-- The minimum-zero representative of the trivial class is zero. -/
@[simp]
theorem minZeroRep_zero : minZeroRep (0 : DiagonalQuotient ι G) = 0 :=
  minZeroRep_eq_iff.2 ⟨QuotientAddGroup.mk_zero _, le_rfl, ⟨Classical.arbitrary ι, rfl⟩⟩

/-- **Normalizing a sum.** The sum of the minimum-zero representatives of `χ` and `ψ` is the
minimum-zero representative of `χ + ψ` plus the constant function at its minimum. -/
theorem minZeroRep_add_minZeroRep (χ ψ : DiagonalQuotient ι G) :
    minZeroRep χ + minZeroRep ψ = minZeroRep (χ + ψ) +
      Function.const ι (Finset.univ.inf' Finset.univ_nonempty (minZeroRep χ + minZeroRep ψ)) := by
  have h := minZeroRep_mk (minZeroRep χ + minZeroRep ψ)
  rw [QuotientAddGroup.mk_add, mk_minZeroRep, mk_minZeroRep] at h
  rw [h, sub_add_cancel]

/-- **Normalizing opposite classes.** The minimum-zero representatives of `χ` and `-χ` add up to
the constant function at the maximum of the minimum-zero representative of `χ`. -/
theorem minZeroRep_add_minZeroRep_neg (χ : DiagonalQuotient ι G) :
    minZeroRep χ + minZeroRep (-χ) =
      Function.const ι (Finset.univ.sup' Finset.univ_nonempty (minZeroRep χ)) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (minZeroRep χ)
  have hneg : minZeroRep (-χ) = Function.const ι M - minZeroRep χ := by
    refine minZeroRep_eq_iff.2 ⟨?_, fun i ↦ ?_, ?_⟩
    · rw [sub_eq_neg_add, mk_add_const, QuotientAddGroup.mk_neg, mk_minZeroRep]
    · exact sub_nonneg.2 (Finset.le_sup' (minZeroRep χ) (Finset.mem_univ i))
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (minZeroRep χ)
      exact ⟨i, by simp [M, hi]⟩
  rw [hneg, add_sub_cancel]

end DiagonalQuotient

end TauCeti
