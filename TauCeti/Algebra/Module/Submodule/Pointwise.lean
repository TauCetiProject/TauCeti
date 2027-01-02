/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.Order.Group.Action
import TauCeti.Algebra.Group.Submonoid.MulAction
import TauCeti.Algebra.Module.Submodule.Map
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.Action.Pointwise.Set
import TauCeti.GroupTheory.Index.Exact

/-!
# Pointwise scalar actions on submodules

This file collects lemmas about Mathlib's pointwise scalar action on `Submodule`s.

* `Submodule.map_lsmul_eq_smul` identifies the image under scalar multiplication with the
  pointwise scalar multiple, and `Submodule.iSup_range_lsmul_eq_span_smul_top` identifies the sum
  of the ranges of the multiplications by the `x i`, `i ∈ s`, with `(x i : i ∈ s) M`.
* **Group and group-with-zero actions:** Membership in a pointwise translate under a group action
  is tested by the inverse action (`Submodule.mem_pointwise_smul_iff_inv_smul_mem`, and its
  multiplication form `Submodule.mem_units_smul_iff_inv_mul_mem` for units of a semiring).
  Translation by a nonzero element of a group with zero preserves and reflects membership
  (`Submodule.smul_mem_pointwise_smul_iff₀`). A group acts on submodules by order automorphisms, so
  an element stabilizes a submodule exactly when it and its inverse both carry the submodule into
  itself (`Submodule.mem_stabilizer_iff_smul_le`, `Submodule.mem_stabilizer_units_iff`), and
  pulling back along a `K`-linear map commutes with homotheties by units of `K`
  (`Submodule.comap_restrictScalars_units_smul`).
* **Commuting actions and ideals:** Pointwise actions of commuting monoids on submodules commute
  (`Submodule.pointwiseSMulCommClass`), and commute with multiplication by an ideal
  (`Submodule.ideal_smul_pointwise_smul`). For a subalgebra `C`, two translates `s C` and `t C` by
  ambient units agree exactly when `s⁻¹ t` is a unit of `C`
  (`Subalgebra.smul_toSubmodule_eq_smul_toSubmodule_iff`).
* **Finiteness:** When `I` has finite quotient `M ⧸ I`, finiteness of `a • (I ⊓ D)` implies
  finiteness of `a • D` (`Submodule.finite_pointwise_smul_of_finite_quotient`). In a scalar tower,
  an `M`-regular scalar fixes every finite submodule `N`, `a • N = N`
  (`Submodule.smul_eq_self_of_finite`).
* **Power filtrations and divisibility:** For a scalar `r` in a tower over `R`, the family
  `rⁿ • M₀` is antitone in `n` (`Submodule.pow_smul_antitone`), and for a unit `a` coming from
  `c : R`, the integer-power translates `aⁿ • N` shrink as `n` grows
  (`Submodule.zpow_smul_le_zpow_smul`). Over any subsemiring `S` of a semiring `A`, ambient-scalar
  bridges (`Submodule.pow_smul_mem_pow_smul`, `Submodule.pow_add_smul_mem`,
  `Submodule.smul_mem_pow_smul`) let a consumer speak `A` without coercion plumbing. Divisibility
  gives `b • ⊤ ≤ a • ⊤` (`Submodule.smul_top_le_smul_top_of_dvd`) and `(a) P ≤ (b) P`
  (`Submodule.ideal_span_singleton_smul_le_of_dvd`).
* **Ideals, quotients, negation, and scalar products:** If `N ≤ P ⊔ I • N`, then
  `N ≤ P ⊔ Iⁿ • N` (`Submodule.le_sup_pow_smul`, and in particular
  `Submodule.sup_pow_smul_top_eq_top`). A scalar `r` acts surjectively on `M ⧸ S` if and only if
  `S ⊔ r • ⊤ = ⊤` (`Submodule.surjective_smul_quotient_iff_sup_smul_top_eq_top`). Over a ring of
  scalars, `(-a) • N = a • N` (`Submodule.neg_smul_eq_smul`). Principal ideals are recovered as
  `e • ⊤` (in a commutative semiring, `Submodule.smul_top_eq_span_singleton`) or
  `MulOpposite.op e • ⊤` (in any semiring, `Ideal.span_singleton_eq_op_smul_top`). Scalar products
  `f * r = r` and `r * e = 0` control membership in `f • ⊤` and annihilation of `e • N`
  (`TauCeti.smul_mem_smul_top_of_mul_eq_self`, `TauCeti.smul_eq_zero_of_mul_eq_zero_of_mem_smul`).

## Main results

* `Submodule.mem_pointwise_smul_iff_inv_smul_mem`: membership in `g • N` is equivalent to
  membership of `g⁻¹ • x` in `N`.
* `Submodule.mem_units_smul_iff_inv_mul_mem`: membership in the translate `u • N` of an
  `R`-submodule of a semiring `A` by a unit `u : Aˣ` is membership of `u⁻¹ * x` in `N`.
* `Submodule.smul_mem_pointwise_smul_iff₀`: for `a ≠ 0` in a group with zero,
  `a • x ∈ a • S ↔ x ∈ S`.
* `Submodule.comap_restrictScalars_units_smul`: pulling back along a `K`-linear map commutes with
  the homothety by `t ∈ Kˣ`.
* `Submodule.finite_pointwise_smul_of_finite_quotient`: if `M ⧸ I` and `a • (I ⊓ D)` are finite,
  then `a • D` is finite.
* `Submodule.smul_eq_self_of_finite`: an `M`-regular scalar in a tower fixes any finite submodule
  `N`, `a • N = N`.
* `Submodule.mem_stabilizer_iff_smul_le`, `Submodule.mem_stabilizer_units_iff`: a group element
  (or semiring unit) stabilizes a submodule exactly when it and its inverse both carry the
  submodule into itself.
* `Submodule.pointwise_smul_le_pointwise_smul_iff`,
  `Submodule.pointwise_smul_lt_pointwise_smul_iff`: a group acts on submodules by order
  automorphisms.
* `Submodule.pointwise_smul_le_iff`, `Submodule.le_pointwise_smul_iff`,
  `Submodule.pointwise_smul_lt_iff`, `Submodule.lt_pointwise_smul_iff`: translating by a group
  element moves across an inclusion as translation by its inverse.
* `Submodule.pointwiseSMulCommClass`: pointwise actions of commuting monoids on submodules
  commute.
* `Submodule.ideal_smul_pointwise_smul`: multiplying by an ideal commutes with a linear
  translation.
* `Submodule.mem_zpow_smul_iff_zpow_neg_smul_mem`: `x ∈ aⁿ N` exactly when `a⁻ⁿ x ∈ N`, for a unit
  `a` of a division semiring.
* `Submodule.units_smul_eq_smul_of_val_eq`: a unit of an `R`-algebra coming from `c : R`
  translates submodules as `c` does.
* `Submodule.zpow_smul_le_zpow_smul`: translates of a submodule by powers of such a unit shrink
  as the exponent grows.
* `Submodule.zpow_smul_mem_of_le`: if `a ^ m • x ∈ N` for such a unit `a`, then `a ^ n • x ∈ N` for
  `m ≤ n`.
* `Submodule.mem_zpow_smul_of_zpow_smul_mem`: if such a unit `a` comes from `c : R` and
  `c ^ m • x ∈ N`, then `x ∈ aⁿ N` for `n ≤ -m`.
* `Subalgebra.smul_toSubmodule_eq_smul_toSubmodule_iff`: translates `s C` and `t C` by ambient
  units agree exactly when `s⁻¹ t` is a unit of `C`.
* `Submodule.pow_smul_mem_pow_smul`: the ambient-scalar bridge — an element of `M₀` scaled by
  `sⁿ : A` lands in `⟨s, _⟩ⁿ • M₀`, so a consumer speaking `A` needs no coercion plumbing.
* `Submodule.pow_smul_antitone`: the family `rⁿ • M₀` is antitone in `n` for any scalar `r` in a
  tower.
* `Submodule.pow_add_smul_mem`, `Submodule.smul_mem_pow_smul`: absorption and scaling into
  `sⁿ • M₀` for a subsemiring `S` of a semiring `A`.
* `Submodule.smul_top_le_smul_top_of_dvd`: `b • ⊤ ≤ a • ⊤` when `a ∣ b`.
* `Submodule.ideal_span_singleton_smul_le_of_dvd`: `(a) P ≤ (b) P` when `b ∣ a`, for the principal
  left ideals of a semiring acting on any submodule `P`.
* `Submodule.le_sup_pow_smul`, `Submodule.sup_pow_smul_top_eq_top`: `N ≤ P ⊔ I • N` implies
  `N ≤ P ⊔ Iⁿ • N`, and in particular `P ⊔ I • ⊤ = ⊤` implies `P ⊔ Iⁿ • ⊤ = ⊤`.
* `Submodule.surjective_smul_quotient_iff_sup_smul_top_eq_top`,
  `Submodule.surjective_smul_quotient_of_sup_smul_top_eq_top`: `r` acts surjectively on `M ⧸ S`
  if and only if `S ⊔ r • ⊤ = ⊤`.
* `Submodule.neg_smul_eq_smul`: over a ring of scalars, `(-a) • N = a • N`.
* `Submodule.natAbs_smul_eq_smul`: over ℤ, `(|a| : ℤ) • P = a • P`.
* `Submodule.smul_top_eq_span_singleton`: pointwise scaling of `⊤ : Submodule R R` by `e` equals
  `Ideal.span {e}`.
* `Ideal.span_singleton_eq_op_smul_top`: the left ideal `A e` is `MulOpposite.op e • ⊤`.
* `TauCeti.smul_mem_smul_top_of_mul_eq_self`, `TauCeti.smul_eq_zero_of_mul_eq_zero_of_mem_smul`:
  scalar-product criteria for membership in `f • ⊤` and annihilation of `e • N`.
-/

public section

open scoped Pointwise

namespace Submodule

/-- The image of a submodule under scalar multiplication is its pointwise scalar multiple. -/
theorem map_lsmul_eq_smul {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]
    (N : Submodule A M) (a : A) : N.map (LinearMap.lsmul A M a) = a • N := by
  rw [Submodule.pointwise_smul_def, LinearMap.lsmul_eq_distribSMulToLinearMap]

/-- The ranges of the multiplications by the `x i`, `i ∈ s`, on `M` add up to the submodule
`(x i : i ∈ s) M`. -/
theorem iSup_range_lsmul_eq_span_smul_top {A ι M : Type*} [CommSemiring A] [AddCommMonoid M]
    [Module A M] (x : ι → A) (s : Set ι) :
    ⨆ i ∈ s, LinearMap.range (LinearMap.lsmul A M (x i)) =
      Ideal.span (x '' s) • (⊤ : Submodule A M) := by
  simp_rw [span_smul_eq, set_smul_eq_iSup, iSup_image, LinearMap.range_eq_map,
    map_lsmul_eq_smul]

section Group

variable {R M G : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [Group G] [DistribMulAction G M] [SMulCommClass G R M]

/-- Membership in a pointwise translate under a group action is tested by the inverse action. -/
theorem mem_pointwise_smul_iff_inv_smul_mem {N : Submodule R M} {g : G} {x : M} :
    x ∈ g • N ↔ g⁻¹ • x ∈ N := by
  rw [← SetLike.mem_coe, coe_pointwise_smul, Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe]

/-- A group acts on submodules by order automorphisms: translating two submodules by the same
element preserves and reflects inclusion. This is `TauCeti.smul_le_smul_iff` for submodules. -/
theorem pointwise_smul_le_pointwise_smul_iff {g : G} {S T : Submodule R M} :
    g • S ≤ g • T ↔ S ≤ T :=
  TauCeti.smul_le_smul_iff g

/-- Translating two submodules by the same element of a group preserves and reflects strict
inclusion. -/
@[simp]
theorem pointwise_smul_lt_pointwise_smul_iff {g : G} {S T : Submodule R M} :
    g • S < g • T ↔ S < T := by
  simp only [lt_iff_le_not_ge, pointwise_smul_le_pointwise_smul_iff]

/-- Translating a submodule by a group element into `T` is the same as lying in the translate of
`T` by the inverse. -/
theorem pointwise_smul_le_iff {g : G} {S T : Submodule R M} : g • S ≤ T ↔ S ≤ g⁻¹ • T := by
  rw [← pointwise_smul_le_pointwise_smul_iff (g := g⁻¹), inv_smul_smul]

/-- A submodule lies in the translate of `T` by a group element exactly when its translate by the
inverse lies in `T`. -/
theorem le_pointwise_smul_iff {g : G} {S T : Submodule R M} : S ≤ g • T ↔ g⁻¹ • S ≤ T := by
  rw [← pointwise_smul_le_pointwise_smul_iff (g := g⁻¹), inv_smul_smul]

/-- The strict form of `Submodule.pointwise_smul_le_iff`. -/
theorem pointwise_smul_lt_iff {g : G} {S T : Submodule R M} : g • S < T ↔ S < g⁻¹ • T := by
  rw [← pointwise_smul_lt_pointwise_smul_iff (g := g⁻¹), inv_smul_smul]

/-- The strict form of `Submodule.le_pointwise_smul_iff`. -/
theorem lt_pointwise_smul_iff {g : G} {S T : Submodule R M} : S < g • T ↔ g⁻¹ • S < T := by
  rw [← pointwise_smul_lt_pointwise_smul_iff (g := g⁻¹), inv_smul_smul]

/-- An element `g` of a group stabilizes a submodule `N` exactly when `g` and `g⁻¹` both carry `N`
into itself. -/
theorem mem_stabilizer_iff_smul_le {g : G} {N : Submodule R M} :
    g ∈ MulAction.stabilizer G N ↔ g • N ≤ N ∧ g⁻¹ • N ≤ N := by
  rw [MulAction.mem_stabilizer_iff, le_antisymm_iff, le_pointwise_smul_iff]

end Group

section Units

variable {R A : Type*} [Semiring R] [Semiring A] [Module R A] [SMulCommClass A R A]

/-- Membership in the translate `u • N` of an `R`-submodule of a semiring `A` by a unit `u : Aˣ`:
`x ∈ u • N ↔ ↑u⁻¹ * x ∈ N`, with the action of `u⁻¹` written as multiplication. -/
theorem mem_units_smul_iff_inv_mul_mem {N : Submodule R A} {u : Aˣ} {x : A} :
    x ∈ u • N ↔ ↑u⁻¹ * x ∈ N :=
  mem_pointwise_smul_iff_inv_smul_mem.trans (by rw [Units.smul_def, smul_eq_mul])

/-- A unit `u` of a semiring `A` stabilizes an `R`-submodule `L` of `A` exactly when
multiplication by `u` and by `u⁻¹` both carry `L` into itself. -/
theorem mem_stabilizer_units_iff {L : Submodule R A} {u : Aˣ} :
    u ∈ MulAction.stabilizer Aˣ L ↔
      (∀ l ∈ L, (u : A) * l ∈ L) ∧ ∀ l ∈ L, ((u⁻¹ : Aˣ) : A) * l ∈ L := by
  have hle {v : Aˣ} : v • L ≤ L ↔ ∀ l ∈ L, (v : A) * l ∈ L := by
    simp [IsMemLE.le_iff_mem_imp_mem, mem_smul_pointwise_iff_exists, Units.smul_def]
  exact mem_stabilizer_iff_smul_le.trans (and_congr hle hle)

end Units

/-- Translating by a nonzero element of a group with zero preserves and reflects membership:
`a • x ∈ a • S ↔ x ∈ S`. This is the submodule form of
`AddSubmonoid.smul_mem_pointwise_smul_iff₀`. -/
@[simp]
theorem smul_mem_pointwise_smul_iff₀ {R M G₀ : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [GroupWithZero G₀] [DistribMulAction G₀ M] [SMulCommClass G₀ R M] {a : G₀}
    (ha : a ≠ 0) (S : Submodule R M) (x : M) : a • x ∈ a • S ↔ x ∈ S := by
  rw [← SetLike.mem_coe, coe_pointwise_smul, Set.smul_mem_smul_set_iff₀ ha, SetLike.mem_coe]

/-- Pulling back along a `K`-linear map commutes with homotheties: `f⁻¹(tS) = t · f⁻¹(S)` for an
`O`-submodule `S` and `t ∈ Kˣ`. -/
theorem comap_restrictScalars_units_smul {O K V V' : Type*} [Semiring O] [Semiring K]
    [AddCommMonoid V] [Module K V] [Module O V] [SMulCommClass K O V]
    [AddCommMonoid V'] [Module K V'] [Module O V'] [SMulCommClass K O V']
    [LinearMap.CompatibleSMul V' V O K] (f : V' →ₗ[K] V) (t : Kˣ) (S : Submodule O V) :
    (t • S).comap (f.restrictScalars O) = t • S.comap (f.restrictScalars O) := by
  ext x
  refine (mem_comap.trans mem_pointwise_smul_iff_inv_smul_mem).trans ?_
  refine Iff.trans ?_
    (mem_pointwise_smul_iff_inv_smul_mem (N := S.comap (f.restrictScalars O))
      |>.trans mem_comap).symm
  simp only [LinearMap.restrictScalars_apply, Units.smul_def, map_smul]

/-- If `I` has finite quotient `M ⧸ I` and `a • (I ⊓ D)` is finite, then `a • D` is finite:
`D ⧸ (I ⊓ D)` embeds into `M ⧸ I` and surjects onto `(a • D) ⧸ (a • (I ⊓ D))`. -/
theorem finite_pointwise_smul_of_finite_quotient {α R M : Type*} [Monoid α] [Ring R]
    [AddCommGroup M] [Module R M] [DistribMulAction α M] [SMulCommClass α R M]
    {I D : Submodule R M} (hI : Finite (M ⧸ I)) {a : α} (hID : Finite ↥(a • (I ⊓ D))) :
    Finite ↥(a • D) := by
  let S : Submodule R M := a • D
  let T : Submodule R M := a • (I ⊓ D)
  let U : Submodule R ↥S := T.comap S.subtype
  have hTS : T ≤ S := smul_mono_right a inf_le_right
  have : Finite ↥U := Finite.of_equiv ↥T (Submodule.comapSubtypeEquivOfLe hTS).symm.toEquiv
  let K : Submodule R ↥D := I.comap D.subtype
  have : Finite (↥D ⧸ K) :=
    Finite.of_injective _ (LinearMap.ker_eq_bot.mp
      (Submodule.ker_liftQ_eq_bot' K (I.mkQ ∘ₗ D.subtype)
        (by rw [LinearMap.ker_comp, Submodule.ker_mkQ])))
  let π₀ : ↥D →ₗ[R] ↥S ⧸ U :=
    U.mkQ ∘ₗ (DistribSMul.toLinearMap R M a).submoduleMap D
  have hK_le : K ≤ LinearMap.ker π₀ := fun y hy ↦ by
    rw [LinearMap.mem_ker]
    simp only [π₀, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul y.val a (I ⊓ D) ⟨hy, y.property⟩
  have hπ₀_surj : Function.Surjective π₀ :=
    U.mkQ_surjective.comp (LinearMap.submoduleMap_surjective _ D)
  have : Finite (↥S ⧸ U) :=
    Finite.of_surjective (Submodule.liftQ K π₀ hK_le)
      (LinearMap.range_eq_top.mp ((Submodule.range_liftQ K π₀ hK_le).trans
        (LinearMap.range_eq_top.mpr hπ₀_surj)))
  exact (LinearMap.exact_subtype_mkQ U).finite

/-- If scalar multiplication by `a` is injective on `M` and `N` is a finite submodule of `M`, then
`a • N = N`: an injective self-map of the finite type `N` is surjective. -/
theorem smul_eq_self_of_finite {α R M : Type*} [Monoid α] [Semiring R] [AddCommMonoid M]
    [Module R M] [SMul α R] [DistribMulAction α M] [SMulCommClass α R M] [IsScalarTower α R M]
    (N : Submodule R M) [Finite N] {a : α} (ha : IsSMulRegular M a) : a • N = N := by
  have hle : N.map (DistribSMul.toLinearMap R M a) ≤ N := by
    rw [← pointwise_smul_def]
    exact N.smul_le_self_of_tower a
  rw [pointwise_smul_def]
  exact N.map_eq_self_of_finite (fun _ _ h ↦ ha h) hle

/-- The pointwise actions on submodules of two monoids acting by commuting linear maps
commute. -/
instance pointwiseSMulCommClass {R M α β : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Monoid α] [Monoid β] [DistribMulAction α M] [DistribMulAction β M] [SMulCommClass α R M]
    [SMulCommClass β R M] [SMulCommClass α β M] : SMulCommClass α β (Submodule R M) :=
  ⟨fun a b S ↦ SetLike.coe_injective <| by simp [smul_comm]⟩

/-- Multiplying by an ideal commutes with translating by an element acting linearly. -/
theorem ideal_smul_pointwise_smul {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Monoid G] [DistribMulAction G M] [SMulCommClass G R M] (I : Ideal R) (g : G)
    (N : Submodule R M) : I • (g • N) = g • (I • N) := by
  simp only [pointwise_smul_def, map_smul'']

/-- Translating a submodule by a unit of an `R`-algebra `A` which comes from `c : R` is
multiplying it by `c`. -/
theorem units_smul_eq_smul_of_val_eq {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] {a : Aˣ} {c : R}
    (h : (a : A) = algebraMap R A c) (N : Submodule R M) : a • N = c • N := by
  ext x
  simp only [mem_smul_pointwise_iff_exists, Units.smul_def, h, algebraMap_smul]

/-- Membership in the translate `aⁿ N` of a submodule by an integer power of a unit `a` of a
division semiring `A` is tested by the scalar `a⁻ⁿ` of `A`. -/
theorem mem_zpow_smul_iff_zpow_neg_smul_mem {R A M : Type*} [Semiring R] [DivisionSemiring A]
    [AddCommMonoid M] [Module R M] [Module A M] [SMulCommClass A R M] {a : Aˣ} {n : ℤ}
    {N : Submodule R M} {x : M} : x ∈ a ^ n • N ↔ (a : A) ^ (-n) • x ∈ N :=
  mem_pointwise_smul_iff_inv_smul_mem.trans
    (by rw [← zpow_neg, Units.smul_def, Units.val_zpow_eq_zpow_val])

/-- If `a` is the image in `Aˣ` of `c : R`, the translates `aⁿ N` of a submodule `N` shrink as the
exponent `n` grows: `a ^ n • N ≤ a ^ m • N` for `m ≤ n`. -/
theorem zpow_smul_le_zpow_smul {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] {a : Aˣ} {c : R}
    (h : (a : A) = algebraMap R A c) {m n : ℤ} (hmn : m ≤ n) (N : Submodule R M) :
    a ^ n • N ≤ a ^ m • N := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn)
  rw [show n = m + k by omega, zpow_add, mul_smul, zpow_natCast]
  refine pointwise_smul_le_pointwise_smul_iff.2 ?_
  rw [units_smul_eq_smul_of_val_eq (c := c ^ k) (by rw [Units.val_pow_eq_pow_val, h, map_pow])]
  exact N.smul_le_self_of_tower _

/-- If `a` is the image in `Aˣ` of `c : R` and `a ^ m • x` lies in a submodule `N`, then so does
`a ^ n • x` for every `n ≥ m`. -/
theorem zpow_smul_mem_of_le {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] {a : Aˣ} {c : R}
    (h : (a : A) = algebraMap R A c) {m n : ℤ} (hmn : m ≤ n) {N : Submodule R M} {x : M}
    (hx : a ^ m • x ∈ N) : a ^ n • x ∈ N := by
  have hx' : x ∈ a ^ (-m) • N := mem_pointwise_smul_iff_inv_smul_mem.2 (by rwa [zpow_neg, inv_inv])
  rw [← inv_inv (a ^ n), ← zpow_neg]
  exact mem_pointwise_smul_iff_inv_smul_mem.1 (zpow_smul_le_zpow_smul h (Int.neg_le_neg hmn) N hx')

/-- If `a` is the image in `Aˣ` of `c : R` and `c ^ m • x` lies in a submodule `N`, then `x` lies in
the translate `aⁿ N` for every `n ≤ -m`. -/
theorem mem_zpow_smul_of_zpow_smul_mem {R A M : Type*} [CommSemiring R] [DivisionSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] {a : Aˣ} {c : R}
    (h : (a : A) = algebraMap R A c) {N : Submodule R M} {x : M} {m n : ℤ}
    (hx : algebraMap R A c ^ m • x ∈ N) (hmn : m ≤ -n) : x ∈ a ^ n • N :=
  zpow_smul_le_zpow_smul h (le_neg.mp hmn) N
    (mem_zpow_smul_iff_zpow_neg_smul_mem.mpr (by rwa [neg_neg, h]))

/-- **The family `rⁿ • M₀` is antitone in `n`.** Raising the exponent multiplies by a further
`r`, and `Submodule.smul_le_self_of_tower` says that shrinks the submodule. -/
theorem pow_smul_antitone {α R M : Type*} [Monoid α] [Semiring R] [AddCommMonoid M] [Module R M]
    [SMul α R] [DistribMulAction α M] [SMulCommClass α R M] [IsScalarTower α R M]
    (M₀ : Submodule R M) {r : α} : Antitone fun n : ℕ ↦ r ^ n • M₀ := by
  intro i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc r ^ (i + d) • M₀ = r ^ i • (r ^ d • M₀) := by rw [pow_add, mul_smul]
    _ ≤ r ^ i • M₀ := smul_mono_right _ (M₀.smul_le_self_of_tower _)

section Subsemiring

variable {A M σ : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
  [SetLike σ A] [SubsemiringClass σ A]

/-- **The ambient-scalar bridge.** Membership in `rⁿ • M₀` is stated in Mathlib's terms with the
subsemiring scalar `r : S`, while a caller typically holds the ambient `s : A`. This is the
crossing, so the coercion plumbing is done once here.

Only this direction holds: the converse would need multiplication by `sⁿ` to be injective.

Not `@[simp]`: the left-hand side is already reducible by
`Submodule.mem_smul_pointwise_iff_exists`, so simp would rather rewrite it than close it, and the
simpNF linter says so. This is a bridge to apply, not a normalisation. -/
theorem pow_smul_mem_pow_smul {S : σ} [SMulCommClass S S M] (M₀ : Submodule S M) {s : A}
    (hs0 : s ∈ S) {y : M} (hy : y ∈ M₀) (n : ℕ) : s ^ n • y ∈ (⟨s, hs0⟩ : S) ^ n • M₀ :=
  (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨y, hy, by rw [TauCeti.setLike_smul_def, SubmonoidClass.coe_pow]⟩

/-- **A submodule over a subsemiring absorbs further powers of a scalar from that subsemiring**:
raising the exponent cannot leave `M₀`, because the extra factor is itself a scalar from `S`. -/
theorem pow_add_smul_mem {S : σ} (M₀ : Submodule S M) {s : A} (hs0 : s ∈ S)
    (j k : ℕ) (z : M) (hz : s ^ k • z ∈ M₀) : s ^ (j + k) • z ∈ M₀ := by
  have he : s ^ (j + k) • z = (⟨s, hs0⟩ : S) ^ j • (s ^ k • z) := by
    rw [TauCeti.setLike_smul_def, SubmonoidClass.coe_pow, ← mul_smul, ← pow_add]
  rw [he]
  exact M₀.smul_mem _ hz

/-- **Scaling into `sⁿ • M₀`.** If `c` factors as `s ^ (n + k) • b` with `b ∈ S`, and `s ^ k • m`
already lies in `M₀`, then `c • m` lies in `sⁿ • M₀`.

This is the step that both a submodules-basis `smul` condition and a module-filter-basis
`smul_right'` axiom reduce to, which is why it is stated once here rather than inline at each. -/
theorem smul_mem_pow_smul {S : σ} [SMulCommClass S S M] (M₀ : Submodule S M) {s : A} (hs0 : s ∈ S)
    {b : A} (hb : b ∈ S) {c : A} {m : M} {n k : ℕ} (hcb : s ^ (n + k) • b = c)
    (hk : s ^ k • m ∈ M₀) : c • m ∈ (⟨s, hs0⟩ : S) ^ n • M₀ := by
  have hmem : (⟨b, hb⟩ : S) • (s ^ k • m) ∈ M₀ := M₀.smul_mem _ hk
  have hcomm : s ^ k • (b • m) = (⟨b, hb⟩ : S) • (s ^ k • m) := by
    simpa only [TauCeti.setLike_smul_def, SubmonoidClass.coe_pow] using
      smul_comm ((⟨s, hs0⟩ : S) ^ k) (⟨b, hb⟩ : S) m
  have he : c • m = ((⟨s, hs0⟩ : S) ^ n) • ((⟨b, hb⟩ : S) • (s ^ k • m)) := by
    rw [← hcb, smul_eq_mul, pow_add, mul_assoc, mul_smul, mul_smul, hcomm]
    simp only [TauCeti.setLike_smul_def, SubmonoidClass.coe_pow]
  rw [he]
  exact Submodule.smul_mem_pointwise_smul _ _ _ hmem

end Subsemiring

/-- If `a` divides `b`, then `b • ⊤ ≤ a • ⊤`. -/
theorem smul_top_le_smul_top_of_dvd {α R M : Type*} [Monoid α] [Semiring R] [AddCommMonoid M]
    [Module R M] [DistribMulAction α M] [SMulCommClass α R M] {a b : α} (h : a ∣ b) :
    b • (⊤ : Submodule R M) ≤ a • ⊤ := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_smul]
  exact smul_mono_right a le_top

/-- If `b` divides `a`, then `(a) P ≤ (b) P` for the actions of the principal left ideals on any
submodule `P`, over any semiring. -/
theorem ideal_span_singleton_smul_le_of_dvd {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {a b : R} (h : b ∣ a) (P : Submodule R M) :
    Ideal.span {a} • P ≤ Ideal.span {b} • P := by
  obtain ⟨c, rfl⟩ := h
  refine smul_le.2 fun r hr n hn ↦ ?_
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  rw [mul_smul, mul_smul]
  exact smul_mem _ s (smul_mem_smul (Ideal.mem_span_singleton_self b) (P.smul_mem c hn))

/-- If `N ≤ P ⊔ I • N`, then `N ≤ P ⊔ Iⁿ • N` for every `n`. -/
theorem le_sup_pow_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {I : Ideal R} {P N : Submodule R M} (h : N ≤ P ⊔ I • N) (n : ℕ) :
    N ≤ P ⊔ I ^ n • N := by
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Submodule.one_smul]
    exact le_sup_right
  | succ n ih =>
    calc N ≤ P ⊔ I ^ n • N := ih
      _ ≤ P ⊔ I ^ n • (P ⊔ I • N) := sup_le_sup_left (smul_mono_right _ h) _
      _ ≤ P ⊔ I ^ (n + 1) • N := by
        rw [smul_sup, ← sup_assoc, Submodule.pow_succ, Submodule.mul_smul]
        exact sup_le_sup_right (sup_le le_rfl smul_le_right) _

/-- If `P` and `I M` together span `M`, then so do `P` and `Iⁿ M`, for every `n`. -/
theorem sup_pow_smul_top_eq_top {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {I : Ideal R} {P : Submodule R M} (h : P ⊔ I • ⊤ = ⊤) (n : ℕ) : P ⊔ I ^ n • ⊤ = ⊤ :=
  top_le_iff.mp (le_sup_pow_smul (top_le_iff.mpr h) n)

/-- Multiplication by `r` is surjective on `M ⧸ S` if and only if `S` and `r • ⊤` span `M`. -/
theorem surjective_smul_quotient_iff_sup_smul_top_eq_top {α R M : Type*} [Monoid α] [Ring R]
    [AddCommGroup M] [Module R M] [SMul α R] [DistribMulAction α M] [SMulCommClass α R M]
    [IsScalarTower α R M] {r : α} {S : Submodule R M} :
    (Function.Surjective fun x : M ⧸ S ↦ r • x) ↔ S ⊔ r • ⊤ = ⊤ := by
  refine ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (Quotient.mk x)
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ y
    have hsub : x - r • y ∈ S := by
      rw [← Quotient.eq, eq_comm, Quotient.mk_smul]
      exact hy
    simpa [sub_add_cancel] using add_mem_sup hsub (smul_mem_pointwise_smul y r ⊤ mem_top)
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
    obtain ⟨a, ha, z, hz, rfl⟩ := mem_sup.mp (h.symm ▸ mem_top : x ∈ S ⊔ r • ⊤)
    obtain ⟨y, -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hz
    refine ⟨Quotient.mk y, ?_⟩
    dsimp only
    rw [← Quotient.mk_smul, eq_comm, Quotient.eq, add_sub_cancel_right]
    exact ha

/-- If `P` and `r M` together span `M`, then multiplication by `r` is surjective on `M ⧸ S` for
every `S ≥ P`. -/
theorem surjective_smul_quotient_of_sup_smul_top_eq_top {α R M : Type*} [Monoid α] [Ring R]
    [AddCommGroup M] [Module R M] [SMul α R] [DistribMulAction α M] [SMulCommClass α R M]
    [IsScalarTower α R M] {r : α} {P S : Submodule R M} (h : P ⊔ r • ⊤ = ⊤) (hPS : P ≤ S) :
    Function.Surjective fun x : M ⧸ S ↦ r • x :=
  surjective_smul_quotient_iff_sup_smul_top_eq_top.mpr
    (top_le_iff.mp (h.ge.trans (sup_le_sup_right hPS _)))

/-- **Negating the scalar does not change the image.** Over a ring of scalars,
`(-a) • N = -(a • N)`, and a submodule is its own negation. -/
@[simp]
theorem neg_smul_eq_smul {α R M : Type*} [Ring α] [Ring R] [AddCommGroup M] [Module α M]
    [Module R M] [SMulCommClass α R M] (a : α) (N : Submodule R M) : (-a) • N = a • N :=
  SetLike.coe_injective <| by
    rw [coe_pointwise_smul, Set.neg_smul_set, ← coe_pointwise_smul, ← coe_set_neg, neg_eq_self]

/-- Taking the absolute value of a scalar does not change the scaled submodule. -/
theorem natAbs_smul_eq_smul {M : Type*} [AddCommGroup M] (a : ℤ) (P : Submodule ℤ M) :
    (a.natAbs : ℤ) • P = a • P := by
  obtain ⟨u, hu, habs⟩ := Int.exists_unit_of_abs a
  rw [habs, mul_smul, smul_eq_self_of_isUnit hu]
/-- Pointwise scaling of `⊤ : Submodule R R` by a single element `e : R` equals the principal ideal
`Ideal.span {e}`. -/
theorem smul_top_eq_span_singleton {R : Type*} [CommSemiring R] (e : R) :
    e • (⊤ : Submodule R R) = Ideal.span {e} :=
  (singleton_set_smul (⊤ : Submodule R R) e).symm.trans (set_smul_top_eq_span {e})

end Submodule

section Subalgebra

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]

/-- Two translates `s C` and `t C` of a subalgebra agree exactly when `s⁻¹ t` is a unit of `C`. -/
theorem Subalgebra.smul_toSubmodule_eq_smul_toSubmodule_iff {C : Subalgebra R S} {s t : Sˣ} :
    s • Subalgebra.toSubmodule C = t • Subalgebra.toSubmodule C ↔
      s⁻¹ * t ∈ C.toSubmonoid.units := by
  have hmul (u : Sˣ) : (∀ l ∈ C.toSubmodule, (u : S) * l ∈ C.toSubmodule) ↔ (u : S) ∈ C :=
    ⟨fun h ↦ by simpa only [mul_one, C.mem_toSubmodule] using h 1 (C.mem_toSubmodule.mpr C.one_mem),
     fun hu _ hl ↦ C.mem_toSubmodule.mpr (mul_mem hu (C.mem_toSubmodule.mp hl))⟩
  rw [eq_comm, ← inv_smul_eq_iff, ← mul_smul, ← MulAction.mem_stabilizer_iff]
  refine Submodule.mem_stabilizer_units_iff.trans ?_
  rw [hmul, hmul, Submonoid.mem_units_iff]
  simp only [Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring]

end Subalgebra

namespace Ideal

variable {A : Type*} [Semiring A] {e : A}

/-- **The principal left ideal `Ideal.span {e} = A e` is the pointwise image
`MulOpposite.op e • ⊤`** of `A` under right multiplication by `e`, acting through the opposite
ring. For an idempotent `e` this is the bridge to the Peirce decomposition
`TauCeti.isInternal_smul_top`. -/
theorem span_singleton_eq_op_smul_top :
    (Ideal.span {e} : Ideal A) = MulOpposite.op e • (⊤ : Submodule A A) := by
  ext x
  simp [Ideal.mem_span_singleton', Submodule.mem_smul_pointwise_iff_exists]

end Ideal

namespace TauCeti

/-- **An element `r` fixed on the left by `f` carries the whole module into `f • M`**: if
`f * r = r` then every multiple of `r` lies in `f • M`. No idempotency is needed. -/
theorem smul_mem_smul_top_of_mul_eq_self {S M R : Type*} [Semiring S] [Monoid R]
    [AddCommMonoid M] [Module S M] [DistribMulAction R M] [SMulCommClass R S M] {f r : R}
    (hr : f * r = r) (x : M) : r • x ∈ f • (⊤ : Submodule S M) := by
  rw [← hr, mul_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ trivial

/-- **An element that kills `e` on the right annihilates `e • N`**: if `r * e = 0` then `r` sends
every element of `e • N` to zero. No idempotency is needed. -/
theorem smul_eq_zero_of_mul_eq_zero_of_mem_smul {S M R : Type*} [Semiring S] [Semiring R]
    [AddCommMonoid M] [Module S M] [Module R M] [SMulCommClass R S M] {r e : R} (hr : r * e = 0)
    {N : Submodule S M} {x : M} (hx : x ∈ e • N) : r • x = 0 := by
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  rw [smul_smul, hr, zero_smul]

end TauCeti
