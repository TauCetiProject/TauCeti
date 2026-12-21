/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Power classes as reduction modulo `n`

For a commutative group `G`, written additively, the integer multiples `n • G` are the additive
form of the `n`th powers `Gⁿ`. Hence the reduction `QuotSMulTop n (Additive G)` of `G` modulo `n`
is the group `G ⧸ Gⁿ` of `n`th power classes, written additively.

## Main results

* `TauCeti.zsmulTop_toAddSubgroup_eq_powerSubgroup`: `n • G` is the additive form of `Gⁿ`.
* `TauCeti.mem_zsmul_top_additive_iff`: integer multiples correspond to powers by the
  absolute value.
* `TauCeti.quotSMulTop_mk_eq_zero_iff`: the class of `g` vanishes modulo `n` exactly when `g` is
  an `n`th power.
* `TauCeti.quotSMulTopPowerClassEquiv`: the additive equivalence between reduction modulo `n` and
  the group of `n`th power classes. It is natural in `G`
  (`TauCeti.quotSMulTopPowerClassEquiv_map`).
* `TauCeti.quotSMulTopPowerClassEquivInt`: reduction modulo an integer in terms of power
  classes for its absolute value.
* `TauCeti.quotIdealPowSMulTopPowerClassEquiv`: the linear equivalence from reduction
  modulo `(n)^m` to the group of `n^m`th power classes.
-/

public section

open scoped Pointwise

namespace TauCeti

/-- In the additive group of a commutative group, the subgroup of integer multiples by `n` is the
additive form of the subgroup of `n`th powers. -/
theorem zsmulTop_toAddSubgroup_eq_powerSubgroup {G : Type*} [CommGroup G] (n : ℕ) :
    ((n : ℤ) • (⊤ : Submodule ℤ (Additive G))).toAddSubgroup =
      (powerSubgroup G n).toAddSubgroup := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_top, true_and, Additive.mem_toAddSubgroup, mem_powerSubgroup_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.toMul, by simp [natCast_zsmul]⟩
  · rintro ⟨y, hy⟩
    exact ⟨Additive.ofMul y, by simpa [natCast_zsmul] using congrArg Additive.ofMul hy⟩

/-- The subgroup of powers by the absolute value of an integer corresponds to the submodule of
its scalar multiples under the additive type tag. -/
theorem mem_zsmul_top_additive_iff {G : Type*} [CommGroup G] {a : ℤ} {x : Additive G} :
    x ∈ a • (⊤ : Submodule ℤ (Additive G)) ↔ x.toMul ∈ (powMonoidHom a.natAbs : G →* G).range := by
  obtain ⟨u, hu, habs⟩ := Int.exists_unit_of_abs a
  have hsmul : (a.natAbs : ℤ) • (⊤ : Submodule ℤ (Additive G)) = a • ⊤ := by
    rw [habs, mul_smul, Submodule.smul_eq_self_of_isUnit hu]
  rw [← hsmul, ← Submodule.mem_toAddSubgroup, zsmulTop_toAddSubgroup_eq_powerSubgroup,
    Additive.mem_toAddSubgroup, powerSubgroup_eq_range_powMonoidHom]

/-- The class of `g` in the reduction `QuotSMulTop n (Additive G)` modulo `n` vanishes exactly when
`g` is an `n`th power in `G`. -/
theorem quotSMulTop_mk_eq_zero_iff {G : Type*} [CommGroup G] (n : ℕ) (g : G) :
    (Submodule.Quotient.mk (Additive.ofMul g) : QuotSMulTop (n : ℤ) (Additive G)) = 0 ↔
      g ∈ (powMonoidHom n : G →* G).range := by
  rw [Submodule.Quotient.mk_eq_zero, ← Submodule.mem_toAddSubgroup,
    zsmulTop_toAddSubgroup_eq_powerSubgroup, Additive.mem_toAddSubgroup, toMul_ofMul,
    powerSubgroup_eq_range_powMonoidHom]

/-- Reduction modulo `n` of a commutative group, written additively, is its group of `n`th power
classes. -/
noncomputable def quotSMulTopPowerClassEquiv {G : Type*} [CommGroup G] (n : ℕ) :
    QuotSMulTop (n : ℤ) (Additive G) ≃+ Additive (powerClassQuotient G n) := by
  let f : Additive G →+ Additive (powerClassQuotient G n) :=
    MonoidHom.toAdditive (powerClassHom G n)
  have hker : ((n : ℤ) • (⊤ : Submodule ℤ (Additive G))).toAddSubgroup = f.ker := by
    rw [zsmulTop_toAddSubgroup_eq_powerSubgroup]
    ext x
    -- Membership in `Additive.toAddSubgroup` and in the kernel of `toAdditive` unfold to these.
    change x.toMul ∈ powerSubgroup G n ↔ powerClassHom G n x.toMul = 1
    rw [← MonoidHom.mem_ker, ker_powerClassHom]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f (powerClassHom_surjective G n))

/-- The reduction/power-class equivalence sends the class of `x` to its power class. -/
@[simp]
theorem quotSMulTopPowerClassEquiv_mk {G : Type*} [CommGroup G] (n : ℕ) (x : Additive G) :
    quotSMulTopPowerClassEquiv n (Submodule.Quotient.mk x) =
      Additive.ofMul (powerClassHom G n x.toMul) := by
  -- Both quotient equivalences are `lift`s, which compute on classes by definition.
  rfl

/-- Reduction modulo an integer of a commutative group written additively is the additive
form of its power classes for the absolute value of the integer. -/
noncomputable def quotSMulTopPowerClassEquivInt (a : ℤ) (G : Type*) [CommGroup G] :
    (Additive G ⧸ (a • (⊤ : Submodule ℤ (Additive G)))) ≃+
      Additive (G ⧸ (powMonoidHom a.natAbs : G →* G).range) :=
  let h : a • (⊤ : Submodule ℤ (Additive G)) = (a.natAbs : ℤ) • ⊤ := by
    ext x
    simp only [TauCeti.mem_zsmul_top_additive_iff, Int.natAbs_natCast]
  (Submodule.quotEquivOfEq _ _ h).toAddEquiv.trans <|
    (TauCeti.quotSMulTopPowerClassEquiv a.natAbs).trans <|
      (QuotientGroup.quotientMulEquivOfEq (TauCeti.powerSubgroup_eq_range_powMonoidHom G
        a.natAbs)).toAdditive

/-- Reduction by an integer multiple sends each representative to its power class. -/
@[simp] theorem quotSMulTopPowerClassEquivInt_mk {G : Type*} [CommGroup G]
    (a : ℤ) (x : Additive G) :
    quotSMulTopPowerClassEquivInt a G (Submodule.Quotient.mk x) =
      Additive.ofMul (QuotientGroup.mk x.toMul) := by
  simp [quotSMulTopPowerClassEquivInt, quotSMulTopPowerClassEquiv_mk, powerClassHom_apply]

/-- The reduction/power-class equivalence is natural: it intertwines the reduction modulo `n` of a
homomorphism `f` with the map `powerClassMap n f` of power classes. -/
theorem quotSMulTopPowerClassEquiv_map {G H : Type*} [CommGroup G] [CommGroup H] (n : ℕ)
    (f : G →* H) (x : QuotSMulTop (n : ℤ) (Additive G)) :
    quotSMulTopPowerClassEquiv n (QuotSMulTop.map (n : ℤ) f.toAdditive.toIntLinearMap x) =
      (powerClassMap n f).toAdditive (quotSMulTopPowerClassEquiv n x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => simp

/-- The additive group of power classes is the quotient of a commutative group by the
corresponding power of the ideal `(n)`. -/
noncomputable def quotIdealPowSMulTopPowerClassEquiv {G : Type*} [CommGroup G] (n m : ℕ) :
    (Additive G ⧸ (Ideal.span {(n : ℤ)}) ^ m • (⊤ : Submodule ℤ (Additive G))) ≃ₗ[ℤ]
      Additive (G ⧸ (powMonoidHom (n ^ m) : G →* G).range) := by
  let e : (Additive G ⧸ (Ideal.span {(n : ℤ)}) ^ m • (⊤ : Submodule ℤ (Additive G))) ≃ₗ[ℤ]
      QuotSMulTop ((n ^ m : ℕ) : ℤ) (Additive G) :=
    Submodule.quotEquivOfEq _ _ (by
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Nat.cast_pow])
  exact ((e.toAddEquiv.trans (quotSMulTopPowerClassEquiv (n ^ m))).trans
    (_root_.QuotientGroup.quotientMulEquivOfEq
      (powerSubgroup_eq_range_powMonoidHom G (n ^ m))).toAdditive).toIntLinearEquiv

/-- On group element classes, the quotient comparison is the identity on representatives. -/
@[simp]
theorem quotIdealPowSMulTopPowerClassEquiv_mk {G : Type*} [CommGroup G]
    (n m : ℕ) (u : G) :
    quotIdealPowSMulTopPowerClassEquiv n m (Submodule.Quotient.mk (Additive.ofMul u)) =
      Additive.ofMul (QuotientGroup.mk' _ u) := by
  -- Keep the modulus as a natural cast so the reduction/power-class simp lemma matches.
  simp [quotIdealPowSMulTopPowerClassEquiv, -Int.natCast_pow]

/-- The inverse quotient comparison preserves representatives of power classes. -/
@[simp]
theorem quotIdealPowSMulTopPowerClassEquiv_symm_mk {G : Type*} [CommGroup G]
    (n m : ℕ) (u : G) :
    (quotIdealPowSMulTopPowerClassEquiv n m).symm
        (Additive.ofMul (u : G ⧸ (powMonoidHom (n ^ m) : G →* G).range)) =
      Submodule.Quotient.mk (Additive.ofMul u) := by
  rw [LinearEquiv.symm_apply_eq]
  simp

end TauCeti
