/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Prufer
public import TauCeti.NumberTheory.Padics.RatCast
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Algebra.Group.Primary.Basic

/-!
# The primary rational circle as a p-adic quotient

Rational inclusion identifies the Prüfer group `ratCirclePrimaryComponent p` with `ℚ_p/ℤ_p`.

## Main definitions

* `TauCeti.ratCirclePrimaryEquivPadicQuotient`: the additive equivalence from the Prüfer group
  to the quotient of the p-adic field by its integers.

## Main results

* `TauCeti.ratCirclePrimaryEquivPadicQuotient_toRatCirclePrimaryComponent`: for `m ∣ p ^ n`,
  the residue `a` modulo `m` maps to the class of `a.val / m`.

* `TauCeti.ratCirclePrimaryEquivPadicQuotient_eq_ratCircleToPadicQuotient`: the forward equivalence
  agrees with `ratCircleToPadicQuotient` on the `p`-primary component.

* `TauCeti.ratCirclePrimaryEquivPadicQuotient_apply` and
  `TauCeti.ratCirclePrimaryEquivPadicQuotient_symm_mk`: forward and inverse equations on rational
  representatives whose classes in `ℚ/ℤ` belong to `ratCirclePrimaryComponent p`. For arbitrary
  rational classes, use `ratCircleToPadicQuotient_coe`.

* `TauCeti.padicQuotientLevelMap`: the cyclic parametrization of the subgroup killed by a power
  of p.

* `TauCeti.padicQuotientLevelEquiv`: the corresponding additive equivalence.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

private theorem ratCircleToPadicQuotient_eq_zero {q : ℚ}
    (hq : (q : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent p)
    (h : ratCircleToPadicQuotient p q = 0) : (q : AddCircle (1 : ℚ)) = 0 := by
  obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp hq
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hn
  obtain ⟨a, ha⟩ := hn
  rw [ratCircleToPadicQuotient_coe, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp h
  simpa using Padic.addCircle_coe_eq_coe_of_eq_add_algebraMap
    (p := p) (r := q) (s := 0) (k := n) (n := a)
    (by simpa [nsmul_eq_mul] using ha.symm)
    (by simpa using hz.symm)

private theorem exists_rat_primary_representative (x : ℚ_[p]) :
    ∃ q : ℚ, (q : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent p ∧
      Submodule.Quotient.mk (q : ℚ_[p]) =
        (Submodule.Quotient.mk x : ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) := by
  obtain ⟨n, hn⟩ := Padic.exists_forall_norm_pow_mul_le_one fun _ : Unit ↦ x
  obtain ⟨a, _, ha⟩ := Padic.exists_nat_lt_pow_quotient_mk_eq x n (hn ())
  refine ⟨(a : ℚ) / (p : ℚ) ^ n, ?_, ?_⟩
  · apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨n, ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]
    rw [mul_div_cancel₀ _ (pow_ne_zero n (Nat.cast_ne_zero.mpr
      (Fact.out : p.Prime).ne_zero))]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨a, by simp⟩
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] using ha

/-- Rational inclusion identifies the `p`-primary component of the rational circle with
`ℚ_p/ℤ_p`. -/
noncomputable def ratCirclePrimaryEquivPadicQuotient :
    ratCirclePrimaryComponent p ≃+
      ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]) :=
  AddEquiv.ofBijective ((ratCircleToPadicQuotient p).comp
    (ratCirclePrimaryComponent p).subtype) <| by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply] at hx
      apply Subtype.ext
      obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (x : AddCircle (1 : ℚ))
      rw [← hq] at hx ⊢
      exact ratCircleToPadicQuotient_eq_zero p (hq.symm ▸ x.property) hx
    · intro x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨q, hq, heq⟩ := exists_rat_primary_representative p y
      refine ⟨⟨q, hq⟩, ?_⟩
      rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
        ratCircleToPadicQuotient_coe]
      exact heq

/-- The forward direction of `ratCirclePrimaryEquivPadicQuotient` agrees with
`ratCircleToPadicQuotient` on the `p`-primary component. -/
theorem ratCirclePrimaryEquivPadicQuotient_eq_ratCircleToPadicQuotient
    (x : ratCirclePrimaryComponent p) :
    ratCirclePrimaryEquivPadicQuotient p x = ratCircleToPadicQuotient p x := by
  calc
    _ = ((ratCircleToPadicQuotient p).comp (ratCirclePrimaryComponent p).subtype) x :=
      AddEquiv.ofBijective_apply _ _ _
    _ = _ := by simp

/-- On a rational representative whose class belongs to `ratCirclePrimaryComponent p`, the
equivalence sends its class in the primary component of `ℚ/ℤ` to its class in `ℚ_p/ℤ_p`. -/
theorem ratCirclePrimaryEquivPadicQuotient_apply (q : ℚ)
    (hq : (q : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent p) :
    ratCirclePrimaryEquivPadicQuotient p ⟨q, hq⟩ =
      Submodule.Quotient.mk (q : ℚ_[p]) := by
  simp [ratCirclePrimaryEquivPadicQuotient_eq_ratCircleToPadicQuotient]

/-- For a modulus `m` dividing a power of `p`, the comparison sends the residue `a` to the
p-adic class of its representative divided by `m`. -/
theorem ratCirclePrimaryEquivPadicQuotient_toRatCirclePrimaryComponent {m n : ℕ}
    (h : m ∣ p ^ n) (a : ZMod m) :
    ratCirclePrimaryEquivPadicQuotient p (ZMod.toRatCirclePrimaryComponent p h a) =
      Submodule.Quotient.mk ((a.val : ℚ_[p]) / m) := by
  rw [ratCirclePrimaryEquivPadicQuotient_eq_ratCircleToPadicQuotient,
    ZMod.toRatCirclePrimaryComponent_coe, ZMod.toRatAddCircle_apply, ratCircleToPadicQuotient_coe,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

/-- The inverse equivalence sends a primary rational representative back to its class in
the primary component of `ℚ/ℤ`. -/
theorem ratCirclePrimaryEquivPadicQuotient_symm_mk (q : ℚ)
    (hq : (q : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent p) :
    (ratCirclePrimaryEquivPadicQuotient p).symm
      (Submodule.Quotient.mk (q : ℚ_[p])) = ⟨q, hq⟩ := by
  apply (ratCirclePrimaryEquivPadicQuotient p).injective
  rw [AddEquiv.apply_symm_apply, ratCirclePrimaryEquivPadicQuotient_apply]

/-- The homomorphism from `ZMod (p ^ n)` to `ℚ_p/ℤ_p` sending the residue of `k` to
the class of `k / p ^ n`. Its image is the subgroup killed by `p ^ n`. -/
noncomputable def padicQuotientLevelMap (n : ℕ) :
    ZMod (p ^ n) →+ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]) :=
  (ratCirclePrimaryEquivPadicQuotient p).toAddMonoidHom.comp
    (ZMod.toRatCirclePrimaryComponent p (dvd_refl (p ^ n)))

/-- The cyclic parametrization sends a natural residue to its fraction in the quotient. -/
theorem padicQuotientLevelMap_natCast (n k : ℕ) :
    padicQuotientLevelMap p n (k : ZMod (p ^ n)) =
      Submodule.Quotient.mk ((k : ℚ_[p]) / (p : ℚ_[p]) ^ n) := by
  simp [padicQuotientLevelMap, ratCirclePrimaryEquivPadicQuotient_eq_ratCircleToPadicQuotient]

/-- The cyclic parametrization sends a residue to the class of its representative divided
by the modulus. -/
theorem padicQuotientLevelMap_apply (n : ℕ) (a : ZMod (p ^ n)) :
    padicQuotientLevelMap p n a =
      Submodule.Quotient.mk ((a.val : ℚ_[p]) / (p : ℚ_[p]) ^ n) := by
  simp only [padicQuotientLevelMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    ratCirclePrimaryEquivPadicQuotient_toRatCirclePrimaryComponent, Nat.cast_pow]

/-- The cyclic parametrization is injective. -/
theorem padicQuotientLevelMap_injective (n : ℕ) :
    Function.Injective (padicQuotientLevelMap p n) :=
  (ratCirclePrimaryEquivPadicQuotient p).injective.comp
    (ZMod.toRatCirclePrimaryComponent_injective p (dvd_refl (p ^ n)))

/-- For `m ≤ n`, the level-`n` map sends the residue of `p ^ n / p ^ m * k` to
the same p-adic class as the level-`m` map sends the residue of `k`. -/
theorem padicQuotientLevelMap_natCast_div_mul {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    padicQuotientLevelMap p n ((p ^ n / p ^ m * k : ℕ) : ZMod (p ^ n)) =
      padicQuotientLevelMap p m (k : ZMod (p ^ m)) := by
  simp only [padicQuotientLevelMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  apply congrArg (ratCirclePrimaryEquivPadicQuotient p)
  apply Subtype.ext
  simp only [ZMod.toRatCirclePrimaryComponent_coe,
    ZMod.toRatAddCircle_natCast_div_mul _ (pow_dvd_pow p h)]

/-- The order-`p ^ n` cyclic level is the subgroup killed by `p ^ n`. -/
theorem range_padicQuotientLevelMap (n : ℕ) :
    (padicQuotientLevelMap p n).range =
      AddSubgroup.torsionBy (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ((p : ℤ) ^ n) := by
  rw [padicQuotientLevelMap, AddMonoidHom.range_comp,
    ZMod.range_toRatCirclePrimaryComponent, Int.natCast_pow]
  rw [AddSubgroup.map_equiv_eq_comap_symm']
  ext x
  simp [← map_zsmul]

/-- The p-adic quotient is a p-primary torsion group. -/
theorem isAddPGroup_padicQuotient :
    IsAddPGroup p (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) :=
  (AddCommGroup.primaryComponent.isAddPGroup (AddCircle (1 : ℚ)) p).of_equiv
    (ratCirclePrimaryEquivPadicQuotient p)

/-- Each element of the p-adic quotient belongs to a finite cyclic level. -/
theorem exists_padicQuotientLevelMap_eq (x : ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) :
    ∃ (n : ℕ) (a : ZMod (p ^ n)), padicQuotientLevelMap p n a = x := by
  obtain ⟨n, hn⟩ := isAddPGroup_padicQuotient p x
  refine ⟨n, ?_⟩
  have hx := (AddSubgroup.torsionBy.nsmul_iff).mpr hn
  rwa [Int.natCast_pow, ← range_padicQuotientLevelMap, AddMonoidHom.mem_range] at hx

/-- The cyclic parametrization identifies the residue group with the subgroup killed by
`p ^ n`. -/
noncomputable def padicQuotientLevelEquiv (n : ℕ) :
    ZMod (p ^ n) ≃+ AddSubgroup.torsionBy (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]))
      ((p : ℤ) ^ n) :=
  (AddMonoidHom.ofInjective (padicQuotientLevelMap_injective p n)).trans
    (AddEquiv.addSubgroupCongr (range_padicQuotientLevelMap p n))

/-- The cyclic equivalence is the cyclic parametrization on underlying elements. -/
@[simp]
theorem padicQuotientLevelEquiv_apply_coe (n : ℕ) (a : ZMod (p ^ n)) :
    (padicQuotientLevelEquiv p n a : ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) =
      padicQuotientLevelMap p n a := by
  rfl

end TauCeti
