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

* `TauCeti.ratCirclePrimaryEquivPadicQuotient_toRatCirclePrimaryComponent`: the image of the
  canonical cyclic element.

* `TauCeti.ratCirclePrimaryEquivPadicQuotient_apply` and
  `TauCeti.ratCirclePrimaryEquivPadicQuotient_symm_mk`: forward and inverse equations on rational
  representatives whose classes in `ℚ/ℤ` belong to `ratCirclePrimaryComponent p`. For arbitrary
  rational classes, use `ratCircleToPadicQuotient_coe`.

* `TauCeti.padicQuotientLevel`: the cyclic parametrization of the subgroup killed by a power of p.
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

/-- On a rational representative whose class belongs to `ratCirclePrimaryComponent p`, the
equivalence sends its class in the primary component of `ℚ/ℤ` to its class in `ℚ_p/ℤ_p`. -/
theorem ratCirclePrimaryEquivPadicQuotient_apply (q : ℚ)
    (hq : (q : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent p) :
    ratCirclePrimaryEquivPadicQuotient p ⟨q, hq⟩ =
      Submodule.Quotient.mk (q : ℚ_[p]) := by
  calc
    _ = ((ratCircleToPadicQuotient p).comp (ratCirclePrimaryComponent p).subtype) ⟨q, hq⟩ :=
      AddEquiv.ofBijective_apply _ _ _
    _ = _ := by
      rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply]
      exact ratCircleToPadicQuotient_coe p q

/-- The comparison sends the canonical cyclic element to its order-`p` p-adic class. -/
theorem ratCirclePrimaryEquivPadicQuotient_toRatCirclePrimaryComponent (a : ZMod p) :
    ratCirclePrimaryEquivPadicQuotient p (ZMod.toRatCirclePrimaryComponent p a) =
      Submodule.Quotient.mk ((a.val : ℚ_[p]) / p) := by
  have hq : (((a.val : ℚ) / p : ℚ) : AddCircle (1 : ℚ)) ∈
      ratCirclePrimaryComponent p := by
    rw [← ZMod.toRatAddCircle_apply]
    simpa only [ZMod.toRatCirclePrimaryComponent_coe] using
      (ZMod.toRatCirclePrimaryComponent p a).property
  have h : ZMod.toRatCirclePrimaryComponent p a = ⟨_, hq⟩ :=
    Subtype.ext (by rw [ZMod.toRatCirclePrimaryComponent_coe, ZMod.toRatAddCircle_apply])
  rw [h, ratCirclePrimaryEquivPadicQuotient_apply]
  simp only [Rat.cast_div, Rat.cast_natCast]

/-- The inverse equivalence sends a primary rational representative back to its class in
the primary component of `ℚ/ℤ`. -/
theorem ratCirclePrimaryEquivPadicQuotient_symm_mk (q : ℚ)
    (hq : (q : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent p) :
    (ratCirclePrimaryEquivPadicQuotient p).symm
      (Submodule.Quotient.mk (q : ℚ_[p])) = ⟨q, hq⟩ := by
  apply (ratCirclePrimaryEquivPadicQuotient p).injective
  rw [AddEquiv.apply_symm_apply, ratCirclePrimaryEquivPadicQuotient_apply]

/-- The cyclic subgroup of order `p ^ n` in the p-adic quotient, parametrized by residue
classes modulo `p ^ n`. -/
noncomputable def padicQuotientLevel (n : ℕ) :
    ZMod (p ^ n) →+ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]) :=
  (ratCirclePrimaryEquivPadicQuotient p).toAddMonoidHom.comp
    ((ZMod.toRatAddCircle (p ^ n)).codRestrict (ratCirclePrimaryComponent p) fun a ↦
      AddCommGroup.mem_primaryComponent.mpr ⟨n, by rw [← map_nsmul]; simp⟩)

/-- The cyclic parametrization sends a natural residue to its fraction in the quotient. -/
@[simp]
theorem padicQuotientLevel_natCast (n k : ℕ) :
    padicQuotientLevel p n (k : ZMod (p ^ n)) =
      Submodule.Quotient.mk ((k : ℚ_[p]) / (p : ℚ_[p]) ^ n) := by
  rw [padicQuotientLevel, AddMonoidHom.comp_apply, AddMonoidHom.codRestrict_apply]
  -- The restricted rational-circle map retains the representative k / p^n.
  have h : (((k : ℚ) / (p : ℚ) ^ n : ℚ) : AddCircle (1 : ℚ)) ∈
      ratCirclePrimaryComponent p := by
    rw [← Nat.cast_pow, ← ZMod.toRatAddCircle_natCast]
    exact AddCommGroup.mem_primaryComponent.mpr ⟨n, by rw [← map_nsmul]; simp⟩
  have he : (⟨ZMod.toRatAddCircle (p ^ n) (k : ZMod (p ^ n)), by simpa using h⟩ :
      ratCirclePrimaryComponent p) = ⟨_, h⟩ := Subtype.ext (by simp)
  rw [AddEquiv.coe_toAddMonoidHom, he, ratCirclePrimaryEquivPadicQuotient_apply]
  simp

/-- The cyclic parametrization is injective. -/
theorem padicQuotientLevel_injective (n : ℕ) :
    Function.Injective (padicQuotientLevel p n) := by
  rw [padicQuotientLevel]
  intro x y h
  exact ZMod.toRatAddCircle_injective (p ^ n)
    (congrArg Subtype.val ((ratCirclePrimaryEquivPadicQuotient p).injective h))

/-- Inclusion of cyclic levels multiplies the residue by the ratio of the moduli. -/
theorem padicQuotientLevel_natCast_div_mul {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    padicQuotientLevel p n ((p ^ n / p ^ m * k : ℕ) : ZMod (p ^ n)) =
      padicQuotientLevel p m (k : ZMod (p ^ m)) := by
  simp only [padicQuotientLevel, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddMonoidHom.codRestrict_apply]
  exact congrArg (ratCirclePrimaryEquivPadicQuotient p) (Subtype.ext
    (ZMod.toRatAddCircle_natCast_div_mul (p ^ m) (pow_dvd_pow p h) k))

/-- The order-`p ^ n` cyclic level is the subgroup killed by `p ^ n`. -/
theorem padicQuotientLevel_range (n : ℕ) :
    (padicQuotientLevel p n).range =
      AddSubgroup.torsionBy (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ((p ^ n : ℕ) : ℤ) := by
  ext x
  rw [AddMonoidHom.mem_range, AddSubgroup.torsionBy.nsmul_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rw [← map_nsmul]
    simp
  · intro hx
    let y := (ratCirclePrimaryEquivPadicQuotient p).symm x
    have hy : p ^ n • y = 0 := by
      simp [y, ← map_nsmul, hx]
    obtain ⟨a, ha⟩ := ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero (p ^ n)
      (congrArg Subtype.val hy)
    refine ⟨a, ?_⟩
    rw [padicQuotientLevel, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    exact (congrArg (ratCirclePrimaryEquivPadicQuotient p) (Subtype.ext ha)).trans
      ((ratCirclePrimaryEquivPadicQuotient p).apply_symm_apply x)

/-- The p-adic quotient is a p-primary torsion group. -/
theorem isAddPGroup_padicQuotient :
    IsAddPGroup p (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) :=
  (AddCommGroup.primaryComponent.isAddPGroup (AddCircle (1 : ℚ)) p).of_equiv
    (ratCirclePrimaryEquivPadicQuotient p)

/-- Each element of the p-adic quotient belongs to a finite cyclic level. -/
theorem exists_padicQuotientLevel_eq (x : ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) :
    ∃ (n : ℕ) (a : ZMod (p ^ n)), padicQuotientLevel p n a = x := by
  obtain ⟨n, hn⟩ := isAddPGroup_padicQuotient p x
  refine ⟨n, ?_⟩
  have hx := (AddSubgroup.torsionBy.nsmul_iff).mpr hn
  rwa [← padicQuotientLevel_range, AddMonoidHom.mem_range] at hx

end TauCeti
