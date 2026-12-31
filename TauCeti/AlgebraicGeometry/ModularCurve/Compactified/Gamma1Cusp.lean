/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.Data.ZMod.Units
import TauCeti.Algebra.Group.Subgroup.ZPowers
import Mathlib.Tactic.LinearCombination

/-!
# Cyclotomic orbits of Γ₁ cusp labels

Write the level as `m * d`. On the smooth locus of the split `d`-gon in characteristic
zero, write a marked point as `(ζ_(md)^a, b)`. The component index `b` generates `ℤ/d`,
and the exponent `a` is a unit modulo `m`. Rotations add multiples of `m * b` to `a`,
and inversion negates both coordinates. We compute the resulting equivalence on labels
and the cyclotomic Galois orbits of the quotient.

The class of `b` up to sign determines the orbit. For `d > 2`, choosing its representative
identifies the fibre with the Galois group of the m-th cyclotomic field. In small levels
we distinguish fixed points of inversion before taking the quotient. These are calculations
on the generic labels only and do not assert representability of a boundary stratum.

See B. Conrad, *Arithmetic moduli of generalized elliptic curves*, §4.3, especially
Theorem 4.3.4. We index orbits by units modulo sign, with the primitive root varying
within an orbit.
-/

public section

namespace TauCeti.AlgebraicGeometry.Gamma1Cusp

open IsCyclotomicExtension.Rat

/-- Generic labels on the `d`-gon at level `m * d`, modulo simultaneous inversion. -/
abbrev Label (m d : ℕ) :=
  ((ZMod m)ˣ × (ZMod d)ˣ) ⧸ Subgroup.zpowers ((-1 : (ZMod m)ˣ), (-1 : (ZMod d)ˣ))

variable {m d : ℕ}

/-- Two reduced labels agree precisely up to a common sign. -/
theorem mk_eq_mk_iff {r s : (ZMod m)ˣ} {b c : (ZMod d)ˣ} :
    (QuotientGroup.mk (r, b) : Label m d) = QuotientGroup.mk (s, c) ↔
      (s = r ∧ c = b) ∨ (s = -r ∧ c = -b) := by
  rw [QuotientGroup.eq, Subgroup.mem_zpowers_iff_of_sq_eq_one (by simp [Prod.pow_def])]
  simp [inv_mul_eq_iff_eq_mul, Prod.mul_def]

/-- Equality of labels detects exactly a rotation, possibly followed by inversion.
Any step `j` coprime to `d` generates all rotations, in particular any lift of `b`. -/
theorem mk_eq_mk_iff_exists_modEq {r s : (ZMod m)ˣ} {b c : (ZMod d)ˣ}
    {a a' j : ℤ} (ha : (a : ZMod m) = r) (ha' : (a' : ZMod m) = s)
    (hj : IsCoprime j (d : ℤ)) :
    (QuotientGroup.mk (r, b) : Label m d) = QuotientGroup.mk (s, c) ↔
      (c = b ∧ ∃ k : ℤ, a + m * j * k ≡ a' [ZMOD (m : ℤ) * d]) ∨
      (c = -b ∧ ∃ k : ℤ, a + m * j * k ≡ -a' [ZMOD (m : ℤ) * d]) := by
  have rot (x : ℤ) : (x : ZMod m) = r ↔
      ∃ k : ℤ, a + m * j * k ≡ x [ZMOD (m : ℤ) * d] := by
    rw [← ha, eq_comm, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    obtain ⟨u, v, huv⟩ := hj
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨u * t, Int.modEq_iff_dvd.mpr ⟨v * t, ?_⟩⟩
      linear_combination ht - m * t * huv
    · rintro ⟨k, hk⟩
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hk
      exact ⟨j * k + d * t, by linear_combination ht⟩
  simp only [mk_eq_mk_iff, ← rot, Int.cast_neg, ha', ← Units.val_neg, Units.val_inj,
    neg_eq_iff_eq_neg, and_comm]

/-- Inversion fixes a reduced pair precisely at the four exceptional factorizations
of the level, including the 2-gon at level four. -/
theorem neg_pair_eq_iff (r : (ZMod m)ˣ) (b : (ZMod d)ˣ) :
    (-r, -b) = (r, b) ↔ (m = 1 ∨ m = 2) ∧ (d = 1 ∨ d = 2) := by
  simp only [Prod.mk.injEq, ← neg_one_mul r, ← neg_one_mul b, mul_eq_right,
    Units.ext_iff, Units.coe_neg_one, Units.val_one, ZMod.neg_one_eq_one_iff]

/-- The component index forgets the root exponent and retains the polygon generator
up to sign. -/
def component (m d : ℕ) : Label m d →* (ZMod d)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod d)ˣ) :=
  QuotientGroup.map _ _ (MonoidHom.snd _ _)
    (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers _))

@[simp]
theorem component_mk (r : (ZMod m)ˣ) (b : (ZMod d)ˣ) :
    component m d (QuotientGroup.mk (r, b)) = QuotientGroup.mk b := (rfl)

/-- Every unit up to sign occurs as a component index. -/
theorem component_surjective (m d : ℕ) : Function.Surjective (component m d) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | _ b => exact ⟨QuotientGroup.mk (1, b), component_mk _ _⟩

/-- The number of generic labels is half the product of the two totients whenever
simultaneous inversion is free. -/
theorem two_mul_card_label (m d : ℕ) [NeZero m] [NeZero d] (h : 2 < m ∨ 2 < d) :
    2 * Nat.card (Label m d) = m.totient * d.totient := by
  have hne : ((-1 : (ZMod m)ˣ), (-1 : (ZMod d)ˣ)) ≠ 1 := by
    intro he
    have := (neg_pair_eq_iff (1 : (ZMod m)ˣ) (1 : (ZMod d)ˣ)).mp he
    omega
  have ho := orderOf_eq_prime (p := 2) (by simp [Prod.pow_def]) hne
  rw [mul_comm, ← ho, ← Nat.card_zpowers, Label,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup, Nat.card_prod]
  simp [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

variable (m d) (K : Type*) [Field K] [NumberField K] [NeZero m]
  [IsCyclotomicExtension {m} ℚ K]

/-- Translation by this label acts by the cyclotomic character on the root exponent. -/
noncomputable def galoisTranslation : Gal(K/ℚ) →* Label m d :=
  (QuotientGroup.mk' _).comp ((galEquivZMod m K).toMonoidHom.prod 1)

theorem galoisTranslation_apply (σ : Gal(K/ℚ)) :
    galoisTranslation m d K σ = QuotientGroup.mk (galEquivZMod m K σ, 1) := (rfl)

@[simp]
theorem galoisTranslation_mul_mk (σ : Gal(K/ℚ)) (r : (ZMod m)ˣ) (b : (ZMod d)ˣ) :
    galoisTranslation m d K σ * QuotientGroup.mk (r, b) =
      QuotientGroup.mk (galEquivZMod m K σ * r, b) := by
  rw [galoisTranslation_apply, ← QuotientGroup.mk_mul]
  simp [Prod.mul_def]

/-- The fibres of the component map are precisely the cyclotomic Galois orbits. -/
theorem component_eq_iff_exists_galoisTranslation (x y : Label m d) :
    component m d x = component m d y ↔ ∃ σ : Gal(K/ℚ), galoisTranslation m d K σ * x = y := by
  induction x using QuotientGroup.induction_on with
  | _ p =>
    obtain ⟨r, b⟩ := p
    induction y using QuotientGroup.induction_on with
    | _ q =>
      obtain ⟨s, c⟩ := q
      rw [component_mk, component_mk, QuotientGroup.eq, Subgroup.mem_zpowers_neg_one_iff]
      simp only [inv_mul_eq_iff_eq_mul, mul_one, mul_neg_one, galoisTranslation_mul_mk]
      constructor
      · rintro (rfl | rfl)
        · refine ⟨(galEquivZMod m K).symm (s / r), ?_⟩
          simp
        · refine ⟨(galEquivZMod m K).symm (-s / r), ?_⟩
          simp [mk_eq_mk_iff]
      · rintro ⟨σ, h⟩
        exact (mk_eq_mk_iff.mp h).imp And.right And.right

/-- A Galois element fixes a label exactly when its exponent is one, or it has
exponent minus one and inversion fixes the polygon generator. -/
theorem galoisTranslation_mul_eq_self_iff (σ : Gal(K/ℚ)) (x : Label m d) :
    galoisTranslation m d K σ * x = x ↔
      σ = 1 ∨ (galEquivZMod m K σ = -1 ∧ (d = 1 ∨ d = 2)) := by
  induction x using QuotientGroup.induction_on with
  | _ p =>
    obtain ⟨r, b⟩ := p
    have hb : b = -b ↔ d = 1 ∨ d = 2 := by
      rw [eq_comm, ← neg_one_mul b, mul_eq_right, Units.ext_iff, Units.coe_neg_one,
        Units.val_one, ZMod.neg_one_eq_one_iff]
    simp [galoisTranslation_mul_mk, mk_eq_mk_iff, hb, ← neg_mul, eq_comm (a := r),
      mul_eq_right, neg_eq_iff_eq_neg]

/-- Choosing a polygon generator above a component identifies its labels with
the cyclotomic Galois group when the polygon has more than two sides. -/
noncomputable def galEquivFiber (hd : 2 < d) (b : (ZMod d)ˣ) :
    Gal(K/ℚ) ≃ {x : Label m d // component m d x = QuotientGroup.mk b} :=
  Equiv.ofBijective (fun σ ↦ ⟨galoisTranslation m d K σ * QuotientGroup.mk (1, b),
    by simp⟩) <| by
    constructor
    · intro σ τ h
      have he := congrArg Subtype.val h
      simp only [galoisTranslation_mul_mk, mul_one, mk_eq_mk_iff] at he
      rcases he with ⟨he, _⟩ | ⟨_, hb⟩
      · exact (galEquivZMod m K).injective he.symm
      · have : Fact (2 < d) := ⟨hd⟩
        rw [eq_comm, ← neg_one_mul b, mul_eq_right] at hb
        exact (ZMod.neg_one_ne_one (congrArg Units.val hb)).elim
    · rintro ⟨x, hx⟩
      obtain ⟨σ, hσ⟩ := (component_eq_iff_exists_galoisTranslation m d K
        (QuotientGroup.mk (1, b)) x).mp (by rw [component_mk, hx])
      exact ⟨σ, Subtype.ext hσ⟩

@[simp]
theorem galEquivFiber_apply (hd : 2 < d) (b : (ZMod d)ˣ) (σ : Gal(K/ℚ)) :
    (galEquivFiber m d K hd b σ).val = QuotientGroup.mk (galEquivZMod m K σ, b) := by
  simp [galEquivFiber]

end TauCeti.AlgebraicGeometry.Gamma1Cusp
