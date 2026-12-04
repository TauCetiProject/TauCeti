/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.RingTheory.DeltaRing.MonoidAlgebra
public import TauCeti.RingTheory.DeltaRing.PadicInt
public import TauCeti.RingTheory.DeltaRing.Torsion

/-!
# Checks for `p`-torsion in `δ`-rings

A `δ`-ring is `p`-torsion-free if its Frobenius is injective, and also if it is reduced
(`TauCeti.DeltaRing.isRegular_natCast_of_injective_frobenius`,
`TauCeti.DeltaRing.isRegular_natCast_of_isReduced`). Neither hypothesis implies the other
(Bhatt and Scholze, Remark 2.29):

* `A = ℤ_p[x]/(x^p − 1)`, here the group algebra `ℤ_p[C_p]` with `φ(x) = x^p`, is reduced (it
  embeds in `ℚ_p[C_p]`, which is semisimple by Maschke's theorem), but `φ(x − 1) = 0`;
* `B = ℤ_p[x]/(x^2)`, here `ℤ_p ⊕ ℤ_p ε` with `φ(a + bε) = a + pbε` (so `φ(ε) = pε`), has
  injective Frobenius but `ε ≠ 0` and `ε^2 = 0`.
-/

public section

noncomputable section

namespace TauCeti.Examples.DeltaRingTorsion

open DeltaRing

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### `ℤ_p[C_p]`: reduced, Frobenius not injective -/

/-- The cyclic group `C_p`, written multiplicatively. -/
abbrev Cp : Type := Multiplicative (ZMod p)

/-- `p` is a nonzerodivisor of `ℤ_p`. -/
theorem isRegular_natCast_padicInt : IsRegular (p : ℤ_[p]) :=
  IsRegular.of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero)

/-- The `δ`-structure on `ℤ_p[C_p]` with `φ(g) = g ^ p`. -/
@[instance_reducible]
def deltaRingGroupAlgebra : DeltaRing p (MonoidAlgebra ℤ_[p] (Cp p)) :=
  monoidAlgebra (Cp p) (isRegular_natCast_padicInt p)

/-- `ℤ_p[C_p] → ℚ_p[C_p]` is injective. -/
theorem mapRingHom_injective :
    Function.Injective (MonoidAlgebra.mapRingHom (Cp p) (algebraMap ℤ_[p] ℚ_[p])) := by
  intro x y h
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ ?_)
  have := congrArg (·.coeff m) h
  simp only [MonoidAlgebra.coeff_mapRingHom] at this
  exact IsFractionRing.injective ℤ_[p] ℚ_[p] this

/-- **`ℤ_p[C_p]` is reduced**: it embeds in `ℚ_p[C_p]`, a commutative semisimple ring. -/
theorem isReduced_groupAlgebra : IsReduced (MonoidAlgebra ℤ_[p] (Cp p)) := by
  have : NeZero (Nat.card (Cp p) : ℚ_[p]) :=
    ⟨by simp [Nat.card_eq_fintype_card, hp.out.ne_zero]⟩
  exact isReduced_of_injective _ (mapRingHom_injective p)

/-- The generator `x` of `C_p` in `ℤ_p[C_p]`. -/
abbrev x : MonoidAlgebra ℤ_[p] (Cp p) := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

theorem x_ne_one : x p ≠ 1 := by
  intro h
  have := congrArg (·.coeff (Multiplicative.ofAdd 1)) h
  have h1 : Multiplicative.ofAdd (1 : ZMod p) ≠ 1 := by
    rw [Ne, ofAdd_eq_one]
    exact one_ne_zero
  simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, h1] at this

/-- `φ(x) = x ^ p = 1` in `ℤ_p[C_p]`. -/
theorem frobenius_x : @frobenius p _ _ _ (deltaRingGroupAlgebra p) (x p) = 1 := by
  let := deltaRingGroupAlgebra p
  rw [frobenius_monoidAlgebra_single (delta_single_monoidAlgebra _), ← ofAdd_nsmul,
    nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero, map_one, MonoidAlgebra.one_def]

/-- **`φ(x − 1) = 0`** in `ℤ_p[C_p]`, although `x − 1 ≠ 0`. -/
example : @frobenius p _ _ _ (deltaRingGroupAlgebra p) (x p - 1) = 0 ∧ x p - 1 ≠ 0 := by
  let := deltaRingGroupAlgebra p
  exact ⟨by rw [map_sub, frobenius_x, map_one, sub_self], sub_ne_zero.2 (x_ne_one p)⟩

/-- The Frobenius of `ℤ_p[C_p]` is not injective, so it is not a perfect `δ`-ring, although
`ℤ_p[C_p]` is reduced and hence `p`-torsion-free. -/
example : ¬ Function.Injective (@frobenius p _ _ _ (deltaRingGroupAlgebra p)) ∧
    IsRegular (p : MonoidAlgebra ℤ_[p] (Cp p)) := by
  let := deltaRingGroupAlgebra p
  have := isReduced_groupAlgebra p
  refine ⟨fun h ↦ x_ne_one p (h ?_), isRegular_natCast_of_isReduced⟩
  rw [frobenius_x, map_one]

/-! ### `ℤ_p[x]/(x²)`: Frobenius injective, not reduced -/

open TrivSqZeroExt

/-- The ring `ℤ_p[x]/(x²)`, as the square-zero extension `ℤ_p ⊕ ℤ_p ε`. -/
abbrev B : Type := TrivSqZeroExt ℤ_[p] ℤ_[p]

/-- The ring endomorphism `a + bε ↦ a + pbε` of `ℤ_p ⊕ ℤ_p ε`. -/
abbrev φB : B p →+* B p :=
  (TrivSqZeroExt.map ((p : ℤ_[p]) • LinearMap.id)).toRingHom

theorem fst_φB (z : B p) : (φB p z).fst = z.fst :=
  fst_map _ z

theorem snd_φB (z : B p) : (φB p z).snd = p * z.snd :=
  snd_map _ z

/-- `p` is a nonzerodivisor of `ℤ_p ⊕ ℤ_p ε`. -/
theorem isRegular_natCast_B : IsRegular (p : B p) := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have key (z : B p) (hz : (p : B p) * z = 0) : z = 0 := by
    have h1 := congrArg fst hz
    have h2 := congrArg snd hz
    simp only [fst_mul, snd_mul, fst_natCast, snd_natCast, fst_zero, snd_zero] at h1 h2
    simp only [smul_eq_mul, op_smul_eq_mul, zero_mul, add_zero] at h2
    refine TrivSqZeroExt.ext ?_ ?_
    · exact (mul_eq_zero.1 h1).resolve_left hp0
    · exact (mul_eq_zero.1 h2).resolve_left hp0
  exact isRegular_iff_eq_zero_of_mul.2 ⟨key, fun z hz ↦ key z (by rw [mul_comm, hz])⟩

/-- `a + bε ↦ a + pbε` is a Frobenius lift of `ℤ_p ⊕ ℤ_p ε`: modulo `p` it is `a ↦ a`,
`ε ↦ 0`, as is the `p`-th power map. -/
theorem isFrobeniusLift_φB : IsFrobeniusLift p (φB p) := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨c, hc⟩ := (isFrobeniusLift_id_padicInt (p := p)).dvd_sub_pow z.fst
  refine ⟨inl c + inr (z.snd - z.fst ^ (p - 1) * z.snd), TrivSqZeroExt.ext ?_ ?_⟩
  · simp only [fst_sub, fst_φB, fst_pow, fst_mul, fst_natCast, fst_add, fst_inl, fst_inr,
      add_zero]
    exact hc
  · simp only [snd_sub, snd_φB, snd_pow, snd_mul, snd_natCast, fst_natCast, snd_add, snd_inl,
      snd_inr, fst_add, fst_inl, fst_inr, zero_add, smul_eq_mul, nsmul_eq_mul, op_smul_eq_mul,
      zero_mul, add_zero, Nat.pred_eq_sub_one]
    ring

/-- The `δ`-structure on `ℤ_p ⊕ ℤ_p ε` with `φ(ε) = pε`. -/
@[instance_reducible]
def deltaRingB : DeltaRing p (B p) :=
  ofFrobeniusLift (isRegular_natCast_B p) (φB p) (isFrobeniusLift_φB p)

/-- **The Frobenius of `ℤ_p ⊕ ℤ_p ε` is injective**, so it is `p`-torsion-free. -/
example : Function.Injective (@frobenius p _ _ _ (deltaRingB p)) := by
  rw [deltaRingB, frobenius_ofFrobeniusLift]
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  intro z w h
  refine TrivSqZeroExt.ext ?_ ?_
  · simpa only [fst_φB] using congrArg fst h
  · simpa only [snd_φB, mul_right_inj' hp0] using congrArg snd h

/-- **`ℤ_p ⊕ ℤ_p ε` is not reduced**: `ε ≠ 0` but `ε ^ 2 = 0`. -/
example : ¬ IsReduced (B p) := by
  intro h
  have hε : (inr 1 : B p) ^ 2 = 0 := by simp [sq]
  have := h.eq_zero _ ⟨2, hε⟩
  simpa using congrArg snd this

end TauCeti.Examples.DeltaRingTorsion
