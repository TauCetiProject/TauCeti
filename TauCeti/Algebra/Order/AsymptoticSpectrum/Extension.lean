/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.Cancellation

/-!
# Extending a Strassen preorder by one inequality

Given a relation `le` and elements `a` and `b`, the relation `extendLE le a b` puts `x ≤' y` when
`x + s * b ≤ y + s * a` for some `s`. When `le` is a Strassen preorder, the extension contains
`le` and makes `a ≤' b`. If `le` is a closed Strassen preorder (it contains its asymptotic
preorder) and `b` is not below `a`, then `extendLE le a b` is again a Strassen preorder: the only
field that needs an argument is that the natural numbers stay ordered as in `ℕ`, and it follows
from additive and multiplicative cancellation in the closed preorder `le`.

This is the step by which a Strassen preorder that is not total can be enlarged, and so the
reason a maximal Strassen preorder is total; with Zorn's lemma it leads to Strassen's duality
theorem.

## Main definitions

* `TauCeti.extendLE le a b`: the extension of `le` by the inequality `a ≤ b`.

## Main results

* `TauCeti.extendLE_of_le`: the extension contains `le`.
* `TauCeti.extendLE_self`: in the extension, `a ≤' b`.
* `TauCeti.isStrassenPreorder_extendLE`: the extension of a closed Strassen preorder by `a ≤ b`,
  where `b` is not below `a`, is a Strassen preorder.

## References

* J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*, PhD thesis,
  University of Amsterdam, 2018, Lemmas 2.5–2.7.
* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
-/

public section

namespace TauCeti

variable {R : Type*} [Add R] [Mul R] {le : R → R → Prop}

/-- The extension of `le` by the inequality `a ≤ b`: `x` is below `y` when
`x + s * b ≤ y + s * a` for some `s`. -/
def extendLE (le : R → R → Prop) (a b x y : R) : Prop :=
  ∃ s, le (x + s * b) (y + s * a)

/-- The defining property of the extension of `le` by `a ≤ b`. -/
theorem extendLE_iff {a b x y : R} : extendLE le a b x y ↔ ∃ s, le (x + s * b) (y + s * a) :=
  Iff.rfl

variable [Zero R] [One R] (hP : IsStrassenPreorder le)
include hP

/-- The extension of a Strassen preorder, read in its classes. -/
theorem extendLE_iff_toClasses {a b x y : R} :
    extendLE le a b x y ↔ ∃ s : hP.Classes,
      hP.toClasses x + s * hP.toClasses b ≤ hP.toClasses y + s * hP.toClasses a := by
  refine ⟨fun ⟨s, h⟩ => ⟨hP.toClasses s, ?_⟩, fun ⟨s, h⟩ => ?_⟩
  · simpa only [IsStrassenPreorder.toClasses_add, IsStrassenPreorder.toClasses_mul] using
      hP.toClasses_le_toClasses.2 h
  · obtain ⟨s, rfl⟩ := hP.toClasses_surjective s
    refine ⟨s, hP.toClasses_le_toClasses.1 ?_⟩
    simpa only [IsStrassenPreorder.toClasses_add, IsStrassenPreorder.toClasses_mul] using h

/-- The extension of a Strassen preorder `le` by `a ≤ b` contains `le`. -/
theorem extendLE_of_le {a b x y : R} (h : le x y) : extendLE le a b x y :=
  (extendLE_iff_toClasses hP).2 ⟨0, by simpa using h⟩

/-- In the extension of a Strassen preorder by `a ≤ b`, `a` is below `b`. -/
theorem extendLE_self {a b : R} : extendLE le a b a b :=
  (extendLE_iff_toClasses hP).2 ⟨1, by rw [one_mul, one_mul, add_comm]⟩

/-- The extension of a Strassen preorder contains its equivalence. -/
private theorem antisymmRel_extendLE_of_antisymmRel {a b x y : R} (h : AntisymmRel le x y) :
    AntisymmRel (extendLE le a b) x y :=
  ⟨extendLE_of_le hP h.1, extendLE_of_le hP h.2⟩

/-- The extension of a Strassen preorder is transitive: the witnesses add. -/
private theorem extendLE_trans {a b x y z : R} (hxy : extendLE le a b x y)
    (hyz : extendLE le a b y z) : extendLE le a b x z := by
  rw [extendLE_iff_toClasses hP] at *
  obtain ⟨s, hs⟩ := hxy
  obtain ⟨t, ht⟩ := hyz
  refine ⟨s + t, ?_⟩
  calc hP.toClasses x + (s + t) * hP.toClasses b
      = (hP.toClasses x + s * hP.toClasses b) + t * hP.toClasses b := by ring
    _ ≤ (hP.toClasses y + s * hP.toClasses a) + t * hP.toClasses b :=
      _root_.add_le_add hs le_rfl
    _ = (hP.toClasses y + t * hP.toClasses b) + s * hP.toClasses a := by ring
    _ ≤ (hP.toClasses z + t * hP.toClasses a) + s * hP.toClasses a :=
      _root_.add_le_add ht le_rfl
    _ = hP.toClasses z + (s + t) * hP.toClasses a := by ring

/-- In the extension of a closed Strassen preorder `le` by `a ≤ b`, where `b` is not below `a`,
the natural numbers are ordered as in `ℕ`. -/
private theorem extendLE_unaryCast_iff (hc : ∀ x y, asympLE le x y → le x y) {a b : R}
    (hba : ¬ le b a) (m n : ℕ) :
    extendLE le a b (Nat.unaryCast m) (Nat.unaryCast n) ↔ m ≤ n := by
  refine ⟨fun h => ?_, fun h => extendLE_of_le hP ((hP.unaryCast_le_iff m n).2 h)⟩
  rw [extendLE_iff_toClasses hP] at h
  obtain ⟨s, h⟩ := h
  simp only [IsStrassenPreorder.toClasses_unaryCast] at h
  by_contra! hnm
  -- Write `m = n + (k + 1)`; cancelling `n` gives `k + 1 + s * b ≤ s * a`.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  have h₁ : ((k + 1 : ℕ) : hP.Classes) + s * hP.toClasses b ≤ s * hP.toClasses a := by
    refine hP.classes_le_of_add_le_add_right hc (z := (n : hP.Classes)) ?_
    calc ((k + 1 : ℕ) : hP.Classes) + s * hP.toClasses b + n
        = ((n + k + 1 : ℕ) : hP.Classes) + s * hP.toClasses b := by push_cast; ring
      _ ≤ n + s * hP.toClasses a := h
      _ = s * hP.toClasses a + n := add_comm _ _
  have h₂ : s * hP.toClasses b ≤ s * hP.toClasses a :=
    (le_add_of_nonneg_left (hP.zero_le _)).trans h₁
  -- `s ≠ 0`, since otherwise `k + 1 ≤ 0`; cancelling `s` gives `b ≤ a`.
  have hs : s ≠ 0 := by
    rintro rfl
    simp only [zero_mul, add_zero] at h₁
    exact (Nat.cast_ne_zero.2 k.succ_ne_zero) (le_antisymm h₁ (hP.zero_le _))
  refine hba (hP.toClasses_le_toClasses.1 (hP.classes_le_of_mul_le_mul_right hc (z := s) ?_ hs))
  rw [mul_comm _ s, mul_comm _ s]
  exact h₂

/-- The extension of a closed Strassen preorder `le` by `a ≤ b`, where `b` is not below `a`, is a
Strassen preorder. -/
theorem isStrassenPreorder_extendLE (hc : ∀ x y, asympLE le x y → le x y) {a b : R}
    (hba : ¬ le b a) : IsStrassenPreorder (extendLE le a b) where
  refl_le x := extendLE_of_le hP (hP.refl_le x)
  trans_le _ _ _ := extendLE_trans hP
  add_comm_le x y := extendLE_of_le hP (hP.add_comm_le x y)
  add_assoc_equiv x y z := antisymmRel_extendLE_of_antisymmRel hP (hP.add_assoc_equiv x y z)
  zero_add_equiv x := antisymmRel_extendLE_of_antisymmRel hP (hP.zero_add_equiv x)
  mul_comm_le x y := extendLE_of_le hP (hP.mul_comm_le x y)
  mul_assoc_equiv x y z := antisymmRel_extendLE_of_antisymmRel hP (hP.mul_assoc_equiv x y z)
  one_mul_equiv x := antisymmRel_extendLE_of_antisymmRel hP (hP.one_mul_equiv x)
  zero_mul_equiv x := antisymmRel_extendLE_of_antisymmRel hP (hP.zero_mul_equiv x)
  mul_add_equiv x y z := antisymmRel_extendLE_of_antisymmRel hP (hP.mul_add_equiv x y z)
  add_right_mono x y z h := by
    rw [extendLE_iff_toClasses hP] at *
    obtain ⟨s, h⟩ := h
    refine ⟨s, ?_⟩
    simp only [IsStrassenPreorder.toClasses_add]
    calc hP.toClasses x + hP.toClasses z + s * hP.toClasses b
        = (hP.toClasses x + s * hP.toClasses b) + hP.toClasses z := by ring
      _ ≤ (hP.toClasses y + s * hP.toClasses a) + hP.toClasses z := _root_.add_le_add h le_rfl
      _ = hP.toClasses y + hP.toClasses z + s * hP.toClasses a := by ring
  mul_right_mono x y z h := by
    rw [extendLE_iff_toClasses hP] at *
    obtain ⟨s, h⟩ := h
    refine ⟨s * hP.toClasses z, ?_⟩
    simp only [IsStrassenPreorder.toClasses_mul]
    calc hP.toClasses x * hP.toClasses z + s * hP.toClasses z * hP.toClasses b
        = (hP.toClasses x + s * hP.toClasses b) * hP.toClasses z := by ring
      _ ≤ (hP.toClasses y + s * hP.toClasses a) * hP.toClasses z :=
        mul_le_mul_of_nonneg_right h (hP.zero_le _)
      _ = hP.toClasses y * hP.toClasses z + s * hP.toClasses z * hP.toClasses a := by ring
  unaryCast_le_iff := extendLE_unaryCast_iff hP hc hba
  exists_le_unaryCast_mul x y hy := by
    obtain ⟨r, hr⟩ := hP.exists_le_unaryCast_mul x y fun h => hy (extendLE_of_le hP h)
    exact ⟨r, extendLE_of_le hP hr⟩

omit hP in
/-- A maximal Strassen preorder compares every pair of elements. -/
theorem IsStrassenPreorder.total_of_maximal (hm : Maximal IsStrassenPreorder le) :
    Std.Total le := by
  constructor
  intro a b
  refine or_iff_not_imp_right.mpr fun hba => ?_
  have he := isStrassenPreorder_extendLE hm.1
    (IsStrassenPreorder.asympLE_eq_of_maximal hm).le hba
  exact hm.2 he (fun _ _ => extendLE_of_le hm.1) a b (extendLE_self hm.1)

end TauCeti
