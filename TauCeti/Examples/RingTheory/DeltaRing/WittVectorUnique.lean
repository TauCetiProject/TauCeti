/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.DeltaRing.WittVectorUnique

/-!
# Checks for perfect `δ`-rings and Witt vectors

Checks for `TauCeti.instUniqueDeltaRingWittVector` (PrismaticCohomology §0.65):

* for `k = 𝔽_p`, the unique `δ`-structure on `W(𝔽_p) = ℤ_p` has identity Frobenius;
* every ring endomorphism of `W(k)`, for `k` perfect of characteristic `p`, is a `δ`-map;
* `ℚ` with the identity Frobenius is a perfect `δ`-ring which is not `p`-adically separated, and
  `ℚ / p = 0`: without completeness, reduction modulo `p` cannot recover a perfect `δ`-ring.
-/

public section

noncomputable section

namespace TauCeti.Examples.WittVectorUnique

open DeltaRing

variable (p : ℕ) [Fact p.Prime]

/-- For `k = 𝔽_p`, every `δ`-structure on `W(𝔽_p)` has identity Frobenius. -/
example (d : DeltaRing p (WittVector p (ZMod p))) :
    @frobenius p _ _ _ d = RingHom.id _ := by
  rw [frobenius_wittVector_eq]
  exact RingHom.ext (WittVector.frobenius_zmodp p)

/-- Every ring endomorphism of `W(k)` is a `δ`-map, for `k` perfect of characteristic `p`. -/
example {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
    (f : WittVector p k →+* WittVector p k) : IsDeltaMap p f :=
  isDeltaMap_wittVector f

/-- On `ℚ` the identity is a Frobenius lift, since `p` is a unit. -/
theorem isFrobeniusLift_id_rat : IsFrobeniusLift p (RingHom.id ℚ) :=
  ⟨fun x ↦ ⟨(x - x ^ p) / p, by
    have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    simp [mul_div_cancel₀ _ this]⟩⟩

/-- The `δ`-structure on `ℚ` whose Frobenius is the identity. -/
@[instance_reducible]
def deltaRingRat : DeltaRing p ℚ :=
  ofFrobeniusLift (IsRegular.of_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    (RingHom.id ℚ) (isFrobeniusLift_id_rat p)

/-- `ℚ` with the identity Frobenius is a perfect `δ`-ring. -/
example : @IsPerfect p ℚ _ _ (deltaRingRat p) := by
  let := deltaRingRat p
  rw [isPerfect_iff, deltaRingRat, frobenius_ofFrobeniusLift]
  exact Function.bijective_id

/-- `ℚ / p = 0`. -/
example : Subsingleton (ℚ ⧸ Ideal.span {(p : ℚ)}) := by
  rw [Ideal.span_singleton_eq_top.2
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  infer_instance

/-- `ℚ` is not `p`-adically separated, hence not `p`-adically complete. -/
example : ¬ IsHausdorff (Ideal.span {(p : ℚ)}) ℚ := by
  intro h
  have htop : Ideal.span {(p : ℚ)} = ⊤ := Ideal.span_singleton_eq_top.2
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  have := (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : ℚ)}) (x := (1 : ℚ)) (y := 0)).2
    fun n ↦ by simp [SModEq.sub_mem, htop, Ideal.top_pow]
  exact one_ne_zero this

end TauCeti.Examples.WittVectorUnique
