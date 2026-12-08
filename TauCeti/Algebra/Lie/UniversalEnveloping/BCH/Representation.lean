/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BCHGroup

/-!
# BCH products under associative representations

Finite exponentiation takes a BCH product to multiplication under an associative
representation which annihilates sufficiently long products of represented Lie elements.
The comparison factors the enveloping representation through the augmentation quotient.
In particular, it applies to operators strictly raising a finite filtration.

Adapted from `Mei/Algebra/Lie/BCH/Exp.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
-/

public section

open scoped Pointwise

attribute [local instance] LieRing.ofAssociativeRing

namespace LieHom

open TauCeti
open TauCeti.UniversalEnvelopingAlgebra
open _root_.UniversalEnvelopingAlgebra (ι lift lift_ι_apply)

variable {L A : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  [Ring A] [Algebra ℚ A]

/-- The associative exponential preserves BCH products if the representation kills all
products of `c + 1` represented Lie elements. -/
theorem exp_map_bch (f : L →ₗ⁅ℚ⁆ A) {c : ℕ}
    (hf : Set.range f ^ (c + 1) ⊆ {0}) (x y : L) :
    IsNilpotent.exp (f (bch x y)) = IsNilpotent.exp (f x) * IsNilpotent.exp (f y) := by
  let J := (HopfIdeal.augmentation ℚ (_root_.UniversalEnvelopingAlgebra ℚ L)).toIdeal
  let ρ := lift ℚ f
  have hι (v : L) : ρ (ι ℚ v) = f v := lift_ι_apply _ f v
  have hrange : ρ '' Set.range (ι ℚ : L →ₗ⁅ℚ⁆ _) = Set.range f := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hι)
  have hker : J ^ (c + 1) ≤ RingHom.ker ρ.toRingHom := by
    rw [augmentation_toIdeal_pow_eq_span_range_ι_pow, Ideal.span_le]
    intro u hu
    apply RingHom.mem_ker.mpr
    apply Set.mem_singleton_iff.mp (hf _)
    rw [← hrange, ← Set.image_pow ρ]
    exact Set.mem_image_of_mem ρ hu
  let q := Ideal.Quotient.liftₐ (J ^ (c + 1)) ρ (fun u hu => RingHom.mem_ker.mp (hker hu))
  let p := LieIdeal.mkQ (LieModule.lowerCentralSeries ℚ L L c)
  have hq (v : L) : q (lowerCentralQuotientι ℚ L c (p v)) = f v := by
    simp only [p, LieIdeal.mkQ_apply, lowerCentralQuotientι_mk]
    exact (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (hι v)
  have h := congrArg q (exp_lowerCentralQuotientι_bch L c (p x) (p y))
  rw [← p.map_bch] at h
  simpa only [map_mul, IsNilpotent.map_exp (isNilpotent_lowerCentralQuotientι ℚ L c _), hq]
    using h

end LieHom
