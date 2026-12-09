/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RepresentationTheory.Continuous.BoundedVectors

/-!
# `G`-bounded vectors: checks

Checks for `ContRepresentation.boundedVectors`.

* In the trivial representation every orbit is a point, so every vector is `G`-bounded.
* Let the infinite cyclic group act on `ℚ_p` through the powers of a unit `c`, so that `n` acts by
  multiplication by `cⁿ`. If `‖c‖ = 1` the action is isometric and every vector is `G`-bounded. For
  `c = p` no nonzero vector is `G`-bounded: `‖p⁻ᵐ x‖ = pᵐ ‖x‖` is unbounded as `m → ∞`. So the
  `G`-bounded vectors depend on the action, and can be zero although the space is not.

## Main declarations

* `TauCeti.BoundedVectorsChecks.scaling`: the action of the infinite cyclic group on `ℚ_p` through
  the powers of a unit.
* `TauCeti.BoundedVectorsChecks.boundedVectors_scaling_eq_top`: the scaling action by a unit of
  norm one has every vector `G`-bounded.
* `TauCeti.BoundedVectorsChecks.boundedVectors_scaling_p_eq_bot`: the scaling action by `p` has no
  nonzero `G`-bounded vector.

## References

* P. Colmez, G. Dospinescu, W. Nizioł, *Factorisation de la cohomologie étale `p`-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), §5.1.
-/

public noncomputable section

namespace TauCeti.BoundedVectorsChecks

open ContRepresentation Set

/-- Every vector of the trivial representation is `G`-bounded, even in an infinite-dimensional
space. -/
example {G : Type*} [Monoid G] (v : ℕ → ℚ) : v ∈ (trivial ℚ G (ℕ → ℚ)).boundedVectors := by
  simp

variable {p : ℕ} [Fact p.Prime]

/-- The action of the infinite cyclic group on `ℚ_p` in which `n` multiplies by `cⁿ`. -/
def scaling (c : ℚ_[p]ˣ) : ContRepresentation ℚ_[p] (Multiplicative ℤ) ℚ_[p] :=
  .ofMonoidHom
    { toFun n := ((c ^ n.toAdd : ℚ_[p]ˣ) : ℚ_[p]) • ContinuousLinearMap.id ℚ_[p] ℚ_[p]
      map_one' := by
        ext
        simp
      map_mul' m n := by
        ext
        simp [zpow_add, mul_smul] }

theorem scaling_apply (c : ℚ_[p]ˣ) (n : Multiplicative ℤ) (x : ℚ_[p]) :
    scaling c n x = ((c ^ n.toAdd : ℚ_[p]ˣ) : ℚ_[p]) * x :=
  (rfl)

/-- Scaling by a unit of norm one is isometric, so every vector is `G`-bounded. -/
theorem boundedVectors_scaling_eq_top {c : ℚ_[p]ˣ} (hc : ‖(c : ℚ_[p])‖ = 1) :
    (scaling c).boundedVectors = ⊤ :=
  boundedVectors_eq_top_of_norm_apply_le fun n x ↦ by
    rw [scaling_apply, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, hc, one_zpow, one_mul]

/-- Scaling by `p` has no nonzero `G`-bounded vector: the orbit of `x ≠ 0` contains
`p⁻ᵐ x`, of norm `pᵐ ‖x‖`. -/
theorem boundedVectors_scaling_p_eq_bot :
    (scaling
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))).boundedVectors =
      ⊥ := by
  refine eq_bot_iff.2 fun (x : ℚ_[p]) hx ↦ (Submodule.mem_bot ℚ_[p]).2 <| by_contra fun hx0 ↦ ?_
  rw [mem_boundedVectors, ← image_univ, NormedSpace.image_isVonNBounded_iff] at hx
  obtain ⟨r, hr⟩ := hx
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r / ‖x‖) hp
  have := hr (Multiplicative.ofAdd (-(m : ℤ))) (mem_univ _)
  rw [scaling_apply, norm_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, Padic.norm_p_zpow,
    toAdd_ofAdd, neg_neg, zpow_natCast] at this
  rw [div_lt_iff₀ (norm_pos_iff.2 hx0)] at hm
  linarith

end TauCeti.BoundedVectorsChecks
