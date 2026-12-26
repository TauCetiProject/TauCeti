/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Energy.Limit

/-!
# The resistance between two points of the Sierpiński gasket

The resistance `R(x, y)` between two points of the plane is the reciprocal, in `[0, ∞]`, of the
least energy `E(f)` of a function `f` equal to `1` at `x` and `0` at `y`. It is `0` when `x = y`,
since no function is admissible then. On the vertex set `V_*` it is the resistance metric of the
gasket (Kigami, §7; Strichartz, p. 1203), through which functions of finite energy are controlled
by `(f(x) - f(y))^2 ≤ R(x, y) E(f)`.

This file proves what follows from the definition and from Dirichlet's principle in one level
network:

* the characterisation of upper bounds, `resistance_le_inv_iff`: `R(x, y) ≤ c⁻¹` exactly when
  every function equal to `1` at `x` and `0` at `y` has energy at least `c`, and the lower bound
  `inv_energyLimit_le_resistance` given by one such function;
* `resistance_self` and the symmetry `resistance_comm`, through `f ↦ 1 - f`;
* `resistance_le_ofReal_effResistance`: for two vertices of `V_m`, `R(x, y)` is at most the
  effective resistance between them in the level-`m` network. Every admissible `f` has
  `E(f) ≥ E_m(f)`, and by Dirichlet's principle `E_m(f)` is at least the effective conductance.
  In particular `R(x, y)` is finite on `V_*` (`resistance_lt_top`);
* **the resistance estimate** `ofReal_sq_sub_le_resistance_mul_energyLimit`: for vertices `x`,
  `y` and `f` of finite energy, `(f(x) - f(y))^2 ≤ R(x, y) E(f)`, because
  `(f - f(y)) / (f(x) - f(y))` is admissible and has energy `E(f) / (f(x) - f(y))^2`.

The reverse inequality to `resistance_le_ofReal_effResistance`, which makes the effective
resistances of the level networks independent of the level, needs the harmonic extension of the
minimiser of Dirichlet's principle from `V_m` to every level, so that its energy stays equal to
the effective conductance.

## Main definitions

* `TauCeti.SierpinskiGasket.resistance`: the resistance `R(x, y)` in `[0, ∞]`.

## Main results

* `TauCeti.SierpinskiGasket.resistance_le_ofReal_effResistance`: `R(x, y)` is at most the
  effective resistance of the level-`m` network for `x, y ∈ V_m`.
* `TauCeti.SierpinskiGasket.ofReal_sq_sub_le_resistance_mul_energyLimit`: the resistance
  estimate `(f(x) - f(y))^2 ≤ R(x, y) E(f)`.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, §7.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  p. 1203.
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti.SierpinskiGasket

/-- The resistance `R(x, y)` between two points of the plane: the reciprocal, in `[0, ∞]`, of the
least energy of a function equal to `1` at `x` and `0` at `y`. It is `0` when `x = y`, where no
function is admissible and the infimum is `∞`. -/
def resistance (x y : Plane) : ℝ≥0∞ :=
  (⨅ (f : Plane → ℝ) (_ : f x = 1 ∧ f y = 0), energyLimit f)⁻¹

/-- The defining formula of the resistance. -/
theorem resistance_def (x y : Plane) :
    resistance x y = (⨅ (f : Plane → ℝ) (_ : f x = 1 ∧ f y = 0), energyLimit f)⁻¹ := (rfl)

/-- **Upper bounds on the resistance.** `R(x, y) ≤ c⁻¹` exactly when every function equal to `1`
at `x` and `0` at `y` has energy at least `c`. -/
theorem resistance_le_inv_iff {x y : Plane} {c : ℝ≥0∞} :
    resistance x y ≤ c⁻¹ ↔ ∀ f : Plane → ℝ, f x = 1 → f y = 0 → c ≤ energyLimit f := by
  simp only [resistance_def, ENNReal.inv_le_inv, le_iInf_iff, and_imp]

/-- **Lower bounds on the resistance.** A function equal to `1` at `x` and `0` at `y` bounds
`R(x, y)` below by the reciprocal of its energy. -/
theorem inv_energyLimit_le_resistance {x y : Plane} {f : Plane → ℝ} (hfx : f x = 1)
    (hfy : f y = 0) : (energyLimit f)⁻¹ ≤ resistance x y := by
  rw [resistance_def, ENNReal.inv_le_inv]
  exact iInf₂_le f ⟨hfx, hfy⟩

/-- The resistance between a point and itself is `0`. -/
@[simp]
theorem resistance_self (x : Plane) : resistance x x = 0 := by
  have h (f : Plane → ℝ) : ¬(f x = 1 ∧ f x = 0) := fun h ↦ one_ne_zero (h.1.symm.trans h.2)
  simp [resistance_def, h]

/-- The resistance is symmetric. -/
theorem resistance_comm (x y : Plane) : resistance x y = resistance y x := by
  -- `f ↦ 1 - f` exchanges the functions admissible for `(x, y)` and for `(y, x)` and preserves
  -- the energy.
  have key (x y : Plane) : resistance x y ≤ resistance y x := by
    rw [← inv_inv (resistance y x), resistance_le_inv_iff]
    intro f hfx hfy
    have h := inv_energyLimit_le_resistance (x := y) (y := x) (f := fun z ↦ 1 - f z)
      (by simp [hfy]) (by simp [hfx])
    rwa [ENNReal.inv_le_iff_inv_le, energyLimit_const_sub] at h
  exact (key x y).antisymm (key y x)

/-- **Comparison with a level network.** For two vertices of `V_m`, the resistance is at most the
effective resistance between them in the level-`m` network. -/
theorem resistance_le_ofReal_effResistance {m : ℕ} {x y : Plane} (hx : x ∈ vertices m)
    (hy : y ∈ vertices m) :
    resistance x y ≤ ENNReal.ofReal ((levelNetwork m).effResistance ⟨x, hx⟩ ⟨y, hy⟩) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hne : (⟨x, hx⟩ : vertices m) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
  have hN := (connected_levelNetwork m).preconnected
  rw [← inv_inv (ENNReal.ofReal _), ← ENNReal.ofReal_inv_of_pos
    ((levelNetwork m).effResistance_pos hN hne), resistance_le_inv_iff]
  intro f hfx hfy
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_energy_le_energyLimit m f)
  exact ((levelNetwork m).isLeast_dirichletEnergy hN hne).2
    ⟨fun v ↦ f v, ⟨hfx, hfy⟩, (energy_def m f).symm⟩

/-- The resistance between two vertices is finite. -/
theorem resistance_lt_top {x y : Plane} (hx : x ∈ vertexSet) (hy : y ∈ vertexSet) :
    resistance x y < ⊤ := by
  obtain ⟨k, hk⟩ := mem_vertexSet.1 hx
  obtain ⟨l, hl⟩ := mem_vertexSet.1 hy
  exact (resistance_le_ofReal_effResistance (monotone_vertices (le_max_left k l) hk)
    (monotone_vertices (le_max_right k l) hl)).trans_lt ENNReal.ofReal_lt_top

/-- **The resistance estimate.** For two vertices `x`, `y` and a function `f` of finite energy,
`(f(x) - f(y))^2 ≤ R(x, y) E(f)`. -/
theorem ofReal_sq_sub_le_resistance_mul_energyLimit {f : Plane → ℝ} (hf : energyLimit f ≠ ⊤)
    {x y : Plane} (hx : x ∈ vertexSet) (hy : y ∈ vertexSet) :
    ENNReal.ofReal ((f x - f y) ^ 2) ≤ resistance x y * energyLimit f := by
  rcases eq_or_ne (f x) (f y) with hxy | hxy
  · simp [hxy]
  have h0 : energyLimit f ≠ 0 := fun h ↦ hxy (energyLimit_eq_zero_iff.1 h x hx y hy)
  have hd : f x - f y ≠ 0 := sub_ne_zero.2 hxy
  -- The normalised function `(f - f(y)) / (f(x) - f(y))` is admissible for `R(x, y)`.
  have h := inv_energyLimit_le_resistance (x := x) (y := y)
    (f := (f x - f y)⁻¹ • fun z ↦ f z + -f y) (by simp [← sub_eq_add_neg, hd]) (by simp)
  rw [energyLimit_smul, energyLimit_add_const, ENNReal.mul_inv (by simp [hd]) (Or.inr h0),
    ← ENNReal.ofReal_inv_of_pos (by positivity), inv_pow, inv_inv, ← div_eq_mul_inv,
    ENNReal.div_le_iff h0 hf] at h
  exact h

/-- **The resistance estimate, in real numbers.** For two vertices `x`, `y` and a function `f` of
finite energy, `(f(x) - f(y))^2 ≤ R(x, y) E(f)`, both factors being finite. -/
theorem sq_sub_le_toReal_resistance_mul_toReal_energyLimit {f : Plane → ℝ}
    (hf : energyLimit f ≠ ⊤) {x y : Plane} (hx : x ∈ vertexSet) (hy : y ∈ vertexSet) :
    (f x - f y) ^ 2 ≤ (resistance x y).toReal * (energyLimit f).toReal := by
  rw [← ENNReal.toReal_mul, ← ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.mul_ne_top (resistance_lt_top hx hy).ne hf)]
  exact ofReal_sq_sub_le_resistance_mul_energyLimit hf hx hy

end TauCeti.SierpinskiGasket
