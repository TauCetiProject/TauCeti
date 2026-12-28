/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Energy.Limit
public import TauCeti.Combinatorics.ElectricalNetwork.Complete
import TauCeti.Analysis.SierpinskiGasket.Renormalisation
import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric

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

The bound `resistance_le_ofReal_effResistance` is an equality at every level containing both
vertices, as proved by `TauCeti.SierpinskiGasket.resistance_eq_effResistance` in
`TauCeti.Analysis.SierpinskiGasket.Metric`. For the reverse inequality, the proof uses
`isLeast_energyLimit` from `TauCeti.Analysis.SierpinskiGasket.Energy.Trace` to extend the
level network's Dirichlet minimiser while preserving its energy.

The file also proves that the effective resistances of the level networks do not depend on the
level (`effResistance_levelNetwork_eq_of_le`; Strichartz, p. 1203): the conductance factor `(5/3)^m`
of `levelNetwork m` is the one for which the least level-`(m+1)` energy of an extension of a
function on `V_m` is its level-`m` energy. The level-`0` network is the triangle on the corners
`p₀, p₁, p₂` with unit conductances, the complete graph on three vertices. On the complete graph on
`n` vertices with unit conductances two distinct vertices have effective resistance `2/n`
(`SimpleGraph.effResistance_unitNetwork_top`), so the effective resistance between two corners is
`2/3`, at level `0` and hence at every level (`effResistance_levelNetwork_corner`).

The comparison principles of the network library turn statements about energies into statements
about effective resistances: equal effective resistances come from the least energy of an extension
(`TauCeti.ElectricalNetwork.effResistance_eq_of_isLeast_dirichletEnergy`), and
`TauCeti.ElectricalNetwork.mul_effResistance_le_of_mul_dirichletEnergy_comp_le` turns the lower
bound `E_(|w|+m)(f) ≥ (5/3)^|w| E_m(f ∘ F_w)` into the contraction of effective resistances by the
cell map `F_w` (`effResistance_wordMap_le`).

## Main definitions

* `TauCeti.SierpinskiGasket.resistance`: the resistance `R(x, y)` in `[0, ∞]`.

## Main results

* `TauCeti.SierpinskiGasket.resistance_le_ofReal_effResistance`: `R(x, y)` is at most the
  effective resistance of the level-`m` network for `x, y ∈ V_m`.
* `TauCeti.SierpinskiGasket.resistance_lt_top_iff`: for distinct points, resistance is finite
  exactly when both points belong to `V_*`.
* `TauCeti.SierpinskiGasket.ofReal_sq_sub_le_resistance_mul_energyLimit`: the resistance
  estimate `(f(x) - f(y))^2 ≤ R(x, y) E(f)`.
* `TauCeti.SierpinskiGasket.effResistance_levelNetwork_eq_of_le`: the effective resistance between
  two vertices of `V_m` is the same in the network of every level `n ≥ m`.
* `TauCeti.SierpinskiGasket.effResistance_levelNetwork_corner`: the effective resistance between
  two corners is `2/3` in every level network.
* `TauCeti.SierpinskiGasket.effResistance_wordMap_le`: the cell map `F_w` contracts effective
  resistances by the factor `(3/5)^|w|`, from the level-`m` to the level-`(|w|+m)` network.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, §7 and Example 8.2.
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

/-- **Dirichlet's principle in a level network.** For two vertices `x ≠ y` of `V_m`, the least
level-`m` energy of a function on the plane equal to `1` at `x` and `0` at `y` is the reciprocal of
the effective resistance between `x` and `y` in the level-`m` network. -/
theorem isLeast_energy_inv_effResistance {m : ℕ} {x y : Plane} (hx : x ∈ vertices m)
    (hy : y ∈ vertices m) (hxy : x ≠ y) :
    IsLeast (energy m '' {f | f x = 1 ∧ f y = 0})
      ((levelNetwork m).effResistance ⟨x, hx⟩ ⟨y, hy⟩)⁻¹ := by
  obtain ⟨⟨g, ⟨hgx, hgy⟩, hgE⟩, hlb⟩ := (levelNetwork m).isLeast_dirichletEnergy
    (connected_levelNetwork m).preconnected (a := ⟨x, hx⟩) (z := ⟨y, hy⟩) (by simpa using hxy)
  obtain ⟨G, rfl⟩ : ∃ G : Plane → ℝ, (fun v : ↥(vertices m) ↦ G v) = g :=
    Subtype.val_injective.surjective_comp_right g
  refine ⟨⟨G, ⟨hgx, hgy⟩, (energy_def m G).trans hgE⟩, ?_⟩
  rintro _ ⟨f, ⟨hfx, hfy⟩, rfl⟩
  exact hlb ⟨fun v ↦ f v, ⟨hfx, hfy⟩, (energy_def m f).symm⟩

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
  exact (isLeast_energy_inv_effResistance hx hy hxy).2 ⟨f, ⟨hfx, hfy⟩, rfl⟩

/-- The resistance between two vertices is finite. -/
theorem resistance_lt_top {x y : Plane} (hx : x ∈ vertexSet) (hy : y ∈ vertexSet) :
    resistance x y < ⊤ := by
  obtain ⟨k, hk⟩ := mem_vertexSet.1 hx
  obtain ⟨l, hl⟩ := mem_vertexSet.1 hy
  exact (resistance_le_ofReal_effResistance (monotone_vertices (le_max_left k l) hk)
    (monotone_vertices (le_max_right k l) hl)).trans_lt ENNReal.ofReal_lt_top

/-- Away from the diagonal, resistance is finite precisely for pairs of vertices. -/
theorem resistance_lt_top_iff {x y : Plane} (hxy : x ≠ y) :
    resistance x y < ⊤ ↔ x ∈ vertexSet ∧ y ∈ vertexSet := by
  have key {a b : Plane} (hab : a ≠ b) (h : resistance a b < ⊤) : a ∈ vertexSet := by
    by_contra ha
    have hz : energyLimit (Pi.single a 1) = 0 := by
      rw [← energyLimit_zero]
      exact energyLimit_congr fun z hz ↦ Pi.single_eq_of_ne (ne_of_mem_of_not_mem hz ha) _
    have hle := inv_energyLimit_le_resistance (x := a) (y := b) (f := Pi.single a 1)
      (by simp) (Pi.single_eq_of_ne hab.symm _)
    rw [hz, ENNReal.inv_zero] at hle
    exact h.not_ge hle
  exact ⟨fun h ↦ ⟨key hxy h, key hxy.symm (resistance_comm x y ▸ h)⟩,
    fun h ↦ resistance_lt_top h.1 h.2⟩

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

/-! ### The level-`0` network -/

/-- The effective resistance between two corners of the level-`0` network is `2/3`. The public
statement, for every level, is `effResistance_levelNetwork_corner`. -/
private theorem effResistance_levelNetwork_zero_corner {i j : Fin 3} (hij : i ≠ j) :
    (levelNetwork 0).effResistance (cornerVertex 0 i) (cornerVertex 0 j) = 2 / 3 := by
  classical
  rw [levelNetwork_zero,
    SimpleGraph.effResistance_unitNetwork_top
      (by simpa [Subtype.ext_iff] using corner_injective.ne hij), Fintype.card_coe,
    card_vertices_zero]
  norm_num

/-! ### Independence of the level -/

/-- **The effective resistances of the level networks do not depend on the level.** For two
vertices of `V_m` and `m ≤ n`, the effective resistance between them is the same in the level-`n`
and in the level-`m` network. -/
theorem effResistance_levelNetwork_eq_of_le {m n : ℕ} (hmn : m ≤ n) {x y : Plane}
    (hx : x ∈ vertices m) (hy : y ∈ vertices m) :
    (levelNetwork n).effResistance ⟨x, monotone_vertices hmn hx⟩ ⟨y, monotone_vertices hmn hy⟩ =
      (levelNetwork m).effResistance ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [← ih]
    refine ElectricalNetwork.effResistance_eq_of_isLeast_dirichletEnergy
      (N := levelNetwork n) (N' := levelNetwork (n + 1))
      (ι := fun v ↦ ⟨v, vertices_subset_vertices_succ n v.property⟩)
      (connected_levelNetwork (n + 1)).preconnected (fun f ↦ ?_) ⟨x, monotone_vertices hmn hx⟩
      ⟨y, monotone_vertices hmn hy⟩
    -- Read the potential `f` on `V_n` as a function on the plane and apply renormalisation.
    obtain ⟨F, rfl⟩ : ∃ F : Plane → ℝ, (fun v : ↥(vertices n) ↦ F v) = f :=
      Subtype.val_injective.surjective_comp_right f
    obtain ⟨⟨g, hg, hgE⟩, hlb⟩ := isLeast_energy_succ n F
    rw [energy_def, energy_def] at hgE
    refine ⟨⟨fun v ↦ g v, funext fun v ↦ hg v.property, hgE⟩, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨H, rfl⟩ : ∃ H : Plane → ℝ, (fun v : ↥(vertices (n + 1)) ↦ H v) = h :=
      Subtype.val_injective.surjective_comp_right h
    rw [← energy_def, ← energy_def]
    exact hlb ⟨H, fun v hv ↦ congrFun hh ⟨v, hv⟩, rfl⟩

/-- **The effective resistance between two corners** is `2/3` in every level network. -/
theorem effResistance_levelNetwork_corner (m : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    (levelNetwork m).effResistance (cornerVertex m i) (cornerVertex m j) = 2 / 3 := by
  have h (n : ℕ) (l : Fin 3) : cornerVertex n l = ⟨corner l, corner_mem_vertices n l⟩ :=
    Subtype.ext (coe_cornerVertex n l)
  rw [← effResistance_levelNetwork_zero_corner hij, h, h, h, h]
  exact effResistance_levelNetwork_eq_of_le (Nat.zero_le m) (corner_mem_vertices 0 i)
    (corner_mem_vertices 0 j)

/-! ### Scaling under the cell maps -/

/-- **The cell maps contract effective resistances.** For two vertices `x`, `y` of `V_m`, the
effective resistance between `F_w x` and `F_w y` in the level-`(|w|+m)` network is at most
`(3/5)^|w|` times the one between `x` and `y` in the level-`m` network: the cell `F_w` alone is a
copy of the level-`m` network with conductances multiplied by `(5/3)^|w|`. -/
theorem effResistance_wordMap_le (w : List (Fin 3)) {m : ℕ} {x y : Plane}
    (hx : x ∈ vertices m) (hy : y ∈ vertices m) :
    (levelNetwork (w.length + m)).effResistance
      ⟨sierpinskiIFS.wordMap w x, wordMap_mem_vertices_add w hx⟩
      ⟨sierpinskiIFS.wordMap w y, wordMap_mem_vertices_add w hy⟩ ≤
        (3 / 5) ^ w.length * (levelNetwork m).effResistance ⟨x, hx⟩ ⟨y, hy⟩ := by
  have key := ElectricalNetwork.mul_effResistance_le_of_mul_dirichletEnergy_comp_le
    (N := levelNetwork m) (N' := levelNetwork (w.length + m))
    (ι := fun v ↦ ⟨sierpinskiIFS.wordMap w v, wordMap_mem_vertices_add w v.property⟩)
    (c := (5 / 3) ^ w.length) (connected_levelNetwork m).preconnected (fun g ↦ by
      obtain ⟨G, rfl⟩ : ∃ G : Plane → ℝ, (fun v : ↥(vertices (w.length + m)) ↦ G v) = g :=
        Subtype.val_injective.surjective_comp_right g
      have h := pow_mul_energy_comp_wordMap_le w m G
      rwa [energy_def, energy_def] at h) ⟨x, hx⟩ ⟨y, hy⟩
  rw [← inv_div, inv_pow]
  exact (le_inv_mul_iff₀ (by positivity)).2 key

end TauCeti.SierpinskiGasket
