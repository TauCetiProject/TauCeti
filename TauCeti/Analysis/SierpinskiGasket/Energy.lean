/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Network
public import TauCeti.Combinatorics.ElectricalNetwork.Energy
import TauCeti.Analysis.SierpinskiGasket.EdgeDecomposition
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm

/-!
# The renormalised level energies of the Sierpiński gasket

The level-`m` energy of a function `f` on the plane is the Dirichlet energy of the level network
`levelNetwork m` at the values of `f` on the vertices `V_m`,
`E_m(f) = (5/3)^m ∑ (f(x) - f(y))^2`, summed over the edges of level `m`, each edge once
(`energy_eq_sum_edges`). It depends only on the values on `V_m`, is a nonnegative quadratic form
(`energy_smul`, `energy_add`), and vanishes exactly at the functions constant on `V_m`, because
the level graph is connected. At level `0` it is the sum of the squared differences along the
three sides of the triangle (`energy_zero`).

The renormalisation factor `5/3` comes from the computation on one cell. Let `g` be a function on
the plane, write `qᵢ` for the midpoint of the side opposite the corner `pᵢ`, and `dᵢ` for the
deviation of `g(qᵢ)` from the `(2/5, 2/5, 1/5)` rule,
`dᵢ = g(qᵢ) - ((2/5) (g(pᵢ₊₁) + g(pᵢ₊₂)) + (1/5) g(pᵢ))`. The level-`0` energies of the three
restrictions `g ∘ Fᵢ` to the cells of level `1` satisfy
`∑ᵢ E₀(g ∘ Fᵢ) = (3/5) E₀(g) + 2 ∑ᵢ dᵢ^2 + ∑ᵢ (dᵢ - dᵢ₊₁)^2`
(`sum_energy_zero_comp_cellMap`). So the left side is at least `(3/5) E₀(g)`, with equality exactly
when `g` follows the rule at the three midpoints: the trace on the corners of the level-`1`
network with unit conductances is `3/5` times the level-`0` network, and multiplying by `5/3`
makes the least renormalised energy of an extension equal to the energy one level down. Since the
edges of level `m + 1` lie in the cells of level `m`, each a scaled copy of the level-`1` picture,
the comparison of `E_(m+1)` with `E_m` reduces to this identity cell by cell, through the
self-similar identity `E_(m+1)(f) = (5/3) ∑ᵢ E_m(f ∘ Fᵢ)` (`energy_succ`), which holds because the
edges of level `m + 1` are the disjoint images of those of level `m` under the three cell maps.

## Main definitions

* `TauCeti.SierpinskiGasket.energy`: the renormalised level energy `E_m(f)`.

## Main results

* `TauCeti.SierpinskiGasket.energy_eq_sum_edges`: `E_m(f)` is `(5/3)^m` times the sum of the
  squared differences of `f` over the edges of level `m`.
* `TauCeti.SierpinskiGasket.energy_eq_zero_iff`: `E_m(f) = 0` exactly when `f` is constant on
  `V_m`.
* `TauCeti.SierpinskiGasket.energy_succ`: the self-similar identity
  `E_(m+1)(f) = (5/3) ∑ᵢ E_m(f ∘ Fᵢ)`, and its iterate
  `TauCeti.SierpinskiGasket.energy_add_eq_sum_comp_wordMap` over the cells of level `m`.
* `TauCeti.SierpinskiGasket.sum_energy_zero_comp_cellMap`: the energy identity on one cell, with
  the deviations from the `(2/5, 2/5, 1/5)` rule; its consequences
  `TauCeti.SierpinskiGasket.mul_energy_zero_le_sum_energy_zero_comp_cellMap` (the inequality) and
  `TauCeti.SierpinskiGasket.sum_energy_zero_comp_cellMap_eq_iff` (the equality case is exactly the
  rule).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definitions 4.1 and 4.4, Lemma 6.13 and Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eqs. (3)–(5) and the `(2/5, 1/5)` law on p. 1200.
-/

public section

noncomputable section

open Finset

namespace TauCeti.SierpinskiGasket

/-! ### The level energies -/

/-- The renormalised level-`m` energy `E_m(f)`: the Dirichlet energy of the level network
`levelNetwork m`, with conductance `(5/3)^m` on each edge, at the values of `f` on the vertices
of level `m`. -/
def energy (m : ℕ) (f : Plane → ℝ) : ℝ :=
  (levelNetwork m).dirichletEnergy fun x ↦ f x

/-- The defining formula of the level energy. -/
theorem energy_def (m : ℕ) (f : Plane → ℝ) :
    energy m f = (levelNetwork m).dirichletEnergy fun x ↦ f x := (rfl)

/-- **The level energy as a sum over edges.** `E_m(f)` is `(5/3)^m` times the sum of the squared
differences `(f(x) - f(y))^2` over the edges `s(x, y)` of level `m`, each edge counted once. -/
theorem energy_eq_sum_edges (m : ℕ) (f : Plane → ℝ) :
    energy m f = (5 / 3 : ℝ) ^ m *
      ∑ e ∈ edges m, Sym2.lift ⟨fun x y ↦ (f x - f y) ^ 2, fun _ _ ↦ by ring⟩ e := by
  classical
  rw [energy_def, ElectricalNetwork.dirichletEnergy_eq_dotProduct, levelNetwork_laplacian,
    Matrix.smul_mulVec, _root_.dotProduct_smul, smul_eq_mul,
    SimpleGraph.dotProduct_mulVec_lapMatrix_self, ← map_edgeFinset_levelGraph, sum_map]
  congr 1
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [Function.Embedding.sym2Map_apply, Sym2.lift_map_apply, Function.Embedding.coe_subtype]

/-- The level energy is nonnegative. -/
theorem energy_nonneg (m : ℕ) (f : Plane → ℝ) : 0 ≤ energy m f :=
  (levelNetwork m).dirichletEnergy_nonneg _

/-- The level-`m` energy depends only on the values on the vertices of level `m`. -/
theorem energy_congr {m : ℕ} {f g : Plane → ℝ} (h : Set.EqOn f g (vertices m)) :
    energy m f = energy m g := by
  rw [energy_def, energy_def]
  congr 1
  exact funext fun x ↦ h x.property

/-- A constant function has zero energy. -/
@[simp]
theorem energy_const (m : ℕ) (c : ℝ) : energy m (fun _ ↦ c) = 0 :=
  (levelNetwork m).dirichletEnergy_const c

/-- The zero function has zero energy. -/
@[simp]
theorem energy_zero_right (m : ℕ) : energy m 0 = 0 :=
  (levelNetwork m).dirichletEnergy_zero

/-- The level energy is quadratic: scaling `f` by `c` scales its energy by `c ^ 2`. -/
@[simp]
theorem energy_smul (m : ℕ) (c : ℝ) (f : Plane → ℝ) :
    energy m (c • f) = c ^ 2 * energy m f :=
  (levelNetwork m).dirichletEnergy_smul c _

/-- **The level energy of a sum.** The cross term is twice `(5/3)^m` times the sum, over the edges
`s(x, y)` of level `m`, of the products `(f(x) - f(y)) (g(x) - g(y))` of the differences. -/
theorem energy_add (m : ℕ) (f g : Plane → ℝ) :
    energy m (f + g) = energy m f + energy m g + 2 * ((5 / 3 : ℝ) ^ m *
      ∑ e ∈ edges m, Sym2.lift ⟨fun x y ↦ (f x - f y) * (g x - g y), fun _ _ ↦ by ring⟩ e) := by
  simp only [energy_eq_sum_edges, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.lift_mk, Pi.add_apply]
    ring

/-- The level energy sees only differences: adding a constant does not change it. -/
@[simp]
theorem energy_add_const (m : ℕ) (f : Plane → ℝ) (c : ℝ) :
    energy m (fun x ↦ f x + c) = energy m f :=
  (levelNetwork m).dirichletEnergy_add_const (fun x ↦ f x) c

/-- The level-`m` energy of `f` vanishes exactly when `f` is constant on the vertices of
level `m`. -/
theorem energy_eq_zero_iff {m : ℕ} {f : Plane → ℝ} :
    energy m f = 0 ↔ ∀ x ∈ vertices m, ∀ y ∈ vertices m, f x = f y := by
  rw [energy_def, (levelNetwork m).dirichletEnergy_eq_zero_iff_of_preconnected
    (connected_levelNetwork m).preconnected]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx⟩ ⟨y, hy⟩, fun h x y ↦ h x x.property y y.property⟩

/-! ### The level-`0` energy -/

/-- The level-`0` energy is the sum of the squared differences along the three sides of the
triangle. -/
theorem energy_zero (f : Plane → ℝ) :
    energy 0 f = ∑ i : Fin 3, (f (corner i) - f (corner (i + 1))) ^ 2 := by
  classical
  have he : edges 0 = univ.image fun i : Fin 3 ↦ s(corner i, corner (i + 1)) := by
    ext e
    simp
  rw [energy_eq_sum_edges, he, sum_image mk_corner_corner_add_one_injective.injOn]
  simp

/-! ### The self-similar identity -/

/-- **The self-similar identity at a finite level.** The level-`(m + 1)` energy of `f` is `5/3`
times the sum of the level-`m` energies of its restrictions `f ∘ Fᵢ` to the three cells of
level `1`. -/
theorem energy_succ (m : ℕ) (f : Plane → ℝ) :
    energy (m + 1) f = 5 / 3 * ∑ i, energy m (f ∘ cellMap i) := by
  simp only [energy_eq_sum_edges, sum_edges_succ, mul_sum, pow_succ]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.map_mk, Sym2.lift_mk, Function.comp_apply]
    ring

/-- **The iterated self-similar identity.** The level-`(m + n)` energy of `f` is `(5/3)^m` times
the sum, over the words `w` of length `m`, of the level-`n` energies of the restrictions
`f ∘ F_w` to the cells of level `m`. -/
theorem energy_add_eq_sum_comp_wordMap (m n : ℕ) (f : Plane → ℝ) :
    energy (m + n) f = (5 / 3 : ℝ) ^ m *
      ∑ w : Fin m → Fin 3, energy n (f ∘ sierpinskiIFS.wordMap (List.ofFn w)) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_right_comm, energy_succ]
    simp_rw [ih]
    rw [← (Fin.consEquiv fun _ ↦ Fin 3).sum_comp, Fintype.sum_prod_type]
    simp [List.ofFn_succ, IFS.wordMap_cons, Function.comp_assoc, mul_sum, pow_succ, mul_assoc,
      mul_comm]

/-- **The level energy as a sum over cells.** `E_m(f)` is `(5/3)^m` times the sum, over the words
`w` of length `m`, of the level-`0` energies of the restrictions `f ∘ F_w` to the cells of
level `m`. -/
theorem energy_eq_sum_energy_zero_comp_wordMap (m : ℕ) (f : Plane → ℝ) :
    energy m f = (5 / 3 : ℝ) ^ m *
      ∑ w : Fin m → Fin 3, energy 0 (f ∘ sierpinskiIFS.wordMap (List.ofFn w)) :=
  energy_add_eq_sum_comp_wordMap m 0 f

/-! ### The energy on one cell and the `(2/5, 2/5, 1/5)` rule -/

/-- **The level-`1` energy identity.** Let `dᵢ` be the deviation of the value of `g` at the
midpoint of the side opposite the corner `pᵢ` from the `(2/5, 2/5, 1/5)` rule. Then the
level-`0` energies of the restrictions `g ∘ Fᵢ` to the three cells of level `1` sum to `3/5` of
`E₀(g)` plus the positive definite quadratic form `2 ∑ᵢ dᵢ^2 + ∑ᵢ (dᵢ - dᵢ₊₁)^2` of the
deviations. -/
theorem sum_energy_zero_comp_cellMap (g : Plane → ℝ) (d : Fin 3 → ℝ)
    (hd : ∀ i, g (midpoint ℝ (corner (i + 1)) (corner (i + 2))) =
      2 / 5 * (g (corner (i + 1)) + g (corner (i + 2))) + 1 / 5 * g (corner i) + d i) :
    ∑ i, energy 0 (g ∘ cellMap i) =
      3 / 5 * energy 0 g + (2 * ∑ i, d i ^ 2 + ∑ i, (d i - d (i + 1)) ^ 2) := by
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h0 h1 h2
  simp only [energy_zero, Function.comp_apply, cellMap_apply, Fin.sum_univ_three,
    show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, midpoint_self, midpoint_comm (corner 1) (corner 0),
    midpoint_comm (corner 0) (corner 2), midpoint_comm (corner 2) (corner 1), h0, h1, h2]
  ring

/-- **Renormalisation on one cell.** The level-`0` energies of the restrictions of `g` to the
three cells of level `1` sum to at least `3/5` of `E₀(g)`. -/
theorem mul_energy_zero_le_sum_energy_zero_comp_cellMap (g : Plane → ℝ) :
    3 / 5 * energy 0 g ≤ ∑ i, energy 0 (g ∘ cellMap i) := by
  rw [sum_energy_zero_comp_cellMap g _ fun i ↦ (add_sub_cancel _ _).symm]
  exact le_add_of_nonneg_right (add_nonneg
    (mul_nonneg zero_le_two (sum_nonneg fun _ _ ↦ sq_nonneg _)) (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **The `(2/5, 2/5, 1/5)` rule on one cell.** The level-`0` energies of the restrictions of `g`
to the three cells of level `1` sum to exactly `3/5` of `E₀(g)` if and only if, at the midpoint
of each side, `g` takes `2/5` of the values at the two ends of that side plus `1/5` of the value
at the opposite corner. -/
theorem sum_energy_zero_comp_cellMap_eq_iff (g : Plane → ℝ) :
    ∑ i, energy 0 (g ∘ cellMap i) = 3 / 5 * energy 0 g ↔
      ∀ i, g (midpoint ℝ (corner (i + 1)) (corner (i + 2))) =
        2 / 5 * (g (corner (i + 1)) + g (corner (i + 2))) + 1 / 5 * g (corner i) := by
  set d : Fin 3 → ℝ := fun i ↦ g (midpoint ℝ (corner (i + 1)) (corner (i + 2))) -
    (2 / 5 * (g (corner (i + 1)) + g (corner (i + 2))) + 1 / 5 * g (corner i)) with hd
  rw [sum_energy_zero_comp_cellMap g d fun i ↦ (add_sub_cancel _ _).symm]
  have h₁ : 0 ≤ ∑ i, d i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h₂ : 0 ≤ ∑ i, (d i - d (i + 1)) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro h i
    have hs : ∑ i, d i ^ 2 = 0 := by linarith
    simpa [hd, sub_eq_zero] using (sum_sq_eq_zero_iff univ d).1 hs i (mem_univ i)
  · intro h
    have hd₀ (i : Fin 3) : d i = 0 := sub_eq_zero.2 (h i)
    simp [hd₀]

end TauCeti.SierpinskiGasket
