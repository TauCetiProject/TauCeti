/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.Analysis.SierpinskiGasket.Renormalisation
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm

/-!
# The level forms of the Sierpiński gasket and the `(2/5, 2/5, 1/5)` rule

The level form `E_m(u, v)` is the symmetric bilinear form of the level network `levelNetwork m`
at the values of `u` and `v` on the vertices `V_m`: `E_m(u, v) = ∑_(x ∈ V_m) u(x) (L_m v)(x)`,
where `L_m` is the Laplacian of the network. It is the polarisation of the level energy,
`E_m(f, f) = E_m(f)` (`energyForm_self`), and it equals `(5/3)^m ∑ (u(x) - u(y)) (v(x) - v(y))`
over the edges `s(x, y)` of level `m`, each edge once (`energyForm_eq_sum_edges`). Since the edges
of level `m + 1` are the disjoint images of those of level `m` under the three cell maps, it
satisfies the self-similar identity `E_(m+1)(u, v) = (5/3) ∑ᵢ E_m(u ∘ Fᵢ, v ∘ Fᵢ)`
(`energyForm_succ`).

The main result is `energyForm_succ_of_rule`: if `v` follows the `(2/5, 2/5, 1/5)` rule from
level `m` to level `m + 1`, that is, on every cell `F_w` of level `m` the value of `v` at the
image of the midpoint of the side opposite `pᵢ` is `2/5` of its values at the images of the ends of
that side plus `1/5` of its value at the image of `pᵢ`, then `E_(m+1)(u, v) = E_m(u, v)` for
every `u`. At level `0` this is an identity of polynomials in the six values of `u` and the three
corner values of `v`; the self-similar identity carries it to every level, because `v ∘ Fᵢ`
follows the rule one level lower.

Reading the identity against the indicator of a vertex (`energyForm_single_left_of_mem`) gives the
two facts about the Laplacian of a function following the rule
(`levelNetwork_laplacian_mulVec_succ_of_rule_of_mem`,
`levelNetwork_laplacian_mulVec_succ_of_rule_of_notMem`):

* at a vertex of `V_m`, the Laplacians of levels `m + 1` and `m` agree: the level-`(m + 1)` sum
  `∑_(y ∼ x) (v(y) - v(x))` is `3/5` of the level-`m` sum, and the conductances differ by the
  factor `5/3` (Kigami's Lemma 4.5 for the gasket);
* at a vertex of `V_(m+1)` outside `V_m`, the Laplacian of level `m + 1` vanishes: the rule solves
  the harmonic system on each cell.

So harmonicity at a vertex of `V_m` passes from level `m` to level `m + 1`
(`harmonicAt_levelNetwork_succ_of_rule`), and the new vertices are harmonic
(`harmonicAt_levelNetwork_succ_of_rule_of_notMem`). These are the two steps showing that a
function following the rule at every level is harmonic at every level at the vertices outside `V_0`
(Kigami, Lemma 4.5 and Corollary 6.14).

Extending `u` by the rule (`ruleExtension`) from level to level writes `E_m(u, v)` as a level form
`E_n(h, v)` of any finer level `n`, where `h` agrees with `u` on `V_m` and has values between the
least and the greatest value of `u` there (`exists_eqOn_mapsTo_energyForm_eq`). This expresses the
Laplacian of level `m` at a vertex as a combination of the Laplacians of level `n` with weights in
`[0, 1]`.

For functions with a Laplacian, the limit of `E_m(u, v)` as `m → ∞` is the energy form `E(u, v)`
that appears in the Gauss–Green formula, and `energyForm_succ_of_rule` is the consistency step of a
level-by-level solution of Poisson's equation.

## Main definitions

* `TauCeti.SierpinskiGasket.energyForm`: the level form `E_m(u, v)`.

## Main results

* `TauCeti.SierpinskiGasket.energyForm_eq_sum_edges`: `E_m(u, v)` as a sum over the edges.
* `TauCeti.SierpinskiGasket.energyForm_succ` and
  `TauCeti.SierpinskiGasket.energyForm_add_eq_sum_comp_wordMap`: the self-similar identity for the
  level forms, for the cells of level `1` and of level `m`.
* `TauCeti.SierpinskiGasket.energyForm_succ_of_rule`: `E_(m+1)(u, v) = E_m(u, v)` when `v`
  follows the `(2/5, 2/5, 1/5)` rule from level `m` to level `m + 1`.
* `TauCeti.SierpinskiGasket.energy_succ_add_of_rule`: `E_(m+1)(v + g) = E_m(v) + E_(m+1)(g)` for
  such a `v` and every `g` vanishing on `V_m`.
* `TauCeti.SierpinskiGasket.levelNetwork_laplacian_mulVec_succ_of_rule_of_mem` and
  `TauCeti.SierpinskiGasket.levelNetwork_laplacian_mulVec_succ_of_rule_of_notMem`: the Laplacian
  of such a function at the old and at the new vertices.
* `TauCeti.SierpinskiGasket.exists_eqOn_mapsTo_energyForm_eq`: a level form `E_m(u, ·)` is a level
  form `E_n(h, ·)` at every level `n ≥ m`, with `h` an extension of `u` with no larger range.
* `TauCeti.SierpinskiGasket.levelNetwork_laplacian_mulVec_eq_add_sum`: the Laplacian of level `m`
  of any function as a combination of its Laplacians of level `m + 1`.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Lemma 4.5, Definition 6.6, Corollary 6.14 and Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  the `(2/5, 1/5)` law on p. 1200.
-/

public section

noncomputable section

open Finset Matrix

namespace TauCeti.SierpinskiGasket

/-! ### The level forms -/

/-- The level form `E_m(u, v) = ∑_(x ∈ V_m) u(x) (L_m v)(x)`: the bilinear form of the Laplacian
`L_m` of the level network `levelNetwork m`, at the values of `u` and `v` on the vertices of
level `m`. -/
def energyForm (m : ℕ) : LinearMap.BilinForm ℝ (Plane → ℝ) :=
  (Matrix.toLinearMap₂' ℝ (levelNetwork m).laplacian).compl₁₂
    (LinearMap.funLeft ℝ ℝ Subtype.val) (LinearMap.funLeft ℝ ℝ Subtype.val)

/-- The level form as the pairing of `u` with the Laplacian of `v` on the vertices of level
`m`. -/
theorem energyForm_apply (m : ℕ) (u v : Plane → ℝ) :
    energyForm m u v =
      (fun x : vertices m ↦ u x) ⬝ᵥ ((levelNetwork m).laplacian *ᵥ fun x ↦ v x) := by
  have h (f : Plane → ℝ) : LinearMap.funLeft ℝ ℝ (Subtype.val : ↥(vertices m) → Plane) f =
      fun x : vertices m ↦ f x := funext fun _ ↦ LinearMap.funLeft_apply ..
  simp only [energyForm, LinearMap.compl₁₂_apply, Matrix.toLinearMap₂'_apply', h]

/-- **The level form as a sum over edges.** `E_m(u, v)` is `(5/3)^m` times the sum of the
products `(u(x) - u(y)) (v(x) - v(y))` over the edges `s(x, y)` of level `m`, each edge counted
once. -/
theorem energyForm_eq_sum_edges (m : ℕ) (u v : Plane → ℝ) :
    energyForm m u v = (5 / 3 : ℝ) ^ m *
      ∑ e ∈ edges m, Sym2.lift ⟨fun x y ↦ (u x - u y) * (v x - v y), fun _ _ ↦ by ring⟩ e := by
  classical
  rw [energyForm_apply, levelNetwork_laplacian, Matrix.smul_mulVec, _root_.dotProduct_smul,
    smul_eq_mul, SimpleGraph.dotProduct_mulVec_lapMatrix, ← map_edgeFinset_levelGraph, sum_map]
  congr 1
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [Function.Embedding.sym2Map_apply, Sym2.lift_map_apply, Function.Embedding.coe_subtype]

/-- The level form is symmetric. -/
theorem energyForm_comm (m : ℕ) (u v : Plane → ℝ) : energyForm m u v = energyForm m v u := by
  rw [energyForm_apply, energyForm_apply, (levelNetwork m).isSymm_laplacian.dotProduct_mulVec_comm]

/-- The level form vanishes when its second argument is constant. -/
@[simp]
theorem energyForm_const_right (m : ℕ) (u : Plane → ℝ) (c : ℝ) :
    energyForm m u (fun _ ↦ c) = 0 := by
  have h : (fun _ : vertices m ↦ c) = c • 1 := funext fun _ ↦ (mul_one c).symm
  rw [energyForm_apply, h, Matrix.mulVec_smul, ElectricalNetwork.laplacian_mulVec_one, smul_zero,
    dotProduct_zero]

/-- The level form vanishes when its first argument is constant. -/
@[simp]
theorem energyForm_const_left (m : ℕ) (c : ℝ) (v : Plane → ℝ) :
    energyForm m (fun _ ↦ c) v = 0 := by
  rw [energyForm_comm, energyForm_const_right]

/-- The level form on the diagonal is the level energy. -/
@[simp]
theorem energyForm_self (m : ℕ) (f : Plane → ℝ) : energyForm m f f = energy m f := by
  rw [energyForm_apply, energy_def, ElectricalNetwork.dirichletEnergy_eq_dotProduct]

/-- The level-`m` form depends only on the values on the vertices of level `m`. -/
theorem energyForm_congr {m : ℕ} {u u' v v' : Plane → ℝ} (hu : Set.EqOn u u' (vertices m))
    (hv : Set.EqOn v v' (vertices m)) : energyForm m u v = energyForm m u' v' := by
  rw [energyForm_apply, energyForm_apply]
  congr 2
  · exact funext fun x ↦ hu x.property
  · exact funext fun x ↦ hv x.property

/-- **The self-similar identity for the level forms.** The level-`(m + 1)` form of `u` and `v` is
`5/3` times the sum of the level-`m` forms of their restrictions to the three cells of level
`1`. -/
theorem energyForm_succ (m : ℕ) (u v : Plane → ℝ) :
    energyForm (m + 1) u v = 5 / 3 * ∑ i, energyForm m (u ∘ cellMap i) (v ∘ cellMap i) := by
  simp only [energyForm_eq_sum_edges, sum_edges_succ, mul_sum, pow_succ]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.map_mk, Sym2.lift_mk, Function.comp_apply]
    ring

/-- **The self-similar identity over words.** The level-`(m + n)` form of `u` and `v` is `(5/3)^m`
times the sum, over the words `w` of length `m`, of the level-`n` forms of their restrictions to the
cells `F_w`. This is the polarization of the identity `energy_add_eq_sum_comp_wordMap` for the level
energies. -/
theorem energyForm_add_eq_sum_comp_wordMap (m n : ℕ) (u v : Plane → ℝ) :
    energyForm (m + n) u v = (5 / 3 : ℝ) ^ m * ∑ w : Fin m → Fin 3,
      energyForm n (u ∘ sierpinskiIFS.wordMap (List.ofFn w))
        (v ∘ sierpinskiIFS.wordMap (List.ofFn w)) := by
  have h := energy_add_eq_sum_comp_wordMap m n (u + v)
  simp only [Pi.add_comp, energy_add, ← energyForm_eq_sum_edges, sum_add_distrib, ← mul_sum,
    mul_add] at h
  linarith [energy_add_eq_sum_comp_wordMap m n u, energy_add_eq_sum_comp_wordMap m n v]

/-- The level-`0` form is the sum of the products of the differences along the three sides of
the triangle. -/
theorem energyForm_zero (u v : Plane → ℝ) :
    energyForm 0 u v =
      ∑ i : Fin 3, (u (corner i) - u (corner (i + 1))) * (v (corner i) - v (corner (i + 1))) := by
  have h := energy_add 0 u v
  rw [← energyForm_eq_sum_edges, energy_zero, energy_zero, energy_zero] at h
  simp only [Fin.sum_univ_three, Pi.add_apply] at h ⊢
  linarith

/-! ### The level form against the indicator of a vertex -/

/-- The level form against the indicator of a vertex `x` of level `m` is the Laplacian of level
`m` at `x`. -/
theorem energyForm_single_left_of_mem {m : ℕ} {x : Plane} (hx : x ∈ vertices m)
    (v : Plane → ℝ) :
    energyForm m (Pi.single x 1) v = ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) ⟨x, hx⟩ := by
  have hs : (fun y : vertices m ↦ (Pi.single x 1 : Plane → ℝ) y) = Pi.single ⟨x, hx⟩ 1 :=
    Function.update_comp_eq_of_injective' (0 : Plane → ℝ) Subtype.val_injective ⟨x, hx⟩ 1
  rw [energyForm_apply, hs, single_dotProduct, one_mul]

/-- The level form against the indicator of the corner `pᵢ` is the Laplacian of level `m` at
`cornerVertex m i`. -/
theorem energyForm_single_corner_left (m : ℕ) (i : Fin 3) (v : Plane → ℝ) :
    energyForm m (Pi.single (corner i) 1) v =
      ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) (cornerVertex m i) := by
  rw [← coe_cornerVertex m i]
  exact energyForm_single_left_of_mem (cornerVertex m i).property v

/-- The level form against the indicator of a point outside `V_m` vanishes. -/
theorem energyForm_single_left_of_notMem {m : ℕ} {x : Plane} (hx : x ∉ vertices m)
    (v : Plane → ℝ) : energyForm m (Pi.single x 1) v = 0 := by
  have hs : (fun y : vertices m ↦ (Pi.single x 1 : Plane → ℝ) y) = 0 :=
    Function.update_comp_eq_of_forall_ne' (0 : Plane → ℝ) 1 fun y h ↦ hx (h ▸ y.property)
  rw [energyForm_apply, hs, zero_dotProduct]

/-- The level form `E_m(u, v)` as a sum over the vertices of level `m` of the values of `u` times
the level forms against the indicators of the vertices, the Laplacians of `v`. -/
theorem energyForm_eq_sum_mul_single (m : ℕ) (u v : Plane → ℝ) :
    energyForm m u v = ∑ x ∈ vertices m, u x * energyForm m (Pi.single x 1) v := by
  rw [energyForm_apply, dotProduct, ← Finset.sum_coe_sort (vertices m)]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [energyForm_single_left_of_mem x.property]

/-! ### The level forms and the `(2/5, 2/5, 1/5)` rule -/

/-- **The `(2/5, 2/5, 1/5)` rule on one cell preserves the level form.** If `v` follows the rule
at the three midpoints of the sides of the triangle, then for every `u` the level-`1` form of `u`
and `v` equals their level-`0` form. -/
private theorem energyForm_one_of_rule {u v : Plane → ℝ}
    (hv : ∀ i, v (midpoint ℝ (corner (i + 1)) (corner (i + 2))) =
      2 / 5 * (v (corner (i + 1)) + v (corner (i + 2))) + 1 / 5 * v (corner i)) :
    energyForm 1 u v = energyForm 0 u v := by
  -- Polarise the energy identity on one cell, `sum_energy_zero_comp_cellMap`, applied to `u`,
  -- `v` and `u + v`; the deviations of `u` and `u + v` from the rule agree, those of `v` vanish.
  obtain ⟨d, hd⟩ : ∃ d : Fin 3 → ℝ, ∀ i, u (midpoint ℝ (corner (i + 1)) (corner (i + 2))) =
      2 / 5 * (u (corner (i + 1)) + u (corner (i + 2))) + 1 / 5 * u (corner i) + d i :=
    ⟨_, fun i ↦ (add_sub_cancel _ _).symm⟩
  have hu := sum_energy_zero_comp_cellMap u d hd
  have hv' := sum_energy_zero_comp_cellMap v 0 fun i ↦ by rw [hv i, Pi.zero_apply, add_zero]
  have huv := sum_energy_zero_comp_cellMap (u + v) d fun i ↦ by
    simp only [Pi.add_apply]; rw [hd i, hv i]; ring
  have hc (m : ℕ) (f g : Plane → ℝ) :
      energy m (f + g) = energy m f + energy m g + 2 * energyForm m f g := by
    rw [energy_add, energyForm_eq_sum_edges]
  simp only [Pi.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero, mul_zero, add_zero] at hv'
  simp only [Pi.add_comp] at huv
  rw [sum_congr rfl fun i _ ↦ hc 0 (u ∘ cellMap i) (v ∘ cellMap i), sum_add_distrib,
    sum_add_distrib, ← mul_sum, hc] at huv
  rw [energyForm_succ]
  linarith

section Rule

/- Throughout this section `v` follows the `(2/5, 2/5, 1/5)` rule from level `m` to level
`m + 1`: for every word `w` of length `m` and every corner `pᵢ`, the value of `v` at
`F_w(midpoint(pᵢ₊₁, pᵢ₊₂))` is `2/5` of the sum of its values at `F_w pᵢ₊₁` and `F_w pᵢ₊₂` plus
`1/5` of its value at `F_w pᵢ`. -/
variable {m : ℕ} {v : Plane → ℝ}
  (hv : ∀ (w : Fin m → Fin 3) (i : Fin 3),
    v (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      2 / 5 * (v (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) +
        v (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2)))) +
      1 / 5 * v (sierpinskiIFS.wordMap (List.ofFn w) (corner i)))
include hv

/-- **The rule preserves the level forms.** If `v` follows the `(2/5, 2/5, 1/5)` rule from level
`m` to level `m + 1`, that is, for every word `w` of length `m` and every corner `pᵢ`, the value of
`v` at `F_w(midpoint(pᵢ₊₁, pᵢ₊₂))` is `2/5` of the sum of its values at `F_w pᵢ₊₁` and `F_w pᵢ₊₂`
plus `1/5` of its value at `F_w pᵢ`, then `E_(m+1)(u, v) = E_m(u, v)` for every `u`. -/
theorem energyForm_succ_of_rule (u : Plane → ℝ) : energyForm (m + 1) u v = energyForm m u v := by
  induction m generalizing u v with
  | zero => exact energyForm_one_of_rule fun i ↦ by simpa using hv Fin.elim0 i
  | succ m ih =>
    rw [energyForm_succ (m + 1), energyForm_succ m]
    congr 2
    refine funext fun i ↦ ih (fun w j ↦ ?_) _
    simpa [List.ofFn_succ] using hv (Fin.cons i w) j

/-- The left-hand version of `energyForm_succ_of_rule`: if `v` follows the `(2/5, 2/5, 1/5)` rule
from level `m` to level `m + 1`, then `E_(m+1)(v, u) = E_m(v, u)` for every `u`. -/
theorem energyForm_succ_of_rule_left (u : Plane → ℝ) :
    energyForm (m + 1) v u = energyForm m v u := by
  rw [energyForm_comm, energyForm_succ_of_rule hv, energyForm_comm]

/-- **The energy added by leaving the rule at the new vertices.** If `v` follows the
`(2/5, 2/5, 1/5)` rule from level `m` to level `m + 1` and `g` vanishes on `V_m`, then
`E_(m+1)(v + g) = E_m(v) + E_(m+1)(g)`: `v` and `g` are orthogonal for the level form of level
`m + 1`. -/
theorem energy_succ_add_of_rule {g : Plane → ℝ} (hg : Set.EqOn g 0 (vertices m)) :
    energy (m + 1) (v + g) = energy m v + energy (m + 1) g := by
  rw [energy_add, ← energyForm_eq_sum_edges, (energy_succ_eq_iff m v).2 hv,
    energyForm_succ_of_rule_left hv, energyForm_congr (Set.eqOn_refl v _) hg, map_zero, mul_zero,
    add_zero]

/-- **The rule preserves the Laplacian at the old vertices.** If `v` follows the
`(2/5, 2/5, 1/5)` rule from level `m` to level `m + 1`, then at every vertex `x` of level `m` its
Laplacians in the level networks of levels `m + 1` and `m` agree. In terms of the level sums, the
sum `∑_(y ∼ x) (v(y) - v(x))` over the neighbours of level `m + 1` is `3/5` of the sum over the
neighbours of level `m` (Kigami, Lemma 4.5). -/
theorem levelNetwork_laplacian_mulVec_succ_of_rule_of_mem {x : Plane} (hx : x ∈ vertices m) :
    ((levelNetwork (m + 1)).laplacian *ᵥ fun y ↦ v y) ⟨x, vertices_subset_vertices_succ m hx⟩ =
      ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) ⟨x, hx⟩ := by
  rw [← energyForm_single_left_of_mem, ← energyForm_single_left_of_mem,
    energyForm_succ_of_rule hv]

/-- **The rule solves the harmonic system at the new vertices.** If `v` follows the
`(2/5, 2/5, 1/5)` rule from level `m` to level `m + 1`, then its Laplacian in the level network of
level `m + 1` vanishes at every vertex of level `m + 1` outside `V_m`. -/
theorem levelNetwork_laplacian_mulVec_succ_of_rule_of_notMem {x : Plane}
    (hx₁ : x ∈ vertices (m + 1)) (hx : x ∉ vertices m) :
    ((levelNetwork (m + 1)).laplacian *ᵥ fun y ↦ v y) ⟨x, hx₁⟩ = 0 := by
  rw [← energyForm_single_left_of_mem hx₁, energyForm_succ_of_rule hv,
    energyForm_single_left_of_notMem hx]

/-- **Harmonicity passes up a level under the rule.** If `v` follows the `(2/5, 2/5, 1/5)` rule
from level `m` to level `m + 1` and is harmonic at a vertex `x` of the level network of level `m`,
then it is harmonic at `x` in the level network of level `m + 1`. -/
theorem harmonicAt_levelNetwork_succ_of_rule {x : Plane} (hx : x ∈ vertices m)
    (h : (levelNetwork m).HarmonicAt (fun y ↦ v y) ⟨x, hx⟩) :
    (levelNetwork (m + 1)).HarmonicAt (fun y ↦ v y) ⟨x, vertices_subset_vertices_succ m hx⟩ := by
  rw [ElectricalNetwork.harmonicAt_iff_laplacian_mulVec_apply_eq_zero] at h ⊢
  rw [levelNetwork_laplacian_mulVec_succ_of_rule_of_mem hv hx, h]

/-- **The rule gives harmonicity at the new vertices.** If `v` follows the `(2/5, 2/5, 1/5)` rule
from level `m` to level `m + 1`, then it is harmonic in the level network of level `m + 1` at
every vertex of level `m + 1` outside `V_m`. -/
theorem harmonicAt_levelNetwork_succ_of_rule_of_notMem {x : Plane}
    (hx₁ : x ∈ vertices (m + 1)) (hx : x ∉ vertices m) :
    (levelNetwork (m + 1)).HarmonicAt (fun y ↦ v y) ⟨x, hx₁⟩ := by
  rw [ElectricalNetwork.harmonicAt_iff_laplacian_mulVec_apply_eq_zero]
  exact levelNetwork_laplacian_mulVec_succ_of_rule_of_notMem hv hx₁ hx

end Rule

/-- The level form of level `m + 1` against the rule extension of `u` from level `m` is the
level-`m` form against `u`. -/
theorem energyForm_succ_ruleExtension_left (m : ℕ) (u v : Plane → ℝ) :
    energyForm (m + 1) (ruleExtension m u) v = energyForm m u v := by
  rw [energyForm_succ_of_rule_left (ruleExtension_wordMap_midpoint_eq_ruleExtension u)]
  exact energyForm_congr (eqOn_ruleExtension m u) fun _ _ ↦ rfl

/-- The level form of level `m + 1` of `u` against the rule extension of `v` from level `m` is the
level-`m` form of `u` against `v`. -/
theorem energyForm_succ_ruleExtension_right (m : ℕ) (u v : Plane → ℝ) :
    energyForm (m + 1) u (ruleExtension m v) = energyForm m u v := by
  rw [energyForm_comm, energyForm_succ_ruleExtension_left, energyForm_comm]

/-- **Level forms at a coarse level are level forms at every finer level.** For `m ≤ n`, the values
of `u` on `V_m` extend to a function `h` with `E_n(h, v) = E_m(u, v)` for every `v`, whose values
on `V_n` stay in any prescribed convex set containing the values of `u` on `V_m`. For the
indicator of a vertex `x` of level `m` and the interval `[0, 1]`, `h` is on `V_n` the piecewise
harmonic tent function at `x`. -/
theorem exists_eqOn_mapsTo_energyForm_eq {m n : ℕ} (hmn : m ≤ n) {u : Plane → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hu : Set.MapsTo u (vertices m) s) :
    ∃ h : Plane → ℝ, Set.EqOn h u (vertices m) ∧ Set.MapsTo h (vertices n) s ∧
      ∀ v, energyForm n h v = energyForm m u v := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨u, Set.eqOn_refl u _, hu, fun _ ↦ rfl⟩
  | succ n hmn ih =>
    obtain ⟨h, hu, hs', hE⟩ := ih
    exact ⟨ruleExtension n h,
      ((eqOn_ruleExtension n h).mono (monotone_vertices hmn)).trans hu,
      mapsTo_ruleExtension hs hs', fun v ↦ by rw [energyForm_succ_ruleExtension_left, hE]⟩

/-- **The Laplacian of level `m` in terms of level `m + 1`.** At a vertex `x` of level `m`, the
level-`m` Laplacian of any function `v` is its level-`(m + 1)` Laplacian at `x` plus a combination
of its level-`(m + 1)` Laplacians at the new vertices `F_w(midpoint(pᵢ₊₁, pᵢ₊₂))`. The weights are
the values there of the rule extension of the indicator of `x`. -/
theorem levelNetwork_laplacian_mulVec_eq_add_sum {m : ℕ} (v : Plane → ℝ) {x : Plane}
    (hx : x ∈ vertices m) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) ⟨x, hx⟩ =
      ((levelNetwork (m + 1)).laplacian *ᵥ fun y ↦ v y)
          ⟨x, vertices_subset_vertices_succ m hx⟩ +
        ∑ p : (Fin m → Fin 3) × Fin 3,
          ruleExtension m (Pi.single x 1)
              (sierpinskiIFS.wordMap (List.ofFn p.1)
                (midpoint ℝ (corner (p.2 + 1)) (corner (p.2 + 2)))) *
            ((levelNetwork (m + 1)).laplacian *ᵥ fun y ↦ v y)
              ⟨_, wordMap_midpoint_mem_vertices_succ p.1 p.2⟩ := by
  set u : Plane → ℝ := Pi.single x 1
  let q (p : (Fin m → Fin 3) × Fin 3) : Plane :=
    sierpinskiIFS.wordMap (List.ofFn p.1) (midpoint ℝ (corner (p.2 + 1)) (corner (p.2 + 2)))
  have hq : Function.Injective q := wordMap_midpoint_injective m
  have hqm (p) : q p ∉ vertices m := wordMap_midpoint_notMem_vertices p.1 p.2
  -- On the vertices of level `m + 1` the rule extension is a combination of indicators.
  have hsplit : Set.EqOn (ruleExtension m u)
      (u + ∑ p, ruleExtension m u (q p) • Pi.single (q p) (1 : ℝ)) (vertices (m + 1)) := by
    intro y hy
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    obtain hy | ⟨w, i, hwi⟩ := mem_vertices_succ_iff_mem_or_exists_midpoint.1 hy
    · rw [eqOn_ruleExtension m u hy, sum_eq_zero, add_zero]
      exact fun p _ ↦ by rw [ite_eq_right fun h : y = q p ↦ hqm p (h ▸ hy), mul_zero]
    · obtain rfl : q (w, i) = y := hwi
      have hu : u (q (w, i)) = 0 :=
        Pi.single_eq_of_ne (fun h : q (w, i) = x ↦ hqm (w, i) (h ▸ hx)) _
      simp [hu, hq.eq_iff]
  rw [← energyForm_single_left_of_mem hx, ← energyForm_succ_ruleExtension_left,
    energyForm_congr hsplit (Set.eqOn_refl v _), map_add, LinearMap.add_apply, map_sum,
    LinearMap.sum_apply, energyForm_single_left_of_mem (vertices_subset_vertices_succ m hx)]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
    energyForm_single_left_of_mem (wordMap_midpoint_mem_vertices_succ p.1 p.2)]

end TauCeti.SierpinskiGasket
