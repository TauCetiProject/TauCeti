/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Resistance
import TauCeti.Analysis.SierpinskiGasket.Renormalisation
import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric

/-!
# The effective resistances between the vertices of level `1` of the Sierpiński gasket

The vertices of level `1` of the Sierpiński gasket are the corners `p₀, p₁, p₂` and the midpoints
`qᵢ = midpoint(pᵢ₊₁, pᵢ₊₂)` of the sides (`midpointVertex`), `qᵢ` being opposite to `pᵢ`. This file
computes the effective resistance between any two of them in the networks of every level `m + 1`:

* `pᵢ` and `pⱼ` for `i ≠ j` have effective resistance `2/3`
  (`TauCeti.SierpinskiGasket.effResistance_levelNetwork_corner`, at every level);
* `pᵢ` and `qⱼ` for `i ≠ j`, a corner and the midpoint of an adjacent side, have effective
  resistance `11/30` (`effResistance_corner_midpointVertex_of_ne`);
* `pᵢ` and `qᵢ`, a corner and the midpoint of the opposite side, have effective resistance `1/2`
  (`effResistance_corner_midpointVertex_self`);
* `qᵢ` and `qⱼ` for `i ≠ j` have effective resistance `4/15`
  (`effResistance_midpointVertex_midpointVertex`).

The effective resistances do not depend on the level, so the computation takes place at level `1`.
There the potential of least energy is written down, and Dirichlet's principle is an identity
between the energy `E₁` of a function and that of its difference from this potential.

Two consequences:

* *The factor `(5/3)^m` keeps the resistances constant.* With conductance `1` on every edge, the
  effective resistance between two corners at level `m` is `(2/3) (5/3)^m`
  (`effResistance_unitNetwork_levelGraph_corner`), which tends to infinity.
* *Corners of a cell.* Two corners of the triangle have effective resistance `2/3`, and by scaling
  two corners of a cell of level `k` have effective resistance at most `(2/3) (3/5)^k`. For `k ≥ 1`
  this is strict (`effResistance_wordMap_corner_lt`), because the rest of the gasket offers further
  paths: the constant `2/3` can be replaced by `11/18` (`effResistance_wordMap_corner_le`), which
  is attained at `k = 1` by a corner of the triangle and the midpoint of an adjacent side.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  p. 1203.
-/

public section

noncomputable section

namespace TauCeti.Examples.SierpinskiGasketResistance

open TauCeti SierpinskiGasket Finset Filter

/-! ### The vertices and the energy of level `1` -/

/-- The midpoint `qᵢ` of the side opposite the corner `pᵢ`, as a vertex of level `m + 1`. -/
def midpointVertex (m : ℕ) (i : Fin 3) : ↥(vertices (m + 1)) :=
  ⟨midpoint ℝ (corner (i + 1)) (corner (i + 2)), monotone_vertices (Nat.le_add_left 1 m)
    (by simpa using wordMap_midpoint_mem_vertices_succ (m := 0) Fin.elim0 i)⟩

@[simp]
theorem coe_midpointVertex (m : ℕ) (i : Fin 3) :
    (midpointVertex m i : Plane) = midpoint ℝ (corner (i + 1)) (corner (i + 2)) := (rfl)

/-- The six vertices of level `1`: the corners `pᵢ` and the midpoints `qᵢ`. -/
private def levelOnePoint : Fin 3 ⊕ Fin 3 → Plane :=
  Sum.elim corner fun i ↦ midpoint ℝ (corner (i + 1)) (corner (i + 2))

private theorem levelOnePoint_mem_vertices (s : Fin 3 ⊕ Fin 3) : levelOnePoint s ∈ vertices 1 := by
  rcases s with i | i
  · exact corner_mem_vertices 1 i
  · exact (midpointVertex 0 i).property

private theorem levelOnePoint_injective : Function.Injective levelOnePoint := by
  refine corner_injective.sumElim (fun i j h ↦ ?_) fun i j h ↦ ?_
  · exact congrArg Prod.snd (wordMap_midpoint_injective 0 (a₁ := (Fin.elim0, i))
      (a₂ := (Fin.elim0, j)) (by simpa using h))
  · exact wordMap_midpoint_notMem_vertices (m := 0) Fin.elim0 j (by simpa using ⟨i, h⟩)

/-- The energy of the values `v` at the six vertices of level `1`. The cell at `pᵢ` has the corners
`pᵢ`, `qᵢ₊₁` and `qᵢ₊₂`. -/
private def levelOneEnergy (v : Fin 3 ⊕ Fin 3 → ℝ) : ℝ :=
  5 / 3 * ((v (.inl 0) - v (.inr 1)) ^ 2 + (v (.inl 0) - v (.inr 2)) ^ 2 +
    (v (.inl 1) - v (.inr 2)) ^ 2 + (v (.inl 1) - v (.inr 0)) ^ 2 +
    (v (.inl 2) - v (.inr 0)) ^ 2 + (v (.inl 2) - v (.inr 1)) ^ 2 +
    (v (.inr 0) - v (.inr 1)) ^ 2 + (v (.inr 1) - v (.inr 2)) ^ 2 +
    (v (.inr 2) - v (.inr 0)) ^ 2)

private theorem energy_one_eq (g : Plane → ℝ) :
    energy 1 g = levelOneEnergy (g ∘ levelOnePoint) := by
  simp only [energy_succ, energy_zero, Function.comp_apply, cellMap_apply, Fin.sum_univ_three,
    Fin.isValue, Fin.reduceAdd, midpoint_self, midpoint_comm (corner 1) (corner 0),
    midpoint_comm (corner 0) (corner 2), midpoint_comm (corner 2) (corner 1), levelOneEnergy,
    levelOnePoint, Sum.elim_inl, Sum.elim_inr]
  ring

/-- **A certificate for an effective resistance between two vertices of level `1`.** Let the
potential `u` be `1` at `s` and `0` at `t`, with energy `c`, and suppose that every other such
potential `v` has the energy `c + E₁(v - u)`. Then the effective resistance is `c⁻¹`, at every
level. -/
private theorem effResistance_levelOnePoint_eq_inv (m : ℕ) {s t : Fin 3 ⊕ Fin 3}
    {u : Fin 3 ⊕ Fin 3 → ℝ} {c : ℝ} (hus : u s = 1) (hut : u t = 0) (hu : levelOneEnergy u = c)
    (h : ∀ v : Fin 3 ⊕ Fin 3 → ℝ, v s = 1 → v t = 0 →
      levelOneEnergy v = c + levelOneEnergy (v - u)) :
    (levelNetwork (m + 1)).effResistance
      ⟨levelOnePoint s, monotone_vertices (Nat.le_add_left 1 m) (levelOnePoint_mem_vertices s)⟩
      ⟨levelOnePoint t, monotone_vertices (Nat.le_add_left 1 m) (levelOnePoint_mem_vertices t)⟩ =
        c⁻¹ := by
  have hst : levelOnePoint s ≠ levelOnePoint t := fun hst ↦ by
    rw [levelOnePoint_injective hst, hut] at hus
    exact zero_ne_one hus
  have hc : IsLeast (energy 1 '' {f | f (levelOnePoint s) = 1 ∧ f (levelOnePoint t) = 0}) c := by
    obtain ⟨g, rfl⟩ : ∃ g : Plane → ℝ, g ∘ levelOnePoint = u :=
      levelOnePoint_injective.surjective_comp_right u
    refine ⟨⟨g, ⟨hus, hut⟩, (energy_one_eq g).trans hu⟩, ?_⟩
    rintro _ ⟨f, ⟨hfs, hft⟩, rfl⟩
    rw [energy_one_eq, h _ hfs hft, levelOneEnergy]
    exact le_add_of_nonneg_right (by positivity)
  rw [effResistance_levelNetwork_eq_of_le (Nat.le_add_left 1 m) (levelOnePoint_mem_vertices s)
    (levelOnePoint_mem_vertices t), ← (isLeast_energy_inv_effResistance
      (levelOnePoint_mem_vertices s) (levelOnePoint_mem_vertices t) hst).unique hc, inv_inv]

/-! ### The effective resistances between the vertices of level `1` -/

/-- **A corner and the midpoint of an adjacent side** have effective resistance `11/30` in the
network of every level `m + 1`. -/
theorem effResistance_corner_midpointVertex_of_ne (m : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    (levelNetwork (m + 1)).effResistance ⟨corner i, corner_mem_vertices (m + 1) i⟩
      (midpointVertex m j) = 11 / 30 := by
  have h := effResistance_levelOnePoint_eq_inv m (s := .inl i) (t := .inr j) (c := 30 / 11)
    (u := Sum.elim (fun l ↦ if l = i then 1 else if l = j then 3 / 11 else 1 / 11)
      fun l ↦ if l = i then 2 / 11 else if l = j then 0 else 4 / 11)
    (by simp) (by simp [hij.symm])
    (by fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [levelOneEnergy])
    (fun v hs ht ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp_all [levelOneEnergy]; ring))
  simpa [levelOnePoint, midpointVertex] using h

/-- **A corner and the midpoint of the opposite side** have effective resistance `1/2` in the
network of every level `m + 1`. -/
theorem effResistance_corner_midpointVertex_self (m : ℕ) (i : Fin 3) :
    (levelNetwork (m + 1)).effResistance ⟨corner i, corner_mem_vertices (m + 1) i⟩
      (midpointVertex m i) = 1 / 2 := by
  have h := effResistance_levelOnePoint_eq_inv m (s := .inl i) (t := .inr i) (c := 2)
    (u := Sum.elim (fun l ↦ if l = i then 1 else 1 / 5) fun l ↦ if l = i then 0 else 2 / 5)
    (by simp) (by simp) (by fin_cases i <;> norm_num [levelOneEnergy])
    (fun v hs ht ↦ by
      fin_cases i <;> (simp_all [levelOneEnergy]; ring))
  simpa [levelOnePoint, midpointVertex] using h

/-- **The midpoints of two sides** have effective resistance `4/15` in the network of every level
`m + 1`. -/
theorem effResistance_midpointVertex_midpointVertex (m : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    (levelNetwork (m + 1)).effResistance (midpointVertex m i) (midpointVertex m j) = 4 / 15 := by
  have h := effResistance_levelOnePoint_eq_inv m (s := .inr i) (t := .inr j) (c := 15 / 4)
    (u := Sum.elim (fun l ↦ if l = i then 1 / 4 else if l = j then 3 / 4 else 1 / 2)
      fun l ↦ if l = i then 1 else if l = j then 0 else 1 / 2)
    (by simp) (by simp [hij.symm])
    (by fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [levelOneEnergy])
    (fun v hs ht ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp_all [levelOneEnergy]; ring))
  simpa [levelOnePoint, midpointVertex] using h

/-! ### Unit conductances -/

/-- **Without the factor `(5/3)^m`** the effective resistance between two corners depends on the
level: with conductance `1` on every edge of level `m` it is `(2/3) (5/3)^m`. -/
theorem effResistance_unitNetwork_levelGraph_corner (m : ℕ) [DecidableRel (levelGraph m).Adj]
    {i j : Fin 3} (hij : i ≠ j) :
    (levelGraph m).unitNetwork.effResistance ⟨corner i, corner_mem_vertices m i⟩
      ⟨corner j, corner_mem_vertices m j⟩ = 2 / 3 * (5 / 3) ^ m := by
  have hN : levelNetwork m = (levelGraph m).unitNetwork.reweight fun _ ↦ (5 / 3) ^ m := by
    ext x y
    simp
  have h := effResistance_levelNetwork_corner m hij
  rw [hN, ElectricalNetwork.effResistance_reweight_const, inv_mul_eq_iff_eq_mul₀ (by positivity)]
    at h
  rw [h, mul_comm]
  norm_num

/-- With unit conductances the effective resistance between two corners tends to infinity. -/
theorem tendsto_effResistance_unitNetwork_levelGraph_corner
    [∀ m, DecidableRel (levelGraph m).Adj] {i j : Fin 3} (hij : i ≠ j) :
    Tendsto (fun m ↦ (levelGraph m).unitNetwork.effResistance
      ⟨corner i, corner_mem_vertices m i⟩ ⟨corner j, corner_mem_vertices m j⟩) atTop atTop := by
  simp only [effResistance_unitNetwork_levelGraph_corner _ hij]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)

/-! ### Two corners of a cell -/

/-- The corners of the cell of level `1` at `pₖ` are `pₖ` and the midpoints `qₗ` with `l ≠ k`. -/
private theorem cellMap_corner_eq_or (k i : Fin 3) :
    cellMap k (corner i) = corner k ∨
      ∃ l ≠ k, cellMap k (corner i) = midpoint ℝ (corner (l + 1)) (corner (l + 2)) := by
  rw [cellMap_apply]
  obtain rfl | rfl | rfl : i = k ∨ i = k + 1 ∨ i = k + 2 := by decide +revert
  · exact .inl (midpoint_self ℝ _)
  · exact .inr ⟨k + 2, by decide +revert, by rw [add_assoc, add_assoc]; simp⟩
  · exact .inr ⟨k + 1, by decide +revert, by rw [add_assoc, add_assoc, midpoint_comm]; simp⟩

/-- Two corners of a cell of level `1` have effective resistance at most `11/30` at level `1`. -/
private theorem effResistance_le_of_eq_or {k : Fin 3} {x y : Plane}
    (h : ∀ z ∈ ({x, y} : Set Plane), z = corner k ∨
      ∃ l ≠ k, z = midpoint ℝ (corner (l + 1)) (corner (l + 2)))
    (hx : x ∈ vertices 1) (hy : y ∈ vertices 1) :
    (levelNetwork 1).effResistance ⟨x, hx⟩ ⟨y, hy⟩ ≤ 11 / 30 := by
  obtain rfl | ⟨l, hl, rfl⟩ := h x (by simp) <;> obtain rfl | ⟨l', hl', rfl⟩ := h y (by simp)
  · simp; norm_num
  · exact (effResistance_corner_midpointVertex_of_ne 0 hl'.symm).le
  · rw [ElectricalNetwork.effResistance_comm]
    exact (effResistance_corner_midpointVertex_of_ne 0 hl.symm).le
  · rcases eq_or_ne l l' with rfl | hll
    · simp; norm_num
    · exact (effResistance_midpointVertex_midpointVertex 0 hll).trans_le (by norm_num)

/-- **Two corners of a cell** of level `k ≥ 1` have effective resistance at most
`(11/18) (3/5)^k` in every level network containing them. For `k = 1` this is `11/30`, attained in
`effResistance_corner_midpointVertex_of_ne`. -/
theorem effResistance_wordMap_corner_le {n : ℕ} {w : List (Fin 3)} (hw : w ≠ [])
    (hn : w.length ≤ n) (i j : Fin 3) :
    (levelNetwork n).effResistance
      ⟨sierpinskiIFS.wordMap w (corner i), monotone_vertices hn (wordMap_corner_mem_vertices w i)⟩
      ⟨sierpinskiIFS.wordMap w (corner j), monotone_vertices hn (wordMap_corner_mem_vertices w j)⟩ ≤
        11 / 18 * (3 / 5) ^ w.length := by
  obtain ⟨v, k, rfl⟩ : ∃ v k, w = v ++ [k] :=
    ⟨w.dropLast, w.getLast hw, (List.dropLast_append_getLast hw).symm⟩
  have hmem {x : Plane} (hx : x ∈ vertices 1) :
      sierpinskiIFS.wordMap v x ∈ vertices (v.length + 1) := by
    obtain ⟨u, l, rfl⟩ := mem_vertices.1 hx
    simpa [IFS.wordMap_append] using wordMap_corner_mem_vertices (v ++ List.ofFn u) l
  have hcell (l : Fin 3) : cellMap k (corner l) ∈ vertices 1 :=
    cellMap_mem_vertices_succ k (corner_mem_vertices 0 l)
  -- The cell `F_v` contributes `(5/3)^|v| E₁(g ∘ F_v)` to the energy of `g` at level `|v| + 1`.
  have key := ElectricalNetwork.mul_effResistance_le_of_mul_dirichletEnergy_comp_le
    (N := levelNetwork 1) (N' := levelNetwork (v.length + 1))
    (ι := fun x ↦ ⟨sierpinskiIFS.wordMap v x, hmem x.property⟩) (c := (5 / 3) ^ v.length)
    (connected_levelNetwork 1).preconnected (fun g ↦ by
      obtain ⟨G, rfl⟩ : ∃ G : Plane → ℝ, (fun x : ↥(vertices (v.length + 1)) ↦ G x) = g :=
        Subtype.val_injective.surjective_comp_right g
      have hle := Finset.single_le_sum (s := univ)
        (f := fun u : Fin v.length → Fin 3 ↦
          energy 1 (G ∘ sierpinskiIFS.wordMap (List.ofFn u)))
        (fun u _ ↦ energy_nonneg 1 _) (mem_univ v.get)
      rw [List.ofFn_get, energy_def] at hle
      rw [← energy_def, energy_add_eq_sum_comp_wordMap]
      exact mul_le_mul_of_nonneg_left hle (by positivity))
    ⟨_, hcell i⟩ ⟨_, hcell j⟩
  have hone := key.trans (effResistance_le_of_eq_or (k := k)
    (by rintro z (rfl | rfl) <;> exact cellMap_corner_eq_or k _) (hcell i) (hcell j))
  have hpow : (5 / 3 : ℝ) ^ v.length * (3 / 5) ^ v.length = 1 := by
    rw [← mul_pow]
    norm_num
  have heq := effResistance_levelNetwork_eq_of_le (m := v.length + 1) (n := n) (by simpa using hn)
    (hmem (hcell i)) (hmem (hcell j))
  simp only [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil, Function.comp_apply,
    sierpinskiIFS_apply, id_eq, List.length_append, List.length_singleton, pow_succ, heq]
  have hpos : (0 : ℝ) < (5 / 3) ^ v.length := by positivity
  refine le_of_mul_le_mul_left (hone.trans_eq ?_) hpos
  linear_combination (-11 / 30 : ℝ) * hpow

/-- **The rest of the gasket offers further paths.** Scaling the effective resistance `2/3` between
two corners of the triangle bounds that between two corners of a cell of level `k` by
`(2/3) (3/5)^k`; for `k ≥ 1` the inequality is strict. -/
theorem effResistance_wordMap_corner_lt {n : ℕ} {w : List (Fin 3)} (hw : w ≠ [])
    (hn : w.length ≤ n) (i j : Fin 3) :
    (levelNetwork n).effResistance
      ⟨sierpinskiIFS.wordMap w (corner i), monotone_vertices hn (wordMap_corner_mem_vertices w i)⟩
      ⟨sierpinskiIFS.wordMap w (corner j), monotone_vertices hn (wordMap_corner_mem_vertices w j)⟩ <
        2 / 3 * (3 / 5) ^ w.length :=
  (effResistance_wordMap_corner_le hw hn i j).trans_lt
    (mul_lt_mul_of_pos_right (by norm_num) (by positivity))

end TauCeti.Examples.SierpinskiGasketResistance
