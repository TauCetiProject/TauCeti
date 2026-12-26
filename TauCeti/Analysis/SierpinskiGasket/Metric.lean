/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Resistance
import TauCeti.Analysis.SierpinskiGasket.Energy.Trace
import TauCeti.Analysis.SierpinskiGasket.Holder
import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric

/-!
# The resistance metric on the Sierpiński gasket

The trace of the energy on each vertex set is the level energy. Consequently, the resistance
of two vertices is their effective resistance in *any* level network containing them
(`resistance_eq_effResistance`). In particular it inherits the triangle inequality.
The variational definition on the plane gives infinite resistance between distinct points
if either lies outside the vertex set.

Energy self-similarity makes each cell map a contraction in resistance with factor `3/5`.
Applying the chain of corners estimate and Euclidean cell separation then gives a Hölder
bound with exponent `log (5/3) / log 2` (`exists_resistance_le`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, §7.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  p. 1203.
-/

public section

noncomputable section

open Set
open scoped ENNReal

namespace TauCeti.SierpinskiGasket

/-- **Consistency of effective resistances.** The resistance between two vertices is
their effective resistance at every level containing both. -/
theorem resistance_eq_effResistance (m : ℕ) {x y : Plane} (hx : x ∈ vertices m)
    (hy : y ∈ vertices m) :
    resistance x y = ENNReal.ofReal ((levelNetwork m).effResistance ⟨x, hx⟩ ⟨y, hy⟩) := by
  refine (resistance_le_ofReal_effResistance hx hy).antisymm ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hne : (⟨x, hx⟩ : vertices m) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
  have hN := (connected_levelNetwork m).preconnected
  obtain ⟨u, ⟨hu₁, hu₀⟩, hu⟩ := ((levelNetwork m).isLeast_dirichletEnergy hN hne).1
  -- Lift the finite minimiser to the plane, then minimise with its level values fixed.
  obtain ⟨f, rfl⟩ := Subtype.val_injective.surjective_comp_right u
  obtain ⟨g, hg, hE⟩ := (isLeast_energyLimit m f).1
  have h := inv_energyLimit_le_resistance (x := x) (y := y) ((hg hx).trans hu₁) ((hg hy).trans hu₀)
  simp only [Function.comp_def] at hu
  rw [hE, energy_def, hu,
    ENNReal.ofReal_inv_of_pos ((levelNetwork m).effResistance_pos hN hne), inv_inv] at h
  exact h

/-- Distinct corners are at resistance `2/3`. -/
theorem resistance_corner {i j : Fin 3} (hij : i ≠ j) :
    resistance (corner i) (corner j) = 2 / 3 := by
  rw [resistance_eq_effResistance 0 (corner_mem_vertices 0 i) (corner_mem_vertices 0 j),
    effResistance_levelNetwork_zero_corner hij, ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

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

/-- Resistance separates points. -/
@[simp]
theorem resistance_eq_zero_iff {x y : Plane} : resistance x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun e ↦ e ▸ resistance_self x⟩
  by_contra hxy
  obtain ⟨hx, hy⟩ := (resistance_lt_top_iff hxy).mp (h ▸ ENNReal.zero_lt_top)
  obtain ⟨k, hk⟩ := mem_vertexSet.mp hx
  obtain ⟨l, hl⟩ := mem_vertexSet.mp hy
  rw [resistance_eq_effResistance (max k l) (monotone_vertices (le_max_left _ _) hk)
    (monotone_vertices (le_max_right _ _) hl)] at h
  exact (ENNReal.ofReal_pos.mpr ((levelNetwork _).effResistance_pos
    (connected_levelNetwork _).preconnected (fun e ↦ hxy (congrArg Subtype.val e)))).ne' h

/-- The triangle inequality for resistance, including the infinite values off the vertices. -/
theorem resistance_triangle (x y z : Plane) :
    resistance x z ≤ resistance x y + resistance y z := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rcases eq_or_ne y z with rfl | hyz
  · simp
  rcases eq_top_or_lt_top (resistance x y) with h | h
  · simp [h]
  rcases eq_top_or_lt_top (resistance y z) with h' | h'
  · simp [h']
  obtain ⟨hx, hy⟩ := (resistance_lt_top_iff hxy).mp h
  have hz := ((resistance_lt_top_iff hyz).mp h').2
  obtain ⟨i, hi⟩ := mem_vertexSet.mp hx
  obtain ⟨j, hj⟩ := mem_vertexSet.mp hy
  obtain ⟨k, hk⟩ := mem_vertexSet.mp hz
  let m := max (max i j) k
  have hxm := monotone_vertices (show i ≤ m by omega) hi
  have hym := monotone_vertices (show j ≤ m by omega) hj
  have hzm := monotone_vertices (show k ≤ m by omega) hk
  rw [resistance_eq_effResistance m hxm hzm, resistance_eq_effResistance m hxm hym,
    resistance_eq_effResistance m hym hzm]
  exact (ENNReal.ofReal_le_ofReal ((levelNetwork m).effResistance_triangle _ _ _)).trans
    ENNReal.ofReal_add_le

/-- The resistance of the images under a word of length `m` is at most `(3/5)^m` times
the original resistance. -/
theorem resistance_wordMap_le (w : List (Fin 3)) (x y : Plane) :
    resistance (sierpinskiIFS.wordMap w x) (sierpinskiIFS.wordMap w y) ≤
      (3 / 5 : ℝ≥0∞) ^ w.length * resistance x y := by
  rw [← inv_inv (_ * resistance x y), resistance_le_inv_iff]
  intro f hx hy
  have h := inv_energyLimit_le_resistance (x := x) (y := y)
    (f := f ∘ sierpinskiIFS.wordMap w) hx hy
  rw [ENNReal.inv_le_iff_inv_le] at h
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by finiteness)),
    ENNReal.inv_pow, ENNReal.inv_div (by simp) (by simp),
    energyLimit_eq_sum_comp_wordMap w.length f]
  refine (mul_le_mul_right h _).trans ?_
  gcongr
  simpa using Finset.single_le_sum (f := fun v : Fin w.length → Fin 3 ↦
    energyLimit (f ∘ sierpinskiIFS.wordMap (List.ofFn v))) (fun _ _ ↦ bot_le)
    (Finset.mem_univ w.get)

/-- The triangle inequality for real-valued resistance holds whenever the intermediate
point is a vertex. If an endpoint is a nonvertex the left side is zero. -/
theorem toReal_resistance_triangle {x y z : Plane} (hy : y ∈ vertexSet) :
    (resistance x z).toReal ≤ (resistance x y).toReal + (resistance y z).toReal := by
  rcases le_or_gt (resistance x z).toReal 0 with h | h
  · exact h.trans (by positivity)
  obtain ⟨hpos, hfin⟩ := ENNReal.toReal_pos_iff.mp h
  have hxz := mt resistance_eq_zero_iff.mpr hpos.ne'
  obtain ⟨hx, hz⟩ := (resistance_lt_top_iff hxz).mp hfin
  exact ENNReal.toReal_le_add (resistance_triangle x y z)
    (resistance_lt_top hx hy).ne (resistance_lt_top hy hz).ne

/-- The resistance between any two corners of a level-`m` cell is at most
`(2/3)(3/5)^m`. -/
theorem toReal_resistance_wordMap_corner_le (w : List (Fin 3)) (i j : Fin 3) :
    (resistance (sierpinskiIFS.wordMap w (corner i))
      (sierpinskiIFS.wordMap w (corner j))).toReal ≤ 2 / 3 * (3 / 5) ^ w.length := by
  rcases eq_or_ne i j with rfl | hij
  · rw [resistance_self, ENNReal.toReal_zero]
    positivity
  have h := resistance_wordMap_le w (corner i) (corner j)
  rw [resistance_corner hij] at h
  simpa [ENNReal.toReal_mul, mul_comm] using ENNReal.toReal_mono (by finiteness) h

/-- A vertex in the solid triangle of a cell lies at resistance at most `(5/3)(3/5)^m`
from each of its corners. The empty word gives a bound from any vertex to the boundary. -/
theorem resistance_wordMap_corner_le_of_mem {w : List (Fin 3)} {x : Plane}
    (hx : x ∈ vertexSet) (hw : x ∈ sierpinskiIFS.wordMap w '' convexHull ℝ (range corner))
    (i : Fin 3) :
    resistance x (sierpinskiIFS.wordMap w (corner i)) ≤
      ENNReal.ofReal (5 / 3 * (3 / 5) ^ w.length) := by
  have hxw : x ∈ sierpinskiIFS.wordMap w '' vertexSet := by
    rw [wordMap_image_vertexSet_eq_inter]
    exact ⟨hx, hw⟩
  rw [ENNReal.le_ofReal_iff_toReal_le
    (resistance_lt_top hx (wordMap_corner_mem_vertexSet w i)).ne (by positivity)]
  refine (le_mul_pow_div_one_sub_of_corner_bound (d := fun x y ↦ (resistance x y).toReal)
    (by norm_num : (3 : ℝ) / 5 < 1) (fun _ _ _ _ _ hc ↦ toReal_resistance_triangle hc)
    toReal_resistance_wordMap_corner_le hxw i).trans_eq ?_
  ring

/-- **Euclidean comparison.** Resistance on the vertices is Hölder bounded in the
Euclidean distance with exponent `log (5/3) / log 2`. -/
theorem exists_resistance_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ vertexSet, ∀ y ∈ vertexSet,
      resistance x y ≤ ENNReal.ofReal (C * dist x y ^ (Real.log (5 / 3) / Real.log 2)) := by
  let d (x y : Plane) := (resistance x y).toReal
  have htri : ∀ x ∈ vertexSet, ∀ y ∈ vertexSet, ∀ z ∈ vertexSet, d x y ≤ d x z + d z y :=
    fun _ _ _ _ _ hz ↦ toReal_resistance_triangle hz
  refine ⟨2 * (10 / 3) * (4 / √3) ^ (Real.log (5 / 3) / Real.log 2), by positivity,
    fun x hx y hy ↦ ?_⟩
  rw [ENNReal.le_ofReal_iff_toReal_le (resistance_lt_top hx hy).ne (by positivity)]
  refine le_mul_dist_rpow_log_div_log_of_cell_bound (C := 10 / 3)
    vertexSet_subset_convexHull Subset.rfl
    (fun _ h ↦ exists_mem_wordMap_image_vertexSet h) htri (fun w a _ ha b _ hb ↦ ?_) hx hy
  refine (le_two_mul_mul_pow_div_one_sub_of_corner_bound (by norm_num : (3 : ℝ) / 5 < 1)
    htri toReal_resistance_wordMap_corner_le ha hb).trans_eq ?_
  ring

end TauCeti.SierpinskiGasket
