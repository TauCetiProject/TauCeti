/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Regular
public import TauCeti.NumberTheory.Markoff.VietaGroup
public import TauCeti.NumberTheory.Markoff.TraceVietaGroup

import Mathlib.Algebra.Regular.Basic
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.GroupAction.Orbit.Basic

/-!
# The factor-three twist between the two Markoff surfaces

Multiplying every coordinate by `3` carries the coefficient-three Markoff surface
`y₀² + y₁² + y₂² = 3 y₀ y₁ y₂` into Chen's trace-coordinate surface `x₀² + x₁² + x₂² = x₀ x₁ x₂`,
since `M(3y) = 9 Φ(y)` for the two Markoff forms `M` and `Φ`, and it turns the move
`y_i ↦ 3 y_{i+1} y_{i+2} - y_i` into the move `x_i ↦ x_{i+1} x_{i+2} - x_i`. Over every
commutative ring it therefore intertwines the moves; when `3` is a unit it is a bijection between
the nonzero loci, so it identifies the two Vieta groups, the two Markoff groups and the two Markoff
graphs.

Over `𝔽₃` the twist is the zero map: the coefficient-three nonzero locus has eight points, while
the trace-coordinate one is empty. Away from `3`, statements about the trace-coordinate surface,
such as the giant orbit theorem of Bourgain, Gamburd and Sarnak, transfer to the
coefficient-three surface, where Chen's divisibility theorem applies.

## Main definitions

* `TauCeti.markoffTwistEquiv`: if `3` is a unit, `y ↦ 3 y` as an equivalence from the
  coefficient-three nonzero locus onto the trace-coordinate one.
* `TauCeti.markoffTwistGraphIso`: the same map as an isomorphism of Markoff graphs.

## Main results

* `TauCeti.markoffHurwitzForm_one_three_smul`: `M(3y) = 9 Φ(y)`.
* `TauCeti.markoffHurwitzMove_one_three_smul`: the twist intertwines the moves.
* `TauCeti.three_smul_mem_traceMarkoffSetNonzero_iff`: if `3` is not a zero divisor, `3 y` lies
  in the trace-coordinate nonzero locus exactly when `y` lies in the coefficient-three one.
* `TauCeti.map_permCongrHom_markoffTwistEquiv_markoffVietaGroup` and
  `TauCeti.map_permCongrHom_markoffTwistEquiv_markoffGroup`: the twist conjugates the Vieta
  and Markoff groups onto their trace-coordinate counterparts.
* `TauCeti.image_markoffTwistEquiv_orbit_markoffGroup`: it carries Markoff group orbits to
  Markoff group orbits.
* `TauCeti.traceMarkoffNonzeroGraph_connected_iff`: the two Markoff graphs are connected
  together.

## References

* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. 199 (2024), 301–443, §1.2.1, footnote 3, and §5.5.
* J. Bourgain, A. Gamburd and P. Sarnak, *Markoff surfaces and strong approximation: 1*,
  arXiv:1607.01530, §1.
-/

public section

namespace TauCeti

open MulAction

variable {R : Type*} [CommRing R]

/-! ### The twist on ordered triples -/

/-- The trace-coordinate form of a tripled triple is nine times its coefficient-three Markoff
form: `M(3y) = 9 Φ(y)`. -/
theorem markoffHurwitzForm_one_three_smul (y : Fin 3 → R) :
    markoffHurwitzForm 1 ((3 : R) • y) = 9 * markoffForm y := by
  rw [markoffHurwitzForm_smul (n := 1), one_mul, pow_one, markoffHurwitzForm_three]
  norm_num

/-- Tripling the coordinates carries the coefficient-three Markoff surface into the
trace-coordinate surface. -/
theorem three_smul_mem_markoffHurwitzSet_one {y : Fin 3 → R} (hy : y ∈ markoffSet R) :
    (3 : R) • y ∈ markoffHurwitzSet 3 (1 : R) 0 := by
  rw [mem_markoffHurwitzSet_iff_markoffHurwitzForm_eq, markoffHurwitzForm_one_three_smul,
    mem_markoffSet_iff_markoffForm_eq_zero.mp hy, mul_zero]

/-- If `3` is not a zero divisor, `3 y` lies on the trace-coordinate surface exactly when `y` lies
on the coefficient-three Markoff surface. -/
theorem three_smul_mem_markoffHurwitzSet_one_iff (h : IsLeftRegular (3 : R)) {y : Fin 3 → R} :
    (3 : R) • y ∈ markoffHurwitzSet 3 (1 : R) 0 ↔ y ∈ markoffSet R := by
  rw [mem_markoffHurwitzSet_iff_markoffHurwitzForm_eq, markoffHurwitzForm_one_three_smul,
    mem_markoffSet_iff_markoffForm_eq_zero, show (9 : R) = 3 * 3 by norm_num,
    (h.mul h).mul_left_eq_zero_iff]

/-- If `3` is not a zero divisor, `3 y` lies in the trace-coordinate nonzero locus exactly when `y`
lies in the coefficient-three nonzero locus. -/
theorem three_smul_mem_traceMarkoffSetNonzero_iff (h : IsLeftRegular (3 : R)) {y : Fin 3 → R} :
    (3 : R) • y ∈ traceMarkoffSetNonzero R ↔ y ∈ markoffSetNonzero R := by
  rw [mem_traceMarkoffSetNonzero, mem_markoffSetNonzero, three_smul_mem_markoffHurwitzSet_one_iff h]
  refine and_congr_right fun _ => not_congr ⟨fun hy => funext fun i => ?_, fun hy => ?_⟩
  · exact h.mul_left_eq_zero_iff.mp (congrFun hy i)
  · exact funext fun i => by simp [hy]

/-- Tripling the coordinates turns the coefficient-three Vieta move at `i` into the
coefficient-one Vieta move at `i`. -/
theorem markoffHurwitzMove_one_three_smul (i : Fin 3) (y : Fin 3 → R) :
    markoffHurwitzMove 1 i ((3 : R) • y) = (3 : R) • markoffVieta i y := by
  rw [markoffHurwitzMove_smul (n := 1), one_mul, pow_one, markoffHurwitzMove_three]

/-! ### The twist as an equivalence of nonzero loci -/

/-- If `3` is a unit, tripling the coordinates is an equivalence from the nonzero locus of the
coefficient-three Markoff surface onto the nonzero locus of the trace-coordinate surface. Its
inverse divides every coordinate by `3`. -/
noncomputable def markoffTwistEquiv (h : IsUnit (3 : R)) :
    markoffSetNonzero R ≃ traceMarkoffSetNonzero R :=
  (MulAction.toPerm h.unit).subtypeEquiv fun y => by
    rw [MulAction.toPerm_apply, Units.smul_def, IsUnit.unit_spec,
      three_smul_mem_traceMarkoffSetNonzero_iff h.isRegular.left]

/-- The twist multiplies every coordinate by `3`. -/
@[simp]
theorem coe_markoffTwistEquiv_apply (h : IsUnit (3 : R)) (y : markoffSetNonzero R) :
    (markoffTwistEquiv h y : Fin 3 → R) = (3 : R) • (y : Fin 3 → R) := by
  simp [markoffTwistEquiv, Units.smul_def]

/-- The inverse twist multiplies every coordinate by the inverse of `3`. -/
@[simp]
theorem coe_markoffTwistEquiv_symm_apply (h : IsUnit (3 : R)) (x : traceMarkoffSetNonzero R) :
    ((markoffTwistEquiv h).symm x : Fin 3 → R) = ((h.unit⁻¹ : Rˣ) : R) • (x : Fin 3 → R) := by
  simp [markoffTwistEquiv, Units.smul_def]

/-- The twist intertwines the coefficient-three move `R_i` with the coefficient-one move `V_i`. -/
theorem markoffTwistEquiv_markoffVietaPerm (h : IsUnit (3 : R)) (i : Fin 3)
    (y : markoffSetNonzero R) :
    markoffTwistEquiv h (markoffVietaPerm R i y) =
      traceMarkoffVietaPerm R i (markoffTwistEquiv h y) :=
  Subtype.ext (by simp [markoffHurwitzMove_one_three_smul])

/-- The twist commutes with the coordinate permutations. -/
theorem markoffTwistEquiv_markoffPermHom (h : IsUnit (3 : R)) (σ : Equiv.Perm (Fin 3))
    (y : markoffSetNonzero R) :
    markoffTwistEquiv h (markoffPermHom R σ y) =
      traceMarkoffPermHom R σ (markoffTwistEquiv h y) :=
  Subtype.ext (funext fun _ => by simp)

/-- Conjugating the coefficient-three move `R_i` by the twist gives the coefficient-one move. -/
@[simp]
theorem permCongr_markoffTwistEquiv_markoffVietaPerm (h : IsUnit (3 : R)) (i : Fin 3) :
    (markoffTwistEquiv h).permCongr (markoffVietaPerm R i) = traceMarkoffVietaPerm R i :=
  Equiv.ext fun x => by
    rw [Equiv.permCongr_apply, markoffTwistEquiv_markoffVietaPerm, Equiv.apply_symm_apply]

/-- Conjugating a coordinate permutation by the twist gives the same coordinate permutation. -/
@[simp]
theorem permCongr_markoffTwistEquiv_markoffPermHom (h : IsUnit (3 : R))
    (σ : Equiv.Perm (Fin 3)) :
    (markoffTwistEquiv h).permCongr (markoffPermHom R σ) = traceMarkoffPermHom R σ :=
  Equiv.ext fun x => by
    rw [Equiv.permCongr_apply, markoffTwistEquiv_markoffPermHom, Equiv.apply_symm_apply]

/-! ### Groups, orbits and graphs -/

/-- If `3` is a unit, the twist conjugates the coefficient-three Vieta group onto the Vieta group
of the trace-coordinate surface. -/
theorem map_permCongrHom_markoffTwistEquiv_markoffVietaGroup (h : IsUnit (3 : R)) :
    (markoffVietaGroup R).map (markoffTwistEquiv h).permCongrHom.toMonoidHom =
      traceMarkoffVietaGroup R := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr ?_) ?_
  · refine markoffVietaGroup_le_iff.mpr fun i => ?_
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
      permCongr_markoffTwistEquiv_markoffVietaPerm]
    exact traceMarkoffVietaPerm_mem_traceMarkoffVietaGroup i
  · refine traceMarkoffVietaGroup_le_iff.mpr fun i =>
      ⟨_, markoffVietaPerm_mem_markoffVietaGroup i, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
      permCongr_markoffTwistEquiv_markoffVietaPerm]

/-- If `3` is a unit, the twist conjugates the coefficient-three Markoff group onto the Markoff
group of the trace-coordinate surface. -/
theorem map_permCongrHom_markoffTwistEquiv_markoffGroup (h : IsUnit (3 : R)) :
    (markoffGroup R).map (markoffTwistEquiv h).permCongrHom.toMonoidHom =
      traceMarkoffGroup R := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr ?_) ?_
  · refine markoffGroup_le_iff.mpr ⟨fun i => ?_, fun σ => ?_⟩ <;>
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]
    · rw [permCongr_markoffTwistEquiv_markoffVietaPerm]
      exact traceMarkoffVietaPerm_mem_traceMarkoffGroup i
    · rw [permCongr_markoffTwistEquiv_markoffPermHom]
      exact traceMarkoffPermHom_mem_traceMarkoffGroup σ
  · refine traceMarkoffGroup_le_iff.mpr ⟨fun i => ⟨_, markoffVietaPerm_mem_markoffGroup i, ?_⟩,
      fun σ => ⟨_, markoffPermHom_mem_markoffGroup σ, ?_⟩⟩ <;>
      rw [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]
    · exact permCongr_markoffTwistEquiv_markoffVietaPerm h i
    · exact permCongr_markoffTwistEquiv_markoffPermHom h σ

/-- If `3` is a unit, the twist carries the Vieta orbit of `y` onto the Vieta orbit of its
image. -/
theorem image_markoffTwistEquiv_orbit_markoffVietaGroup (h : IsUnit (3 : R))
    (y : markoffSetNonzero R) :
    markoffTwistEquiv h '' orbit (markoffVietaGroup R) y =
      orbit (traceMarkoffVietaGroup R) (markoffTwistEquiv h y) := by
  rw [← orbit_map_permCongrHom, map_permCongrHom_markoffTwistEquiv_markoffVietaGroup]

/-- If `3` is a unit, the twist carries the Markoff group orbit of `y` onto the Markoff group
orbit of its image. -/
theorem image_markoffTwistEquiv_orbit_markoffGroup (h : IsUnit (3 : R))
    (y : markoffSetNonzero R) :
    markoffTwistEquiv h '' orbit (markoffGroup R) y =
      orbit (traceMarkoffGroup R) (markoffTwistEquiv h y) := by
  rw [← orbit_map_permCongrHom, map_permCongrHom_markoffTwistEquiv_markoffGroup]

/-- If `3` is a unit, the twist is an isomorphism from the coefficient-three Markoff graph onto
the Markoff graph of the trace-coordinate surface. -/
noncomputable def markoffTwistGraphIso (h : IsUnit (3 : R)) :
    markoffNonzeroGraph R ≃g traceMarkoffNonzeroGraph R where
  toEquiv := markoffTwistEquiv h
  map_rel_iff' {x y} := by
    simp only [traceMarkoffNonzeroGraph_adj, markoffNonzeroGraph_adj, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, ← markoffTwistEquiv_markoffVietaPerm]

/-- The graph isomorphism `markoffTwistGraphIso h` acts by the twist. -/
@[simp]
theorem markoffTwistGraphIso_apply (h : IsUnit (3 : R)) (y : markoffSetNonzero R) :
    markoffTwistGraphIso h y = markoffTwistEquiv h y :=
  (rfl)

/-- If `3` is a unit, the trace-coordinate Markoff graph is connected exactly when the
coefficient-three Markoff graph is. -/
theorem traceMarkoffNonzeroGraph_connected_iff (h : IsUnit (3 : R)) :
    (traceMarkoffNonzeroGraph R).Connected ↔ (markoffNonzeroGraph R).Connected :=
  (markoffTwistGraphIso h).connected_iff.symm

end TauCeti
