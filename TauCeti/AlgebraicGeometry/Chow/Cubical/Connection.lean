/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Cubical.Degeneracy
import TauCeti.AlgebraicGeometry.AlgebraicCycle.BaseChange
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.Data.Fin.SuccAbove

/-!
# Connection maps on face-admissible cubical cycles

Let `X` be a locally Noetherian scheme. The map of cubes `μ_i : 𝔸ⁿ⁺²_X ⟶ 𝔸ⁿ⁺¹_X` replaces the
coordinates `x` and `y` in positions `i` and `i + 1` by `x + y - x y`. It is flat with fibres of
pure dimension one, so it pulls a cycle on the smaller cube back to a cycle on the larger one, of
dimension one more. This file shows that the pullback of a face-admissible cycle is face-admissible,
and so defines the connection maps
`Γ_i : cubicalCycles X j (n + 1) →+ cubicalCycles X j (n + 2)` (`Chow.cubicalCyclesConn`).

Admissibility holds because the operation `x + y - x y` has unit `0` and absorbing element `1`. The
faces of an inverse image `μ_i⁻¹(Z)` at `0` in the coordinates `i` and `i + 1` are `Z` itself, and
those at `1` are the inverse image of the face of `Z` at `1` under a coordinate projection. The
faces in the other coordinates are inverse images of faces of `Z` under connection maps of smaller
cubes. None of this depends on the characteristic.

Such extra degeneracies are what is needed to retract the normalized complex of a cubical module
onto the refined one, of the normalized cubes whose faces at `0` vanish in all coordinates but the
first (`TauCeti.CubicalModule.Connection.refinedHomotopyEquiv`). The indexing here is that of
`TauCeti.CubicalModule.Connection`. The identities between the connection maps and the face maps on
cycles, which involve intersection multiplicities, are not proved here.

## Main declarations

* `Chow.isAdmissibleCubeSupport_preimage_cubeConn_iff`: the inverse image of a support under a
  connection map of cubes is admissible exactly when the support is.
* `Chow.cubicalCyclesConn`: the connection maps on cubical cycles.
* `Chow.cubicalCyclesConn_comp_cubicalCyclesConn`: the interchange law
  `Γ_i Γ_l = Γ_{l + 1} Γ_i` for `i ≤ l`.
* `Chow.cubicalCyclesConn_comp_cubicalCyclesDegen_self`,
  `Chow.cubicalCyclesConn_succ_comp_cubicalCyclesDegen` and
  `Chow.cubicalCyclesConn_castSucc_comp_cubicalCyclesDegen`: the connection maps on degenerate
  cycles.
* `Chow.cubicalCyclesPullback_cubicalCyclesConn`, `Chow.cubicalCyclesRestrict_cubicalCyclesConn`
  and `Chow.cubicalCyclesMap_cubicalCyclesConn`: the connection maps commute with pullback, open
  restriction and pushforward along universally closed morphisms.

## References

* J. I. Burgos Gil and E. Feliu, [*Higher arithmetic Chow groups*](https://arxiv.org/abs/0907.5169),
  Proposition 1.20 and §2.1.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X Y : Scheme.{u}} {j : ℤ} {n : ℕ}

/-- Inverse images along the two sides of a commutative square of schemes agree. -/
private lemma preimage_preimage_eq_of_comp_eq {A B B' C : Scheme.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A ⟶ B'} {g' : B' ⟶ C} (h : f ≫ g = f' ≫ g') (Z : Set C) :
    f ⁻¹' (g ⁻¹' Z) = f' ⁻¹' (g' ⁻¹' Z) := by
  ext y
  simp only [Set.mem_preimage, ← Scheme.Hom.comp_apply, h]

/-- To prove that the inverse image of an admissible support under a connection map is admissible,
it is enough to consider the faces in the coordinates other than the two combined ones. -/
private lemma preimage_cubeConn_aux [IsLocallyNoetherian X]
    {Z : Set 𝔸(ULift.{u} (Fin (n + 1)); X)} (hZ : IsAdmissibleCubeSupport X j (n + 1) Z)
    (i : Fin (n + 1)) (h : ∀ k ≠ i, ∀ ε : Bool, IsAdmissibleCubeSupport X j (n + 1)
      (cubeFace X (i.succ.succAbove k) (if ε then 1 else 0) ⁻¹' (cubeConn X i ⁻¹' Z))) :
    IsAdmissibleCubeSupport X j (n + 2) (cubeConn X i ⁻¹' Z) := by
  refine isAdmissibleCubeSupport_succ_iff.mpr ⟨fun y hy ↦ ?_, fun l ε ↦ ?_⟩
  · -- The fibres have dimension one.
    obtain ⟨b, hb, hj⟩ := hZ.exists_height_le hy
    refine ⟨b + 1, ?_, by push_cast at hj ⊢; omega⟩
    exact (height_le_height_add_of_relativeDimensionLE (cubeConn X i) 1 y).trans (by
      push_cast; gcongr)
  -- The faces at `0` in the combined coordinates are `Z`, those at `1` are degenerate.
  have h1 := ((isAdmissibleCubeSupport_succ_iff.mp hZ).2 i true).preimage_cubeForget i
  obtain rfl | rfl | ⟨k, hk, rfl⟩ := Fin.eq_succ_or_eq_castSucc_or_eq_succAbove i l
  · cases ε
    · refine hZ.mono fun y hy ↦ ?_
      simpa [section_apply (cubeFace_succ_zero_cubeConn i)] using hy
    · exact preimage_preimage_eq_of_comp_eq (cubeFace_succ_one_cubeConn i) Z ▸ h1
  · cases ε
    · refine hZ.mono fun y hy ↦ ?_
      simpa [section_apply (cubeFace_castSucc_zero_cubeConn i)] using hy
    · exact preimage_preimage_eq_of_comp_eq (cubeFace_castSucc_one_cubeConn i) Z ▸ h1
  · exact h k hk ε

/-- The inverse image of an admissible support under a connection map of cubes is admissible, in the
same dimension grading. -/
lemma IsAdmissibleCubeSupport.preimage_cubeConn [IsLocallyNoetherian X]
    {Z : Set 𝔸(ULift.{u} (Fin (n + 1)); X)} (hZ : IsAdmissibleCubeSupport X j (n + 1) Z)
    (i : Fin (n + 1)) : IsAdmissibleCubeSupport X j (n + 2) (cubeConn X i ⁻¹' Z) := by
  induction n with
  | zero =>
    exact preimage_cubeConn_aux hZ i fun k hk ↦ (hk (Subsingleton.elim (α := Fin 1) k i)).elim
  | succ n ih =>
    refine preimage_cubeConn_aux hZ i fun k hk ε ↦ ?_
    -- The other faces are inverse images of faces of `Z` under connection maps of smaller cubes.
    obtain hlt | hlt := lt_or_gt_of_ne hk
    · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt)
      rw [Fin.succAbove_succ_of_le _ _ hlt.le, preimage_preimage_eq_of_comp_eq
        (cubeFace_castSucc_cubeConn_succ (Fin.le_castSucc_iff.mpr hlt) _)]
      exact ih ((isAdmissibleCubeSupport_succ_iff.mp hZ).2 k ε) i
    · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
      rw [Fin.succAbove_succ_of_lt _ _ hlt, preimage_preimage_eq_of_comp_eq
        (cubeFace_succ_cubeConn_castSucc hlt _)]
      exact ih ((isAdmissibleCubeSupport_succ_iff.mp hZ).2 k ε) i

/-- The inverse image of a support under a connection map of cubes is admissible exactly when the
support is. -/
@[simp]
lemma isAdmissibleCubeSupport_preimage_cubeConn_iff [IsLocallyNoetherian X]
    {Z : Set 𝔸(ULift.{u} (Fin (n + 1)); X)} {i : Fin (n + 1)} :
    IsAdmissibleCubeSupport X j (n + 2) (cubeConn X i ⁻¹' Z) ↔
      IsAdmissibleCubeSupport X j (n + 1) Z := by
  refine ⟨fun h ↦ ((isAdmissibleCubeSupport_succ_iff.mp h).2 i.castSucc false).mono fun y hy ↦ ?_,
    fun h ↦ h.preimage_cubeConn i⟩
  simpa [section_apply (cubeFace_castSucc_zero_cubeConn i)] using hy

section Conn

variable [IsLocallyNoetherian X]

/-- The connection map `Γ_i` on cubical cycles over a locally Noetherian scheme: the flat pullback
of a cycle along the map of cubes replacing the coordinates `x` and `y` in positions `i` and `i + 1`
by `x + y - x y`. -/
def cubicalCyclesConn (j : ℤ) (i : Fin (n + 1)) :
    cubicalCycles X j (n + 1) →+ cubicalCycles X j (n + 2) :=
  ((AlgebraicCycle.pullback (cubeConn X i)).comp (cubicalCycles X j (n + 1)).subtype).codRestrict _
    fun α ↦ pullback_mem_cubicalCycles _ (e := 1)
      (fun _ hy ↦ by exact_mod_cast height_eq_height_cubeConn_add_one i hy)
      (fun _ hW ↦ hW.preimage_cubeConn i) (by push_cast; ring) α.property

/-- The coefficient of `Γ_i α` at a point is the coefficient of `α` at its image under the map of
cubes, times the multiplicity of the fibre. -/
@[simp]
lemma cubicalCyclesConn_apply (i : Fin (n + 1)) (α : cubicalCycles X j (n + 1))
    (y : 𝔸(ULift.{u} (Fin (n + 2)); X)) :
    (cubicalCyclesConn j i α : AlgebraicCycle _ ℤ) y =
      (α : AlgebraicCycle _ ℤ) (cubeConn X i y) *
        AlgebraicCycle.pullbackMultiplicity (cubeConn X i) y :=
  AlgebraicCycle.pullback_apply (cubeConn X i) _ y

/-- Forgetting face admissibility, a connection map is the pullback of algebraic cycles along the
map of cubes. -/
lemma coe_cubicalCyclesConn (i : Fin (n + 1)) (α : cubicalCycles X j (n + 1)) :
    (cubicalCyclesConn j i α : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.pullback (cubeConn X i) α.val :=
  (rfl)

/-- **The interchange law for connection maps.** For `i = l` it expresses the associativity of the
operation `x + y - x y`. -/
theorem cubicalCyclesConn_comp_cubicalCyclesConn {i l : Fin (n + 1)} (h : i ≤ l) :
    (cubicalCyclesConn (X := X) j i.castSucc).comp (cubicalCyclesConn j l) =
      (cubicalCyclesConn j l.succ).comp (cubicalCyclesConn j i) := by
  refine AddMonoidHom.ext fun α ↦ Subtype.ext ?_
  simp only [AddMonoidHom.comp_apply, coe_cubicalCyclesConn]
  simp only [← AddMonoidHom.comp_apply, ← AlgebraicCycle.pullback_comp, cubeConn_cubeConn h]

/-- The connection map combining a dummy coordinate `i` with the next one inserts two dummy
coordinates. -/
theorem cubicalCyclesConn_comp_cubicalCyclesDegen_self (i : Fin (n + 1)) :
    (cubicalCyclesConn (X := X) j i).comp (cubicalCyclesDegen j i) =
      (cubicalCyclesDegen j i.castSucc).comp (cubicalCyclesDegen j i) := by
  refine AddMonoidHom.ext fun α ↦ Subtype.ext ?_
  simp only [AddMonoidHom.comp_apply, coe_cubicalCyclesConn, coe_cubicalCyclesDegen]
  simp only [← AddMonoidHom.comp_apply, ← AlgebraicCycle.pullback_comp, cubeConn_cubeForget_self]

/-- A degeneracy in a coordinate before the combined ones commutes with the connection map. -/
theorem cubicalCyclesConn_succ_comp_cubicalCyclesDegen {l : Fin (n + 2)} {i : Fin (n + 1)}
    (h : l ≤ i.castSucc) :
    (cubicalCyclesConn (X := X) j i.succ).comp (cubicalCyclesDegen j l) =
      (cubicalCyclesDegen j l.castSucc).comp (cubicalCyclesConn j i) := by
  refine AddMonoidHom.ext fun α ↦ Subtype.ext ?_
  simp only [AddMonoidHom.comp_apply, coe_cubicalCyclesConn, coe_cubicalCyclesDegen]
  simp only [← AddMonoidHom.comp_apply, ← AlgebraicCycle.pullback_comp, cubeConn_succ_cubeForget h]

/-- A degeneracy in a coordinate after the combined ones commutes with the connection map. -/
theorem cubicalCyclesConn_castSucc_comp_cubicalCyclesDegen {l : Fin (n + 2)} {i : Fin (n + 1)}
    (h : i.castSucc < l) :
    (cubicalCyclesConn (X := X) j i.castSucc).comp (cubicalCyclesDegen j l) =
      (cubicalCyclesDegen j l.succ).comp (cubicalCyclesConn j i) := by
  refine AddMonoidHom.ext fun α ↦ Subtype.ext ?_
  simp only [AddMonoidHom.comp_apply, coe_cubicalCyclesConn, coe_cubicalCyclesDegen]
  simp only [← AddMonoidHom.comp_apply, ← AlgebraicCycle.pullback_comp,
    cubeConn_castSucc_cubeForget h]

end Conn

/-- The connection maps commute with restriction of cubical cycles to an open subscheme. -/
theorem cubicalCyclesRestrict_cubicalCyclesConn (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsOpenImmersion f] (i : Fin (n + 1)) (α : cubicalCycles X j (n + 1)) :
    cubicalCyclesRestrict k f j (n + 2) (cubicalCyclesConn j i α) =
      cubicalCyclesConn j i (cubicalCyclesRestrict k f j (n + 1) α) := by
  have : IsOpenImmersion (AffineSpace.map (ULift.{u} (Fin (n + 1))) f) :=
    MorphismProperty.of_isPullback (isPullback_map f).flip inferInstance
  ext y
  have hp := congr($(map_cubeConn i f) y)
  simp only [Scheme.Hom.comp_apply] at hp
  simp only [cubicalCyclesRestrict_apply, cubicalCyclesConn_apply, hp,
    AlgebraicCycle.pullbackMultiplicity_of_isPullback (isPullback_map_cubeConn i f)]

section OverField

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- The connection maps commute with pullback of cubical cycles, in particular with flat
pullback. -/
theorem cubicalCyclesPullback_cubicalCyclesConn (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (i : Fin (n + 1)) (α : cubicalCycles X j (n + 1)) :
    cubicalCyclesPullback k f e j (n + 2) (cubicalCyclesConn j i α) =
      cubicalCyclesConn (j + e) i (cubicalCyclesPullback k f e j (n + 1) α) := by
  apply Subtype.ext
  rw [coe_cubicalCyclesPullback, coe_cubicalCyclesConn, coe_cubicalCyclesConn,
    coe_cubicalCyclesPullback]
  exact AlgebraicCycle.pullback_pullback_of_isPullback (isPullback_map_cubeConn i f) _

/-- The connection maps commute with pushforward of cubical cycles along universally closed
morphisms. -/
theorem cubicalCyclesMap_cubicalCyclesConn (f : Y ⟶ X) [UniversallyClosed f]
    [f.IsOver (Spec (.of k))] (i : Fin (n + 1)) (α : cubicalCycles Y j (n + 1)) :
    cubicalCyclesMap f j (n + 2) (cubicalCyclesConn j i α) =
      cubicalCyclesConn j i (cubicalCyclesMap f j (n + 1) α) := by
  apply Subtype.ext
  rw [coe_cubicalCyclesMap, coe_cubicalCyclesConn, coe_cubicalCyclesConn, coe_cubicalCyclesMap]
  exact AlgebraicCycle.map_height_pullback_of_isPullback k (isPullback_map_cubeConn i f) 1 _

end OverField

end TauCeti.AlgebraicGeometry.Chow
