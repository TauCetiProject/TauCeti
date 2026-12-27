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
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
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

If `X` is locally of finite type over a field, the connection maps satisfy the expected identities
with the face maps, as identities of cycles and not only of cycle classes. The faces of `Γ_i α` at
`0` in the coordinates `i` and `i + 1` are `α`. Its faces at `1` in these coordinates are both
`σ_i (∂_i^1 α)`: the equation `z - 1` of the face of the smaller cube pulls back to
`-(x - 1) (y - 1)`, so away from the face `y = 1` the inverse image of this face is the face
`x = 1`, and vice versa. By admissibility no component of these faces of `Γ_i α` lies in both. The
faces in the other coordinates commute with the connection maps, by the compatibility of
intersections with functions and flat pullback.

Such extra degeneracies are what is needed to retract the normalized complex of a cubical module
onto the refined one, of the normalized cubes whose faces at `0` vanish in all coordinates but the
first (`TauCeti.CubicalModule.Connection.refinedHomotopyEquiv`). The indexing here is that of
`TauCeti.CubicalModule.Connection`, whose axioms are the identities with the face maps and the
interchange law proved here. The identities with the degeneracies are not among these axioms.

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
* `Chow.cubicalFace_castSucc_false_comp_cubicalCyclesConn` and
  `Chow.cubicalFace_succ_false_comp_cubicalCyclesConn`: `∂_i^0 Γ_i = id` and `∂_{i + 1}^0 Γ_i = id`.
* `Chow.cubicalFace_castSucc_true_comp_cubicalCyclesConn` and
  `Chow.cubicalFace_succ_true_comp_cubicalCyclesConn`: `∂_i^1 Γ_i = σ_i ∂_i^1` and
  `∂_{i + 1}^1 Γ_i = σ_i ∂_i^1`.
* `Chow.cubicalFace_castSucc_comp_cubicalCyclesConn_succ` and
  `Chow.cubicalFace_succ_comp_cubicalCyclesConn_castSucc`: the faces in the other coordinates
  commute with the connection maps, up to reindexing.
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
    · exact Scheme.Hom.preimage_preimage_eq_of_comp_eq (cubeFace_succ_one_cubeConn i) Z ▸ h1
  · cases ε
    · refine hZ.mono fun y hy ↦ ?_
      simpa [section_apply (cubeFace_castSucc_zero_cubeConn i)] using hy
    · exact Scheme.Hom.preimage_preimage_eq_of_comp_eq (cubeFace_castSucc_one_cubeConn i) Z ▸ h1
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
      rw [Fin.succAbove_succ_of_le _ _ hlt.le, Scheme.Hom.preimage_preimage_eq_of_comp_eq
        (cubeFace_castSucc_cubeConn_succ (Fin.le_castSucc_iff.mpr hlt) _)]
      exact ih ((isAdmissibleCubeSupport_succ_iff.mp hZ).2 k ε) i
    · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
      rw [Fin.succAbove_succ_of_lt _ _ hlt, Scheme.Hom.preimage_preimage_eq_of_comp_eq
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

/-- If a cycle does not depend on its coordinate `i`, then its image under the connection map `Γ_i`,
which substitutes `x + y - x y` for that coordinate, depends on neither of the coordinates `x` and
`y` in positions `i` and `i + 1`: it is the image of the cycle under two degeneracies. -/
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

/-- On the face at `1` in one of the two combined coordinates `l` and `l'`, and off that in the
other, the multiplicities of the fibres of a connection map are those of the projection. -/
private lemma pullbackMultiplicity_cubeConn_cubeFace_one {i : Fin (n + 1)} {l l' : Fin (n + 2)}
    (H : letI U := 𝔸(ULift.{u} (Fin (n + 2)); X).basicOpen (cubeFaceEquation X l' 1)
      IsPullback (cubeFace X l 1 ∣_ U) ((cubeFace X l 1 ⁻¹ᵁ U).ι ≫ cubeForget X i)
        (U.ι ≫ cubeConn X i) (cubeFace X i 1))
    {y : 𝔸(ULift.{u} (Fin (n + 1)); X)}
    (hy : y ∈ cubeFace X l 1 ⁻¹ᵁ
      𝔸(ULift.{u} (Fin (n + 2)); X).basicOpen (cubeFaceEquation X l' 1)) :
    AlgebraicCycle.pullbackMultiplicity (cubeConn X i) (cubeFace X l 1 y) =
      AlgebraicCycle.pullbackMultiplicity (cubeForget X i) y := by
  obtain ⟨z, rfl⟩ : ∃ z, (cubeFace X l 1 ⁻¹ᵁ
      𝔸(ULift.{u} (Fin (n + 2)); X).basicOpen (cubeFaceEquation X l' 1)).ι z = y := ⟨⟨y, hy⟩, rfl⟩
  have h := AlgebraicCycle.pullbackMultiplicity_of_isPullback H z
  rw [AlgebraicCycle.pullbackMultiplicity_comp, AlgebraicCycle.pullbackMultiplicity_comp,
    AlgebraicCycle.pullbackMultiplicity_eq_one_of_isOpenImmersion (Scheme.Opens.ι _),
    AlgebraicCycle.pullbackMultiplicity_eq_one_of_isOpenImmersion (Scheme.Opens.ι _), mul_one,
    mul_one, ← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply] at h
  exact h.symm

section Face

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [IsLocallyNoetherian X]

/-- If a connection map of cubes is the identity on a face, then that face of the image of a cycle
under the connection map is the cycle. -/
private lemma cubicalFace_comp_cubicalCyclesConn_eq_id {i : Fin (n + 1)} {l : Fin (n + 2)}
    {ε : Bool} (hs : cubeFace X l (if ε then 1 else 0) ≫ cubeConn X i = 𝟙 _) :
    (cubicalFace k j l ε).comp (cubicalCyclesConn j i) =
      AddMonoidHom.id (cubicalCycles X j (n + 1)) := by
  ext α y
  rw [AddMonoidHom.comp_apply, cubicalFace_apply, coe_cubicalCyclesConn,
    principalIntersection_pullback_eq_map_of_section hs (ker_cubeFace l _) fun x hx ↦ ?_,
    AlgebraicCycle.map_height_apply_of_isClosedImmersion, AddMonoidHom.id_apply]
  -- The generic points of the fibres do not lie on the face, because the fibres have dimension one.
  by_contra h
  obtain ⟨z, rfl⟩ := mem_range_cubeFace_iff.mpr h
  have hz := height_eq_height_cubeConn_add_one i hx
  rw [section_apply hs, Scheme.Hom.height_apply_eq_height] at hz
  exact ((ENat.lt_add_one_iff (height_ne_top k z)).mpr le_rfl).ne hz

/-- **The face at `0` in the first combined coordinate** of the image of a cycle under a connection
map is the cycle: `∂_i^0 Γ_i = id`. -/
theorem cubicalFace_castSucc_false_comp_cubicalCyclesConn (i : Fin (n + 1)) :
    (cubicalFace k j i.castSucc false).comp (cubicalCyclesConn j i) =
      AddMonoidHom.id (cubicalCycles X j (n + 1)) :=
  cubicalFace_comp_cubicalCyclesConn_eq_id k (by simp)

/-- The face at `0` in the first combined coordinate of `Γ_i α` is `α`. -/
@[simp]
theorem cubicalFace_castSucc_false_cubicalCyclesConn (i : Fin (n + 1))
    (α : cubicalCycles X j (n + 1)) :
    cubicalFace k j i.castSucc false (cubicalCyclesConn j i α) = α :=
  congr($(cubicalFace_castSucc_false_comp_cubicalCyclesConn k i) α)

/-- **The face at `0` in the second combined coordinate** of the image of a cycle under a connection
map is the cycle: `∂_{i + 1}^0 Γ_i = id`. -/
theorem cubicalFace_succ_false_comp_cubicalCyclesConn (i : Fin (n + 1)) :
    (cubicalFace k j i.succ false).comp (cubicalCyclesConn j i) =
      AddMonoidHom.id (cubicalCycles X j (n + 1)) :=
  cubicalFace_comp_cubicalCyclesConn_eq_id k (by simp)

/-- The face at `0` in the second combined coordinate of `Γ_i α` is `α`. -/
@[simp]
theorem cubicalFace_succ_false_cubicalCyclesConn (i : Fin (n + 1))
    (α : cubicalCycles X j (n + 1)) :
    cubicalFace k j i.succ false (cubicalCyclesConn j i α) = α :=
  congr($(cubicalFace_succ_false_comp_cubicalCyclesConn k i) α)

/-- The face at `1` of the image of a cycle under a connection map, in one of the two combined
coordinates `l` and `l'`. -/
private lemma cubicalFace_true_comp_cubicalCyclesConn {i : Fin (n + 1)} {l l' : Fin (n + 2)}
    (hl : l.succAbove i = l')
    (w : cubeFace X l 1 ≫ cubeConn X i = cubeForget X i ≫ cubeFace X i 1)
    (h : (cubeConn X i).appTop (cubeFaceEquation X i 1) =
      -(cubeFaceEquation X l 1 * cubeFaceEquation X l' 1))
    (H : letI U := 𝔸(ULift.{u} (Fin (n + 2)); X).basicOpen (cubeFaceEquation X l' 1)
      IsPullback (cubeFace X l 1 ∣_ U) ((cubeFace X l 1 ⁻¹ᵁ U).ι ≫ cubeForget X i)
        (U.ι ≫ cubeConn X i) (cubeFace X i 1)) :
    (cubicalFace k j l true).comp (cubicalCyclesConn (X := X) j i) =
      (cubicalCyclesDegen j i).comp (cubicalFace k j i true) := by
  subst hl
  ext α y
  simp only [AddMonoidHom.comp_apply]
  -- Neither side has a component in the face at `1` in the other combined coordinate.
  have hy : y.val ∈ cubeFace X l 1 ⁻¹ᵁ
      𝔸(ULift.{u} (Fin (n + 2)); X).basicOpen (cubeFaceEquation X (l.succAbove i) 1) := by
    rw [Scheme.preimage_basicOpen_top, cubeFace_appTop_cubeFaceEquation_succAbove]
    exact not_not.mp (mem_range_cubeFace_iff.not.mp
      (notMem_range_cubeFace_of_mem_admissibleCubePoints y.property i true))
  have hsupp (m : Fin (n + 2)) (v) (hv : v ∈ (cubicalCyclesConn j i α).val.support) :
      v ∈ 𝔸(ULift.{u} (Fin (n + 2)); X).basicOpen (cubeFaceEquation X m 1) :=
    not_not.mp (mem_range_cubeFace_iff.not.mp (notMem_range_cubeFace_of_mem_admissibleCubePoints
      (mem_cubicalCycles_iff.mp (cubicalCyclesConn j i α).property hv) m true))
  have hneg : 𝔸(ULift.{u} (Fin (n + 2)); X).basicOpen (-cubeFaceEquation X (l.succAbove i) 1) =
      𝔸(ULift.{u} (Fin (n + 2)); X).basicOpen (cubeFaceEquation X (l.succAbove i) 1) := by
    ext
    simp [Scheme.mem_basicOpen_top]
  -- Off that face, intersecting with `x - 1` is intersecting with the pullback of `z - 1`.
  have hmul : principalIntersection (cubeFaceEquation X l 1) (cubicalCyclesConn j i α).val
        (cubeFace X l 1 y) =
      principalIntersection ((cubeConn X i).appTop (cubeFaceEquation X i 1))
        (cubicalCyclesConn j i α).val (cubeFace X l 1 y) := by
    rw [h, ← mul_neg, principalIntersection_mul (hsupp l) fun v hv ↦ hneg ▸ hsupp _ v hv,
      Function.locallyFinsuppWithin.coe_add, Pi.add_apply, left_eq_add]
    exact Function.notMem_support.mp fun h0 ↦
      support_principalIntersection_subset _ _ h0 (hneg ▸ hy)
  have hw := congr($w y.val)
  simp only [Scheme.Hom.comp_apply] at hw
  rw [cubicalFace_apply, ite_eq_left rfl, hmul, coe_cubicalCyclesConn,
    ← pullback_principalIntersection k (cubeConn X i) 1, AlgebraicCycle.pullback_apply, hw,
    pullbackMultiplicity_cubeConn_cubeFace_one H hy, cubicalCyclesDegen_apply, cubicalFace_apply,
    ite_eq_left rfl]

/-- **The face at `1` in the first combined coordinate** of the image of a cycle under a connection
map is degenerate: `∂_i^1 Γ_i = σ_i ∂_i^1`. -/
theorem cubicalFace_castSucc_true_comp_cubicalCyclesConn (i : Fin (n + 1)) :
    (cubicalFace k j i.castSucc true).comp (cubicalCyclesConn (X := X) j i) =
      (cubicalCyclesDegen j i).comp (cubicalFace k j i true) :=
  cubicalFace_true_comp_cubicalCyclesConn k (Fin.succAbove_castSucc_self i)
    (cubeFace_castSucc_one_cubeConn i) (cubeConn_appTop_cubeFaceEquation_self_one i)
    (isPullback_morphismRestrict_cubeFace_castSucc_one_cubeConn i)

/-- The face at `1` in the first combined coordinate of `Γ_i α` is the degeneracy of a face of
`α`. -/
@[simp]
theorem cubicalFace_castSucc_true_cubicalCyclesConn (i : Fin (n + 1))
    (α : cubicalCycles X j (n + 1)) :
    cubicalFace k j i.castSucc true (cubicalCyclesConn j i α) =
      cubicalCyclesDegen j i (cubicalFace k j i true α) :=
  congr($(cubicalFace_castSucc_true_comp_cubicalCyclesConn k i) α)

/-- **The face at `1` in the second combined coordinate** of the image of a cycle under a connection
map is degenerate: `∂_{i + 1}^1 Γ_i = σ_i ∂_i^1`. -/
theorem cubicalFace_succ_true_comp_cubicalCyclesConn (i : Fin (n + 1)) :
    (cubicalFace k j i.succ true).comp (cubicalCyclesConn (X := X) j i) =
      (cubicalCyclesDegen j i).comp (cubicalFace k j i true) :=
  cubicalFace_true_comp_cubicalCyclesConn k (Fin.succAbove_succ_self i)
    (cubeFace_succ_one_cubeConn i)
    (by rw [cubeConn_appTop_cubeFaceEquation_self_one, mul_comm])
    (isPullback_morphismRestrict_cubeFace_succ_one_cubeConn i)

/-- The face at `1` in the second combined coordinate of `Γ_i α` is the degeneracy of a face of
`α`. -/
@[simp]
theorem cubicalFace_succ_true_cubicalCyclesConn (i : Fin (n + 1))
    (α : cubicalCycles X j (n + 1)) :
    cubicalFace k j i.succ true (cubicalCyclesConn j i α) =
      cubicalCyclesDegen j i (cubicalFace k j i true α) :=
  congr($(cubicalFace_succ_true_comp_cubicalCyclesConn k i) α)

/-- **A face in a coordinate before the combined ones** commutes with the connection map:
`∂_l^ε Γ_{i + 1} = Γ_i ∂_l^ε` for `l ≤ i`. -/
theorem cubicalFace_castSucc_comp_cubicalCyclesConn_succ {l : Fin (n + 2)} {i : Fin (n + 1)}
    (h : l ≤ i.castSucc) (ε : Bool) :
    (cubicalFace k j l.castSucc ε).comp (cubicalCyclesConn (X := X) j i.succ) =
      (cubicalCyclesConn j i).comp (cubicalFace k j l ε) := by
  refine AddMonoidHom.ext fun α ↦ Subtype.ext ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, coe_cubicalCyclesConn i]
  exact coe_cubicalFace_eq_pullback k 1 (cubeFace_castSucc_cubeConn_succ h _)
    (cubeConn_succ_appTop_cubeFaceEquation h _) (coe_cubicalCyclesConn i.succ α)

/-- The face of `Γ_{i + 1} α` in a coordinate `l ≤ i` is the image under `Γ_i` of the face of `α` in
the same coordinate. -/
theorem cubicalFace_castSucc_cubicalCyclesConn_succ {l : Fin (n + 2)} {i : Fin (n + 1)}
    (h : l ≤ i.castSucc) (ε : Bool) (α : cubicalCycles X j (n + 2)) :
    cubicalFace k j l.castSucc ε (cubicalCyclesConn j i.succ α) =
      cubicalCyclesConn j i (cubicalFace k j l ε α) :=
  congr($(cubicalFace_castSucc_comp_cubicalCyclesConn_succ k h ε) α)

/-- **A face in a coordinate after the combined ones** commutes with the connection map:
`∂_{l + 1}^ε Γ_i = Γ_i ∂_l^ε` for `i < l`. -/
theorem cubicalFace_succ_comp_cubicalCyclesConn_castSucc {l : Fin (n + 2)} {i : Fin (n + 1)}
    (h : i.castSucc < l) (ε : Bool) :
    (cubicalFace k j l.succ ε).comp (cubicalCyclesConn (X := X) j i.castSucc) =
      (cubicalCyclesConn j i).comp (cubicalFace k j l ε) := by
  refine AddMonoidHom.ext fun α ↦ Subtype.ext ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, coe_cubicalCyclesConn i]
  exact coe_cubicalFace_eq_pullback k 1 (cubeFace_succ_cubeConn_castSucc h _)
    (cubeConn_castSucc_appTop_cubeFaceEquation h _) (coe_cubicalCyclesConn i.castSucc α)

/-- The face of `Γ_i α` in the coordinate `l + 1`, for `i < l`, is the image under `Γ_i` of the face
of `α` in the coordinate `l`. -/
theorem cubicalFace_succ_cubicalCyclesConn_castSucc {l : Fin (n + 2)} {i : Fin (n + 1)}
    (h : i.castSucc < l) (ε : Bool) (α : cubicalCycles X j (n + 2)) :
    cubicalFace k j l.succ ε (cubicalCyclesConn j i.castSucc α) =
      cubicalCyclesConn j i (cubicalFace k j l ε α) :=
  congr($(cubicalFace_succ_comp_cubicalCyclesConn_castSucc k h ε) α)

end Face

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
