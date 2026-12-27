/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Slice
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Final maps and right anodyne maps

Let `L` be a quasicategory. A map `f : K ⟶ L` is final exactly when it is a right anodyne map
followed by a trivial fibration (`SSet.isFinal_iff_exists_rightAnodyneExtensions_comp`), and a
monomorphism into `L` is final exactly when it is right anodyne
(`SSet.isFinal_iff_rightAnodyneExtensions`).

A right anodyne map `i` into `L` is final (`SSet.rightAnodyneExtensions.isFinal`), since its base
change `K ×_L L_{y/} ⟶ L_{y/}` along the left fibration `L_{y/} ⟶ L` is again right anodyne
(`SSet.rightAnodyneExtensions.of_isPullback`) and `L_{y/}` is weakly contractible. Conversely,
factor a final map as a right anodyne map followed by a right fibration `q : X ⟶ L`, so that
`X ×_L L_{y/}` is weakly contractible for every vertex `y` of `L`. The fibre of `q` over `y` is a
homotopy retract of this simplicial set: the cone with apex `y` on `X ×_L L_{y/}` is a homotopy from
the constant map at `y` to the projection to `L`, along which the projection to `X` is transported
to a map to the fibre. Hence the fibres of `q` are contractible Kan complexes, and `q` is a trivial
fibration.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.1.1.3, Proposition 4.1.2.10 and Theorem 4.1.3.1.
* A. Joyal, *The Theory of Quasi-Categories and its Applications*, 2008, Chapter 8.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory Simplicial

namespace SSet

variable {K L X : SSet.{u}}

/-- A right anodyne map into a quasicategory is final. -/
theorem rightAnodyneExtensions.isFinal [Quasicategory L] {i : K ⟶ L}
    (hi : rightAnodyneExtensions i) : IsFinal i := by
  rw [isFinal_iff]
  intro y
  have := (rightAnodyneExtensions_le_anodyneExtensions _
    (rightAnodyneExtensions.of_isPullback (comma.isPullback i y) hi)).isWeakHomotopyEquivalence
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (comma.toCoslice i y)).2
    inferInstance

/-- The fibre of a right fibration `q : X ⟶ L` over a vertex `y` is weakly contractible when the
fibre product `X ×_L L_{y/}` is. -/
lemma RightFibration.isWeaklyContractible_fiber_of_isWeaklyContractible_comma (q : X ⟶ L)
    [RightFibration q] (y : L _⦋0⦌) [IsWeaklyContractible (comma q y)] :
    IsWeaklyContractible (fiber q y : SSet) := by
  -- Lift the homotopy from the constant map at `y` given by the cone on `X ×_L L_{y/}`,
  -- starting from the projection to `X` at its end.
  have := (rightAnodyneExtensions_ι₁ (comma q y)).hasLiftingProperty q
  have sq : CommSq (comma.π q y) ι₁ q (join.cylinderToCone _ ≫ comma.coneMap q y) := ⟨by simp⟩
  let r : comma q y ⟶ fiber q y := fiber.lift (ι₀ ≫ sq.lift) q y (by
    rw [Category.assoc, sq.fac_right, join.ι₀_cylinderToCone_assoc, comma.inl_coneMap, comp_const])
  -- The fibre maps to `X ×_L L_{y/}` through the constant cones at `y`, and the lifted homotopy
  -- restricts to a homotopy from the resulting endomorphism of the fibre to its identity.
  let j : (fiber q y : SSet) ⟶ comma q y := comma.lift (fiber q y).ι (const y)
    (comp_const _ _) (by rw [comp_const, fiber.ι_comp])
  let H : Homotopy (j ≫ r) (𝟙 (fiber q y : SSet)) :=
    .mk' (fiber.lift (j ▷ Δ[1] ≫ sq.lift) q y (by
      rw [Category.assoc, sq.fac_right, join.whiskerRight_cylinderToCone_assoc,
        comma.map_lift_coneMap, comp_const]))
      (by simp [← cancel_mono (fiber q y).ι, r]) (by simp [← cancel_mono (fiber q y).ι, j])
  obtain ⟨z, ⟨H'⟩⟩ := IsWeaklyContractible.exists_homotopy_const r
  have H'' := H'.precomp j
  rw [comp_const] at H''
  obtain ⟨H₀⟩ := H''.nonempty_trans H
  exact .of_homotopy H₀

/-- A right fibration is final exactly when it is a trivial fibration. -/
theorem RightFibration.isFinal_iff_rlp_monomorphisms (q : X ⟶ L)
    [RightFibration q] : IsFinal q ↔ (monomorphisms SSet.{u}).rlp q := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · rw [RightFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber]
    intro y
    have := (isFinal_iff q).1 hq y
    exact RightFibration.isWeaklyContractible_fiber_of_isWeaklyContractible_comma q y
  · rw [← Category.comp_id q, isFinal_precomp_iff_of_rlp_monomorphisms hq]
    rw [isFinal_iff]
    intro y
    have := (comma.isPullback (𝟙 L) y).isIso_snd_of_isIso
    exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
      (comma.toCoslice (𝟙 L) y)).2 inferInstance

/-- For a right anodyne map `i`, finality of `i ≫ q` into a quasicategory is finality of `q`. -/
theorem rightAnodyneExtensions.isFinal_comp_iff [Quasicategory L] {i : K ⟶ X}
    (hi : rightAnodyneExtensions i) (q : X ⟶ L) : IsFinal (i ≫ q) ↔ IsFinal q := by
  simp only [isFinal_iff]
  refine forall_congr' fun y ↦ ?_
  have := (rightAnodyneExtensions_le_anodyneExtensions _
    (comma.rightAnodyneExtensions_map (i := q) y hi rfl)).isWeakHomotopyEquivalence
  exact isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (comma.map (b := y) i rfl)

/-- A map into a quasicategory is final exactly when it is a right anodyne map followed by a
trivial fibration. -/
theorem isFinal_iff_exists_rightAnodyneExtensions_comp [Quasicategory L] (f : K ⟶ L) :
    IsFinal f ↔ ∃ (X : SSet.{u}) (i : K ⟶ X) (q : X ⟶ L), rightAnodyneExtensions i ∧
      (monomorphisms SSet.{u}).rlp q ∧ i ≫ q = f := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · let h := factorizationData rightAnodyneExtensions rightFibrations f
    have : RightFibration h.p := ⟨h.hp⟩
    refine ⟨h.Z, h.i, h.p, h.hi, ?_, h.fac⟩
    rw [← RightFibration.isFinal_iff_rlp_monomorphisms, ← h.hi.isFinal_comp_iff, h.fac]
    exact hf
  · rintro ⟨X, i, q, hi, hq, rfl⟩
    rw [hi.isFinal_comp_iff, ← Category.comp_id q, isFinal_precomp_iff_of_rlp_monomorphisms hq]
    exact (rightAnodyneExtensions.id_mem L).isFinal

/-- A final map into a quasicategory induces a weak homotopy equivalence. -/
theorem IsFinal.isWeakHomotopyEquivalence [Quasicategory L] {f : K ⟶ L} (hf : IsFinal f) :
    IsWeakHomotopyEquivalence f := by
  obtain ⟨X, i, q, hi, hq, rfl⟩ := (isFinal_iff_exists_rightAnodyneExtensions_comp f).1 hf
  have := (rightAnodyneExtensions_le_anodyneExtensions _ hi).isWeakHomotopyEquivalence
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms hq
  infer_instance

/-- A monomorphism into a quasicategory is final exactly when it is right anodyne. -/
theorem isFinal_iff_rightAnodyneExtensions [Quasicategory L] (f : K ⟶ L) [Mono f] :
    IsFinal f ↔ rightAnodyneExtensions f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.isFinal⟩
  obtain ⟨X, i, q, hi, hq, rfl⟩ := (isFinal_iff_exists_rightAnodyneExtensions_comp f).1 hf
  -- The final map lifts against the trivial fibration `q`, so it is a retract of `i`.
  have := hq (i ≫ q) (monomorphisms.infer_property _)
  exact rightAnodyneExtensions.of_retract (RetractArrow.ofLeftLiftingProperty rfl) hi

end SSet
