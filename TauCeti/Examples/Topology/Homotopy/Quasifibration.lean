/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Quasifibration.Deformation
public import TauCeti.Topology.PathComponent
public import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.Homotopy.Contractible

/-!
# Quasifibrations over the interval

## Two halves of the interval do not form a quasifibration

The map `[0, 1/2] ⊔ [1/2, 1] → [0, 1]` given by the two inclusions is surjective, and all the
relative homotopy sets `π_{n+1}(E, p⁻¹(b))` of its total space `E` are trivial, as are those of
`[0, 1]`. But it is not a quasifibration: `[0, 1]` is contractible, so the homotopy fibre over `0`
has the homotopy type of `E`, which has two path components, while the fibre over `0` is one point.
So the clause on path components in
`TopCat.Hom.isQuasifibration_iff_exists_joined_and_bijective_relHomotopyGroupMap` cannot be dropped.

## A quasifibration which does not lift paths

The projection `(x, y) ↦ x` of the union `{(x, y) | x = 0 ∨ y = 0}` of two edges of the square to
`[0, 1]` is a quasifibration, by the criterion of Dold and Thom for deformations
(`TauCeti.Examples.Quasifibration.isQuasifibration_hookFst`): the interval deforms to `0`, and this
is covered by a deformation of the two edges onto the edge `x = 0`. But it is not a Serre fibration,
since the path `t ↦ t` has no lift starting at `(0, 1)`
(`TauCeti.Examples.Quasifibration.not_exists_lift_hookFst`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.K.
-/

public section

open unitInterval

/-- The two inclusions `[0, 1/2] ⊔ [1/2, 1] → [0, 1]` do not form a quasifibration: the point `1` of
the second half is not joined to the fibre over `0`. -/
example : ¬ (⟨Sum.elim Subtype.val Subtype.val, by fun_prop⟩ :
    C({t : I | (t : ℝ) ≤ 1 / 2} ⊕ {t : I | 1 / 2 ≤ (t : ℝ)}, I)).IsQuasifibration := by
  intro h
  obtain ⟨⟨x, hx₀⟩, hx⟩ :=
    (ContinuousMap.isQuasifibration_iff_of_contractibleSpace.1 h 0).exists_joined
      (.inr ⟨1, by norm_num⟩)
  obtain x | x := x
  · -- The two halves are different components.
    have hside := (hx.map (f := Sum.elim (fun _ ↦ false) fun _ ↦ true)
      (by fun_prop)).eq_of_totallyDisconnectedSpace
    simp at hside
  · -- The second half does not contain `0`.
    have hx₁ : (x : I) = 0 := hx₀
    have := x.property
    norm_num [hx₁] at this

namespace TauCeti.Examples.Quasifibration

/-- The union `{(x, y) | x = 0 ∨ y = 0}` of two edges of the square. -/
abbrev Hook : Type := {z : I × I | z.1 = 0 ∨ z.2 = 0}

/-- The projection of the union of two edges of the square to the first coordinate. -/
def hookFst : C(Hook, I) := ⟨fun z ↦ z.val.1, by fun_prop⟩

@[simp]
theorem hookFst_apply (z : Hook) : hookFst z = z.val.1 :=
  (rfl)

/-- The projection of `{(x, y) | x = 0 ∨ y = 0}` to the first coordinate is a quasifibration. The
base deforms to the point `0`, covered by the deformation `(x, y) ↦ ((1 - t) x, y)` of the total
space. -/
theorem isQuasifibration_hookFst : hookFst.IsQuasifibration := by
  have hcontr (b : I) : ContractibleSpace (hookFst ⁻¹' {b}) := by
    obtain rfl | hb := eq_or_ne b 0
    · -- The fibre over `0` is an edge.
      let e : hookFst ⁻¹' {(0 : I)} ≃ₜ I :=
        { toFun z := z.val.val.2
          invFun y := ⟨⟨(0, y), .inl rfl⟩, rfl⟩
          left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))
          right_inv _ := rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact e.contractibleSpace
    · -- The other fibres are points.
      have hz (z : hookFst ⁻¹' {b}) : z.val.val = (b, 0) :=
        Prod.ext z.property (z.val.property.resolve_left fun h ↦ hb (z.property.symm.trans h))
      have : Nonempty (hookFst ⁻¹' {b}) := ⟨⟨⟨(b, 0), .inr rfl⟩, rfl⟩⟩
      have : Subsingleton (hookFst ⁻¹' {b}) :=
        ⟨fun z w ↦ Subtype.ext (Subtype.ext ((hz z).trans (hz w).symm))⟩
      infer_instance
  let f : C(Hook, Hook) := ⟨fun z ↦ ⟨(0, z.val.2), .inl rfl⟩, by fun_prop⟩
  have hf : f.Homotopic (.id Hook) :=
    ⟨{ toFun := fun q ↦ ⟨(q.1 * q.2.val.1, q.2.val.2), q.2.property.imp (by simp_all) id⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun z ↦ Subtype.ext (by simp [f])
       map_one_left := fun z ↦ Subtype.ext (by simp) }⟩
  exact (ContinuousMap.isQuasifibration_of_subsingleton
    (hookFst.restrictPreimage {0})).of_restrictPreimage_of_deformation
    (.of_homotopic .id hf.symm) (r := .const I 0)
    (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _) (fun _ ↦ rfl)
    (φ := fun b ↦ ⟨fun z ↦ ⟨f z, rfl⟩, by fun_prop⟩) (fun _ _ ↦ rfl)
    fun b ↦ ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _

/-- The projection of `{(x, y) | x = 0 ∨ y = 0}` to the first coordinate does not lift paths:
the path `t ↦ t` has no lift starting at `(0, 1)`. In particular it is not a Serre fibration. -/
theorem not_exists_lift_hookFst :
    ¬ ∃ γ : C(I, Hook), (γ 0).val = (0, 1) ∧ ∀ t, hookFst (γ t) = t := by
  rintro ⟨γ, h₀, hγ⟩
  have hclosed : IsClosed {t : I | (γ t).val.2 = 0} := isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : Set.Ioi (0 : I) ⊆ {t : I | (γ t).val.2 = 0} := fun t ht ↦
    (γ t).property.resolve_left fun h ↦ (Set.mem_Ioi.1 ht).ne' ((hγ t).symm.trans h)
  have h : (0 : I) ∈ {t : I | (γ t).val.2 = 0} :=
    hclosed.closure_subset_iff.2 hsub (by simp [closure_Ioi' ⟨(1 : I), one_pos⟩])
  simp [h₀] at h

end TauCeti.Examples.Quasifibration
