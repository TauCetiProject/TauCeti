/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
public import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Detecting trivial fibrations by right mapping spaces

For an inner fibration into a quasicategory, weak homotopy equivalences on all
right mapping spaces give lifts of every positive-dimensional simplex boundary.
Surjectivity on vertices then suffices for triviality. The mapping-space condition
uses intrinsic weak homotopy equivalences.

Apply this to a categorical equivalence. If it is also a categorical fibration,
it is a trivial fibration. For inner fibrations it also suffices to lift edges
with either prescribed endpoint. In particular this tests right and left fibrations.

## References

* J. Lurie, *Kerodon*, Proposition 4.5.6.20, Tag 01G7 (trivial Kan fibrations and categorical
  equivalences). Here we prove the quasicategory case by comparing the fibres of the
  relative slice map using right mapping spaces and HTT Lemma 2.1.3.4.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial Opposite HomotopicalAlgebra

universe u

namespace SSet

variable {X Y : SSet.{u}}

open rightMappingSpace

/-- For an inner fibration, equivalence on all right mapping spaces into `y`
makes the relative slice projection at `y` a trivial fibration. -/
theorem slice.rlp_restrictionMap_boundary_zero [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (y : X _⦋0⦌)
    (h : ∀ x : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y p)) :
    (monomorphisms SSet.{u}).rlp (slice.restrictionMap ∂Δ[0].ι p (yonedaEquiv.symm y)) := by
  rw [boundary_zero, RightFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber]
  intro z
  obtain ⟨x, t, rfl⟩ := exists_slicePullbackMap_app p y z
  have sq := rightMappingSpace.isPullback_map p x y
  have : RightFibration (rightMappingSpace.map x y p) := .of_isPullback sq
  have := RightFibration.fibration_of_kanComplex (rightMappingSpace.map x y p)
  have hr := (rlp_monomorphisms_iff_isWeakHomotopyEquivalence _).2 (h x)
  have := (RightFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber _).1 hr t
  exact IsWeaklyContractible.of_iso (fiber.isoOfIsPullback sq t)

/-- An inner fibration inducing weak homotopy equivalences on all right mapping
spaces lifts every positive-dimensional simplex boundary. -/
theorem hasLiftingProperty_boundary_succ_of_forall_isWeakHomotopyEquivalence_map [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p]
    (h : ∀ x y : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y p))
    (n : ℕ) : HasLiftingProperty ∂Δ[n + 1].ι p := by
  rw [slice.hasLiftingProperty_boundary_succ_iff_restrictionMap]
  intro σ
  obtain ⟨y, rfl⟩ := yonedaEquiv.symm.surjective σ
  exact slice.rlp_restrictionMap_boundary_zero p y (fun x ↦ h x y)
    _ (monomorphisms.infer_property _)

/-- Trivial fibrations into a quasicategory are exactly the inner fibrations
surjective on vertices and inducing weak homotopy equivalences on right mapping spaces. -/
theorem rlp_monomorphisms_iff_innerFibration_and_surjective_and_forall_isWeakHomotopyEquivalence_map
    [Y.Quasicategory] (p : X ⟶ Y) :
    (monomorphisms SSet.{u}).rlp p ↔ InnerFibration p ∧ Function.Surjective (p.app (op ⦋0⦌)) ∧
      ∀ x y : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y p) := by
  constructor
  · intro hp
    exact ⟨(CategoricalFibration.of_rlp_monomorphisms hp).toInnerFibration,
      exists_app_eq_of_rlp hp, fun x y ↦
        isWeakHomotopyEquivalence_of_rlp_monomorphisms (rightMappingSpace.rlp_map hp x y)⟩
  · rintro ⟨h, hs, he⟩
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    obtain _ | n := n
    · rw [boundary_zero]
      refine ⟨fun {a b} _ ↦ ?_⟩
      obtain ⟨x, hx⟩ := hs (yonedaEquiv b)
      exact ⟨⟨{ l := yonedaEquiv.symm x
                fac_left := Subcomplex.isInitialBot.hom_ext _ _
                fac_right := by rw [yonedaEquiv_symm_comp, hx, Equiv.symm_apply_apply] }⟩⟩
    · exact hasLiftingProperty_boundary_succ_of_forall_isWeakHomotopyEquivalence_map p he n

/-- A categorical fibration between quasicategories is a categorical equivalence
exactly when it is a trivial fibration. -/
theorem QCat.isCategoricalEquivalence_iff_rlp_monomorphisms {C D : QCat.{u}} (p : C ⟶ D)
    [CategoricalFibration p.hom] :
    QCat.IsCategoricalEquivalence p ↔ (monomorphisms SSet.{u}).rlp p.hom := by
  refine ⟨fun hp ↦ ?_, QCat.IsCategoricalEquivalence.of_rlp_monomorphisms⟩
  have := D.property
  have := hp.isEquivalence_mapHomotopyCategory
  rw [rlp_monomorphisms_iff_innerFibration_and_surjective_and_forall_isWeakHomotopyEquivalence_map]
  exact ⟨inferInstance, CategoricalFibration.surjective_app_zero_of_essSurj p.hom,
    hp.isWeakHomotopyEquivalence_map⟩

/-- For an inner fibration of quasicategories, lifting edges with either prescribed
endpoint suffices for the same criterion. This covers both right and left fibrations. -/
theorem QCat.isCategoricalEquivalence_iff_rlp_monomorphisms_of_hasLiftingProperty_horn
    {C D : QCat.{u}} (p : C ⟶ D) [InnerFibration p.hom] (i : Fin 2)
    [hi : HasLiftingProperty Λ[1, i].ι p.hom] :
    QCat.IsCategoricalEquivalence p ↔ (monomorphisms SSet.{u}).rlp p.hom := by
  refine ⟨fun hp ↦ ?_, QCat.IsCategoricalEquivalence.of_rlp_monomorphisms⟩
  have := D.property
  rw [rlp_monomorphisms_iff_innerFibration_and_surjective_and_forall_isWeakHomotopyEquivalence_map]
  refine ⟨inferInstance, ?_, hp.isWeakHomotopyEquivalence_map⟩
  intro y
  obtain ⟨x, e, he⟩ := hp.exists_isEquivalence y
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · obtain ⟨g, _, hg⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₀ p.hom x e.edge e.src_eq
    exact ⟨C.obj.δ 0 g, by rw [δ_naturality_apply, hg, e.tgt_eq]⟩
  · obtain ⟨g, _, hg⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ p.hom x
      he.invStruct.inv.edge he.invStruct.inv.tgt_eq
    exact ⟨C.obj.δ 1 g, by rw [δ_naturality_apply, hg, he.invStruct.inv.src_eq]⟩

end SSet
