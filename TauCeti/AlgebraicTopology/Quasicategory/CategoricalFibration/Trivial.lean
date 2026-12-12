/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex

/-!
# Detecting trivial fibrations by right mapping spaces

For an inner fibration into a quasicategory, weak homotopy equivalences on all
right mapping spaces give lifts of every positive-dimensional simplex boundary.
Surjectivity on vertices then suffices for triviality. The mapping-space condition
uses intrinsic weak homotopy equivalences.

Apply this to a categorical equivalence. If it is also a categorical fibration,
it is a trivial fibration. For inner fibrations it also suffices to lift edges
with either prescribed endpoint. In particular this tests right and left fibrations.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial Opposite HomotopicalAlgebra

universe u

namespace SSet

variable {X Y S : SSet.{u}}

open rightMappingSpace

/-- The fibre map of a relative cone restriction over the empty diagram is, up to
the pullback and slice isomorphisms, the induced map of right mapping spaces. -/
theorem rightMappingSpace.fiber_map_eq {T : SSet.{u}} (p : X ⟶ Y)
    (x y : X _⦋0⦌) {q : T ⟶ X}
    {t : T ⟶ slice (yonedaEquiv.symm (p.app _ y))}
    (h : IsPullback t q (slice.π _) p) (r : slice (yonedaEquiv.symm y) ⟶ T)
    (hr : r ≫ q = slice.π _) (ht : r ≫ t = slice.map (𝟙 Δ[0]) p (by simp)) :
    fiber.map r hr x =
      (sliceFiberIso x y).hom ≫ map x y p ≫
        (sliceFiberIso (p.app _ x) (p.app _ y)).inv ≫ (fiber.isoOfIsPullback h x).inv := by
  rw [← cancel_epi (sliceFiberIso x y).inv, Iso.inv_hom_id_assoc,
    ← cancel_mono (fiber.isoOfIsPullback h x).hom, Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← cancel_mono (fiber (slice.π (yonedaEquiv.symm (p.app _ y))) (p.app _ x)).ι]
  simp only [Category.assoc, fiber.isoOfIsPullback_hom_ι, fiber.map_ι_assoc, ht,
    sliceFiberIso_inv_comp_map]

/-- Over the empty diagram, the codomain of the relative slice map is a
pullback of the target slice projection. -/
theorem slice.isPullback_boundary_zero (p : X ⟶ Y) (σ : Δ[0] ⟶ X) :
    IsPullback
      (pullback.snd
        (slice.map (𝟙 _) p (by simp) :
          slice (∂Δ[0].ι ≫ σ) ⟶ slice (∂Δ[0].ι ≫ σ ≫ p))
        (slice.map ∂Δ[0].ι (𝟙 Y) (by simp) :
          slice (σ ≫ p) ⟶ slice (∂Δ[0].ι ≫ σ ≫ p)))
      (pullback.fst _ _ ≫ slice.π _) (slice.π _) p := by
  have := slice.isIso_π (∂Δ[0].ι ≫ σ) not_nonempty_boundary_zero
  have := slice.isIso_π (∂Δ[0].ι ≫ σ ≫ p) not_nonempty_boundary_zero
  let a := (slice.map (𝟙 _) p (by simp) :
    slice (∂Δ[0].ι ≫ σ) ⟶ slice (∂Δ[0].ι ≫ σ ≫ p))
  let b := (slice.map ∂Δ[0].ι (𝟙 Y) (by simp) :
    slice (σ ≫ p) ⟶ slice (∂Δ[0].ι ≫ σ ≫ p))
  have ha : IsPullback a (slice.π _) (slice.π _) p :=
    IsPullback.of_vert_isIso ⟨slice.map_π _ _ _⟩
  have h := (IsPullback.of_hasPullback a b).flip.paste_vert ha
  simpa only [b, slice.map_π, Category.comp_id] using h

/-- For an inner fibration, equivalence on all right mapping spaces into `y`
makes the relative slice projection at `y` a trivial fibration. -/
theorem slice.rlp_restrictionMap_boundary_zero [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (y : X _⦋0⦌)
    (h : ∀ x : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y p)) :
    (monomorphisms SSet.{u}).rlp (slice.restrictionMap ∂Δ[0].ι p (yonedaEquiv.symm y)) := by
  let σ := yonedaEquiv.symm y
  let a := (slice.map (𝟙 _) p (by simp) :
    slice (∂Δ[0].ι ≫ σ) ⟶ slice (∂Δ[0].ι ≫ σ ≫ p))
  let b := (slice.map ∂Δ[0].ι (𝟙 Y) (by simp) :
    slice (σ ≫ p) ⟶ slice (∂Δ[0].ι ≫ σ ≫ p))
  let q := pullback.fst a b ≫ slice.π _
  let e : slice (σ ≫ p) ⟶ slice (yonedaEquiv.symm (p.app _ y)) :=
    slice.map (𝟙 _) (𝟙 Y) (by simp [σ])
  have he : IsPullback e (slice.π _) (slice.π _) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨slice.map_π _ _ _⟩
  have hp : IsPullback (pullback.snd a b ≫ e) q (slice.π _) p := by
    simpa only [Category.comp_id] using (isPullback_boundary_zero p σ).paste_horiz he
  have : RightFibration q := .of_isPullback hp
  have hr : slice.restrictionMap ∂Δ[0].ι p σ ≫ q = slice.π σ := by
    simp only [q, a, b, slice.restrictionMap_fst_assoc, slice.map_π, Category.comp_id]
  rw [RightFibration.rlp_monomorphisms_iff_forall_isWeakHomotopyEquivalence_fiber_map
    _ q hr (fiber.kanComplex_of_rightFibration q)]
  intro x
  have := h x
  rw [rightMappingSpace.fiber_map_eq p x y hp _ hr (by
    simp only [a, b, slice.restrictionMap_snd_assoc, e, slice.map_comp,
      Category.comp_id])]
  infer_instance

/-- The `(n + 1)`-boundary lifting problem is equivalently the `n`-boundary
lifting problem for every relative cone restriction over the empty diagram. -/
theorem hasLiftingProperty_boundary_succ_iff (p : X ⟶ Y) (n : ℕ) :
    HasLiftingProperty ∂Δ[n + 1].ι p ↔
      ∀ σ : Δ[0] ⟶ X, HasLiftingProperty ∂Δ[n].ι (slice.restrictionMap ∂Δ[0].ι p σ) := by
  rw [slice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout ∂Δ[n].ι ∂Δ[0].ι p
    (Subcomplex.unionJoin.isPushout _ _) (Subcomplex.unionJoin.ι₁_ι _ _)
    (Subcomplex.unionJoin.ι₂_ι _ _)]
  let e := join.stdSimplexIso.{u} n 0
  have h : (Subcomplex.unionJoin ∂Δ[n] ∂Δ[0]).preimage e.inv = ∂Δ[n + 1] :=
    join.preimage_unionJoin_boundary_boundary n 0
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (Arrow.isoMk (Subcomplex.isoOfPreimageEq e h) e
      (Subcomplex.isoOfPreimageEq_hom_ι e h)) p).symm

/-- An inner fibration inducing weak homotopy equivalences on all right mapping
spaces lifts every positive-dimensional simplex boundary. -/
theorem InnerFibration.hasLiftingProperty_boundary_succ [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p]
    (h : ∀ x y : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y p))
    (n : ℕ) : HasLiftingProperty ∂Δ[n + 1].ι p := by
  rw [hasLiftingProperty_boundary_succ_iff]
  intro σ
  obtain ⟨y, rfl⟩ := yonedaEquiv.symm.surjective σ
  exact slice.rlp_restrictionMap_boundary_zero p y (fun x ↦ h x y)
    _ (monomorphisms.infer_property _)

/-- Trivial fibrations into a quasicategory are exactly the inner fibrations
surjective on vertices and inducing weak homotopy equivalences on right mapping spaces. -/
theorem rlp_monomorphisms_iff_surjective_and_isWeakHomotopyEquivalence_map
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
    · exact InnerFibration.hasLiftingProperty_boundary_succ p he n

/-- A categorical fibration between quasicategories is a categorical equivalence
exactly when it is a trivial fibration. -/
theorem QCat.isCategoricalEquivalence_iff_rlp_monomorphisms {C D : QCat.{u}} (p : C ⟶ D)
    [CategoricalFibration p.hom] :
    QCat.IsCategoricalEquivalence p ↔ (monomorphisms SSet.{u}).rlp p.hom := by
  refine ⟨fun hp ↦ ?_, QCat.IsCategoricalEquivalence.of_rlp_monomorphisms⟩
  have := D.property
  have := hp.isEquivalence_mapHomotopyCategory
  exact (rlp_monomorphisms_iff_surjective_and_isWeakHomotopyEquivalence_map p.hom).2
    ⟨inferInstance, CategoricalFibration.surjective_app_zero_of_essSurj p.hom,
      hp.isWeakHomotopyEquivalence_map⟩

/-- For an inner fibration of quasicategories, lifting edges with either prescribed
endpoint suffices for the same criterion. This covers both right and left fibrations. -/
theorem QCat.isCategoricalEquivalence_iff_rlp_monomorphisms_of_horn_one
    {C D : QCat.{u}} (p : C ⟶ D) [InnerFibration p.hom] (i : Fin 2)
    [hi : HasLiftingProperty Λ[1, i].ι p.hom] :
    QCat.IsCategoricalEquivalence p ↔ (monomorphisms SSet.{u}).rlp p.hom := by
  refine ⟨fun hp ↦ ?_, QCat.IsCategoricalEquivalence.of_rlp_monomorphisms⟩
  have := D.property
  refine (rlp_monomorphisms_iff_surjective_and_isWeakHomotopyEquivalence_map p.hom).2
    ⟨inferInstance, ?_, hp.isWeakHomotopyEquivalence_map⟩
  intro y
  obtain ⟨x, e, he⟩ := hp.exists_isEquivalence y
  fin_cases i
  · have : HasLiftingProperty Λ[1, 1].ι (opFunctor.map p.hom) :=
      (hasLiftingProperty_horn_ι_opFunctor_map_iff p.hom 1).2 hi
    obtain ⟨g, _, hg⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁
      (opFunctor.map p.hom) (C.obj.opObjEquiv.symm x) e.op.edge e.op.tgt_eq
    refine ⟨C.obj.opObjEquiv (C.obj.op.δ 1 g), ?_⟩
    have h : (opFunctor.map p.hom).app _ (C.obj.op.δ 1 g) = D.obj.opObjEquiv.symm y := by
      rw [δ_naturality_apply, hg, e.op.src_eq]
    exact congrArg D.obj.opObjEquiv h
  · have : HasLiftingProperty Λ[1, 1].ι p.hom := hi
    obtain ⟨g, _, hg⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ p.hom x
      he.invStruct.inv.edge he.invStruct.inv.tgt_eq
    exact ⟨C.obj.δ 1 g, by rw [δ_naturality_apply, hg, he.invStruct.inv.src_eq]⟩

end SSet
