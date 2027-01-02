/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.MappingCylinder
import TauCeti.AlgebraicTopology.SimplicialSet.CellAttachment
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pushout
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Restriction

/-!
# Relative mapping cylinders for subdivision

For a simplicial endofunctor preserving pushouts and monomorphisms, a comparison
with the identity which is a weak equivalence on simplices is also one on finite
simplicial sets. Across an inclusion of finite simplicial sets, the union of
the smaller cylinder and the larger subdivided domain therefore includes in the
larger cylinder by a monic weak homotopy equivalence.
-/

@[expose] public section

universe u

open CategoryTheory Limits Simplicial MonoidalClosed MonoidalCategory

namespace SSet

variable {F : SSet.{u} ⥤ SSet.{u}} (q : F ⟶ 𝟭 _)
  [PreservesColimitsOfShape WalkingSpan F] [F.PreservesMonomorphisms]
  (hq : ∀ n : ℕ, IsWeakHomotopyEquivalence (q.app Δ[n]))

include hq in
/-- A subdivision comparison can be tested on cells for finite simplicial sets. -/
theorem isWeakHomotopyEquivalence_app_of_finite (K : SSet.{u}) [K.Finite] :
    IsWeakHomotopyEquivalence (q.app K) := by
  induction K using induction_of_finite with
  | of_not_nonempty K hK =>
    have := isIso_of_isInitial
      (isInitialOfNotNonempty fun h ↦ hK (nonempty_of_hom (q.app K)))
      (isInitialOfNotNonempty hK) (q.app K)
    infer_instance
  | @of_isPushout n A K t i b sq hbdry hA =>
    have := hq n
    exact isWeakHomotopyEquivalence_of_isPushout_of_isPushout
      (sq.flip.map F) sq.flip (a := q.app _) (b := q.app _) (c := q.app _)
      (q.naturality _) (q.naturality _) (q.naturality _)

open mappingCylinder

omit [PreservesColimitsOfShape WalkingSpan F] [F.PreservesMonomorphisms] in
/-- Mapping cylinders of the comparison form a functor of the domain. -/
noncomputable def subdivisionCylinder : SSet.{u} ⥤ SSet.{u} where
  obj X := mappingCylinder (q.app X)
  map i := mappingCylinder.map _ (F.map i) i (q.naturality i).symm
  map_id X := by
    simp only [F.map_id]
    exact mappingCylinder.map_id _
  map_comp i j := by simp only [F.map_comp, mappingCylinder.map_comp]

include hq in
/-- Extend a map on the smaller cylinder with prescribed values on the larger initial end. -/
theorem exists_extension_subdivisionCylinder {A B Z : SSet.{u}} [A.Finite] [B.Finite]
    [KanComplex Z] (i : A ⟶ B) [Mono i] (a : mappingCylinder (q.app A) ⟶ Z)
    (b : F.obj B ⟶ Z) (w : source (q.app A) ≫ a = F.map i ≫ b) :
    ∃ l : mappingCylinder (q.app B) ⟶ Z, (subdivisionCylinder q).map i ≫ l = a ∧
      source (q.app B) ≫ l = b := by
  have := isWeakHomotopyEquivalence_app_of_finite q hq A
  have := isWeakHomotopyEquivalence_app_of_finite q hq B
  let m : mappingCylinder (q.app A) ⟶ mappingCylinder (q.app B) :=
    mappingCylinder.map _ (F.map i) i (q.naturality i).symm
  have pb : IsPullback (source (q.app A)) (F.map i) m (source (q.app B)) :=
    isPullback_source_map _ _ _ _
  have : Mono m := by unfold m; infer_instance
  let po := IsPushout.of_hasPushout (source (q.app A)) (F.map i)
  let d := po.desc _ _ pb.w
  have : Mono d := po.desc_mono_of_isPullback pb
  have := isWeakHomotopyEquivalence_of_isPushout po
  have : IsWeakHomotopyEquivalence (pushout.inr _ _ ≫ d) := by
    unfold d
    rw [po.inr_desc]
    infer_instance
  have := IsWeakHomotopyEquivalence.of_precomp (pushout.inr _ _) d
  obtain ⟨z, hz⟩ := app_surjective_of_rlp_monomorphisms
    (rlp_monomorphisms_pre_app_of_isWeakHomotopyEquivalence d Z) _
    ((ihomObj₀Equiv _ _).symm (po.desc a b w))
  obtain ⟨l, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective z
  rw [pre_app_app_ihomObj₀Equiv_symm, EmbeddingLike.apply_eq_iff_eq] at hz
  change ∃ l, m ≫ l = a ∧ source (q.app B) ≫ l = b
  refine ⟨l, ?_, ?_⟩
  · rw [← po.inl_desc _ _ w, ← hz, ← Category.assoc, show pushout.inl _ _ ≫ d = _
      from po.inl_desc _ _ pb.w]
  · rw [← po.inr_desc _ _ w, ← hz, ← Category.assoc, show pushout.inr _ _ ≫ d = _
      from po.inr_desc _ _ pb.w]

end SSet
