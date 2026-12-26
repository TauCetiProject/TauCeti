/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Pairing
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Precomposition
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Precomposition by a map of representable left fibrations

A map of left fibrations with initial vertices represents an edge from
the image of one initial vertex to the other. Its action on fibres is a
weak equivalence exactly when precomposition on right mapping spaces is.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory Simplicial

universe u

namespace SSet.rightMappingSpace

variable {B E E' : SSet.{u}} {p : E ⟶ B} {p' : E' ⟶ B}
  {a : E _⦋0⦌} {a' : E' _⦋0⦌} {x y : B _⦋0⦌} (z : B _⦋0⦌)

/-- Include the mapping space in the pullback of a left fibration along
the representable right fibration. -/
noncomputable def toPair (ha : p.app _ a = x) :
    (B.rightMappingSpace x z : SSet.{u}) ⟶ pullback p (sliceModelπ B z) :=
  (sliceModelFiberIso x z).inv ≫ fiber.toPairRight p (sliceModelπ B z) ha

@[reassoc (attr := simp)]
lemma toPair_fst (ha : p.app _ a = x) :
    toPair z ha ≫ pullback.fst _ _ = const a := by simp [toPair]

@[reassoc (attr := simp)]
lemma toPair_snd (ha : p.app _ a = x) :
    toPair z ha ≫ pullback.snd _ _ = toSliceModel x z := by
  rw [toPair, Category.assoc, fiber.toPairRight_snd, sliceModelFiberIso_inv_ι]

variable [B.Quasicategory]

lemma isWeakHomotopyEquivalence_toPair (ha : p.app _ a = x) (hi : E.IsInitialVertex a) :
    IsWeakHomotopyEquivalence (toPair z ha) := by
  have := fiber.isWeakHomotopyEquivalence_toPairRight p (sliceModelπ B z) ha hi
  unfold toPair
  infer_instance

/-- The two actions agree up to homotopy in the pullback. -/
theorem homotopy_precomp_pairMap (k : E' ⟶ E) (hk : k ≫ p = p')
    (ha : p.app _ a = x) (hb : p'.app _ a' = y) (f : Edge a (k.app _ a'))
    (e : Edge x y) (he : p.app _ f.edge = e.edge) :
    Nonempty (Homotopy (precomp z e ≫ toPair z ha)
      (toPair z hb ≫ fiber.pairMap (sliceModelπ B z) k hk)) := by
  obtain ⟨H, hH⟩ := exists_homotopy_precomp_toSliceModel z e
  let l := snd (B.rightMappingSpace y z : SSet.{u}) Δ[1] ≫ yonedaEquiv.symm f.edge
  have hl : l ≫ p = H.h ≫ sliceModelπ B z := by
    rw [hH, show l = _ from rfl, Category.assoc, yonedaEquiv_symm_comp, he]
  refine ⟨Homotopy.mk' (pullback.lift l H.h hl) ?_ ?_⟩
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, toPair_fst, comp_const]
      exact f.ι₀_snd_yonedaEquiv_symm_edge
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, toPair_snd, H.h₀]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, fiber.pairMap_fst, toPair_fst_assoc,
        const_comp]
      exact f.ι₁_snd_yonedaEquiv_symm_edge
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, fiber.pairMap_snd, toPair_snd, H.h₁]

/-- A map of representable left fibrations over a quasicategory acts by
a weak equivalence on a fibre if and only if the corresponding edge acts
by a weak equivalence on the right mapping space. -/
theorem isWeakHomotopyEquivalence_precomp_iff_fiber_map [LeftFibration p] [LeftFibration p']
    (k : E' ⟶ E) (hk : k ≫ p = p') (ha : p.app _ a = x) (hb : p'.app _ a' = y)
    (hi : E.IsInitialVertex a) (hj : E'.IsInitialVertex a') (f : Edge a (k.app _ a'))
    (e : Edge x y) (he : p.app _ f.edge = e.edge) :
    IsWeakHomotopyEquivalence (precomp z e) ↔ IsWeakHomotopyEquivalence (fiber.map k hk z) := by
  obtain ⟨H⟩ := homotopy_precomp_pairMap z k hk ha hb f e he
  have ht := isTerminalVertex_sliceModelVertex z
  have hz := sliceModelπ_app_sliceModelVertex z
  have h₁ := fiber.isWeakHomotopyEquivalence_toPairLeft p (sliceModelπ B z) hz ht
  have h₂ := fiber.isWeakHomotopyEquivalence_toPairLeft p' (sliceModelπ B z) hz ht
  refine (H.isWeakHomotopyEquivalence_iff_of_square
    (isWeakHomotopyEquivalence_toPair z hb hj) (isWeakHomotopyEquivalence_toPair z ha hi)).trans ?_
  have h := fiber.toPairLeft_pairMap (sliceModelπ B z) k hk hz
  constructor
  · intro hmap
    have : IsWeakHomotopyEquivalence (fiber.map k hk z ≫ fiber.toPairLeft p _ hz) := by
      rw [← h]; infer_instance
    exact IsWeakHomotopyEquivalence.of_postcomp _ (fiber.toPairLeft p _ hz)
  · intro hmap
    have : IsWeakHomotopyEquivalence (fiber.toPairLeft p' _ hz ≫ fiber.pairMap _ k hk) := by
      rw [h]; infer_instance
    exact IsWeakHomotopyEquivalence.of_precomp (fiber.toPairLeft p' _ hz) _

end SSet.rightMappingSpace
