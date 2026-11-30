/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.BesselGroup

/-!
# Factorization of reduced Bessel groups

Reduction of the entries of a graded Bessel matrix preserves its factorization into a
unipotent matrix and a matrix from the embedded smaller unitary group. The two images
intersect trivially: the former has identity `X`-block, and the latter is determined by
that block. Thus the size of the reduced group is the product of the sizes of the two
images, without requiring either factor to surject onto a group over the residue ring.
A ring map need not preserve the involution; reduction at one member of a conjugate
pair of places is a motivating example.

The product decomposition and count correspond to `New.Filling.mem_reducedImage_besselS`
and `New.Filling.card_reducedImage_besselS` in `New/Spanning/Unfolding/ReducedGroups.lean`
of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/ReducedGroups.lean
-/

open Matrix

namespace TauCeti

variable {R S X : Type*} [CommRing R] [StarRing R] [CommRing S]
  [Fintype X] [DecidableEq X] {s : ℕ} {N : R}

/-- The reduced unipotent group has identity `X`-block, so its intersection with the
reduced image of the embedded unitary group on `X` is trivial. -/
private theorem disjoint_map_gradedUnipotent_range_gradedInclusion (f : R →+* S) :
    let red := (GeneralLinearGroup.map f).comp (unitaryGroupOf (gradedGram X s N)).subtype
    Disjoint ((gradedUnipotent X s N).map red) (red.comp (gradedInclusion X s N)).range := by
  dsimp only
  refine Subgroup.disjoint_def.mpr ?_
  intro g hg hg'
  obtain ⟨u, hu, hue⟩ := Subgroup.mem_map.mp hg
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hg'
  have hblock (i j : X) : f ((a : Matrix X X R) i j) = (1 : Matrix X X S) i j := by
    have he := congrArg (fun g : GL (X ⊕ Fin s) S ↦
      (g : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S) (.inl i) (.inl j)) hue
    have huij := mem_gradedUnipotent_iff.mp hu (.inl i) (.inl j) (by simp)
    simpa [GeneralLinearGroup.val_map_apply, huij, Matrix.one_apply] using he.symm
  apply GeneralLinearGroup.ext
  rintro (i | i) (j | j) <;>
    simp [Matrix.one_apply, hblock]

public section

/-- Multiplication gives a bijection from the unipotent and smaller-unitary images to
the image of the graded Bessel group. This is a bijection of sets, not a direct product
of groups. The regularity assumption is on the original form, not on its reduction. -/
theorem bijOn_mul_map_gradedBesselGroup (f : R →+* S) (hN : IsLeftRegular N) :
    let red := (GeneralLinearGroup.map f).comp (unitaryGroupOf (gradedGram X s N)).subtype
    Set.BijOn (fun gh : GL (X ⊕ Fin s) S × GL (X ⊕ Fin s) S ↦ gh.1 * gh.2)
      (((gradedUnipotent X s N).map red : Set _) ×ˢ (red.comp (gradedInclusion X s N)).range)
      ((gradedBesselGroup X s N).map red) := by
  let red := (GeneralLinearGroup.map f).comp (unitaryGroupOf (gradedGram X s N)).subtype
  let U := (gradedUnipotent X s N).map red
  let H := (red.comp (gradedInclusion X s N)).range
  let B := (gradedBesselGroup X s N).map red
  have hU : U ≤ B := Subgroup.map_mono gradedUnipotent_le_gradedBesselGroup
  have hH : H ≤ B := by
    rintro _ ⟨a, rfl⟩
    exact Subgroup.mem_map.mpr ⟨_, gradedInclusion_mem_gradedBesselGroup a, rfl⟩
  refine ⟨fun _ hg ↦ B.mul_mem (hU hg.1) (hH hg.2), ?_, ?_⟩
  · intro g hg h hh he
    have hdis : Disjoint U H := disjoint_map_gradedUnipotent_range_gradedInclusion f
    have he' := Subgroup.mul_injective_of_disjoint hdis
      (a₁ := (⟨g.1, hg.1⟩, ⟨g.2, hg.2⟩)) (a₂ := (⟨h.1, hh.1⟩, ⟨h.2, hh.2⟩)) he
    exact congrArg (fun p : U × H ↦ ((p.1 : GL (X ⊕ Fin s) S), (p.2 : GL (X ⊕ Fin s) S))) he'
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := Subgroup.mem_map.mp hg
    obtain ⟨u, hu, a, rfl⟩ := exists_mem_gradedUnipotent_mul_gradedInclusion hN hr
    exact ⟨(red u, red (gradedInclusion X s N a)),
      ⟨Subgroup.mem_map.mpr ⟨u, hu, rfl⟩, MonoidHom.mem_range.mpr ⟨a, rfl⟩⟩,
      (map_mul red _ _).symm⟩

/-- The order of the reduced Bessel group is the product of the orders of the reduced
unipotent group and the reduced image of the smaller unitary group. -/
theorem card_map_gradedBesselGroup (f : R →+* S) (hN : IsLeftRegular N) :
    let red := (GeneralLinearGroup.map f).comp (unitaryGroupOf (gradedGram X s N)).subtype
    Nat.card ((gradedBesselGroup X s N).map red) =
      Nat.card ((gradedUnipotent X s N).map red) *
        Nat.card (red.comp (gradedInclusion X s N)).range := by
  dsimp only
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.Set.prod _ _).symm.trans
    (bijOn_mul_map_gradedBesselGroup (X := X) (s := s) f hN).equiv).symm

end

end TauCeti
