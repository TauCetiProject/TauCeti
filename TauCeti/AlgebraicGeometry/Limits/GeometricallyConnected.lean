/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import TauCeti.AlgebraicGeometry.Cohomology.Proper.GeometricallyConnected
import TauCeti.AlgebraicGeometry.Geometrically.Descent

/-!
# Geometrically connected fibres at a finite stage

Let `S = lim Dᵢ` be a cofiltered limit of schemes with affine transition maps, and let
`p : X ⟶ D_{i₀}` be a proper flat morphism with geometrically reduced fibres, for instance a proper
smooth morphism, over a quasi-compact locally Noetherian member. If the base change of `p` to `S`
is geometrically connected, then so is its base change to some `Dⱼ`
(`CategoryTheory.Limits.IsLimit.exists_geometricallyConnected_pullback_snd`). Indeed, the points of
`D_{i₀}` with geometrically connected fibre form an open set, which contains the image of `S` and
therefore the image of some `Dⱼ`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace CategoryTheory.Limits.IsLimit

variable {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)] {c : Cone D}

/-- **Geometrically connected fibres at a finite stage.** Let `S = lim Dᵢ` be a cofiltered limit of
schemes with affine transition maps, and let `p : X ⟶ D_{i₀}` be proper and flat with geometrically
reduced fibres over a quasi-compact locally Noetherian member. If the base change of `p` to `S` is
geometrically connected, then so is its base change to some `Dⱼ`. -/
theorem exists_geometricallyConnected_pullback_snd (hc : IsLimit c) {i₀ : I}
    [CompactSpace (D.obj i₀)] [IsLocallyNoetherian (D.obj i₀)] {X : Scheme.{u}}
    (p : X ⟶ D.obj i₀) [IsProper p] [Flat p] [GeometricallyReduced p]
    [h : GeometricallyConnected (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (a : j ⟶ i₀), GeometricallyConnected (pullback.snd p (D.map a)) := by
  -- The locus of geometrically connected fibres is open and contains the image of the limit.
  let V : (D.obj i₀).Opens := ⟨_, p.isOpen_setOf_geometricallyConnected_fiberToSpecResidueField⟩
  have hV : c.π.app i₀ ⁻¹ᵁ V = ⊤ := top_le_iff.mp fun s _ ↦ (Scheme.Hom.mem_preimage _).mpr <|
    (geometricallyConnected_iff_forall_fiberToSpecResidueField_of_isPullback
      (.of_hasPullback p (c.π.app i₀))).mp h s
  -- The members over `D_{i₀}` are quasi-compact, and one of them maps into this locus.
  have (j : Over i₀) : CompactSpace ((Over.forget i₀ ⋙ D).obj j) :=
    QuasiCompact.compactSpace_of_compactSpace (D.map j.hom)
  have (j k : Over i₀) (a : j ⟶ k) : IsAffineHom ((Over.forget i₀ ⋙ D).map a) :=
    inferInstanceAs (IsAffineHom (D.map a.left))
  obtain ⟨j, a, ha⟩ := exists_map_eq_top (Over.forget i₀ ⋙ D) (c.whisker (Over.forget i₀))
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i₀) c).symm hc) (i := Over.mk (𝟙 i₀)) V hV
  exact ⟨j.left, a.left, (geometricallyConnected_iff_forall_fiberToSpecResidueField_of_isPullback
    (.of_hasPullback p (D.map a.left))).mpr fun t ↦
      (Scheme.Hom.mem_preimage _).mp (ha.ge (Set.mem_univ t))⟩

end CategoryTheory.Limits.IsLimit
