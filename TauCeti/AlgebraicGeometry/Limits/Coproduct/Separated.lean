/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Diagonals of coproducts of scheme morphisms

`diagonal_sigmaDesc_mem` gives a criterion for the diagonal of a coproduct map to satisfy a
Zariski-local property. In particular, the coproduct of separated morphisms to a common base
is separated, and if the component diagonals are open immersions, so is the coproduct diagonal.
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} {ι : Type v} [Small.{u} ι] {D : ι → Scheme.{u}}
  (f : ∀ a : ι, D a ⟶ X)

/-- A Zariski-local-at-target property holds for the diagonal of a coproduct map if it holds for
the component diagonals and for every morphism from an empty scheme. -/
theorem diagonal_sigmaDesc_mem (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] (hdiag : ∀ a, P (pullback.diagonal (f a)))
    (hempty : ∀ {U V : Scheme.{u}} (g : U ⟶ V) [IsEmpty U], P g) :
    P (pullback.diagonal (Sigma.desc f)) := by
  let 𝒰 := sigmaOpenCover D
  refine IsZariskiLocalAtTarget.of_openCover
    (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 (Sigma.desc f) (Sigma.desc f)) ?_
  rintro ⟨a, b⟩
  let g := Sigma.desc f
  -- The restriction is the second projection from the pullback along the cover map for
  -- `(a, b)`. Unfold the cover here to identify that map with `pullback.map` on the coprojections.
  change P (pullback.snd (pullback.diagonal g)
    (pullback.map (Sigma.ι D a ≫ g) (Sigma.ι D b ≫ g) g g (Sigma.ι D a)
      (Sigma.ι D b) (𝟙 X) (by simp) (by simp)))
  rw [← (pullback_map_diagonal_isPullback (Sigma.ι D a) (Sigma.ι D b) g).isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso P]
  obtain rfl | hab := eq_or_ne a b
  · rw [← MorphismProperty.cancel_left_of_respectsIso P (pullback.diagonal (Sigma.ι D a))]
    have hcomp : Sigma.ι D a ≫ g = f a := Sigma.ι_comp_desc _ _
    have h : P (pullback.diagonal (Sigma.ι D a ≫ g)) :=
      (congrArg (fun q ↦ P (pullback.diagonal q)) hcomp).mpr (hdiag a)
    convert h using 1
    ext <;> simp
  · have := isEmpty_pullback_sigmaι_of_ne D hab
    exact hempty _

/-- A coproduct of separated morphisms to a common base is separated. -/
instance isSeparated_sigmaDesc [∀ a, IsSeparated (f a)] : IsSeparated (Sigma.desc f) :=
  ⟨diagonal_sigmaDesc_mem f @IsClosedImmersion (fun _ ↦ inferInstance) fun g ↦
    .of_isPreimmersion g (by rw [Set.range_eq_empty]; exact isClosed_empty)⟩

/-- If each component diagonal is open, the diagonal of the coproduct map is open.
In particular, this applies to coproducts of monomorphisms to a common base. -/
instance isOpenImmersion_diagonal_sigmaDesc
    [∀ a, IsOpenImmersion (pullback.diagonal (f a))] :
    IsOpenImmersion (pullback.diagonal (Sigma.desc f)) :=
  diagonal_sigmaDesc_mem f @IsOpenImmersion (fun _ ↦ inferInstance) fun _ ↦ inferInstance

end TauCeti.AlgebraicGeometry
