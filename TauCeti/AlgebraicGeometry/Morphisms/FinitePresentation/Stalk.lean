/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import TauCeti.AlgebraicGeometry.Limits.Affine.Localization

/-!
# Spreading out a morphism from a local scheme

An `S`-morphism from the spectrum of the local ring of `X` at `x` to a scheme locally of
finite presentation over `S` extends to an affine neighbourhood of `x`. In particular, a section
over a local ring extends to a Zariski-local section. Finite presentation allows the local ring
to have zero divisors, as happens on closed subschemes of integral schemes.

This applies Mathlib's `Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation` to
`IsAffineOpen.specStalkConeIsLimit`, the presentation by principal open neighbourhoods.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- An `S`-morphism from the local scheme at `x` to a locally finitely presented `S`-scheme
extends over an affine open neighbourhood of `x`, still over `S`. -/
theorem spread_out_of_locallyOfFinitePresentation {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    [LocallyOfFinitePresentation q] {x : X} (a : Spec (X.presheaf.stalk x) ⟶ Y)
    (ha : a ≫ q = X.fromSpecStalk x ≫ p) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hx : x ∈ U) (b : U.toScheme ⟶ Y),
      U.fromSpecStalkOfMem x hx ≫ b = a ∧ b ≫ q = U.ι ≫ p := by
  obtain ⟨V, hV, hx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top x)
  have hV : IsAffineOpen V := hV
  let t : hV.specStalkDiagram hx ⟶ (Functor.const _).obj S :=
    { app i := hV.specStalkDiagramι hx i ≫ p
      naturality i j e :=
        (hV.specStalkDiagram_map_specStalkDiagramι_assoc hx e p).trans (Category.comp_id _).symm }
  obtain ⟨i, g, hg, hq⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    _ t q _ (hV.specStalkConeIsLimit hx) a (by
      ext i
      simpa only [NatTrans.comp_app, Functor.const_map_app, t, ha] using
        hV.specStalkCone_π_app_specStalkDiagramι_assoc hx i p)
  let j := hV.specStalkDiagramι hx i
  have hxj := hV.mem_opensRange_specStalkDiagramι hx i
  refine ⟨j.opensRange, isAffineOpen_opensRange j, hxj, j.isoOpensRange.inv ≫ g, ?_, ?_⟩
  · have he : j.opensRange.fromSpecStalkOfMem x hxj ≫ j.isoOpensRange.inv =
        (hV.specStalkCone hx).π.app i := by
      rw [← cancel_mono j, Category.assoc, isoOpensRange_inv_comp, Opens.fromSpecStalkOfMem_ι]
      exact (hV.specStalkCone_π_app_specStalkDiagramι hx i).symm
    rw [← Category.assoc, he, hg]
  · have hgq : g ≫ q = j ≫ p := hq
    rw [Category.assoc, hgq, isoOpensRange_inv_comp_assoc]

end AlgebraicGeometry.Scheme.Hom
