/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Hom.Basic

/-!
# Line-bundle functionals on residue-field fibres

A line-bundle functional is injective on every residue-field fibre if it is nonzero
on each nonempty fibre and those fibres are integral.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

/-- A line-bundle functional is injective on each residue-field fibre if each nonempty fibre
is integral and the pulled-back functional there is nonzero. -/
theorem fiber_mono_of_ne_zero {S X : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)
    (φ : L.obj ⟶ 𝟙_ X.Modules)
    (hφ : ∀ s : S, Nonempty (f.fiber s) → IsIntegral (f.fiber s) ∧
      (Scheme.Modules.pullback (f.fiberι s)).map φ ≫
        (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom ≠ 0) :
    ∀ s : S, Mono ((Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom) := by
  intro s
  by_cases hs : Nonempty (f.fiber s)
  · obtain ⟨hintegral, hne⟩ := hφ s hs
    let Ls : InvertibleSheaf (f.fiber s) :=
      ⟨(Scheme.Modules.pullback (f.fiberι s)).obj L.obj, inferInstance⟩
    let ψ : Ls.obj ⟶ 𝟙_ (f.fiber s).Modules :=
      (Scheme.Modules.pullback (f.fiberι s)).map φ ≫
        (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom
    exact Ls.mono_of_ne_zero_to_unit ψ hne
  · constructor
    intro Z g h _
    apply Scheme.Modules.hom_ext
    intro U
    let : IsEmpty U := ⟨fun x ↦ hs ⟨x.val⟩⟩
    ext x
    exact Scheme.Modules.section_ext_of_isEmpty _ _

end TauCeti.AlgebraicGeometry.InvertibleSheaf
