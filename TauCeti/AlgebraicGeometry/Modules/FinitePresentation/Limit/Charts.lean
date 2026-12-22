/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Affine
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered

/-!
# Finitely presented coefficient models on affine charts

Take finitely many charts over a fixed stage of a cofiltered inverse system with affine
pullbacks to the stages of its slice. Finitely presented modules on their limit pullbacks
admit separate finitely presented models at one common slice object. The models recover
the respective modules along the canonical projections. Compatibility on overlaps is
outside the statement. The base-changed limits come from
`CategoryTheory.Limits.IsLimit.pullbackOver`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Limits hiding pullback

universe u

namespace CategoryTheory.Functor

noncomputable section

variable {J : Type u} [Category.{u} J] [IsCofilteredOrEmpty J]
  (D : J ⥤ Scheme.{u}) (i₀ : J)

/-- Suppose finitely many charts over the fixed base stage have affine pullbacks at
every slice object. Finitely presented modules on the limit pullbacks have separate
finitely presented models on the chart pullbacks to one common slice object, compared
along the canonical cone projections. This concerns the individual modules, with no
overlap data, and follows from the affine case of the Stacks Project,
[Lemma 32.10.2(1), Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR). -/
theorem exists_finitePresentation_models_at_common_stage_on_affine_pullbacks
    (c : Cone D) (hc : IsLimit c) {A : Type*} [Finite A]
    (X : A → Scheme.{u})
    (f : ∀ a, X a ⟶ D.obj i₀)
    [∀ a (j : Over i₀), IsAffine ((D.pullbackOver (f a)).obj j)]
    (M : ∀ a, (Limits.pullback (c.π.app i₀) (f a)).Modules)
    [∀ a, (M a).IsFinitePresentation] :
    ∃ (j : Over i₀) (N : ∀ a, (Limits.pullback (D.map j.hom) (f a)).Modules),
      (∀ a, (N a).IsFinitePresentation) ∧
      ∀ a, Nonempty ((pullback ((c.pullbackOver (f a)).π.app j)).obj (N a) ≅ M a) := by
  let K := unopUnop (Over i₀)
  let E (a : A) := K ⋙ D.pullbackOver (f a)
  let cE (a : A) := (c.pullbackOver (f a)).whisker K
  let hcE (a : A) : IsLimit (cE a) :=
    (Functor.Initial.isLimitWhiskerEquiv K _).symm (hc.pullbackOver (f a))
  -- The double-opposite equivalence evaluates each diagram at the underlying slice object.
  have hAff (a : A) (j : (Over i₀)ᵒᵖᵒᵖ) : IsAffine ((E a).obj j) :=
    inferInstanceAs (IsAffine ((D.pullbackOver (f a)).obj j.unop.unop))
  -- Whiskering changes the index of each projection and retains the cone point.
  have hM : ∀ a, (M a : (cE a).pt.Modules).IsFinitePresentation := fun a ↦
    inferInstanceAs (M a).IsFinitePresentation
  obtain ⟨j, N, hN, h⟩ :=
    TauCeti.exists_finitePresentation_models_at_common_stage_of_affine_limits E cE hcE M
  -- At `op j`, the whiskered diagram and cone leg are those at `j.unop`.
  exact ⟨j.unop, N, hN, h⟩

end

end CategoryTheory.Functor
