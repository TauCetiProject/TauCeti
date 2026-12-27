/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.CommonStage
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered

/-!
# Finitely presented coefficient models on charts

Take finitely many charts over a fixed stage of a cofiltered inverse system, whose pullbacks to the
stages of its slice have affine transition morphisms and are quasi-compact and quasi-separated at
one slice object. Finitely presented modules on their limit pullbacks admit separate finitely
presented models at one common slice object. The models recover the respective modules along the
canonical projections. Compatibility on overlaps is outside the statement. The base-changed limits
come from `CategoryTheory.Limits.IsLimit.pullbackOver`.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Limits hiding pullback

universe u

namespace CategoryTheory.Functor

variable {J : Type u} [Category.{u} J] [IsCofilteredOrEmpty J]
  (D : J ⥤ Scheme.{u}) (i₀ : J)

/-- Suppose the pullbacks of each of finitely many charts over the fixed base stage to the slice
objects have affine transition morphisms, and are quasi-compact and quasi-separated at some slice
object. This holds for instance if all these pullbacks are affine. Finitely presented modules on the
limit pullbacks have separate finitely presented models on the chart pullbacks to one common slice
object, compared along the canonical cone projections. This concerns the individual modules, with no
overlap data, and follows from the Stacks Project,
[Lemma 32.10.2(1), Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR). -/
theorem exists_finitePresentation_models_at_common_stage_on_pullbacks
    (c : Cone D) (hc : IsLimit c) {A : Type*} [Finite A]
    (X : A → Scheme.{u})
    (f : ∀ a, X a ⟶ D.obj i₀)
    [∀ a {j k : Over i₀} (g : j ⟶ k), IsAffineHom ((D.pullbackOver (f a)).map g)]
    (j₀ : A → Over i₀) [∀ a, CompactSpace ((D.pullbackOver (f a)).obj (j₀ a))]
    [∀ a, QuasiSeparatedSpace ((D.pullbackOver (f a)).obj (j₀ a))]
    (M : ∀ a, (Limits.pullback (c.π.app i₀) (f a)).Modules)
    [∀ a, (M a).IsFinitePresentation] :
    ∃ (j : Over i₀) (N : ∀ a, (Limits.pullback (D.map j.hom) (f a)).Modules),
      (∀ a, (N a).IsFinitePresentation) ∧
      ∀ a, Nonempty ((pullback ((c.pullbackOver (f a)).π.app j)).obj (N a) ≅ M a) :=
  TauCeti.exists_finitePresentation_models_at_common_stage (fun a ↦ D.pullbackOver (f a))
    (fun a ↦ c.pullbackOver (f a)) (fun a ↦ hc.pullbackOver (f a)) j₀ M

end CategoryTheory.Functor
