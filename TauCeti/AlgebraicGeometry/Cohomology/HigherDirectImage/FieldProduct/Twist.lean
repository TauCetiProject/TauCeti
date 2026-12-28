/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.AdditiveFunctor
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-!
# Cohomology of a product over a field, twisted from the second factor

Let `K` be a field, `f : X ⟶ Spec K` proper, `b : B ⟶ Spec K` any scheme over `K`, and
`P = X ×_K B` with projections `pX : P ⟶ X` and `π : P ⟶ B`. For a coherent module `M` on `X` and
a finite locally free sheaf `E` on `B`, flat base change and the projection formula give
`Rⁿ π_* (pX^* M ⊗ π^* E) ≅ Hⁿ(X, M) ⊗_K E`, a finite direct sum of copies of `E`. So if `E` has no
nonzero global section, neither has this higher direct image
(`CategoryTheory.IsPullback.hom_higherDirectImage_tensor_eq_zero_of_forall_hom_eq_zero`), and
every class in `Hⁿ(P, pX^* M ⊗ π^* E)` vanishes over the inverse image of every affine open of `B`
by `AlgebraicGeometry.Scheme.Hom.cohomologyOnRes_eq_zero_of_forall_hom_eq_zero`.

This is used to prove the vanishing of the cohomology of a nontrivial translation-invariant line
bundle on an abelian variety.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3.
* D. Mumford, *Abelian Varieties*, §8.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules Scheme.Hom

variable {K : Type u} [Field K] {X B P : Scheme.{u}} {f : X ⟶ Spec (.of K)}
  {b : B ⟶ Spec (.of K)} {pX : P ⟶ X} {π : P ⟶ B} (H : IsPullback pX π f b)

include H in
/-- **Global sections of a twisted higher direct image.** Let `P = X ×_K B` with `X` proper over
the field `K`, `M` a coherent module on `X` and `E` a finite locally free sheaf on `B` without
nonzero global sections. Then `Rⁿ π_* (pX^* M ⊗ π^* E)`, a finite direct sum of copies of `E`, has
no nonzero global section. -/
theorem _root_.CategoryTheory.IsPullback.hom_higherDirectImage_tensor_eq_zero_of_forall_hom_eq_zero
    [IsProper f] (M : X.Modules) [M.IsFinitePresentation] (E : FiniteLocallyFreeSheaf B)
    (hE : ∀ s : 𝟙_ B.Modules ⟶ E.obj, s = 0) (n : ℕ)
    (φ : 𝟙_ B.Modules ⟶ (π.higherDirectImage n).obj
      ((pullback pX).obj M ⊗ (pullback π).obj E.obj)) : φ = 0 := by
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let : MonoidalPreadditive B.Modules := TauCeti.SheafOfModules.monoidalPreadditive B.sheaf
  have : IsProper (X ↘ Spec (.of K)) := ‹IsProper f›
  have := finite_cohomology_of_isProper K M n
  have hβ := H.isIso_higherDirectImageBaseChange_app n M
  have : (Scheme.Modules.pullback b).Additive :=
    (Scheme.Modules.pullback b).additive_of_preserves_binary_products
  have : (tilde.functor (.of K)).Additive := tilde.adjunction.left_adjoint_additive
  let F : ModuleCat.{u} K ⥤ B.Modules :=
    tilde.functor (.of K) ⋙ Scheme.Modules.pullback b ⋙ tensorLeft E.obj
  have : F.Additive := inferInstance
  -- The value of `F` at the one-dimensional space is `E`.
  let e₁ : F.obj (ModuleCat.of K K) ≅ E.obj :=
    (tensorLeft E.obj).mapIso ((Scheme.Modules.pullback b).mapIso (tildeSelf (R := .of K)) ≪≫
      Scheme.Modules.pullbackObjUnitIso b) ≪≫ ρ_ _
  -- The value of `F` at `Hⁿ(X, M)` is the twisted higher direct image.
  let e₂ : F.obj (ModuleCat.of K (Cohomology M n)) ≅ (π.higherDirectImage n).obj
      ((Scheme.Modules.pullback pX).obj M ⊗ (Scheme.Modules.pullback π).obj E.obj) :=
    (tensorLeft E.obj).mapIso ((Scheme.Modules.pullback b).mapIso
      (M.tildeCohomologyIsoHigherDirectImage K n) ≪≫
        @asIso _ _ _ _ ((higherDirectImageBaseChange H.w n).app M) hβ) ≪≫
    (FiniteLocallyFreeSheaf.higherDirectImageTensorLeftIso π E n).app _ ≪≫
    (π.higherDirectImage n).mapIso
      (eqToIso (congrArg (· ⊗ _) (FiniteLocallyFreeSheaf.pullback_obj_obj π E)) ≪≫ β_ _ _)
  have h := F.hom_obj_eq_zero_of_finite_of_projective (T := 𝟙_ B.Modules)
    (fun ψ ↦ by simpa using hE (ψ ≫ e₁.hom)) (ModuleCat.of K (Cohomology M n)) (φ ≫ e₂.inv)
  simpa using h

end TauCeti.AlgebraicGeometry
