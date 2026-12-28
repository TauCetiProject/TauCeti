/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Hom
public import TauCeti.AlgebraicGeometry.Sites.Big.Module

/-!
# Restriction of morphisms between pullbacks of `M~`

Let `R` be a commutative ring, `M` and `N` two `R`-modules and `q : X ⟶ Spec R` an arbitrary
scheme over `Spec R`. A `Γ(X, ⊤)`-linear map `l : Γ(X, ⊤) ⊗[R] M → Γ(X, ⊤) ⊗[R] N` induces a
morphism `q^* M~ ⟶ q^* N~` (`AlgebraicGeometry.Scheme.Hom.pullbackTildeMap`). This file shows that
the construction is compatible with a change of the scheme `X`: for `g : Y ⟶ X`, the restriction
along `g` of the morphism induced by `l`, which is a morphism `(g ≫ q)^* M~ ⟶ (g ≫ q)^* N~`, is
induced by the base change of `l` along `g^♯ : Γ(X, ⊤) → Γ(Y, ⊤)`
(`AlgebraicGeometry.Scheme.Hom.modulesPullHom_pullbackTildeMap`).

So a family of linear maps, one for each scheme over `Spec R` and compatible with extension of
scalars, gives a section of the presheaf of morphisms from `M~` to `N~`. For example, let `G` be an
affine group scheme over `R` and `M` a comodule over its coordinate ring. A fixed `R`-point of `G`
acts linearly on `M`, and the base changes of this action to all schemes over `Spec R` form such a
family with `N = M`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.bigSectionsRestrictLE_pullbackTildeSections`: the pullbacks of an
  element of `M` to schemes over `Spec R` restrict to one another.
* `AlgebraicGeometry.Scheme.Hom.bigSectionsRestrictLE_pullbackTildeToSections`: the canonical maps
  `Γ(X, U) ⊗[R] M → Γ(q^* M~, U)` commute with restriction along morphisms of schemes over
  `Spec R`.
* `AlgebraicGeometry.Scheme.Hom.modulesPullHom_pullbackTildeMap`: restriction of the morphism
  induced by a linear map is induced by the base change of the linear map.

## References

* The Stacks Project, [Lemma 17.10.7 (01BJ)](https://stacks.math.columbia.edu/tag/01BJ).
-/

public section

universe u

open CategoryTheory TensorProduct AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Hom TauCeti.AlgebraicGeometry.Descent

variable {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}

namespace AlgebraicGeometry.Scheme.Hom

/-- Restriction along a morphism `g : Y ⟶ X` over `Spec R` sends the pullback of `m : M` to an open
`U` of `X` to its pullback to any open `V` of `Y` mapping into `U`. For restriction between opens
of one scheme see `AlgebraicGeometry.Scheme.Hom.map_pullbackTildeSections`. -/
@[simp]
theorem bigSectionsRestrictLE_pullbackTildeSections {X Y : Scheme.{u}} (g : Y ⟶ X)
    {q : X ⟶ Spec R} {q' : Y ⟶ Spec R} (hg : g ≫ q = q')
    {U : X.Opens} {V : Y.Opens} (h : V ≤ g ⁻¹ᵁ U) (m : M) :
    Modules.bigSectionsRestrictLE (tilde M) g hg U V h (q.pullbackTildeSections M U m) =
      q'.pullbackTildeSections M V m := by
  rw [pullbackTildeSections_apply, pullbackTildeSections_apply]
  exact Modules.bigSectionsRestrictLE_pullbackSectionsLE (tilde M) g hg ⊤ U V le_top h le_top _

/-- The canonical maps `Γ(X, U) ⊗[R] M → Γ(q^* M~, U)` commute with restriction along a
morphism `g : Y ⟶ X` over `Spec R` to any open `V` mapping into `U`. For restriction between opens
of one scheme see `AlgebraicGeometry.Scheme.Hom.map_pullbackTildeToSections`. -/
theorem bigSectionsRestrictLE_pullbackTildeToSections {X Y : Scheme.{u}} (g : Y ⟶ X)
    {q : X ⟶ Spec R} {q' : Y ⟶ Spec R} (hg : g ≫ q = q')
    {U : X.Opens} {V : Y.Opens} (h : V ≤ g ⁻¹ᵁ U)
    (x : letI := q.sectionsAlgebra U; Γ(X, U) ⊗[R] M) :
    letI := q.sectionsAlgebra U
    letI := q'.sectionsAlgebra V
    Modules.bigSectionsRestrictLE (tilde M) g hg U V h (q.pullbackTildeToSections M U x) =
      q'.pullbackTildeToSections M V ((appLEₐ g hg h).toLinearMap.rTensor M x) := by
  let := q.sectionsAlgebra U
  let := q'.sectionsAlgebra V
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [LinearMap.rTensor_tmul, pullbackTildeToSections_tmul, pullbackTildeToSections_tmul]
    rw [Modules.bigSectionsRestrictLE_apply, map_smulₛₗ, Modules.Hom.app_smul]
    rw [← Modules.bigSectionsRestrictLE_apply, bigSectionsRestrictLE_pullbackTildeSections]
    exact congrArg (· • _) (appLEₐ_apply g hg h a).symm
  | add x y hx hy =>
    simp only [Modules.bigSectionsRestrictLE_apply, map_add] at hx hy ⊢
    rw [hx, hy]

/-- **Restriction of the morphism induced by a linear map.** Let `g : Y ⟶ X` be a morphism of
schemes over `Spec R`, with structure morphisms `q` and `q' = g ≫ q`. If the linear map `l'` over
`Γ(Y, ⊤)` is the base change of `l` along `g^♯`, then the restriction along `g` of the morphism
`q^* M~ ⟶ q^* N~` induced by `l` is the morphism `q'^* M~ ⟶ q'^* N~` induced by `l'`. -/
theorem modulesPullHom_pullbackTildeMap {X Y : Scheme.{u}} (g : Y ⟶ X)
    {q : X ⟶ Spec R} {q' : Y ⟶ Spec R} (hg : g ≫ q = q')
    {l : letI := q.sectionsAlgebra ⊤; Γ(X, ⊤) ⊗[R] M →ₗ[Γ(X, ⊤)] Γ(X, ⊤) ⊗[R] N}
    {l' : letI := q'.sectionsAlgebra ⊤; Γ(Y, ⊤) ⊗[R] M →ₗ[Γ(Y, ⊤)] Γ(Y, ⊤) ⊗[R] N}
    (h : letI := q.sectionsAlgebra ⊤; letI := q'.sectionsAlgebra ⊤
      ∀ m : M, l' (1 ⊗ₜ m) =
        (appLEₐ (R := R) (U := ⊤) (V := ⊤) g hg le_top).toLinearMap.rTensor N (l (1 ⊗ₜ m))) :
    modulesPullHom (q.pullbackTildeMap l) g q' q' hg hg = q'.pullbackTildeMap l' := by
  subst hg
  let := q.sectionsAlgebra ⊤
  let := (g ≫ q).sectionsAlgebra ⊤
  refine pullbackTilde_hom_ext fun m ↦ ?_
  rw [pullbackTildeMap_app_pullbackTildeSections, h,
    ← g.bigSectionsRestrictLE_pullbackTildeSections (U := ⊤) rfl le_top m]
  refine (Modules.bigSectionsRestrictLE_app g rfl rfl _ ⊤ ⊤ le_top _).symm.trans ?_
  rw [pullbackTildeMap_app_pullbackTildeSections]
  exact g.bigSectionsRestrictLE_pullbackTildeToSections (U := ⊤) (V := ⊤) rfl le_top _

end AlgebraicGeometry.Scheme.Hom
