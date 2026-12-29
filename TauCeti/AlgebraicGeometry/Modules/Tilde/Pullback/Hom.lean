/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pushforward.SpecOver

/-!
# Morphisms out of the pullback of `M~`

Let `R` be a commutative ring, `M` an `R`-module and `q : X ⟶ Spec R` a morphism from an arbitrary
scheme. Over an affine open the sections of `q^* M~` are a base change of `M`
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackTildeSections`), but the canonical map
`Γ(X, ⊤) ⊗[R] M → Γ(q^* M~, ⊤)` (`AlgebraicGeometry.Scheme.Hom.pullbackTildeToSections`) need not be
bijective in general. The module `Γ(X, ⊤) ⊗[R] M` still controls the morphisms out of `q^* M~`: for
every `𝒪_X`-module `N`, morphisms `q^* M~ ⟶ N` are the same as `Γ(X, ⊤)`-linear maps
`Γ(X, ⊤) ⊗[R] M → Γ(N, ⊤)` (`AlgebraicGeometry.Scheme.Hom.pullbackTildeHomEquiv`). This composes
the adjunction between pullback and pushforward, the adjunction between `~` and global sections
and extension of scalars along `R → Γ(X, ⊤)`.

Consequently a linear map `l : Γ(X, ⊤) ⊗[R] M → Γ(X, ⊤) ⊗[R] N` induces a morphism
`q^* M~ ⟶ q^* N~` (`AlgebraicGeometry.Scheme.Hom.pullbackTildeMap`), compatibly with identities and
composition. No hypothesis on `X`, `M` or `N` is needed.

The `R`-algebra structure of `Γ(X, ⊤)` depends on `q`, so it is not a global instance. As in
`TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Sections`, the statements install it with `letI`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.pullbackTildeHomEquiv q M N`: morphisms `q^* M~ ⟶ N` are the
  `Γ(X, ⊤)`-linear maps `Γ(X, ⊤) ⊗[R] M → Γ(N, ⊤)`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeMap q l`: the morphism `q^* M~ ⟶ q^* N~` induced by a
  linear map `l : Γ(X, ⊤) ⊗[R] M → Γ(X, ⊤) ⊗[R] N`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.pullbackTilde_hom_ext`: morphisms out of `q^* M~` agree if they
  agree on the pullbacks of the global sections of `M~` given by the elements of `M`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTilde_tensor_hom_ext`: for a tensor product it suffices to
  test the sections given by pure tensors.
* `AlgebraicGeometry.Scheme.Hom.app_pullbackTildeToSections`: the linear map of `φ : q^* M~ ⟶ N` is
  the canonical map followed by `φ` on global sections.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeHomEquiv_comp`,
  `AlgebraicGeometry.Scheme.Hom.pullbackTildeHomEquiv_pullbackTildeMap_comp`: the equivalence is
  natural in the target and in the source.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeMap_id`,
  `AlgebraicGeometry.Scheme.Hom.pullbackTildeMap_comp`: functoriality of `pullbackTildeMap`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeMap_baseChange`: the base change of a linear map
  `f : M → N` induces the pullback of `f~`.

## References

* The Stacks Project, [Lemma 17.10.5 (01BH)](https://stacks.math.columbia.edu/tag/01BH), for
  morphisms out of the sheaf associated with a module, and
  [Lemma 17.10.7 (01BJ)](https://stacks.math.columbia.edu/tag/01BJ), for its pullbacks.
-/

public section

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (q : X ⟶ Spec R) (M : ModuleCat.{u} R)

/-- **Morphisms out of `q^* M~`.** For `q : X ⟶ Spec R` and an `𝒪_X`-module `N`, morphisms
`q^* M~ ⟶ N` are the same as `Γ(X, ⊤)`-linear maps `Γ(X, ⊤) ⊗[R] M → Γ(N, ⊤)`. A morphism `φ`
corresponds to `a ⊗ m ↦ a • φ (q^* m)`. -/
def pullbackTildeHomEquiv (N : X.Modules) :
    letI := q.sectionsAlgebra ⊤
    ((Modules.pullback q).obj (tilde M) ⟶ N) ≃ (Γ(X, ⊤) ⊗[R] M →ₗ[Γ(X, ⊤)] Γ(N, ⊤)) :=
  letI := q.sectionsAlgebra ⊤
  -- `Γ(N, ⊤)` is by definition `Γ(q_* N, ⊤)`, whose `R`-module structure the adjunctions use.
  letI : Module R Γ(N, ⊤) := (inferInstance : Module R Γ((Modules.pushforward q).obj N, ⊤))
  haveI : IsScalarTower R Γ(X, ⊤) Γ(N, ⊤) :=
    .of_algebraMap_smul fun r x ↦ (q.smul_pushforward N (U := ⊤) r x).symm
  ((Modules.pullbackPushforwardAdjunction q).homEquiv _ _).trans <|
    (tilde.adjunction.homEquiv _ _).trans <|
      (ModuleCat.homEquiv : _ ≃ (M →ₗ[R] Γ(N, ⊤))).trans
        (LinearMap.liftBaseChangeEquiv Γ(X, ⊤)).toEquiv

/-- The linear map of `φ : q^* M~ ⟶ N` sends `a ⊗ m` to `a` times the value of `φ` at the pullback
of `m`. -/
@[simp]
theorem pullbackTildeHomEquiv_tmul {N : X.Modules}
    (φ : (Modules.pullback q).obj (tilde M) ⟶ N) (a : Γ(X, ⊤)) (m : M) :
    letI := q.sectionsAlgebra ⊤
    q.pullbackTildeHomEquiv M N φ (a ⊗ₜ m) = a • φ.app ⊤ (q.pullbackTildeSections M ⊤ m) := by
  let := q.sectionsAlgebra ⊤
  -- the two structures from the definition of `pullbackTildeHomEquiv`
  let : Module R Γ(N, ⊤) := (inferInstance : Module R Γ((Modules.pushforward q).obj N, ⊤))
  have : IsScalarTower R Γ(X, ⊤) Γ(N, ⊤) :=
    .of_algebraMap_smul fun r x ↦ (q.smul_pushforward N (U := ⊤) r x).symm
  rw [pullbackTildeSections_apply, pullbackSectionsLE_top]
  -- `tildeToTop M` is the unit of `tilde.adjunction`, so `h` computes the `R`-linear map
  -- `M → Γ(q_* N, ⊤)` adjoint to `φ` at `m`.
  have h := congr($(tilde.adjunction.homEquiv_unit
    (f := (Modules.pullbackPushforwardAdjunction q).homEquiv _ _ φ)) m)
  exact (LinearMap.liftBaseChange_tmul ..).trans <| congrArg (a • ·) <| h.trans <|
    Modules.pullbackPushforwardAdjunction_homEquiv_app_apply q φ ⊤ (tildeToTop M m)

/-- The morphism `q^* M~ ⟶ N` of a linear map `l` sends the pullback of `m` to `l (1 ⊗ m)`. -/
@[simp]
theorem pullbackTildeHomEquiv_symm_app_pullbackTildeSections {N : X.Modules}
    (l : letI := q.sectionsAlgebra ⊤; Γ(X, ⊤) ⊗[R] M →ₗ[Γ(X, ⊤)] Γ(N, ⊤)) (m : M) :
    letI := q.sectionsAlgebra ⊤
    ((q.pullbackTildeHomEquiv M N).symm l).app ⊤ (q.pullbackTildeSections M ⊤ m) =
      l (1 ⊗ₜ m) := by
  let := q.sectionsAlgebra ⊤
  rw [← one_smul Γ(X, ⊤) (Modules.Hom.app _ _ _), ← pullbackTildeHomEquiv_tmul,
    Equiv.apply_symm_apply]

variable {q M} in
/-- Morphisms out of `q^* M~` agree if they agree on the pullbacks of the global sections of `M~`
given by the elements of `M`. -/
theorem pullbackTilde_hom_ext {N : X.Modules} {φ ψ : (Modules.pullback q).obj (tilde M) ⟶ N}
    (h : ∀ m : M, φ.app ⊤ (q.pullbackTildeSections M ⊤ m) =
      ψ.app ⊤ (q.pullbackTildeSections M ⊤ m)) : φ = ψ := by
  let := q.sectionsAlgebra ⊤
  apply (q.pullbackTildeHomEquiv M N).injective
  exact (TensorProduct.isBaseChange R M Γ(X, ⊤)).algHom_ext _ _ fun m ↦ by simp [h]

open MonoidalCategory in
/-- Morphisms out of `q^* (M ⊗ N)~` agree if they agree on the global sections given by the pure
tensors. The criterion is adapted from Richard Eager's unpublished Lean formalization of
Grassmannians. -/
theorem pullbackTilde_tensor_hom_ext {M N : ModuleCat.{u} R} {F : X.Modules}
    {φ ψ : (Modules.pullback q).obj (tilde (M ⊗ N)) ⟶ F}
    (h : ∀ (m : M) (n : N), φ.app ⊤ (q.pullbackTildeSections (M ⊗ N) ⊤ (m ⊗ₜ n)) =
      ψ.app ⊤ (q.pullbackTildeSections (M ⊗ N) ⊤ (m ⊗ₜ n))) : φ = ψ := by
  refine pullbackTilde_hom_ext (q := q) (M := M ⊗ N) fun t ↦ ?_
  let := q.sectionsAlgebra ⊤
  let := q.pullbackTildeSectionsModule (M ⊗ N) ⊤
  let := q.isScalarTower_pullbackTildeSections (M ⊗ N) ⊤
  let := Module.compHom Γ(F, ⊤) (algebraMap R Γ(X, ⊤))
  let := IsScalarTower.of_compHom (R := R) (A := Γ(X, ⊤)) (M := Γ(F, ⊤))
  simp only [← Modules.Hom.appₗ_apply] at h ⊢
  have heq := TensorProduct.ext'
    (g := ((φ.appₗ ⊤).restrictScalars R) ∘ₗ q.pullbackTildeSections (M ⊗ N) ⊤)
    (h := ((ψ.appₗ ⊤).restrictScalars R) ∘ₗ q.pullbackTildeSections (M ⊗ N) ⊤)
    (by simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] using h)
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] using LinearMap.congr_fun heq t

variable {M}

/-- The linear map of `φ : q^* M~ ⟶ N` is the canonical map followed by `φ` on global sections. -/
theorem app_pullbackTildeToSections {N : X.Modules} (φ : (Modules.pullback q).obj (tilde M) ⟶ N)
    (x : letI := q.sectionsAlgebra ⊤; Γ(X, ⊤) ⊗[R] M) :
    φ.app ⊤ (q.pullbackTildeToSections M ⊤ x) = q.pullbackTildeHomEquiv M N φ x := by
  let := q.sectionsAlgebra ⊤
  rw [← Modules.Hom.appₗ_apply, ← LinearMap.comp_apply]
  exact LinearMap.congr_fun
    ((TensorProduct.isBaseChange R M Γ(X, ⊤)).algHom_ext _ _ fun m ↦ by simp) x

/-- `pullbackTildeHomEquiv` is natural in the target: composing `φ : q^* M~ ⟶ N` with `ψ : N ⟶ P`
composes its linear map with `ψ` on global sections. -/
theorem pullbackTildeHomEquiv_comp {N P : X.Modules} (φ : (Modules.pullback q).obj (tilde M) ⟶ N)
    (ψ : N ⟶ P) :
    letI := q.sectionsAlgebra ⊤
    q.pullbackTildeHomEquiv M P (φ ≫ ψ) = ψ.appₗ ⊤ ∘ₗ q.pullbackTildeHomEquiv M N φ := by
  let := q.sectionsAlgebra ⊤
  exact (TensorProduct.isBaseChange R M Γ(X, ⊤)).algHom_ext _ _ fun m ↦ by simp

variable {N P : ModuleCat.{u} R}

/-- The morphism `q^* M~ ⟶ q^* N~` induced by a `Γ(X, ⊤)`-linear map
`l : Γ(X, ⊤) ⊗[R] M → Γ(X, ⊤) ⊗[R] N`. -/
def pullbackTildeMap
    (l : letI := q.sectionsAlgebra ⊤; Γ(X, ⊤) ⊗[R] M →ₗ[Γ(X, ⊤)] Γ(X, ⊤) ⊗[R] N) :
    (Modules.pullback q).obj (tilde M) ⟶ (Modules.pullback q).obj (tilde N) :=
  letI := q.sectionsAlgebra ⊤
  (q.pullbackTildeHomEquiv M _).symm (q.pullbackTildeToSections N ⊤ ∘ₗ l)

/-- The morphism induced by `l` sends the pullback of `m` to the section given by `l (1 ⊗ m)`. -/
@[simp]
theorem pullbackTildeMap_app_pullbackTildeSections
    (l : letI := q.sectionsAlgebra ⊤; Γ(X, ⊤) ⊗[R] M →ₗ[Γ(X, ⊤)] Γ(X, ⊤) ⊗[R] N) (m : M) :
    letI := q.sectionsAlgebra ⊤
    (q.pullbackTildeMap l).app ⊤ (q.pullbackTildeSections M ⊤ m) =
      q.pullbackTildeToSections N ⊤ (l (1 ⊗ₜ m)) :=
  q.pullbackTildeHomEquiv_symm_app_pullbackTildeSections M _ m

/-- On the image of the canonical map, the morphism induced by `l` is given by `l`. -/
@[simp]
theorem pullbackTildeMap_app_pullbackTildeToSections
    (l : letI := q.sectionsAlgebra ⊤; Γ(X, ⊤) ⊗[R] M →ₗ[Γ(X, ⊤)] Γ(X, ⊤) ⊗[R] N)
    (x : letI := q.sectionsAlgebra ⊤; Γ(X, ⊤) ⊗[R] M) :
    (q.pullbackTildeMap l).app ⊤ (q.pullbackTildeToSections M ⊤ x) =
      q.pullbackTildeToSections N ⊤ (l x) := by
  rw [app_pullbackTildeToSections, pullbackTildeMap, Equiv.apply_symm_apply, LinearMap.comp_apply]

/-- `pullbackTildeHomEquiv` is natural in the source: composing the morphism induced by `l` with
`φ : q^* N~ ⟶ P` precomposes the linear map of `φ` with `l`. -/
theorem pullbackTildeHomEquiv_pullbackTildeMap_comp {P : X.Modules}
    (l : letI := q.sectionsAlgebra ⊤; Γ(X, ⊤) ⊗[R] M →ₗ[Γ(X, ⊤)] Γ(X, ⊤) ⊗[R] N)
    (φ : (Modules.pullback q).obj (tilde N) ⟶ P) :
    letI := q.sectionsAlgebra ⊤
    q.pullbackTildeHomEquiv M P (q.pullbackTildeMap l ≫ φ) =
      q.pullbackTildeHomEquiv N P φ ∘ₗ l := by
  let := q.sectionsAlgebra ⊤
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, ← app_pullbackTildeToSections, ← app_pullbackTildeToSections,
    Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackTildeMap_app_pullbackTildeToSections]

/-- The identity induces the identity. -/
@[simp]
theorem pullbackTildeMap_id :
    letI := q.sectionsAlgebra ⊤
    q.pullbackTildeMap (LinearMap.id : Γ(X, ⊤) ⊗[R] M →ₗ[Γ(X, ⊤)] _) = 𝟙 _ :=
  pullbackTilde_hom_ext fun m ↦ by simp

/-- A composite of linear maps induces the composite of the induced morphisms. -/
@[simp, reassoc]
theorem pullbackTildeMap_comp
    (l : letI := q.sectionsAlgebra ⊤; Γ(X, ⊤) ⊗[R] M →ₗ[Γ(X, ⊤)] Γ(X, ⊤) ⊗[R] N)
    (l' : letI := q.sectionsAlgebra ⊤; Γ(X, ⊤) ⊗[R] N →ₗ[Γ(X, ⊤)] Γ(X, ⊤) ⊗[R] P) :
    q.pullbackTildeMap (l' ∘ₗ l) = q.pullbackTildeMap l ≫ q.pullbackTildeMap l' :=
  pullbackTilde_hom_ext fun m ↦ by simp

/-- The base change of a linear map `f : M → N` induces the pullback of `f~`. -/
theorem pullbackTildeMap_baseChange (f : M ⟶ N) :
    letI := q.sectionsAlgebra ⊤
    q.pullbackTildeMap (f.hom.baseChange Γ(X, ⊤)) = (Modules.pullback q).map (tilde.map f) :=
  letI := q.sectionsAlgebra ⊤
  pullbackTilde_hom_ext fun m ↦ by
    rw [pullbackTildeMap_app_pullbackTildeSections, LinearMap.baseChange_tmul]
    rw [pullbackTildeToSections_tmul, one_smul, pullbackTildeSections_naturality]

end AlgebraicGeometry.Scheme.Hom
