/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Restricting the scalars of diffeomorphisms

Let `𝕜'` be a normed algebra over `𝕜`, and let the model spaces be normed spaces over both fields,
compatibly. A `C^n` diffeomorphism for boundaryless models over `𝕜'` is, with the same underlying
equivalence, a `C^n` diffeomorphism for their scalar restrictions over `𝕜`, since a `C^n` map over
`𝕜'` is `C^n` over `𝕜` (`ContMDiff.restrictScalars`). This file bundles that diffeomorphism and
records its compatibility with the identity, inverses, and composition.

The main example is a biholomorphism between complex manifolds modelled on `𝓘(ℂ, E)` and
`𝓘(ℂ, E')`, which is a diffeomorphism between the underlying real manifolds modelled on
`𝓘(ℝ, E)` and `𝓘(ℝ, E')`.

## Main definitions

* `Diffeomorph.restrictScalars`: a diffeomorphism over `𝕜'` regarded as a diffeomorphism over `𝕜`.
* `Diffeomorph.toRestrictScalarsSelfModel`: replace a target model `𝓘(𝕜', E).restrictScalars 𝕜`
  by `𝓘(𝕜, E)`.
* `Diffeomorph.ofRestrictScalarsSelfModel`: replace a target model `𝓘(𝕜, E)` by
  `𝓘(𝕜', E).restrictScalars 𝕜`.
* `Diffeomorph.restrictScalarsSelf`: restrict scalars between self models and use the resulting
  self models over `𝕜`.

## Main results

* `Diffeomorph.coe_restrictScalars`: it has the same underlying map.
* `Diffeomorph.restrictScalars_refl`, `Diffeomorph.restrictScalars_symm`,
  `Diffeomorph.restrictScalars_trans`: restriction of scalars commutes with the identity, inverses,
  and composition.
* `Diffeomorph.restrictScalarsSelf_refl`, `Diffeomorph.restrictScalarsSelf_symm`,
  `Diffeomorph.restrictScalarsSelf_trans`: the corresponding laws for self models.
* `Diffeomorph.toRestrictScalarsSelfModel_trans`, `Diffeomorph.ofRestrictScalarsSelfModel_trans`:
  changing the target self model commutes with precomposition.
* `Diffeomorph.contMDiff_modelWithCornersSelf_restrictScalars`: for models `𝓘(𝕜', E)`, the
  diffeomorphism is `C^n` for `𝓘(𝕜, E)`.
-/

public section

open Function
open scoped Manifold

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedSpace 𝕜' E'] [IsScalarTower 𝕜 𝕜' E'] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜' E H} {I' : ModelWithCorners 𝕜' E' H'}
  {J : ModelWithCorners 𝕜' F H''} [I.Boundaryless] [I'.Boundaryless] [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] {n : WithTop ℕ∞}

namespace Diffeomorph

variable (𝕜)

/-- A `C^n` diffeomorphism for boundaryless models over `𝕜'` is a `C^n` diffeomorphism for
their scalar restrictions to `𝕜`, with the same underlying equivalence. For instance, a
biholomorphism between complex manifolds is a diffeomorphism of the underlying real manifolds. -/
def restrictScalars (Φ : M ≃ₘ^n⟮I, I'⟯ N) :
    M ≃ₘ^n⟮I.restrictScalars 𝕜, I'.restrictScalars 𝕜⟯ N where
  toEquiv := Φ.toEquiv
  contMDiff_toFun := Φ.contMDiff.restrictScalars 𝕜
  contMDiff_invFun := Φ.symm.contMDiff.restrictScalars 𝕜

variable (Φ : M ≃ₘ^n⟮I, I'⟯ N)

/-- Restricting the scalars of a diffeomorphism does not change its underlying equivalence. -/
@[simp]
theorem restrictScalars_toEquiv : (Φ.restrictScalars 𝕜).toEquiv = Φ.toEquiv :=
  (rfl)

/-- Restricting the scalars of a diffeomorphism does not change its underlying map. -/
@[simp]
theorem coe_restrictScalars : ⇑(Φ.restrictScalars 𝕜) = Φ :=
  (rfl)

/-- Restricting the scalars of a diffeomorphism does not change its underlying homeomorphism. -/
@[simp]
theorem restrictScalars_toHomeomorph :
    (Φ.restrictScalars 𝕜).toHomeomorph = Φ.toHomeomorph :=
  (rfl)

/-- Restricting the scalars of diffeomorphisms is injective. -/
theorem restrictScalars_injective :
    Injective (restrictScalars 𝕜 : (M ≃ₘ^n⟮I, I'⟯ N) → _) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- Restricting the scalars of the identity diffeomorphism gives the identity diffeomorphism. -/
@[simp]
theorem restrictScalars_refl :
    (Diffeomorph.refl I M n).restrictScalars 𝕜 = Diffeomorph.refl (I.restrictScalars 𝕜) M n :=
  (rfl)

/-- Restricting scalars commutes with taking the inverse diffeomorphism. -/
@[simp]
theorem restrictScalars_symm : (Φ.restrictScalars 𝕜).symm = Φ.symm.restrictScalars 𝕜 :=
  (rfl)

/-- Restricting scalars commutes with the composition of diffeomorphisms. -/
@[simp]
theorem restrictScalars_trans (Ψ : N ≃ₘ^n⟮I', J⟯ P) :
    (Φ.trans Ψ).restrictScalars 𝕜 = (Φ.restrictScalars 𝕜).trans (Ψ.restrictScalars 𝕜) :=
  (rfl)

section SelfModels

omit [NormedAlgebra 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' E]

variable {G H₀ M₀ N₀ : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [TopologicalSpace H₀] {K : ModelWithCorners 𝕜 G H₀}
  [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [TopologicalSpace N₀] [ChartedSpace E N₀]

/-- Read a diffeomorphism into the scalar restriction of a self model as one into the self model
over the smaller field. The underlying equivalence is unchanged. -/
def toRestrictScalarsSelfModel (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜', E).restrictScalars 𝕜⟯ N₀) :
    M₀ ≃ₘ^n⟮K, 𝓘(𝕜, E)⟯ N₀ where
  toEquiv := e.toEquiv
  contMDiff_toFun := by
    simpa only [modelWithCornersSelf_restrictScalars] using e.contMDiff_toFun
  contMDiff_invFun := by
    simpa only [modelWithCornersSelf_restrictScalars] using e.contMDiff_invFun

/-- Changing the scalar-restricted target model preserves the underlying equivalence. This allows
identities and inverses to be compared independently of the source and target models. -/
@[simp]
theorem toRestrictScalarsSelfModel_toEquiv
    (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜', E).restrictScalars 𝕜⟯ N₀) :
    (e.toRestrictScalarsSelfModel).toEquiv = e.toEquiv :=
  (rfl)

/-- The underlying map after changing the scalar-restricted target model. -/
@[simp]
theorem coe_toRestrictScalarsSelfModel (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜', E).restrictScalars 𝕜⟯ N₀) :
    ⇑e.toRestrictScalarsSelfModel = e :=
  (rfl)

/-- The underlying inverse map after changing the scalar-restricted target model. -/
@[simp]
theorem coe_toRestrictScalarsSelfModel_symm (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜', E).restrictScalars 𝕜⟯ N₀) :
    ⇑e.toRestrictScalarsSelfModel.symm = e.symm :=
  (rfl)

/-- Changing the scalar-restricted target model commutes with precomposition. -/
@[simp]
theorem toRestrictScalarsSelfModel_trans {G' H' L : Type*}
    [NormedAddCommGroup G'] [NormedSpace 𝕜 G'] [TopologicalSpace H']
    {K' : ModelWithCorners 𝕜 G' H'} [TopologicalSpace L] [ChartedSpace H' L]
    (f : L ≃ₘ^n⟮K', K⟯ M₀) (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜', E).restrictScalars 𝕜⟯ N₀) :
    (f.trans e).toRestrictScalarsSelfModel = f.trans e.toRestrictScalarsSelfModel :=
  ext fun _ ↦ rfl

variable {𝕜} (𝕜')

/-- Regard a diffeomorphism into a self model as one into the scalar restriction of a self model
over `𝕜'`, with the same underlying equivalence. -/
def ofRestrictScalarsSelfModel (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜, E)⟯ N₀) :
    M₀ ≃ₘ^n⟮K, 𝓘(𝕜', E).restrictScalars 𝕜⟯ N₀ where
  toEquiv := e.toEquiv
  contMDiff_toFun := by
    simpa only [modelWithCornersSelf_restrictScalars] using e.contMDiff_toFun
  contMDiff_invFun := by
    simpa only [modelWithCornersSelf_restrictScalars] using e.contMDiff_invFun

/-- The conversion to the scalar-restricted target model preserves the underlying equivalence. -/
@[simp]
theorem ofRestrictScalarsSelfModel_toEquiv (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜, E)⟯ N₀) :
    (e.ofRestrictScalarsSelfModel 𝕜').toEquiv = e.toEquiv :=
  (rfl)

/-- The underlying map after converting to the scalar-restricted target model. -/
@[simp]
theorem coe_ofRestrictScalarsSelfModel (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜, E)⟯ N₀) :
    ⇑(e.ofRestrictScalarsSelfModel 𝕜') = e :=
  (rfl)

/-- The underlying inverse map after converting to the scalar-restricted target model. -/
@[simp]
theorem coe_ofRestrictScalarsSelfModel_symm (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜, E)⟯ N₀) :
    ⇑(e.ofRestrictScalarsSelfModel 𝕜').symm = e.symm :=
  (rfl)

/-- Converting to the scalar-restricted target model commutes with precomposition. -/
@[simp]
theorem ofRestrictScalarsSelfModel_trans {G' H' L : Type*}
    [NormedAddCommGroup G'] [NormedSpace 𝕜 G'] [TopologicalSpace H']
    {K' : ModelWithCorners 𝕜 G' H'} [TopologicalSpace L] [ChartedSpace H' L]
    (f : L ≃ₘ^n⟮K', K⟯ M₀) (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜, E)⟯ N₀) :
    (f.trans e).ofRestrictScalarsSelfModel 𝕜' = f.trans (e.ofRestrictScalarsSelfModel 𝕜') :=
  ext fun _ ↦ rfl

/-- Converting to the scalar-restricted target model and back gives the original diffeomorphism. -/
@[simp]
theorem toRestrictScalarsSelfModel_ofRestrictScalarsSelfModel (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜, E)⟯ N₀) :
    (e.ofRestrictScalarsSelfModel 𝕜').toRestrictScalarsSelfModel 𝕜 = e :=
  toEquiv_injective rfl

/-- Converting to the self target model and back gives the original diffeomorphism. -/
@[simp]
theorem ofRestrictScalarsSelfModel_toRestrictScalarsSelfModel
    (e : M₀ ≃ₘ^n⟮K, 𝓘(𝕜', E).restrictScalars 𝕜⟯ N₀) :
    (e.toRestrictScalarsSelfModel 𝕜).ofRestrictScalarsSelfModel 𝕜' = e :=
  toEquiv_injective rfl

end SelfModels

variable {M₀ N₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E M₀]
  [TopologicalSpace N₀] [ChartedSpace E' N₀]

/-- Restrict the scalars of a diffeomorphism between self models and use the self models over the
smaller field. -/
def restrictScalarsSelf (e : M₀ ≃ₘ^n⟮𝓘(𝕜', E), 𝓘(𝕜', E')⟯ N₀) :
    M₀ ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E')⟯ N₀ :=
  (e.restrictScalars 𝕜).symm.toRestrictScalarsSelfModel.symm.toRestrictScalarsSelfModel

/-- Restricting the scalars between self models preserves the underlying map. -/
@[simp]
theorem coe_restrictScalarsSelf (e : M₀ ≃ₘ^n⟮𝓘(𝕜', E), 𝓘(𝕜', E')⟯ N₀) :
    ⇑(e.restrictScalarsSelf 𝕜) = e :=
  (rfl)

/-- Restricting scalars between self models preserves the identity diffeomorphism. -/
@[simp]
theorem restrictScalarsSelf_refl :
    (Diffeomorph.refl 𝓘(𝕜', E) M₀ n).restrictScalarsSelf 𝕜 =
      Diffeomorph.refl 𝓘(𝕜, E) M₀ n :=
  (rfl)

/-- Restricting scalars between self models commutes with inversion. -/
@[simp]
theorem restrictScalarsSelf_symm (e : M₀ ≃ₘ^n⟮𝓘(𝕜', E), 𝓘(𝕜', E')⟯ N₀) :
    (e.restrictScalarsSelf 𝕜).symm = e.symm.restrictScalarsSelf 𝕜 :=
  (rfl)

/-- Restricting scalars between self models commutes with composition. -/
@[simp]
theorem restrictScalarsSelf_trans {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace F P₀]
    (e : M₀ ≃ₘ^n⟮𝓘(𝕜', E), 𝓘(𝕜', E')⟯ N₀)
    (f : N₀ ≃ₘ^n⟮𝓘(𝕜', E'), 𝓘(𝕜', F)⟯ P₀) :
    (e.trans f).restrictScalarsSelf 𝕜 = (e.restrictScalarsSelf 𝕜).trans (f.restrictScalarsSelf 𝕜) :=
  (rfl)

/-- A `C^n` diffeomorphism between manifolds modelled on the `𝕜'`-normed spaces `E` and `E'` is
`C^n` for the models `𝓘(𝕜, E)` and `𝓘(𝕜, E')`. For instance, a biholomorphism of Riemann surfaces
is smooth as a map of the underlying real surfaces. -/
theorem contMDiff_modelWithCornersSelf_restrictScalars {M N : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
    (Φ : M ≃ₘ^n⟮𝓘(𝕜', E), 𝓘(𝕜', E')⟯ N) : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E') n Φ := by
  simpa only [coe_restrictScalarsSelf] using (Φ.restrictScalarsSelf 𝕜).contMDiff

end Diffeomorph
