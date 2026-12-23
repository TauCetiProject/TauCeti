/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Diffeomorphisms of products

If a diffeomorphism between nonempty products has underlying map `Prod.map f g`, then
both `f` and `g` are diffeomorphisms. No smoothness of the factor maps or their inverses
is assumed: each is recovered as a slice of the product diffeomorphism or its inverse.
This lets one promote separation of a smooth map into separation by bundled equivalences.

`Diffeomorph.prodCongrOfModels` is the product of two diffeomorphisms whose four manifolds have
independent model vector spaces, generalizing Mathlib's `Diffeomorph.prodCongr`, where the source
and target of the second factor share one.

`Diffeomorph.prodAssocOfModels` reassociates three manifold factors with independent model
vector spaces, generalizing Mathlib's `Diffeomorph.prodAssoc`, where the last two coincide.
`Diffeomorph.prodUniqueOfModels` is the projection `M × N → M` onto the first factor when `N` is
a single point, with independent models.
`Diffeomorph.prodAssocSymmSelf` regroups a triple product of normed spaces `E × F × E'`, carrying
its own model, as the product manifold `(E × F) × E'`.

The four-way exchange `((a, b), (c, d)) ↦ ((a, c), (b, d))` of a product of two products is
the diffeomorphism `Diffeomorph.prodProdProdComm`, the smooth counterpart of
`Equiv.prodProdProdComm`. It regroups a product of relations `M₁ ⇝ N₁` and `M₂ ⇝ N₂` as a
relation `M₁ × M₂ ⇝ N₁ × N₂`.

The homeomorphism underlying Mathlib's factor swap `Diffeomorph.prodComm` is
`Homeomorph.prodComm` (`Diffeomorph.toHomeomorph_prodComm`).

For manifolds modelled on normed spaces `E` and `E'`, `Diffeomorph.prodCongrChartedSpaceProd` is the
product of two diffeomorphisms for the product charts with values in `E × E'`
(`TauCeti.chartedSpaceProd`) and the model `𝓘(𝕜, E × E')`, the form in which constructions made
for manifolds modelled on a single normed space apply to a product. Its differential acts factorwise
(`Diffeomorph.mfderiv_prodCongrChartedSpaceProd_apply`), so it pulls a product vector field back to
the product of the pulled-back fields
(`Diffeomorph.mpullback_prodCongrChartedSpaceProd_prodVectorField`).
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 F' G'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
  {n : ℕ∞ω}

/-- The factors of a diffeomorphism whose underlying map separates are themselves
`C^n` diffeomorphisms. Nonemptiness excludes an empty product hiding an arbitrary factor. -/
theorem exists_factors_of_eq_prodMap
    (Q : (M × N) ≃ₘ^n⟮I.prod J, I'.prod J'⟯ (M' × N'))
    [Nonempty M] [Nonempty N] (f : M → M') (g : N → N')
    (hQ : ⇑Q = Prod.map f g) :
    ∃ (φ : M ≃ₘ^n⟮I, I'⟯ M') (ψ : N ≃ₘ^n⟮J, J'⟯ N'), ⇑φ = f ∧ ⇑ψ = g := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨y₀⟩ := ‹Nonempty N›
  have hQ' (p : M × N) : Q p = (f p.1, g p.2) := by rw [hQ, Prod.map_apply']
  -- The inverse factors are the slices of `Q.symm` through `(·, g y₀)` and `(f x₀, ·)`.
  refine ⟨⟨⟨f, fun u ↦ (Q.symm (u, g y₀)).1, fun x ↦ ?_, fun u ↦ ?_⟩, ?_,
      (Q.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).fst⟩,
    ⟨⟨g, fun v ↦ (Q.symm (f x₀, v)).2, fun y ↦ ?_, fun v ↦ ?_⟩, ?_,
      (Q.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).snd⟩, rfl, rfl⟩
  · simpa [hQ'] using congrArg Prod.fst (Q.symm_apply_apply (x, y₀))
  · simpa [hQ'] using congrArg Prod.fst (Q.apply_symm_apply (u, g y₀))
  · simpa [hQ'] using
      (Q.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := y₀)))).fst
  · simpa [hQ'] using congrArg Prod.snd (Q.symm_apply_apply (x₀, y))
  · simpa [hQ'] using congrArg Prod.snd (Q.apply_symm_apply (f x₀, v))
  · simpa [hQ'] using
      (Q.contMDiff.comp ((contMDiff_const (c := x₀)).prodMk contMDiff_id)).snd

section prodCongrOfModels

/-- The product of two diffeomorphisms, with independent model vector spaces for all four
manifolds. -/
def prodCongrOfModels (h₁ : M ≃ₘ^n⟮I, I'⟯ M') (h₂ : N ≃ₘ^n⟮J, J'⟯ N') :
    (M × N) ≃ₘ^n⟮I.prod J, I'.prod J'⟯ M' × N' where
  toEquiv := h₁.toEquiv.prodCongr h₂.toEquiv
  contMDiff_toFun := (h₁.contMDiff.comp contMDiff_fst).prodMk (h₂.contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    (h₁.symm.contMDiff.comp contMDiff_fst).prodMk (h₂.symm.contMDiff.comp contMDiff_snd)

/-- The product of two diffeomorphisms acts factorwise. -/
@[simp]
theorem coe_prodCongrOfModels (h₁ : M ≃ₘ^n⟮I, I'⟯ M') (h₂ : N ≃ₘ^n⟮J, J'⟯ N') :
    ⇑(h₁.prodCongrOfModels h₂) = Prod.map h₁ h₂ :=
  (rfl)

/-- The inverse of the product of two diffeomorphisms is the product of their inverses. -/
@[simp]
theorem prodCongrOfModels_symm (h₁ : M ≃ₘ^n⟮I, I'⟯ M') (h₂ : N ≃ₘ^n⟮J, J'⟯ N') :
    (h₁.prodCongrOfModels h₂).symm = h₁.symm.prodCongrOfModels h₂.symm :=
  (rfl)

end prodCongrOfModels

section prodAssocOfModels

variable (I J I' M N M' n)

/-- Reassociation of three manifold factors with independent model vector spaces. -/
def prodAssocOfModels :
    ((M × N) × M') ≃ₘ^n⟮(I.prod J).prod I', I.prod (J.prod I')⟯ M × (N × M') where
  toEquiv := Equiv.prodAssoc M N M'
  contMDiff_toFun := contMDiff_prod_assoc
  contMDiff_invFun := (contMDiff_fst.prodMk contMDiff_snd.fst).prodMk contMDiff_snd.snd

/-- Reassociation sends `((x, y), z)` to `(x, (y, z))`. -/
@[simp]
theorem prodAssocOfModels_apply (p : (M × N) × M') :
    prodAssocOfModels I J I' M N M' n p = (p.1.1, (p.1.2, p.2)) := (rfl)

/-- Inverse reassociation sends `(x, (y, z))` to `((x, y), z)`. -/
@[simp]
theorem prodAssocOfModels_symm_apply (p : M × (N × M')) :
    (prodAssocOfModels I J I' M N M' n).symm p = ((p.1, p.2.1), p.2.2) := (rfl)

end prodAssocOfModels

section prodUniqueOfModels

variable (I J M N n) [Unique N]

/-- The projection `M × N → M` onto the first factor, when the second factor is a single point, as
a diffeomorphism; the models of the two factors are independent. -/
def prodUniqueOfModels : (M × N) ≃ₘ^n⟮I.prod J, I⟯ M where
  toEquiv := Equiv.prodUnique M N
  contMDiff_toFun := contMDiff_fst
  contMDiff_invFun := contMDiff_id.prodMk contMDiff_const

/-- The projection onto the first factor is `Prod.fst`. -/
@[simp]
theorem coe_prodUniqueOfModels : ⇑(prodUniqueOfModels I J M N n) = Prod.fst := (rfl)

/-- The projection onto the first factor sends `(x, y)` to `x`. -/
theorem prodUniqueOfModels_apply (p : M × N) : prodUniqueOfModels I J M N n p = p.1 := (rfl)

/-- The inverse of the projection sends `x` to `(x, default)`. -/
@[simp]
theorem prodUniqueOfModels_symm_apply (x : M) :
    (prodUniqueOfModels I J M N n).symm x = (x, default) := (rfl)

end prodUniqueOfModels

section prodAssocSymmSelf

variable (𝕜 E F E' n)

/-- The regrouping `(x, y, z) ↦ ((x, y), z)` from the normed space `E × F × E'`, with its own model,
to the product manifold `(E × F) × E'`. -/
def prodAssocSymmSelf :
    (E × F × E') ≃ₘ^n⟮𝓘(𝕜, E × F × E'), 𝓘(𝕜, E × F).prod 𝓘(𝕜, E')⟯ ((E × F) × E') where
  toEquiv := (Equiv.prodAssoc E F E').symm
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.prodMk
    (contDiff_snd.comp contDiff_snd).contMDiff
  contMDiff_invFun := (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk_space
    ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd)

/-- The regrouping sends `(x, y, z)` to `((x, y), z)`. -/
@[simp]
theorem prodAssocSymmSelf_apply (p : E × F × E') :
    prodAssocSymmSelf 𝕜 E F E' n p = ((p.1, p.2.1), p.2.2) := (rfl)

/-- The inverse regrouping sends `((x, y), z)` to `(x, y, z)`. -/
@[simp]
theorem prodAssocSymmSelf_symm_apply (p : (E × F) × E') :
    (prodAssocSymmSelf 𝕜 E F E' n).symm p = (p.1.1, p.1.2, p.2) := (rfl)

end prodAssocSymmSelf

section prodProdProdComm

variable (I J I' J' M N M' N' n)

/-- `(M × N) × (M' × N')` is diffeomorphic to `(M × M') × (N × N')`, by exchanging the two
middle factors. -/
def prodProdProdComm :
    ((M × N) × (M' × N')) ≃ₘ^n⟮(I.prod J).prod (I'.prod J'), (I.prod I').prod (J.prod J')⟯
      ((M × M') × (N × N')) where
  contMDiff_toFun := (contMDiff_fst.fst.prodMk contMDiff_snd.fst).prodMk
    (contMDiff_fst.snd.prodMk contMDiff_snd.snd)
  contMDiff_invFun := (contMDiff_fst.fst.prodMk contMDiff_snd.fst).prodMk
    (contMDiff_fst.snd.prodMk contMDiff_snd.snd)
  toEquiv := Equiv.prodProdProdComm M N M' N'

/-- The inverse of the four-way exchange is the four-way exchange of the regrouped factors. -/
@[simp]
theorem prodProdProdComm_symm :
    (prodProdProdComm I J I' J' M N M' N' n).symm = prodProdProdComm I I' J J' M M' N N' n :=
  (rfl)

/-- The underlying map of the four-way exchange is `Equiv.prodProdProdComm`. -/
@[simp]
theorem coe_prodProdProdComm :
    ⇑(prodProdProdComm I J I' J' M N M' N' n) = Equiv.prodProdProdComm M N M' N' :=
  (rfl)

end prodProdProdComm

/-- The homeomorphism underlying the factor swap `M × N ≃ N × M` is the factor swap. -/
@[simp]
theorem toHomeomorph_prodComm :
    (Diffeomorph.prodComm I J M N n).toHomeomorph = Homeomorph.prodComm M N :=
  Homeomorph.ext fun _ ↦ rfl

end Diffeomorph

/-! ### Products of diffeomorphisms in the product charts -/

namespace Diffeomorph

section prodCongrChartedSpaceProd

attribute [local instance low] TauCeti.chartedSpaceProd

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {M M' N N' : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E M']
  [TopologicalSpace N] [ChartedSpace E' N] [TopologicalSpace N'] [ChartedSpace E' N']
  {n : ℕ∞ω}

/-- The product of two diffeomorphisms of manifolds modelled on the normed spaces `E` and `E'`, for
the product charts with values in `E × E'` (`TauCeti.chartedSpaceProd`) and the model
`𝓘(𝕜, E × E')`, rather than Mathlib's product model of `Diffeomorph.prodCongr`. -/
-- The body is exposed: the critical points and Morse charts of a function pulled back along the
-- product attach to points whose types mention its value `(h₁ x, h₂ y)`, which must reduce.
@[expose]
def prodCongrChartedSpaceProd (h₁ : M ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ M')
    (h₂ : N ≃ₘ^n⟮𝓘(𝕜, E'), 𝓘(𝕜, E')⟯ N') :
    (M × N) ≃ₘ^n⟮𝓘(𝕜, E × E'), 𝓘(𝕜, E × E')⟯ M' × N' where
  toEquiv := h₁.toEquiv.prodCongr h₂.toEquiv
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod]
    exact h₁.contMDiff.prodMap h₂.contMDiff
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod]
    exact h₁.symm.contMDiff.prodMap h₂.symm.contMDiff

variable (h₁ : M ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ M') (h₂ : N ≃ₘ^n⟮𝓘(𝕜, E'), 𝓘(𝕜, E')⟯ N')

/-- The product of two diffeomorphisms acts factorwise. -/
@[simp]
theorem coe_prodCongrChartedSpaceProd : ⇑(h₁.prodCongrChartedSpaceProd h₂) = Prod.map h₁ h₂ :=
  (rfl)

/-- The inverse of the product of two diffeomorphisms is the product of their inverses. -/
@[simp]
theorem prodCongrChartedSpaceProd_symm :
    (h₁.prodCongrChartedSpaceProd h₂).symm = h₁.symm.prodCongrChartedSpaceProd h₂.symm :=
  (rfl)

/-- The differential of the product of two diffeomorphisms acts factorwise. -/
theorem mfderiv_prodCongrChartedSpaceProd_apply (hn : n ≠ 0) (z : M × N)
    (v : TangentSpace 𝓘(𝕜, E × E') z) :
    mfderiv 𝓘(𝕜, E × E') 𝓘(𝕜, E × E') (h₁.prodCongrChartedSpaceProd h₂) z v =
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) h₁ z.1 v.1, mfderiv 𝓘(𝕜, E') 𝓘(𝕜, E') h₂ z.2 v.2) := by
  rw [coe_prodCongrChartedSpaceProd, modelWithCornersSelf_prod,
    mfderiv_prodMap ((h₁.mdifferentiable hn) z.1) ((h₂.mdifferentiable hn) z.2)]
  -- `v` lies in the tangent space of `𝓘(𝕜, E × E')`, while `prodMap` acts on the product of the
  -- tangent spaces of `𝓘(𝕜, E)` and `𝓘(𝕜, E')`; these are defeq but not syntactically equal, so
  -- `ContinuousLinearMap.coe_prodMap'` cannot be rewritten and `rfl` unfolds `prodMap` instead.
  rfl

/-- **The pullback of a product vector field along a product of diffeomorphisms** is the product
of the pulled-back fields. -/
theorem mpullback_prodCongrChartedSpaceProd_prodVectorField (hn : n ≠ 0)
    (X : (x : M') → TangentSpace 𝓘(𝕜, E) x) (Y : (y : N') → TangentSpace 𝓘(𝕜, E') y) :
    VectorField.mpullback 𝓘(𝕜, E × E') 𝓘(𝕜, E × E') (h₁.prodCongrChartedSpaceProd h₂)
        (TauCeti.Manifold.prodVectorField X Y) =
      TauCeti.Manifold.prodVectorField (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) h₁ X)
        (VectorField.mpullback 𝓘(𝕜, E') 𝓘(𝕜, E') h₂ Y) := by
  funext z
  refine ((h₁.prodCongrChartedSpaceProd h₂).isInvertible_mfderiv hn).injective ?_
  -- The two fields take values in the tangent spaces of the defeq models `𝓘(𝕜, E × E')` and
  -- `𝓘(𝕜, E).prod 𝓘(𝕜, E')`, so `rw` cannot rewrite them; `Eq.trans` chains the formulas.
  refine ((h₁.prodCongrChartedSpaceProd h₂).mfderiv_apply_mpullback hn
    (TauCeti.Manifold.prodVectorField X Y) z).trans
    (Eq.trans ?_ (mfderiv_prodCongrChartedSpaceProd_apply h₁ h₂ hn z _).symm)
  refine Prod.ext ?_ ?_
  · simp only [TauCeti.Manifold.prodVectorField_fst]
    exact (h₁.mfderiv_apply_mpullback hn X z.1).symm
  · simp only [TauCeti.Manifold.prodVectorField_snd]
    exact (h₂.mfderiv_apply_mpullback hn Y z.2).symm

end prodCongrChartedSpaceProd

end Diffeomorph
