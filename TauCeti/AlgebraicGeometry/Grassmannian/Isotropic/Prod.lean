/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Products of isotropic Grassmannians

A finite tuple of isotropic subspaces of the same quotient rank is parametrized by the
product of the isotropic Grassmannians over the base. Its projections land in the ambient
Grassmannian, where one can impose incidence conditions on the tuple.

## Main results

* `Module.Grassmannian.isotropicProductLift` and `Module.Grassmannian.isotropicProduct_hom_ext`
  characterize maps into the product, including the empty product.
* `Module.Grassmannian.exists_isotropicProductPoint` constructs a point from a tuple of
  isotropic submodules over any test algebra.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

universe u

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (ω : LinearMap.BilinForm R M) (d r : ℕ)

private noncomputable def isotropicFactors (_ : Fin r) : Over (Spec (.of R)) :=
  Over.mk ((schemeIsotropicLocus d ω).subschemeι ≫ toSpec R M d)

/-- The product over the base of `r` copies of the isotropic Grassmannian of
quotient rank `d`. In a symplectic space of dimension `2 * d` the factors are
Lagrangian Grassmannians. -/
noncomputable def isotropicProduct : Over (Spec (.of R)) :=
  ∏ᶜ (isotropicFactors ω d r)

/-- Identify the product with the finite power in the over category, so that results on
the structure morphism of a finite power apply to the isotropic product. -/
theorem isotropicProduct_eq :
    isotropicProduct ω d r =
      ∏ᶜ fun _ : Fin r ↦ Over.mk ((schemeIsotropicLocus d ω).subschemeι ≫ toSpec R M d) := by
  -- The product is defined using this constant family in the over category.
  rfl

-- Give the categorical projection its source and target as schemes so that
-- reassociation does not depend on unfolding the product or its constant factors.
private noncomputable def isotropicFactorπ (i : Fin r) :
    (isotropicProduct ω d r).left ⟶ (schemeIsotropicLocus d ω).subscheme :=
  (Pi.π (isotropicFactors ω d r) i).left

/-- Projection onto a factor followed by the inclusion into the Grassmannian. -/
noncomputable def isotropicProductπ (i : Fin r) :
    (isotropicProduct ω d r).left ⟶ scheme R M d :=
  isotropicFactorπ ω d r i ≫ (schemeIsotropicLocus d ω).subschemeι

@[reassoc (attr := simp)]
theorem isotropicProductπ_toSpec (i : Fin r) :
    isotropicProductπ ω d r i ≫ toSpec R M d = (isotropicProduct ω d r).hom := by
  rw [isotropicProductπ, Category.assoc]
  simpa only [isotropicProduct, isotropicFactorπ, isotropicFactors, Over.mk_hom] using
    Over.w (Pi.π (isotropicFactors ω d r) i)

section Lift

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of R))
  (f : Fin r → (X ⟶ (schemeIsotropicLocus d ω).subscheme))
  (hf : ∀ i, f i ≫ (schemeIsotropicLocus d ω).subschemeι ≫ toSpec R M d = p)

/-- A family of morphisms to the isotropic Grassmannian with common structure map
`p` induces a morphism to the product over the base, including when `r = 0`. -/
noncomputable def isotropicProductLift : X ⟶ (isotropicProduct ω d r).left :=
  (Pi.lift (fun i ↦ Over.homMk (U := Over.mk p)
    (V := isotropicFactors ω d r i) (f i) (hf i))).left

/-- The product lift lies over the common structure map. -/
@[reassoc (attr := simp)]
theorem isotropicProductLift_hom :
    isotropicProductLift ω d r p f hf ≫ (isotropicProduct ω d r).hom = p := by
  let g : ∀ i, Over.mk p ⟶ isotropicFactors ω d r i := fun i ↦ Over.homMk (f i) (hf i)
  simpa only [isotropicProductLift, isotropicProduct, g, Over.mk_hom] using Over.w (Pi.lift g)

/-- Projecting the lift to the ambient Grassmannian recovers the corresponding component. -/
@[reassoc (attr := simp)]
theorem isotropicProductLift_π (i : Fin r) :
    isotropicProductLift ω d r p f hf ≫ isotropicProductπ ω d r i =
      f i ≫ (schemeIsotropicLocus d ω).subschemeι := by
  let g : ∀ i, Over.mk p ⟶ isotropicFactors ω d r i := fun i ↦ Over.homMk (f i) (hf i)
  have he : isotropicProductLift ω d r p f hf ≫ isotropicFactorπ ω d r i = f i := by
    -- The product lift and factor projection are the underlying maps of the limit
    -- morphisms in the over category. Keep the family g bundled for the composition.
    change (Pi.lift g).left ≫ (Pi.π (isotropicFactors ω d r) i).left = f i
    rw [← Over.comp_left, Pi.lift_comp_π]
    dsimp only [g, isotropicFactors, Over.homMk_left]
  rw [isotropicProductπ, ← Category.assoc, he]

/-- Morphisms to the product over the same base map are determined by their projections
to the ambient Grassmannian. For the empty product the base map alone determines them. -/
theorem isotropicProduct_hom_ext {x y : X ⟶ (isotropicProduct ω d r).left}
    (h : x ≫ (isotropicProduct ω d r).hom = y ≫ (isotropicProduct ω d r).hom)
    (hπ : ∀ i, x ≫ isotropicProductπ ω d r i = y ≫ isotropicProductπ ω d r i) : x = y := by
  let T := Over.mk (x ≫ (isotropicProduct ω d r).hom)
  let a : T ⟶ isotropicProduct ω d r := Over.homMk x
  let b : T ⟶ isotropicProduct ω d r := Over.homMk y h.symm
  have hab : a = b := by
    apply Pi.hom_ext
    intro i
    apply Over.OverMorphism.ext
    apply (cancel_mono (schemeIsotropicLocus d ω).subschemeι).mp
    -- Composition in Over is componentwise. The maps a and b have underlying maps
    -- x and y, and the factor projection is the underlying categorical projection.
    change (x ≫ isotropicFactorπ ω d r i) ≫ (schemeIsotropicLocus d ω).subschemeι =
      (y ≫ isotropicFactorπ ω d r i) ≫ (schemeIsotropicLocus d ω).subschemeι
    simpa only [Category.assoc, isotropicProductπ] using hπ i
  simpa only [a, b, Over.homMk_left] using congrArg Over.Hom.left hab

end Lift

/-- Every tuple of isotropic subspaces of quotient rank `d` over a test
algebra gives a point of the product with the prescribed projections. -/
theorem exists_isotropicProductPoint {A : Type u} [CommRing A] [Algebra R A]
    (P : Fin r → G(d, A ⊗[R] M; A))
    (hP : ∀ i, (P i).toSubmodule ≤ (ω.baseChange A).orthogonal (P i).toSubmodule) :
    ∃ x : Spec (.of A) ⟶ (isotropicProduct ω d r).left,
      x ≫ (isotropicProduct ω d r).hom = Spec.map (CommRingCat.ofHom (algebraMap R A)) ∧
      ∀ i, x ≫ isotropicProductπ ω d r i = toSchemeHom (P i) := by
  let Q := fun i ↦ schemeIsotropicLocusHomEquiv d ω A ⟨P i, hP i⟩
  let p := Spec.map (CommRingCat.ofHom (algebraMap R A))
  refine ⟨isotropicProductLift ω d r p (fun i ↦ (Q i).val) (fun i ↦ (Q i).property),
    isotropicProductLift_hom _ _ _ _ _ _, fun i ↦ ?_⟩
  rw [isotropicProductLift_π]
  exact schemeIsotropicLocusHomEquiv_apply_comp_subschemeι ω ⟨P i, hP i⟩

end Module.Grassmannian
