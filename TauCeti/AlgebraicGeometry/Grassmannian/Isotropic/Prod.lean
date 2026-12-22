/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Basic

/-!
# Products of isotropic Grassmannians

A finite tuple of isotropic subspaces of the same quotient rank is parametrized by the
product of the isotropic Grassmannians over the base. Its projections land in the ambient
Grassmannian, where one can impose incidence conditions on the tuple.

## Main results

* `Module.Grassmannian.isotropicProductLift` and `Module.Grassmannian.isotropicProduct_hom_ext`
  characterize maps into the product, including the empty product.
* `Module.Grassmannian.schemeIsotropicLocus_le_ker_isotropicProductπ` shows that each
  projection factors through the isotropic Grassmannian.
* `Module.Grassmannian.exists_isotropicProductPoint` constructs a point from a tuple of
  isotropic submodules over any test algebra.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct TauCeti.AlgebraicGeometry

namespace Module.Grassmannian

universe u

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (ω : LinearMap.BilinForm R M) (d r : ℕ)

-- Each projection to a Grassmannian imposes its isotropy ideal on the ambient product.
private noncomputable def isotropicProductIdeal :
    (flagGrassmannianProduct R M (fun _ : Fin r ↦ d)).left.IdealSheafData :=
  ⨆ i, (schemeIsotropicLocus d ω).comap (flagGrassmannianProductπ R M (fun _ : Fin r ↦ d) i)

/-- The product over the base of `r` copies of the isotropic Grassmannian of
quotient rank `d`. In a symplectic space of dimension `2 * d` the factors are
Lagrangian Grassmannians. -/
noncomputable def isotropicProduct : Over (Spec (.of R)) :=
  Over.mk ((isotropicProductIdeal ω d r).subschemeι ≫
    (flagGrassmannianProduct R M (fun _ : Fin r ↦ d)).hom)

private noncomputable def isotropicProductι :
    isotropicProduct ω d r ⟶ flagGrassmannianProduct R M (fun _ : Fin r ↦ d) :=
  Over.homMk (isotropicProductIdeal ω d r).subschemeι rfl

private theorem ker_isotropicProductι :
    (isotropicProductι ω d r).left.ker = isotropicProductIdeal ω d r :=
  Scheme.IdealSheafData.ker_subschemeι _

private instance : IsClosedImmersion (isotropicProductι ω d r).left :=
  inferInstanceAs (IsClosedImmersion (isotropicProductIdeal ω d r).subschemeι)

/-- Projection onto a factor followed by the inclusion into the Grassmannian. -/
noncomputable def isotropicProductπ (i : Fin r) :
    (isotropicProduct ω d r).left ⟶ scheme R M d :=
  (isotropicProductι ω d r).left ≫ flagGrassmannianProductπ R M (fun _ ↦ d) i

/-- Each projection of the product factors through the isotropic Grassmannian. -/
theorem schemeIsotropicLocus_le_ker_isotropicProductπ (i : Fin r) :
    schemeIsotropicLocus d ω ≤ (isotropicProductπ ω d r i).ker := by
  rw [isotropicProductπ, Scheme.Hom.ker_comp, Scheme.IdealSheafData.le_map_iff_comap_le,
    ker_isotropicProductι, isotropicProductIdeal]
  exact le_iSup (fun j ↦ (schemeIsotropicLocus d ω).comap
    (flagGrassmannianProductπ R M (fun _ : Fin r ↦ d) j)) i

@[reassoc (attr := simp)]
theorem isotropicProductπ_toSpec (i : Fin r) :
    isotropicProductπ ω d r i ≫ toSpec R M d = (isotropicProduct ω d r).hom := by
  rw [isotropicProductπ, Category.assoc, flagGrassmannianProductπ_toSpec, Over.w]

section Lift

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of R))
  (f : Fin r → (X ⟶ (schemeIsotropicLocus d ω).subscheme))
  (hf : ∀ i, f i ≫ (schemeIsotropicLocus d ω).subschemeι ≫ toSpec R M d = p)

private noncomputable def isotropicAmbientLift :
    Over.mk p ⟶ flagGrassmannianProduct R M (fun _ : Fin r ↦ d) :=
  flagGrassmannianProductLift R M (fun _ ↦ d)
    (fun i ↦ f i ≫ (schemeIsotropicLocus d ω).subschemeι) (fun i ↦ by
      rw [Category.assoc]
      exact hf i)

private theorem isotropicProductIdeal_le_ker :
    isotropicProductIdeal ω d r ≤ (isotropicAmbientLift ω d r p f hf).left.ker := by
  apply iSup_le
  intro i
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp,
    isotropicAmbientLift, flagGrassmannianProductLift_π]
  exact (Scheme.IdealSheafData.ker_subschemeι _).symm.trans_le (Scheme.Hom.le_ker_comp _ _)

/-- A family of morphisms to the isotropic Grassmannian with common structure map
`p` induces a morphism to the product over the base, including when `r = 0`. -/
noncomputable def isotropicProductLift : X ⟶ (isotropicProduct ω d r).left :=
  IsClosedImmersion.lift (isotropicProductι ω d r).left
    (isotropicAmbientLift ω d r p f hf).left
    ((ker_isotropicProductι ω d r).trans_le (isotropicProductIdeal_le_ker ω d r p f hf))

/-- The product lift lies over the common structure map. -/
@[reassoc (attr := simp)]
theorem isotropicProductLift_hom :
    isotropicProductLift ω d r p f hf ≫ (isotropicProduct ω d r).hom = p := by
  rw [← Over.w (isotropicProductι ω d r), isotropicProductLift, IsClosedImmersion.lift_fac_assoc]
  exact Over.w (isotropicAmbientLift ω d r p f hf)

/-- Projecting the lift to the ambient Grassmannian recovers the corresponding component. -/
@[reassoc (attr := simp)]
theorem isotropicProductLift_π (i : Fin r) :
    isotropicProductLift ω d r p f hf ≫ isotropicProductπ ω d r i =
      f i ≫ (schemeIsotropicLocus d ω).subschemeι := by
  rw [isotropicProductπ, isotropicProductLift, IsClosedImmersion.lift_fac_assoc,
    isotropicAmbientLift, flagGrassmannianProductLift_π]

/-- Morphisms to the product over the same base map are determined by their projections
to the ambient Grassmannian. For the empty product the base map alone determines them. -/
theorem isotropicProduct_hom_ext {x y : X ⟶ (isotropicProduct ω d r).left}
    (h : x ≫ (isotropicProduct ω d r).hom = y ≫ (isotropicProduct ω d r).hom)
    (hπ : ∀ i, x ≫ isotropicProductπ ω d r i = y ≫ isotropicProductπ ω d r i) : x = y := by
  let T := Over.mk (x ≫ (isotropicProduct ω d r).hom)
  let a : T ⟶ isotropicProduct ω d r := Over.homMk x rfl
  let b : T ⟶ isotropicProduct ω d r := Over.homMk y h.symm
  apply (cancel_mono (isotropicProductι ω d r).left).mp
  have hab : a ≫ isotropicProductι ω d r = b ≫ isotropicProductι ω d r := by
    apply flagGrassmannianProduct_hom_ext R M (fun _ ↦ d)
    intro i
    simpa only [a, b, Over.comp_left, Over.homMk_left, isotropicProductπ, Category.assoc] using hπ i
  simpa only [a, b, Over.comp_left, Over.homMk_left] using congrArg Over.Hom.left hab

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
