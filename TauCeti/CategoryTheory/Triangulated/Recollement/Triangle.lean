/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.CategoryTheory.Adjunction.Full
public import TauCeti.CategoryTheory.Recollement.Basic
public import TauCeti.CategoryTheory.Triangulated.Recollement.Basic
public import TauCeti.CategoryTheory.Triangulated.UnitTriangle
import TauCeti.CategoryTheory.EssentialImage
import TauCeti.CategoryTheory.Minimal
import TauCeti.CategoryTheory.ObjectProperty.Shift
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjunction
import TauCeti.CategoryTheory.Triangulated.Triangle.Iso

/-!
# The distinguished triangles of a recollement

Let `r` be a recollement with functors `i : Z ⥤ D` and `j : D ⥤ U`, where `D` is
pretriangulated. Each object `X` of `D` is in two distinguished triangles

  `jL (j X) ⟶ X ⟶ i (iL X) ⟶ (jL (j X))⟦1⟧` and `i (iR X) ⟶ X ⟶ jR (j X) ⟶ (i (iR X))⟦1⟧`

given by the units and counits of the adjunctions. The first requires the essential image of
`jL` to be stable under the shift by `-1`, the second that of `jR` under the shift by `1`. Both hold
if `j` commutes with shifts. For sheaves these are the triangles
`j_! j^* X ⟶ X ⟶ i_* i^* X` and `i_* i^! X ⟶ X ⟶ j_* j^* X`. Their connecting morphisms
are unique and natural in `X`.

Conversely, if `j i = 0` and each `X` is in a distinguished triangle `jL (j X) ⟶ X ⟶ i z`, then
the kernel of `j` is the essential image of `i`. So the definition of a recollement by the kernel
agrees with the definition of Beilinson, Bernstein and Deligne, which has the two triangles and
takes `i` and `j` to be triangulated functors.

If `i` and `j` are triangulated functors, then so are their adjoints. The instances below assume
that the adjoints commute with shifts by `ℤ`, compatibly with the adjunctions. Mathlib constructs
these structures on the adjoints from those on `i` and `j`, for any additive group of shifts and
not only `ℤ`: see `Adjunction.leftAdjointCommShift` and `Adjunction.rightAdjointCommShift`. They
are compatible with the adjunctions by `Adjunction.commShift_of_rightAdjoint` and
`Adjunction.commShift_of_leftAdjoint`. They are not instances here, so install them locally.

## Main definitions

* `TauCeti.CategoryTheory.Recollement.ofDistTriang`: the recollement given by the axioms of
  Beilinson, Bernstein and Deligne.
* `TauCeti.CategoryTheory.Recollement.leftδ`, `TauCeti.CategoryTheory.Recollement.rightδ`: the
  connecting morphisms of the two triangles, as natural transformations.
* `TauCeti.CategoryTheory.Recollement.leftTriangle`,
  `TauCeti.CategoryTheory.Recollement.rightTriangle`: the two functorial triangles, on the left
  adjoints `jL`, `iL` and on the right adjoints `iR`, `jR`.
* `TauCeti.CategoryTheory.Recollement.leftTriangleIso`,
  `TauCeti.CategoryTheory.Recollement.rightTriangleIso`: canonical natural isomorphisms between the
  functorial triangles of two recollements sharing the same restriction functor `j`, fixing the
  middle vertex.

## Main results

* `TauCeti.CategoryTheory.Recollement.leftTriangle_distinguished`,
  `TauCeti.CategoryTheory.Recollement.rightTriangle_distinguished`.
* `TauCeti.CategoryTheory.Recollement.eq_leftδ_app`,
  `TauCeti.CategoryTheory.Recollement.eq_rightδ_app`: the uniqueness of the connecting morphisms.

## References

* A. A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  1.4.3, pp. 44-45. Errata 17-19 of the 2018 edition (p. 174) correct misprints there, where one
  of `j_*` and `j^*` is printed for the other. The statements here follow the corrected text.
* [H. Krause, *Localization theory for triangulated categories*,
  Section 4.13](https://arxiv.org/abs/0806.1324v2)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite ZeroObject

namespace TauCeti.CategoryTheory.Recollement

variable {Z D U : Type*} [Category* Z] [Category* D] [Category* U]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

section

variable {i : Z ⥤ D} {j : D ⥤ U}

/-- **The axioms of Beilinson, Bernstein and Deligne give a recollement.** Let `iL ⊣ i ⊣ iR` and
`jL ⊣ j ⊣ jR` with `i` and `jR` fully faithful and `j i = 0`. If each object `X` is in a
distinguished triangle `jL (j X) ⟶ X ⟶ i z ⟶ (jL (j X))⟦1⟧`, these functors form a recollement.
The triangles that end in `jR (j X)` are not needed. -/
@[expose, simps]
def ofDistTriang [i.Full] [i.Faithful] {iL iR : D ⥤ Z} {jL jR : U ⥤ D}
    [jR.Full] [jR.Faithful] (adjI : Adjunction.Triple iL i iR) (adjJ : Adjunction.Triple jL j jR)
    (hji : ∀ z, IsZero (j.obj (i.obj z)))
    (h : ∀ X : D, ∃ (z : Z) (f : jL.obj (j.obj X) ⟶ X) (g : X ⟶ i.obj z)
      (δ : i.obj z ⟶ (jL.obj (j.obj X))⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang D) :
    Recollement i j where
  iL := iL
  iR := iR
  jL := jL
  jR := jR
  adjI := adjI
  adjJ := adjJ
  full_i := inferInstance
  faithful_i := inferInstance
  full_jR := inferInstance
  faithful_jR := inferInstance
  kernel_eq := by
    -- The triangle at zero supplies a `z`, so `j (i z)` gives zero morphisms in `U`.
    obtain ⟨z, -⟩ := h 0
    let _ := (hji z).hasZeroMorphisms
    -- As a left adjoint, `jL` preserves those zero morphisms.
    have := adjJ.adj₁.isLeftAdjoint
    exact kernel_eq_essImage_of_distTriang hji h

end

section Triangles

variable {i : Z ⥤ D} {j : D ⥤ U} (r : Recollement i j)

/-- The essential image of `jL` is stable under shifts if `j` commutes with them. -/
instance {A : Type*} [AddGroup A] [HasShift D A] [HasShift U A] [j.CommShift A] :
    r.jL.essImage.IsStableUnderShift A :=
  r.adjJ.adj₁.essImage_leftAdjoint_isStableUnderShift

/-- The essential image of `jR` is stable under shifts if `j` commutes with them. -/
instance {A : Type*} [AddGroup A] [HasShift D A] [HasShift U A] [j.CommShift A] :
    r.jR.essImage.IsStableUnderShift A :=
  r.adjJ.adj₂.essImage_rightAdjoint_isStableUnderShift

section Left

variable [r.jL.essImage.IsStableUnderShiftBy (-1 : ℤ)]

/-- The counit `jL (j X) ⟶ X` and the unit `X ⟶ i (iL X)` are a part of a distinguished
triangle. -/
private theorem exists_leftTriangle (X : D) :
    ∃ δ : i.obj (r.iL.obj X) ⟶ (r.jL.obj (j.obj X))⟦(1 : ℤ)⟧,
      Triangle.mk (r.adjJ.adj₁.counit.app X) (r.adjI.adj₁.unit.app X) δ ∈ distTriang D := by
  have := r.full_i
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle (r.adjJ.adj₁.counit.app X)
  let _ := (r.isZero_j_obj_i_obj (r.iL.obj X)).hasZeroMorphisms
  -- The counit becomes invertible under `j`, so its cone is in the image of `i`.
  have hC : i.essImage C := (r.isZero_j_obj_iff C).1 <|
    r.adjJ.adj₁.isZero_obj_of_distTriang_counit hT
  -- The map to the cone and the unit of the reflection factor through each other.
  obtain ⟨p, hp⟩ := Triangle.yoneda_exact₂ _ hT (r.adjI.adj₁.unit.app X)
    (r.jL_obj_hom_eq_zero _)
  obtain ⟨q, hq⟩ := (r.adjI.adj₁.unit_app_comp_bijective X hC).surjective g
  -- An endomorphism fixing `g` extends to a triangle map fixing the counit, hence is invertible.
  have hg : IsLeftMinimal g := by
    refine IsLeftMinimal.mk fun c hc ↦ ?_
    have w : g ≫ c = 𝟙 X ≫ g := by rw [hc, Category.id_comp]
    obtain ⟨a, ha, ha'⟩ := complete_distinguished_triangle_morphism₁ _ _ hT hT (𝟙 X) c w
    have ea : a = 𝟙 _ := by
      apply (ObjectProperty.isColocal_adj_counit_app r.adjJ.adj₁ X _ ⟨j.obj X, rfl⟩).injective
      simpa using ha.symm
    subst a
    exact isIso₃_of_isIso₁₂ ⟨𝟙 _, 𝟙 X, c, ha, w, ha'⟩ hT hT (by dsimp; infer_instance)
      (by dsimp; infer_instance)
  -- The unit is left minimal by uniqueness of factorization through it.
  have hu : IsLeftMinimal (r.adjI.adj₁.unit.app X) := by
    refine IsLeftMinimal.mk fun a ha ↦ ?_
    have ea : a = 𝟙 _ := by
      apply (r.adjI.adj₁.unit_app_comp_bijective X (i.obj_mem_essImage _)).injective
      simpa using ha
    rw [ea]
    infer_instance
  have : IsIso p := hu.isIso_of_factors hg hp.symm hq
  exact ⟨inv p ≫ h, by
    simpa [hp] using distinguished_mk_of_iso hT (Iso.refl _) (Iso.refl _) (asIso p)⟩

/-- The connecting morphism `i (iL X) ⟶ (jL (j X))⟦1⟧` of the triangle on the left adjoints. -/
noncomputable def leftδ : r.iL ⋙ i ⟶ (j ⋙ r.jL) ⋙ shiftFunctor D (1 : ℤ) :=
  have := r.full_i
  r.adjI.adj₁.unitδ r.exists_leftTriangle

-- The exported `simps!` lemmas for both triangles are definitional equalities, so Lean
-- needs access to the definitions to validate them.
/-- **The functorial triangle on the left adjoints**, `jL (j X) ⟶ X ⟶ i (iL X) ⟶ (jL (j X))⟦1⟧`.
For sheaves this is `j_! j^* X ⟶ X ⟶ i_* i^* X ⟶ (j_! j^* X)⟦1⟧`. -/
@[expose, simps!]
noncomputable def leftTriangle : D ⥤ Triangle D :=
  Triangle.functorMk r.adjJ.adj₁.counit r.adjI.adj₁.unit r.leftδ

/-- The triangle on the left adjoints is distinguished. -/
theorem leftTriangle_distinguished (X : D) : r.leftTriangle.obj X ∈ distTriang D :=
  have := r.full_i
  r.adjI.adj₁.mk_unitδ_app_distinguished r.exists_leftTriangle X

/-- **Uniqueness of the connecting morphism on the left adjoints.** -/
theorem eq_leftδ_app {X : D} {δ : i.obj (r.iL.obj X) ⟶ (r.jL.obj (j.obj X))⟦(1 : ℤ)⟧}
    (hδ : Triangle.mk (r.adjJ.adj₁.counit.app X) (r.adjI.adj₁.unit.app X) δ ∈ distTriang D) :
    δ = r.leftδ.app X :=
  have := r.full_i
  r.adjI.adj₁.eq_unitδ_app r.exists_leftTriangle hδ

end Left

section Right

variable [r.jR.essImage.IsStableUnderShiftBy (1 : ℤ)]

open Pretriangulated.Opposite in
/-- The counit `i (iR X) ⟶ X` and the unit `X ⟶ jR (j X)` are a part of a distinguished
triangle. -/
private theorem exists_rightTriangle (X : D) :
    ∃ δ : r.jR.obj (j.obj X) ⟶ (i.obj (r.iR.obj X))⟦(1 : ℤ)⟧,
      Triangle.mk (r.adjI.adj₂.counit.app X) (r.adjJ.adj₂.unit.app X) δ ∈ distTriang D := by
  -- In `Dᵒᵖ` this is the triangle on the left adjoints of `r.op`. Read in `D`, its first two
  -- morphisms are the unit and the counit in the reverse order. The opposite shift by
  -- `-1` acts by `-(-1) = 1` on the underlying objects, as in Mathlib's shift on opposites.
  have : r.op.jL.essImage.IsStableUnderShiftBy (-1 : ℤ) := by
    rw [op_jL, Functor.essImage_op]
    exact ⟨fun _ hY ↦ r.jR.essImage.le_shift (1 : ℤ) _ hY⟩
  obtain ⟨δ, hδ⟩ := r.op.exists_leftTriangle (op X)
  exact ⟨_, unop_distinguished _ hδ⟩

/-- The connecting morphism `jR (j X) ⟶ (i (iR X))⟦1⟧` of the triangle on the right adjoints. -/
noncomputable def rightδ : j ⋙ r.jR ⟶ (r.iR ⋙ i) ⋙ shiftFunctor D (1 : ℤ) :=
  r.adjJ.adj₂.unitδ r.exists_rightTriangle

/-- **The functorial triangle on the right adjoints**,
`i (iR X) ⟶ X ⟶ jR (j X) ⟶ (i (iR X))⟦1⟧`. For sheaves this is
`i_* i^! X ⟶ X ⟶ j_* j^* X ⟶ (i_* i^! X)⟦1⟧`. -/
@[expose, simps!]
noncomputable def rightTriangle : D ⥤ Triangle D :=
  Triangle.functorMk r.adjI.adj₂.counit r.adjJ.adj₂.unit r.rightδ

/-- The triangle on the right adjoints is distinguished. -/
theorem rightTriangle_distinguished (X : D) : r.rightTriangle.obj X ∈ distTriang D :=
  r.adjJ.adj₂.mk_unitδ_app_distinguished r.exists_rightTriangle X

/-- **Uniqueness of the connecting morphism on the right adjoints.** -/
theorem eq_rightδ_app {X : D} {δ : r.jR.obj (j.obj X) ⟶ (i.obj (r.iR.obj X))⟦(1 : ℤ)⟧}
    (hδ : Triangle.mk (r.adjI.adj₂.counit.app X) (r.adjJ.adj₂.unit.app X) δ ∈ distTriang D) :
    δ = r.rightδ.app X :=
  r.adjJ.adj₂.eq_unitδ_app r.exists_rightTriangle hδ

end Right

end Triangles

section Comparison

variable {Z₁ Z₂ : Type*} [Category* Z₁] [Category* Z₂]
  {i₁ : Z₁ ⥤ D} {i₂ : Z₂ ⥤ D} {j : D ⥤ U}
  (r₁ : Recollement i₁ j) (r₂ : Recollement i₂ j)

section LeftComparison

variable [r₁.jL.essImage.IsStableUnderShiftBy (-1 : ℤ)]
  [r₂.jL.essImage.IsStableUnderShiftBy (-1 : ℤ)]

/-- **Comparison of left triangles of recollements**: two recollements sharing the same restriction
functor `j` have canonically isomorphic functorial left triangles, fixing the middle object. -/
noncomputable def leftTriangleIso : r₁.leftTriangle ≅ r₂.leftTriangle := by
  have := r₁.full_i
  let eL : r₁.jL ≅ r₂.jL := r₁.adjJ.adj₁.leftAdjointUniq r₂.adjJ.adj₁
  let eR : r₁.iL ⋙ i₁ ≅ r₂.iL ⋙ i₂ := r₁.reflectionIso r₂
  refine NatIso.ofComponents (fun X ↦
    Triangle.isoMk _ _ (eL.app (j.obj X)) (Iso.refl X) (eR.app X)
      (by
        simp only [leftTriangle_obj_mor₁, Iso.refl_hom, Iso.app_hom, eL]
        exact (Category.comp_id (r₁.adjJ.adj₁.counit.app X)).trans
          (Adjunction.leftAdjointUniq_hom_app_counit r₁.adjJ.adj₁ r₂.adjJ.adj₁ X).symm)
      (by
        simp only [leftTriangle_obj_mor₂, Iso.refl_hom, Iso.app_hom, eR]
        exact (r₁.unit_app_comp_reflectionIso_hom_app r₂ X).trans
          (Category.id_comp (r₂.adjI.adj₁.unit.app X)).symm)
      (by
        have h₂ : Triangle.mk (r₂.adjJ.adj₁.counit.app X) (r₁.adjI.adj₁.unit.app X)
            (eR.hom.app X ≫ r₂.leftδ.app X) ∈ distTriang D := by
          simpa [eR] using distinguished_mk_of_iso
            (T := Triangle.mk (r₂.adjJ.adj₁.counit.app X) (r₂.adjI.adj₁.unit.app X)
              (r₂.leftδ.app X))
            (r₂.leftTriangle_distinguished X) (Iso.refl _) (Iso.refl X) (eR.app X).symm
        have hcomm := r₁.adjI.adj₁.mor₃_comm_of_distinguished_unit
          (a := eL.hom.app (j.obj X)) (f := 𝟙 X) (by simp [eL])
          (r₁.leftTriangle_distinguished X) h₂
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at hcomm
        exact hcomm.symm)) fun {X Y} f ↦ by
    ext
    · simp only [Triangle.isoMk, Triangle.homMk, Iso.app_hom]; exact eL.hom.naturality (j.map f)
    · simp only [Triangle.isoMk, Triangle.homMk, Iso.refl_hom]
      exact (Category.comp_id f).trans (Category.id_comp f).symm
    · simp only [Triangle.isoMk, Triangle.homMk, Iso.app_hom]; exact eR.hom.naturality f

@[simp]
lemma leftTriangleIso_hom_app_hom₁ (X : D) : ((r₁.leftTriangleIso r₂).hom.app X).hom₁ =
    (r₁.adjJ.adj₁.leftAdjointUniq r₂.adjJ.adj₁).hom.app (j.obj X) := by rfl

@[simp]
lemma leftTriangleIso_hom_app_hom₂ (X : D) : ((r₁.leftTriangleIso r₂).hom.app X).hom₂ = 𝟙 X := by
  rfl

@[simp]
lemma leftTriangleIso_hom_app_hom₃ (X : D) :
    ((r₁.leftTriangleIso r₂).hom.app X).hom₃ = (r₁.reflectionIso r₂).hom.app X := by rfl

@[simp]
lemma leftTriangleIso_inv_app_hom₁ (X : D) : ((r₁.leftTriangleIso r₂).inv.app X).hom₁ =
    (r₁.adjJ.adj₁.leftAdjointUniq r₂.adjJ.adj₁).inv.app (j.obj X) := by rfl

@[simp]
lemma leftTriangleIso_inv_app_hom₂ (X : D) : ((r₁.leftTriangleIso r₂).inv.app X).hom₂ = 𝟙 X := by
  rfl

@[simp]
lemma leftTriangleIso_inv_app_hom₃ (X : D) :
    ((r₁.leftTriangleIso r₂).inv.app X).hom₃ = (r₁.reflectionIso r₂).inv.app X := by rfl

end LeftComparison

section RightComparison

variable [r₁.jR.essImage.IsStableUnderShiftBy (1 : ℤ)]
  [r₂.jR.essImage.IsStableUnderShiftBy (1 : ℤ)]

/-- **Comparison of right triangles of recollements**: two recollements sharing the same restriction
functor `j` have canonically isomorphic functorial right triangles, fixing the middle object. -/
noncomputable def rightTriangleIso : r₁.rightTriangle ≅ r₂.rightTriangle := by
  let eL : r₁.iR ⋙ i₁ ≅ r₂.iR ⋙ i₂ := r₁.coreflectionIso r₂
  let eR : r₁.jR ≅ r₂.jR := r₁.adjJ.adj₂.rightAdjointUniq r₂.adjJ.adj₂
  refine NatIso.ofComponents (fun X ↦
    Triangle.isoMk _ _ (eL.app X) (Iso.refl X) (eR.app (j.obj X))
      (by
        simp only [rightTriangle_obj_mor₁, Iso.refl_hom, Iso.app_hom, eL]
        exact (Category.comp_id (r₁.adjI.adj₂.counit.app X)).trans
          (r₁.coreflectionIso_hom_app_comp_counit_app r₂ X).symm)
      (by
        simp only [rightTriangle_obj_mor₂, Iso.refl_hom, Iso.app_hom, eR]
        exact (Adjunction.unit_rightAdjointUniq_hom_app r₁.adjJ.adj₂ r₂.adjJ.adj₂ X).trans
          (Category.id_comp (r₂.adjJ.adj₂.unit.app X)).symm)
      (by
        have h₂ : Triangle.mk (r₂.adjI.adj₂.counit.app X) (r₁.adjJ.adj₂.unit.app X)
            (eR.hom.app (j.obj X) ≫ r₂.rightδ.app X) ∈ distTriang D := by
          have hu : r₂.adjJ.adj₂.unit.app X ≫ eR.inv.app (j.obj X) = r₁.adjJ.adj₂.unit.app X := by
            rw [← Iso.app_inv, Iso.comp_inv_eq]
            exact (Adjunction.unit_rightAdjointUniq_hom_app r₁.adjJ.adj₂ r₂.adjJ.adj₂ X).symm
          simpa [hu] using distinguished_mk_of_iso
            (T := Triangle.mk (r₂.adjI.adj₂.counit.app X) (r₂.adjJ.adj₂.unit.app X)
              (r₂.rightδ.app X))
            (r₂.rightTriangle_distinguished X) (Iso.refl _) (Iso.refl X) (eR.app (j.obj X)).symm
        have hcomm := r₁.adjJ.adj₂.mor₃_comm_of_distinguished_unit
          (a := eL.hom.app X) (f := 𝟙 X) (by simp [eL]) (r₁.rightTriangle_distinguished X) h₂
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at hcomm
        exact hcomm.symm)) fun {X Y} f ↦ by
    ext
    · simp only [Triangle.isoMk, Triangle.homMk, Iso.app_hom]; exact eL.hom.naturality f
    · simp only [Triangle.isoMk, Triangle.homMk, Iso.refl_hom]
      exact (Category.comp_id f).trans (Category.id_comp f).symm
    · simp only [Triangle.isoMk, Triangle.homMk, Iso.app_hom]; exact eR.hom.naturality (j.map f)

@[simp]
lemma rightTriangleIso_hom_app_hom₁ (X : D) :
    ((r₁.rightTriangleIso r₂).hom.app X).hom₁ = (r₁.coreflectionIso r₂).hom.app X := by rfl

@[simp]
lemma rightTriangleIso_hom_app_hom₂ (X : D) : ((r₁.rightTriangleIso r₂).hom.app X).hom₂ = 𝟙 X := by
  rfl

@[simp]
lemma rightTriangleIso_hom_app_hom₃ (X : D) : ((r₁.rightTriangleIso r₂).hom.app X).hom₃ =
    (r₁.adjJ.adj₂.rightAdjointUniq r₂.adjJ.adj₂).hom.app (j.obj X) := by rfl

@[simp]
lemma rightTriangleIso_inv_app_hom₁ (X : D) :
    ((r₁.rightTriangleIso r₂).inv.app X).hom₁ = (r₁.coreflectionIso r₂).inv.app X := by rfl

@[simp]
lemma rightTriangleIso_inv_app_hom₂ (X : D) : ((r₁.rightTriangleIso r₂).inv.app X).hom₂ = 𝟙 X := by
  rfl

@[simp]
lemma rightTriangleIso_inv_app_hom₃ (X : D) : ((r₁.rightTriangleIso r₂).inv.app X).hom₃ =
    (r₁.adjJ.adj₂.rightAdjointUniq r₂.adjJ.adj₂).inv.app (j.obj X) := by rfl

end RightComparison

end Comparison

/-! ### The adjoints are triangulated functors -/

section Adjoints

variable [HasShift Z ℤ] [HasShift U ℤ] {i : Z ⥤ D} {j : D ⥤ U} (r : Recollement i j)

section CommShift

variable [i.CommShift ℤ]
variable [HasZeroObject Z] [Preadditive Z] [∀ n : ℤ, (shiftFunctor Z n).Additive]
  [Pretriangulated Z] [i.IsTriangulated]

instance [r.iL.CommShift ℤ] [r.adjI.adj₁.CommShift ℤ] : r.iL.IsTriangulated :=
  r.adjI.adj₁.isTriangulated_leftAdjoint

instance [r.iR.CommShift ℤ] [r.adjI.adj₂.CommShift ℤ] : r.iR.IsTriangulated :=
  r.adjI.adj₂.isTriangulated_rightAdjoint

end CommShift

variable [j.CommShift ℤ]
variable [HasZeroObject U] [Preadditive U] [∀ n : ℤ, (shiftFunctor U n).Additive]
  [Pretriangulated U] [j.IsTriangulated]

instance [r.jL.CommShift ℤ] [r.adjJ.adj₁.CommShift ℤ] : r.jL.IsTriangulated :=
  r.adjJ.adj₁.isTriangulated_leftAdjoint

instance [r.jR.CommShift ℤ] [r.adjJ.adj₂.CommShift ℤ] : r.jR.IsTriangulated :=
  r.adjJ.adj₂.isTriangulated_rightAdjoint

end Adjoints

end TauCeti.CategoryTheory.Recollement
