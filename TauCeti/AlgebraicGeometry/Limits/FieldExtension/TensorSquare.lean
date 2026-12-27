/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Basic

/-!
# Scheme projections of the tensor squares

Over each finite intermediate field, the tensor square spectrum is the fibre
product of the spectrum of the extension with itself. Its projections
are compatible with enlarging the intermediate field and both restrict
to the identity on the diagonal.
-/

public section

open CategoryTheory Limits Opposite TensorProduct
open TauCeti.IntermediateField

namespace AlgebraicGeometry

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- The first projection from the tensor-square spectrum to the extension. -/
noncomputable abbrev tensorSquareSpecFst (E : FiniteSubextension K L) :
    Spec (.of (L ⊗[E.val] L)) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)

/-- The second projection from the tensor-square spectrum to the extension. -/
noncomputable abbrev tensorSquareSpecSnd (E : FiniteSubextension K L) :
    Spec (.of (L ⊗[E.val] L)) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)

/-- The tensor-square spectrum is the fibre product over the finite stage. -/
theorem isPullback_tensorSquareSpecFst_tensorSquareSpecSnd (E : FiniteSubextension K L) :
    IsPullback (tensorSquareSpecFst E) (tensorSquareSpecSnd E)
      (Spec.algebraMap E.val L) (Spec.algebraMap E.val L) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct E.val L L)

/-- The multiplication spectrum is a section of the first projection. -/
@[simp, reassoc (attr := simp)]
theorem lmul_comp_tensorSquareSpecFst (E : FiniteSubextension K L) :
    Spec.map (CommRingCat.ofHom ↑(Algebra.TensorProduct.lmul' E.val (S := L))) ≫
      tensorSquareSpecFst E = 𝟙 _ := by
  simpa only [diagonal_SpecMap E.val L, Category.assoc, pullbackSpecIso_inv_fst,
    AlgHom.toRingHom_eq_coe, tensorSquareSpecFst] using
    pullback.diagonal_fst (Spec.map (CommRingCat.ofHom (algebraMap E.val L)))

/-- The multiplication spectrum is a section of the second projection. -/
@[simp, reassoc (attr := simp)]
theorem lmul_comp_tensorSquareSpecSnd (E : FiniteSubextension K L) :
    Spec.map (CommRingCat.ofHom ↑(Algebra.TensorProduct.lmul' E.val (S := L))) ≫
      tensorSquareSpecSnd E = 𝟙 _ := by
  simpa only [diagonal_SpecMap E.val L, Category.assoc, pullbackSpecIso_inv_snd,
    AlgHom.toRingHom_eq_coe, tensorSquareSpecSnd] using
    pullback.diagonal_snd (Spec.map (CommRingCat.ofHom (algebraMap E.val L)))

/-- The diagonal is a section of the first projection. -/
@[simp↓, reassoc (attr := simp↓)]
theorem tensorDiagonalSpecCone_π_fst (E : FiniteSubextension K L) :
    (tensorDiagonalSpecCone K L).π.app (op E) ≫ tensorSquareSpecFst E = 𝟙 _ := by
  simpa only [Functor.const_obj_obj, tensorDiagonalSpecCone_pt, tensorDiagonalSpecCone_π_app,
    AlgHom.toRingHom_eq_coe]
    using! lmul_comp_tensorSquareSpecFst E

/-- The diagonal is a section of the second projection. -/
@[simp↓, reassoc (attr := simp↓)]
theorem tensorDiagonalSpecCone_π_snd (E : FiniteSubextension K L) :
    (tensorDiagonalSpecCone K L).π.app (op E) ≫ tensorSquareSpecSnd E = 𝟙 _ := by
  simpa only [Functor.const_obj_obj, tensorDiagonalSpecCone_pt, tensorDiagonalSpecCone_π_app,
    AlgHom.toRingHom_eq_coe]
    using! lmul_comp_tensorSquareSpecSnd E

private theorem tensorSquareSpecDiagram_map_comp {E F : FiniteSubextension K L} (t : op F ⟶ op E)
    (e : L →+* L ⊗[E.val] L) (f : L →+* L ⊗[F.val] L) (a b : L → L)
    (he : ∀ x, e x = a x ⊗ₜ[E.val] b x) (hf : ∀ x, f x = a x ⊗ₜ[F.val] b x) :
    (tensorSquareSpecDiagram K L).map t ≫ Spec.map (CommRingCat.ofHom e) =
      Spec.map (CommRingCat.ofHom f) := by
  let m : Spec (.of (L ⊗[F.val] L)) ⟶ Spec (.of (L ⊗[E.val] L)) :=
    (tensorSquareSpecDiagram K L).map t
  -- Identify the diagram morphism with the map between the explicit tensor spectra.
  change m ≫ Spec.map (CommRingCat.ofHom e) = Spec.map (CommRingCat.ofHom f)
  have hm : m = Spec.map (eqToHom (tensorSquareDiagram_obj K L E).symm ≫
      (tensorSquareDiagram K L).map t.unop ≫ eqToHom (tensorSquareDiagram_obj K L F)) :=
    tensorSquareSpecDiagram_map K L t
  rw [hm, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, he x, hf x] using
    tensorSquareDiagram_map_tmul K L t.unop (a x) (b x)

/-- Transition maps of tensor squares preserve the first projection. -/
@[simp↓, reassoc (attr := simp↓)]
theorem tensorSquareSpecDiagram_map_fst {E F : FiniteSubextension K L} (t : op F ⟶ op E) :
    (tensorSquareSpecDiagram K L).map t ≫ tensorSquareSpecFst E =
      tensorSquareSpecFst F :=
  tensorSquareSpecDiagram_map_comp t _ _ id (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Transition maps of tensor squares preserve the second projection. -/
@[simp↓, reassoc (attr := simp↓)]
theorem tensorSquareSpecDiagram_map_snd {E F : FiniteSubextension K L} (t : op F ⟶ op E) :
    (tensorSquareSpecDiagram K L).map t ≫ tensorSquareSpecSnd E =
      tensorSquareSpecSnd F :=
  tensorSquareSpecDiagram_map_comp t _ _ (fun _ ↦ 1) id (fun _ ↦ rfl) (fun _ ↦ rfl)

end AlgebraicGeometry
