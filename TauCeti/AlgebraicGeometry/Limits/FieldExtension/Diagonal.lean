/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.FieldExtension
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Scheme projections of the tensor diagonals

Over each finite intermediate field, the tensor diagonal is the fibre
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

/-- The first projection from the tensor-diagonal spectrum to the extension. -/
noncomputable abbrev tensorDiagonalSpecFst (E : FiniteSubextension K L) :
    Spec (.of (L ⊗[E.val] L)) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)

/-- The second projection from the tensor-diagonal spectrum to the extension. -/
noncomputable abbrev tensorDiagonalSpecSnd (E : FiniteSubextension K L) :
    Spec (.of (L ⊗[E.val] L)) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)

/-- The tensor-diagonal spectrum is the fibre product over the finite stage. -/
theorem isPullback_tensorDiagonalSpec (E : FiniteSubextension K L) :
    IsPullback (tensorDiagonalSpecFst E) (tensorDiagonalSpecSnd E)
      (Spec.algebraMap E.val L) (Spec.algebraMap E.val L) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct E.val L L)

/-- The diagonal is a section of the first projection. -/
@[simp]
theorem tensorDiagonalSpecCone_π_fst (E : FiniteSubextension K L) :
    Spec.map ((tensorDiagonalCocone K L).ι.app E) ≫ tensorDiagonalSpecFst E = 𝟙 _ := by
  let μ : CommRingCat.of (L ⊗[E.val] L) ⟶ CommRingCat.of L :=
    (tensorDiagonalCocone K L).ι.app E
  -- Type the map explicitly so `Spec.map_comp` matches the tensor square.
  change Spec.map μ ≫ tensorDiagonalSpecFst E = 𝟙 (Spec (.of L))
  unfold tensorDiagonalSpecFst
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  exact congrArg (fun f : L →ₐ[E.val] L ↦ CommRingCat.ofHom f.toRingHom)
    (Algebra.TensorProduct.lmul'_comp_includeLeft (R := E.val) (S := L))

/-- The diagonal is a section of the second projection. -/
@[simp]
theorem tensorDiagonalSpecCone_π_snd (E : FiniteSubextension K L) :
    Spec.map ((tensorDiagonalCocone K L).ι.app E) ≫ tensorDiagonalSpecSnd E = 𝟙 _ := by
  let μ : CommRingCat.of (L ⊗[E.val] L) ⟶ CommRingCat.of L :=
    (tensorDiagonalCocone K L).ι.app E
  -- Type the map explicitly so `Spec.map_comp` matches the tensor square.
  change Spec.map μ ≫ tensorDiagonalSpecSnd E = 𝟙 (Spec (.of L))
  unfold tensorDiagonalSpecSnd
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  exact congrArg (fun f : L →ₐ[E.val] L ↦ CommRingCat.ofHom f.toRingHom)
    (Algebra.TensorProduct.lmul'_comp_includeRight (R := E.val) (S := L))

/-- Transition maps of tensor diagonals preserve the first projection. -/
@[simp]
theorem tensorDiagonalSpec_map_fst {E F : FiniteSubextension K L} (t : op F ⟶ op E) :
    Spec.map ((tensorDiagonalDiagram K L).map t.unop) ≫ tensorDiagonalSpecFst E =
      tensorDiagonalSpecFst F := by
  let m : CommRingCat.of (L ⊗[E.val] L) ⟶ CommRingCat.of (L ⊗[F.val] L) :=
    (tensorDiagonalDiagram K L).map t.unop
  -- Type the transition using the two tensor squares before rewriting.
  change Spec.map m ≫ tensorDiagonalSpecFst E = _
  unfold tensorDiagonalSpecFst
  rw [← Spec.map_comp]
  rfl

/-- Transition maps of tensor diagonals preserve the second projection. -/
@[simp]
theorem tensorDiagonalSpec_map_snd {E F : FiniteSubextension K L} (t : op F ⟶ op E) :
    Spec.map ((tensorDiagonalDiagram K L).map t.unop) ≫ tensorDiagonalSpecSnd E =
      tensorDiagonalSpecSnd F := by
  let m : CommRingCat.of (L ⊗[E.val] L) ⟶ CommRingCat.of (L ⊗[F.val] L) :=
    (tensorDiagonalDiagram K L).map t.unop
  -- Type the transition using the two tensor squares before rewriting.
  change Spec.map m ≫ tensorDiagonalSpecSnd E = _
  unfold tensorDiagonalSpecSnd
  rw [← Spec.map_comp]
  rfl

end AlgebraicGeometry
