/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Dimension
import TauCeti.Analysis.CStarAlgebra.Category.Idempotent
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Intrinsic dimension under unitary tensor functors

A faithful complex-linear dagger functor with unitary tensor constraints preserves the
norms of both maps of a conjugate solution. Fullness lets us lift solutions back when
both objects are in the image. For a dualizable object this suffices to recover *every*
norm product, since any right dual of its image is unitarily isomorphic to the image
of its right dual.

Consequently fully faithful unitary tensor functors preserve intrinsic dimension on
dualizable objects. For equivalences this holds on all objects, including those for
which the set of norm products is empty.

See Longo and Roberts, *A theory of dimension*, §3, for intrinsic dimension.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.Functor

open LaxMonoidal OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [CategoryTheory.Linear ℂ C] [DaggerCategory C] [DaggerPreadditive C]
  [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] [MonoidalCategory C]
  [Preadditive D] [CategoryTheory.Linear ℂ D] [DaggerCategory D] [DaggerPreadditive D]
  [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  [F.IsUnitaryMonoidal] [F.Faithful]

/-- Each norm product of a conjugate solution is realized in the target of a faithful
unitary tensor functor. -/
theorem pairingNormProducts_subset_obj (X : C) :
    pairingNormProducts X ⊆ pairingNormProducts (F.obj X) := by
  let := Monoidal.ofLaxMonoidal F
  rintro d hd
  obtain ⟨Y, P, rfl⟩ := mem_pairingNormProducts_iff.mp hd
  refine mem_pairingNormProducts_iff.mpr ⟨_, F.mapExactPairing X Y, ?_⟩
  have hδ : IsUnitary (δ F X Y) := by simpa using (isUnitary_μ F X Y).dagger
  have hη : IsUnitary (η F) := by simpa using (isUnitary_ε F).dagger
  rw [mapExactPairing_coevaluation, mapExactPairing_evaluation]
  simp only [(isUnitary_ε F).norm_comp_left, hδ.norm_comp_right,
    (isUnitary_μ F Y X).norm_comp_left, hη.norm_comp_right, norm_map]

variable [F.Full] [DaggerMonoidalCategory D]

private theorem pairingNormProducts_obj_eq_of_exists_iso (X : C)
    (h : ∀ Z : D, ExactPairing (F.obj X) Z → ∃ Y : C, Nonempty (F.obj Y ≅ Z)) :
    pairingNormProducts (F.obj X) = pairingNormProducts X := by
  let := Monoidal.ofLaxMonoidal F
  refine Set.Subset.antisymm ?_ (F.pairingNormProducts_subset_obj X)
  intro d hd
  obtain ⟨Z, P, rfl⟩ := mem_pairingNormProducts_iff.mp hd
  obtain ⟨Y, ⟨e⟩⟩ := h Z P
  obtain ⟨u, hu⟩ := e.exists_isUnitary
  rw [← P.norm_coevaluation_mul_norm_evaluation_exactPairingCongrRight hu.toIso (by simpa)]
  let Q : ExactPairing (F.obj X) (F.obj Y) := exactPairingCongrRight hu.toIso
  refine mem_pairingNormProducts_iff.mpr ⟨Y, ExactPairing.ofFullyFaithful F X Y, ?_⟩
  have hδ : IsUnitary (δ F Y X) := by simpa using (isUnitary_μ F Y X).dagger
  have hη : IsUnitary (η F) := by simpa using (isUnitary_ε F).dagger
  -- Mathlib defines both maps of the lifted pairing by preimage.
  change _ = ‖F.preimage (η F ≫ η_ (F.obj X) (F.obj Y) ≫ μ F X Y)‖ *
    ‖F.preimage (δ F Y X ≫ ε_ (F.obj X) (F.obj Y) ≫ ε F)‖
  simp only [norm_preimage, hη.norm_comp_left, (isUnitary_μ F X Y).norm_comp_right,
    hδ.norm_comp_left, (isUnitary_ε F).norm_comp_right]

/-- A fully faithful unitary tensor functor preserves the set of norm products of
conjugate solutions for any object with a right dual. -/
@[simp] theorem pairingNormProducts_obj_of_hasRightDual (X : C) [HasRightDual X] :
    pairingNormProducts (F.obj X) = pairingNormProducts X := by
  let := Monoidal.ofLaxMonoidal F
  exact F.pairingNormProducts_obj_eq_of_exists_iso X fun _ P ↦
    ⟨Xᘁ, ⟨rightDualIso (F.mapExactPairing X Xᘁ) P⟩⟩

/-- A fully faithful unitary tensor functor preserves intrinsic dimension on objects
with a right dual. -/
@[simp] theorem intrinsicDimension_obj_of_hasRightDual (X : C) [HasRightDual X] :
    intrinsicDimension (F.obj X) = intrinsicDimension X := by
  rw [intrinsicDimension_def, intrinsicDimension_def, F.pairingNormProducts_obj_of_hasRightDual]

/-- A unitary tensor equivalence preserves the set of norm products, even when empty. -/
@[simp] theorem pairingNormProducts_obj [F.EssSurj] (X : C) :
    pairingNormProducts (F.obj X) = pairingNormProducts X :=
  F.pairingNormProducts_obj_eq_of_exists_iso X fun Z _ ↦
    ⟨F.objPreimage Z, ⟨F.objObjPreimageIso Z⟩⟩

/-- Intrinsic dimension is invariant under unitary tensor equivalences. -/
@[simp] theorem intrinsicDimension_obj [F.EssSurj] (X : C) :
    intrinsicDimension (F.obj X) = intrinsicDimension X := by
  simp only [intrinsicDimension_def, F.pairingNormProducts_obj]

end CategoryTheory.Functor
