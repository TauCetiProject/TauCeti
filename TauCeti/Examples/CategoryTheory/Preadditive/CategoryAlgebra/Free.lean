/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.CategoryAlgebra.Free
public import TauCeti.CategoryTheory.Preadditive.ModCat.CategoryAlgebra
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Matrix
public import TauCeti.RepresentationTheory.Quiver.Kronecker.UpperTriangular.Basic

/-!
# Tests: the category algebra of the `k`-linear quiver `0 → 1`

Let `k` be a commutative ring. The `k`-linear quiver `0 → 1` is the linearization
`CategoryTheory.Free k (Fin 2)` of the poset `0 < 1`, with morphism modules
`Hom(0, 0) = Hom(1, 1) = Hom(0, 1) = k` and `Hom(1, 0) = 0`. Its category algebra
(`TauCeti.CategoryAlgebra`) is the algebra `T₂(k)` of upper triangular `2 × 2` matrices, by
composing `TauCeti.categoryAlgebraFreeAlgEquiv` (the category algebra of the linearization of a
finite poset is its incidence algebra) with `IncidenceAlgebra.upperTriangularAlgEquiv` (the
incidence algebra of a finite linear order is the upper triangular matrix algebra). This file
checks that:

* the identification sends the identities of `0` and `1` and the arrow `0 → 1` to the matrix
  units `E₀₀`, `E₁₁` and `E₀₁`;
* under `TauCeti.Quiver.Kronecker.upperTriangularAlgEquiv`, the category algebra is the path
  algebra of the `A₂` quiver `src → tgt`, with `0 ↦ tgt` and `1 ↦ src`, so the arrow `0 → 1` goes
  to the arrow `src → tgt` read backwards: it is the path algebra of the opposite quiver;
* hence, by Mitchell's theorem (`TauCeti.CategoryAlgebra.moduleCatEquivModCat`), left
  `T₂(k)`-modules are the modules over `Free k (Fin 2)`.
-/

public section

open CategoryTheory

namespace TauCeti.CategoryAlgebraFreeChecks

universe w u

variable (k : Type u) [CommRing k]

/-- The algebra `T₂(k)` of upper triangular `2 × 2` matrices. -/
local notation "T₂" => Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)

/-- The identification of the category algebra of `Free k (Fin 2)` with `T₂(k)`. -/
noncomputable abbrev upperTriangular : CategoryAlgebra (Free k (Fin 2)) ≃ₐ[k] T₂ :=
  (categoryAlgebraFreeAlgEquiv k (Fin 2)).trans
    (IncidenceAlgebra.upperTriangularAlgEquiv k k (Fin 2))

/-- The identification sends the matrix unit of the morphism `a ⟶ b` of `Fin 2`, for `a ≤ b`, to
the matrix unit `E_{ab}`. -/
theorem upperTriangular_single {a b : Fin 2} (h : a ≤ b) :
    (upperTriangular k (CategoryAlgebra.single _ _ ((Free.embedding k (Fin 2)).map (homOfLE h))) :
        Matrix (Fin 2) (Fin 2) k) = Matrix.single a b 1 := by
  ext a' b'
  simp only [AlgEquiv.trans_apply, IncidenceAlgebra.upperTriangularAlgEquiv_apply,
    categoryAlgebraFreeAlgEquiv_apply, categoryAlgebraFreeRingEquiv_single,
    Free.augmentation_embedding_map, Matrix.single_apply]

/-- *categoryAlgebra_free_fin_two*: the category algebra of the `k`-linear quiver `0 → 1` is the
algebra `T₂(k)` of upper triangular matrices, the identities of `0` and `1` going to the diagonal
matrix units and the arrow `0 → 1` to the matrix unit above the diagonal. -/
example : ∃ e : CategoryAlgebra (Free k (Fin 2)) ≃ₐ[k] T₂,
    (e (CategoryAlgebra.single _ _ (𝟙 ((Free.embedding k (Fin 2)).obj 0))) :
        Matrix (Fin 2) (Fin 2) k) = Matrix.single 0 0 1 ∧
      (e (CategoryAlgebra.single _ _ (𝟙 ((Free.embedding k (Fin 2)).obj 1))) :
        Matrix (Fin 2) (Fin 2) k) = Matrix.single 1 1 1 ∧
      (e (CategoryAlgebra.single _ _ ((Free.embedding k (Fin 2)).map (homOfLE zero_le_one))) :
        Matrix (Fin 2) (Fin 2) k) = Matrix.single 0 1 1 := by
  refine ⟨upperTriangular k, ?_, ?_, upperTriangular_single k _⟩ <;>
    rw [← (Free.embedding k (Fin 2)).map_id, ← homOfLE_refl le_rfl, upperTriangular_single]

open Quiver.Kronecker in
/-- *categoryAlgebra_free_fin_two_pathAlgebra*: the category algebra of the `k`-linear quiver
`0 → 1` is the path algebra of the `A₂` quiver `src → tgt` with `0 ↦ tgt` and `1 ↦ src`, the arrow
`0 → 1` going to the arrow `src → tgt`: it is the path algebra of the opposite quiver. -/
example : ∃ e : CategoryAlgebra (Free k (Fin 2)) ≃ₐ[k] pathAlgebra k (Quiver.Kronecker Unit),
    e (CategoryAlgebra.single _ _ (𝟙 ((Free.embedding k (Fin 2)).obj 0))) =
        PathAlgebra.vertexIdempotent k tgt ∧
      e (CategoryAlgebra.single _ _ (𝟙 ((Free.embedding k (Fin 2)).obj 1))) =
        PathAlgebra.vertexIdempotent k src ∧
      e (CategoryAlgebra.single _ _ ((Free.embedding k (Fin 2)).map (homOfLE zero_le_one))) =
        PathAlgebra.ofArrow (arrow ()) := by
  refine ⟨(upperTriangular k).trans (upperTriangularAlgEquiv k).symm, ?_, ?_, ?_⟩ <;>
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, ← Subtype.coe_inj]
  · rw [upperTriangularAlgEquiv_vertexIdempotent_tgt, ← (Free.embedding k (Fin 2)).map_id,
      ← homOfLE_refl le_rfl, upperTriangular_single]
  · rw [upperTriangularAlgEquiv_vertexIdempotent_src, ← (Free.embedding k (Fin 2)).map_id,
      ← homOfLE_refl le_rfl, upperTriangular_single]
  · rw [upperTriangularAlgEquiv_ofArrow, upperTriangular_single]

/-- *moduleCat_upperTriangular_equiv_modCat*: by Mitchell's theorem, left modules over `T₂(k)`
are the modules over the `k`-linear quiver `0 → 1`, in every universe `w`. -/
example : Nonempty (ModuleCat.{w} T₂ ≌ ModCat.{w} (Free k (Fin 2))) :=
  ⟨(ModuleCat.restrictScalarsEquivalenceOfRingEquiv (upperTriangular k).toRingEquiv).trans
    (CategoryAlgebra.moduleCatEquivModCat _)⟩

end TauCeti.CategoryAlgebraFreeChecks

end
