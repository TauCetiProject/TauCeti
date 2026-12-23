/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.Cyclotomic.FixingSubgroup

/-!
# The image after cyclotomic restriction

For a residual Galois representation with inverse cyclotomic determinant, restriction to the
Galois group fixing the coefficient-characteristic roots of unity has image precisely the
determinant-one part of the original image. The result also applies to an algebraic closure
as the ambient field, so it identifies the image on the absolute Galois group of the cyclotomic
extension. The identification uses
`IsPrimitiveRoot.fixingSubgroup_adjoin_nth_roots_eq_ker_autToPow`.
-/

public section

open Matrix IntermediateField

namespace MonoidHom

/-- The image of a representation with inverse cyclotomic determinant on the Galois group over
`K(ζ)` is exactly the intersection of its original image with the determinant-one subgroup. -/
theorem range_comp_restrictScalarsHom_adjoin_eq_inf_ker_det
    {K L k ι : Type*} [Field K] [Field L] [Algebra K L] [Field k] [Fintype ι] [DecidableEq ι]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {ζ : L} (r : Gal(L/K) →* GL ι k)
    (hζ : IsPrimitiveRoot ζ ℓ)
    (hdet : ∀ σ, (r σ : Matrix ι ι k).det =
      (ZMod.castHom (dvd_refl ℓ) k (hζ.autToPow K σ : ZMod ℓ))⁻¹) :
    (r.comp (AlgEquiv.restrictScalarsHom K : Gal(L/K⟮ζ⟯) →* Gal(L/K))).range =
      r.range ⊓ (GeneralLinearGroup.det (n := ι) (R := k)).ker := by
  have hfield : (IsScalarTower.toAlgHom K K⟮ζ⟯ L).fieldRange = K⟮ζ⟯ :=
    IntermediateField.fieldRange_val _
  rw [range_comp, TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup,
    TauCeti.embeddingSubgroup_def, hfield, hζ.adjoin_singleton_eq_adjoin_nth_roots,
    hζ.fixingSubgroup_adjoin_nth_roots_eq_ker_autToPow]
  have hker : (hζ.autToPow K).ker = (GeneralLinearGroup.det.ker).comap r := by
    ext σ
    simp only [mem_ker, Subgroup.mem_comap, ← Units.val_eq_one, GeneralLinearGroup.val_det_apply,
      hdet, inv_eq_one]
    rw [← map_one (ZMod.castHom (dvd_refl ℓ) k), (ZMod.castHom (dvd_refl ℓ) k).injective.eq_iff]
  rw [hker, Subgroup.map_comap_eq]

end MonoidHom
