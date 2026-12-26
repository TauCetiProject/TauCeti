/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Pullback.MayerVietoris.Basic
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Sum
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Sum

/-!
# The sign of the Mayer–Vietoris boundary maps

Let `φ : A → C` and `ψ : B → C` be surjective star homomorphisms of C⋆-algebras. The boundary maps
`K₀(C) → K₁(A ×_C B)` and `K₁(C) → K₀(A ×_C B)` of the Mayer–Vietoris sequence can then be defined
from the kernel of `φ` or from the kernel of `ψ`. The two choices differ by a sign: the isomorphism
`A ×_C B ≃ B ×_C A` which exchanges the coordinates carries the boundary maps of `(φ, ψ)` to the
negatives of those of `(ψ, φ)`.

For the proof, consider the extension `0 → ker φ × ker ψ → A ×_C B → C → 0`. The projections of
`A ×_C B` are morphisms from it to the extensions `0 → ker φ → A → C → 0` and
`0 → ker ψ → B → C → 0`, so the boundary maps of the latter are the two components of its boundary
map `δ`. As `δ` becomes zero in the `K`-theory of `A ×_C B`, the sum of the images of the two
components there is zero.

## Main results

* `TauCeti.CStarPullback.map_swap_comp_exponentialBoundary`: the sign of `K₀(C) → K₁(A ×_C B)`.
* `TauCeti.CStarPullback.map_swap_comp_indexBoundary`: the sign of `K₁(C) → K₀(A ×_C B)`.
-/

public section

namespace TauCeti.CStarPullback

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] {φ : A →⋆ₙₐ[ℂ] C} {ψ : B →⋆ₙₐ[ℂ] C}

/-- After exchanging the coordinates, the inclusion of `ker φ × ker ψ` into the pullback is the sum
of the inclusions of the two factors. -/
private theorem swap_kerProd_apply (hφ : φ.comp (TwoSidedIdeal.ker φ).starAlgHom = 0)
    (hψ : ψ.comp (TwoSidedIdeal.ker ψ).starAlgHom = 0)
    (x : TwoSidedIdeal.ker φ × TwoSidedIdeal.ker ψ) :
    (swap φ ψ).toNonUnitalStarAlgHom.comp (kerProd φ ψ) x =
      ((swap φ ψ).toNonUnitalStarAlgHom.comp (inl ψ _ hφ)).comp (.fst ℂ _ _) x +
        (inl φ _ hψ).comp (.snd ℂ _ _) x :=
  ext (by simp) (by simp)

/-- The inclusions of `ker φ` and `ker ψ` into the pullback have orthogonal images. -/
private theorem swap_inl_mul_inl (hφ : φ.comp (TwoSidedIdeal.ker φ).starAlgHom = 0)
    (hψ : ψ.comp (TwoSidedIdeal.ker ψ).starAlgHom = 0)
    (x y : TwoSidedIdeal.ker φ × TwoSidedIdeal.ker ψ) :
    ((swap φ ψ).toNonUnitalStarAlgHom.comp (inl ψ _ hφ)).comp (.fst ℂ _ _) x *
      (inl φ _ hψ).comp (.snd ℂ _ _) y = 0 :=
  ext (by simp) (by simp)

/-- **Exchanging the two legs negates `∂₀`.** If `φ : A → C` and `ψ : B → C` are both surjective,
the isomorphism `A ×_C B ≃ B ×_C A` carries the boundary map `K₀(C) → K₁(A ×_C B)` defined by the
kernel of `φ` to the negative of the boundary map `K₀(C) → K₁(B ×_C A)` defined by the kernel of
`ψ`. -/
theorem map_swap_comp_exponentialBoundary (hφ : Function.Surjective φ)
    (hψ : Function.Surjective ψ) :
    (MonoidHom.toAdditive (UnitizationKOne.map (swap φ ψ).toNonUnitalStarAlgHom)).comp
      (exponentialBoundary φ ψ hφ) = -exponentialBoundary ψ φ hψ := by
  have hπ : Function.Surjective (φ.comp (fstHom φ ψ)) := hφ.comp (fstHom_surjective φ hψ)
  have h₁ := UnitizationKZero.exponentialMap_map (kerProd_injective φ ψ) hπ (exact_kerProd φ ψ)
    (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker (α := .fst ℂ _ _)
    (β := fstHom φ ψ) (γ := .id ℂ C) (NonUnitalStarAlgHom.ext fun _ ↦ by simp) rfl
  have h₂ := UnitizationKZero.exponentialMap_map (kerProd_injective φ ψ) hπ (exact_kerProd φ ψ)
    (TwoSidedIdeal.starAlgHom_injective _) hψ ψ.exact_starAlgHom_ker (α := .snd ℂ _ _)
    (β := sndHom φ ψ) (γ := .id ℂ C) (NonUnitalStarAlgHom.ext fun _ ↦ by simp)
    (comp_fstHom_eq φ ψ).symm
  simp only [UnitizationKZero.map_id, AddMonoidHom.id_apply] at h₁ h₂
  refine AddMonoidHom.ext fun x ↦ eq_neg_of_add_eq_zero_left (Additive.toMul.injective ?_)
  -- Let `y` be the image of `x` under the boundary map of `0 → ker φ × ker ψ → A ×_C B → C → 0`.
  set y := (UnitizationKZero.exponentialMap _ _ (kerProd_injective φ ψ) hπ
    (exact_kerProd φ ψ) x).toMul with hy
  have hy₀ : UnitizationKOne.map (kerProd φ ψ) y = 1 :=
    UnitizationKZero.map_toMul_exponentialMap_eq_one _ _ _ x
  have hφ₀ : φ.comp (TwoSidedIdeal.ker φ).starAlgHom = 0 :=
    NonUnitalStarAlgHom.ext φ.exact_starAlgHom_ker.apply_apply_eq_zero
  have hψ₀ : ψ.comp (TwoSidedIdeal.ker ψ).starAlgHom = 0 :=
    NonUnitalStarAlgHom.ext ψ.exact_starAlgHom_ker.apply_apply_eq_zero
  have key := DFunLike.congr_fun (UnitizationKOne.map_eq_mul_of_orthogonal
    (swap_kerProd_apply hφ₀ hψ₀) (swap_inl_mul_inl hφ₀ hψ₀)) y
  rw [UnitizationKOne.map_comp, MonoidHom.comp_apply, hy₀, map_one] at key
  rw [exponentialBoundary_eq (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker,
    exponentialBoundary_eq (TwoSidedIdeal.starAlgHom_injective _) hψ ψ.exact_starAlgHom_ker]
  simpa [h₁, h₂, ← hy, UnitizationKOne.map_comp] using key.symm

/-- **Exchanging the two legs negates `∂₁`.** If `φ : A → C` and `ψ : B → C` are both surjective,
the isomorphism `A ×_C B ≃ B ×_C A` carries the boundary map `K₁(C) → K₀(A ×_C B)` defined by the
kernel of `φ` to the negative of the boundary map `K₁(C) → K₀(B ×_C A)` defined by the kernel of
`ψ`. -/
theorem map_swap_comp_indexBoundary (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    (UnitizationKZero.map (swap φ ψ).toNonUnitalStarAlgHom).comp (indexBoundary φ ψ hφ) =
      -indexBoundary ψ φ hψ := by
  have hπ : Function.Surjective (φ.comp (fstHom φ ψ)) := hφ.comp (fstHom_surjective φ hψ)
  have h₁ := UnitizationKOne.indexMap_comp_map (kerProd_injective φ ψ) hπ (exact_kerProd φ ψ)
    (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker (α := .fst ℂ _ _)
    (β := fstHom φ ψ) (γ := .id ℂ C) (NonUnitalStarAlgHom.ext fun _ ↦ by simp) rfl
  have h₂ := UnitizationKOne.indexMap_comp_map (kerProd_injective φ ψ) hπ (exact_kerProd φ ψ)
    (TwoSidedIdeal.starAlgHom_injective _) hψ ψ.exact_starAlgHom_ker (α := .snd ℂ _ _)
    (β := sndHom φ ψ) (γ := .id ℂ C) (NonUnitalStarAlgHom.ext fun _ ↦ by simp)
    (comp_fstHom_eq φ ψ).symm
  have hφ₀ : φ.comp (TwoSidedIdeal.ker φ).starAlgHom = 0 :=
    NonUnitalStarAlgHom.ext φ.exact_starAlgHom_ker.apply_apply_eq_zero
  have hψ₀ : ψ.comp (TwoSidedIdeal.ker ψ).starAlgHom = 0 :=
    NonUnitalStarAlgHom.ext ψ.exact_starAlgHom_ker.apply_apply_eq_zero
  refine AddMonoidHom.ext fun x ↦ eq_neg_of_add_eq_zero_left ?_
  -- Let `y` be the image of `x` under the boundary map of `0 → ker φ × ker ψ → A ×_C B → C → 0`.
  set y := UnitizationKOne.indexMap _ _ (kerProd_injective φ ψ) hπ (exact_kerProd φ ψ) x with hy
  have hy₀ : UnitizationKZero.map (kerProd φ ψ) y = 0 :=
    DFunLike.congr_fun (UnitizationKOne.map_comp_indexMap_eq_zero _ _ _) x
  have hx₁ := DFunLike.congr_fun h₁ x
  have hx₂ := DFunLike.congr_fun h₂ x
  simp only [UnitizationKOne.map_id, MonoidHom.toAdditive_id, AddMonoidHom.comp_id,
    AddMonoidHom.comp_apply, ← hy] at hx₁ hx₂
  have key := DFunLike.congr_fun (UnitizationKZero.map_eq_add_of_orthogonal
    (swap_kerProd_apply hφ₀ hψ₀) (swap_inl_mul_inl hφ₀ hψ₀)) y
  rw [UnitizationKZero.map_comp, AddMonoidHom.comp_apply, hy₀, map_zero] at key
  rw [indexBoundary_eq (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker,
    indexBoundary_eq (TwoSidedIdeal.starAlgHom_injective _) hψ ψ.exact_starAlgHom_ker]
  simpa [hx₁, hx₂, UnitizationKZero.map_comp] using key.symm

end TauCeti.CStarPullback
