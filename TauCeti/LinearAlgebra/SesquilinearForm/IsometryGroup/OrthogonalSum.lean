/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Isometries of an orthogonal direct sum

Let `B` be a reflexive sesquilinear form on `M` and let `W` be a submodule with `M = W ⊕ Wᗮ`, where
`Wᗮ = W.orthogonalBilin B`. A pair of an isometry of `B|_W` and an isometry of `B|_Wᗮ` acts on `M`
componentwise, and the isometries of `B` obtained in this way are exactly those which map `W` onto
itself. So the stabilizer of `W` in the isometry group of `B` is `U(W) × U(Wᗮ)`.

## Main definitions

* `LinearMap.isometryGroupProdHom`: the homomorphism `U(W) × U(Wᗮ) → U(M)`.

## Main results

* `LinearMap.map_orthogonalBilin_of_mem_isometryGroup`: isometries commute with orthogonal
  complements.
* `LinearMap.isometryGroupProdHom_injective`: the homomorphism is injective.
* `LinearMap.mem_range_isometryGroupProdHom_iff`: its range is the stabilizer of `W`.
-/

public section

namespace LinearMap

section Semiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {I₁ I₂ : R →+* R} {B : M →ₛₗ[I₁] M →ₛₗ[I₂] N}

/-- An isometry maps the orthogonal complement of `W` onto the orthogonal complement of the image
of `W`. -/
theorem map_orthogonalBilin_of_mem_isometryGroup {g : M ≃ₗ[R] M} (hg : g ∈ B.isometryGroup)
    (W : Submodule R M) :
    (W.orthogonalBilin B).map (g : M →ₗ[R] M) = (W.map (g : M →ₗ[R] M)).orthogonalBilin B := by
  ext y
  rw [Submodule.mem_map_equiv]
  simp only [Submodule.mem_orthogonalBilin, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, LinearEquiv.coe_toLinearMap]
  refine forall₂_congr fun x _ ↦ ?_
  rw [← mem_isometryGroup_iff.1 hg, g.apply_symm_apply]

end Semiring

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
  {I₁ I₂ : R →+* R} {B : M →ₛₗ[I₁] M →ₛₗ[I₂] N} {W : Submodule R M}

/-- **The isometries of an orthogonal direct sum.** For a reflexive form `B` on `M = W ⊕ Wᗮ`, a pair
of an isometry of `B|_W` and an isometry of `B|_Wᗮ` acts on `M` componentwise, by an isometry of
`B`. -/
noncomputable def isometryGroupProdHom (hB : B.IsRefl) (hW : IsCompl W (W.orthogonalBilin B)) :
    (B.domRestrict₁₂ W W).isometryGroup ×
        (B.domRestrict₁₂ (W.orthogonalBilin B) (W.orthogonalBilin B)).isometryGroup →*
      B.isometryGroup where
  toFun p := ⟨(W.prodEquivOfIsCompl _ hW).symm ≪≫ₗ
      ((p.1 : W ≃ₗ[R] W).prodCongr (p.2 : W.orthogonalBilin B ≃ₗ[R] W.orthogonalBilin B)) ≪≫ₗ
        W.prodEquivOfIsCompl _ hW, mem_isometryGroup_iff.2 fun x y ↦ by
    obtain ⟨⟨x, x'⟩, rfl⟩ := (W.prodEquivOfIsCompl _ hW).surjective x
    obtain ⟨⟨y, y'⟩, rfl⟩ := (W.prodEquivOfIsCompl _ hW).surjective y
    -- The cross terms vanish on both sides.
    have h (a : W) (b : W.orthogonalBilin B) : B a b = 0 := b.property a a.property
    have h' (a : W) (b : W.orthogonalBilin B) : B b a = 0 := hB _ _ (h a b)
    have h₁ := mem_isometryGroup_iff.1 p.1.property x y
    have h₂ := mem_isometryGroup_iff.1 p.2.property x' y'
    simp only [domRestrict₁₂_apply] at h₁ h₂
    simp [h, h', h₁, h₂]⟩
  map_one' := Subtype.ext <| LinearEquiv.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := (W.prodEquivOfIsCompl _ hW).surjective x
    simp
  map_mul' p p' := by ext x; simp

/-- The isometry of a pair `(e, e')` sends `x + x'`, for `x ∈ W` and `x' ∈ Wᗮ`, to `e x + e' x'`. -/
@[simp]
theorem isometryGroupProdHom_apply_add (hB : B.IsRefl) (hW : IsCompl W (W.orthogonalBilin B))
    (p : (B.domRestrict₁₂ W W).isometryGroup ×
      (B.domRestrict₁₂ (W.orthogonalBilin B) (W.orthogonalBilin B)).isometryGroup)
    (x : W) (x' : W.orthogonalBilin B) :
    (isometryGroupProdHom hB hW p : M ≃ₗ[R] M) (x + x') =
      (p.1 : W ≃ₗ[R] W) x +
        (p.2 : W.orthogonalBilin B ≃ₗ[R] W.orthogonalBilin B) x' := by
  rw [← W.coe_prodEquivOfIsCompl' _ hW (x, x')]
  simp [isometryGroupProdHom]

/-- The isometry of a pair `(e, e')` restricts to `e` on `W`. -/
@[simp]
theorem isometryGroupProdHom_apply_left (hB : B.IsRefl) (hW : IsCompl W (W.orthogonalBilin B))
    (p : (B.domRestrict₁₂ W W).isometryGroup ×
      (B.domRestrict₁₂ (W.orthogonalBilin B) (W.orthogonalBilin B)).isometryGroup) (x : W) :
    (isometryGroupProdHom hB hW p : M ≃ₗ[R] M) x = (p.1 : W ≃ₗ[R] W) x := by
  simpa using isometryGroupProdHom_apply_add hB hW p x 0

/-- The isometry of a pair `(e, e')` restricts to `e'` on `Wᗮ`. -/
@[simp]
theorem isometryGroupProdHom_apply_right (hB : B.IsRefl) (hW : IsCompl W (W.orthogonalBilin B))
    (p : (B.domRestrict₁₂ W W).isometryGroup ×
      (B.domRestrict₁₂ (W.orthogonalBilin B) (W.orthogonalBilin B)).isometryGroup)
    (x' : W.orthogonalBilin B) :
    (isometryGroupProdHom hB hW p : M ≃ₗ[R] M) x' =
      (p.2 : W.orthogonalBilin B ≃ₗ[R] W.orthogonalBilin B) x' := by
  simpa using isometryGroupProdHom_apply_add hB hW p 0 x'

/-- A pair of isometries of `W` and `Wᗮ` is determined by the isometry of `M` it induces. -/
theorem isometryGroupProdHom_injective (hB : B.IsRefl) (hW : IsCompl W (W.orthogonalBilin B)) :
    Function.Injective (isometryGroupProdHom hB hW) := by
  refine fun p p' h ↦ Prod.ext (Subtype.ext <| LinearEquiv.ext fun x ↦ Subtype.ext ?_)
    (Subtype.ext <| LinearEquiv.ext fun x ↦ Subtype.ext ?_)
  · rw [← isometryGroupProdHom_apply_left hB hW p, h, isometryGroupProdHom_apply_left]
  · rw [← isometryGroupProdHom_apply_right hB hW p, h, isometryGroupProdHom_apply_right]

/-- **The stabilizer of `W` is `U(W) × U(Wᗮ)`**: for a reflexive form on `M = W ⊕ Wᗮ`, an isometry
comes from a pair of isometries of `W` and `Wᗮ` exactly when it maps `W` onto itself. -/
theorem mem_range_isometryGroupProdHom_iff (hB : B.IsRefl) (hW : IsCompl W (W.orthogonalBilin B))
    {g : B.isometryGroup} :
    g ∈ (isometryGroupProdHom hB hW).range ↔
      W.map ((g : M ≃ₗ[R] M) : M →ₗ[R] M) = W := by
  constructor
  · rintro ⟨p, rfl⟩
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx ↦ ?_) fun x hx ↦ ?_
    · simpa using congrArg (· ∈ W) (isometryGroupProdHom_apply_left hB hW p ⟨x, hx⟩)
    · refine ⟨(p.1 : W ≃ₗ[R] W).symm ⟨x, hx⟩, Submodule.coe_mem _, ?_⟩
      simp
  · intro h
    have h' := (map_orthogonalBilin_of_mem_isometryGroup g.property W).trans (by rw [h])
    refine ⟨(⟨(g : M ≃ₗ[R] M).ofSubmodules _ _ h, mem_isometryGroup_iff.2 fun x y ↦ ?_⟩,
      ⟨(g : M ≃ₗ[R] M).ofSubmodules _ _ h', mem_isometryGroup_iff.2 fun x y ↦ ?_⟩), ?_⟩
    · exact mem_isometryGroup_iff.1 g.property x y
    · exact mem_isometryGroup_iff.1 g.property x y
    · refine Subtype.ext <| LinearEquiv.ext fun x ↦ ?_
      obtain ⟨⟨x, x'⟩, rfl⟩ := (W.prodEquivOfIsCompl _ hW).surjective x
      rw [Submodule.coe_prodEquivOfIsCompl', isometryGroupProdHom_apply_add]
      simp

end LinearMap
