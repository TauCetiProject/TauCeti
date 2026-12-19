/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Order.Hom.GroupNorm
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.Analysis.StarAlgebra.GNS.Bounded
import Mathlib.Algebra.Star.Prod
import Mathlib.Analysis.Complex.Order

/-!
# The complex product algebra with swapped involution

On a separate copy `S` of `ℂ × ℂ`, conjugation followed by swapping the coordinates
defines a star operation without changing the native product star. With the coordinatewise
operations and the supremum norm `‖(z, w)‖ = max ‖z‖ ‖w‖` transported from `ℂ × ℂ`, the
algebra `S` is a commutative unital complex Banach algebra, and the swapped star is an isometric
involution (`NormedStarGroup S`). It is the standard example of a Banach star algebra that has no
nonzero positive functionals and no nonzero star representations.

The idempotents `e₁ = (1, 0)` and `e₂ = (0, 1)` are exchanged by the star, annihilate each other
and sum to one, so `star e₁ * e₁ = 0` although `e₁ ≠ 0`. Consequently:

* `positiveFunctional_apply_eq_zero`: every positive functional for this involution vanishes,
  by `StarPositiveFunctional.apply_eq_zero_of_star_mul_self_eq_neg_one`; hence every GNS space
  of `S` is zero.
* `map_eq_zero_of_isProperStar`: every star algebra homomorphism, unital or not, from `S`
  into a star algebra with proper star (`star y * y = 0` only for `y = 0`), in particular into
  any C⋆-algebra, vanishes (`eq_zero_of_isProperStar` for bundled non-unital star algebra
  homomorphisms). No continuity is assumed. So `S` has no faithful Hilbert-space
  representation (`not_injective`), and the zero map into the zero algebra has the universal
  property of the C⋆-envelope of `S` (`existsUnique_comp_zero`).
* `apply_eq_zero_of_map_star_mul_self_eq_sq`: every additive seminorm `q` on `S` with
  `q (star a * a) = q a ^ 2`, in particular every C⋆-seminorm, vanishes
  (`ringSeminorm_eq_zero` for bundled ring seminorms). So `S` carries no
  C⋆-norm (`exists_map_star_mul_self_ne_sq`, `not_cStarRing`).

## References

* M. A. Rieffel, *C⋆-algebras*, Math 208 lectures, UC Berkeley, Spring 2008, notes by
  T. Johnson-Freyd, p. 10.
-/

public section

noncomputable section

open scoped ComplexOrder

namespace TauCeti.SwappedStarExample

/-- A copy of the coordinatewise complex product algebra for the swapped involution. -/
def S : Type := ℂ × ℂ
deriving NormedCommRing, NormedAlgebra ℂ, NormOneClass, Nontrivial

instance : CompleteSpace S := inferInstanceAs (CompleteSpace (ℂ × ℂ))

/-- The coordinate identification of `S` with the native product, as complex algebras. -/
def prodEquiv : S ≃ₐ[ℂ] ℂ × ℂ := AlgEquiv.refl

/-- The coordinate identification of `S` with `ℂ × ℂ` preserves the norm. -/
@[simp]
theorem norm_prodEquiv (x : S) : ‖prodEquiv x‖ = ‖x‖ :=
  -- `S` is defined to carry the norm of `ℂ × ℂ`, and `prodEquiv` is the identity.
  (rfl)

/-- An element of `S` given by its coordinates has the norm of those coordinates in `ℂ × ℂ`. -/
@[simp]
theorem norm_prodEquiv_symm (p : ℂ × ℂ) : ‖prodEquiv.symm p‖ = ‖p‖ := by
  rw [← norm_prodEquiv, prodEquiv.apply_symm_apply]

/-- The norm of `S` is the maximum of the moduli of the coordinates. -/
theorem norm_eq_max (x : S) : ‖x‖ = max ‖(prodEquiv x).1‖ ‖(prodEquiv x).2‖ := by
  rw [← norm_prodEquiv, Prod.norm_def]

instance : Star S where
  star x := prodEquiv.symm (Prod.swap (Star.star (prodEquiv x)))

/-- The coordinates of the star on `S` are the swapped conjugate coordinates. -/
@[simp]
theorem prodEquiv_star (x : S) :
    prodEquiv (Star.star x) = (Star.star (prodEquiv x).2, Star.star (prodEquiv x).1) := by
  -- Unfold only the star on `S`; the product star is handled by its projection lemmas.
  rw [show Star.star x = prodEquiv.symm (Prod.swap (Star.star (prodEquiv x))) from rfl,
    prodEquiv.apply_symm_apply]
  exact Prod.ext (Prod.snd_star _) (Prod.fst_star _)

/-- The star of an element of `S` given by its coordinates swaps the conjugate coordinates. -/
@[simp]
theorem star_prodEquiv_symm (p : ℂ × ℂ) :
    Star.star (prodEquiv.symm p) = prodEquiv.symm (Star.star p.2, Star.star p.1) := by
  apply prodEquiv.injective
  simp

instance : StarRing S where
  star_involutive x := by
    apply prodEquiv.injective
    ext <;> simp
  star_mul x y := by
    apply prodEquiv.injective
    ext <;> simp [mul_comm]
  star_add x y := by
    apply prodEquiv.injective
    ext <;> simp

instance : StarModule ℂ S where
  star_smul r x := by
    apply prodEquiv.injective
    ext <;> simp

/-- The swapped involution is isometric for the supremum norm. -/
instance : NormedStarGroup S where
  norm_star_le x := by
    simp [norm_eq_max, max_comm]

/-- The idempotent `(1, 0)` of `S`. -/
def e₁ : S := prodEquiv.symm (1, 0)

/-- The idempotent `(0, 1)` of `S`. -/
def e₂ : S := prodEquiv.symm (0, 1)

@[simp]
theorem prodEquiv_e₁ : prodEquiv e₁ = (1, 0) := prodEquiv.apply_symm_apply _

@[simp]
theorem prodEquiv_e₂ : prodEquiv e₂ = (0, 1) := prodEquiv.apply_symm_apply _

@[simp]
theorem star_e₁ : star e₁ = e₂ := by
  apply prodEquiv.injective
  ext <;> simp

@[simp]
theorem star_e₂ : star e₂ = e₁ := by
  rw [← star_e₁, star_star]

@[simp]
theorem e₁_mul_e₁ : e₁ * e₁ = e₁ := by
  apply prodEquiv.injective
  ext <;> simp

@[simp]
theorem e₂_mul_e₂ : e₂ * e₂ = e₂ := by
  apply prodEquiv.injective
  ext <;> simp

@[simp]
theorem e₁_mul_e₂ : e₁ * e₂ = 0 := by
  apply prodEquiv.injective
  ext <;> simp

@[simp]
theorem e₂_mul_e₁ : e₂ * e₁ = 0 := by
  rw [mul_comm, e₁_mul_e₂]

@[simp]
theorem e₁_add_e₂ : e₁ + e₂ = 1 := by
  apply prodEquiv.injective
  ext <;> simp

@[simp]
theorem norm_e₁ : ‖e₁‖ = 1 := by
  simp [norm_eq_max]

@[simp]
theorem norm_e₂ : ‖e₂‖ = 1 := by
  simp [norm_eq_max]

@[simp]
theorem e₁_ne_zero : e₁ ≠ 0 :=
  norm_ne_zero_iff.1 (by simp)

@[simp]
theorem e₂_ne_zero : e₂ ≠ 0 :=
  norm_ne_zero_iff.1 (by simp)

/-- Every element of `S` is the combination of `e₁` and `e₂` with its coordinates as
coefficients. -/
theorem fst_smul_e₁_add_snd_smul_e₂ (x : S) :
    (prodEquiv x).1 • e₁ + (prodEquiv x).2 • e₂ = x := by
  apply prodEquiv.injective
  ext <;> simp

/-- The swapped involution is not proper: `star e₁ * e₁ = 0` with `e₁ ≠ 0`. -/
theorem not_isProperStar : ¬ IsProperStar S := fun _ =>
  e₁_ne_zero (star_mul_self_eq_zero.1 (by rw [star_e₁, e₂_mul_e₁]))

/-- The supremum norm of `S` does not satisfy the C⋆-identity. -/
theorem not_cStarRing : ¬ CStarRing S := fun _ => not_isProperStar inferInstance

/-- Every complex-linear functional on `S` that is nonnegative on star-squares vanishes
at every element. -/
@[simp]
theorem positiveFunctional_apply_eq_zero (φ : StarPositiveFunctional S) (x : S) : φ x = 0 := by
  let h := prodEquiv.symm (1, -1)
  have hh : Star.star h * h = -1 := by
    apply prodEquiv.injective
    ext <;> simp [h]
  exact φ.apply_eq_zero_of_star_mul_self_eq_neg_one hh x

/-- The GNS Hilbert space of every positive functional on `S` is zero. -/
instance (φ : StarPositiveFunctional S) : Subsingleton φ.HilbertGNS :=
  φ.subsingleton_hilbertGNS_iff.2 (positiveFunctional_apply_eq_zero φ 1)

section StarHom

variable {F B : Type*} [NonUnitalNonAssocSemiring B] [DistribMulAction ℂ B] [Star B]
  [IsProperStar B]
  [FunLike F S B] [NonUnitalAlgHomClass F ℂ S B] [StarHomClass F S B]

/-- Every star algebra homomorphism from `S` into a star algebra with proper star vanishes; in
particular every star homomorphism from `S` into a C⋆-algebra is zero. No continuity is
assumed. -/
@[simp]
theorem map_eq_zero_of_isProperStar (π : F) (x : S) : π x = 0 := by
  have h (e : S) (he : star e * e = 0) : π e = 0 :=
    star_mul_self_eq_zero.1 (by rw [← map_star, ← map_mul, he, map_zero])
  rw [← fst_smul_e₁_add_snd_smul_e₂ x, map_add, map_smul, map_smul,
    h e₁ (by simp), h e₂ (by simp), smul_zero, smul_zero, add_zero]

/-- A star algebra homomorphism from `S` into a star algebra with proper star, such as an
algebra of bounded operators on a Hilbert space, is never injective. -/
theorem not_injective (π : F) : ¬ Function.Injective π := fun h =>
  e₁_ne_zero (h (show π e₁ = π 0 by simp))

/-- Every bundled non-unital star algebra homomorphism from `S` into a star algebra with
proper star is zero. -/
theorem eq_zero_of_isProperStar {B : Type*} [NonUnitalNonAssocSemiring B]
    [DistribMulAction ℂ B] [StarAddMonoid B] [IsProperStar B] (π : S →⋆ₙₐ[ℂ] B) : π = 0 :=
  NonUnitalStarAlgHom.ext (map_eq_zero_of_isProperStar π)

end StarHom

/-- The zero map from `S` into a zero star algebra `E` has the universal property of the
C⋆-envelope: every star algebra homomorphism from `S` into a star algebra `B` with proper star,
such as a C⋆-algebra, factors uniquely through it. -/
theorem existsUnique_comp_zero {E B : Type*} [NonUnitalNonAssocSemiring E]
    [DistribMulAction ℂ E] [StarAddMonoid E] [Subsingleton E] [NonUnitalNonAssocSemiring B]
    [DistribMulAction ℂ B]
    [StarAddMonoid B] [IsProperStar B] (π : S →⋆ₙₐ[ℂ] B) :
    ∃! ψ : E →⋆ₙₐ[ℂ] B, ψ.comp (0 : S →⋆ₙₐ[ℂ] E) = π := by
  refine ⟨0, ?_, fun ψ _ => ?_⟩ <;> ext x
  · simp
  · simp [Subsingleton.elim x 0]

section Seminorm

variable {F : Type*} [FunLike F S ℝ]

/-- Every additive seminorm `q` on `S` satisfying the C⋆-identity `q (star a * a) = q a ^ 2`,
for instance every C⋆-ring seminorm, vanishes. -/
theorem apply_eq_zero_of_map_star_mul_self_eq_sq [AddGroupSeminormClass F S ℝ] (q : F)
    (hq : ∀ a, q (star a * a) = q a ^ 2) (x : S) : q x = 0 := by
  -- The star-square of each element on a coordinate axis vanishes.
  have h (e : S) (he : star e * e = 0) : q e = 0 := by
    simpa [he] using (hq e).symm
  have h₁ (z : ℂ) : q (z • e₁) = 0 := h _ (by simp)
  have h₂ (z : ℂ) : q (z • e₂) = 0 := h _ (by simp)
  refine le_antisymm ?_ (apply_nonneg q x)
  rw [← fst_smul_e₁_add_snd_smul_e₂ x]
  exact (map_add_le_add q _ _).trans (by rw [h₁, h₂, add_zero])

/-- No additive group norm on `S`, and in particular no ring norm, satisfies the C⋆-identity:
`S` admits no C⋆-norm. -/
theorem exists_map_star_mul_self_ne_sq [AddGroupNormClass F S ℝ] (q : F) :
    ∃ a, q (star a * a) ≠ q a ^ 2 := by
  by_contra! hq
  exact one_ne_zero ((map_eq_zero_iff_eq_zero q).1
    (apply_eq_zero_of_map_star_mul_self_eq_sq q hq 1))

/-- Every ring seminorm `q` on `S` satisfying the C⋆-identity `q (star a * a) = q a ^ 2` is
zero. -/
theorem ringSeminorm_eq_zero (q : RingSeminorm S) (hq : ∀ a, q (star a * a) = q a ^ 2) :
    q = 0 :=
  RingSeminorm.eq_zero_iff.2 (apply_eq_zero_of_map_star_mul_self_eq_sq q hq)

end Seminorm

end TauCeti.SwappedStarExample
