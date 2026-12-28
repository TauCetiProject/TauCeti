/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-!
# The scalar part of an element of a one-dimensional C*-algebra

If the structure map `ℂ → A` of a unital C*-algebra `A` is bijective, then `A` is a copy of `ℂ`,
and its inverse is a positive linear functional `CStarAlgebra.scalarPart` on `A`. It is unital,
multiplicative and isometric, it preserves and reflects positivity, and it sends a positive element
to its norm. Like every positive linear map between C*-algebras, it commutes with `star` by
`map_star`.

Mathlib's Gelfand-Mazur isomorphism `NormedRing.algEquivComplexOfComplete` proves bijectivity of
the structure map when every nonzero element is invertible, and gives an algebra equivalence. Here
bijectivity is the hypothesis, and the inverse is bundled with its positivity.

## Main declarations

* `CStarAlgebra.scalarPart`: the inverse of a bijective structure map, as a positive functional;
* `CStarAlgebra.scalarPart_nonneg_iff`, `CStarAlgebra.scalarPart_pos_iff`: the scalar part
  preserves and reflects positivity and strict positivity;
* `CStarAlgebra.norm_scalarPart`: taking the scalar part preserves norms;
* `CStarAlgebra.scalarPart_of_nonneg`: the scalar part of a positive element is its norm;
* `CStarAlgebra.norm_sum_of_nonneg_of_surjective`: if every element is a scalar multiple of the
  identity, the norm is additive on finite sums of positive elements.
-/

public section

noncomputable section

open scoped ComplexOrder

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If every element of the C*-algebra `A` is a unique scalar multiple of the identity, the
positive functional on `A` sending `algebraMap ℂ A c` to `c`. -/
def scalarPart (hA : Function.Bijective (algebraMap ℂ A)) : A →ₚ[ℂ] ℂ :=
  .ofClass (StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ A) hA).symm

variable (hA : Function.Bijective (algebraMap ℂ A))

/-- An element is its scalar part times the identity. -/
@[simp] theorem algebraMap_scalarPart (a : A) : algebraMap ℂ A (scalarPart hA a) = a :=
  (StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ A) hA).apply_symm_apply a

/-- The scalar part of a scalar is that scalar. -/
@[simp] theorem scalarPart_algebraMap (c : ℂ) : scalarPart hA (algebraMap ℂ A c) = c :=
  hA.1 (algebraMap_scalarPart hA _)

/-- An element is determined by its scalar part. -/
theorem scalarPart_injective : Function.Injective (scalarPart hA) :=
  Function.LeftInverse.injective (algebraMap_scalarPart hA)

/-- The scalar part of the identity is `1`. -/
@[simp] theorem scalarPart_one : scalarPart hA 1 = 1 := by
  rw [← map_one (algebraMap ℂ A), scalarPart_algebraMap]

/-- The scalar part is multiplicative. -/
@[simp] theorem scalarPart_mul (a b : A) :
    scalarPart hA (a * b) = scalarPart hA a * scalarPart hA b :=
  hA.1 (by simp only [map_mul, algebraMap_scalarPart])

/-- The scalar part vanishes only at zero. -/
@[simp] theorem scalarPart_eq_zero_iff {a : A} : scalarPart hA a = 0 ↔ a = 0 :=
  map_eq_zero_iff _ (scalarPart_injective hA)

/-- The scalar part is nonnegative exactly on nonnegative elements. -/
@[simp] theorem scalarPart_nonneg_iff {a : A} : 0 ≤ scalarPart hA a ↔ 0 ≤ a := by
  refine ⟨fun h => ?_, fun h => map_nonneg _ h⟩
  rw [← algebraMap_scalarPart hA a]
  exact map_nonneg (StarAlgHom.ofId ℂ A) h

/-- The scalar part is strictly positive exactly on nonzero nonnegative elements. -/
@[simp] theorem scalarPart_pos_iff {a : A} : 0 < scalarPart hA a ↔ 0 < a := by
  simp only [lt_iff_le_and_ne, scalarPart_nonneg_iff, ne_comm (a := (0 : ℂ)),
    ne_comm (a := (0 : A)), ne_eq, scalarPart_eq_zero_iff]

/-- Taking the scalar part preserves norms. -/
@[simp] theorem norm_scalarPart (a : A) : ‖scalarPart hA a‖ = ‖a‖ := by
  have := hA.1.nontrivial
  conv_rhs => rw [← algebraMap_scalarPart hA a, norm_algebraMap']

/-- The scalar part of a positive element is its norm. -/
theorem scalarPart_of_nonneg {a : A} (ha : 0 ≤ a) : scalarPart hA a = (‖a‖ : ℂ) := by
  rw [← norm_scalarPart hA a]
  exact (RCLike.norm_of_nonneg' (map_nonneg _ ha)).symm

/-- If every element of the C*-algebra `A` is a scalar multiple of the identity, then the norm is
additive on finite sums of positive elements. The algebra `A` may be zero. -/
theorem norm_sum_of_nonneg_of_surjective {ι : Type*} {s : Finset ι} {a : ι → A}
    (hA : Function.Surjective (algebraMap ℂ A)) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ‖∑ i ∈ s, a i‖ = ∑ i ∈ s, ‖a i‖ := by
  rcases subsingleton_or_nontrivial A with _ | _
  · simp [Subsingleton.elim _ (0 : A)]
  · have hA' : Function.Bijective (algebraMap ℂ A) := ⟨(algebraMap ℂ A).injective, hA⟩
    have h := map_sum (scalarPart hA') a s
    rw [scalarPart_of_nonneg hA' (Finset.sum_nonneg ha),
      Finset.sum_congr rfl fun i hi ↦ scalarPart_of_nonneg hA' (ha i hi)] at h
    exact_mod_cast h

end CStarAlgebra
