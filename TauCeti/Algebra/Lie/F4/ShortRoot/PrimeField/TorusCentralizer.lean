/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.Diagonal

/-!
# The centralizer of the short-root F₄ weight torus

Over an infinite field of characteristic two, a point of the short-root carrier centralizes
its weight torus exactly when its matrix is diagonal. Character separation first gives a
block-diagonal matrix, with a two-dimensional zero-weight block. The two distinguished
zero-weight vectors are brackets of opposite short simple-root vectors. Since the carrier
preserves the bracket and each nonzero-weight line, it preserves these two lines separately.
Thus the zero-weight block is diagonal too.

The bracket argument works over every commutative `𝔽₂`-algebra, including nonreduced ones.
The diagonal carrier points are the points of the weight torus, by
`TauCeti.F4ShortRoot.PrimeField.range_weightTorusPoints_eq_comap_diagonalTorus`, so over an
infinite field the weight torus is its own centralizer in the carrier points. No identification
with the pinned simply connected group scheme of type `F₄` is asserted.

## Main declarations

* `mem_centralizer_range_weightTorusPoints_iff_isDiag`: over an infinite field, a carrier point
  centralizes the weight torus exactly when its matrix is diagonal.
* `centralizer_range_weightTorusPoints_eq_comap_diagonalTorus`: the subgroup form.
* `centralizer_range_weightTorusPoints_eq_range`: over an infinite field, the weight torus is its
  own centralizer.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, §16.1 and §26.3.
* Character separation uses `TauCeti.weightChar_injective` from
  `TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic`.
-/

public section

open Matrix

namespace TauCeti.F4ShortRoot.PrimeField

open TauCeti.DynkinType

universe u v

variable {A : Type u} [CommRing A] [IsCancelMulZero A] [Algebra (ZMod 2) A]

/-- If distinct weights define distinct characters over the coefficient ring, a point of the
short-root carrier centralizes the weight torus exactly when its matrix is block diagonal for the
short-root weights. -/
theorem mem_centralizer_range_weightTorusPoints_iff_apply_eq_zero_of_weightChar_injective
    (hchar : Function.Injective
      (weightChar A : (Fin 4 → ℤ) → ((Fin 4 → Aˣ) →* Aˣ))) (g : points A) :
    g ∈ Subgroup.centralizer (Set.range (weightTorusPoints A)) ↔
      ∀ i j, f4ShortRootWeight i ≠ f4ShortRootWeight j →
        (((g : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) i j) = 0 := by
  rw [mem_centralizer_range_iff_apply_eq_zero_of_coe_eq_diagGL
    (fun s ↦ (coe_weightTorusPoints A s).trans ((F4ShortRoot.coe_weightTorusPoints A s).trans
      (UniversalEnvelopingAlgebra.kostantTorusMatrix_apply _ _ _ s))) g]
  refine forall₂_congr fun i j ↦ imp_congr_left ⟨fun ⟨s, hs⟩ h ↦ hs (by rw [h]), fun hij ↦ ?_⟩
  obtain ⟨s, hs⟩ := DFunLike.ne_iff.mp (hchar.ne hij)
  exact ⟨s, by simpa only [weightChar_apply] using hs⟩

/-- When distinct weights define distinct characters, the torus centralizer consists of
exactly the diagonal carrier points. -/
theorem mem_centralizer_range_weightTorusPoints_iff_isDiag_of_weightChar_injective
    (hchar : Function.Injective
      (weightChar A : (Fin 4 → ℤ) → ((Fin 4 → Aˣ) →* Aˣ))) (g : points A) :
    g ∈ Subgroup.centralizer (Set.range (weightTorusPoints A)) ↔
      ((g : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A).IsDiag := by
  rw [mem_centralizer_range_weightTorusPoints_iff_apply_eq_zero_of_weightChar_injective hchar]
  constructor
  · exact Matrix.isDiag_of_preserves_f4ShortRootBracket_of_weight_support _
      (preservesBracket_of_mem_points g.property)
  · intro h i j hij
    exact h (fun heq ↦ hij (congrArg f4ShortRootWeight heq))

variable {k : Type v} [Field k] [Algebra (ZMod 2) k] [Infinite k]

/-- Over an infinite field of characteristic two, a carrier point centralizes the weight
torus exactly when its matrix is diagonal. -/
@[simp]
theorem mem_centralizer_range_weightTorusPoints_iff_isDiag (g : points k) :
    g ∈ Subgroup.centralizer (Set.range (weightTorusPoints k)) ↔
      ((g : GL (Fin 26) k) : Matrix (Fin 26) (Fin 26) k).IsDiag :=
  mem_centralizer_range_weightTorusPoints_iff_isDiag_of_weightChar_injective
    weightChar_injective g

/-- Over an infinite field of characteristic two, the weight-torus centralizer is the inverse
image of the ambient diagonal torus in `GL₂₆`. This does not identify it with the weight torus. -/
theorem centralizer_range_weightTorusPoints_eq_comap_diagonalTorus :
    Subgroup.centralizer (Set.range (weightTorusPoints k)) =
      (diagonalTorus k 26).comap (points k).subtype := by
  ext g
  simp only [mem_centralizer_range_weightTorusPoints_iff_isDiag, Subgroup.mem_comap,
    Subgroup.subtype_apply, mem_diagonalTorus_iff]

variable (k) in
/-- **Over an infinite field of characteristic two, the weight torus of the short-root carrier is
its own centralizer** in the carrier points. -/
theorem centralizer_range_weightTorusPoints_eq_range :
    Subgroup.centralizer ((weightTorusPoints k).range : Set (points k)) =
      (weightTorusPoints k).range := by
  rw [MonoidHom.coe_range, centralizer_range_weightTorusPoints_eq_comap_diagonalTorus,
    range_weightTorusPoints_eq_comap_diagonalTorus]

end TauCeti.F4ShortRoot.PrimeField
