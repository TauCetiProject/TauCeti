/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.HodgeStar
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal
public import TauCeti.RepresentationTheory.ExteriorPower

/-!
# The Hodge star of `Rⁿ` as an intertwiner of the special orthogonal group

Let `R` be a nontrivial commutative ring. For `k + l = n` the Hodge star `TauCeti.stdHodgeStar` of
`Rⁿ`, for the dot product and the volume of the standard basis, is an `R`-linear equivalence
`⋀ᵏ Rⁿ ≃ ⋀ˡ Rⁿ`. It intertwines the actions of the orthogonal group up to the determinant. In
particular it commutes with the special orthogonal group.

## Main definitions

* `TauCeti.specialOrthogonalHodgeStar`: the Hodge star as an equivalence between the exterior
  powers of the standard representation of the special orthogonal group.

## Main results

* `TauCeti.stdHodgeStar_exteriorPower_stdOrthogonalRep`: `⋆(g x) = det g • g (⋆x)` for orthogonal
  `g`.
-/

public section

noncomputable section

open Matrix Module exteriorPower

universe u

namespace TauCeti

variable (R : Type u) [CommRing R] [Nontrivial R] {n k l : ℕ}

/-- **The Hodge star commutes with the orthogonal group up to the determinant**:
`⋆(g x) = det g • g (⋆x)` for `g` in the orthogonal group. -/
theorem stdHodgeStar_exteriorPower_stdOrthogonalRep (hkl : k + l = n)
    (g : Matrix.orthogonalGroup (Fin n) R) (x : ⋀[R]^k (Fin n → R)) :
    stdHodgeStar R hkl ((stdOrthogonalRep R n).exteriorPower k g x) =
      (g : Matrix (Fin n) (Fin n) R).det •
        (stdOrthogonalRep R n).exteriorPower l g (stdHodgeStar R hkl x) := by
  have hg : BilinForm.IsIsometry (dotProductBilin R R) (stdOrthogonalRep R n g) :=
    BilinForm.isIsometry_iff.mpr fun v w ↦ by
      simpa only [dotProductBilin_apply_apply] using
        stdOrthogonalRep_dotProduct_stdOrthogonalRep R n g v w
  have hdet : LinearMap.det (stdOrthogonalRep R n g) = (g : Matrix (Fin n) (Fin n) R).det := by
    rw [stdOrthogonalRep_apply, Matrix.det_mulVecLin]
  rw [Representation.exteriorPower_apply, Representation.exteriorPower_apply, stdHodgeStar_def,
    hodgeStar_map_of_isIsometry _ _ hg, hdet]

/-- **The Hodge star commutes with the special orthogonal group.** -/
theorem stdHodgeStar_exteriorPower_stdSpecialOrthogonalRep (hkl : k + l = n)
    (g : Matrix.specialOrthogonalGroup (Fin n) R) (x : ⋀[R]^k (Fin n → R)) :
    stdHodgeStar R hkl ((stdSpecialOrthogonalRep R n).exteriorPower k g x) =
      (stdSpecialOrthogonalRep R n).exteriorPower l g (stdHodgeStar R hkl x) := by
  have hρ (d : ℕ) : (stdSpecialOrthogonalRep R n).exteriorPower d g =
      (stdOrthogonalRep R n).exteriorPower d (specialOrthogonalGroup.toOrthogonalGroup g) := by
    simp
  rw [hρ, hρ, stdHodgeStar_exteriorPower_stdOrthogonalRep,
    specialOrthogonalGroup.coe_toOrthogonalGroup, (mem_specialOrthogonalGroup_iff.mp g.property).2,
    one_smul]

/-- The Hodge star as an equivalence, for `k + l = n`, between the `k`-th and the `l`-th exterior
power of the standard representation of the special orthogonal group. -/
def specialOrthogonalHodgeStar (hkl : k + l = n) :
    ((stdSpecialOrthogonalRep R n).exteriorPower k).Equiv
      ((stdSpecialOrthogonalRep R n).exteriorPower l) :=
  .mk (stdHodgeStar R hkl) fun g ↦
    LinearMap.ext (stdHodgeStar_exteriorPower_stdSpecialOrthogonalRep R hkl g)

/-- The underlying linear equivalence of `specialOrthogonalHodgeStar` is the Hodge star. -/
@[simp]
theorem specialOrthogonalHodgeStar_toLinearEquiv (hkl : k + l = n) :
    (specialOrthogonalHodgeStar R hkl).toLinearEquiv = stdHodgeStar R hkl :=
  (rfl)

/-- The underlying map of `specialOrthogonalHodgeStar` is the Hodge star. -/
@[simp]
theorem specialOrthogonalHodgeStar_apply (hkl : k + l = n) (x : ⋀[R]^k (Fin n → R)) :
    specialOrthogonalHodgeStar R hkl x = stdHodgeStar R hkl x :=
  (rfl)

end TauCeti
