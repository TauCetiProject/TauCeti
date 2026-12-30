/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.HodgeStar
public import TauCeti.LinearAlgebra.Matrix.Dual.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal
public import TauCeti.RepresentationTheory.ExteriorPower

/-!
# The Hodge star of `Rⁿ` as an intertwiner of the special orthogonal group

Let `R` be a nontrivial commutative ring. This file specializes the linear Hodge star to the
module `Rⁿ` with the dot product as its form and the volume in which the standard basis, in its
given order, has volume one. For `k + l = n` it is an `R`-linear equivalence `⋀ᵏ Rⁿ ≃ ⋀ˡ Rⁿ`,
characterized by `α ∧ ⋆β = ⟨α, β⟩ vol`. No conjugation occurs, over the complex numbers either.

The Hodge star intertwines the actions of the orthogonal group up to the determinant. In
particular it commutes with the special orthogonal group.

## Main definitions

* `TauCeti.stdHodgeStar`: the Hodge star of `Rⁿ`.
* `TauCeti.specialOrthogonalHodgeStar`: the Hodge star as an equivalence between the exterior
  powers of the standard representation of the special orthogonal group.

## Main results

* `TauCeti.wedgePairing_stdHodgeStar`: `α ∧ ⋆β = ⟨α, β⟩ vol`.
* `TauCeti.stdHodgeStar_stdHodgeStar`: `⋆⋆ = (-1) ^ (k * l)` on `⋀ᵏ Rⁿ`.
* `TauCeti.stdHodgeStar_exteriorPower_stdOrthogonalRep`: `⋆(g x) = det g • g (⋆x)` for orthogonal
  `g`.
-/

public section

noncomputable section

open Matrix Module exteriorPower

universe u

namespace TauCeti

variable (R : Type u) [CommRing R] [Nontrivial R] {n k l : ℕ}

/-- **The Hodge star of `Rⁿ`**: the `R`-linear equivalence `⋀ᵏ Rⁿ ≃ ⋀ˡ Rⁿ`, for `k + l = n`,
attached to the dot product and to the volume of the standard basis. -/
def stdHodgeStar (hkl : k + l = n) : ⋀[R]^k (Fin n → R) ≃ₗ[R] ⋀[R]^l (Fin n → R) :=
  exteriorPower.hodgeStar (dotProductBilin R R)
    (dotProductBilin_isPerfPair R (Fin n)).bijective_left
    (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv (hkl.trans (finrank_fin_fun R).symm)

/-- `stdHodgeStar` is Mathlib's Hodge star for the dot product and the trivialisation of the top
exterior power given by the standard basis. -/
theorem stdHodgeStar_def (hkl : k + l = n) :
    stdHodgeStar R hkl = exteriorPower.hodgeStar (dotProductBilin R R)
      (dotProductBilin_isPerfPair R (Fin n)).bijective_left
      (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv (hkl.trans (finrank_fin_fun R).symm) :=
  (rfl)

/-- The dot product has discriminant one with respect to the volume of the standard basis. -/
theorem discr_dotProductBilin :
    LinearMap.BilinForm.discr (dotProductBilin R R)
      (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv = 1 := by
  have h := LinearMap.BilinForm.discr_mul_vol_topVector_mul_vol_topVector (dotProductBilin R R)
    (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv (Pi.basisFun R (Fin n))
    (Pi.basisFun R (Fin n)) fun i ↦ (Pi.basisFun R (Fin n)).ext fun j ↦ by
      simp [Pi.single_apply, eq_comm]
  simpa using h

/-- **The square of the Hodge star of `Rⁿ`** is `(-1) ^ (k * l)` on `⋀ᵏ Rⁿ`, for `k + l = n`. -/
theorem stdHodgeStar_stdHodgeStar (hkl : k + l = n) (hlk : l + k = n) (x : ⋀[R]^k (Fin n → R)) :
    stdHodgeStar R hlk (stdHodgeStar R hkl x) = (-1 : R) ^ (k * l) • x := by
  have h := discr_smul_hodgeStar_hodgeStar (dotProductBilin R R)
    (dotProductBilin_isPerfPair R (Fin n)).bijective_left
    (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv isSymm_dotProductBilin
    (hkl.trans (finrank_fin_fun R).symm) (hlk.trans (finrank_fin_fun R).symm) x
  rwa [discr_dotProductBilin, one_smul] at h

/-- **The characterization of the Hodge star of `Rⁿ`**: `α ∧ ⋆β = ⟨α, β⟩ vol`, where `⟨·, ·⟩` is the
bilinear form induced by the dot product on `⋀ᵏ Rⁿ` and `vol` is the wedge of the standard basis. -/
theorem wedgePairing_stdHodgeStar (hkl : k + l = n) (x y : ⋀[R]^k (Fin n → R)) :
    wedgePairing (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv
        (hkl.trans (finrank_fin_fun R).symm) x (stdHodgeStar R hkl y) =
      LinearMap.BilinForm.exteriorPower (dotProductBilin R R) k x y := by
  rw [← discr_mul_wedgePairing_hodgeStar (dotProductBilin R R)
    (dotProductBilin_isPerfPair R (Fin n)).bijective_left
    (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv, discr_dotProductBilin, one_mul,
    stdHodgeStar_def]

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

/-- The underlying map of `specialOrthogonalHodgeStar` is the Hodge star. -/
@[simp]
theorem specialOrthogonalHodgeStar_apply (hkl : k + l = n) (x : ⋀[R]^k (Fin n → R)) :
    specialOrthogonalHodgeStar R hkl x = stdHodgeStar R hkl x :=
  (rfl)

end TauCeti
