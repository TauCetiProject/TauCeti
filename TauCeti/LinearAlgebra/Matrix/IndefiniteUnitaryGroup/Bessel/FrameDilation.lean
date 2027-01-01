/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic

/-!
# Diagonal changes of basis for the split Bessel frame

Rescale the isotropic directions and their duals inversely, fix the positive middle space,
and rescale the negative line independently. For self-adjoint isotropic scales, this changes only
the parameter of the negative line in the split Hermitian form. The normalization is used in
`New.Filling.basisScale` of `New/Spanning/Unfolding/Setup.lean`
in [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open Matrix

namespace TauCeti

variable {R X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}

section Semiring

variable [Semiring R]

/-- The diagonal change of basis multiplying `eᵢ` by `d i.castSucc`, `eᵢ*` by its inverse,
`z` by `d (Fin.last r)`, and each positive middle vector by `1`. -/
def besselFrameDilation (d : Fin (r + 1) → Rˣ) : GL (BesselIndex r X) R :=
  GeneralLinearGroup.diagonal (Sum.elim (fun i ↦ d i.castSucc)
    (Sum.elim (Sum.elim (fun _ ↦ 1) (fun _ ↦ d (Fin.last r))) (fun i ↦ (d i.castSucc)⁻¹)))

/-- The matrix of the frame dilation is diagonal with the prescribed scales. -/
theorem besselFrameDilation_coe (d : Fin (r + 1) → Rˣ) :
    (besselFrameDilation (X := X) d : Matrix (BesselIndex r X) (BesselIndex r X) R) =
      diagonal (Sum.elim (fun i ↦ (d i.castSucc : R))
        (Sum.elim (Sum.elim (fun _ ↦ 1) (fun _ ↦ (d (Fin.last r) : R)))
          (fun i ↦ ((d i.castSucc)⁻¹ : Rˣ)))) := by
  rw [besselFrameDilation, GeneralLinearGroup.coe_diagonal_apply]
  congr 1
  funext i
  rcases i with _ | ((_ | _) | _) <;> simp only [Sum.elim_inl, Sum.elim_inr, Units.val_one]

/-- The frame dilation with all scales equal to one is the identity. -/
@[simp] theorem besselFrameDilation_one :
    besselFrameDilation (X := X) (fun _ : Fin (r + 1) ↦ (1 : Rˣ)) = 1 := by
  rw [besselFrameDilation, ← map_one (GeneralLinearGroup.diagonal (n := BesselIndex r X) (R := R))]
  congr 1
  ext (i | (i | _) | i) <;> simp

/-- Inverting the frame dilation inverts the scales at each frame vector. -/
@[simp] theorem besselFrameDilation_inv (d : Fin (r + 1) → Rˣ) :
    (besselFrameDilation (X := X) d)⁻¹ = besselFrameDilation (fun a ↦ (d a)⁻¹) := by
  rw [besselFrameDilation, ← map_inv, besselFrameDilation]
  congr 1
  ext (i | (i | _) | i) <;> simp

end Semiring

/-- Right multiplication by the frame dilation scales each frame column by its frame scale. -/
@[simp] theorem mul_besselFrameDilation_apply {m : Type*} [Semiring R] (d : Fin (r + 1) → Rˣ)
    (A : Matrix m (BesselIndex r X) R) (i : m) (j : Fin (r + 1)) :
    (A * (besselFrameDilation (X := X) d : Matrix (BesselIndex r X) (BesselIndex r X) R)) i
        (besselFrame j) = A i (besselFrame j) * d j := by
  rw [besselFrameDilation_coe, mul_diagonal]
  induction j using Fin.lastCases <;> simp [BesselIndex.z]

section Ring

variable [Ring R] [StarRing R]

/-- When the isotropic scales are self-adjoint, pulling back the split form along the dilation
changes only the negative-line coefficient, multiplying it by the starred scale on the left
and by the scale on the right. -/
theorem besselFrameDilation_conjTranspose_mul_mul
    (d : Fin (r + 1) → Rˣ) (hd : ∀ i : Fin r, star (d i.castSucc : R) = d i.castSucc) (N : R) :
    (besselFrameDilation (X := X) d : Matrix (BesselIndex r X) (BesselIndex r X) R)ᴴ *
        splitGram r (middleGram (κ := X) N) *
        (besselFrameDilation (X := X) d : Matrix (BesselIndex r X) (BesselIndex r X) R) =
      splitGram r (middleGram (star (d (Fin.last r) : R) * N * d (Fin.last r))) := by
  have hdi (i : Fin r) : star ((↑((d i.castSucc)⁻¹) : R)) = ↑((d i.castSucc)⁻¹) := by
    -- Move self-adjointness to `Rˣ` so that `star_inv` applies.
    have hunit : star (d i.castSucc) = d i.castSucc :=
      Units.ext (by simpa only [Units.coe_star] using hd i)
    rw [← Units.coe_star, star_inv, hunit]
  rw [besselFrameDilation_coe, diagonal_conjTranspose]
  ext (i | (i | ⟨⟩) | i) (j | (j | ⟨⟩) | j) <;>
    simp +contextual [mul_diagonal, diagonal_mul, hd, hdi, Matrix.one_apply, mul_ite, ite_mul]

end Ring

section CommRing

variable [CommRing R] [StarRing R]

/-- A diagonal change of frame by `besselFrameDilation d` preserves membership in the partial
unitriangular subgroup `partialUnitriangularSubgroup r _ l`. -/
@[simp high]
theorem frameEquiv_besselFrameDilation_mem_partialUnitriangularSubgroup_iff
    {T T' : Matrix (X ⊕ Unit) (X ⊕ Unit) R} {d : Fin (r + 1) → Rˣ} {l : ℕ}
    (h : star (besselFrameDilation (X := X) d : Matrix (BesselIndex r X) (BesselIndex r X) R) *
        splitGram r T *
        (besselFrameDilation (X := X) d : Matrix (BesselIndex r X) (BesselIndex r X) R) =
      splitGram r T')
    {g : unitaryGroupOf (splitGram r T)} :
    unitaryGroupOf.frameEquiv h g ∈ partialUnitriangularSubgroup r T' l ↔
      g ∈ partialUnitriangularSubgroup r T l :=
  frameEquiv_diagonal_mem_partialUnitriangularSubgroup_iff h

end CommRing

end TauCeti
