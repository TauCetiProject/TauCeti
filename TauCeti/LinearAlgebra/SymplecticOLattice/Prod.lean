/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.Plane
public import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.GroupTheory.Index.Pi

/-!
# Orthogonal sums of symplectic lattices

Two symplectic `O`-lattices `L₁ ⊆ V₁` and `L₂ ⊆ V₂` give the symplectic `O`-lattice
`L₁ ⊕ L₂ ⊆ V₁ × V₂`, with the block-diagonal pairing and the diagonal order action
(`SymplecticOLattice.prod`). Its dual is the product of the duals
(`SymplecticOLattice.dual_prod`), so dual indices multiply (`SymplecticOLattice.dualIndex_prod`).

Orthogonal sums of planes give symplectic lattices of every polarization type. The rank-four
lattice `⟨e₁, f₁⟩ = 1`, `⟨e₂, f₂⟩ = d` is not self-dual for `|d| ≠ 1`: its dual index is `d²`
(`SymplecticOLattice.dualIndex_plane_one_prod_plane`).

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1.
-/

public section

noncomputable section

namespace TauCeti.SymplecticOLattice

variable {O V₁ V₂ : Type*} [Ring O] [StarRing O] [AddCommGroup V₁] [Module ℚ V₁] [Module O V₁]
  [AddCommGroup V₂] [Module ℚ V₂] [Module O V₂]
  (L₁ : SymplecticOLattice O V₁) (L₂ : SymplecticOLattice O V₂)

/-- The orthogonal sum of two symplectic `O`-lattices, with the block-diagonal pairing. -/
def prod : SymplecticOLattice O (V₁ × V₂) where
  toSubmodule := L₁.toSubmodule.prod L₂.toSubmodule
  isFullLattice := by
    have := L₁.isFullLattice
    have := L₂.isFullLattice
    exact Submodule.IsFullLattice.prod (A := ℚ) (L₁.toSubmodule.restrictScalars ℤ)
      (L₂.toSubmodule.restrictScalars ℤ)
  pairing := L₁.pairing.prod L₂.pairing
  isAlt := LinearMap.BilinForm.isAlt_prod_iff.mpr ⟨L₁.isAlt, L₂.isAlt⟩
  nondegenerate := LinearMap.BilinForm.nondegenerate_prod_iff.mpr
    ⟨L₁.nondegenerate, L₂.nondegenerate⟩
  integral x hx y hy := by
    rw [LinearMap.BilinForm.prod_apply]
    exact add_mem (L₁.integral _ hx.1 _ hy.1) (L₂.integral _ hx.2 _ hy.2)
  adjoint a x y := by
    simp only [LinearMap.BilinForm.prod_apply, Prod.smul_fst, Prod.smul_snd, L₁.adjoint,
      L₂.adjoint]

/-- The orthogonal sum is the product of the two lattices. -/
@[simp]
theorem toSubmodule_prod :
    (L₁.prod L₂).toSubmodule = L₁.toSubmodule.prod L₂.toSubmodule :=
  (rfl)

/-- The pairing of the orthogonal sum is the block-diagonal pairing. -/
@[simp]
theorem pairing_prod : (L₁.prod L₂).pairing = L₁.pairing.prod L₂.pairing :=
  (rfl)

/-- **The dual of an orthogonal sum is the product of the duals.** -/
@[simp]
theorem dual_prod : (L₁.prod L₂).dual = L₁.dual.prod L₂.dual := by
  ext x
  simp only [mem_dual, toSubmodule_prod, Submodule.mem_prod, pairing_prod,
    LinearMap.BilinForm.prod_apply, Prod.forall]
  constructor
  · intro h
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · simpa using h y 0 ⟨hy, zero_mem _⟩
    · simpa using h 0 y ⟨zero_mem _, hy⟩
  · rintro ⟨h₁, h₂⟩ y₁ y₂ ⟨hy₁, hy₂⟩
    exact add_mem (h₁ y₁ hy₁) (h₂ y₂ hy₂)

/-- The underlying integral lattice of the orthogonal sum is the product of the two. -/
@[simp]
theorem lattice_prod : (L₁.prod L₂).lattice = L₁.lattice.prod L₂.lattice := by
  ext
  simp

/-- **Dual indices multiply in orthogonal sums.** -/
@[simp]
theorem dualIndex_prod : (L₁.prod L₂).dualIndex = L₁.dualIndex * L₂.dualIndex := by
  rw [dualIndex_def, dualIndex_def, dualIndex_def, dual_prod, lattice_prod,
    ← AddSubgroup.relIndex_prod]
  -- Taking the underlying additive subgroup commutes with products of submodules.
  rfl

/-- The rank-four symplectic lattice with blocks of weights `1` and `d` has dual index `d²`. -/
theorem dualIndex_plane_one_prod_plane (d : ℤ) (hd : d ≠ 0) :
    ((plane 1 one_ne_zero).prod (plane d hd)).dualIndex = d.natAbs ^ 2 := by
  simp

end TauCeti.SymplecticOLattice
