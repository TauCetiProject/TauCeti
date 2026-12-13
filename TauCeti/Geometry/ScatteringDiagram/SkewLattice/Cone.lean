/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.PositiveDegrees.Cone
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.AdaptedBasis

import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# The positive cone of an adapted basis

For an adapted basis `B` of a `TauCeti.SkewLatticeDatum`, the unfrozen basis rays `1 ⊗ₜ e_i`
span a lattice-rational cone `B.posCone` in `ℝ ⊗[ℤ] N`. Its lattice points are precisely the
positive monoid `N_B^+`, so the adapted-basis degree and any positive degree on the cone
(`PositiveDegrees.ofCone`) have the same allowed monoid.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SkewLatticeDatum.AdaptedBasis

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  {d : SkewLatticeDatum N} {I : Type*} (B : d.AdaptedBasis I)

/-- The rational cone in `ℝ ⊗[ℤ] N` spanned by the unfrozen basis rays `1 ⊗ₜ B.basis i`. -/
def posCone : PointedCone ℝ (ℝ ⊗[ℤ] N) :=
  PointedCone.hull ℝ ((fun i ↦ (1 ⊗ₜ[ℤ] B.basis i : ℝ ⊗[ℤ] N)) '' B.unfrozenIndex)

/-- `B.posCone` is the cone hull of the unfrozen basis rays `1 ⊗ₜ B.basis i`. -/
theorem posCone_def :
    B.posCone = PointedCone.hull ℝ ((fun i ↦ (1 ⊗ₜ[ℤ] B.basis i : ℝ ⊗[ℤ] N)) '' B.unfrozenIndex) :=
  (rfl)

/-- Coordinates of points in `B.posCone` with respect to `B.basis.baseChange ℝ`. -/
theorem mem_posCone_iff {v : ℝ ⊗[ℤ] N} :
    v ∈ B.posCone ↔
      (∀ i, 0 ≤ (B.basis.baseChange ℝ).repr v i) ∧
        (∀ i, i ∉ B.unfrozenIndex → (B.basis.baseChange ℝ).repr v i = 0) := by
  have himg : ((fun i ↦ (1 ⊗ₜ[ℤ] B.basis i : ℝ ⊗[ℤ] N)) '' B.unfrozenIndex) =
      (B.basis.baseChange ℝ) '' B.unfrozenIndex := by
    ext w
    simp [Module.Basis.baseChange_apply]
  rw [posCone_def, himg, PointedCone.mem_hull_image_iff_linearCombination]
  constructor
  · rintro ⟨c, hcA, hc0, rfl⟩
    have hrepr : (B.basis.baseChange ℝ).repr
        (Finsupp.linearCombination ℝ (B.basis.baseChange ℝ) c) = c :=
      (B.basis.baseChange ℝ).repr_linearCombination c
    rw [hrepr]
    exact ⟨hc0, fun i hi ↦ Finsupp.notMem_support_iff.mp fun his ↦
      hi ((Finsupp.mem_supported _ _).1 hcA his)⟩
  · rintro ⟨h0, hzero⟩
    refine ⟨(B.basis.baseChange ℝ).repr v, (Finsupp.mem_supported _ _).2 fun i hi ↦ ?_,
      h0, (B.basis.baseChange ℝ).linearCombination_repr v⟩
    exact by_contra fun hnot ↦ Finsupp.mem_support_iff.mp hi (hzero i hnot)

/-- The positive cone `B.posCone` is lattice rational for `n ↦ 1 ⊗ₜ n`. -/
theorem isLatticeRational_posCone :
    TauCeti.Toric.IsLatticeRational (TensorProduct.mk ℤ ℝ N 1).toAddMonoidHom B.posCone := by
  classical
  have := B.finite_index
  rw [TauCeti.Toric.isLatticeRational_iff]
  refine ⟨(Set.toFinite B.unfrozenIndex).toFinset.image B.basis, ?_⟩
  rw [posCone_def]
  congr 1
  ext v
  simp

/-- `B.posMonoid` consists precisely of the lattice points of `B.posCone`. -/
theorem posMonoid_eq_comap_posCone :
    B.posMonoid = B.posCone.toAddSubmonoid.comap (TensorProduct.mk ℤ ℝ N 1).toAddMonoidHom := by
  ext n
  rw [AddSubmonoid.mem_comap, Submodule.mem_toAddSubmonoid, LinearMap.toAddMonoidHom_coe,
    TensorProduct.mk_apply, B.mem_posMonoid_iff, B.mem_posCone_iff]
  simp [Module.Basis.baseChange_repr_tmul]

/-- `B.positiveDegrees` and `PositiveDegrees.ofCone` on `B.posCone` share the same allowed
monoid. -/
theorem positiveDegrees_monoid_eq_ofCone (δ : N →+ ℤ)
    (hδ : ∀ {n}, (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) ∈ B.posCone → n ≠ 0 → 0 < δ n) :
    B.positiveDegrees.monoid =
      (PositiveDegrees.ofCone B.isLatticeRational_posCone
        Toric.isIntegralLattice_mk_one δ hδ).monoid := by
  rw [positiveDegrees_monoid, B.posMonoid_eq_comap_posCone]
  exact (PositiveDegrees.ofCone_monoid _ _ _ _).symm

end TauCeti.SkewLatticeDatum.AdaptedBasis
