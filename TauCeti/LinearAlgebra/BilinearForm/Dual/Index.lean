/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# The index of an integral lattice in its dual

Let `B` be a bilinear form on a rational vector space `V`, and `N` a full `ℤ`-lattice in `V` on
which `B` is integral, so that `N` lies in its dual lattice `B.dualSubmodule N`. The index of `N`
in its dual is the absolute value of the Gram determinant `det (B (b i) (b j))` of any `ℤ`-basis
`b` of `N`. No symmetry or alternation of `B` is needed, and the index is reported as `0`
(infinite) exactly when `B` is degenerate.

For nondegenerate `B` the pairing identifies the dual lattice with the integer linear dual of `N`
(`LinearMap.BilinForm.dualSubmoduleEquivDual`). Under this identification the inclusion of `N`
becomes the map `x ↦ B x ·`, whose matrix in `b` and its dual basis is the transposed Gram matrix,
and the index of the image of a map between free abelian groups of the same finite rank is the
absolute value of its determinant (`LinearMap.index_range_eq_natAbs_det_toMatrix`). For
degenerate `B` the dual lattice contains every rational multiple of a nonzero radical vector,
which no lattice of finite index in it can contain.

## Main results

* `LinearMap.BilinForm.relIndex_dualSubmodule_eq_abs_det`: `[N^# : N] = |det (B (b i) (b j))|`.
* `LinearMap.BilinForm.relIndex_dualSubmodule_eq_zero`: the index is infinite when a nonzero
  vector pairs to zero with `N`.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The nondegenerate case of `relIndex_dualSubmodule_eq_abs_det`, where the pairing identifies
the dual lattice with `Dual ℤ N`. -/
private theorem relIndex_dualSubmodule_eq_abs_det_of_nondegenerate (B : LinearMap.BilinForm ℚ V)
    (hB : B.Nondegenerate) {N : Submodule ℤ V} [N.IsFullLattice ℚ] (hN : N ≤ B.dualSubmodule N)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ N) :
    (N.toAddSubgroup.relIndex (B.dualSubmodule N).toAddSubgroup : ℚ) =
      |(Matrix.of fun i j ↦ B (b i) (b j)).det| := by
  let e := B.dualSubmoduleEquivDual hB N
  let f : N →ₗ[ℤ] Dual ℤ N := e.toLinearMap ∘ₗ Submodule.inclusion hN
  -- Transport the index along the identification of the dual lattice with `Dual ℤ N`.
  have hidx : N.toAddSubgroup.relIndex (B.dualSubmodule N).toAddSubgroup =
      (LinearMap.range f).toAddSubgroup.index := by
    rw [LinearMap.range_comp, Submodule.range_inclusion, Submodule.map_toAddSubgroup,
      AddSubgroup.relIndex]
    exact (AddSubgroup.index_map_equiv _ e.toAddEquiv).symm
  -- The matrix of `f` in `b` and its dual basis is the transposed integral Gram matrix.
  have hentry (i j : ι) : ((LinearMap.toMatrix b b.dualBasis f i j : ℤ) : ℚ) = B (b j) (b i) := by
    rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e,
      dualSubmoduleEquivDual_apply, dualSubmoduleToDual_apply_apply]
    exact B.dualSubmodulePairing_spec (R := ℤ) _ _
  have hmat : (Int.castRingHom ℚ).mapMatrix (LinearMap.toMatrix b b.dualBasis f) =
      (Matrix.of fun i j ↦ B (b i) (b j)).transpose := by
    ext i j
    simp [hentry]
  rw [hidx, LinearMap.index_range_eq_natAbs_det_toMatrix b b.dualBasis f, Nat.cast_natAbs,
    Int.cast_abs, ← Matrix.det_transpose (Matrix.of _), ← hmat, ← RingHom.map_det,
    Int.coe_castRingHom]

/-- **A lattice has infinite index in its dual when a nonzero vector pairs to zero with it.** If
`N` is a full `ℤ`-lattice in a rational vector space and a nonzero vector `x` satisfies
`B x y = 0` for every `y ∈ N`, then the index of `N` in `B.dualSubmodule N` is `0` (infinite):
every rational multiple of `x` lies in the dual, while the lattice has integral coordinates. -/
theorem relIndex_dualSubmodule_eq_zero (B : LinearMap.BilinForm ℚ V)
    {N : Submodule ℤ V} [N.IsFullLattice ℚ] {x : V} (hx : x ≠ 0) (hxN : ∀ y ∈ N, B x y = 0) :
    N.toAddSubgroup.relIndex (B.dualSubmodule N).toAddSubgroup = 0 := by
  by_contra hk
  -- A finite index `k` would put `q • x = k • ((q / k) • x)` in `N` for every rational `q`.
  have hmem (q : ℚ) : q • x ∈ N := by
    have hy : ((N.toAddSubgroup.relIndex (B.dualSubmodule N).toAddSubgroup : ℚ)⁻¹ * q) • x ∈
        B.dualSubmodule N := fun y hy ↦ by simp [hxN y hy]
    have h := AddSubgroup.mem_addSubgroupOf.mp
      ((N.toAddSubgroup.addSubgroupOf (B.dualSubmodule N).toAddSubgroup).nsmul_index_mem ⟨_, hy⟩)
    rwa [← AddSubgroup.relIndex, AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr hk), one_mul] at h
  -- But lattice vectors have integral coordinates in a lattice basis, unlike `(2 c)⁻¹ • x`
  -- where `c ≠ 0` is a coordinate of `x`.
  have := Submodule.IsLattice.free ℚ N
  let b := Module.Free.chooseBasis ℤ N
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ((b.extendOfIsFullLattice ℚ).repr.map_ne_zero_iff.mpr hx)
  rw [Finsupp.coe_zero, Pi.zero_apply] at hi
  have h := b.extendOfIsFullLattice_repr_coe ℚ
    ⟨_, hmem (2 * (b.extendOfIsFullLattice ℚ).repr x i)⁻¹⟩ i
  generalize b.repr _ i = m at h
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, eq_intCast] at h
  have h2 : (2 * m : ℤ) = 1 := by
    have : (2 : ℚ) * m = 1 := by
      rw [← h]
      field_simp
    exact_mod_cast this
  omega

/-- **The index of an integral lattice in its dual is the absolute value of its Gram
determinant.** If `N` is a full `ℤ`-lattice in a rational vector space lying in its dual lattice
for `B`, then for every `ℤ`-basis `b` of `N` the index of `N` in `B.dualSubmodule N` is
`|det (B (b i) (b j))|`. For degenerate `B` both sides vanish. -/
theorem relIndex_dualSubmodule_eq_abs_det (B : LinearMap.BilinForm ℚ V)
    {N : Submodule ℤ V} [N.IsFullLattice ℚ] (hN : N ≤ B.dualSubmodule N)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ N) :
    (N.toAddSubgroup.relIndex (B.dualSubmodule N).toAddSubgroup : ℚ) =
      |(Matrix.of fun i j ↦ B (b i) (b j)).det| := by
  let bQ := b.extendOfIsFullLattice ℚ
  have hG : LinearMap.BilinForm.toMatrix bQ B = Matrix.of fun i j ↦ B (b i) (b j) := by
    ext i j
    simp [bQ, LinearMap.BilinForm.toMatrix_apply]
  by_cases hdet : (Matrix.of fun i j ↦ B (b i) (b j)).det = 0
  · -- A nonzero vector of the left radical of the Gram matrix pairs to zero with the lattice.
    rw [← hG] at hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hx : bQ.equivFun.symm v ≠ 0 := bQ.equivFun.symm.map_ne_zero_iff.mpr hv0
    have hxB : B (bQ.equivFun.symm v) = 0 := bQ.ext fun j ↦ by
      simpa [Basis.equivFun_symm_apply, Matrix.vecMul, dotProduct,
        LinearMap.BilinForm.toMatrix_apply] using congrFun hv j
    rw [← hG, hdet, abs_zero, Nat.cast_eq_zero]
    exact relIndex_dualSubmodule_eq_zero B hx fun y _ ↦ by rw [hxB, LinearMap.zero_apply]
  · rw [← hG] at hdet
    exact relIndex_dualSubmodule_eq_abs_det_of_nondegenerate B
      ((nondegenerate_iff_det_ne_zero bQ).mpr hdet) hN b

end LinearMap.BilinForm
