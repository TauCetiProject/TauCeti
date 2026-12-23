/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Rigidified.Basic

import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Rigidified lattices of invertible matrices

Let `B → K` be an injective map and `B → C` a map of commutative rings. An invertible matrix `g`
over `K` gives the rigidified lattice
`TauCeti.RigidifiedLattice.ofGL B C g`: the lattice `g • B^ι` spanned by the columns of `g`,
trivialized over `C` by their reductions. The matrix `g` lifts this trivialization.

If `B → C` is surjective with kernel in the Jacobson radical of `B`, Nakayama's lemma shows that the
columns of any lift of a trivialization generate the lattice, so every rigidified lattice arises in
this way. The matrices giving the same rigidified lattice differ by the congruence subgroup of
`GL ι B`, the kernel of `GL ι B → GL ι C`. Hence rigidified lattices are the cosets of `GL ι K`
modulo the congruence subgroup, and, when `K` is a localization of `B`, a lattice has a
rigidification exactly when it is free.

## Main definitions

* `TauCeti.RigidifiedLattice.ofGL B C g`: the rigidified lattice of `g : GL ι K`.

## Main results

* `TauCeti.RigidifiedLattice.IsLift.span_range_col`: the columns of a lift generate the lattice.
* `TauCeti.RigidifiedLattice.isLift_coe_iff`: `g` lifts the trivialization of `x` exactly when `x`
  is the rigidified lattice of `g`.
* `TauCeti.RigidifiedLattice.ofGL_surjective`: every rigidified lattice comes from `GL ι K`.
* `TauCeti.RigidifiedLattice.ofGL_eq_ofGL_iff`: two matrices give the same rigidified lattice
  exactly when they differ by the congruence subgroup.
* `TauCeti.RigidifiedLattice.exists_lattice_eq_iff_free`: when `K` is a localization of `B`, a
  lattice has a rigidification exactly when it is free.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open Matrix MulOpposite
open scoped TensorProduct

namespace TauCeti.RigidifiedLattice

variable {B K C ι : Type*} [CommRing B] [CommRing K] [CommRing C] [Algebra B K] [Algebra B C]

section Frame

variable [DecidableEq ι] {x : RigidifiedLattice B K C ι} {g : Matrix ι ι K}

/-- **Lifts of trivializations are frames.** If `B → C` is surjective and its kernel lies in the
Jacobson radical of `B`, the columns of a lift of the trivialization of `x` generate the lattice of
`x` over `B`. -/
theorem IsLift.span_range_col [Finite ι] (hg : x.IsLift g)
    (hC : Function.Surjective (algebraMap B C))
    (hker : RingHom.ker (algebraMap B C) ≤ Ring.jacobson B) :
    Submodule.span B (Set.range g.col) = x.lattice.toSubmodule := by
  cases nonempty_fintype ι
  let u (j : ι) : x.lattice.toSubmodule := ⟨g.col j, hg.col_mem j⟩
  -- By Nakayama's lemma it suffices that the classes of the `u j` generate the reduction.
  have htop : (⊤ : Submodule B x.lattice.toSubmodule) ≤ Submodule.span B (Set.range u) := by
    refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hker fun v _ ↦ ?_
    obtain ⟨c, hc⟩ := x.triv.surjective (1 ⊗ₜ v)
    choose b hb using fun i ↦ hC (c i)
    have hv : (1 : C) ⊗ₜ[B] v = 1 ⊗ₜ ∑ i, b i • u i := by
      have hsum : c = ∑ i, b i • Pi.single i (1 : C) := by
        ext i
        simp [← hb, Pi.single_apply, Algebra.smul_def]
      rw [← hc, hsum, map_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← algebraMap_smul C (b i), map_smul, hg.triv_single, algebraMap_smul,
        TensorProduct.tmul_smul]
    have hmem : v - ∑ i, b i • u i ∈ RingHom.ker (algebraMap B C) •
        (⊤ : Submodule B x.lattice.toSubmodule) := by
      rw [← TensorProduct.ker_mk_one_of_surjective hC, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hv
    rw [← add_sub_cancel (∑ i, b i • u i) v]
    exact Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) hmem
  have h := congrArg (Submodule.map x.lattice.toSubmodule.subtype) (top_le_iff.mp htop)
  rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h

/-- If `B → C` is surjective with kernel in the Jacobson radical of `B`, a lift of a trivialization
is invertible over `K`. -/
theorem IsLift.isUnit [Fintype ι] (hg : x.IsLift g) (hC : Function.Surjective (algebraMap B C))
    (hker : RingHom.ker (algebraMap B C) ≤ Ring.jacobson B) : IsUnit g := by
  rw [← mulVec_surjective_iff_isUnit, ← coe_mulVecLin, ← LinearMap.range_eq_top, range_mulVecLin,
    ← x.lattice.span_coe_eq_top, ← x.lattice.coe_toSubmodule, ← hg.span_range_col hC hker,
    Submodule.span_span_of_tower]

end Frame

section OfGL

variable [Fintype ι] [DecidableEq ι] [FaithfulSMul B K]

variable (B C) in
/-- The rigidified lattice of an invertible matrix `g` over `K`: the lattice `g • B^ι`, trivialized
by the reductions of the columns of `g`. -/
noncomputable def ofGL (g : GL ι K) : RigidifiedLattice B K C ι where
  lattice := g • ProjectiveLattice.standard B K ι
  triv := (TensorProduct.piScalarRight B C C ι).symm.trans
    ((ProjectiveLattice.piEquivGLSmulStandard g).baseChange B C _ _)

/-- The lattice of `ofGL B C g` is `g • B^ι`. -/
@[simp]
theorem lattice_ofGL (g : GL ι K) :
    (ofGL B C g).lattice = g • ProjectiveLattice.standard B K ι :=
  (rfl)

/-- The matrix `g` lifts the trivialization of the rigidified lattice of `g`. -/
theorem isLift_ofGL (g : GL ι K) : (ofGL B C g).IsLift (g : Matrix ι ι K) := by
  refine isLift_iff.mpr fun j ↦ ?_
  have hcol : (ProjectiveLattice.piEquivGLSmulStandard g (Pi.single j (1 : B)) : ι → K) =
      (g : Matrix ι ι K).col j := by
    have hj : algebraMap B K ∘ Pi.single j (1 : B) = Pi.single j 1 := by
      ext i
      simp [Pi.single_apply, apply_ite (algebraMap B K)]
    rw [ProjectiveLattice.coe_piEquivGLSmulStandard, hj, mulVec_single_one]
  refine ⟨hcol ▸ Subtype.property _, ?_⟩
  -- Unfold the definition of the trivialization, which has no other public description.
  change (ProjectiveLattice.piEquivGLSmulStandard g).baseChange B C _ _
    ((TensorProduct.piScalarRight B C C ι).symm (Pi.single j 1)) = _
  rw [TensorProduct.piScalarRight_symm_single, LinearEquiv.baseChange_tmul]
  exact congrArg _ (Subtype.ext hcol)

/-- Changing the trivialization by the reduction of `γ : GL ι B` amounts to multiplying the matrix
by `γ` on the right. -/
@[simp]
theorem op_map_smul_ofGL (g : GL ι K) (γ : GL ι B) :
    op (GeneralLinearGroup.map (algebraMap B C) γ) • ofGL B C g =
      ofGL B C (g * GeneralLinearGroup.map (algebraMap B K) γ) := by
  refine ext_of_isLift ?_ ((isLift_ofGL g).op_smul (M := γ) rfl) (isLift_ofGL _)
  rw [lattice_op_smul, lattice_ofGL, lattice_ofGL, ProjectiveLattice.mul_map_smul_standard]

/-- Two invertible matrices over `K` define the same rigidified lattice exactly when they differ by
right multiplication by an element of the congruence subgroup of `GL ι B`, the kernel of the
reduction to `GL ι C`. -/
theorem ofGL_eq_ofGL_iff {g g' : GL ι K} : ofGL B C g = ofGL B C g' ↔
    g⁻¹ * g' ∈ (GeneralLinearGroup.map (n := ι) (algebraMap B C)).ker.map
      (GeneralLinearGroup.map (algebraMap B K)) := by
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := ProjectiveLattice.smul_standard_eq_smul_standard_iff.mp
      (congrArg lattice h)
    refine ⟨γ, ?_, hγ⟩
    have h1 : op (GeneralLinearGroup.map (algebraMap B C) γ) • ofGL B C g = ofGL B C g := by
      rw [op_map_smul_ofGL, hγ, mul_inv_cancel_left, h]
    exact (existsUnique_op_smul_eq_iff.mpr rfl).unique h1 (one_smul (GL ι C)ᵐᵒᵖ (ofGL B C g))
  · rintro ⟨γ, hγ, h⟩
    rw [← mul_inv_cancel_left g g', ← h, ← op_map_smul_ofGL, MonoidHom.mem_ker.mp hγ, op_one,
      one_smul]

/-- If `B → C` is surjective with kernel in the Jacobson radical of `B`, an invertible matrix `g`
over `K` lifts the trivialization of `x` exactly when `x` is the rigidified lattice of `g`. -/
theorem isLift_coe_iff (hC : Function.Surjective (algebraMap B C))
    (hker : RingHom.ker (algebraMap B C) ≤ Ring.jacobson B) {x : RigidifiedLattice B K C ι}
    {g : GL ι K} : x.IsLift (g : Matrix ι ι K) ↔ ofGL B C g = x := by
  refine ⟨fun h ↦ ext_of_isLift ?_ (isLift_ofGL g) h, fun h ↦ h ▸ isLift_ofGL g⟩
  rw [← ProjectiveLattice.toSubmodule_inj, ← h.span_range_col hC hker,
    ← (isLift_ofGL g).span_range_col hC hker]

/-- If `B → C` is surjective with kernel in the Jacobson radical of `B`, every rigidified lattice
is the rigidified lattice of an invertible matrix over `K`. In particular its lattice is free. -/
theorem ofGL_surjective (hC : Function.Surjective (algebraMap B C))
    (hker : RingHom.ker (algebraMap B C) ≤ Ring.jacobson B) :
    Function.Surjective (ofGL B C : GL ι K → RigidifiedLattice B K C ι) := by
  intro x
  obtain ⟨g, hg⟩ := x.exists_isLift hC
  obtain ⟨g, rfl⟩ := hg.isUnit hC hker
  exact ⟨g, (isLift_coe_iff hC hker).mp hg⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Suppose that `K` is a localization of `B`, and that `B → C` is surjective with kernel in the
Jacobson radical of `B`. A lattice has a rigidification exactly when it is free. -/
theorem exists_lattice_eq_iff_free [Finite ι] (S : Submonoid B) [IsLocalization S K]
    (hC : Function.Surjective (algebraMap B C))
    (hker : RingHom.ker (algebraMap B C) ≤ Ring.jacobson B)
    {Λ : ProjectiveLattice B K (ι → K)} :
    (∃ x : RigidifiedLattice B K C ι, x.lattice = Λ) ↔ Module.Free B Λ.toSubmodule := by
  classical
  cases nonempty_fintype ι
  rw [← ProjectiveLattice.exists_GL_smul_standard_eq_iff S Λ]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := ofGL_surjective hC hker x
    exact ⟨g, (lattice_ofGL g).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨ofGL B C g, lattice_ofGL g⟩

end OfGL

end TauCeti.RigidifiedLattice
