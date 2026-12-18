/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.Automorphism.Uniqueness
public import TauCeti.LinearAlgebra.Eigenspace.Unipotent

/-!
# Conjugation actions of unipotent automorphisms

Intertwining conjugation on the skew-adjoint endomorphisms of an alternating form
intertwines the unipotent automorphisms themselves. The scalar ambiguity in the
conjugation action is eliminated by a nonzero fixed vector.
-/

public section

namespace LinearMap.BilinForm

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {B : LinearMap.BilinForm K V}

/-- Let `a` and `b` be unipotent linear automorphisms. If a linear equivalence `A` intertwines
their conjugation actions on all skew-adjoint endomorphisms of an alternating form on the
source, then `A` intertwines the automorphisms themselves. The form may be degenerate. -/
theorem IsAlt.comp_eq_comp_of_lieConj_comp_eq_on_skewAdjoint_of_isUnipotent (hB : B.IsAlt)
    (A : V ≃ₗ[K] W) {a : V ≃ₗ[K] V} {b : W ≃ₗ[K] W}
    (ha : (GeneralLinearGroup.ofLinearEquiv a).IsUnipotent)
    (hb : (GeneralLinearGroup.ofLinearEquiv b).IsUnipotent)
    (hc : ∀ X : skewAdjointLieSubalgebra B,
      A.lieConj (a.lieConj X.val) = b.lieConj (A.lieConj X.val)) :
    A.toLinearMap.comp a.toLinearMap = b.toLinearMap.comp A.toLinearMap := by
  have hConj : ∀ X : skewAdjointLieSubalgebra B,
      (a.trans A).lieConj X.val = (A.trans b).lieConj X.val := by
    intro X
    simpa only [LinearEquiv.lieConj_apply, ← LinearEquiv.conj_trans,
      LinearEquiv.trans_apply] using hc X
  obtain ⟨c, h⟩ :=
    IsAlt.exists_eq_smul_of_lieConj_eq_on_skewAdjoint hB (a.trans A) (A.trans b) hConj
  by_cases! hn : Nontrivial W
  · have he : Module.End.HasEigenvalue b.toLinearMap 1 := by
      have hMap : (↑(GeneralLinearGroup.ofLinearEquiv b) : End K W) = b.toLinearMap :=
        LinearMap.ext fun x ↦ congrFun (GeneralLinearGroup.coe_ofLinearEquiv b) x
      simpa only [hMap] using hb.hasEigenvalue_one
    obtain ⟨y, hy, hy0⟩ := he.exists_hasEigenvector
    have hby : b y = y := by simpa using Module.End.mem_eigenspace_iff.mp hy
    have hv : A.symm y ≠ 0 := (map_ne_zero_iff A.symm A.symm.injective).mpr hy0
    have hx : a (A.symm y) = c • A.symm y := by
      apply A.injective
      have hr : A (a (A.symm y)) = c • b (A (A.symm y)) := h _
      rw [hr, map_smul, A.apply_symm_apply, hby]
    have hc1 := ha.eigenvalue_eq_one hv hx
    ext x
    simpa [hc1] using h x
  · exact Subsingleton.elim _ _

end LinearMap.BilinForm
