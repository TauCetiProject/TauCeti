/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.Algebra.Lie.Symplectic.Transvection

/-!
# Uniqueness of a symplectic conjugating isometry

Two isometries of a nonzero alternating form induce the same conjugation on skew-adjoint
endomorphisms exactly when they agree up to a single sign. The form may have a radical and the
spaces may be infinite-dimensional.

The rank-one skew-adjoint endomorphisms force the ratio of the two isometries to preserve
each line. Preservation of a nonzero value of the form forces the resulting scalar to square
to one.
-/

public section

namespace LinearMap.BilinForm.IsometryEquiv

open LinearMap (BilinForm)

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {B : BilinForm K V} {C : BilinForm K W}

/-- Isometries of a nonzero alternating form give identical conjugations on its skew-adjoint
endomorphisms exactly when the two isometries agree everywhere or are negatives everywhere. -/
theorem lieConj_eq_on_skewAdjoint_iff (f g : B.IsometryEquiv C) (hB : B.IsAlt) (hB₀ : B ≠ 0) :
    (∀ X : skewAdjointLieSubalgebra B,
      f.toLinearEquiv.lieConj X.val = g.toLinearEquiv.lieConj X.val) ↔
      f = g ∨ ∀ v, f v = -(g v) := by
  obtain ⟨p, q, hpq⟩ := exists_apply_eq_one_of_ne_zero hB₀
  constructor
  · intro h
    let G := g.toLinearEquiv.symm.toLinearMap.comp f.toLinearEquiv.toLinearMap
    obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_smulRight_flip hB₀ G fun v ↦ by
      ext z
      apply g.injective
      have hN : f.toLinearEquiv.lieConj ((B.flip v).smulRight v) =
          g.toLinearEquiv.lieConj ((B.flip v).smulRight v) := by
        rw [← IsAlt.coe_transvectionGenerator hB v]
        exact h (IsAlt.transvectionGenerator hB v)
      have he := LinearMap.congr_fun hN (f.toLinearEquiv z)
      simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
        LinearEquiv.symm_apply_apply] at he
      simpa only [G, mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, coe_toLinearEquiv] using he
    have hs (v : V) : f v = c • g v := by
      have hv : G v = c • v := DFunLike.congr_fun hc v
      calc f v = g.toLinearEquiv (G v) := (g.toLinearEquiv.apply_symm_apply _).symm
           _ = c • g v := by rw [hv, map_smul, coe_toLinearEquiv]
    have hc2 : c ^ 2 = 1 := by
      simpa only [hs, map_smul, LinearMap.smul_apply, smul_eq_mul, g.map_app, hpq, mul_one, sq]
        using f.map_app q p
    rcases sq_eq_one_iff.mp hc2 with h1 | h1
    · exact Or.inl (DFunLike.ext _ _ fun v ↦ by simpa only [h1, one_smul] using hs v)
    · exact Or.inr fun v ↦ by simpa only [h1, neg_one_smul] using hs v
  · rintro (rfl | h)
    · exact fun _ ↦ rfl
    · intro X
      ext w
      obtain ⟨v, rfl⟩ := g.surjective w
      have hv : f.toLinearEquiv.symm (g v) = -v := by
        apply f.toLinearEquiv.injective
        rw [LinearEquiv.apply_symm_apply, map_neg, IsometryEquiv.coe_toLinearEquiv, h, neg_neg]
      have hg : g.toLinearEquiv.symm (g v) = v := g.toLinearEquiv.symm_apply_apply v
      simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply, hv, hg, map_neg,
        IsometryEquiv.coe_toLinearEquiv, h, neg_neg]

end LinearMap.BilinForm.IsometryEquiv
