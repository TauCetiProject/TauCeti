/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.LinearAlgebra.Center
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.Algebra.Lie.Symplectic.Transvection
import TauCeti.Algebra.Lie.SkewAdjoint

/-!
# Uniqueness of a symplectic conjugating isometry

Two isometries of a nonzero alternating form induce the same conjugation on skew-adjoint
endomorphisms exactly when they agree up to a single sign. The form may have a radical and the
spaces may be infinite-dimensional.

For any alternating form, its skew-adjoint endomorphisms have scalar centralizer, and linear
equivalences with identical conjugation actions on them differ by a scalar. For nonzero
forms the rank-one skew-adjoint endomorphisms force this ratio to preserve each line.
Preservation of a nonzero value of the form forces the resulting scalar to square to one.
-/

public section

namespace LinearMap.BilinForm

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V}

/-- Any endomorphism commuting with every skew-adjoint endomorphism of an alternating
form is scalar multiplication, including when the form is zero. -/
theorem IsAlt.exists_eq_smul_one_of_commute_skewAdjoint (hB : B.IsAlt) (F : End K V)
    (hc : ∀ X : skewAdjointLieSubalgebra B, Commute F X.val) :
    ∃ c : K, F = c • 1 := by
  by_cases h : B = 0
  · subst B
    have hm : F ∈ Set.center (End K V) := by
      rw [Semigroup.mem_center_iff]
      intro X
      have hx : X ∈ skewAdjointLieSubalgebra (0 : LinearMap.BilinForm K V) := by
        rw [← LieSubalgebra.mem_toSubmodule, skewAdjointLieSubalgebra_toSubmodule,
          mem_skewAdjointSubmodule]
        intro _ _
        simp
      exact (hc ⟨X, hx⟩).eq.symm
    obtain ⟨c, _, hc⟩ := Module.End.mem_center_iff.mp hm
    exact ⟨c, hc⟩
  · refine LinearMap.BilinForm.exists_eq_smul_one_of_commute_smulRight_flip h F (fun v ↦ ?_)
    rw [← IsAlt.coe_transvectionGenerator hB v]
    exact hc _

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Linear equivalences inducing the same conjugations of the skew-adjoint Lie algebra
of an alternating form differ by multiplication by a scalar. -/
theorem IsAlt.exists_eq_smul_of_lieConj_eq_on_skewAdjoint (hB : B.IsAlt) (f g : V ≃ₗ[K] W)
    (hc : ∀ X : skewAdjointLieSubalgebra B, f.lieConj X.val = g.lieConj X.val) :
    ∃ c : K, ∀ x, f x = c • g x := by
  let F := g.symm.toLinearMap.comp f.toLinearMap
  obtain ⟨c, h⟩ :=
    IsAlt.exists_eq_smul_one_of_commute_skewAdjoint hB F fun X ↦ by
      ext z
      apply g.injective
      have he := LinearMap.congr_fun (hc X) (f z)
      simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
        LinearEquiv.symm_apply_apply] at he
      simpa only [F, mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply] using he
  refine ⟨c, fun x ↦ ?_⟩
  have hx : F x = c • x := LinearMap.congr_fun h x
  calc f x = g (F x) := (g.apply_symm_apply _).symm
       _ = c • g x := by rw [hx, map_smul]

end LinearMap.BilinForm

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
  obtain ⟨p, q, hpq⟩ := LinearMap.exists_apply_apply_eq_one_iff.2 hB₀
  constructor
  · intro h
    obtain ⟨c, hscalar⟩ := IsAlt.exists_eq_smul_of_lieConj_eq_on_skewAdjoint hB
      f.toLinearEquiv g.toLinearEquiv h
    have hs (v : V) : f v = c • g v := by
      simpa only [coe_toLinearEquiv] using hscalar v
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
