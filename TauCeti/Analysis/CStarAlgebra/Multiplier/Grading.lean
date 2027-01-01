/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Grading.Basic
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Basic

/-!
# Gradings of multiplier algebras

A `ℤ/2`-grading `γ` of a C⋆-algebra `A` extends uniquely to a grading of its multiplier algebra
`𝓜(ℂ, A)`, namely `m ↦ γ ∘ m ∘ γ` (Blackadar, *K-Theory for Operator Algebras*, §14).

## Main declarations

* `TauCeti.StarGrading.multiplier`: the induced grading of `𝓜(ℂ, A)`.
* `TauCeti.StarGrading.multiplier_apply_fst`, `TauCeti.StarGrading.multiplier_apply_snd`:
  evaluation on both centralizers.
* `TauCeti.StarGrading.eq_multiplier_of_apply_coe`: uniqueness of the extension.
* `TauCeti.StarGrading.multiplier_apply_eq_of_hasSum`: preservation of evenness under summation.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Definition 14.1.1.
-/

public section

open scoped MultiplierAlgebra

namespace TauCeti.StarGrading

variable {A : Type*} [NonUnitalCStarAlgebra A] (γ : StarGrading A)

/-- The grading of the multiplier algebra `𝓜(ℂ, A)` induced by a grading of `A`. -/
noncomputable def multiplier : StarGrading 𝓜(ℂ, A) where
  toStarAlgEquiv := DoubleCentralizer.congr γ.toStarAlgEquiv
  apply_apply' m := by
    have h : γ.toStarAlgEquiv.trans γ.toStarAlgEquiv = StarAlgEquiv.refl ℂ A :=
      StarAlgEquiv.ext γ.apply_apply
    have h' := DFunLike.congr_fun
      (DoubleCentralizer.congr_trans γ.toStarAlgEquiv γ.toStarAlgEquiv) m
    rw [h, DoubleCentralizer.congr_refl] at h'
    exact h'.symm

/-- The automorphism on multipliers is the extension by conjugation. -/
theorem multiplier_toStarAlgEquiv :
    γ.multiplier.toStarAlgEquiv = DoubleCentralizer.congr γ.toStarAlgEquiv :=
  (rfl)

@[simp]
theorem multiplier_apply_fst (m : 𝓜(ℂ, A)) (a : A) :
    (γ.multiplier m).fst a = γ (m.fst (γ a)) := by
  rw [← coe_toStarAlgEquiv, multiplier_toStarAlgEquiv, DoubleCentralizer.congr_apply_fst,
    symm_toStarAlgEquiv, coe_toStarAlgEquiv]

@[simp]
theorem multiplier_apply_snd (m : 𝓜(ℂ, A)) (a : A) :
    (γ.multiplier m).snd a = γ (m.snd (γ a)) := by
  rw [← coe_toStarAlgEquiv, multiplier_toStarAlgEquiv, DoubleCentralizer.congr_apply_snd,
    symm_toStarAlgEquiv, coe_toStarAlgEquiv]

/-- The induced grading of the multiplier algebra restricts to the grading of `A`. -/
@[simp]
theorem multiplier_coe (a : A) : γ.multiplier (a : 𝓜(ℂ, A)) = (γ a : 𝓜(ℂ, A)) :=
  DoubleCentralizer.congr_coe γ.toStarAlgEquiv a

/-- The multiplier grading preserves the embedded two-sided ideal. -/
theorem multiplier_mem_coeTwoSidedIdeal {a : 𝓜(ℂ, A)}
    (ha : a ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ A) :
    γ.multiplier a ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ A := by
  obtain ⟨x, rfl⟩ := DoubleCentralizer.mem_coeTwoSidedIdeal.mp ha
  exact DoubleCentralizer.mem_coeTwoSidedIdeal.mpr ⟨γ x, (γ.multiplier_coe x).symm⟩

/-- A multiplier grading is determined by its restriction to the embedded algebra. -/
theorem eq_multiplier_of_apply_coe {δ : StarGrading 𝓜(ℂ, A)}
    (h : ∀ a : A, δ (a : 𝓜(ℂ, A)) = (γ a : 𝓜(ℂ, A))) : δ = γ.multiplier :=
  ext fun m ↦ congrFun (DoubleCentralizer.eq_congr_of_apply_coe γ.toStarAlgEquiv δ h) m

/-- The grading on multipliers induced by the trivial grading is trivial. -/
@[simp]
theorem multiplier_trivial : (trivial A).multiplier = trivial 𝓜(ℂ, A) :=
  ((trivial A).eq_multiplier_of_apply_coe (δ := trivial _) fun a ↦ by simp).symm

/-- A multiplier given by a sum of even multipliers on the embedded algebra is even. -/
theorem multiplier_apply_eq_of_hasSum {ι : Type*} {f : ι → 𝓜(ℂ, A)}
    {N : 𝓜(ℂ, A)} (hf : ∀ i, γ.multiplier (f i) = f i)
    (hN : ∀ x : A, HasSum (fun i => f i * (x : 𝓜(ℂ, A))) (N * x)) : γ.multiplier N = N := by
  refine sub_eq_zero.mp (DoubleCentralizer.eq_zero_of_forall_mul_coe_eq_zero fun x => ?_)
  have h := (hN (γ x)).map γ.multiplier (StarAlgEquiv.isometry γ.multiplier).continuous
  simp only [Function.comp_def, map_mul, multiplier_coe, apply_apply, hf] at h
  rw [sub_mul, h.unique (hN x), sub_self]

end TauCeti.StarGrading
