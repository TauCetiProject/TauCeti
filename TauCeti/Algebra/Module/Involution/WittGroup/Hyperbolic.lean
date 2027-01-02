/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.WittGroup.Basic
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Hyperbolic forms

Let `J` be an invertible module with involution on `M` over a ring `R`, and write
`D P = Hom_R(P, M)` for the coefficient dual of a left module. A symmetric pairing `ω` on a finitely
generated projective module `Q`, singular or not, gives a nonsingular symmetric form on `Q ⊕ DQ`,

`((q, f), (q', f')) ↦ ω(q, q') + f(q') + J (f'(q))`,

the **metabolic form** of `ω`. For `ω = 0` it is the **hyperbolic form** `H(Q)`. This file provides
these forms as objects of `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm` and compares them
up to isometry.

Every form with a Lagrangian `N` is isometric to the metabolic form of a pairing on a complement of
`N`. Metabolic forms need not be hyperbolic, but they are so *stably*: the metabolic form of `ω` and
the hyperbolic form `H(Q)` become isometric after adding any form `X` along which `-ω` is pulled
back by a linear map from `Q`. There always is such a form, the metabolic form of `-ω`. So a form
`X` with a Lagrangian `N` has the same class as `H(N)` in every group in which orthogonal sums can
be cancelled.

## Main definitions

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.metabolic`: the metabolic form of a
  symmetric pairing.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.hyperbolic`: the hyperbolic form `H(Q)`.

## Main results

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.isIsometric_hyperbolic_prod`: `H(P × Q)` is
  the orthogonal sum of `H(P)` and `H(Q)`.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.isIsometric_hyperbolic_formDual`: `H(DP)`
  is isometric to `H(P)`.
* `isIsometric_metabolic_of_isLagrangian`, in the same namespace: a form with a Lagrangian `N` is
  isometric to the metabolic form of its restriction to a complement of `N`. Hence the metabolic
  forms are those isometric to some `metabolic`, `isMetabolic_iff_exists_isIsometric_metabolic`.
* `exists_isIsometric_orthogonalSum_hyperbolic`, in the same namespace: a form with a Lagrangian `N`
  and `H(N)` become isometric after adding the same metabolic form to both.

## References

* M. Knebusch, *Grothendieck- und Wittringe von nichtausgearteten symmetrischen Bilinearformen*,
  Sitzungsber. Heidelb. Akad. Wiss. Math.-Natur. Kl. 1969/70, 93–157.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4.
-/

public section

noncomputable section

universe u v

namespace TauCeti.ModuleWithInvolution.NonsingularSymmetricForm

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} (hJ : J.IsInvertible)
  (P Q : Type v) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
  [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]

/-! ### Metabolic and hyperbolic forms -/

section Metabolic

variable {Q} {ω : Q →ₗ[R] J.FormDual Q} (hω : J.formTranspose ω = ω)

/-- The **metabolic form** of a symmetric pairing `ω` on a finitely generated projective module `Q`:
the form `((q, f), (q', f')) ↦ ω(q, q') + f(q') + J (f'(q))` on `Q ⊕ DQ`. -/
-- As for `orthogonalSum`, the body is exposed because the type of `form` depends on `carrier`.
@[expose, implicit_reducible] def metabolic : J.NonsingularSymmetricForm where
  carrier := .of R (Q × J.FormDual Q)
  finite :=
    have := hJ.finite
    inferInstanceAs (Module.Finite R (Q × J.FormDual Q))
  projective :=
    have := hJ.projective
    inferInstanceAs (Module.Projective R (Q × J.FormDual Q))
  form := metabolicForm (J.formDualEval_bijective hJ.bijective_secondAction) ω
  formTranspose_form := formTranspose_metabolicForm _ ω hω

/-- The underlying module of a metabolic form is `Q × DQ`. This is not a `simp` lemma, since it
would keep `metabolic_form_apply` from applying. -/
theorem metabolic_carrier : (metabolic hJ hω).carrier = .of R (Q × J.FormDual Q) :=
  rfl

/-- The form of `metabolic hJ hω` is `metabolicForm`. This is not a `simp` lemma, since it would
keep `metabolic_form_apply` from applying. -/
theorem metabolic_form : (metabolic hJ hω).form =
    metabolicForm (J.formDualEval_bijective hJ.bijective_secondAction) ω :=
  rfl

/-- The values of a metabolic form. -/
@[simp]
theorem metabolic_form_apply (x y : Q × J.FormDual Q) :
    (metabolic hJ hω).form x y = x.2 y.1 + ω x.1 y.1 + J (y.2 x.1) := by
  rw [metabolic_form, metabolicForm_apply]

/-- The metabolic form of a pairing is metabolic: the dual `DQ` is a Lagrangian. -/
@[simp]
theorem isMetabolic_metabolic : IsMetabolic (metabolic hJ hω) :=
  isMetabolic_iff.2 ⟨_, by rw [metabolic_form]; exact isLagrangian_metabolicForm _ ω⟩

end Metabolic

/-- The **hyperbolic form** `H(Q)` of a finitely generated projective module `Q`: the form
`((q, f), (q', f')) ↦ f(q') + J (f'(q))` on `Q ⊕ DQ`. -/
@[expose, implicit_reducible] def hyperbolic : J.NonsingularSymmetricForm :=
  metabolic hJ (map_zero (J.formTranspose (P := Q) (Q := Q)))

/-- The underlying module of a hyperbolic form is `Q × DQ`. This is not a `simp` lemma, since it
would keep `hyperbolic_form_apply` from applying. -/
theorem hyperbolic_carrier : (hyperbolic hJ Q).carrier = .of R (Q × J.FormDual Q) :=
  rfl

/-- The form of `hyperbolic hJ Q` is the metabolic form of the zero pairing. This is not a `simp`
lemma, since it would keep `hyperbolic_form_apply` from applying. -/
theorem hyperbolic_form : (hyperbolic hJ Q).form =
    metabolicForm (J.formDualEval_bijective hJ.bijective_secondAction) 0 :=
  rfl

/-- The values of a hyperbolic form. -/
@[simp]
theorem hyperbolic_form_apply (x y : Q × J.FormDual Q) :
    (hyperbolic hJ Q).form x y = x.2 y.1 + J (y.2 x.1) := by
  rw [hyperbolic_form, metabolicForm_apply, LinearMap.zero_apply, zero_apply, add_zero]

/-- Hyperbolic forms are metabolic. -/
@[simp]
theorem isMetabolic_hyperbolic : IsMetabolic (hyperbolic hJ Q) :=
  isMetabolic_iff.2 ⟨_, by rw [hyperbolic_form]; exact isLagrangian_metabolicForm _ 0⟩

/-! ### Isometries of hyperbolic forms -/

variable {P Q} in
/-- Isomorphic modules have isometric hyperbolic forms. -/
theorem isIsometric_hyperbolic_congr (e : P ≃ₗ[R] Q) :
    IsIsometric (hyperbolic hJ P) (hyperbolic hJ Q) := by
  have he : Function.Bijective (J.formDualMap e.symm.toLinearMap) :=
    J.formDualMap_bijective_of_bijective e.symm.bijective
  let g : (P × J.FormDual P) ≃ₗ[R] (Q × J.FormDual Q) := e.prodCongr (.ofBijective _ he)
  exact isIsometric_iff.2 ⟨g, fun x y ↦ (hyperbolic_form_apply hJ Q (g x) (g y)).trans <|
    .trans (by simp [g]) (hyperbolic_form_apply hJ P x y).symm⟩

/-- The hyperbolic form of a product is the orthogonal sum of the hyperbolic forms. -/
theorem isIsometric_hyperbolic_prod :
    IsIsometric (hyperbolic hJ (P × Q)) ((hyperbolic hJ P).orthogonalSum (hyperbolic hJ Q)) := by
  let g : ((P × Q) × J.FormDual (P × Q)) ≃ₗ[R] (P × J.FormDual P) × (Q × J.FormDual Q) :=
    ((LinearEquiv.refl R (P × Q)).prodCongr (J.formDualProdEquiv P Q).symm).trans
      (LinearEquiv.prodProdProdComm R P Q _ _)
  have hadd (f : J.FormDual (P × Q)) (z : P × Q) : f (z.1, 0) + f (0, z.2) = f z := by
    rw [← map_add, Prod.fst_add_snd]
  refine isIsometric_iff.2 ⟨g, fun x y ↦ ?_⟩
  rw [orthogonalSum_form_apply]
  refine (congrArg₂ (· + ·) (hyperbolic_form_apply hJ P (g x).1 (g y).1)
    (hyperbolic_form_apply hJ Q (g x).2 (g y).2)).trans <|
      .trans ?_ (hyperbolic_form_apply hJ (P × Q) x y).symm
  rw [← hadd x.2, ← hadd y.2, map_add, add_add_add_comm]
  simp [g]

/-- The hyperbolic form of the dual `DP` is isometric to that of `P`. -/
theorem isIsometric_hyperbolic_formDual :
    haveI := hJ.finite
    haveI := hJ.projective
    IsIsometric (hyperbolic hJ (J.FormDual P)) (hyperbolic hJ P) := by
  have := hJ.finite
  have := hJ.projective
  let g : (P × J.FormDual P) ≃ₗ[R] J.FormDual P × J.FormDual (J.FormDual P) :=
    (LinearEquiv.prodComm R _ _).trans
      ((LinearEquiv.refl R _).prodCongr (J.formDualEvalEquiv hJ.bijective_secondAction))
  exact .symm <| isIsometric_iff.2 ⟨g, fun x y ↦ (hyperbolic_form_apply hJ _ (g x) (g y)).trans <|
    .trans (by simp [g, add_comm]) (hyperbolic_form_apply hJ P x y).symm⟩

/-! ### Forms with a Lagrangian are metabolic forms -/

/-- **Forms with a Lagrangian are metabolic forms.** If `N` is a Lagrangian of `X` with complement
`U`, then `X` is isometric to the metabolic form of its restriction to `U`. -/
theorem isIsometric_metabolic_of_isLagrangian {X : J.NonsingularSymmetricForm}
    {N U : Submodule R X.carrier} [Module.Finite R U] [Module.Projective R U]
    (hN : IsLagrangian X.form.toLinearMap N) (hU : IsCompl N U) :
    IsIsometric X (metabolic hJ (Q := U)
      (ω := J.formDualMap U.subtype ∘ₗ X.form.toLinearMap ∘ₗ U.subtype)
      (by rw [formTranspose_formDualMap_comp_comp, X.formTranspose_form])) := by
  obtain ⟨_, g, hg⟩ := hN.exists_metabolicForm_apply_eq X.formTranspose_form hU
  refine .symm <| isIsometric_iff.2 ⟨g, fun x y ↦ ?_⟩
  rw [metabolic_form]
  exact hg x y

/-- A form is metabolic if and only if it is isometric to the metabolic form of a symmetric pairing
on a finitely generated projective module. -/
theorem isMetabolic_iff_exists_isIsometric_metabolic {X : J.NonsingularSymmetricForm} :
    IsMetabolic X ↔ ∃ (Q : ModuleCat.{v} R) (_ : Module.Finite R Q) (_ : Module.Projective R Q)
      (ω : Q →ₗ[R] J.FormDual Q) (hω : J.formTranspose ω = ω), IsIsometric X (metabolic hJ hω) := by
  constructor
  · intro hX
    obtain ⟨N, hN⟩ := isMetabolic_iff.1 hX
    obtain ⟨U, hU⟩ := hN.isComplemented
    have : Module.Finite R U := .of_isCompl hU.symm
    have : Module.Projective R U := .of_isCompl hU.symm
    exact ⟨.of R U, ‹_›, ‹_›, _, _, isIsometric_metabolic_of_isLagrangian hJ hN hU⟩
  · rintro ⟨Q, _, _, ω, hω, h⟩
    exact (isMetabolic_metabolic hJ hω).of_isIsometric h.symm

/-! ### Forms with a Lagrangian are stably hyperbolic -/

section Stable

variable {P Q} {ω : Q →ₗ[R] J.FormDual Q} (hω : J.formTranspose ω = ω)

/-- The metabolic form of `ω` and the hyperbolic form `H(Q)` become isometric after adding a form
`X` which pulls back to `-ω` along a linear map `Q → X`. -/
theorem isIsometric_metabolic_orthogonalSum (X : J.NonsingularSymmetricForm)
    (u : Q →ₗ[R] X.carrier) (hu : ∀ q q', X.form (u q) (u q') = -ω q q') :
    IsIsometric ((metabolic hJ hω).orthogonalSum X) ((hyperbolic hJ Q).orthogonalSum X) := by
  obtain ⟨g, hg⟩ := exists_metabolicForm_prodForm_apply_eq
    (J.formDualEval_bijective hJ.bijective_secondAction) X.formTranspose_form u hu
  refine .symm <| isIsometric_iff.2 ⟨g, fun x y ↦ ?_⟩
  rw [orthogonalSum_form, orthogonalSum_form, metabolic_form, hyperbolic_form]
  exact hg x y

/-- The metabolic form of `ω` and the hyperbolic form `H(Q)` become isometric after adding the same
metabolic form to both. -/
theorem exists_isIsometric_metabolic_orthogonalSum : ∃ A : J.NonsingularSymmetricForm,
    IsMetabolic A ∧
      IsIsometric ((metabolic hJ hω).orthogonalSum A) ((hyperbolic hJ Q).orthogonalSum A) :=
  ⟨metabolic hJ (ω := -ω) (by rw [map_neg, hω]), isMetabolic_metabolic hJ _,
    isIsometric_metabolic_orthogonalSum hJ hω _ (LinearMap.inl R Q (J.FormDual Q)) fun q q' ↦
      (metabolic_form_apply hJ _ (q, 0) (q', 0)).trans (by simp)⟩

variable {X : J.NonsingularSymmetricForm} {N : Submodule R X.carrier}

/-- **Forms with a Lagrangian are stably hyperbolic.** If `N` is a Lagrangian of `X`, then `X` and
the hyperbolic form `H(N)` become isometric after adding the same metabolic form to both. -/
theorem exists_isIsometric_orthogonalSum_hyperbolic [Module.Finite R N] [Module.Projective R N]
    (hN : IsLagrangian X.form.toLinearMap N) : ∃ A : J.NonsingularSymmetricForm,
      IsMetabolic A ∧ IsIsometric (X.orthogonalSum A) ((hyperbolic hJ N).orthogonalSum A) := by
  have := hJ.finite
  have := hJ.projective
  obtain ⟨U, hU⟩ := hN.isComplemented
  have : Module.Finite R U := .of_isCompl hU.symm
  have : Module.Projective R U := .of_isCompl hU.symm
  have hX := isIsometric_metabolic_of_isLagrangian hJ hN hU
  obtain ⟨A, hA, hXA⟩ := exists_isIsometric_metabolic_orthogonalSum hJ (Q := U) _
  -- The Lagrangian `N` is dual to its complement `U ≃ X / N`.
  let e : J.FormDual N ≃ₗ[R] U :=
    (LinearEquiv.ofBijective _ (hN.mkQ_comp_bijective (N.projectionOnto_comp_subtype hU))).trans
      (N.quotientEquivOfIsCompl U hU)
  have hH : IsIsometric (hyperbolic hJ U) (hyperbolic hJ N) :=
    (isIsometric_hyperbolic_congr hJ e.symm).trans (isIsometric_hyperbolic_formDual hJ N)
  exact ⟨A, hA, (hX.orthogonalSum (.refl A)).trans (hXA.trans (hH.orthogonalSum (.refl A)))⟩

end Stable

end TauCeti.ModuleWithInvolution.NonsingularSymmetricForm
