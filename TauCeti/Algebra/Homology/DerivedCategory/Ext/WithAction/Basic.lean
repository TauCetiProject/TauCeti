/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# `Ext`-groups with an action on the target

Let `C` be an abelian category and `F` an object of `C` with an action `ρ : A →+* End F` of a
semiring `A`. For every object `P` the groups `Ext P F n` are then `A`-modules
(`TauCeti.Abelian.ExtWithAction`), on which `a ∈ A` acts by postcomposition with `ρ(a)`.
Precomposition with a class of `Ext P P' m` is `A`-linear
(`TauCeti.Abelian.ExtWithAction.precompLinearMap`), so the long exact sequence of `Ext`-groups of a
short exact sequence in the first variable is an exact sequence of `A`-modules.

The long exact sequence of a short exact sequence `0 → F → F → G → 0` whose first map is the
action of `a ∈ A`, a reduction of `F` modulo `a`, shows that a class of `Extⁿ(P, F)` which vanishes
in `Extⁿ(P, G)` is a multiple of `a`.

Flat base change of these modules along a map of commutative rings is in
`TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction.BaseChange`.

## Main definitions and statements

- `TauCeti.Abelian.ExtWithAction`: `Ext P F n` as an `A`-module.
- `TauCeti.Abelian.ExtWithAction.precompLinearMap` and
  `TauCeti.Abelian.ExtWithAction.precompLinearEquiv`: precomposition, as `A`-linear maps.
- `TauCeti.Abelian.ExtWithAction.exact_precompLinearMap_mk₀_g_f`,
  `TauCeti.Abelian.ExtWithAction.exact_precompLinearMap_mk₀_f_extClass` and
  `TauCeti.Abelian.ExtWithAction.exact_precompLinearMap_extClass_mk₀_g`: exactness of the long
  exact sequence in the first variable.
- `TauCeti.Abelian.ExtWithAction.exists_smul_eq_of_comp_eq_zero`: along a reduction
  `0 → F → F → G → 0` modulo `a`, the classes of `Extⁿ(P, F)` that vanish in `Extⁿ(P, G)` are the
  multiples of `a`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Completion.lean` (declaration
  `New.Variety.ModShortExact.exists_smul_eq_of_push_eq_zero`); Apache 2.0, Copyright 2026
  Anthropic, PBC. `TauCeti.Abelian.ExtWithAction.exists_smul_eq_of_comp_eq_zero` is adapted from
  it and stated for an object with an action in an abelian category.
-/

-- The definitions here are thin wrappers around `Ext`, exposed so that importing modules can
-- compute with them definitionally, as the flat base change maps do. In particular the synonym
-- `ExtWithAction` is exposed so its inherited additive and scalar instances share the Ext carrier.
@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Abelian.Ext

namespace TauCeti.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

section Action

variable {A : Type*} [Semiring A] {F : C} (ρ : A →+* End F)

/-- `Ext P F n` with the action of `A` induced by an action `ρ : A →+* End F` of `A` on `F`,
`a • x = ρ(a)_* x`. -/
def ExtWithAction (_ρ : A →+* End F) (P : C) (n : ℕ) : Type w := Ext P F n

namespace ExtWithAction

noncomputable instance (P : C) (n : ℕ) : AddCommGroup (ExtWithAction ρ P n) :=
  inferInstanceAs (AddCommGroup (Ext P F n))

/-- The action of `A` on `Ext P F n` pulled back along `ρ` from Mathlib's action
`CategoryTheory.Abelian.Ext.moduleEndRight` of `End F` by postcomposition. -/
noncomputable instance (P : C) (n : ℕ) : Module A (ExtWithAction ρ P n) :=
  Module.compHom (Ext P F n) ρ

/-- The identification of `ExtWithAction ρ P n` with `Ext P F n`. -/
noncomputable def toExt {P : C} {n : ℕ} : ExtWithAction ρ P n ≃+ Ext P F n := AddEquiv.refl _

@[simp]
lemma toExt_smul {P : C} {n : ℕ} (a : A) (x : ExtWithAction ρ P n) :
    toExt ρ (a • x) = (toExt ρ x).comp (mk₀ (ρ a).asHom) (add_zero n) :=
  smul_end_def (ρ a) (toExt ρ x)

/-- Precomposition with `α : Ext P P' m` is `A`-linear. -/
noncomputable def precompLinearMap {P P' : C} {m : ℕ} (α : Ext P P' m) {n n' : ℕ} (h : m + n = n') :
    ExtWithAction ρ P' n →ₗ[A] ExtWithAction ρ P n' where
  toFun x := (toExt ρ).symm (α.comp (toExt ρ x) h)
  map_add' x y := comp_add α (toExt ρ x) (toExt ρ y) h
  map_smul' a x := comp_end_smul α (toExt ρ x) h (ρ a)

@[simp]
lemma toExt_precompLinearMap {P P' : C} {m : ℕ} (α : Ext P P' m) {n n' : ℕ} (h : m + n = n')
    (x : ExtWithAction ρ P' n) : toExt ρ (precompLinearMap ρ α h x) = α.comp (toExt ρ x) h :=
  (rfl)

/-- Precomposition with an isomorphism, as an `A`-linear equivalence. -/
noncomputable def precompLinearEquiv {P P' : C} (e : P ≅ P') (n : ℕ) :
    ExtWithAction ρ P' n ≃ₗ[A] ExtWithAction ρ P n :=
  LinearEquiv.ofLinearMap (precompLinearMap ρ (mk₀ e.hom) (zero_add n))
    (precompLinearMap ρ (mk₀ e.inv) (zero_add n))
    (LinearMap.ext fun x ↦ by
      -- Forget the transported module structure and compute composition in Ext.
      change (mk₀ e.hom).comp ((mk₀ e.inv).comp (toExt ρ x) (zero_add n)) (zero_add n) =
        toExt ρ x
      rw [← comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, e.hom_inv_id, mk₀_id_comp])
    (LinearMap.ext fun x ↦ by
      -- Forget the transported module structure and compute composition in Ext.
      change (mk₀ e.inv).comp ((mk₀ e.hom).comp (toExt ρ x) (zero_add n)) (zero_add n) =
        toExt ρ x
      rw [← comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, e.inv_hom_id, mk₀_id_comp])

@[simp]
lemma toExt_precompLinearEquiv {P P' : C} (e : P ≅ P') (n : ℕ) (x : ExtWithAction ρ P' n) :
    toExt ρ (precompLinearEquiv ρ e n x) = (mk₀ e.hom).comp (toExt ρ x) (zero_add n) :=
  (rfl)

@[simp]
lemma toExt_precompLinearEquiv_symm {P P' : C} (e : P ≅ P') (n : ℕ) (x : ExtWithAction ρ P n) :
    toExt ρ ((precompLinearEquiv ρ e n).symm x) =
      (mk₀ e.inv).comp (toExt ρ x) (zero_add n) :=
  (rfl)

/-- Exactness of the rows of the long exact sequence of `Ext`-groups, in the form needed for the
five lemma. -/
lemma exact_precompLinearMap_mk₀_g_f {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (precompLinearMap ρ (mk₀ S.g) (zero_add n))
      (precompLinearMap ρ (mk₀ S.f) (zero_add n)) :=
  (ShortComplex.ab_exact_iff_function_exact _).1 (contravariant_sequence_exact₂' hS F n)

lemma exact_precompLinearMap_mk₀_f_extClass {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (precompLinearMap ρ (mk₀ S.f) (zero_add n))
      (precompLinearMap ρ hS.extClass (add_comm 1 n)) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (contravariant_sequence_exact₁' hS F n (n + 1) (add_comm 1 n))

lemma exact_precompLinearMap_extClass_mk₀_g {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (precompLinearMap ρ hS.extClass (add_comm 1 n))
      (precompLinearMap ρ (mk₀ S.g) (zero_add (n + 1))) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (contravariant_sequence_exact₃' hS F n (n + 1) (add_comm 1 n))

/-- **Reduction modulo `a`.** Let `0 → F → F → G → 0` be short exact, with first map the action
`ρ(a)` of `a ∈ A`. A class of `Extⁿ(P, F)` whose image in `Extⁿ(P, G)` vanishes is a multiple of
`a`. -/
theorem exists_smul_eq_of_comp_eq_zero {G : C} {a : A} {q : F ⟶ G} {hq : (ρ a).asHom ≫ q = 0}
    (hS : (ShortComplex.mk _ _ hq).ShortExact) {P : C} {n : ℕ} (x : ExtWithAction ρ P n)
    (hx : (toExt ρ x).comp (mk₀ q) (add_zero n) = 0) : ∃ y, a • y = x := by
  obtain ⟨y, hy⟩ := covariant_sequence_exact₂ P hS (toExt ρ x) hx
  exact ⟨(toExt ρ).symm y, (toExt ρ).injective (by simpa using hy)⟩

end ExtWithAction

end Action

end TauCeti.Abelian
