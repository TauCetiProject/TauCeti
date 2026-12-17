/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange

import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Base change of affine-base flag schemes

Let `f : M →ₗ[R] N` exhibit `N` as the base change of `M` to an `R`-algebra `S`.
The comparison `IsBaseChange.flagSchemeHom` identifies the flag scheme of `N` with the
pullback of the flag scheme of `M` along `Spec S ⟶ Spec R`
(`IsBaseChange.isPullback_flagSchemeHom`). On each projection it agrees with
`IsBaseChange.grassmannianSchemeHom`.

For sections of a quasi-coherent sheaf on nested affine opens, restriction is such a
map `f`. The comparison maps compose (`IsBaseChange.flagSchemeHom_comp`), so one can
compare flags on overlaps without choosing coordinates on the modules of sections.

For `N = S ⊗[R] M` and `f m = 1 ⊗ₜ m` the comparison is
`TauCeti.AlgebraicGeometry.flagBaseChangeHom`, as in the Grassmannian construction
`Module.Grassmannian.baseChangeHom`.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry Module.Grassmannian
open scoped TensorProduct Module.Grassmannian

noncomputable section

namespace IsBaseChange

section Points

variable {R : Type*} {S : Type*} [CommRing R] [CommRing S] [Algebra R S] {M : Type*} {N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) {n : ℕ}
  (q : Fin n → ℕ) (A : Type*) [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

/-- The kernel flags on either side of a module base change describe the same
families over any further algebra. -/
def flagEquiv :
    {U : ∀ i, G(q i, A ⊗[S] N; A) // ∀ ⦃i j⦄, i < j →
      (U i).toSubmodule ≤ (U j).toSubmodule} ≃
    {U : ∀ i, G(q i, A ⊗[R] M; A) // ∀ ⦃i j⦄, i < j →
      (U i).toSubmodule ≤ (U j).toSubmodule} :=
  (Equiv.piCongrRight fun i ↦ hf.grassmannianEquiv A (k := q i)).subtypeEquiv fun U ↦ by
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, toSubmodule_grassmannianEquiv,
      Submodule.map_le_map_iff_of_injective (hf.cancelBaseChange A A).injective]

/-- Each step of the transported flag is the corresponding Grassmannian point. -/
@[simp]
theorem flagEquiv_apply_coe
    (U : {U : ∀ i, G(q i, A ⊗[S] N; A) // ∀ ⦃i j⦄, i < j →
      (U i).toSubmodule ≤ (U j).toSubmodule}) (i : Fin n) :
    (hf.flagEquiv q A U).val i = hf.grassmannianEquiv A (U.val i) :=
  (rfl)

/-- The inverse correspondence transports each step by the inverse Grassmannian equivalence. -/
@[simp]
theorem flagEquiv_symm_apply_coe
    (U : {U : ∀ i, G(q i, A ⊗[R] M; A) // ∀ ⦃i j⦄, i < j →
      (U i).toSubmodule ≤ (U j).toSubmodule}) (i : Fin n) :
    ((hf.flagEquiv q A).symm U).val i = (hf.grassmannianEquiv A).symm (U.val i) :=
  (rfl)

end Points

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {M N : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) {n : ℕ}
  (q : Fin n → ℕ)

/-- An affine flag over the new base defines a flag over the original base. -/
private theorem exists_flagPoint {A : CommRingCat.{u}} (a : Spec A ⟶ (flagScheme S N q).left) :
    ∃ b : Spec A ⟶ (flagScheme R M q).left,
      b ≫ (flagScheme R M q).hom = a ≫ (flagScheme S N q).hom ≫ Spec.algebraMap R S ∧
      ∀ i, b ≫ flagSchemeπ R M q i =
        a ≫ flagSchemeπ S N q i ≫ hf.grassmannianSchemeHom (q i) := by
  induction a using Scheme.affinePointOver_induction (flagScheme S N q).hom with
  | over A a ha =>
    let _ : Algebra R A := ((algebraMap S A).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S A := .of_algebraMap_eq' rfl
    let a' : Over.mk (Spec.algebraMap S A) ⟶ flagScheme S N q := Over.homMk a ha
    refine ⟨(flagSchemeHomEquiv.symm (hf.flagEquiv q A (flagSchemeHomEquiv a'))).left, ?_, ?_⟩
    · rw [Over.w, ← Category.assoc, ha]
      exact (Spec.algebraMap_comp_algebraMap R S A).symm
    · intro i
      rw [flagSchemeHomEquiv_symm_apply_π, flagEquiv_apply_coe,
        ← toSchemeHom_comp_grassmannianSchemeHom, toSchemeHom_flagSchemeHomEquiv_apply,
        Category.assoc]
      simp only [a', Over.homMk_left]

/-- The affine points supplied by `exists_flagPoint` commute with precomposition. -/
private theorem flagPoint_naturality {A B : CommRingCat.{u}}
    (g : Spec B ⟶ Spec A) (a : Spec A ⟶ (flagScheme S N q).left) :
    (hf.exists_flagPoint q (g ≫ a)).choose = g ≫ (hf.exists_flagPoint q a).choose := by
  apply flagScheme_hom_ext
  · rw [(hf.exists_flagPoint q _).choose_spec.1, Category.assoc, Category.assoc,
      (hf.exists_flagPoint q _).choose_spec.1]
  · intro i
    rw [(hf.exists_flagPoint q _).choose_spec.2, Category.assoc, Category.assoc,
      (hf.exists_flagPoint q _).choose_spec.2]

/-- The comparison of flag schemes along an arbitrary module base change. -/
def flagSchemeHom : (flagScheme S N q).left ⟶ (flagScheme R M q).left :=
  Scheme.homOfAffinePoints (fun a ↦ (hf.exists_flagPoint q a).choose)
    (hf.flagPoint_naturality q)

/-- The comparison lies over the map of affine base schemes. -/
@[reassoc (attr := simp)]
theorem flagSchemeHom_toSpec :
    hf.flagSchemeHom q ≫ (flagScheme R M q).hom =
      (flagScheme S N q).hom ≫ Spec.algebraMap R S := by
  apply Scheme.hom_ext_of_forall_spec
  intro A a
  rw [← Category.assoc, flagSchemeHom,
    Scheme.comp_homOfAffinePoints _ (hf.flagPoint_naturality q)]
  exact (hf.exists_flagPoint q a).choose_spec.1

/-- The comparison classifies the base change of each step. -/
@[reassoc (attr := simp)]
theorem flagSchemeHom_π (i : Fin n) :
    hf.flagSchemeHom q ≫ flagSchemeπ R M q i =
      flagSchemeπ S N q i ≫ hf.grassmannianSchemeHom (q i) := by
  apply Scheme.hom_ext_of_forall_spec
  intro A a
  rw [← Category.assoc, flagSchemeHom,
    Scheme.comp_homOfAffinePoints _ (hf.flagPoint_naturality q)]
  exact (hf.exists_flagPoint q a).choose_spec.2 i

/-- Composing the morphism classifying an affine flag with the comparison classifies its
image under the flag equivalence. -/
@[reassoc (attr := simp)]
theorem flagSchemeHomEquiv_symm_comp_flagSchemeHom {A : Type u}
    [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    (U : {U : ∀ i, G(q i, A ⊗[S] N; A) // ∀ ⦃i j⦄, i < j →
      (U i).toSubmodule ≤ (U j).toSubmodule}) :
    (flagSchemeHomEquiv.symm U).left ≫ hf.flagSchemeHom q =
      (flagSchemeHomEquiv.symm (hf.flagEquiv q A U)).left := by
  apply flagScheme_hom_ext
  · rw [Category.assoc, flagSchemeHom_toSpec, ← Category.assoc, Over.w, Over.w]
    exact Spec.algebraMap_comp_algebraMap R S A
  · intro i
    simp

/-- For a module base change along `R → S`, the flag scheme of `N` over `Spec S` is the
pullback of the flag scheme of `M` along `Spec S ⟶ Spec R`, with projection
`hf.flagSchemeHom q`. -/
theorem isPullback_flagSchemeHom :
    IsPullback (hf.flagSchemeHom q) (flagScheme S N q).hom
      (flagScheme R M q).hom (Spec.algebraMap R S) := by
  refine Scheme.isPullback_of_forall_spec (hf.flagSchemeHom_toSpec q) fun B a b hab ↦ ?_
  induction b using Scheme.affinePointOver_induction (𝟙 (Spec (.of S))) with
  | over B b hb =>
    rw [Category.comp_id] at hb
    subst b
    let _ : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S B := .of_algebraMap_eq' rfl
    let a' : Over.mk (Spec.algebraMap R B) ⟶ flagScheme R M q :=
      Over.homMk a (hab.trans (Spec.algebraMap_comp_algebraMap R S B))
    -- Lift the whole nested family. Check uniqueness on the base and on all projections.
    let U := (hf.flagEquiv q B).symm (flagSchemeHomEquiv a')
    let c := (flagSchemeHomEquiv.symm U).left
    have hc₂ : c ≫ (flagScheme S N q).hom = Spec.algebraMap S B :=
      Over.w (flagSchemeHomEquiv.symm U)
    have hc₁ : c ≫ hf.flagSchemeHom q = a := by
      simp only [c, U, flagSchemeHomEquiv_symm_comp_flagSchemeHom, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply, a', Over.homMk_left]
    refine ⟨c, ⟨hc₁, hc₂⟩, ?_⟩
    rintro d ⟨hd₁, hd₂⟩
    apply flagScheme_hom_ext (hd₂.trans hc₂.symm)
    intro i
    apply (hf.isPullback_grassmannianSchemeHom (q i)).hom_ext
    · simp only [Category.assoc, ← flagSchemeHom_π]
      simp only [← Category.assoc, hd₁, hc₁]
    · simp only [Category.assoc, flagSchemeπ_toSpec, hd₂, hc₂]

/-- A bijective structure map of base rings induces an isomorphism on flag schemes. -/
theorem isIso_flagSchemeHom (h : Function.Bijective (algebraMap R S)) :
    IsIso (hf.flagSchemeHom q) := by
  have : IsIso (CommRingCat.ofHom (algebraMap R S)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  exact (hf.isPullback_flagSchemeHom q).flip.isIso_snd_of_isIso

end IsBaseChange

/-- Composition of two base changes on flags, with a pointwise equation for the composite. -/
theorem IsBaseChange.flagSchemeHom_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    {M N P : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [AddCommGroup P] [Module T P] [Module S P] [Module R P]
    [IsScalarTower S T P] [IsScalarTower R T P]
    {a : M →ₗ[R] N} {b : N →ₗ[S] P} {c : M →ₗ[R] P}
    (ha : IsBaseChange S a) (hb : IsBaseChange T b) (hc : IsBaseChange T c)
    {n : ℕ} (q : Fin n → ℕ) (h : ∀ x, b (a x) = c x) :
    hb.flagSchemeHom q ≫ ha.flagSchemeHom q = hc.flagSchemeHom q := by
  have : IsScalarTower R S P := IsScalarTower.to₁₂₄ R S T P
  apply flagScheme_hom_ext
  · simp
  · intro i
    rw [Category.assoc, ha.flagSchemeHom_π, hb.flagSchemeHom_π_assoc, hc.flagSchemeHom_π,
      ha.grassmannianSchemeHom_comp hb]
    exact congrArg (_ ≫ ·) ((ha.comp hb).grassmannianSchemeHom_congr _ hc (LinearMap.ext h))

namespace IsBaseChange

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (q : Fin n → ℕ)

-- Simplify before `LinearEquiv.refl_toLinearMap` changes the implicit linear map.
/-- For the identity equivalence, the induced flag map is the identity. -/
@[simp↓]
theorem flagSchemeHom_refl :
    (ofEquiv (LinearEquiv.refl R M)).flagSchemeHom q = 𝟙 _ :=
  flagScheme_hom_ext (by simp [Spec.algebraMap, Algebra.algebraMap_self]) fun i ↦ by
    rw [flagSchemeHom_π]
    simp

/-- A change of coordinates on the ambient module gives an isomorphism of flags. -/
instance isIso_flagSchemeHom_ofEquiv {N : Type u} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : IsIso ((ofEquiv e).flagSchemeHom q) :=
  (ofEquiv e).isIso_flagSchemeHom q Function.bijective_id

end IsBaseChange

namespace TauCeti.AlgebraicGeometry

variable (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
  (M : Type u) [AddCommGroup M] [Module R M] {n : ℕ} (q : Fin n → ℕ)

/-- The projection from the flag scheme after extending the base ring, induced by the canonical
identification of the tensor products in each step. -/
def flagBaseChangeHom :
    (flagScheme R' (R' ⊗[R] M) q).left ⟶ (flagScheme R M q).left :=
  (TensorProduct.isBaseChange R M R').flagSchemeHom q

/-- The tensor-product projection is the comparison for the map `m ↦ 1 ⊗ₜ m`. -/
theorem flagBaseChangeHom_eq_flagSchemeHom :
    flagBaseChangeHom R R' M q = (TensorProduct.isBaseChange R M R').flagSchemeHom q :=
  (rfl)

/-- Base change of flags agrees with base change of each Grassmannian step. -/
@[reassoc (attr := simp)]
theorem flagBaseChangeHom_π (i : Fin n) :
    flagBaseChangeHom R R' M q ≫ flagSchemeπ R M q i =
      flagSchemeπ R' (R' ⊗[R] M) q i ≫ baseChangeHom R R' M (q i) := by
  rw [flagBaseChangeHom_eq_flagSchemeHom, IsBaseChange.flagSchemeHom_π,
    baseChangeHom_eq_grassmannianSchemeHom]

/-- The flag base-change projection lies over the map of affine base schemes. -/
@[reassoc (attr := simp)]
theorem flagBaseChangeHom_toSpec :
    flagBaseChangeHom R R' M q ≫ (flagScheme R M q).hom =
      (flagScheme R' (R' ⊗[R] M) q).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R')) :=
  (TensorProduct.isBaseChange R M R').flagSchemeHom_toSpec q

/-- Formation of the flag scheme commutes with arbitrary extension of the affine base ring. -/
theorem isPullback_flagBaseChangeHom :
    IsPullback (flagBaseChangeHom R R' M q) (flagScheme R' (R' ⊗[R] M) q).hom
      (flagScheme R M q).hom (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
  (TensorProduct.isBaseChange R M R').isPullback_flagSchemeHom q

end TauCeti.AlgebraicGeometry

end
