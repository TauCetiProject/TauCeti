/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget

/-!
# Affine flags under a change of module

For a module map `f : M →ₗ[R] N` exhibiting `N` as the base change of `M` to an
`R`-algebra `S`, `IsBaseChange.flagSchemeHom` compares the two flag schemes.
The square over `Spec S ⟶ Spec R` is Cartesian. On each step the comparison
agrees with `IsBaseChange.grassmannianSchemeHom`.

The case of sections over nested affine opens motivates the formulation with
an arbitrary base change map. Restriction identifies the new module with a
tensor product only up to isomorphism. We factor the comparison through this
isomorphism and reuse `TauCeti.AlgebraicGeometry.isPullback_flagBaseChangeHom`.
The maps compose and commute with forgetting steps.

## Relation to the tensor product case

`IsBaseChange.flagSchemeHom_tensorProduct` identifies the tensor inclusion case
with `TauCeti.AlgebraicGeometry.flagBaseChangeHom`. A future refactor could define
the latter by specialization, as for `Module.Grassmannian.baseChangeHom`. This
would require an independent proof of the general pullback in
`AffineFlag/BaseChange.lean`, since the proof here uses the tensor case.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry Module.Grassmannian
open scoped TensorProduct Module.Grassmannian

noncomputable section

namespace IsBaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {M N : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) {n : ℕ}
  (q : Fin n → ℕ)

/-- The kernel flags on either side of a module base change describe the same
families over any further algebra. -/
@[expose]
def flagEquiv (A : Type u) [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A] :
    {U : ∀ i, G(q i, A ⊗[S] N; A) // ∀ ⦃i j⦄, i < j →
      (U i).toSubmodule ≤ (U j).toSubmodule} ≃
    {U : ∀ i, G(q i, A ⊗[R] M; A) // ∀ ⦃i j⦄, i < j →
      (U i).toSubmodule ≤ (U j).toSubmodule} :=
  (Equiv.piCongrRight fun i ↦ hf.grassmannianEquiv A (k := q i)).subtypeEquiv fun U ↦ by
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, toSubmodule_grassmannianEquiv,
      Submodule.map_le_map_iff_of_injective (hf.cancelBaseChange A A).injective]

/-- An affine flag over the new base defines a flag over the original base. -/
private theorem exists_flagPoint {A : CommRingCat.{u}} (a : Spec A ⟶ (flagScheme S N q).left) :
    ∃ b : Spec A ⟶ (flagScheme R M q).left,
      b ≫ (flagScheme R M q).hom = a ≫ (flagScheme S N q).hom ≫ Spec.algebraMap R S ∧
      ∀ i, b ≫ flagSchemeπ R M q i =
        a ≫ flagSchemeπ S N q i ≫ hf.grassmannianSchemeHom (q i) := by
  let φ := (Spec.preimage (a ≫ (flagScheme S N q).hom)).hom
  let _ := φ.toAlgebra
  -- Use the composite as the scalar action so the tower commutes by construction.
  let _ : Algebra R A := (φ.comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S A := .of_algebraMap_eq' rfl
  let a' : Over.mk (Spec.algebraMap S A) ⟶ flagScheme S N q :=
    Over.homMk a (Spec.map_preimage _).symm
  refine ⟨(flagSchemeHomEquiv.symm (hf.flagEquiv q A (flagSchemeHomEquiv a'))).left, ?_, ?_⟩
  · rw [Over.w, ← Category.assoc, ← Spec.map_preimage (a ≫ (flagScheme S N q).hom),
      ← Spec.map_comp]
    simp only [Over.mk_hom, RingHom.algebraMap_toAlgebra, φ, CommRingCat.ofHom_comp,
      CommRingCat.ofHom_hom]
  · intro i
    rw [flagSchemeHomEquiv_symm_apply_π]
    simp only [flagEquiv, Equiv.subtypeEquiv_apply, Equiv.piCongrRight_apply, Pi.map_apply]
    rw [← toSchemeHom_comp_grassmannianSchemeHom, toSchemeHom_flagSchemeHomEquiv_apply,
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

/-- Base change respects restriction to any monotone list of retained steps. -/
@[reassoc]
theorem flagSchemeHom_forget {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    hf.flagSchemeHom q ≫ (flagSchemeForget R M q he).left =
      (flagSchemeForget S N q he).left ≫ hf.flagSchemeHom (q ∘ e) :=
  flagScheme_hom_ext (by simp) fun i ↦ by simp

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
  -- Both scalar actions on P already factor through T.
  have : IsScalarTower R S P :=
    .of_algebraMap_smul fun r x ↦ by
      rw [← algebraMap_smul T (algebraMap R S r) x, ← IsScalarTower.algebraMap_apply R S T,
        algebraMap_smul]
  apply flagScheme_hom_ext
  · rw [Category.assoc, ha.flagSchemeHom_toSpec, hb.flagSchemeHom_toSpec_assoc,
      hc.flagSchemeHom_toSpec, Spec.algebraMap, Spec.algebraMap, Spec.algebraMap,
      ← Spec.map_comp, IsScalarTower.algebraMap_eq R S T, CommRingCat.ofHom_comp]
  · intro i
    rw [Category.assoc, ha.flagSchemeHom_π, hb.flagSchemeHom_π_assoc, hc.flagSchemeHom_π,
      ha.grassmannianSchemeHom_comp hb]
    exact congrArg (_ ≫ ·) ((ha.comp hb).grassmannianSchemeHom_congr _ hc (LinearMap.ext h))

namespace IsBaseChange

variable {R S M N : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] {n : ℕ}

section

variable (q : Fin n → ℕ)

/-- For the identity equivalence, the induced flag map is the identity. -/
@[simp]
theorem flagSchemeHom_refl :
    (ofEquiv (LinearEquiv.refl R M)).flagSchemeHom q = 𝟙 _ := by
  let h := ofEquiv (LinearEquiv.refl R M)
  apply flagScheme_hom_ext
  · simp [Spec.algebraMap, Algebra.algebraMap_self]
  intro i
  have : IsIso (h.grassmannianSchemeHom (q i)) :=
    h.isIso_grassmannianSchemeHom _ Function.bijective_id
  have e : h.grassmannianSchemeHom (q i) = 𝟙 _ := by
    apply (cancel_mono (h.grassmannianSchemeHom (q i))).mp
    rw [Category.id_comp, h.grassmannianSchemeHom_comp h]
    exact (h.comp h).grassmannianSchemeHom_congr _ h (LinearMap.ext fun _ ↦ rfl)
  rw [flagSchemeHom_π, Category.id_comp, e, Category.comp_id]

/-- A change of coordinates on the ambient module gives an isomorphism of flags. -/
instance isIso_flagSchemeHom_ofEquiv [Module R N] (e : M ≃ₗ[R] N) :
    IsIso ((ofEquiv e).flagSchemeHom q) := by
  refine ⟨(ofEquiv e.symm).flagSchemeHom q, ?_, ?_⟩
  · rw [(ofEquiv e.symm).flagSchemeHom_comp (ofEquiv e)
      (ofEquiv (LinearEquiv.refl R N)) q (fun x ↦ e.apply_symm_apply x), flagSchemeHom_refl]
  · rw [(ofEquiv e).flagSchemeHom_comp (ofEquiv e.symm)
      (ofEquiv (LinearEquiv.refl R M)) q (fun x ↦ e.symm_apply_apply x), flagSchemeHom_refl]

/-- The map for the tensor inclusion is the canonical base-change map. -/
theorem flagSchemeHom_tensorProduct [Algebra R S] :
    (TensorProduct.isBaseChange R M S).flagSchemeHom q = flagBaseChangeHom R S M q := by
  apply flagScheme_hom_ext
  · rw [flagSchemeHom_toSpec, flagBaseChangeHom_toSpec]
  intro i
  rw [flagSchemeHom_π, flagBaseChangeHom_π, baseChangeHom_eq_grassmannianSchemeHom]

end

variable [Algebra R S] [Module S N] [Module R N] [IsScalarTower R S N]
  {f : M →ₗ[R] N} (hf : IsBaseChange S f) (q : Fin n → ℕ)

/-- Factor the comparison through the flag scheme of the tensor product. -/
theorem flagSchemeHom_factor :
    (ofEquiv hf.equiv).flagSchemeHom q ≫ flagBaseChangeHom R S M q = hf.flagSchemeHom q := by
  rw [← flagSchemeHom_tensorProduct]
  apply (TensorProduct.isBaseChange R M S).flagSchemeHom_comp _ hf
  intro x
  exact (hf.equiv_tmul 1 x).trans (one_smul S _)

/-- Transport the canonical Cartesian square along the change of coordinates. -/
theorem isPullback_flagSchemeHom :
    IsPullback (hf.flagSchemeHom q) (flagScheme S N q).hom
      (flagScheme R M q).hom (Spec.algebraMap R S) := by
  have hi : IsPullback ((ofEquiv hf.equiv).flagSchemeHom q) (flagScheme S N q).hom
      (flagScheme S (S ⊗[R] M) q).hom (𝟙 _) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [flagSchemeHom_toSpec, Spec.algebraMap, Algebra.algebraMap_self,
      CommRingCat.ofHom_id, Spec.map_id]
  rw [← hf.flagSchemeHom_factor q]
  simpa only [Category.id_comp] using hi.paste_horiz (isPullback_flagBaseChangeHom R S M q)

end IsBaseChange

end
