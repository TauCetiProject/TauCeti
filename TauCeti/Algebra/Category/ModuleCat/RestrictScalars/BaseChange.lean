/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Pseudofunctor
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Base change commutes with restriction of scalars along coefficient-linear homomorphisms

Fix a commutative ring `k`, two `k`-algebras `Λ` and `Λ'` and a morphism `f : R ⟶ S` of commutative
`k`-algebras. Let `σ : R ⊗[k] Λ' → R ⊗[k] Λ` and `τ : S ⊗[k] Λ' → S ⊗[k] Λ` be ring homomorphisms
which fix the coefficients `R` and `S` and are intertwined by `f ⊗ id`, for example the scalar
extensions of a homomorphism `Λ' → Λ`, or, for `Λ' = Λ`, automorphisms which do not come from `Λ`.
Then base change `M ↦ S ⊗[R] M` along `f` (`CommAlgCat.moduleCatBaseChange`) commutes with
restriction of scalars along `σ` and `τ`, by the identity on tensors. The first assumption makes the
restriction of `M` along `σ` the same `R`-module as `M`, and the second makes the identity of
`S ⊗[R] M` linear over `S ⊗[k] Λ'`.

* `CommAlgCat.moduleCatBaseChangeCompRestrictScalars`: the comparison.
* `CommAlgCat.moduleCatBaseChangeCompRestrictScalars_hom_app_hom_tmul` and
  `CommAlgCat.moduleCatBaseChangeCompRestrictScalars_inv_app_hom_tmul`: it is the identity on
  tensors.
-/

public section

open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra

universe w v v' u

namespace CommAlgCat

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]
  {Λ' : Type v'} [Ring Λ'] [Algebra k Λ'] {R S : CommAlgCat.{u} k}

variable {f : R ⟶ S} {σ : R ⊗[k] Λ' →+* R ⊗[k] Λ} {τ : S ⊗[k] Λ' →+* S ⊗[k] Λ}
  (hσ : ∀ r, σ (algebraMap R (R ⊗[k] Λ') r) = algebraMap R (R ⊗[k] Λ) r)
  (hτ : ∀ s, τ (algebraMap S (S ⊗[k] Λ') s) = algebraMap S (S ⊗[k] Λ) s)
  (hf : ∀ x, Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (σ x) =
    τ (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ') x))

include hτ hf in
private lemma map_tmul_of_semiconj (s : S) (l : Λ') :
    τ (s ⊗ₜ[k] l) = algebraMap S (S ⊗[k] Λ) s *
      Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (σ (1 ⊗ₜ[k] l)) := by
  rw [hf, ← hτ s, ← map_mul]
  simp

/-- The identity of `S ⊗[R] M`, from the base change of `M` to that of its restriction. -/
private noncomputable def baseChangeRestrictAddEquiv (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    (moduleCatBaseChange Λ f).obj M ≃+
      (moduleCatBaseChange Λ' f).obj ((ModuleCat.restrictScalars σ).obj M) :=
  letI := f.hom.toRingHom.toAlgebra
  ((σ.restrictScalarsLinearEquiv hσ M).lTensor S).toAddEquiv

private lemma baseChangeRestrictAddEquiv_tmul (M : ModuleCat.{u} (R ⊗[k] Λ)) (s : S) (m : M) :
    baseChangeRestrictAddEquiv (f := f) hσ M (moduleCatBaseChangeTmul Λ f s m) =
      moduleCatBaseChangeTmul Λ' f s (N := (ModuleCat.restrictScalars σ).obj M) m :=
  letI := f.hom.toRingHom.toAlgebra
  -- Both sides are the raw tensor `s ⊗ m`.
  (congrArg _ (moduleCatBaseChangeTmul_def Λ f s m)).trans <|
    (congrArg (s ⊗ₜ[R] ·) (σ.restrictScalarsLinearEquiv_apply hσ M m)).trans
      (moduleCatBaseChangeTmul_def Λ' f s (N := (ModuleCat.restrictScalars σ).obj M) m).symm

include hτ hf in
private lemma baseChangeRestrictAddEquiv_smul (M : ModuleCat.{u} (R ⊗[k] Λ)) (t : S ⊗[k] Λ')
    (x : (moduleCatBaseChange Λ f).obj M) :
    baseChangeRestrictAddEquiv hσ M (τ t • x) = t • baseChangeRestrictAddEquiv hσ M x := by
  induction t using TensorProduct.inductionOn with
  | tmul s l =>
    induction x using moduleCatBaseChange_obj_inductionOn with
    | tmul s' m =>
      rw [map_tmul_of_semiconj hτ hf, mul_smul, tensorProductMap_smul_moduleCatBaseChangeTmul,
        algebraMap_smul_moduleCatBaseChangeTmul, baseChangeRestrictAddEquiv_tmul,
        baseChangeRestrictAddEquiv_tmul]
      -- `1 ⊗ l` acts on the restriction as its image under `σ` acts on `M`, by
      -- `ModuleCat.restrictScalars.smul_def`.
      exact (tmul_smul_moduleCatBaseChangeTmul Λ' f (N := (ModuleCat.restrictScalars σ).obj M)
        s s' l m).symm
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | add t t' ht ht' => rw [map_add, add_smul, map_add, ht, ht', add_smul]

/-- The component at `M` of `CommAlgCat.moduleCatBaseChangeCompRestrictScalars`. -/
private noncomputable def baseChangeRestrictIso (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    (ModuleCat.restrictScalars τ).obj ((moduleCatBaseChange Λ f).obj M) ≅
      (moduleCatBaseChange Λ' f).obj ((ModuleCat.restrictScalars σ).obj M) :=
  τ.restrictScalarsIsoOfAddEquiv (baseChangeRestrictAddEquiv hσ M)
    (baseChangeRestrictAddEquiv_smul hσ hτ hf M)

private lemma baseChangeRestrictIso_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ)) (s : S) (m : M) :
    (baseChangeRestrictIso hσ hτ hf M).hom.hom (moduleCatBaseChangeTmul Λ f s m) =
      moduleCatBaseChangeTmul Λ' f s (N := (ModuleCat.restrictScalars σ).obj M) m :=
  (τ.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _).trans (baseChangeRestrictAddEquiv_tmul hσ M s m)

/-- **Base change commutes with restriction of scalars** along homomorphisms
`σ : R ⊗[k] Λ' → R ⊗[k] Λ` and `τ : S ⊗[k] Λ' → S ⊗[k] Λ` which fix the coefficients and are
intertwined by `f ⊗ id`. The comparison is the identity on tensors. -/
noncomputable def moduleCatBaseChangeCompRestrictScalars :
    moduleCatBaseChange Λ f ⋙ ModuleCat.restrictScalars.{u} τ ≅
      ModuleCat.restrictScalars.{u} σ ⋙ moduleCatBaseChange Λ' f :=
  NatIso.ofComponents (baseChangeRestrictIso hσ hτ hf) fun {M N} φ => by
    ext x
    induction x using moduleCatBaseChange_obj_inductionOn with
    | tmul s m =>
      -- Both composites send `s ⊗ m` to `s ⊗ φ m`; restriction of scalars does not change maps.
      exact ((congrArg (baseChangeRestrictIso hσ hτ hf N).hom.hom
          (moduleCatBaseChange_map_hom_tmul Λ f φ s m)).trans
        (baseChangeRestrictIso_hom_tmul hσ hτ hf N s (φ.hom m))).trans
        ((congrArg ((moduleCatBaseChange Λ' f).map ((ModuleCat.restrictScalars σ).map φ)).hom
          (baseChangeRestrictIso_hom_tmul hσ hτ hf M s m)).trans
        (moduleCatBaseChange_map_hom_tmul Λ' f ((ModuleCat.restrictScalars σ).map φ) s m)).symm
    | add x y hx hy =>
      exact (map_add _ _ _).trans ((congrArg₂ _ hx hy).trans (map_add _ _ _).symm)

/-- The comparison sends `s ⊗ m` to `s ⊗ m`. -/
lemma moduleCatBaseChangeCompRestrictScalars_hom_app_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    ((moduleCatBaseChangeCompRestrictScalars hσ hτ hf).hom.app M).hom
        (moduleCatBaseChangeTmul Λ f s m) =
      moduleCatBaseChangeTmul Λ' f s (N := (ModuleCat.restrictScalars σ).obj M) m :=
  -- The component of the comparison at `M` is `baseChangeRestrictIso`, by definition.
  baseChangeRestrictIso_hom_tmul hσ hτ hf M s m

/-- The inverse comparison sends `s ⊗ m` to `s ⊗ m`. -/
lemma moduleCatBaseChangeCompRestrictScalars_inv_app_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    ((moduleCatBaseChangeCompRestrictScalars hσ hτ hf).inv.app M).hom
        (moduleCatBaseChangeTmul Λ' f s (N := (ModuleCat.restrictScalars σ).obj M) m) =
      moduleCatBaseChangeTmul Λ f s m :=
  -- The component of the comparison at `M` is `baseChangeRestrictIso`, by definition.
  (congrArg _ (baseChangeRestrictIso_hom_tmul hσ hτ hf M s m).symm).trans
    ((baseChangeRestrictIso hσ hτ hf M).hom_inv_id_apply _)

end CommAlgCat
