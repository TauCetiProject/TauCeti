/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.IsTensorProduct
import TauCeti.AlgebraicGeometry.Frobenius.Affine

/-!
# Global functions on `Spec R × X` and the partial Frobenius

Let `X` be a scheme over a field `k` and `R` a `k`-algebra. We define the homomorphism
`R ⊗[k] Γ(X, 𝒪_X) → Γ(Spec R × X, 𝒪)`, which is bijective for affine `X`, and show that it is
natural in `R`. If `k` is a finite field with `q` elements, the partial Frobenius `Frob × id_X` of
`Spec R × X` corresponds to the endomorphism `c ⊗ s ↦ c ^ q ⊗ s` of `R ⊗[k] Γ(X, 𝒪_X)`.

The algebra structure on `Γ(X, 𝒪_X)` is an argument, with a proof `hf` that it is the one defined by
the structure morphism of `X`.

## Main declarations

* `AlgebraicGeometry.Scheme.tensorGlobalSections`: the homomorphism
  `R ⊗[k] Γ(X, 𝒪_X) → Γ(Spec R × X, 𝒪)`;
* `AlgebraicGeometry.Scheme.bijective_tensorGlobalSections`: it is bijective if `X` is affine, and
  `AlgebraicGeometry.Scheme.tensorGlobalSectionsEquiv` is the resulting isomorphism;
* `AlgebraicGeometry.Scheme.baseChangeMap_appTop_tensorGlobalSections`: naturality in `R`;
* `AlgebraicGeometry.Scheme.partialFrobenius_appTop_tensorGlobalSections`: compatibility with the
  partial Frobenius.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [Algebra k Γ(X, ⊤)]
  (hf : algebraMap k Γ(X, ⊤) = ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom)
  (R : Type u) [CommRing R] [Algebra k R] {R' : Type u} [CommRing R'] [Algebra k R']

include hf in
/-- The two maps `k → R → Γ(Spec R × X, 𝒪)` and `k → Γ(X, 𝒪_X) → Γ(Spec R × X, 𝒪)` agree. -/
private theorem algebraMap_comp_pullback_fst_appTop (c : k) :
    (pullback.fst (Over.mk (Spec.algebraMap k R)).hom f).appTop
        ((ΓSpecIso (.of R)).inv (algebraMap k R c)) =
      (pullback.snd (Over.mk (Spec.algebraMap k R)).hom f).appTop (algebraMap k Γ(X, ⊤) c) := by
  have h := congr(Hom.appTop $(pullback.condition (f := (Over.mk (Spec.algebraMap k R)).hom)
    (g := f)) ((ΓSpecIso (.of k)).inv c))
  rw [Hom.comp_appTop, Hom.comp_appTop] at h
  have h' := congr($(ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))) c)
  rw [hf]
  exact (congrArg _ h').trans h

/-- The homomorphism `R ⊗[k] Γ(X, 𝒪_X) → Γ(Spec R × X, 𝒪)`, given by the pullbacks of functions
along the two projections. -/
def tensorGlobalSections :
    R ⊗[k] Γ(X, ⊤) →+* Γ(pullback (Over.mk (Spec.algebraMap k R)).hom f, ⊤) :=
  letI : Algebra k Γ(pullback (Over.mk (Spec.algebraMap k R)).hom f, ⊤) :=
    ((pullback.snd (Over.mk (Spec.algebraMap k R)).hom f).appTop.hom.comp
      (algebraMap k Γ(X, ⊤))).toAlgebra
  (Algebra.TensorProduct.lift
    { toRingHom := ((ΓSpecIso (.of R)).inv ≫
        (pullback.fst (Over.mk (Spec.algebraMap k R)).hom f).appTop).hom
      commutes' := algebraMap_comp_pullback_fst_appTop hf R }
    { toRingHom := (pullback.snd (Over.mk (Spec.algebraMap k R)).hom f).appTop.hom
      commutes' := fun _ ↦ rfl } fun _ _ ↦ .all _ _ : R ⊗[k] Γ(X, ⊤) →ₐ[k] _).toRingHom

/-- The function on `Spec R × X` attached to `r ⊗ s` is the product of the pullbacks of `r` and `s`.
This is not a `simp` lemma, since `simp` rewrites the type of `tensorGlobalSections hf R` with
`Over.mk_hom`. The same holds for `tensorGlobalSectionsEquiv_apply`. -/
theorem tensorGlobalSections_tmul (r : R) (s : Γ(X, ⊤)) :
    tensorGlobalSections hf R (r ⊗ₜ s) =
      (pullback.fst (Over.mk (Spec.algebraMap k R)).hom f).appTop ((ΓSpecIso (.of R)).inv r) *
        (pullback.snd (Over.mk (Spec.algebraMap k R)).hom f).appTop s :=
  (rfl)

/-- If `X` is affine, the functions on `Spec R × X` are `R ⊗[k] Γ(X, 𝒪_X)`. -/
theorem bijective_tensorGlobalSections [IsAffine X] :
    Function.Bijective (tensorGlobalSections hf R) := by
  have : IsAffine (Over.mk (Spec.algebraMap k R)).left := inferInstanceAs (IsAffine (Spec _))
  have h₀ := isPushout_appTop_of_isPullback
    (IsPullback.of_hasPullback (Over.mk (Spec.algebraMap k R)).hom f)
  let φ : CommRingCat.of k ⟶ .of R := CommRingCat.ofHom (algebraMap k R)
  have h : IsPushout φ (CommRingCat.ofHom (algebraMap k Γ(X, ⊤)))
      ((ΓSpecIso (.of R)).inv ≫ (pullback.fst (Over.mk (Spec.algebraMap k R)).hom f).appTop)
      (pullback.snd (Over.mk (Spec.algebraMap k R)).hom f).appTop := by
    refine h₀.of_iso (ΓSpecIso (.of k)) (ΓSpecIso (.of R)) (Iso.refl _) (Iso.refl _)
      (ΓSpecIso_naturality φ) ?_ (by simp) (by simp)
    rw [hf]
    simp
  algebraize [((ΓSpecIso (.of R)).inv ≫
      (pullback.fst (Over.mk (Spec.algebraMap k R)).hom f).appTop).hom,
    (pullback.snd (Over.mk (Spec.algebraMap k R)).hom f).appTop.hom,
    (pullback.snd (Over.mk (Spec.algebraMap k R)).hom f).appTop.hom.comp (algebraMap k Γ(X, ⊤))]
  have : IsScalarTower k R Γ(pullback (Over.mk (Spec.algebraMap k R)).hom f, ⊤) :=
    .of_algebraMap_eq fun c ↦ (algebraMap_comp_pullback_fst_appTop hf R c).symm
  have : Algebra.IsPushout k R Γ(X, ⊤) Γ(pullback (Over.mk (Spec.algebraMap k R)).hom f, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp h
  convert (Algebra.IsPushout.equiv k R Γ(X, ⊤)
    Γ(pullback (Over.mk (Spec.algebraMap k R)).hom f, ⊤)).bijective using 1
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul r s => rw [tensorGlobalSections_tmul, Algebra.IsPushout.equiv_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The isomorphism `R ⊗[k] Γ(X, 𝒪_X) ≃ Γ(Spec R × X, 𝒪)` for an affine scheme `X`. -/
def tensorGlobalSectionsEquiv [IsAffine X] :
    R ⊗[k] Γ(X, ⊤) ≃+* Γ(pullback (Over.mk (Spec.algebraMap k R)).hom f, ⊤) :=
  .ofBijective _ (bijective_tensorGlobalSections hf R)

theorem tensorGlobalSectionsEquiv_apply [IsAffine X] (x : R ⊗[k] Γ(X, ⊤)) :
    tensorGlobalSectionsEquiv hf R x = tensorGlobalSections hf R x :=
  (rfl)

variable {R} in
/-- The homomorphism `R ⊗[k] Γ(X, 𝒪_X) → Γ(Spec R × X, 𝒪)` is natural in `R`. -/
theorem baseChangeMap_appTop_tensorGlobalSections (ψ : R →ₐ[k] R')
    (x : R ⊗[k] Γ(X, ⊤)) :
    (baseChangeMap f (specOverMap ψ)).appTop (tensorGlobalSections hf R x) =
      tensorGlobalSections hf R' (Algebra.TensorProduct.rTensor _ ψ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r s =>
    have h₁ := congr(Hom.appTop $(baseChangeMap_fst f (specOverMap ψ)) ((ΓSpecIso (.of R)).inv r))
    have h₂ := congr(Hom.appTop $(baseChangeMap_snd f (specOverMap ψ)) s)
    have h₃ := congr($(ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ.toRingHom)) r)
    rw [Hom.comp_appTop, CommRingCat.comp_apply] at h₁
    rw [Hom.comp_appTop, CommRingCat.comp_apply] at h₂
    rw [tensorGlobalSections_tmul, map_mul]
    refine (congrArg₂ (· * ·) (h₁.trans ?_) h₂).trans (tensorGlobalSections_tmul hf R' _ _).symm
    rw [Hom.comp_appTop, specOverMap_left]
    exact congrArg _ h₃.symm

variable {p : ℕ} [Fact p.Prime] [CharP k p] {a : ℕ} (ha : Nat.card k = p ^ a)

/-- On `R ⊗[k] Γ(X, 𝒪_X)` the partial Frobenius `Frob × id_X` of `Spec R × X` is
`c ⊗ s ↦ c ^ q ⊗ s`, for `q` the number of elements of `k`. -/
theorem partialFrobenius_appTop_tensorGlobalSections [Fintype k] (x : R ⊗[k] Γ(X, ⊤)) :
    (partialFrobenius (IsPullback.of_hasPullback (Over.mk (Spec.algebraMap k R)).hom f).flip
        ha).appTop (tensorGlobalSections hf R x) =
      tensorGlobalSections hf R
        (Algebra.TensorProduct.rTensor _ (FiniteField.frobeniusAlgHom k R) x) := by
  rw [partialFrobenius_eq_baseChangeMap, qPowerFrobeniusOver_eq_specOverMap,
    baseChangeMap_appTop_tensorGlobalSections]

end AlgebraicGeometry.Scheme
