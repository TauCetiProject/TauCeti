/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.GroupAction.ConjAct.Conjugators
import TauCeti.Algebra.Group.Hom.Conj
import TauCeti.GroupTheory.GroupExtension.Int
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Homomorphisms from a semidirect product with the integers

Let the integers act on a group `N` through `φ : Multiplicative ℤ →* MulAut N`, and let `σ` be the
generator `inr (ofAdd 1)` of the second factor of `N ⋊[φ] Multiplicative ℤ`. A homomorphism
`f : N →* H` extends to the semidirect product by choosing the image `s` of `σ`. The condition on
`s` is that conjugation by `s` sends `f n` to `f (φ (ofAdd 1) n)` for every `n`. If one such `s`
exists, then all of them are the products `s * u` with `u` in the centralizer of the range of `f`.

## Main definitions

* `MonoidHom.liftMint`: the extension of `f` with a prescribed value `s` at `σ`, for `s`
  satisfying the conjugation condition.
* `MonoidHom.extensionEquivTransporter`: the extensions of `f` correspond to the elements
  `s` satisfying the conjugation condition.
* `MonoidHom.centralizerEquivExtension`: for one extension `F` of `f`, the centralizer of
  the range of `f` parametrizes all extensions of `f`: the element `u` goes to the extension with
  value `F σ * u` at `σ`.

## Main results

* `MonoidHom.comp_liftMint`: composition with a homomorphism of targets.

## References

* Mathlib, `Mathlib.GroupTheory.SemidirectProduct`: `SemidirectProduct.lift`, the extension for an
  arbitrary acting group, of which `MonoidHom.liftMint` is the case of the integers.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Lemma VIII.1.4 and its proof.
* Tau Ceti, `TauCeti.TameGroup.fiberEquivConjugators` and `TauCeti.TameGroup.centralizerEquivFiber`:
  the analogous constructions for the tame group.
-/

public section

open Multiplicative

variable {N H K : Type*} [Group N] [Group H] [Group K]

namespace MonoidHom

-- `f` comes before `φ`, so that `f.liftMint` passes `f` and not the homomorphism `φ`.
/-- The extension of `f : N →* H` to `N ⋊[φ] Multiplicative ℤ` with value `s` at the generator of
the integers, if conjugation by `s` sends `f n` to `f (φ (ofAdd 1) n)` for every `n`. -/
def liftMint (f : N →* H) {φ : Multiplicative ℤ →* MulAut N}
    (s : H) (h : ∀ n, s * f n * s⁻¹ = f (φ (ofAdd 1) n)) :
    N ⋊[φ] Multiplicative ℤ →* H :=
  SemidirectProduct.lift f (zpowersHom H s) (f.comp_mulAut_eq_conj_comp fun n ↦ (h n).symm)

section liftMint

variable (f : N →* H) {φ : Multiplicative ℤ →* MulAut N}
    (s : H) (h : ∀ n, s * f n * s⁻¹ = f (φ (ofAdd 1) n))

/-- The extension at a general element. -/
@[simp]
theorem liftMint_apply (x : N ⋊[φ] Multiplicative ℤ) :
    f.liftMint s h x = f x.left * s ^ x.right.toAdd := by
  rw [liftMint, SemidirectProduct.lift_apply, zpowersHom_apply]

/-- The extension restricts to `f` on `N`. -/
@[simp]
theorem liftMint_comp_inl : (f.liftMint s h).comp SemidirectProduct.inl = f := by
  rw [liftMint, SemidirectProduct.lift_comp_inl]

/-- The extension restricts to the powers of `s` on the integers. -/
@[simp]
theorem liftMint_comp_inr : (f.liftMint s h).comp SemidirectProduct.inr = zpowersHom H s := by
  rw [liftMint, SemidirectProduct.lift_comp_inr]

/-- Composition of an extension with a homomorphism `g` extends `g.comp f`, with value `g s` at the
generator. For conjugation by an element this describes the change of the value at the
generator. -/
theorem comp_liftMint (g : H →* K) :
    g.comp (f.liftMint s h) = (g.comp f).liftMint (g s) fun n ↦ by simp [← h n] :=
  (SemidirectProduct.toGroupExtension φ).monoidHom_ext_of_int
    (SemidirectProduct.rightHom_inr (ofAdd 1)) (MonoidHom.ext fun n ↦ by simp) (by simp)

end liftMint

private theorem conjAct_inr_ofAdd_one {φ : Multiplicative ℤ →* MulAut N} (n : N) :
    (SemidirectProduct.toGroupExtension φ).conjAct (SemidirectProduct.inr (ofAdd 1)) n =
      φ (ofAdd 1) n := by
  apply (SemidirectProduct.toGroupExtension φ).inl_injective
  rw [GroupExtension.inl_conjAct_comm, SemidirectProduct.toGroupExtension_inl,
    SemidirectProduct.inl_aut, map_inv]

/-- The extensions of `f : N →* H` to `N ⋊[φ] Multiplicative ℤ` correspond to the elements `s` of
`H` such that conjugation by `s` sends `f n` to `f (φ (ofAdd 1) n)` for every `n`. The
correspondence is evaluation at the generator of the integers. -/
noncomputable def extensionEquivTransporter (f : N →* H) {φ : Multiplicative ℤ →* MulAut N} :
    {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp SemidirectProduct.inl = f} ≃
      {s : H // ∀ n, s * f n * s⁻¹ = f (φ (ofAdd 1) n)} :=
  (SemidirectProduct.toGroupExtension φ).extensionEquivTransporter
    (SemidirectProduct.rightHom_inr (ofAdd 1)) f |>.trans
      (Equiv.refl H |>.subtypeEquiv fun s ↦ by
        simp only [Equiv.refl_apply, conjAct_inr_ofAdd_one])

@[simp]
theorem coe_extensionEquivTransporter_apply (f : N →* H) {φ : Multiplicative ℤ →* MulAut N}
    (F : {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp SemidirectProduct.inl = f}) :
    (f.extensionEquivTransporter F : H) = F.val (SemidirectProduct.inr (ofAdd 1)) := by
  unfold extensionEquivTransporter
  -- The semidirect projection is the right map of the associated extension.
  erw [Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  exact (Equiv.refl_apply _).trans (GroupExtension.coe_extensionEquivTransporter_apply
    (SemidirectProduct.toGroupExtension φ) (SemidirectProduct.rightHom_inr (ofAdd 1)) f F)

@[simp]
theorem coe_extensionEquivTransporter_symm_apply (f : N →* H) {φ : Multiplicative ℤ →* MulAut N}
    (s : {s : H // ∀ n, s * f n * s⁻¹ = f (φ (ofAdd 1) n)}) :
    (f.extensionEquivTransporter.symm s : N ⋊[φ] Multiplicative ℤ →* H) =
      f.liftMint s.val s.property := by
  apply (SemidirectProduct.toGroupExtension φ).monoidHom_ext_of_int
    (SemidirectProduct.rightHom_inr (ofAdd 1))
  · rw [SemidirectProduct.toGroupExtension_inl, liftMint_comp_inl]
    exact (f.extensionEquivTransporter.symm s).property
  · rw [← coe_extensionEquivTransporter_apply, Equiv.apply_symm_apply]
    simp

/-- **The extensions form a torsor under the centralizer.** If `F` is one extension of `f : N →* H`
to `N ⋊[φ] Multiplicative ℤ`, then the centralizer of the range of `f` parametrizes all extensions
of `f`. The element `u` goes to the extension whose value at the generator of the integers is the
value of `F` times `u`. -/
noncomputable def centralizerEquivExtension (f : N →* H) {φ : Multiplicative ℤ →* MulAut N}
    (F : {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp SemidirectProduct.inl = f}) :
    Subgroup.centralizer (Set.range f) ≃
      {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp SemidirectProduct.inl = f} :=
  (SemidirectProduct.toGroupExtension φ).centralizerEquivExtension
    (SemidirectProduct.rightHom_inr (ofAdd 1)) f F

@[simp]
theorem centralizerEquivExtension_apply_inr_ofAdd_one (f : N →* H)
    {φ : Multiplicative ℤ →* MulAut N}
    (F : {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp SemidirectProduct.inl = f})
    (u : Subgroup.centralizer (Set.range f)) :
    (f.centralizerEquivExtension F u).val (SemidirectProduct.inr (ofAdd 1)) =
      F.val (SemidirectProduct.inr (ofAdd 1)) * u := by
  exact GroupExtension.centralizerEquivExtension_apply_self
    (SemidirectProduct.toGroupExtension φ) (SemidirectProduct.rightHom_inr (ofAdd 1)) f F u

@[simp]
theorem coe_centralizerEquivExtension_symm_apply (f : N →* H) {φ : Multiplicative ℤ →* MulAut N}
    (F F' : {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp SemidirectProduct.inl = f}) :
    ((f.centralizerEquivExtension F).symm F' : H) =
      (F.val (SemidirectProduct.inr (ofAdd 1)))⁻¹ * F'.val (SemidirectProduct.inr (ofAdd 1)) := by
  exact GroupExtension.coe_centralizerEquivExtension_symm_apply
    (SemidirectProduct.toGroupExtension φ) (SemidirectProduct.rightHom_inr (ofAdd 1)) f F F'

end MonoidHom
