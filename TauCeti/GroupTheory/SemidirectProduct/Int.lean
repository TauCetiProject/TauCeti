/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.GroupAction.ConjAct.Conjugators
import TauCeti.Algebra.Group.Hom.Conj
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Homomorphisms from a semidirect product with the integers

Let the integers act on a group `N` through `φ : Multiplicative ℤ →* MulAut N`, and let `σ` be the
generator `inr (ofAdd 1)` of the second factor of `N ⋊[φ] Multiplicative ℤ`. A homomorphism
`f : N →* H` extends to the semidirect product by choosing the image `s` of `σ`. The condition on
`s` is that conjugation by `s` sends `f n` to `f (φ (ofAdd 1) n)` for every `n`. If one such `s`
exists, then all of them are the products `s * u` with `u` in the centralizer of the range of `f`.

## Main definitions

* `SemidirectProduct.liftMint`: the extension of `f` with a prescribed value `s` at `σ`, for `s`
  satisfying the conjugation condition.
* `SemidirectProduct.extensionEquivTransporter`: the extensions of `f` correspond to the elements
  `s` satisfying the conjugation condition.
* `SemidirectProduct.centralizerEquivExtension`: for one extension `F` of `f`, the centralizer of
  the range of `f` parametrizes all extensions of `f`: the element `u` goes to the extension with
  value `F σ * u` at `σ`.

## Main results

* `SemidirectProduct.hom_ext_mint`: two homomorphisms into a monoid are equal if they agree on `N`
  and at `σ`.
* `SemidirectProduct.comp_liftMint`: composition with a homomorphism of targets.

## References

* Mathlib, `Mathlib.GroupTheory.SemidirectProduct`: `SemidirectProduct.lift`, the extension for an
  arbitrary acting group, of which `SemidirectProduct.liftMint` is the case of the integers.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Lemma VIII.1.4 and its proof.
-/

public section

open Multiplicative

namespace SemidirectProduct

variable {N H K : Type*} [Group N] [Group H] [Group K] {φ : Multiplicative ℤ →* MulAut N}

/-- Two homomorphisms from `N ⋊[φ] Multiplicative ℤ` to a monoid are equal if they agree on `N` and
at the generator of the integers. -/
theorem hom_ext_mint {M : Type*} [Monoid M] {F F' : N ⋊[φ] Multiplicative ℤ →* M}
    (hN : F.comp inl = F'.comp inl) (hσ : F (inr (ofAdd 1)) = F' (inr (ofAdd 1))) : F = F' := by
  have hZ : F.comp inr = F'.comp inr := MonoidHom.ext_mint hσ
  ext x
  simpa only [MonoidHom.comp_apply, ← map_mul, inl_left_mul_inr_right] using
    congrArg₂ (· * ·) (DFunLike.congr_fun hN x.left) (DFunLike.congr_fun hZ x.right)

/-- The extension of `f : N →* H` to `N ⋊[φ] Multiplicative ℤ` with value `s` at the generator of
the integers, if conjugation by `s` sends `f n` to `f (φ (ofAdd 1) n)` for every `n`. -/
def liftMint (f : N →* H) (s : H) (h : ∀ n, s * f n * s⁻¹ = f (φ (ofAdd 1) n)) :
    N ⋊[φ] Multiplicative ℤ →* H :=
  lift f (zpowersHom H s) (f.comp_mulAut_eq_conj_comp fun n ↦ (h n).symm)

section liftMint

variable (f : N →* H) (s : H) (h : ∀ n, s * f n * s⁻¹ = f (φ (ofAdd 1) n))

/-- The extension at a general element. -/
@[simp]
theorem liftMint_apply (x : N ⋊[φ] Multiplicative ℤ) :
    liftMint f s h x = f x.left * s ^ x.right.toAdd := by
  rw [liftMint, lift_apply, zpowersHom_apply]

-- `simp` proves the next two lemmas with `liftMint_apply`, so they have no `simp` attribute.
/-- The extension agrees with `f` on `N`. -/
theorem liftMint_inl (n : N) : liftMint f s h (inl n) = f n := by
  simp [liftMint_apply]

/-- The extension sends the integer `g` to the corresponding power of `s`. -/
theorem liftMint_inr (g : Multiplicative ℤ) : liftMint f s h (inr g) = s ^ g.toAdd := by
  simp [liftMint_apply]

/-- The extension restricts to `f` on `N`. -/
@[simp]
theorem liftMint_comp_inl : (liftMint f s h).comp inl = f :=
  MonoidHom.ext fun n ↦ by simp

/-- The extension restricts to the powers of `s` on the integers. -/
@[simp]
theorem liftMint_comp_inr : (liftMint f s h).comp inr = zpowersHom H s :=
  MonoidHom.ext fun g ↦ by simp

/-- Composition of an extension with a homomorphism `g` extends `g.comp f`, with value `g s` at the
generator. For conjugation by an element this describes the change of the value at the
generator. -/
theorem comp_liftMint (g : H →* K) :
    g.comp (liftMint f s h) =
      liftMint (g.comp f) (g s) fun n ↦ by simp [← h n] :=
  hom_ext_mint (MonoidHom.ext fun n ↦ by simp) (by simp)

end liftMint

/-- The extensions of `f : N →* H` to `N ⋊[φ] Multiplicative ℤ` correspond to the elements `s` of
`H` such that conjugation by `s` sends `f n` to `f (φ (ofAdd 1) n)` for every `n`. The
correspondence is evaluation at the generator of the integers. -/
def extensionEquivTransporter (f : N →* H) :
    {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp inl = f} ≃
      {s : H // ∀ n, s * f n * s⁻¹ = f (φ (ofAdd 1) n)} where
  toFun F := ⟨F.val (inr (ofAdd 1)), fun n ↦ by
    simp only [← F.property, MonoidHom.comp_apply, inl_aut, map_mul, map_inv]⟩
  invFun s := ⟨liftMint f s.val s.property, liftMint_comp_inl f s.val s.property⟩
  left_inv F := Subtype.ext <| hom_ext_mint (by rw [liftMint_comp_inl, F.property]) (by simp)
  right_inv s := Subtype.ext (by simp)

@[simp]
theorem coe_extensionEquivTransporter_apply (f : N →* H)
    (F : {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp inl = f}) :
    (extensionEquivTransporter f F : H) = F.val (inr (ofAdd 1)) :=
  (rfl)

@[simp]
theorem coe_extensionEquivTransporter_symm_apply (f : N →* H)
    (s : {s : H // ∀ n, s * f n * s⁻¹ = f (φ (ofAdd 1) n)}) :
    ((extensionEquivTransporter f).symm s : N ⋊[φ] Multiplicative ℤ →* H) =
      liftMint f s.val s.property :=
  (rfl)

/-- **The extensions form a torsor under the centralizer.** If `F` is one extension of `f : N →* H`
to `N ⋊[φ] Multiplicative ℤ`, then the centralizer of the range of `f` parametrizes all extensions
of `f`. The element `u` goes to the extension whose value at the generator of the integers is the
value of `F` times `u`. -/
def centralizerEquivExtension {f : N →* H}
    (F : {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp inl = f}) :
    Subgroup.centralizer (Set.range f) ≃ {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp inl = f} :=
  (TauCeti.centralizerRangeEquivConjugators (extensionEquivTransporter f F).property).trans
    (extensionEquivTransporter f).symm

@[simp]
theorem centralizerEquivExtension_apply_inr_ofAdd_one {f : N →* H}
    (F : {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp inl = f})
    (u : Subgroup.centralizer (Set.range f)) :
    (centralizerEquivExtension F u).val (inr (ofAdd 1)) = F.val (inr (ofAdd 1)) * u := by
  simp [centralizerEquivExtension]

@[simp]
theorem coe_centralizerEquivExtension_symm_apply {f : N →* H}
    (F F' : {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp inl = f}) :
    ((centralizerEquivExtension F).symm F' : H) =
      (F.val (inr (ofAdd 1)))⁻¹ * F'.val (inr (ofAdd 1)) := by
  simp [centralizerEquivExtension]

end SemidirectProduct
