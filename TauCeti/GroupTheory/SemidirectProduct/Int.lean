/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Homomorphisms from a semidirect product with the integers

Let the integers act on a group `N` through `φ : Multiplicative ℤ →* MulAut N`, and let `σ` be the
generator `inr (ofAdd 1)` of the second factor of `N ⋊[φ] Multiplicative ℤ`. A homomorphism
`f : N →* H` extends to the semidirect product by choosing the image `s` of `σ`. The condition on
`s` is that conjugation by `s` sends `f n` to `f (φ (ofAdd 1) n)` for every `n`. If one such `s`
exists, then all of them are the products `z * s` with `z` in the centralizer of the range of `f`.

## Main definitions

* `SemidirectProduct.liftMint`: the extension of `f` with a prescribed value `s` at `σ`, for `s`
  satisfying the conjugation condition.
* `SemidirectProduct.extensionEquivTransporter`: the extensions of `f` correspond to the elements
  `s` satisfying the conjugation condition.
* `SemidirectProduct.centralizerEquivTransporter`: for one element `s` satisfying the conjugation
  condition, `z ↦ z * s` is a bijection from the centralizer of the range of `f` onto the set of
  all such elements.

## Main results

* `SemidirectProduct.hom_ext_mint`: two homomorphisms are equal if they agree on `N` and at `σ`.
* `SemidirectProduct.comp_liftMint`: composition with a homomorphism of targets.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Lemma VIII.1.4 and its proof.
-/

public section

open Multiplicative

namespace SemidirectProduct

variable {N H K : Type*} [Group N] [Group H] [Group K] {φ : Multiplicative ℤ →* MulAut N}

/-- Two homomorphisms from `N ⋊[φ] Multiplicative ℤ` are equal if they agree on `N` and at the
generator of the integers. -/
theorem hom_ext_mint {F F' : N ⋊[φ] Multiplicative ℤ →* H} (hN : F.comp inl = F'.comp inl)
    (hσ : F (inr (ofAdd 1)) = F' (inr (ofAdd 1))) : F = F' :=
  hom_ext hN (MonoidHom.ext_mint hσ)

/-- If conjugation by `s` induces the automorphism `θ` along `f`, then conjugation by `s ^ k`
induces `θ ^ k`. -/
private theorem map_zpow_apply_eq_conj {θ : MulAut N} {f : N →* H} {s : H}
    (h : ∀ n, s * f n * s⁻¹ = f (θ n)) (k : ℤ) (n : N) :
    f ((θ ^ k) n) = s ^ k * f n * (s ^ k)⁻¹ := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => simp only [zpow_add_one, MulAut.mul_apply, ih, ← h, mul_inv_rev, mul_assoc]
  | pred k ih =>
    have hn : f n = s * f (θ⁻¹ n) * s⁻¹ := by rw [h, MulAut.apply_inv_self]
    rw [zpow_sub_one, MulAut.mul_apply, ih, hn, zpow_sub_one]
    simp [mul_assoc]

/-- The extension of `f : N →* H` to `N ⋊[φ] Multiplicative ℤ` with value `s` at the generator of
the integers, if conjugation by `s` sends `f n` to `f (φ (ofAdd 1) n)` for every `n`. -/
def liftMint (f : N →* H) (s : H) (h : ∀ n, s * f n * s⁻¹ = f (φ (ofAdd 1) n)) :
    N ⋊[φ] Multiplicative ℤ →* H :=
  lift f (zpowersHom H s) fun g ↦ MonoidHom.ext fun n ↦ by
    have hg : φ g = φ (ofAdd 1) ^ g.toAdd := by
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hg, map_zpow_apply_eq_conj h,
      zpowersHom_apply, MulAut.conj_apply]

section liftMint

variable (f : N →* H) (s : H) (h : ∀ n, s * f n * s⁻¹ = f (φ (ofAdd 1) n))

/-- The extension at a general element. -/
theorem liftMint_apply (x : N ⋊[φ] Multiplicative ℤ) :
    liftMint f s h x = f x.left * s ^ x.right.toAdd :=
  (rfl)

/-- The extension agrees with `f` on `N`. -/
@[simp]
theorem liftMint_inl (n : N) : liftMint f s h (inl n) = f n := by
  simp [liftMint_apply]

/-- The extension sends the integer `g` to the corresponding power of `s`. -/
@[simp]
theorem liftMint_inr (g : Multiplicative ℤ) : liftMint f s h (inr g) = s ^ g.toAdd := by
  simp [liftMint_apply]

/-- The extension restricts to `f` on `N`. -/
@[simp]
theorem liftMint_comp_inl : (liftMint f s h).comp inl = f :=
  MonoidHom.ext fun n ↦ by simp

/-- Composition of an extension with a homomorphism `g` extends `g.comp f`, with value `g s` at the
generator. For conjugation by an element this describes the change of the value at the
generator. -/
theorem comp_liftMint (g : H →* K) :
    g.comp (liftMint f s h) =
      liftMint (g.comp f) (g s) fun n ↦ by simp [← h n] :=
  hom_ext_mint (MonoidHom.ext fun n ↦ by simp) (by simp)

end liftMint

/-- Conjugation by the value of a homomorphism at the generator of the integers induces the action
of this generator on `N`. -/
theorem map_inr_ofAdd_one_conj (F : N ⋊[φ] Multiplicative ℤ →* H) (n : N) :
    F (inr (ofAdd 1)) * F (inl n) * (F (inr (ofAdd 1)))⁻¹ = F (inl (φ (ofAdd 1) n)) := by
  simp only [inl_aut, map_mul, map_inv]

/-- The extensions of `f : N →* H` to `N ⋊[φ] Multiplicative ℤ` correspond to the elements `s` of
`H` such that conjugation by `s` sends `f n` to `f (φ (ofAdd 1) n)` for every `n`. The
correspondence is evaluation at the generator of the integers. -/
def extensionEquivTransporter (f : N →* H) :
    {F : N ⋊[φ] Multiplicative ℤ →* H // F.comp inl = f} ≃
      {s : H // ∀ n, s * f n * s⁻¹ = f (φ (ofAdd 1) n)} where
  toFun F := ⟨F.val (inr (ofAdd 1)), fun n ↦ by
    simpa only [← F.property, MonoidHom.comp_apply] using map_inr_ofAdd_one_conj F.val n⟩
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

/-- Let conjugation by `s` send `f n` to `f (θ n)` for every `n`. Then conjugation by `z * s` does
the same if and only if `z` centralizes the range of `f`. -/
theorem forall_mul_conj_eq_iff_mem_centralizer {θ : MulAut N} {f : N →* H} {s : H}
    (h : ∀ n, s * f n * s⁻¹ = f (θ n)) (z : H) :
    (∀ n, z * s * f n * (z * s)⁻¹ = f (θ n)) ↔ z ∈ Subgroup.centralizer (Set.range f) := by
  have key (n : N) : z * s * f n * (z * s)⁻¹ = z * f (θ n) * z⁻¹ := by
    simp only [← h, mul_inv_rev, mul_assoc]
  simp only [key, Subgroup.mem_centralizer_iff, Set.forall_mem_range,
    mul_inv_eq_iff_eq_mul, eq_comm (a := z * _)]
  exact (θ.surjective.forall (p := fun n ↦ f n * z = z * f n)).symm

/-- **The possible values at the generator form a torsor under the centralizer.** If conjugation by
`s` sends `f n` to `f (θ n)` for every `n`, then `z ↦ z * s` is a bijection from the centralizer of
the range of `f` onto the set of all elements with this property. -/
def centralizerEquivTransporter {θ : MulAut N} (f : N →* H)
    (s : {s : H // ∀ n, s * f n * s⁻¹ = f (θ n)}) :
    Subgroup.centralizer (Set.range f) ≃ {s : H // ∀ n, s * f n * s⁻¹ = f (θ n)} :=
  (Equiv.mulRight s.val).subtypeEquiv fun z ↦
    (forall_mul_conj_eq_iff_mem_centralizer s.property z).symm

@[simp]
theorem coe_centralizerEquivTransporter_apply {θ : MulAut N} (f : N →* H)
    (s : {s : H // ∀ n, s * f n * s⁻¹ = f (θ n)}) (z : Subgroup.centralizer (Set.range f)) :
    (centralizerEquivTransporter f s z : H) = z * s :=
  (rfl)

@[simp]
theorem coe_centralizerEquivTransporter_symm_apply {θ : MulAut N} (f : N →* H)
    (s t : {s : H // ∀ n, s * f n * s⁻¹ = f (θ n)}) :
    ((centralizerEquivTransporter f s).symm t : H) = t * (s : H)⁻¹ :=
  (rfl)

end SemidirectProduct
