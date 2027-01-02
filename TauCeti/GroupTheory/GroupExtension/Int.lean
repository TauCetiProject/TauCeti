/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Splitting
import TauCeti.GroupTheory.GroupAction.ConjAct.Conjugators
import TauCeti.Algebra.Group.Hom.Conj
import TauCeti.GroupTheory.GroupExtension.Lift

/-!
# Group extensions of the integers

Let `1 → N → E → ℤ → 1` be a group extension, and let `t ∈ E` be an element over `1 ∈ ℤ`. The
powers of `t` split the extension. So a homomorphism from `E` to a group `H` is the same as a
homomorphism `φ : N → H` together with an element `h ∈ H` such that `φ (t n t⁻¹) = h φ(n) h⁻¹`
for all `n ∈ N`.

## Main definitions

* `GroupExtension.splittingOfInt`: the splitting `k ↦ t ^ k`.
* `GroupExtension.liftOfInt`: the homomorphism `E →* H` with given restriction to `N` and given
  value at `t`.

* `GroupExtension.extensionEquivConjugators`: evaluation at `t` identifies extensions of a
  fixed homomorphism with the compatible images of `t`.
* `GroupExtension.centralizerEquivExtension`: any one extension identifies the centralizer of
  the range with the set of all extensions.

## Main results

* `GroupExtension.monoidHom_ext_of_int`: a homomorphism from `E` is determined by its restriction
  to `N` and its value at `t`.
-/

public section

noncomputable section

namespace GroupExtension

open Multiplicative

variable {N E : Type*} [Group N] [Group E] (S : GroupExtension N E (Multiplicative ℤ)) {t : E}
  (ht : S.rightHom t = ofAdd 1)

/-- The splitting `k ↦ t ^ k` of an extension of `ℤ`, for an element `t` over `1`. -/
def splittingOfInt : S.Splitting where
  toMonoidHom := zpowersHom E t
  rightInverse_rightHom k := by simp [ht, ← ofAdd_zsmul]

@[simp]
theorem splittingOfInt_apply (k : Multiplicative ℤ) : S.splittingOfInt ht k = t ^ k.toAdd := by
  rw [splittingOfInt, Splitting.coe_mk, zpowersHom_apply]

include ht in
/-- A homomorphism from an extension of `ℤ` by `N` is determined by its restriction to `N` and by
its value at one element over `1`. -/
theorem monoidHom_ext_of_int {M : Type*} [Monoid M] {ψ ψ' : E →* M}
    (hN : ψ.comp S.inl = ψ'.comp S.inl) (h : ψ t = ψ' t) : ψ = ψ' := by
  have hs : ψ.comp (zpowersHom E t) = ψ'.comp (zpowersHom E t) :=
    MonoidHom.ext_mint (by simpa using h)
  exact (S.splittingOfInt ht).toSection.hom_ext (fun n ↦ DFunLike.congr_fun hN n)
    fun k ↦ DFunLike.congr_fun hs k

variable {H : Type*} [Group H] (φ : N →* H) (h : H)
  (hφ : ∀ n, φ (S.conjAct t n) = h * φ n * h⁻¹)

/-- **Homomorphisms from an extension of `ℤ`.** Let `t` be an element over `1`. A homomorphism
`φ : N →* H` and an element `h : H` with `φ (t n t⁻¹) = h * φ n * h⁻¹` give a homomorphism
`E →* H` that restricts to `φ` and sends `t` to `h`. -/
def liftOfInt : E →* H :=
  (SemidirectProduct.lift φ (zpowersHom H h) (φ.comp_mulAut_eq_conj_comp fun n ↦ by
    simpa using hφ n)).comp
    (S.splittingOfInt ht).semidirectProductMulEquiv.symm.toMonoidHom

@[simp]
theorem liftOfInt_inl (n : N) : S.liftOfInt ht φ h hφ (S.inl n) = φ n := by
  simp [liftOfInt]

@[simp]
theorem liftOfInt_apply_self : S.liftOfInt ht φ h hφ t = h := by
  have hs := (S.splittingOfInt ht).semidirectProductMulEquiv_symm_splitting (ofAdd 1)
  rw [splittingOfInt_apply, toAdd_ofAdd, zpow_one] at hs
  simp [liftOfInt, hs]

/-- Evaluation at `t` identifies extensions of `φ` with elements that intertwine the two
conjugation actions. -/
def extensionEquivConjugators :
    {F : E →* H // F.comp S.inl = φ} ≃
      {s : H // ∀ n, s * φ n * s⁻¹ = φ (S.conjAct t n)} where
  toFun F := ⟨F.val t, fun n ↦ by
    simp only [← F.property, MonoidHom.comp_apply, S.inl_conjAct_comm,
      map_mul, map_inv]⟩
  invFun s := ⟨S.liftOfInt ht φ s.val (fun n ↦ (s.property n).symm),
    MonoidHom.ext fun n ↦ S.liftOfInt_inl ht φ s.val (fun m ↦ (s.property m).symm) n⟩
  left_inv F := Subtype.ext <| S.monoidHom_ext_of_int ht
    (MonoidHom.ext fun n ↦ by
      simp only [MonoidHom.comp_apply, liftOfInt_inl]
      exact (DFunLike.congr_fun F.property n).symm)
    (by simp only [liftOfInt_apply_self])
  right_inv s := Subtype.ext (by simp only [liftOfInt_apply_self])

/-- Given one extension of `φ`, all extensions are parametrized by the centralizer of its
range. The element `u` multiplies the image of `t` on the right. -/
def centralizerEquivExtension (F : {F : E →* H // F.comp S.inl = φ}) :
    Subgroup.centralizer (Set.range φ) ≃ {F : E →* H // F.comp S.inl = φ} :=
  (TauCeti.centralizerRangeEquivConjugators (S.extensionEquivConjugators ht φ F).property).trans
    (S.extensionEquivConjugators ht φ).symm

@[simp]
theorem coe_extensionEquivConjugators_apply (F : {F : E →* H // F.comp S.inl = φ}) :
    (S.extensionEquivConjugators ht φ F : H) = F.val t := by
  unfold extensionEquivConjugators
  rfl

/-- The extension with prescribed image of the generator is the lift of the given
homomorphism on the kernel. -/
@[simp]
theorem coe_extensionEquivConjugators_symm_apply
    (s : {s : H // ∀ n, s * φ n * s⁻¹ = φ (S.conjAct t n)}) :
    ((S.extensionEquivConjugators ht φ).symm s : E →* H) =
      S.liftOfInt ht φ s.val (fun n ↦ (s.property n).symm) := by
  unfold extensionEquivConjugators
  rfl

@[simp]
theorem centralizerEquivExtension_apply_self (F : {F : E →* H // F.comp S.inl = φ})
    (u : Subgroup.centralizer (Set.range φ)) :
    (S.centralizerEquivExtension ht φ F u).val t = F.val t * u := by
  rw [← coe_extensionEquivConjugators_apply S ht φ]
  rw [centralizerEquivExtension, _root_.Equiv.trans_apply, _root_.Equiv.apply_symm_apply,
    TauCeti.coe_centralizerRangeEquivConjugators_apply, coe_extensionEquivConjugators_apply]

@[simp]
theorem coe_centralizerEquivExtension_symm_apply
    (F F' : {F : E →* H // F.comp S.inl = φ}) :
    ((S.centralizerEquivExtension ht φ F).symm F' : H) = (F.val t)⁻¹ * F'.val t := by
  rw [centralizerEquivExtension, _root_.Equiv.symm_trans_apply, _root_.Equiv.symm_symm,
    TauCeti.coe_centralizerRangeEquivConjugators_symm_apply, coe_extensionEquivConjugators_apply,
    coe_extensionEquivConjugators_apply]

end GroupExtension
