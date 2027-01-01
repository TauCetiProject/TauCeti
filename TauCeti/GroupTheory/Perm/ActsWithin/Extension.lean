/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.ActsWithin.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.GroupTheory.Perm.ProdCongr

/-!
# Extending permutations of strings on a set of positions

A permutation of strings on a set `I` of positions extends to all strings by leaving the
letters outside `I` fixed. Splitting a string into its restrictions to `I` and its complement
identifies extension with acting on the first factor of a product.

The extension homomorphism `Set.extendPerm` is injective and has range
`TauCeti.actsWithinSubgroup I`. The resulting group isomorphism
`Set.extendPermMulEquiv` recovers the local permutation by restriction.
-/

public section

open Equiv TauCeti

namespace Set

variable {W α : Type*} (I : Set W)

open Classical in
/-- Extend a permutation of the strings on `I` by leaving the letters outside `I` fixed. -/
noncomputable def extendPerm : Perm (I → α) →* Perm (W → α) :=
  (piEquivPiSubtypeProd (· ∈ I) (fun _ ↦ α)).symm.permCongrHom.toMonoidHom.comp
    (Perm.prodCongrReflHom (I → α) ({u // u ∉ I} → α))

/-- In the product of strings on `I` and on its complement, extension acts on the first factor. -/
theorem permCongr_extendPerm [dec : DecidablePred (· ∈ I)] (g : Perm (I → α)) :
    (piEquivPiSubtypeProd (· ∈ I) (fun _ ↦ α)).permCongr (extendPerm I g) =
      g.prodCongr (Equiv.refl ({u // u ∉ I} → α)) := by
  rw [Subsingleton.elim dec (fun u ↦ Classical.propDecidable (u ∈ I))]
  simp [extendPerm, ← permCongr_symm]

/-- Restricting an extended permutation's output to `I` gives the local permutation applied
to the restricted input. -/
@[simp]
theorem domRestrict_extendPerm (g : Perm (I → α)) (x : W → α) :
    I.domRestrict (extendPerm I g x) = g (I.domRestrict x) := by
  funext u
  simp [extendPerm, piEquivPiSubtypeProd_symm_apply, u.property, domRestrict_def]

/-- At a coordinate in `I`, extension applies the local permutation to the restricted input. -/
@[simp]
theorem extendPerm_apply_of_mem (g : Perm (I → α)) (x : W → α) {u : W} (hu : u ∈ I) :
    extendPerm I g x u = g (I.domRestrict x) ⟨u, hu⟩ :=
  domRestrict_eq_iff.mp (domRestrict_extendPerm I g x) u hu

/-- Extending a permutation leaves a coordinate outside `I` fixed. -/
@[simp]
theorem extendPerm_apply_of_notMem (g : Perm (I → α)) (x : W → α) {u : W} (hu : u ∉ I) :
    extendPerm I g x u = x u := by
  simp [extendPerm, piEquivPiSubtypeProd_symm_apply, hu]

/-- An extended permutation changes and reads only the positions in `I`. -/
@[simp]
theorem actsWithin_extendPerm (g : Perm (I → α)) : ActsWithin I (extendPerm I g) := by
  refine actsWithin_iff.2 ⟨fun x _ hu ↦ extendPerm_apply_of_notMem I g x hu, ?_⟩
  intro x y hxy u hu
  have hr : I.domRestrict x = I.domRestrict y := funext fun v ↦ hxy v v.property
  have he : I.domRestrict (extendPerm I g x) = I.domRestrict (extendPerm I g y) := by
    rw [domRestrict_extendPerm, domRestrict_extendPerm, hr]
  exact congrFun he (⟨u, hu⟩ : I)

/-- The extension of a local permutation determines that permutation. -/
theorem extendPerm_injective : Function.Injective (extendPerm (α := α) I) := by
  classical
  rcases subsingleton_or_nontrivial α with hα | hα
  · intro g h _
    exact Subsingleton.elim g h
  · intro g h hgh
    obtain ⟨a⟩ := (inferInstance : Nonempty α)
    let e := piEquivPiSubtypeProd (· ∈ I) (fun _ ↦ α)
    ext y u
    have h := DFunLike.congr_fun (congrArg e.permCongr hgh) (y, fun _ ↦ a)
    simpa [e, permCongr_extendPerm] using congrFun (congrArg Prod.fst h) u

/-- Every permutation acting within `I` is an extension of a local permutation. -/
@[simp]
theorem range_extendPerm : (extendPerm (α := α) I).range = actsWithinSubgroup I := by
  classical
  ext g
  rw [mem_actsWithinSubgroup]
  constructor
  · rintro ⟨q, rfl⟩
    exact actsWithin_extendPerm I q
  intro hg
  rcases subsingleton_or_nontrivial α with hα | hα
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  let e := piEquivPiSubtypeProd (· ∈ I) (fun _ ↦ α)
  let w := e.permCongr g
  -- The action outside I is trivial, so w permutes the first factor in each fibre.
  have hfix (v) : (w v).2 = v.2 := by
    funext u
    simpa [w, e, piEquivPiSubtypeProd_symm_apply, u.property] using
      hg.apply_of_notMem (e.symm v) u.property
  obtain ⟨σ, hσ⟩ := w.exists_prodCongrLeft_eq hfix
  have hfirst (y : I → α) (z : {u // u ∉ I} → α) (v : I) :
      σ z y v = g (e.symm (y, z)) v := by
    simpa [w, e, prodCongrLeft_apply] using
      congrFun (congrArg Prod.fst (DFunLike.congr_fun hσ (y, z))) v
  -- Acting within I makes these permutations independent of the second factor.
  have hconstant (y : I → α) (z : {u // u ∉ I} → α) :
      σ (fun _ ↦ a) y = σ z y := by
    funext u
    have heq : ∀ v ∈ I, e.symm (y, fun _ ↦ a) v = e.symm (y, z) v := by
      intro v hv
      simp [e, piEquivPiSubtypeProd_symm_apply, hv]
    rw [hfirst, hfirst]
    exact hg.apply_eq_apply heq u.property
  refine ⟨σ (fun _ ↦ a), e.permCongr.injective ?_⟩
  rw [permCongr_extendPerm]
  calc
    _ = prodCongrLeft σ := Equiv.ext fun ⟨y, z⟩ ↦ by
      simp [prodCongrLeft_apply, hconstant y z]
    _ = e.permCongr g := hσ

/-- Extension identifies the permutations of strings on `I` with the permutations of all
strings acting within `I`. The inverse recovers the permutation on the restricted strings. -/
noncomputable def extendPermMulEquiv : Perm (I → α) ≃* actsWithinSubgroup (α := α) I :=
  (MonoidHom.ofInjective (extendPerm_injective I)).trans
    (MulEquiv.subgroupCongr (range_extendPerm I))

/-- The underlying permutation of `extendPermMulEquiv` is the extension. -/
@[simp]
theorem coe_extendPermMulEquiv (g : Perm (I → α)) :
    (extendPermMulEquiv I g : Perm (W → α)) = extendPerm I g := by
  simp only [extendPermMulEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply]

/-- Extending the local permutation recovered by the isomorphism gives the original permutation. -/
@[simp]
theorem extendPerm_extendPermMulEquiv_symm (g : actsWithinSubgroup (α := α) I) :
    extendPerm I ((extendPermMulEquiv I).symm g) = (g : Perm (W → α)) := by
  rw [← coe_extendPermMulEquiv, MulEquiv.apply_symm_apply]

/-- The local permutation recovered by the isomorphism acts on a restriction by applying the
original permutation and then restricting. -/
@[simp]
theorem extendPermMulEquiv_symm_apply_domRestrict (g : actsWithinSubgroup (α := α) I) (x : W → α) :
    (extendPermMulEquiv I).symm g (I.domRestrict x) = I.domRestrict ((g : Perm (W → α)) x) := by
  rw [← domRestrict_extendPerm, ← coe_extendPermMulEquiv, MulEquiv.apply_symm_apply]

end Set
