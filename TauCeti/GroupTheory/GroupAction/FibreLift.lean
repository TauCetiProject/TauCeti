/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Lifting an action along a map whose fibres are equivalent

Let a group `Q` act on `Y` and let `f : X → Y` be any map. An action of `Q` on `X` making `f`
equivariant carries each fibre `f ⁻¹' {y}` bijectively onto `f ⁻¹' {q • y}`. Conversely, if for
every `q` and `y` the two fibres are equivalent, such an action exists: identify each fibre over an
orbit with the fibre over a chosen point of that orbit, and let `Q` move the base point while
keeping the point of that chosen fibre.

So an action on a set of classes lifts to the set of representatives, as an action on sets,
exactly when the fibres over each orbit are pairwise equivalent. No compatibility with any
other structure on `X` is claimed.

## Main results

* `TauCeti.exists_hom_perm_apply_eq_smul_iff`: an action of `Q` on `X` lifting the action on `Y`
  along `f` exists exactly when the fibres of `f` over `y` and over `q • y` are equivalent for all
  `q` and `y`.
* `TauCeti.nonempty_preimage_equiv_preimage_smul`: the fibres of an equivariant map over `y` and
  over `q • y` are equivalent.
-/

public section

namespace TauCeti

open MulAction

variable {Q X Y : Type*} [Group Q] [MulAction Q Y] {f : X → Y}

/-- If `a` lifts the action on `Y` along `f`, it carries the fibre over `y` onto the fibre over
`q • y`. -/
theorem nonempty_preimage_equiv_preimage_smul_of_hom (a : Q →* Equiv.Perm X)
    (ha : ∀ (q : Q) (x : X), f (a q x) = q • f x) (q : Q) (y : Y) :
    Nonempty (f ⁻¹' {y} ≃ f ⁻¹' {q • y}) :=
  ⟨(a q).subtypeEquiv fun x ↦ by simp [ha]⟩

/-- **The fibres of an equivariant map over one orbit are equivalent.** -/
theorem nonempty_preimage_equiv_preimage_smul [MulAction Q X]
    (hf : ∀ (q : Q) (x : X), f (q • x) = q • f x) (q : Q) (y : Y) :
    Nonempty (f ⁻¹' {y} ≃ f ⁻¹' {q • y}) :=
  nonempty_preimage_equiv_preimage_smul_of_hom (MulAction.toPermHom Q X) hf q y

/-- **Lifting an action along a map with equivalent fibres.** If the fibres of `f` over `y` and
over `q • y` are equivalent for all `q` and `y`, the action of `Q` on `Y` lifts along `f`: some
`a : Q →* Equiv.Perm X` makes `f` equivariant. -/
theorem exists_hom_perm_apply_eq_smul_of_nonempty_equiv
    (h : ∀ (q : Q) (y : Y), Nonempty (f ⁻¹' {y} ≃ f ⁻¹' {q • y})) :
    ∃ a : Q →* Equiv.Perm X, ∀ (q : Q) (x : X), f (a q x) = q • f x := by
  -- Pick a point `r y` of each orbit, identify every fibre over that orbit with the fibre over
  -- it, and let `Q` move the base point while keeping the point of the fibre over `r y`.
  let r : Y → Y := fun y ↦ (Quotient.mk (orbitRel Q Y) y).out
  have hr (q : Q) (y : Y) : r (q • y) = r y :=
    congrArg Quotient.out (Quotient.sound (mem_orbit y q))
  have he (y : Y) : Nonempty (f ⁻¹' {y} ≃ f ⁻¹' {r y}) := by
    obtain ⟨q, hq⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.mk_out (s := orbitRel Q Y) y))
    obtain ⟨e⟩ := h q y
    exact ⟨e.trans (Equiv.subtypeEquivRight fun x ↦ by rw [hq])⟩
  let e : ∀ y, f ⁻¹' {y} ≃ f ⁻¹' {r y} := fun y ↦ (he y).some
  let T := Σ y : Y, f ⁻¹' {r y}
  let _ : MulAction Q T :=
    { smul q p := ⟨q • p.1, ⟨p.2, by rw [hr]; exact p.2.property⟩⟩
      one_smul p := Sigma.subtype_ext (one_smul Q p.1) rfl
      mul_smul q q' p := Sigma.subtype_ext (mul_smul q q' p.1) rfl }
  let E : X ≃ T := (Equiv.sigmaPreimageEquiv f).symm.trans (Equiv.sigmaCongrRight e)
  have hE' (x : X) : (E x).1 = f x := by
    rw [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaPreimageEquiv_symm_apply_fst]
  have hE (p : T) : f (E.symm p) = p.1 := by
    rw [← hE', E.apply_symm_apply]
  let _ := E.mulAction Q
  refine ⟨MulAction.toPermHom Q X, fun q x ↦ ?_⟩
  -- The action of `q` on `T` moves only the base point `p.1`.
  rw [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.smul_def, hE, ← hE' x]
  rfl

/-- **An action lifts along `f` exactly when the fibres over each orbit are equivalent.** The
action of `Q` on `Y` lifts to an action on `X` making `f` equivariant if and only if the fibres of
`f` over `y` and over `q • y` are equivalent for all `q` and `y`. -/
theorem exists_hom_perm_apply_eq_smul_iff :
    (∃ a : Q →* Equiv.Perm X, ∀ (q : Q) (x : X), f (a q x) = q • f x) ↔
      ∀ (q : Q) (y : Y), Nonempty (f ⁻¹' {y} ≃ f ⁻¹' {q • y}) :=
  ⟨fun ⟨a, ha⟩ ↦ nonempty_preimage_equiv_preimage_smul_of_hom a ha,
    exists_hom_perm_apply_eq_smul_of_nonempty_equiv⟩

end TauCeti
