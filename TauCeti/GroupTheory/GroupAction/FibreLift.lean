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
    Nonempty (f ⁻¹' {y} ≃ f ⁻¹' {q • y}) := by
  have hinv (x : X) : a q⁻¹ (a q x) = x := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  have hinv' (x : X) : a q (a q⁻¹ x) = x := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  refine ⟨⟨fun x ↦ ⟨a q x, ?_⟩, fun x ↦ ⟨a q⁻¹ x, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [Set.mem_preimage, Set.mem_singleton_iff, ha, x.property]
  · rw [Set.mem_preimage, Set.mem_singleton_iff, ha, x.property, inv_smul_smul]
  · exact Subtype.ext (hinv x)
  · exact Subtype.ext (hinv' x)

/-- **The fibres of an equivariant map over one orbit are equivalent.** -/
theorem nonempty_preimage_equiv_preimage_smul [MulAction Q X]
    (hf : ∀ (q : Q) (x : X), f (q • x) = q • f x) (q : Q) (y : Y) :
    Nonempty (f ⁻¹' {y} ≃ f ⁻¹' {q • y}) :=
  nonempty_preimage_equiv_preimage_smul_of_hom (MulAction.toPermHom Q X) hf q y

/-- **Lifting an action along a map with equivalent fibres.** If the fibres of `f` over `y` and
over `q • y` are equivalent for all `q` and `y`, the action of `Q` on `Y` lifts along `f` to an
action on `X`: fixing a point `y₀` of each orbit and an identification of every fibre over that
orbit with the fibre over `y₀`, `Q` acts by moving the base point and keeping the point of the
fibre over `y₀`. -/
theorem exists_hom_perm_apply_eq_smul_of_nonempty_equiv
    (h : ∀ (q : Q) (y : Y), Nonempty (f ⁻¹' {y} ≃ f ⁻¹' {q • y})) :
    ∃ a : Q →* Equiv.Perm X, ∀ (q : Q) (x : X), f (a q x) = q • f x := by
  let r : Y → Y := fun y ↦ (Quotient.mk (orbitRel Q Y) y).out
  have hr (q : Q) (y : Y) : r (q • y) = r y :=
    congrArg Quotient.out (Quotient.sound (mem_orbit y q))
  have he (y : Y) : Nonempty (f ⁻¹' {y} ≃ f ⁻¹' {r y}) := by
    obtain ⟨q, hq⟩ := Quotient.mk_out (s := orbitRel Q Y) y
    have hq' : q • y = r y := hq
    obtain ⟨e⟩ := h q y
    exact ⟨e.trans (Equiv.subtypeEquivRight fun x ↦ by rw [hq'])⟩
  let e : ∀ y, f ⁻¹' {y} ≃ f ⁻¹' {r y} := fun y ↦ (he y).some
  have he_congr {y y' : Y} (hy : y = y') (x : X) (hx : x ∈ f ⁻¹' {y}) (hx' : x ∈ f ⁻¹' {y'}) :
      (e y ⟨x, hx⟩ : X) = e y' ⟨x, hx'⟩ := by
    subst hy
    rfl
  have hmem (x : X) : x ∈ f ⁻¹' {f x} := Set.mem_preimage.2 rfl
  let T := {p : Y × X // p.snd ∈ f ⁻¹' {r p.fst}}
  let _ : MulAction Q T :=
    { smul q p := ⟨(q • p.val.fst, p.val.snd), (hr q p.val.fst).symm ▸ p.property⟩
      one_smul p := Subtype.ext (Prod.ext (one_smul Q p.val.fst) rfl)
      mul_smul q q' p := Subtype.ext (Prod.ext (mul_smul q q' p.val.fst) rfl) }
  let E : X ≃ T :=
    { toFun x := ⟨(f x, e (f x) ⟨x, hmem x⟩), (e (f x) ⟨x, hmem x⟩).property⟩
      invFun p := (e p.val.fst).symm ⟨p.val.snd, p.property⟩
      left_inv x := by
        change ((e (f x)).symm (e (f x) ⟨x, hmem x⟩) : X) = x
        rw [Equiv.symm_apply_apply]
      right_inv p := by
        obtain ⟨⟨y, x⟩, hx⟩ := p
        have hz := ((e y).symm ⟨x, hx⟩).property
        have hzy : f ((e y).symm ⟨x, hx⟩) = y := hz
        refine Subtype.ext (Prod.ext hzy ?_)
        change (e (f ((e y).symm ⟨x, hx⟩)) ⟨_, hmem _⟩ : X) = x
        rw [he_congr hzy _ (hmem _) hz, Subtype.coe_eta, Equiv.apply_symm_apply] }
  let _ := E.mulAction Q
  refine ⟨MulAction.toPermHom Q X, fun q x ↦ ?_⟩
  exact ((e (q • f x)).symm _).property

/-- **An action lifts along `f` exactly when the fibres over each orbit are equivalent.** The
action of `Q` on `Y` lifts to an action on `X` making `f` equivariant if and only if the fibres of
`f` over `y` and over `q • y` are equivalent for all `q` and `y`. -/
theorem exists_hom_perm_apply_eq_smul_iff :
    (∃ a : Q →* Equiv.Perm X, ∀ (q : Q) (x : X), f (a q x) = q • f x) ↔
      ∀ (q : Q) (y : Y), Nonempty (f ⁻¹' {y} ≃ f ⁻¹' {q • y}) :=
  ⟨fun ⟨a, ha⟩ ↦ nonempty_preimage_equiv_preimage_smul_of_hom a ha,
    exists_hom_perm_apply_eq_smul_of_nonempty_equiv⟩

end TauCeti
