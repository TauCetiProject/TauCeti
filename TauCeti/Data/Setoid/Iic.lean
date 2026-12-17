/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Partition

/-!
# Equivalence relations below a fixed one

An equivalence relation `s ≤ π` on `α` is the same as a family of equivalence relations, one on
each class of `π`: restrict `s` to each class, and conversely relate two elements of one class
`c` of `π` when the relation on `c` relates them. This identifies the lower set `Set.Iic π` of
the lattice `Setoid α` with the product of the lattices of equivalence relations on the classes
of `π`. Counting classes, the restriction of `σ ≤ π` to a class `c` of `π` has as many classes as
there are classes of `σ` contained in `c`.

## Main declarations

* `Setoid.iicEquivPi`: the order isomorphism
  `Set.Iic π ≃o ∀ c : Quotient π, Setoid {x // Quotient.mk π x = c}`.
* `Setoid.iicEquivPi_apply`: it restricts `s` to each class of `π`.
* `Setoid.iicEquivPi_symm_apply_rel`: the relation assembled from a family of relations on the
  classes of `π`.
* `Setoid.iicEquivPi_symm_top`: assembling the top relations on the classes of `π` gives `π`.
* `Setoid.iicEquivPi_symm_comap`: assembling the restrictions of `σ ≤ π` gives back `σ`.
* `Setoid.coe_quotientEquivClasses_apply`: Mathlib's `Setoid.quotientEquivClasses` sends a
  point `c` of `α ⧸ π` to the fibre of `Quotient.mk π` over `c`.
* `Setoid.card_quotient_comap_of_le`: the restriction of `σ ≤ π` to a class `c` of `π` has as
  many classes as there are classes of `σ` contained in `c`.
-/

public section

namespace Setoid

variable {α : Type*}

/-- The equivalence relations below `π` correspond to the families of equivalence relations on
the classes of `π`: a relation `s ≤ π` is sent to its restrictions to the classes of `π`, and a
family is sent to the relation that relates two elements of one class `c` of `π` when the
relation on `c` relates them. -/
def iicEquivPi (π : Setoid α) :
    Set.Iic π ≃o ∀ c : Quotient π, Setoid {x // Quotient.mk π x = c} where
  toFun s _ := (s : Setoid α).comap Subtype.val
  invFun r :=
    ⟨{ r x y := ∃ c, ∃ hx : Quotient.mk π x = c, ∃ hy : Quotient.mk π y = c,
          r c ⟨x, hx⟩ ⟨y, hy⟩
       iseqv :=
        { refl := fun x => ⟨_, rfl, rfl, (r _).refl' _⟩
          symm := fun ⟨c, hx, hy, h⟩ => ⟨c, hy, hx, (r c).symm' h⟩
          trans := fun {x y z} ⟨c, hx, hy, h⟩ ⟨c', hy', hz, h'⟩ => by
            obtain rfl : c' = c := hy'.symm.trans hy
            exact ⟨c', hx, hz, (r c').trans' h h'⟩ } },
      fun _ _ ⟨_, hx, hy, _⟩ => Quotient.exact (hx.trans hy.symm)⟩
  left_inv s := Subtype.ext <| ext fun _ _ =>
    ⟨fun ⟨_, _, _, hxy⟩ => hxy, fun hxy => ⟨_, rfl, (Quotient.sound (s.property hxy)).symm, hxy⟩⟩
  right_inv r := funext fun c => ext fun x y =>
    ⟨fun ⟨c', hx, _, h⟩ => by
      obtain rfl : c' = c := hx.symm.trans x.property
      exact h, fun h => ⟨c, x.property, y.property, h⟩⟩
  map_rel_iff' {s t} := by
    constructor
    · intro h x y hxy
      exact h (Quotient.mk π x) (x := ⟨x, rfl⟩) (y := ⟨y, (Quotient.sound (s.property hxy)).symm⟩)
        hxy
    · intro h c x y hxy
      exact h hxy

/-- `Setoid.iicEquivPi` restricts a relation `s ≤ π` to each class of `π`. -/
@[simp]
theorem iicEquivPi_apply (π : Setoid α) (s : Set.Iic π) (c : Quotient π) :
    iicEquivPi π s c = (s : Setoid α).comap Subtype.val := by
  rfl

/-- The relation assembled by `(Setoid.iicEquivPi π).symm` from a family `r` of relations on the
classes of `π` relates `x` and `y` when they lie in one class `c` of `π` and `r c` relates them. -/
theorem iicEquivPi_symm_apply_rel (π : Setoid α) (r : ∀ c : Quotient π,
    Setoid {x // Quotient.mk π x = c}) (x y : α) :
    ((iicEquivPi π).symm r : Setoid α) x y ↔
      ∃ c, ∃ hx : Quotient.mk π x = c, ∃ hy : Quotient.mk π y = c, r c ⟨x, hx⟩ ⟨y, hy⟩ := by
  rfl

/-- Assembling the top relations on the classes of `π` gives `π`. -/
@[simp]
theorem iicEquivPi_symm_top (π : Setoid α) : (iicEquivPi π).symm ⊤ = ⟨π, Set.mem_Iic.2 le_rfl⟩ := by
  refine Subtype.ext <| ext fun x y => ?_
  rw [iicEquivPi_symm_apply_rel]
  exact ⟨fun ⟨_, hx, hy, _⟩ => Quotient.exact (hx.trans hy.symm),
    fun h => ⟨_, rfl, (Quotient.sound h).symm, by simp⟩⟩

/-- Assembling the restrictions of `σ ≤ π` to the classes of `π` gives back `σ`. -/
theorem iicEquivPi_symm_comap {σ π : Setoid α} (h : σ ≤ π) :
    (iicEquivPi π).symm (fun _ => σ.comap Subtype.val) = ⟨σ, h⟩ :=
  (iicEquivPi π).symm_apply_eq.2 (funext fun c => (iicEquivPi_apply π ⟨σ, h⟩ c).symm)

/-- The class that `Setoid.quotientEquivClasses` attaches to a point `c` of `α ⧸ π` is the fibre
of `Quotient.mk π` over `c`. -/
theorem coe_quotientEquivClasses_apply (π : Setoid α) (c : Quotient π) :
    (π.quotientEquivClasses c : Set α) = {x | Quotient.mk π x = c} := by
  induction c using Quotient.inductionOn with
  | h a =>
    rw [quotientEquivClasses_mk_eq]
    exact Set.ext fun _ => Quotient.eq.symm

/-- For `σ ≤ π`, the classes of the restriction of `σ` to the class `c` of `π` correspond to the
classes of `σ` contained in `c`. -/
theorem card_quotient_comap_of_le {σ π : Setoid α} (h : σ ≤ π) (c : Quotient π) :
    Nat.card (Quotient (σ.comap (Subtype.val : {x // Quotient.mk π x = c} → α))) =
      {C ∈ σ.classes | C ⊆ {x | Quotient.mk π x = c}}.ncard := by
  let f : {x // Quotient.mk π x = c} → Set α := fun x => {y | σ y x}
  have hker : σ.comap Subtype.val = ker f := by
    ext x y
    simp only [comap_rel, ker_def, f]
    refine ⟨fun hxy => Set.ext fun z => ⟨fun hz => σ.trans' hz hxy,
      fun hz => σ.trans' hz (σ.symm' hxy)⟩, fun hxy => ?_⟩
    simpa using (Set.ext_iff.1 hxy x).1 (σ.refl' x)
  have hrange : Set.range f = {C ∈ σ.classes | C ⊆ {x | Quotient.mk π x = c}} := by
    ext C
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨σ.mem_classes x, fun z hz => ?_⟩
      exact (Quotient.sound (h hz)).trans x.property
    · rintro ⟨⟨x, rfl⟩, hC⟩
      exact ⟨⟨x, hC (σ.refl' x)⟩, rfl⟩
  rw [hker, Nat.card_congr (quotientKerEquivRange f), hrange, Nat.card_coe_set_eq]

end Setoid
