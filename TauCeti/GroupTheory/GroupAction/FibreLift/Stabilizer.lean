/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Perm

/-!
# Lifts of a transitive action with prescribed action on one fibre

Let `G` act transitively on `Y`, let `y₀ : Y`, and let the stabilizer of `y₀` act on `X` through
`χ : stabilizer G y₀ →* Equiv.Perm X`. A *lift* of these data is an action
`a : G →* Equiv.Perm (Y × X)` for which `Prod.fst` is equivariant and in which the stabilizer of
`y₀` acts on the fibre `{y₀} × X` through `χ`.

Choose `s y : G` carrying `y₀` to `y`, with `s y₀ = 1`. The element `s y` carries the fibre over
`y₀` to the fibre over `y` by a permutation `α y` of `X`, the *labelling* of the fibre over `y`,
and `α y₀ = 1`. The labellings determine the lift, because
`g * s y = s (g • y) * h` with `h = (s (g • y))⁻¹ * g * s y` in the stabilizer of `y₀`, so that
`a g` sends `(y, x)` to `(g • y, α (g • y) (χ h ((α y)⁻¹ x)))`. Conversely this formula defines a
lift for every `α` with `α y₀ = 1`. So the lifts correspond to the labellings of the fibres over
the points other than `y₀`, and for finite `X` and `Y` there are `(|X|!) ^ (|Y| - 1)` of them.

The lifts are the homomorphisms from `G` to the wreath product `Sym(X) ≀ Sym(Y)`, in its
imprimitive action on `Y × X`, with the given component in `Sym(Y)` and the given restriction to a
point stabilizer.

## Main definitions

* `TauCeti.fiberLiftEquiv`: the bijection between lifts and labellings of the fibres.

## Main results

* `TauCeti.apply_eq_fiberLiftEquiv`: the labelling of the fibre over `y` is the action of `s y` on
  the fibre over `y₀`.
* `TauCeti.fiberLiftEquiv_symm_apply_apply`: the lift with given labellings.
* `TauCeti.natCard_fiberLift`: the number of lifts.

## References

* M. M. Wood, *Mass formulas for local Galois representations to wreath products and cross
  products*, Algebra & Number Theory **2** (2008), 391–405, Lemma 2.2.
-/

public section

noncomputable section

namespace TauCeti

open MulAction

variable {G Y X : Type*} [Group G] [MulAction G Y]

/-- The permutation of `X` by which `g` carries the fibre over `y` to the fibre over `g • y`. -/
private def fiberPerm (a : G →* Equiv.Perm (Y × X)) (ha : ∀ g p, (a g p).1 = g • p.1) (g : G)
    (y : Y) : Equiv.Perm X where
  toFun x := (a g (y, x)).2
  invFun x := ((a g).symm (g • y, x)).2
  left_inv x := by
    have h : (g • y, (a g (y, x)).2) = a g (y, x) := Prod.ext (ha g (y, x)).symm rfl
    simp [h]
  right_inv x := by
    have h : (y, ((a g).symm (g • y, x)).2) = (a g).symm (g • y, x) :=
      Prod.ext (smul_left_cancel g (by simp [← ha])) rfl
    simp [h]

private theorem apply_eq_fiberPerm (a : G →* Equiv.Perm (Y × X))
    (ha : ∀ g p, (a g p).1 = g • p.1) (g : G) (y : Y) (x : X) :
    a g (y, x) = (g • y, fiberPerm a ha g y x) :=
  Prod.ext (ha g _) rfl

variable {y₀ : Y} (s : Y → G) (hs : ∀ y, s y • y₀ = y)

/-- The element `(s (g • y))⁻¹ * g * s y` of the stabilizer of `y₀`. -/
private def stabilizerPart (g : G) (y : Y) : stabilizer G y₀ :=
  ⟨(s (g • y))⁻¹ * g * s y, by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, hs, inv_smul_eq_iff, hs]⟩

private theorem stabilizerPart_mul (g k : G) (y : Y) :
    stabilizerPart s hs (g * k) y = stabilizerPart s hs g (k • y) * stabilizerPart s hs k y :=
  Subtype.ext <| by simp [stabilizerPart, mul_smul, mul_assoc]

/-- The lift in which the fibre over `y` has labelling `α y`. -/
private def liftOfLabelling (χ : stabilizer G y₀ →* Equiv.Perm X) (α : Y → Equiv.Perm X) :
    G →* Equiv.Perm (Y × X) :=
  let f (g : G) (p : Y × X) : Y × X :=
    (g • p.1, α (g • p.1) (χ (stabilizerPart s hs g p.1) ((α p.1)⁻¹ p.2)))
  have hf_one (p : Y × X) : f 1 p = p := by
    have h : stabilizerPart s hs 1 p.1 = 1 := Subtype.ext (by simp [stabilizerPart])
    simp [f, h]
  have hf_mul (g k : G) (p : Y × X) : f (g * k) p = f g (f k p) := by
    simp [f, stabilizerPart_mul, mul_smul]
  MonoidHom.toHomPerm
    { toFun := f
      map_one' := funext hf_one
      map_mul' g k := funext (hf_mul g k) }

private theorem liftOfLabelling_apply (χ : stabilizer G y₀ →* Equiv.Perm X)
    (α : Y → Equiv.Perm X) (g : G) (p : Y × X) :
    liftOfLabelling s hs χ α g p =
      (g • p.1, α (g • p.1) (χ (stabilizerPart s hs g p.1) ((α p.1)⁻¹ p.2))) :=
  rfl

variable (hs₀ : s y₀ = 1) (χ : stabilizer G y₀ →* Equiv.Perm X)

/-- **Lifts of a transitive action are labellings of the fibres.** Let `s y` carry `y₀` to `y`,
with `s y₀ = 1`. The actions of `G` on `Y × X` that lift the action on `Y` and restrict to `χ` on
the fibre over `y₀` correspond to the families `α` of permutations of `X` with `α y₀ = 1`: the
permutation `α y` is the action of `s y` from the fibre over `y₀` to the fibre over `y`. -/
def fiberLiftEquiv :
    {a : G →* Equiv.Perm (Y × X) // (∀ g p, (a g p).1 = g • p.1) ∧
      ∀ (h : stabilizer G y₀) x, a h (y₀, x) = (y₀, χ h x)} ≃
      {α : Y → Equiv.Perm X // α y₀ = 1} where
  toFun a := ⟨fun y ↦ fiberPerm a.val a.property.1 (s y) y₀, by
    ext x
    simp [fiberPerm, hs₀]⟩
  invFun α := ⟨liftOfLabelling s hs χ α.val, fun g p ↦ by rw [liftOfLabelling_apply], fun h x ↦ by
    have hh : stabilizerPart s hs h.val y₀ = h :=
      Subtype.ext (by simp [stabilizerPart, hs₀, mem_stabilizer_iff.1 h.property])
    simp [liftOfLabelling_apply, hh, mem_stabilizer_iff.1 h.property, α.property]⟩
  left_inv := by
    rintro ⟨a, ha, haχ⟩
    refine Subtype.ext <| MonoidHom.ext fun g ↦ Equiv.ext fun ⟨y, x⟩ ↦ ?_
    -- Write `(y, x)` as the image under `s y` of a point of the fibre over `y₀`.
    obtain ⟨z, rfl⟩ := (fiberPerm a ha (s y) y₀).surjective x
    have hz (y : Y) (z : X) : a (s y) (y₀, z) = (y, fiberPerm a ha (s y) y₀ z) := by
      rw [apply_eq_fiberPerm a ha, hs]
    have hg : g * s y = s (g • y) * (stabilizerPart s hs g y : G) := by
      simp [stabilizerPart, mul_assoc]
    have key : a g (y, fiberPerm a ha (s y) y₀ z) =
        (g • y, fiberPerm a ha (s (g • y)) y₀ (χ (stabilizerPart s hs g y) z)) := by
      rw [← hz, ← Equiv.Perm.mul_apply, ← map_mul, hg, map_mul, Equiv.Perm.mul_apply, haχ, hz]
    exact (liftOfLabelling_apply ..).trans (by simpa using key.symm)
  right_inv := by
    rintro ⟨α, hα⟩
    refine Subtype.ext <| funext fun y ↦ Equiv.ext fun x ↦ ?_
    have h : stabilizerPart s hs (s y) y₀ = 1 := Subtype.ext (by simp [stabilizerPart, hs, hs₀])
    simp [fiberPerm, liftOfLabelling_apply, h, hs, hα]

/-- The labelling of the fibre over `y` is the action of `s y` on the fibre over `y₀`. -/
theorem apply_eq_fiberLiftEquiv
    (a : {a : G →* Equiv.Perm (Y × X) // (∀ g p, (a g p).1 = g • p.1) ∧
      ∀ (h : stabilizer G y₀) x, a h (y₀, x) = (y₀, χ h x)}) (y : Y) (x : X) :
    a.val (s y) (y₀, x) = (y, (fiberLiftEquiv s hs hs₀ χ a).val y x) :=
  Prod.ext (by rw [a.property.1, hs]) rfl

/-- The lift with labellings `α` sends `(y, x)` to `(g • y, α (g • y) (χ h ((α y)⁻¹ x)))`, for the
element `h = (s (g • y))⁻¹ * g * s y` of the stabilizer of `y₀`. -/
theorem fiberLiftEquiv_symm_apply_apply (α : {α : Y → Equiv.Perm X // α y₀ = 1}) (g : G)
    (p : Y × X) (h : stabilizer G y₀) (hh : (h : G) = (s (g • p.1))⁻¹ * g * s p.1) :
    ((fiberLiftEquiv s hs hs₀ χ).symm α).val g p =
      (g • p.1, α.val (g • p.1) (χ h ((α.val p.1)⁻¹ p.2))) := by
  obtain rfl : h = stabilizerPart s hs g p.1 := Subtype.ext hh
  exact liftOfLabelling_apply s hs χ α.val g p

omit s hs hs₀ in
/-- **The number of lifts of a transitive action** on `Y` to `Y × X` with prescribed action `χ` of
the stabilizer of `y₀` on the fibre over `y₀` is `(|X|!) ^ (|Y| - 1)`: one labelling of each other
fibre. -/
theorem natCard_fiberLift [IsPretransitive G Y] [Finite Y] [Finite X] :
    Nat.card {a : G →* Equiv.Perm (Y × X) // (∀ g p, (a g p).1 = g • p.1) ∧
      ∀ (h : stabilizer G y₀) x, a h (y₀, x) = (y₀, χ h x)} =
      (Nat.card X).factorial ^ (Nat.card Y - 1) := by
  classical
  choose t ht using fun y ↦ exists_smul_eq G y₀ y
  have hs (y : Y) : Function.update t y₀ 1 y • y₀ = y := by
    obtain rfl | hy := eq_or_ne y y₀
    · simp
    · simp [hy, ht]
  rw [Nat.card_congr (fiberLiftEquiv _ hs (by simp) χ)]
  have e : {α : Y → Equiv.Perm X // α y₀ = 1} ≃ ({y : Y // y ≠ y₀} → Equiv.Perm X) :=
    (Equiv.subtypeEquivRight fun α ↦ by simp [funext_iff]).trans
      (Equiv.subtypePreimage (· = y₀) fun _ ↦ 1)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_perm]
  congr 1
  have := Fintype.ofFinite Y
  simp [Fintype.card_subtype_compl]

end TauCeti
