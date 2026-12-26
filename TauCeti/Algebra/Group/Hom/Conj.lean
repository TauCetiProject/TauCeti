/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Order.Setoid.Basic
import TauCeti.Algebra.Group.Basic

/-!
# Conjugacy of multiplicative homomorphisms

Two multiplicative homomorphisms `φ, ψ : G →* H` into a group `H` are conjugate when they differ by
an inner automorphism of `H`, that is, when there is `c : H` with `c * φ a * c⁻¹ = ψ a` for all
`a : G`. In algebraic topology, when `Y` is path connected and aspherical, free homotopy classes of
maps `X → Y` from a path-connected CW complex correspond to equivalence classes under this setoid on
`π₁(X, x₀) →* π₁(Y, y₀)`.

## Main definitions

* `TauCeti.monoidHomConjSetoid`: the equivalence relation on `G →* H` identifying homomorphisms
  conjugate by an element of `H`, with `TauCeti.monoidHomConjSetoid_iff`.
* `MonoidHom.conj`: the conjugate `g ↦ P * r g * P⁻¹` of a homomorphism `r : G →* M` into a
  monoid by a unit `P : Mˣ`, as for `MulAut.conj`, with `MonoidHom.conj_apply` and
  `MonoidHom.conj_inv_apply`.

## Main results

* `MonoidHom.map_mulAut_zpow_apply_eq_conj`: a homomorphism that intertwines an automorphism with
  conjugation by `h` intertwines the integer powers of both.
* `MonoidHom.comp_mulAut_eq_conj_comp`: the same for an action of `Multiplicative ℤ`, in the form
  of the compatibility hypothesis of `SemidirectProduct.lift`.
-/

public section

namespace TauCeti

/-- **Conjugacy of multiplicative homomorphisms** by inner automorphisms of the target group: two
homomorphisms `φ, ψ : G →* H` are related when there exists `c : H` with `c * φ a * c⁻¹ = ψ a`
for every `a : G`. -/
def monoidHomConjSetoid (G H : Type*) [MulOne G] [Group H] : Setoid (G →* H) where
  r φ ψ := ∃ c : H, ∀ a : G, c * φ a * c⁻¹ = ψ a
  iseqv :=
    { refl := fun φ ↦ ⟨1, fun a ↦ by simp⟩
      symm := fun ⟨c, hc⟩ ↦ ⟨c⁻¹, fun a ↦ by
        have h := congrArg (fun x ↦ c⁻¹ * x * c) (hc a).symm
        simpa [mul_assoc] using h⟩
      trans := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₂ * c₁, fun a ↦ by
        simp [mul_assoc, ← hc₁ a, ← hc₂ a]⟩ }

/-- Two homomorphisms are related by `TauCeti.monoidHomConjSetoid` exactly when they differ by
pointwise conjugation with a single element of the target group. -/
theorem monoidHomConjSetoid_iff {G H : Type*} [MulOne G] [Group H] {φ ψ : G →* H} :
    monoidHomConjSetoid G H φ ψ ↔ ∃ c : H, ∀ a : G, c * φ a * c⁻¹ = ψ a :=
  Iff.rfl

end TauCeti

namespace MonoidHom

/-- The conjugate `g ↦ P * r g * P⁻¹` of a monoid homomorphism `r` by a unit `P`, in the order of
`MulAut.conj`: the composition of `r` with the action of `ConjAct.toConjAct P`. -/
def conj {G M : Type*} [Monoid G] [Monoid M] (r : G →* M) (P : Mˣ) : G →* M :=
  (MulDistribMulAction.toMonoidHom M (ConjAct.toConjAct P)).comp r

@[simp] theorem conj_apply {G M : Type*} [Monoid G] [Monoid M] (r : G →* M) (P : Mˣ) (g : G) :
    r.conj P g = P.val * r g * (P⁻¹).val := by
  simp [conj, ConjAct.units_smul_def]

/-- Conjugating by `P⁻¹` gives `g ↦ P⁻¹ * r g * P`. -/
theorem conj_inv_apply {G M : Type*} [Monoid G] [Monoid M] (r : G →* M) (P : Mˣ) (g : G) :
    r.conj P⁻¹ g = (P⁻¹).val * r g * P.val := by
  rw [conj_apply, inv_inv]

/-- If a homomorphism `φ` intertwines an automorphism `α` with conjugation by `h`, then it
intertwines `α ^ k` with conjugation by `h ^ k`, for each integer `k`. -/
theorem map_mulAut_zpow_apply_eq_conj {N H : Type*} [MulOneClass N] [Group H] (φ : N →* H)
    {α : MulAut N} {h : H} (hα : ∀ n, φ (α n) = h * φ n * h⁻¹) (k : ℤ) (n : N) :
    φ ((α ^ k) n) = h ^ k * φ n * (h ^ k)⁻¹ := by
  simpa using (TauCeti.zpow_conj_of_conj (a := fun j : ℤ ↦ φ ((α ^ j) n)) (h := h)
    (fun j ↦ by rw [← hα, ← MulAut.mul_apply, mul_self_zpow]) k 0).symm

/-- Let `ℤ` act on `N` through `α`. If a homomorphism `φ` intertwines the action of `1` with
conjugation by `h`, then it intertwines the action of each integer `k` with conjugation by `h ^ k`.
This is the compatibility hypothesis of `SemidirectProduct.lift`. -/
theorem comp_mulAut_eq_conj_comp {N H : Type*} [MulOneClass N] [Group H] (φ : N →* H)
    {α : Multiplicative ℤ →* MulAut N} {h : H}
    (hα : ∀ n, φ (α (.ofAdd 1) n) = h * φ n * h⁻¹) (k : Multiplicative ℤ) :
    φ.comp (α k).toMonoidHom = (MulAut.conj (zpowersHom H h k)).toMonoidHom.comp φ := by
  have hk : α k = α (.ofAdd 1) ^ k.toAdd := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  ext n
  simp only [comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, zpowersHom_apply, hk]
  exact φ.map_mulAut_zpow_apply_eq_conj hα k.toAdd n

end MonoidHom
