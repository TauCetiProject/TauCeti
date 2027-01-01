/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Twisted conjugation

A group endomorphism `F` defines a left action by `y • δ = y * δ * (F y)⁻¹`.
This is the pullback of the commuting actions by left and right multiplication.
Acting by the inverse gives `MonoidHom.twistedConjugate`, with formula `y⁻¹ * δ * F y`.
Its interaction with multiplication of the conjugating element on either side, and with
homomorphisms intertwining two endomorphisms, is recorded here. Such a homomorphism is an
equivariant map for the two twisted conjugation actions (`MonoidHom.twistedConjActionHom`).

Twisted conjugates can be moved into a set by successive approximation along a sequence of subgroups
(`MonoidHom.exists_twistedConjugate_mem_of_forall_exists_prod_inv_mul_mem`). No topology is needed:
it suffices that the products `g 0 * ⋯ * g (k - 1)` of elements `g k` of the subgroups have a limit
with respect to these subgroups.

For a monoid that acts on a group by endomorphisms, the formula `g * a * (σ • g)⁻¹` is used
directly, for instance for cocycles. The identity, composition and inverse laws of twisted
conjugation in this form are `TauCeti.one_mul_mul_smul_one_inv`, `TauCeti.mul_mul_smul_mul_inv` and
`TauCeti.inv_mul_mul_mul_smul_inv_inv`.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {Γ A : Type*} [Monoid Γ] [Group A] [MulDistribMulAction Γ A]

/-- The `σ`-twisted conjugate of `a` by `1` is `a`. -/
theorem one_mul_mul_smul_one_inv (σ : Γ) (a : A) : 1 * a * (σ • (1 : A))⁻¹ = a := by
  rw [smul_one, inv_one, one_mul, mul_one]

/-- The `σ`-twisted conjugate of `a` by `h * g` is the twisted conjugate by `h` of the twisted
conjugate by `g`. -/
theorem mul_mul_smul_mul_inv (σ : Γ) (h g a : A) :
    h * g * a * (σ • (h * g))⁻¹ = h * (g * a * (σ • g)⁻¹) * (σ • h)⁻¹ := by
  simp only [smul_mul', mul_inv_rev, mul_assoc]

/-- The `σ`-twisted conjugation by `g⁻¹` is the inverse of the one by `g`. -/
theorem inv_mul_mul_mul_smul_inv_inv (σ : Γ) (g a : A) :
    g⁻¹ * (g * a * (σ • g)⁻¹) * (σ • g⁻¹)⁻¹ = a := by
  rw [← mul_mul_smul_mul_inv, inv_mul_cancel, one_mul_mul_smul_one_inv]

end TauCeti

namespace MonoidHom

variable {G : Type*} [Group G]

/-- The left twisted conjugation action `y • δ = y * δ * (F y)⁻¹`. Acting by `y⁻¹`
gives the convention `y⁻¹ * δ * F y` for twisted conjugacy. -/
@[instance_reducible] def twistedConjAction (F : G →* G) : MulAction G G :=
  letI := MulAction.prodOfSMulCommClass G Gᵐᵒᵖ G
  MulAction.compHom G ((MonoidHom.id G).prod ((MulEquiv.inv' G).toMonoidHom.comp F))

/-- The pointwise formula for twisted conjugation. Install the `SMul` field locally to use
`•` for this action rather than for the default action by multiplication. -/
@[simp] theorem twistedConjAction_smul (F : G →* G) (y δ : G) :
    letI := F.twistedConjAction.toSMul
    y • δ = y * δ * (F y)⁻¹ :=
  (mul_assoc _ _ _).symm

/-- Membership in the stabilizer of `b` under twisted conjugation, the `F`-centralizer of `b`,
is the equation `j * b * (F j)⁻¹ = b`. -/
theorem mem_stabilizer_twistedConjAction_iff (F : G →* G) (b j : G) :
    j ∈ @MulAction.stabilizer G G _ F.twistedConjAction b ↔ j * b * (F j)⁻¹ = b := by
  let := F.twistedConjAction
  rw [MulAction.mem_stabilizer_iff, twistedConjAction_smul]

/-- If `g` carries `c` to `b` under twisted conjugation and `j` stabilizes `b`, then `j * g` carries
`c` to `b`. -/
theorem mul_mul_inv_eq_of_mem_stabilizer_twistedConjAction (F : G →* G) {b c g j : G}
    (hj : j ∈ @MulAction.stabilizer G G _ F.twistedConjAction b) (hc : g * c * (F g)⁻¹ = b) :
    j * g * c * (F (j * g))⁻¹ = b := by
  calc j * g * c * (F (j * g))⁻¹ = j * (g * c * (F g)⁻¹) * (F j)⁻¹ := by
        rw [map_mul, mul_inv_rev]
        simp only [mul_assoc]
    _ = b := by rw [hc, (F.mem_stabilizer_twistedConjAction_iff b j).mp hj]

/-- The twisted conjugate of `b` by `g`: the `σ`-twisted action of `g⁻¹` on `b`. -/
def twistedConjugate (σ : G →* G) (b g : G) : G :=
  letI := σ.twistedConjAction.toSMul
  g⁻¹ • b

/-- For the endomorphism `σ`, the twisted conjugate is `g⁻¹ * b * σ g`. -/
@[simp] theorem twistedConjugate_apply (σ : G →* G) (b g : G) :
    σ.twistedConjugate b g = g⁻¹ * b * σ g := by
  rw [twistedConjugate, twistedConjAction_smul, map_inv, inv_inv]

/-- Right multiplication of the conjugating element gives a two-sided translation
of the twisted conjugate. -/
theorem twistedConjugate_mul (σ : G →* G) (b g i : G) :
    σ.twistedConjugate b (g * i) = i⁻¹ * σ.twistedConjugate b g * σ i := by
  simp only [twistedConjugate_apply, mul_inv_rev, map_mul, mul_assoc]

/-- Twisted conjugation by `g` and then by `i` is twisted conjugation by `g * i`. -/
theorem twistedConjugate_twistedConjugate (σ : G →* G) (b g i : G) :
    σ.twistedConjugate (σ.twistedConjugate b g) i = σ.twistedConjugate b (g * i) := by
  rw [twistedConjugate_mul, twistedConjugate_apply]

/-- Left multiplication of the conjugating element by `h` is compensated by replacing `b`
with its `σ`-conjugate `h * b * (σ h)⁻¹`. -/
theorem twistedConjugate_mul_left (σ : G →* G) (b h g : G) :
    σ.twistedConjugate (h * b * (σ h)⁻¹) (h * g) = σ.twistedConjugate b g := by
  simp only [twistedConjugate_apply, mul_inv_rev, map_mul, mul_assoc, inv_mul_cancel_left]

/-- Twisted conjugation by an element of square `1` is an involution. -/
theorem mul_mul_mul_inv_mul_inv_of_mul_self_eq_one (τ : G →* G) {a : G} (ha : a * a = 1) (f : G) :
    a * (a * f * (τ a)⁻¹) * (τ a)⁻¹ = f := by
  have hτ : (τ a)⁻¹ * (τ a)⁻¹ = 1 := by rw [← mul_inv_rev, ← map_mul, ha, map_one, inv_one]
  rw [← mul_assoc, ← mul_assoc, ha, one_mul, mul_assoc, hτ, mul_one]

/-- A homomorphism intertwining `σ` with `τ` carries `σ`-twisted conjugates to
`τ`-twisted conjugates. -/
theorem map_twistedConjugate {G' : Type*} [Group G'] {σ : G →* G} {τ : G' →* G'}
    (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) (b g : G) :
    κ (σ.twistedConjugate b g) = τ.twistedConjugate (κ b) (κ g) := by
  simp only [twistedConjugate_apply, map_mul, map_inv, ← MonoidHom.comp_apply, hκ]

/-- A homomorphism intertwining `σ` with `τ` carries an equation `g * b * (σ g)⁻¹ = c` to the same
equation for `τ`. -/
theorem map_mul_map_mul_inv_eq_map {G' : Type*} [DivisionMonoid G'] {σ : G →* G} {τ : G' →* G'}
    {κ : G →* G'} (hκ : κ.comp σ = τ.comp κ) {b c g : G} (h : g * b * (σ g)⁻¹ = c) :
    κ g * κ b * (τ (κ g))⁻¹ = κ c := by
  rw [← h, map_mul, map_mul, map_inv, ← MonoidHom.comp_apply τ, ← hκ, MonoidHom.comp_apply]

/-- Let `κ` be a homomorphism intertwining `σ` with `Ad(t) ∘ τ`. If the `τ`-twisted conjugate of
`b` by `h` is `κ(b') t`, then its twisted conjugate by `h κ(g)` is `κ(g⁻¹ b' σ(g)) t`. -/
theorem twistedConjugate_mul_map_eq {G' : Type*} [Group G'] {σ : G →* G} {τ : G' →* G'}
    {κ : G →* G'} {t : G'} (hκ : ∀ g, κ (σ g) = t * τ (κ g) * t⁻¹) {b h : G'} {b' : G}
    (hb : τ.twistedConjugate b h = κ b' * t) (g : G) :
    τ.twistedConjugate b (h * κ g) = κ (σ.twistedConjugate b' g) * t := by
  rw [twistedConjugate_mul, hb]
  simp [hκ, mul_assoc]

/-- A homomorphism `κ` intertwining `σ` with `τ`, as a map from `G` with the `σ`-twisted
conjugation action to `G'` with the `τ`-twisted one that is equivariant along `κ`. -/
def twistedConjActionHom {G' : Type*} [Group G'] {σ : G →* G} {τ : G' →* G'}
    (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) :
    @MulActionHom G G' κ G σ.twistedConjAction.toSMul G' τ.twistedConjAction.toSMul :=
  @MulActionHom.mk G G' κ G σ.twistedConjAction.toSMul G' τ.twistedConjAction.toSMul κ
    fun x g ↦ by
      have h : κ (σ x) = τ (κ x) := DFunLike.congr_fun hκ x
      simp only [twistedConjAction_smul, map_mul, map_inv, h]

/-- The equivariant map of an intertwining homomorphism `κ` sends `g` to `κ g`. -/
@[simp]
theorem twistedConjActionHom_apply {G' : Type*} [Group G'] {σ : G →* G} {τ : G' →* G'}
    (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) (g : G) :
    twistedConjActionHom κ hκ g = κ g :=
  (rfl)

/-- **Successive approximation for twisted conjugation, without a topology.** Let `F` be a sequence
of subgroups which is complete, in the sense that for all `g k ∈ F k` there is an element that
agrees with every product `g 0 * ⋯ * g (k - 1)` up to right multiplication by an element of `F k`.
Let `T` be a set that contains every `y` which has, for every `k`, a twisted conjugate by an element
of `F k` in `F k * T`. If every element of `F k * T` has a twisted conjugate by an element of `F k`
in `F (k + 1) * T`, for every `k`, then every element of `F 0 * T` has a twisted conjugate by an
element of `F 0` in `T`. -/
theorem exists_twistedConjugate_mem_of_forall_exists_prod_inv_mul_mem {F : ℕ → Subgroup G}
    (hcomplete : ∀ g : ℕ → G, (∀ k, g k ∈ F k) →
      ∃ x, ∀ k, ((List.range k).map g).prod⁻¹ * x ∈ F k) {σ : G →* G} {T : Set G}
    (hT : ∀ y, (∀ k, ∃ g ∈ F k, σ.twistedConjugate y g ∈ (F k : Set G) * T) → y ∈ T)
    (hstep : ∀ k, ∀ y ∈ (F k : Set G) * T, ∃ g ∈ F k,
      σ.twistedConjugate y g ∈ (F (k + 1) : Set G) * T)
    {y : G} (hy : y ∈ (F 0 : Set G) * T) : ∃ g ∈ F 0, σ.twistedConjugate y g ∈ T := by
  choose! g hgF hg using hstep
  -- `z k` is the `k`-th approximation, the twisted conjugate of `y` by `g₀ ⋯ gₖ₋₁`.
  let z : ℕ → G := fun k ↦ k.rec y fun k z ↦ σ.twistedConjugate z (g k z)
  have hz_zero : z 0 = y := rfl
  have hz_succ (k : ℕ) : z (k + 1) = σ.twistedConjugate (z k) (g k (z k)) := rfl
  have hz (k : ℕ) : z k ∈ (F k : Set G) * T := by
    induction k with
    | zero => rw [hz_zero]; exact hy
    | succ k ih => rw [hz_succ]; exact hg k _ ih
  have hzP (k : ℕ) :
      z k = σ.twistedConjugate y ((List.range k).map fun k ↦ g k (z k)).prod := by
    induction k with
    | zero => simp [hz_zero]
    | succ k ih => rw [List.prod_range_succ, ← twistedConjugate_twistedConjugate, ← ih, hz_succ]
  obtain ⟨x, hx⟩ := hcomplete _ fun k ↦ hgF k (z k) (hz k)
  refine ⟨x, by simpa using hx 0, hT _ fun k ↦ ⟨_, inv_mem (hx k), ?_⟩⟩
  rw [twistedConjugate_twistedConjugate, mul_inv_rev, inv_inv, mul_inv_cancel_left, ← hzP]
  exact hz k

end MonoidHom
