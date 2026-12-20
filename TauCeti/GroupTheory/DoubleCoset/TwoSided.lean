/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset

/-!
# Two-sided actions on a group

Two homomorphisms into a group define an action by left and inverse right multiplication.
The monoid `H × K` acts on `G` by `(h, k) • g = φ h * g * (ψ k)⁻¹`.

## Main definitions and results

* `TauCeti.TwoSidedAct φ ψ`: the group `G` with the two-sided action of `H × K`.
* `TauCeti.TwoSidedAct.mem_orbit_iff`: the orbits are double cosets of the images.
* `TauCeti.TwoSidedAct.mem_stabilizer_iff`: `(h, k)` stabilizes `g` iff `φ h * g = g * ψ k`.
* `TauCeti.TwoSidedAct.stabilizerOneMulEquiv`: for one injective map on both sides,
  the stabilizer of the identity is the diagonal copy of the source group.
* `TauCeti.TwoSidedAct.map`: the equivariant map of a compatible homomorphism.
-/

public section

namespace TauCeti

section Monoid

variable {H K G H' K' G' : Type*} [Monoid H] [Monoid K] [Group G]
  [Monoid H'] [Monoid K'] [Group G']

/-- A copy of the group `G`, on which the monoid `H × K` acts through the homomorphisms `φ : H →* G`
and `ψ : K →* G` by `(h, k) • g = φ h * g * (ψ k)⁻¹`. -/
@[ext]
structure TwoSidedAct (φ : H →* G) (ψ : K →* G) where
  /-- The element of the group `G`. -/
  val : G

namespace TwoSidedAct

variable {φ : H →* G} {ψ : K →* G} {φ' : H' →* G'} {ψ' : K' →* G'}

instance : SMul (H × K) (TwoSidedAct φ ψ) where
  smul p g := ⟨φ p.1 * g.val * (ψ p.2)⁻¹⟩

@[simp]
theorem val_smul (p : H × K) (g : TwoSidedAct φ ψ) :
    (p • g).val = φ p.1 * g.val * (ψ p.2)⁻¹ :=
  (rfl)

/-- **The two-sided action** `(h, k) • g = φ h * g * (ψ k)⁻¹`. -/
instance : MulAction (H × K) (TwoSidedAct φ ψ) := by
  letI := MulAction.prodOfSMulCommClass G Gᵐᵒᵖ G
  letI := MulAction.compHom G (φ.prodMap ((MulEquiv.inv' G).toMonoidHom.comp ψ))
  exact Function.Injective.mulAction val (fun _ _ h ↦ TwoSidedAct.ext h)
    (fun p g ↦ mul_assoc (φ p.1) g.val (ψ p.2)⁻¹)

/-- A homomorphism `γ : G →* G'` that is compatible with `a : H →* H'` and `b : K →* K'` is
equivariant for the two-sided actions. -/
def map (a : H →* H') (b : K →* K') (γ : G →* G') (hφ : ∀ h, γ (φ h) = φ' (a h))
    (hψ : ∀ k, γ (ψ k) = ψ' (b k)) : TwoSidedAct φ ψ →ₑ[a.prodMap b] TwoSidedAct φ' ψ' where
  toFun g := ⟨γ g.val⟩
  map_smul' p g := TwoSidedAct.ext (by simp [hφ, hψ])

@[simp]
theorem val_map (a : H →* H') (b : K →* K') (γ : G →* G') (hφ : ∀ h, γ (φ h) = φ' (a h))
    (hψ : ∀ k, γ (ψ k) = ψ' (b k)) (g : TwoSidedAct φ ψ) : (map a b γ hφ hψ g).val = γ g.val :=
  (rfl)

end TwoSidedAct

end Monoid

section Group

variable {H K G : Type*} [Monoid H] [Group K] [Group G]

namespace TwoSidedAct

variable {φ : H →* G} {ψ : K →* G}

/-- The orbits of the two-sided action are the double cosets of the images of the two maps. -/
@[simp]
theorem mem_orbit_iff {x y : TwoSidedAct φ ψ} :
    y ∈ MulAction.orbit (H × K) x ↔
      y.val ∈ DoubleCoset.doubleCoset x.val (Set.range φ) (Set.range ψ) := by
  rw [MulAction.mem_orbit_iff, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨⟨h, k⟩, rfl⟩
    exact ⟨φ h, ⟨h, rfl⟩, ψ k⁻¹, ⟨k⁻¹, rfl⟩, by rw [val_smul, map_inv]⟩
  · rintro ⟨_, ⟨h, rfl⟩, _, ⟨k, rfl⟩, he⟩
    exact ⟨(h, k⁻¹), TwoSidedAct.ext (by simpa only [val_smul, map_inv, inv_inv] using he.symm)⟩

end TwoSidedAct

end Group

section Group

variable {H K G : Type*} [Group H] [Group K] [Group G]

namespace TwoSidedAct

variable {φ : H →* G} {ψ : K →* G}

/-- A pair `(h, k)` stabilizes `g` exactly when `φ h * g = g * ψ k`. -/
theorem mem_stabilizer_iff {p : H × K} {g : TwoSidedAct φ ψ} :
    p ∈ MulAction.stabilizer (H × K) g ↔ φ p.1 * g.val = g.val * ψ p.2 := by
  rw [MulAction.mem_stabilizer_iff, TwoSidedAct.ext_iff, val_smul, mul_inv_eq_iff_eq_mul]

/-- If `H` acts on the two sides through the same injective homomorphism, then the stabilizer of `1`
is `H`, embedded as the pairs `(h, h)`. -/
def stabilizerOneMulEquiv (hφ : Function.Injective φ) :
    H ≃* MulAction.stabilizer (H × H) (⟨1⟩ : TwoSidedAct φ φ) where
  toFun h := ⟨(h, h), mem_stabilizer_iff.2 (by simp)⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    have h : φ p.val.1 = φ p.val.2 := by simpa using mem_stabilizer_iff.1 p.property
    exact Subtype.ext (Prod.ext rfl (hφ h))
  map_mul' _ _ := rfl

@[simp]
theorem coe_stabilizerOneMulEquiv (hφ : Function.Injective φ) (h : H) :
    (stabilizerOneMulEquiv hφ h : H × H) = (h, h) :=
  (rfl)

@[simp]
theorem stabilizerOneMulEquiv_symm_apply (hφ : Function.Injective φ)
    (p : MulAction.stabilizer (H × H) (⟨1⟩ : TwoSidedAct φ φ)) :
    (stabilizerOneMulEquiv hφ).symm p = (p : H × H).1 :=
  (rfl)

end TwoSidedAct

end Group

end TauCeti
