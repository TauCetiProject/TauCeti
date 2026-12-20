/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Two-sided actions on a group

Two homomorphisms into a group define an action by left and inverse right multiplication.
-/

public section

namespace TauCeti

section Group

variable {H K G H' K' G' : Type*} [Group H] [Group K] [Group G] [Group H'] [Group K'] [Group G']

/-- A copy of the group `G`, on which the group `H × K` acts through the homomorphisms `φ : H →* G`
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
instance : MulAction (H × K) (TwoSidedAct φ ψ) where
  one_smul g := TwoSidedAct.ext (by simp)
  mul_smul p q g := TwoSidedAct.ext (by simp [mul_assoc])

/-- A pair `(h, k)` stabilizes `g` exactly when `φ h * g = g * ψ k`. -/
theorem mem_stabilizer_iff {p : H × K} {g : TwoSidedAct φ ψ} :
    p ∈ MulAction.stabilizer (H × K) g ↔ φ p.1 * g.val = g.val * ψ p.2 := by
  rw [MulAction.mem_stabilizer_iff, TwoSidedAct.ext_iff, val_smul, mul_inv_eq_iff_eq_mul]

/-- If `H` acts on the two sides through the same injective homomorphism, then the stabilizer of `1`
is `H`, embedded as the pairs `(h, h)`. -/
def stabilizerOneEquiv (hφ : Function.Injective φ) :
    H ≃* MulAction.stabilizer (H × H) (⟨1⟩ : TwoSidedAct φ φ) where
  toFun h := ⟨(h, h), mem_stabilizer_iff.2 (by simp)⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    have h : φ p.val.1 = φ p.val.2 := by simpa using mem_stabilizer_iff.1 p.property
    exact Subtype.ext (Prod.ext rfl (hφ h))
  map_mul' _ _ := rfl

@[simp]
theorem coe_stabilizerOneEquiv (hφ : Function.Injective φ) (h : H) :
    (stabilizerOneEquiv hφ h : H × H) = (h, h) :=
  (rfl)

@[simp]
theorem coe_stabilizerOneEquiv_symm_apply (hφ : Function.Injective φ)
    (p : MulAction.stabilizer (H × H) (⟨1⟩ : TwoSidedAct φ φ)) :
    (stabilizerOneEquiv hφ).symm p = (p : H × H).1 :=
  (rfl)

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

/-- Compatible maps inducing the identity on the ambient group act as the identity. -/
theorem map_id {a : H →* H} {b : K →* K} {γ : G →* G}
    {hφ : ∀ h, γ (φ h) = φ (a h)} {hψ : ∀ k, γ (ψ k) = ψ (b k)}
    (h : ∀ x, γ x = x) (g : TwoSidedAct φ ψ) : map a b γ hφ hψ g = g :=
  TwoSidedAct.ext (h g.val)

/-- Equivariant maps of two-sided actions respect composition of compatible triples. -/
theorem map_comp {H'' K'' G'' : Type*} [Group H''] [Group K''] [Group G'']
    {φ'' : H'' →* G''} {ψ'' : K'' →* G''}
    {a : H →* H'} {b : K →* K'} {γ : G →* G'}
    {a' : H' →* H''} {b' : K' →* K''} {γ' : G' →* G''}
    {a'' : H →* H''} {b'' : K →* K''} {γ'' : G →* G''}
    {hφ : ∀ h, γ (φ h) = φ' (a h)} {hψ : ∀ k, γ (ψ k) = ψ' (b k)}
    {hφ' : ∀ h, γ' (φ' h) = φ'' (a' h)} {hψ' : ∀ k, γ' (ψ' k) = ψ'' (b' k)}
    {hφ'' : ∀ h, γ'' (φ h) = φ'' (a'' h)} {hψ'' : ∀ k, γ'' (ψ k) = ψ'' (b'' k)}
    (h : ∀ x, γ'' x = γ' (γ x)) (g : TwoSidedAct φ ψ) :
    map a'' b'' γ'' hφ'' hψ'' g = map a' b' γ' hφ' hψ' (map a b γ hφ hψ g) :=
  TwoSidedAct.ext (h g.val)

end TwoSidedAct

end Group

end TauCeti
