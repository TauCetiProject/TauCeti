/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Two-sided actions on a group

Two homomorphisms into a group define an action by left and inverse right multiplication.
The monoid `H × K` acts on `G` by `(h, k) • g = φ h * g * (ψ k)⁻¹`.

## Main definitions and results

* `TauCeti.TwoSidedAct φ ψ`: the group `G` with the two-sided action of `H × K`.
* `TauCeti.TwoSidedAct.mem_orbit_iff`: the orbits are double cosets of the images.
* `TauCeti.TwoSidedAct.mem_stabilizer_iff`: `(h, k)` stabilizes `g` iff `φ h * g = g * ψ k`.
* `TauCeti.TwoSidedAct.mulEquivStabilizerOne`: for one injective map on both sides,
  the stabilizer of the identity is the diagonal copy of the source group.
* `MonoidHom.twoSidedActToCoset`: projection to the cosets of the right image.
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
instance : MulAction (H × K) (TwoSidedAct φ ψ) where
  one_smul g := TwoSidedAct.ext (by simp)
  mul_smul p q g := TwoSidedAct.ext (by simp [mul_assoc])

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

end TauCeti

namespace MonoidHom

open TauCeti

variable {H K G : Type*} [Monoid H] [Group K] [Group G]

section

variable (φ : H →* G) (ψ : K →* G)

/-- Forget the right action by passing to cosets of its image. The remaining action
on the cosets is left multiplication through `φ`. -/
def twoSidedActToCoset :
    letI := MulAction.compHom (G ⧸ ψ.range) φ
    TwoSidedAct φ ψ →ₑ[MonoidHom.fst H K] G ⧸ ψ.range := by
  letI := MulAction.compHom (G ⧸ ψ.range) φ
  exact {
    toFun x := QuotientGroup.mk x.val
    map_smul' p x := by
      rw [TwoSidedAct.val_smul, MulAction.compHom_smul_def, MulAction.Quotient.smul_mk, smul_eq_mul]
      exact QuotientGroup.mk_mul_of_mem _ (ψ.range.inv_mem ⟨p.2, rfl⟩) }

-- Simplify before the range of a subgroup inclusion reduces to the subgroup.
@[simp↓]
theorem twoSidedActToCoset_apply (x : TwoSidedAct φ ψ) :
    twoSidedActToCoset φ ψ x = QuotientGroup.mk x.val := (rfl)

/-- A left label moves one coset to another exactly when it can be completed
by a right label moving the chosen representatives. -/
theorem smul_twoSidedActToCoset_eq_iff (x y : TwoSidedAct φ ψ) (h : H) :
    letI := MulAction.compHom (G ⧸ ψ.range) φ
    h • twoSidedActToCoset φ ψ x = twoSidedActToCoset φ ψ y ↔ ∃ k : K, (h, k) • x = y := by
  let := MulAction.compHom (G ⧸ ψ.range) φ
  rw [twoSidedActToCoset_apply, twoSidedActToCoset_apply, MulAction.compHom_smul_def,
    MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm, QuotientGroup.eq]
  exact exists_congr fun k ↦ by
    rw [TwoSidedAct.ext_iff, TwoSidedAct.val_smul, mul_inv_eq_iff_eq_mul,
      eq_inv_mul_iff_mul_eq, eq_comm]

end

variable {H' K' G' : Type*} [Monoid H'] [Group K'] [Group G']
  (a : H →* H') (b : K →* K') (γ : G →* G')
  {φ : H →* G} {ψ : K →* G} {φ' : H' →* G'} {ψ' : K' →* G'}
  (hφ : ∀ h, γ (φ h) = φ' (a h)) (hψ : ∀ k, γ (ψ k) = ψ' (b k))

/-- The induced map on cosets, equivariant for the change of left labels. -/
def mapCoset :
    letI := MulAction.compHom (G ⧸ ψ.range) φ
    letI := MulAction.compHom (G' ⧸ ψ'.range) φ'
    G ⧸ ψ.range →ₑ[a] G' ⧸ ψ'.range := by
  letI := MulAction.compHom (G ⧸ ψ.range) φ
  letI := MulAction.compHom (G' ⧸ ψ'.range) φ'
  have hr : ψ.range ≤ ψ'.range.comap γ :=
    MonoidHom.range_le_comap_range_of_comp_eq (f₀ := b) (MonoidHom.ext hψ)
  exact {
    toFun := ψ'.range.quotientMapₑ γ hr
    map_smul' h q := by
      rw [MulAction.compHom_smul_def, MulAction.compHom_smul_def, map_smulₛₗ, hφ] }

@[simp↓]
theorem mapCoset_mk (g : G) :
    mapCoset a b γ hφ hψ (QuotientGroup.mk g) = QuotientGroup.mk (γ g) := by
  unfold mapCoset
  exact Subgroup.quotientMapₑ_mk _ _ _

end MonoidHom

namespace TauCeti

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
def mulEquivStabilizerOne (hφ : Function.Injective φ) :
    H ≃* MulAction.stabilizer (H × H) (⟨1⟩ : TwoSidedAct φ φ) where
  toFun h := ⟨(h, h), mem_stabilizer_iff.2 (by simp)⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    have h : φ p.val.1 = φ p.val.2 := by simpa using mem_stabilizer_iff.1 p.property
    exact Subtype.ext (Prod.ext rfl (hφ h))
  map_mul' _ _ := rfl

@[simp]
theorem coe_mulEquivStabilizerOne_apply (hφ : Function.Injective φ) (h : H) :
    (mulEquivStabilizerOne hφ h : H × H) = (h, h) :=
  (rfl)

@[simp]
theorem mulEquivStabilizerOne_symm_apply (hφ : Function.Injective φ)
    (p : MulAction.stabilizer (H × H) (⟨1⟩ : TwoSidedAct φ φ)) :
    (mulEquivStabilizerOne hφ).symm p = (p : H × H).1 :=
  (rfl)

end TwoSidedAct

end Group

end TauCeti
