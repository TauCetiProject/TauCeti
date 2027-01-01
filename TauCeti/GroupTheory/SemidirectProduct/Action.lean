/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The action of a semidirect product on its normal factor

For groups `N` and `H` and a homomorphism `φ : H →* MulAut N`, the semidirect product `N ⋊[φ] H`
acts on `N` by `g • x = g.left * φ g.right x`: the normal factor acts by left multiplication and
the other factor through `φ`. For `H = MulAut N` and `φ` the identity this is the action of the
holomorph of `N` on `N`.

The normal factor, the kernel of `SemidirectProduct.rightHom`, acts regularly, and the stabilizer
of `1` is the image of `H`. So `N ⋊[φ] H` is a group acting with a regular normal subgroup and a
prescribed point stabilizer. The action is faithful exactly when `φ` is injective.

The action and the two instances for the normal factor are scoped instances, activated by
`open scoped SemidirectProduct.AffineAction`. They are not global because `N ⋊[φ] H` has a second
natural action on `N`, in which the normal factor acts by conjugation and `H` through `φ`.

Conversely, every group acting on a set with a regular normal subgroup is of this form (Dixon and
Mortimer, §7.2): identifying the set with the regular normal subgroup `N` by the orbit map of a
point turns the action into this one, for the point stabilizer acting on `N` by conjugation. That
converse is not proved in this file. Mathlib's `SemidirectProduct.mulEquivSubgroup` supplies only
its underlying group isomorphism, from the semidirect product of a normal subgroup by a complement.

## Main results

* `SemidirectProduct.smul_def`, `SemidirectProduct.inl_smul`, `SemidirectProduct.inr_smul`: the
  formula for the action, and its values on the two factors.
* `SemidirectProduct.stabilizer_one`: the stabilizer of `1` is the range of
  `SemidirectProduct.inr`.
* `SemidirectProduct.faithfulSMul_iff`: the action is faithful if and only if `φ` is injective.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2.
-/

public section

namespace SemidirectProduct

variable {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}

namespace AffineAction

/-- The semidirect product `N ⋊[φ] H` acts on `N` by `g • x = g.left * φ g.right x`. This is a
scoped instance: use `open scoped SemidirectProduct.AffineAction`. -/
scoped instance instSMul : SMul (N ⋊[φ] H) N where
  smul g x := g.left * φ g.right x

end AffineAction

open scoped AffineAction

/-- An element `g` of `N ⋊[φ] H` sends `x : N` to `g.left * φ g.right x`. -/
theorem smul_def (g : N ⋊[φ] H) (x : N) : g • x = g.left * φ g.right x := (rfl)

namespace AffineAction

/-- The semidirect product `N ⋊[φ] H` acts on `N`, the factor `N` by left multiplication and the
factor `H` through `φ`. This is a scoped instance: use
`open scoped SemidirectProduct.AffineAction`. -/
scoped instance instMulAction : MulAction (N ⋊[φ] H) N where
  one_smul x := by simp [smul_def]
  mul_smul g h x := by simp [smul_def, mul_assoc]

/-- The normal factor of `N ⋊[φ] H`, the kernel of the projection to `H`, acts transitively on
`N`. -/
scoped instance : MulAction.IsPretransitive (rightHom : N ⋊[φ] H →* H).ker N where
  exists_smul_eq x y :=
    ⟨⟨inl (y * x⁻¹), by simp [MonoidHom.mem_ker]⟩, by simp [Subgroup.smul_def, smul_def]⟩

/-- The normal factor of `N ⋊[φ] H`, the kernel of the projection to `H`, acts freely on `N`. -/
scoped instance : IsCancelSMul (rightHom : N ⋊[φ] H →* H).ker N :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x hx ↦ by
    have hr : (g : N ⋊[φ] H).right = 1 := by
      rw [← rightHom_eq_right]
      exact MonoidHom.mem_ker.mp g.property
    have hl : (g : N ⋊[φ] H).left = 1 := by simpa [Subgroup.smul_def, smul_def, hr] using hx
    exact Subtype.ext (SemidirectProduct.ext hl hr)

end AffineAction

/-- The factor `N` of `N ⋊[φ] H` acts on `N` by left multiplication. -/
@[simp] theorem inl_smul (n x : N) : (inl n : N ⋊[φ] H) • x = n * x := by
  simp [smul_def]

/-- The factor `H` of `N ⋊[φ] H` acts on `N` through `φ`. -/
@[simp] theorem inr_smul (h : H) (x : N) : (inr h : N ⋊[φ] H) • x = φ h x := by
  simp [smul_def]

/-- In the action of `N ⋊[φ] H` on `N`, the stabilizer of `1` is the image of `H`. -/
theorem stabilizer_one :
    MulAction.stabilizer (N ⋊[φ] H) (1 : N) = (inr : H →* N ⋊[φ] H).range := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, smul_def, map_one, mul_one, MonoidHom.mem_range]
  exact ⟨fun h ↦ ⟨g.right, SemidirectProduct.ext h.symm rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ left_inr k⟩

/-- The action of `N ⋊[φ] H` on `N` is faithful if and only if `φ` is injective. -/
theorem faithfulSMul_iff : FaithfulSMul (N ⋊[φ] H) N ↔ Function.Injective φ := by
  refine ⟨fun h g k hgk ↦ inr_injective (h.eq_of_smul_eq_smul fun x ↦ by simp [hgk]),
    fun h ↦ ⟨fun {g k} hgk ↦ ?_⟩⟩
  have hl : g.left = k.left := by simpa [smul_def] using hgk 1
  refine SemidirectProduct.ext hl (h (MulEquiv.ext fun x ↦ mul_left_cancel (a := g.left) ?_))
  simpa only [smul_def, ← hl] using hgk x

/-!
## Affine actions on cosets

When the action of `M` on `G` descends to `G ⧸ K`, so does the affine action of the
semidirect product. Use `open scoped SemidirectProduct.AffineAction` to enable it.
-/

variable {G M : Type*} [Group G] [Group M] [MulDistribMulAction M G]
  {K : Subgroup G} [MulAction.QuotientAction M K]

namespace AffineAction

/-- Left translation preserves the coset relation after applying the action of `M`. -/
scoped instance instQuotientAction :
    MulAction.QuotientAction (G ⋊[MulDistribMulAction.toMulAut M G] M) K where
  inv_mul_mem x _ _ h :=
    MulAction.QuotientAction.inv_mul_mem x.left
      (MulAction.QuotientAction.inv_mul_mem x.right h)

end AffineAction

/-- The affine action sends a representative to its translate after applying `M`. -/
-- Compute before simp unfolds the subgroup or rewrites the generic quotient action.
@[simp↓]
theorem smul_mk (x : G ⋊[MulDistribMulAction.toMulAut M G] M) (g : G) :
    x • (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk (x.left * (x.right • g)) :=
  MulAction.Quotient.smul_mk K x g

/-- The affine action on cosets factors as the action of `M` followed by translation. -/
theorem smul_quotient (x : G ⋊[MulDistribMulAction.toMulAut M G] M) (q : G ⧸ K) :
    x • q = x.left • x.right • q := by
  induction q using QuotientGroup.induction_on with | H g =>
    rw [smul_mk, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- A coset is fixed exactly when the displacement of its representative lies in `K`. -/
theorem smul_mk_eq_self_iff (x : G ⋊[MulDistribMulAction.toMulAut M G] M) (g : G) :
    x • (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk g ↔
      g⁻¹ * (x.left * (x.right • g)) ∈ K := by
  rw [smul_mk, eq_comm, QuotientGroup.eq]

end SemidirectProduct
