/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Fixed points of semilinear actions that permute the components

Let a group `G` act on a ring `S` and transitively on a finite set `X`, and let `e x`, `x ∈ X`, be
complete orthogonal idempotents of `S` with `g • e x = e (g • x)`. So `S` is a product of rings that
`G` permutes. Let `M` be an `S`-module with a semilinear action of `G`. This file proves that the
elements of `M` fixed by `G` are the elements of one component `e x • M` fixed by the stabilizer of
`x`: the isomorphism multiplies by `e x`, and its inverse sends `m` to the sum of the translates of
`m`, one in each component.

This is Shapiro's lemma in degree zero for `M`, which is induced from the action of the stabilizer
on `e x • M`. Examples are the algebra `L ⊗[K] K_v = ∏ L_w` of a Galois extension `L / K` of number
fields, where the stabilizer of `w` is its decomposition group, and the cyclotomic component ring in
the theory of `(φ, Γ)`-modules, where the stabilizer is the group `Γ_K` of one component.

## Main declarations

* `TauCeti.componentFixedPoints`: the elements of `e x • M` fixed by the stabilizer of `x`.
* `TauCeti.fixedPointsEquivComponent`: the isomorphism from the fixed points of `M`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Remark 9.5.3.
-/

public section

open MulAction

namespace TauCeti

variable {G S M X : Type*} [Group G] [MulAction G X] [Semiring S] [AddCommMonoid M]
  [Module S M] [DistribMulAction G M]

variable (G M) in
/-- The elements of the component `e x • M` that are fixed by the stabilizer of `x`. -/
def componentFixedPoints (e : X → S) (x : X) : AddSubmonoid M where
  carrier := {m | e x • m = m ∧ ∀ g ∈ stabilizer G x, g • m = m}
  zero_mem' := ⟨smul_zero _, fun _ _ ↦ smul_zero _⟩
  add_mem' hm hn := ⟨by rw [smul_add, hm.1, hn.1],
    fun g hg ↦ by rw [smul_add, hm.2 g hg, hn.2 g hg]⟩

@[simp]
theorem mem_componentFixedPoints {e : X → S} {x : X} {m : M} :
    m ∈ componentFixedPoints G M e x ↔ e x • m = m ∧ ∀ g ∈ stabilizer G x, g • m = m := Iff.rfl

/-- Two translates of a fixed point of the stabilizer of `x` agree if they lie in the same
component. -/
theorem smul_eq_smul_of_mem_componentFixedPoints {e : X → S} {x : X} {m : M}
    (hm : m ∈ componentFixedPoints G M e x) {g h : G} (hgh : g • x = h • x) : g • m = h • m := by
  rw [← inv_smul_eq_iff, ← mul_smul]
  exact hm.2 _ (by rw [mem_stabilizer_iff, mul_smul, hgh, inv_smul_smul])

variable [SMul G S] [SMulDistribClass G S M] {e : X → S} (hG : ∀ (g : G) x, g • e x = e (g • x))

include hG in
/-- A translate of an element of one component lies in the translated component. -/
theorem smul_smul_eq_of_smul_eq {x : X} {m : M} (hm : e x • m = m) (g : G) :
    e (g • x) • g • m = g • m := by
  rw [← hG, ← smul_distrib_smul, hm]

variable [IsPretransitive G X] [Fintype X] (he : CompleteOrthogonalIdempotents e)

/-- An element of `G` that maps `x` to `y`. -/
private noncomputable def transport (x y : X) : G := (exists_smul_eq G x y).choose

omit [Fintype X] in
private theorem transport_smul (x y : X) : (transport x y : G) • x = y :=
  (exists_smul_eq G x y).choose_spec

/-- The sum of the translates of `m`, one in each component. -/
private noncomputable def sumTranslates (x : X) (m : M) : M := ∑ y, (transport x y : G) • m

omit [SMul G S] [SMulDistribClass G S M] in
private theorem smul_sumTranslates {x : X} {m : M} (hm : m ∈ componentFixedPoints G M e x) (g : G) :
    g • sumTranslates (G := G) x m = sumTranslates (G := G) x m := by
  rw [sumTranslates, Finset.smul_sum]
  refine Fintype.sum_equiv (toPerm g) _ _ fun y ↦ ?_
  rw [← mul_smul]
  exact smul_eq_smul_of_mem_componentFixedPoints hm <| by
    rw [mul_smul, transport_smul, transport_smul, toPerm_apply]

include hG he in
private theorem idempotent_smul_sumTranslates {x : X} {m : M}
    (hm : m ∈ componentFixedPoints G M e x) : e x • sumTranslates (G := G) x m = m := by
  have hy (y : X) : e y • (transport x y : G) • m = (transport x y : G) • m := by
    simpa only [transport_smul] using smul_smul_eq_of_smul_eq hG hm.1 (transport x y)
  rw [sumTranslates, Finset.smul_sum, Finset.sum_eq_single x]
  · rw [hy]
    exact hm.2 _ (transport_smul x x)
  · intro y _ hyx
    rw [← hy, ← mul_smul, he.ortho hyx.symm, zero_smul]
  · exact fun h ↦ (h (Finset.mem_univ x)).elim

/-- **Fixed points and one component.** Let `G` act transitively on the components of `S`, given by
the idempotents `e x`. Multiplication by `e x` is an isomorphism from the fixed points of a
semilinear action of `G` on `M` to the elements of `e x • M` that are fixed by the stabilizer of
`x`. -/
noncomputable def fixedPointsEquivComponent (x : X) :
    FixedPoints.addSubmonoid G M ≃+ componentFixedPoints G M e x where
  toFun m := ⟨e x • m.val, by rw [← mul_smul, (he.idem x).eq], fun g hg ↦ by
    rw [smul_distrib_smul, hG, mem_stabilizer_iff.1 hg, m.property g]⟩
  invFun m := ⟨sumTranslates (G := G) x m.val, smul_sumTranslates m.property⟩
  left_inv m := Subtype.ext <| by
    have h (y : X) : (transport x y : G) • e x • m.val = e y • m.val := by
      rw [smul_distrib_smul, hG, transport_smul, m.property]
    exact (Finset.sum_congr rfl fun y _ ↦ h y).trans <| by
      rw [← Finset.sum_smul, he.complete, one_smul]
  right_inv m := Subtype.ext (idempotent_smul_sumTranslates hG he m.property)
  map_add' m n := Subtype.ext (smul_add _ _ _)

@[simp]
theorem coe_fixedPointsEquivComponent_apply (x : X) (m : FixedPoints.addSubmonoid G M) :
    (fixedPointsEquivComponent hG he x m : M) = e x • (m : M) := (rfl)

/-- The inverse of `fixedPointsEquivComponent`: the component in `y` of the fixed point that belongs
to `m` is the translate of `m` by any `g` with `g • x = y`. -/
theorem smul_coe_fixedPointsEquivComponent_symm (x : X) (m : componentFixedPoints G M e x) (g : G) :
    e (g • x) • ((fixedPointsEquivComponent hG he x).symm m : M) = g • (m : M) := by
  have h := congrArg Subtype.val ((fixedPointsEquivComponent hG he x).apply_symm_apply m)
  rw [coe_fixedPointsEquivComponent_apply] at h
  have hfix := ((fixedPointsEquivComponent hG he x).symm m).property g
  rw [← hG, ← h, smul_distrib_smul, hfix]

include hG he in
/-- A fixed point is zero if its component in one place is zero. -/
theorem eq_zero_of_idempotent_smul_eq_zero {m : M} (hm : ∀ g : G, g • m = m) {x : X}
    (h : e x • m = 0) : m = 0 := by
  have : (⟨m, hm⟩ : FixedPoints.addSubmonoid G M) = 0 :=
    (fixedPointsEquivComponent hG he x).map_eq_zero_iff.1 (Subtype.ext h)
  exact congrArg Subtype.val this

end TauCeti
