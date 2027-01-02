/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.Group.Indicator
public import Mathlib.GroupTheory.DoubleCoset

/-!
# Double cosets: the left-coset decomposition

A double coset `HaK` decomposes as the union of the left cosets `(h * a) • K`, where `h`
ranges over representatives of the quotient of `H` by the stabiliser `H ∩ aKa⁻¹`. The
decomposition indexes the left cosets inside a double coset and underlies the finiteness of
Hecke coset decompositions in `TauCeti.NumberTheory.HeckeRing.Basic`.

This file also records how membership in a double coset `HaK` interacts with multiplication by
`H` and `K` and with the quotient `G ⧸ K`.

## Main results

* `DoubleCoset.doubleCoset_eq_iUnion_leftCosets`: `HaK` is the union of the left cosets
  `(h * a) • K`, `h` running over representatives of `H ⧸ (aKa⁻¹).subgroupOf H`.
* `DoubleCoset.mul_mem_doubleCoset_iff`, `DoubleCoset.mul_mem_doubleCoset_iff_right`: membership
  in `HaK` is invariant under left multiplication by `H` and right multiplication by `K`.
* `DoubleCoset.op_smul_doubleCoset_of_mem`: `HaK` is invariant under right translation by `K`.
* `DoubleCoset.indicator_doubleCoset_mul_left` and `DoubleCoset.indicator_doubleCoset_mul_right`:
  the indicator of `H g K` is invariant under left multiplication by `H` and right
  multiplication by `K`.
* `DoubleCoset.mk_out_bijective`: the chosen representatives represent each double coset once.
* `DoubleCoset.apply_out_mk`: a left `H`-invariant and right `K`-invariant function takes the
  same value at `g` and at the chosen representative of the double coset `H g K`.
* `DoubleCoset.mul_mul_mem_doubleCoset`: membership in `HaK` is closed under left multiplication
  by `H` and right multiplication by `K`, for arbitrary subsemigroups `H` and `K`.
* `DoubleCoset.mul_mem_doubleCoset_of_mem_right`: membership in `HaK` is closed under right
  multiplication by `K`, for an arbitrary set `H` and subsemigroup `K`.
* `DoubleCoset.mul_mem_doubleCoset_pow_of_mem_right`: so is membership in the `m`-fold product
  `(HaK) ^ m`, for `m ≠ 0`.
* `DoubleCoset.mem_doubleCoset_of_quotient_eq`: recognising `HxK` from an equation in `G ⧸ K`.
* `DoubleCoset.isEmpty_inv_mul_mul_mem_of_mk_ne`, `DoubleCoset.exists_inv_mul_mul_mem_iff`,
  `DoubleCoset.nonempty_inv_mul_mul_mem_iff`,
  `DoubleCoset.invMulMulMemEquivOfEq`, `DoubleCoset.invMulMulMemEquivOfBaseEq`: the `γ ∈ H`
  with `x⁻¹ γ y ∈ K` exist exactly when `y ∈ HxK`. For `y' = γ₀ y k₀`, the map `γ ↦ γ γ₀` is a
  bijection from the index set at `y'` to the one at `y`; for `x' = γ₀ x k₀`, the map
  `γ ↦ γ₀⁻¹ γ` is a bijection from the index set at `x'` to the one at `x`.
* `DoubleCoset.transporter_eq_empty`, `DoubleCoset.transporter_preimage_mul_right`:
  the transporter into a left coset is empty off its double coset, and changes by a
  right-translation preimage when the evaluation point is replaced by `γ₀ y k₀`.
* `DoubleCoset.doubleCoset_mul_subset_mul_doubleCoset`: the double coset `H (r w) K` of a product
  lies in the product `(H r L) (L w K)` of double cosets, for arbitrary sets `H`, `K` and any set
  `L` containing `1`, in any monoid.
* `DoubleCoset.doubleCoset_mul_doubleCoset_subset_of_forall_exists_eq_mul`: the product
  `(HuK)(KvL)` of double cosets of subgroups lies in `HuvL` if `K` splits along `u` and `v`.
  `DoubleCoset.doubleCoset_mul_doubleCoset_subset_iff`: this condition is also necessary.
* `Submonoid.mem_of_mem_doubleCoset`: the double coset `H₁gH₂` of `g ∈ Δ` lies in the submonoid
  `Δ` when `H₁` and `H₂` do.
* `Subgroup.exists_eq_mul_doubleCosetRep_mul`: factor an element through its chosen double coset
  representative; `MonoidHom.exists_eq_mul_doubleCosetRep_mul` lifts the left factor along a
  homomorphism.
* `TauCeti.exists_mk_mul_eq_of_doubleCosetMk_eq`: if `HxK = HgK`, then `gK = (h * x) K` for some
  `h ∈ H`.
* `TauCeti.doubleCosetMk_eq_of_mk_inv_eq_mk_mul_inv`: if `x⁻¹ H = (k * y⁻¹) H` with `k ∈ K`, then
  `HxK = HyK`; so the `K`-orbits of the cosets `x⁻¹ H` and `y⁻¹ H` for representatives of
  distinct double cosets are disjoint.

The left-coset decomposition `DoubleCoset.doubleCoset_eq_iUnion_leftCosets` is vendored from
mathlib4 PR [#41253](https://github.com/leanprover-community/mathlib4/pull/41253)
(Chris Birkbeck).
-/

public section

open scoped Pointwise

variable {G : Type*} [Group G]

namespace DoubleCoset

/-- A double coset `HaK` is the union of the left cosets `(h * a) • K` where `h` ranges over
representatives of the quotient of `H` by the stabiliser `H ∩ aKa⁻¹`, with no repeated cosets;
compare `DoubleCoset.doubleCoset_union_leftCoset`, which is indexed by all of `H`. -/
lemma doubleCoset_eq_iUnion_leftCosets (H K : Subgroup G) (a : G) :
    doubleCoset a H K =
      ⋃ i : H ⧸ (ConjAct.toConjAct a • K).subgroupOf H, ((i.out : G) * a) • (K : Set G) := by
  rw [← doubleCoset_union_leftCoset]
  refine le_antisymm (Set.iUnion_subset fun h ↦ ?_)
    (Set.iUnion_subset fun i ↦ Set.subset_iUnion_of_subset i.out le_rfl)
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct a • K).subgroupOf H) h
  refine Set.subset_iUnion_of_subset (QuotientGroup.mk h) (le_of_eq ?_)
  rw [hn, leftCoset_eq_iff]
  simpa [mul_assoc, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def] using
    Subgroup.mem_subgroupOf.mp n.property

/-- **Membership in a double coset is invariant under left multiplication by the left
subgroup.** -/
-- Not `@[simp]`: the `simpNF` linter rejects it, because the left-hand side
-- `b * z ∈ doubleCoset a H K` is itself simplified by `simp` to a `MulAction.orbit`
-- membership, so the rewrite could never fire.
lemma mul_mem_doubleCoset_iff {H : Subgroup G} {K : Set G} {b : G} (hb : b ∈ H) {a z : G} :
    b * z ∈ doubleCoset a (H : Set G) K ↔ z ∈ doubleCoset a (H : Set G) K := by
  have key {c z : G} (hc : c ∈ H) (hz : z ∈ doubleCoset a (H : Set G) K) :
      c * z ∈ doubleCoset a (H : Set G) K := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_doubleCoset.mp hz
    exact mem_doubleCoset.mpr ⟨c * x, H.mul_mem hc hx, y, hy, by simp only [mul_assoc]⟩
  exact ⟨fun h ↦ by simpa using key (H.inv_mem hb) h, key hb⟩

/-- **Membership in a double coset is invariant under right multiplication by the right
subgroup.** -/
lemma mul_mem_doubleCoset_iff_right {H : Set G} {K : Subgroup G} {b : G} (hb : b ∈ K) {a z : G} :
    z * b ∈ doubleCoset a H (K : Set G) ↔ z ∈ doubleCoset a H (K : Set G) := by
  have key {c z : G} (hc : c ∈ K) (hz : z ∈ doubleCoset a H (K : Set G)) :
      z * c ∈ doubleCoset a H (K : Set G) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_doubleCoset.mp hz
    exact mem_doubleCoset.mpr ⟨x, hx, y * c, K.mul_mem hy hc, by simp only [mul_assoc]⟩
  exact ⟨fun h ↦ by simpa using key (K.inv_mem hb) h, key hb⟩

/-- **Double coset membership is invariant under simultaneous left multiplication by a central
element.** -/
lemma mul_mem_doubleCoset_mul_iff_of_mem_center {c : G} (hc : c ∈ Subgroup.center G)
    {H K : Set G} {a x : G} :
    c * x ∈ doubleCoset (c * a) H K ↔ x ∈ doubleCoset a H K := by
  have hcomm := Subgroup.mem_center_iff.mp hc
  simp only [mem_doubleCoset]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh, k, hk, hEq⟩
    refine ⟨h, hh, k, hk, mul_left_cancel (a := c) ?_⟩
    simpa only [← mul_assoc, ← hcomm h] using hEq
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨h, hh, k, hk, by simp only [← mul_assoc, hcomm h]⟩

/-- **A double coset is invariant under right translation by the right subgroup**: for `c ∈ K`,
`(H a K) c = H a K`. -/
lemma op_smul_doubleCoset_of_mem {H : Set G} {K : Subgroup G} {c : G} (hc : c ∈ K) (a : G) :
    MulOpposite.op c • doubleCoset a H (K : Set G) = doubleCoset a H K :=
  Set.ext fun _ ↦ by
    simpa [Set.mem_smul_set_iff_inv_smul_mem] using mul_mem_doubleCoset_iff_right (K.inv_mem hc)

/-- The indicator of `H g K` is invariant under left multiplication by elements of `H`. -/
theorem indicator_doubleCoset_mul_left {B : Type*} [Zero B] [One B]
    {H : Subgroup G} {K : Set G} (g x : G) {h : G} (hh : h ∈ H) :
    (doubleCoset g H K).indicator (1 : G → B) (h * x) =
      (doubleCoset g H K).indicator 1 x := by
  classical
  simp only [Set.indicator_apply, Pi.one_apply, mul_mem_doubleCoset_iff hh]

/-- The indicator of `H g K` is invariant under right multiplication by elements of `K`. -/
theorem indicator_doubleCoset_mul_right {B : Type*} [Zero B] [One B]
    {H : Set G} {K : Subgroup G} (g x : G) {k : G} (hk : k ∈ K) :
    (doubleCoset g H K).indicator (1 : G → B) (x * k) =
      (doubleCoset g H K).indicator 1 x := by
  classical
  simp only [Set.indicator_apply, Pi.one_apply, mul_mem_doubleCoset_iff_right hk]

/-- The chosen representatives `Quotient.out` of the double cosets `H \ G / K` represent each double
coset exactly once. -/
theorem mk_out_bijective (H K : Subgroup G) :
    Function.Bijective fun q : Quotient (H : Set G) (K : Set G) ↦ mk H K q.out := by
  simpa only [out_eq'] using! Function.bijective_id

/-- A function invariant under left multiplication by `H` and right multiplication by `K` takes
the same value at `g` and at the chosen representative of the double coset `H g K`. -/
theorem apply_out_mk {H K : Subgroup G} {X : Type*} {f : G → X}
    (hl : ∀ h ∈ H, ∀ g, f (h * g) = f g) (hr : ∀ g, ∀ k ∈ K, f (g * k) = f g) (g : G) :
    f (mk H K g).out = f g := by
  obtain ⟨a, ha, b, hb, h⟩ := mk_out_eq_mul H K g
  rw [h, hr _ b hb, hl a ha]

/-- **Membership in a double coset is closed under two-sided multiplication** by the bounding
subsemigroups. -/
theorem mul_mul_mem_doubleCoset {M S₁ S₂ : Type*} [Semigroup M] [SetLike S₁ M]
    [MulMemClass S₁ M] [SetLike S₂ M] [MulMemClass S₂ M] {H : S₁} {K : S₂} {g z b₁ b₂ : M}
    (hb₁ : b₁ ∈ H) (hz : z ∈ doubleCoset g (H : Set M) (K : Set M)) (hb₂ : b₂ ∈ K) :
    b₁ * z * b₂ ∈ doubleCoset g (H : Set M) (K : Set M) := by
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := mem_doubleCoset.mp hz
  exact mem_doubleCoset.mpr
    ⟨b₁ * d₁, mul_mem hb₁ hd₁, d₂ * b₂, mul_mem hd₂ hb₂, by simp only [mul_assoc]⟩

/-- **Membership in a double coset is closed under right multiplication** by the right
subsemigroup: if `z ∈ HaK` and `b ∈ K`, then `z * b ∈ HaK`. -/
theorem mul_mem_doubleCoset_of_mem_right {M S : Type*} [Semigroup M] [SetLike S M]
    [MulMemClass S M] {H : Set M} {K : S} {a z b : M} (hz : z ∈ doubleCoset a H (K : Set M))
    (hb : b ∈ K) : z * b ∈ doubleCoset a H (K : Set M) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_doubleCoset.mp hz
  exact mem_doubleCoset.mpr ⟨x, hx, y * b, mul_mem hy hb, by simp only [mul_assoc]⟩

/-- **Membership in a power of a double coset is closed under right multiplication** by the right
subsemigroup: if `m ≠ 0`, `z ∈ (HaK) ^ m` and `b ∈ K`, then `z * b ∈ (HaK) ^ m`. -/
theorem mul_mem_doubleCoset_pow_of_mem_right {M S : Type*} [Monoid M] [SetLike S M]
    [MulMemClass S M] {H : Set M} {K : S} {a z b : M} {m : ℕ} (hm : m ≠ 0)
    (hz : z ∈ doubleCoset a H (K : Set M) ^ m) (hb : b ∈ K) :
    z * b ∈ doubleCoset a H (K : Set M) ^ m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Nat.succ_eq_add_one, pow_succ] at hz ⊢
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  exact ⟨x, hx, y * b, mul_mem_doubleCoset_of_mem_right hy hb, (mul_assoc x y b).symm⟩

/-- **Translating an inverse along a left coset.** If `w` and `x` lie in the same left coset of
`H`, then `x⁻¹ d` belongs to the double coset `H g K` if and only if `w⁻¹ d` does. -/
lemma inv_mul_mem_doubleCoset_iff_of_mem {H : Subgroup G} {K : Set G} {w x d g : G}
    (h : x⁻¹ * w ∈ H) :
    x⁻¹ * d ∈ doubleCoset g (H : Set G) K ↔ w⁻¹ * d ∈ doubleCoset g (H : Set G) K := by
  simpa [mul_assoc] using (mul_mem_doubleCoset_iff (K := K) (a := g) (H.inv_mem h)
    (z := x⁻¹ * d)).symm

/-- **Recognising a double coset from a quotient equation.** If `w` agrees with `l x` modulo `K`
for some `l ∈ H`, then `w` lies in the double coset `H x K`. -/
lemma mem_doubleCoset_of_quotient_eq {H : Set G} {K : Subgroup G} {w x l : G} (hl : l ∈ H)
    (h : (w : G ⧸ K) = ((l * x : G) : G ⧸ K)) : w ∈ doubleCoset x H K :=
  mem_doubleCoset.mpr ⟨l, hl, (l * x)⁻¹ * w, QuotientGroup.eq.mp h.symm,
    (mul_inv_cancel_left _ _).symm⟩

/-- Off the double coset `HxK` there is no `γ ∈ H` with `x⁻¹ γ y ∈ K`. -/
theorem isEmpty_inv_mul_mul_mem_of_mk_ne {H K : Subgroup G} {x y : G}
    (h : DoubleCoset.mk H K y ≠ DoubleCoset.mk H K x) : IsEmpty {γ : H // x⁻¹ * γ * y ∈ K} :=
  ⟨fun γ ↦ h <| DoubleCoset.eq.2
    ⟨γ.val, γ.val.property, (x⁻¹ * γ * y)⁻¹, inv_mem γ.property, by simp [mul_assoc]⟩⟩

/-- There is a `γ ∈ H` with `x⁻¹ γ y ∈ K` exactly when `y` lies in the double coset `HxK`. -/
@[simp]
theorem exists_inv_mul_mul_mem_iff {H K : Subgroup G} {x y : G} :
    (∃ γ ∈ H, x⁻¹ * γ * y ∈ K) ↔ DoubleCoset.mk H K y = DoubleCoset.mk H K x := by
  refine ⟨fun ⟨γ, hγ, hγK⟩ ↦ not_not.1 fun h ↦
    (isEmpty_inv_mul_mul_mem_of_mk_ne h).false ⟨⟨γ, hγ⟩, hγK⟩, fun h ↦ ?_⟩
  -- For `x = γ y k`, the element `γ` works: `x⁻¹ γ y = k⁻¹ ∈ K`.
  obtain ⟨γ, hγ, k, hk, rfl⟩ := DoubleCoset.eq.1 h
  exact ⟨γ, hγ, by simpa [mul_assoc] using inv_mem hk⟩

/-- The index set `{γ ∈ H | x⁻¹ γ y ∈ K}` is nonempty exactly when `y` lies in `HxK`. -/
theorem nonempty_inv_mul_mul_mem_iff {H K : Subgroup G} {x y : G} :
    Nonempty {γ : H // x⁻¹ * γ * y ∈ K} ↔ DoubleCoset.mk H K y = DoubleCoset.mk H K x := by
  rw [nonempty_subtype]
  simp

/-- If `y` is outside `HxK`, the transporter from `y` into the left coset `xK` is empty. -/
theorem transporter_eq_empty {H K : Subgroup G} {x y : G} (hy : y ∉ doubleCoset x H K) :
    (fun γ : H ↦ (γ : G) * y) ⁻¹' (x • (K : Set G)) = ∅ := by
  have hne : mk H K y ≠ mk H K x := fun he ↦ hy (mem_doubleCoset.mpr (DoubleCoset.eq.mp he.symm))
  refine Set.eq_empty_iff_forall_notMem.mpr fun γ hγ ↦ ?_
  exact (isEmpty_inv_mul_mul_mem_of_mk_ne hne).false
    ⟨γ, by simpa only [SetLike.mem_coe, mul_assoc] using (mem_leftCoset_iff x).mp hγ⟩

/-- The transporter from `γ₀ y k₀` into `xK` is the preimage under right multiplication by `γ₀`
of the transporter from `y` into `xK`. The target `xK` need not be the coset of `y`. -/
theorem transporter_preimage_mul_right {H K : Subgroup G} (x y : G) (γ₀ : H) (k₀ : K) :
    (fun γ : H ↦ (γ : G) * ((γ₀ : G) * y * k₀)) ⁻¹' (x • (K : Set G)) =
      (· * γ₀) ⁻¹' ((fun γ : H ↦ (γ : G) * y) ⁻¹' (x • (K : Set G))) := by
  ext γ
  simp only [Set.mem_preimage, mem_leftCoset_iff, SetLike.mem_coe, Subgroup.coe_mul,
    ← mul_assoc, K.mul_mem_cancel_right k₀.property]

/-- Changing the evaluation point: for `y' = γ₀ y k₀`, with `γ₀ ∈ H` and `k₀ ∈ K`, the map
`γ ↦ γ γ₀` is a bijection from `{γ ∈ H | x⁻¹ γ y' ∈ K}` (the new index set) to
`{γ ∈ H | x⁻¹ γ y ∈ K}` (the old one). -/
def invMulMulMemEquivOfEq {H K : Subgroup G} (x : G) {y y' : G} (γ₀ : H) (k₀ : K)
    (hy : y' = γ₀ * y * k₀) : {γ : H // x⁻¹ * γ * y' ∈ K} ≃ {γ : H // x⁻¹ * γ * y ∈ K} :=
  (Equiv.mulRight γ₀).subtypeEquiv fun γ ↦ by
    subst hy
    rw [Equiv.coe_mulRight]
    simpa only [Set.mem_preimage, mem_leftCoset_iff, SetLike.mem_coe, Subgroup.coe_mul,
      mul_assoc] using
      Set.ext_iff.mp (transporter_preimage_mul_right x y γ₀ k₀) γ

/-- `DoubleCoset.invMulMulMemEquivOfEq` sends `γ` to `γ γ₀`. -/
@[simp]
theorem coe_invMulMulMemEquivOfEq_apply {H K : Subgroup G} (x : G) {y y' : G} (γ₀ : H) (k₀ : K)
    (hy : y' = γ₀ * y * k₀) (γ : {γ : H // x⁻¹ * γ * y' ∈ K}) :
    (invMulMulMemEquivOfEq x γ₀ k₀ hy γ : H) = γ * γ₀ := by
  simp [invMulMulMemEquivOfEq]

/-- The inverse of `DoubleCoset.invMulMulMemEquivOfEq` sends `γ` to `γ γ₀⁻¹`. -/
@[simp]
theorem coe_invMulMulMemEquivOfEq_symm_apply {H K : Subgroup G} (x : G) {y y' : G} (γ₀ : H)
    (k₀ : K) (hy : y' = γ₀ * y * k₀) (γ : {γ : H // x⁻¹ * γ * y ∈ K}) :
    ((invMulMulMemEquivOfEq x γ₀ k₀ hy).symm γ : H) = γ * γ₀⁻¹ := by
  simp [invMulMulMemEquivOfEq]

/-- Changing the base point: for `x' = γ₀ x k₀`, with `γ₀ ∈ H` and `k₀ ∈ K`, the map
`γ ↦ γ₀⁻¹ γ` is a bijection from `{γ ∈ H | x'⁻¹ γ y ∈ K}` (the new index set) to
`{γ ∈ H | x⁻¹ γ y ∈ K}` (the old one). -/
def invMulMulMemEquivOfBaseEq {H K : Subgroup G} {x x' : G} (y : G) (γ₀ : H) (k₀ : K)
    (hx : x' = γ₀ * x * k₀) : {γ : H // x'⁻¹ * γ * y ∈ K} ≃ {γ : H // x⁻¹ * γ * y ∈ K} :=
  (Equiv.mulLeft γ₀⁻¹).subtypeEquiv fun γ ↦ by
    subst hx
    -- `(γ₀ x k₀)⁻¹ γ y = k₀⁻¹ (x⁻¹ (γ₀⁻¹ γ) y)`, and `k₀⁻¹ ∈ K` cancels on the left.
    have hassoc : (γ₀ * x * k₀ : G)⁻¹ * γ * y = (k₀ : G)⁻¹ * (x⁻¹ * ↑(γ₀⁻¹ * γ) * y) := by
      simp [mul_assoc]
    rw [hassoc, Subgroup.mul_mem_cancel_left _ (inv_mem k₀.property)]
    simp

/-- `DoubleCoset.invMulMulMemEquivOfBaseEq` sends `γ` to `γ₀⁻¹ γ`. -/
@[simp]
theorem coe_invMulMulMemEquivOfBaseEq_apply {H K : Subgroup G} {x x' : G} (y : G) (γ₀ : H)
    (k₀ : K) (hx : x' = γ₀ * x * k₀) (γ : {γ : H // x'⁻¹ * γ * y ∈ K}) :
    (invMulMulMemEquivOfBaseEq y γ₀ k₀ hx γ : H) = γ₀⁻¹ * γ := by
  simp [invMulMulMemEquivOfBaseEq]

/-- The inverse of `DoubleCoset.invMulMulMemEquivOfBaseEq` sends `γ` to `γ₀ γ`. -/
@[simp]
theorem coe_invMulMulMemEquivOfBaseEq_symm_apply {H K : Subgroup G} {x x' : G} (y : G) (γ₀ : H)
    (k₀ : K) (hx : x' = γ₀ * x * k₀) (γ : {γ : H // x⁻¹ * γ * y ∈ K}) :
    ((invMulMulMemEquivOfBaseEq y γ₀ k₀ hx).symm γ : H) = γ₀ * γ := by
  simp [invMulMulMemEquivOfBaseEq]

/-- The double coset of a product occurs in the product of the corresponding double cosets, along
any set `C` containing `1`. -/
theorem doubleCoset_mul_subset_mul_doubleCoset {M : Type*} [Monoid M] (B C D : Set M) (hC : 1 ∈ C)
    (r w : M) :
    doubleCoset (r * w) B D ⊆ doubleCoset r B C * doubleCoset w C D := by
  rintro x hx
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := mem_doubleCoset.mp hx
  refine ⟨b₁ * r, ?_, w * b₂, ?_, ?_⟩
  · exact mem_doubleCoset.mpr ⟨b₁, hb₁, 1, hC, by simp⟩
  · exact mem_doubleCoset.mpr ⟨1, hC, b₂, hb₂, by simp⟩
  · simp only [mul_assoc]

/-- Every member of the double coset `H₁gH₂` of an element `g ∈ Δ` lies in `Δ` when `H₁` and `H₂`
lie in `Δ`. -/
theorem _root_.Submonoid.mem_of_mem_doubleCoset {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    (h₁ : H₁.toSubmonoid ≤ Δ) (h₂ : H₂.toSubmonoid ≤ Δ) {g x : G} (hg : g ∈ Δ)
    (hx : x ∈ doubleCoset g (H₁ : Set G) H₂) : x ∈ Δ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
  exact Δ.mul_mem (Δ.mul_mem (h₁ ha) hg) (h₂ hb)

/-- If every element of `K` is a product `a * b` with `u a u⁻¹ ∈ H` and `v⁻¹ b v ∈ L`, then
`(HuK)(KvL) ⊆ HuvL`. -/
theorem doubleCoset_mul_doubleCoset_subset_of_forall_exists_eq_mul {H K L : Subgroup G} {u v : G}
    (h : ∀ c ∈ K, ∃ a b : G, c = a * b ∧ u * a * u⁻¹ ∈ H ∧ v⁻¹ * b * v ∈ L) :
    doubleCoset u H K * doubleCoset v K L ⊆ doubleCoset (u * v) H L := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.1 hx
  obtain ⟨k₃, hk₃, k₄, hk₄, rfl⟩ := mem_doubleCoset.1 hy
  obtain ⟨a, b, hab, ha, hb⟩ := h _ (K.mul_mem hk₂ hk₃)
  refine mem_doubleCoset.2
    ⟨k₁ * (u * a * u⁻¹), H.mul_mem hk₁ ha, v⁻¹ * b * v * k₄, L.mul_mem hb hk₄, ?_⟩
  calc k₁ * u * k₂ * (k₃ * v * k₄) = k₁ * u * (k₂ * k₃) * v * k₄ := by simp only [mul_assoc]
    _ = _ := by simp [hab, mul_assoc]

/-- The inclusion `(HuK)(KvL) ⊆ HuvL` holds if and only if every element of `K` is a product `a * b`
with `u a u⁻¹ ∈ H` and `v⁻¹ b v ∈ L`. -/
theorem doubleCoset_mul_doubleCoset_subset_iff {H K L : Subgroup G} {u v : G} :
    doubleCoset u H K * doubleCoset v K L ⊆ doubleCoset (u * v) H L ↔
      ∀ c ∈ K, ∃ a b : G, c = a * b ∧ u * a * u⁻¹ ∈ H ∧ v⁻¹ * b * v ∈ L := by
  refine ⟨fun h c hc ↦ ?_, doubleCoset_mul_doubleCoset_subset_of_forall_exists_eq_mul⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_doubleCoset.1 <| h <|
    Set.mul_mem_mul (mem_doubleCoset.2 ⟨1, H.one_mem, c, hc, by rw [one_mul]⟩)
      (mem_doubleCoset_self K L v)
  refine ⟨u⁻¹ * x * u, v * y * v⁻¹, ?_, by simpa [mul_assoc] using hx,
    by simpa [mul_assoc] using hy⟩
  calc c = u⁻¹ * (u * c * v) * v⁻¹ := by simp [mul_assoc]
    _ = _ := by simp [hxy, mul_assoc]

end DoubleCoset

/-- Factor a point through its chosen double coset representative, with factors in the left and
right subgroups. -/
theorem Subgroup.exists_eq_mul_doubleCosetRep_mul (Γ : Subgroup G) {K : Subgroup G}
    {c : DoubleCoset.Quotient (Γ : Set G) K → G}
    (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q) (g : G) :
    ∃ p : Γ × K, g = p.1 * c (DoubleCoset.mk Γ K g) * p.2 := by
  obtain ⟨a, ha, b, hb, hg⟩ := DoubleCoset.eq.mp (hc (DoubleCoset.mk Γ K g))
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hg⟩

/-- Factor a point through the chosen representative of its double coset, with the left
factor lifted along the homomorphism and the right factor bundled in the level subgroup. -/
theorem MonoidHom.exists_eq_mul_doubleCosetRep_mul {H : Type*} [Group H]
    (φ : H →* G) {K : Subgroup G} {c : DoubleCoset.Quotient (φ.range : Set G) K → G}
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q) (g : G) :
    ∃ p : H × K, g = φ p.1 * c (DoubleCoset.mk φ.range K g) * p.2 := by
  obtain ⟨⟨⟨_, ⟨h, rfl⟩⟩, k⟩, hg⟩ := φ.range.exists_eq_mul_doubleCosetRep_mul hc g
  exact ⟨(h, k), hg⟩

namespace TauCeti

/-- **A point lies in a left coset `h * x * K` of its double coset.** If `x` and `g` have the same
double coset in `H \ G / K`, then `g K = (h * x) K` for some `h ∈ H`. -/
theorem exists_mk_mul_eq_of_doubleCosetMk_eq {H K : Subgroup G} {x g : G}
    (e : DoubleCoset.mk H K x = DoubleCoset.mk H K g) : ∃ h : H, ((h * x : G) : G ⧸ K) = g := by
  obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.eq.1 e
  exact ⟨⟨h, hh⟩, QuotientGroup.eq.2 (by simpa [mul_assoc] using hk)⟩

/-- **Distinct double cosets have disjoint `K`-orbits of inverse cosets.** If
`x⁻¹ H = (k * y⁻¹) H` in `G ⧸ H` with `k ∈ K`, then `x` and `y` have the same double coset in
`H \ G / K`. -/
theorem doubleCosetMk_eq_of_mk_inv_eq_mk_mul_inv {H K : Subgroup G} {x y k : G} (hk : k ∈ K)
    (e : ((x⁻¹ : G) : G ⧸ H) = ((k * y⁻¹ : G) : G ⧸ H)) :
    DoubleCoset.mk H K x = DoubleCoset.mk H K y := by
  rw [DoubleCoset.eq]
  have hh := QuotientGroup.eq.1 e
  exact ⟨_, H.inv_mem hh, k, hk, by simp [mul_assoc]⟩

end TauCeti
