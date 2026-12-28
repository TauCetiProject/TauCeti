/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.RelPosition
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic

/-!
# Chains of cosets ending at a Frobenius translate

Let `σ` be an automorphism of a group `H` preserving a subgroup `I`, let `b ∈ H`, and let `F` be the
permutation `gI ↦ bσ(g)I` of `H ⧸ I`, which is `TauCeti.ADLV.twistedTranslation`. The affine
Deligne–Lusztig point locus of `w` consists of the cosets `q` such that `q` and `F q` are in
relative position `IwI`. This file studies chains of cosets from `q` to `F q`,

`q →ᵤ r →ᵥ F q`, and `q →ᵤ r →ᵥ r' →_w F q`,

where the arrows stand for prescribed relative positions. They are the points of the pullback of
the space of triples and quadruples of flags with prescribed relative positions along the graph of
`F`. The intermediate cosets belong to the data.

There are two ways to change the labels of a chain. *Rotation* removes the first coset `q` and
appends its image: from `q →ᵤ r →ᵥ F q` it makes `r →ᵥ F q →_{σ(u)} F r`. The last label is `σ(u)`,
not `u`. *Forgetting* an intermediate coset between steps `u` and `v` leaves a single step, in the
relative position of some element of `(IuI)(IvI)`; every such step arises in this way. If the
product is exact in the sense of `DoubleCoset.IsExactMul`, for instance when `I` is an Iwahori
subgroup and the lengths of `u` and `v` add, then the step is labelled by `u v` and nothing is lost.

For chains with three steps whose first two or last two steps span a prescribed relative position
`z`, there are the subsets `TauCeti.ADLV.threeStepChainsLeft` and
`TauCeti.ADLV.threeStepChainsRight`. If `z` lies in `(IuI)(IvI)`, forgetting the coset between the
first two steps `u` and `v` maps the former onto the chains with two steps labelled by `z` and `w`.
If `z` lies in `(IvI)(IwI)`, forgetting the coset between the last two steps `v` and `w` maps the
latter onto those labelled by `u` and `z`. Without these conditions the subsets are empty.

## Main declarations

* `TauCeti.ADLV.twoStepChains`, `TauCeti.ADLV.threeStepChains`: the sets of chains.
* `TauCeti.ADLV.bijOn_rotate_twoStepChains`, `TauCeti.ADLV.bijOn_rotate_threeStepChains`: rotation.
* `TauCeti.ADLV.image_fst_twoStepChains`: the endpoints of the chains with steps `u`, `v` are the
  affine Deligne–Lusztig points for the elements of `(IuI)(IvI)`.
* `TauCeti.ADLV.bijOn_fst_twoStepChains`: for an exact product a chain is determined by its
  endpoint, which is any affine Deligne–Lusztig point for `u v`.
* `TauCeti.ADLV.image_threeStepChainsLeft`, `TauCeti.ADLV.image_threeStepChainsRight`: forgetting a
  coset in a chain with three steps.

## References

* [GH10] U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag
  varieties*, Doc. Math. 15 (2010), 1009–1028, §2.5.
* [He21] X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*,
  Forum Math. Pi 9 (2021), e9, §5.3 and §5.4.
-/

public section

open DoubleCoset

open scoped Pointwise

namespace TauCeti.ADLV

variable {H : Type*} [Group H] (σ : H ≃* H) {I : Subgroup H} (hI : I.map (σ : H →* H) = I) (b : H)

local notation "F" => twistedTranslation σ hI b

/-! ### Chains with two steps -/

/-- The chains `q →ᵤ r →ᵥ bσ(q)`: the pairs `(q, r)` of cosets of `I` such that `q, r` are in the
relative position of `u` and `r, bσ(q)` are in that of `v`. -/
def twoStepChains (u v : H) : Set ((H ⧸ I) × (H ⧸ I)) :=
  {c | relPosition c.1 c.2 = DoubleCoset.mk I I u ∧ relPosition c.2 (F c.1) = DoubleCoset.mk I I v}

variable {σ hI b} {u v w z : H} {p q r : H ⧸ I}

/-- The conditions on a chain with two steps. -/
@[simp]
theorem mem_twoStepChains_iff :
    (q, r) ∈ twoStepChains σ hI b u v ↔
      relPosition q r = DoubleCoset.mk I I u ∧ relPosition r (F q) = DoubleCoset.mk I I v :=
  Iff.rfl

/-- The pair `(gI, hI)` is a chain with steps `u` and `v` exactly when `g⁻¹ h ∈ IuI` and
`h⁻¹ b σ(g) ∈ IvI`. -/
theorem mk_mem_twoStepChains_iff {g h : H} :
    ((g : H ⧸ I), (h : H ⧸ I)) ∈ twoStepChains σ hI b u v ↔
      g⁻¹ * h ∈ doubleCoset u I I ∧ h⁻¹ * (b * σ g) ∈ doubleCoset v I I := by
  rw [mem_twoStepChains_iff, twistedTranslation_mk, relPosition_mk_mk_eq_mk_iff,
    relPosition_mk_mk_eq_mk_iff]

/-- A chain whose first step is trivial is an affine Deligne–Lusztig point, repeated. -/
theorem mem_twoStepChains_one_left_iff :
    (q, r) ∈ twoStepChains σ hI b 1 v ↔
      q = r ∧ q ∈ affineDeligneLusztigPoints (σ : H →* H) I b v := by
  rw [mem_twoStepChains_iff, relPosition_eq_mk_one_iff,
    mem_affineDeligneLusztigPoints_iff_relPosition σ hI]
  exact and_congr_right fun h ↦ by rw [h]

/-- A chain whose last step is trivial is an affine Deligne–Lusztig point followed by its image. -/
theorem mem_twoStepChains_one_right_iff :
    (q, r) ∈ twoStepChains σ hI b u 1 ↔
      r = F q ∧ q ∈ affineDeligneLusztigPoints (σ : H →* H) I b u := by
  rw [mem_twoStepChains_iff, relPosition_eq_mk_one_iff, and_comm,
    mem_affineDeligneLusztigPoints_iff_relPosition σ hI]
  exact and_congr_right fun h ↦ by rw [h]

/-- Rotating `q →ᵤ r →ᵥ F q` gives `r →ᵥ F q →_{σ(u)} F r`. -/
theorem rotate_mem_twoStepChains_iff :
    (r, F q) ∈ twoStepChains σ hI b v (σ u) ↔ (q, r) ∈ twoStepChains σ hI b u v := by
  rw [mem_twoStepChains_iff, mem_twoStepChains_iff, relPosition_twistedTranslation_eq_mk_iff,
    and_comm]

variable (σ hI b u v) in
/-- **Rotation** `(q, r) ↦ (r, F q)` is a bijection from the chains with steps `u`, `v` to those
with steps `v`, `σ(u)`. -/
theorem bijOn_rotate_twoStepChains :
    Set.BijOn (fun c ↦ (c.2, F c.1)) (twoStepChains σ hI b u v) (twoStepChains σ hI b v (σ u)) := by
  refine ⟨fun c hc ↦ rotate_mem_twoStepChains_iff.mpr hc, fun c _ c' _ h ↦ ?_, fun c hc ↦ ?_⟩
  · rw [Prod.mk.injEq] at h
    exact Prod.ext ((F).injective h.2) h.1
  · refine ⟨((F).symm c.2, c.1), ?_, by simp⟩
    rw [← rotate_mem_twoStepChains_iff, Equiv.apply_symm_apply]
    exact hc

variable (σ hI b u v) in
/-- **The endpoints of the chains with steps `u` and `v`** are the affine Deligne–Lusztig points
for the elements of `(IuI)(IvI)`. -/
theorem image_fst_twoStepChains :
    Prod.fst '' twoStepChains σ hI b u v =
      ⋃ z ∈ doubleCoset u I I * doubleCoset v I I,
        affineDeligneLusztigPoints (σ : H →* H) I b z := by
  ext q
  simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_twoStepChains_iff,
    exists_relPosition_eq_iff, Set.mem_iUnion, exists_prop,
    mem_affineDeligneLusztigPoints_iff_relPosition σ hI]

/-- If the product `(IuI)(IvI)` is contained in the single double coset `IzI`, then the endpoint of
every chain with steps `u` and `v` is an affine Deligne–Lusztig point for `z`. -/
theorem mem_affineDeligneLusztigPoints_of_mem_twoStepChains
    (h : doubleCoset u I I * doubleCoset v I I ⊆ doubleCoset z I I)
    (hc : (q, r) ∈ twoStepChains σ hI b u v) :
    q ∈ affineDeligneLusztigPoints (σ : H →* H) I b z :=
  (mem_affineDeligneLusztigPoints_iff_relPosition σ hI b z).mpr
    (relPosition_eq_of_mul_subset h hc.1 hc.2)

/-- **Forgetting the intermediate coset for an exact product.** If the product of `IuI` and `IvI`
is exact, then `(q, r) ↦ q` is a bijection from the chains with steps `u`, `v` to the affine
Deligne–Lusztig points for `u v`. -/
theorem bijOn_fst_twoStepChains (h : IsExactMul I u v) :
    Set.BijOn Prod.fst (twoStepChains σ hI b u v)
      (affineDeligneLusztigPoints (σ : H →* H) I b (u * v)) := by
  refine ⟨fun c hc ↦ mem_affineDeligneLusztigPoints_of_mem_twoStepChains h.mul_subset hc, ?_,
    fun q hq ↦ ?_⟩
  · rintro ⟨q, r⟩ hr ⟨_, r'⟩ hr' rfl
    exact congrArg _ ((h.existsUnique_relPosition_eq
      (relPosition_eq_of_mul_subset h.mul_subset hr.1 hr.2)).unique hr hr')
  · rw [mem_affineDeligneLusztigPoints_iff_relPosition σ hI] at hq
    obtain ⟨r, hr, -⟩ := h.existsUnique_relPosition_eq hq
    exact ⟨(q, r), hr, rfl⟩

/-! ### Chains with three steps -/

variable (σ hI b u v w z)

/-- The chains `q →ᵤ r →ᵥ r' →_w bσ(q)`: the triples `(q, r, r')` of cosets of `I` such that the
relative positions of `q, r`, of `r, r'` and of `r', bσ(q)` are those of `u`, `v` and `w`. -/
def threeStepChains : Set ((H ⧸ I) × (H ⧸ I) × (H ⧸ I)) :=
  {c | relPosition c.1 c.2.1 = DoubleCoset.mk I I u ∧
    relPosition c.2.1 c.2.2 = DoubleCoset.mk I I v ∧
      relPosition c.2.2 (F c.1) = DoubleCoset.mk I I w}

/-- The chains `q →ᵤ r →ᵥ r' →_w bσ(q)` such that the first two steps span the relative position of
`z`, that is, such that `q, r'` are in the relative position of `z`. -/
def threeStepChainsLeft : Set ((H ⧸ I) × (H ⧸ I) × (H ⧸ I)) :=
  {c ∈ threeStepChains σ hI b u v w | relPosition c.1 c.2.2 = DoubleCoset.mk I I z}

/-- The chains `q →ᵤ r →ᵥ r' →_w bσ(q)` such that the last two steps span the relative position of
`z`, that is, such that `r, bσ(q)` are in the relative position of `z`. -/
def threeStepChainsRight : Set ((H ⧸ I) × (H ⧸ I) × (H ⧸ I)) :=
  {c ∈ threeStepChains σ hI b u v w | relPosition c.2.1 (F c.1) = DoubleCoset.mk I I z}

variable {σ hI b u v w z}

/-- The conditions on a chain with three steps. -/
@[simp]
theorem mem_threeStepChains_iff :
    (p, q, r) ∈ threeStepChains σ hI b u v w ↔
      relPosition p q = DoubleCoset.mk I I u ∧ relPosition q r = DoubleCoset.mk I I v ∧
        relPosition r (F p) = DoubleCoset.mk I I w :=
  Iff.rfl

/-- The conditions on a chain with three steps, the first two of which span `z`. -/
@[simp]
theorem mem_threeStepChainsLeft_iff :
    (p, q, r) ∈ threeStepChainsLeft σ hI b u v w z ↔
      (p, q, r) ∈ threeStepChains σ hI b u v w ∧ relPosition p r = DoubleCoset.mk I I z :=
  Iff.rfl

/-- The conditions on a chain with three steps, the last two of which span `z`. -/
@[simp]
theorem mem_threeStepChainsRight_iff :
    (p, q, r) ∈ threeStepChainsRight σ hI b u v w z ↔
      (p, q, r) ∈ threeStepChains σ hI b u v w ∧ relPosition q (F p) = DoubleCoset.mk I I z :=
  Iff.rfl

/-- The chains whose first two steps span `z` are among all chains with three steps. -/
theorem threeStepChainsLeft_subset :
    threeStepChainsLeft σ hI b u v w z ⊆ threeStepChains σ hI b u v w :=
  Set.sep_subset _ _

/-- The chains whose last two steps span `z` are among all chains with three steps. -/
theorem threeStepChainsRight_subset :
    threeStepChainsRight σ hI b u v w z ⊆ threeStepChains σ hI b u v w :=
  Set.sep_subset _ _

/-- If `(IuI)(IvI)` is contained in the single double coset `IzI`, then the first two steps of a
chain always span `z`. -/
theorem threeStepChainsLeft_eq (h : doubleCoset u I I * doubleCoset v I I ⊆ doubleCoset z I I) :
    threeStepChainsLeft σ hI b u v w z = threeStepChains σ hI b u v w :=
  Set.sep_eq_self_iff_mem_true.mpr fun _ hc ↦ relPosition_eq_of_mul_subset h hc.1 hc.2.1

/-- If `(IvI)(IwI)` is contained in the single double coset `IzI`, then the last two steps of a
chain always span `z`. -/
theorem threeStepChainsRight_eq (h : doubleCoset v I I * doubleCoset w I I ⊆ doubleCoset z I I) :
    threeStepChainsRight σ hI b u v w z = threeStepChains σ hI b u v w :=
  Set.sep_eq_self_iff_mem_true.mpr fun _ hc ↦ relPosition_eq_of_mul_subset h hc.2.1 hc.2.2

/-- Rotating `p →ᵤ q →ᵥ r →_w F p` gives `q →ᵥ r →_w F p →_{σ(u)} F q`. -/
theorem rotate_mem_threeStepChains_iff :
    (q, r, F p) ∈ threeStepChains σ hI b v w (σ u) ↔ (p, q, r) ∈ threeStepChains σ hI b u v w := by
  rw [mem_threeStepChains_iff, mem_threeStepChains_iff, relPosition_twistedTranslation_eq_mk_iff,
    ← and_assoc, and_comm]

/-- Rotation carries the chains whose last two steps span `z` to those whose first two steps span
`z`. -/
theorem rotate_mem_threeStepChainsLeft_iff :
    (q, r, F p) ∈ threeStepChainsLeft σ hI b v w (σ u) z ↔
      (p, q, r) ∈ threeStepChainsRight σ hI b u v w z := by
  rw [mem_threeStepChainsLeft_iff, mem_threeStepChainsRight_iff, rotate_mem_threeStepChains_iff]

variable (σ hI b u v w) in
/-- **Rotation** `(p, q, r) ↦ (q, r, F p)` is a bijection from the chains with steps `u`, `v`, `w`
to those with steps `v`, `w`, `σ(u)`. -/
theorem bijOn_rotate_threeStepChains :
    Set.BijOn (fun c ↦ (c.2.1, c.2.2, F c.1)) (threeStepChains σ hI b u v w)
      (threeStepChains σ hI b v w (σ u)) := by
  refine ⟨fun c hc ↦ rotate_mem_threeStepChains_iff.mpr hc, fun c _ c' _ h ↦ ?_, fun c hc ↦ ?_⟩
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext ((F).injective h.2.2) (Prod.ext h.1 h.2.1)
  · refine ⟨((F).symm c.2.2, c.1, c.2.1), ?_, by simp⟩
    rw [← rotate_mem_threeStepChains_iff, Equiv.apply_symm_apply]
    exact hc

/-- **Forgetting the coset between the first two steps.** If `z ∈ (IuI)(IvI)`, then
`(p, q, r) ↦ (p, r)` maps the chains with steps `u`, `v`, `w` whose first two steps span `z` onto
the chains with steps `z`, `w`. -/
theorem image_threeStepChainsLeft (hz : z ∈ doubleCoset u I I * doubleCoset v I I) :
    (fun c ↦ (c.1, c.2.2)) '' threeStepChainsLeft σ hI b u v w z = twoStepChains σ hI b z w := by
  refine subset_antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨hc.2, hc.1.2.2⟩
  · obtain ⟨q, hq, hq'⟩ := exists_relPosition_eq_iff.mpr ⟨z, hz, hc.1⟩
    exact ⟨(c.1, q, c.2), ⟨⟨hq, hq', hc.2⟩, hc.1⟩, rfl⟩

/-- **Forgetting the coset between the last two steps.** If `z ∈ (IvI)(IwI)`, then
`(p, q, r) ↦ (p, q)` maps the chains with steps `u`, `v`, `w` whose last two steps span `z` onto
the chains with steps `u`, `z`. -/
theorem image_threeStepChainsRight (hz : z ∈ doubleCoset v I I * doubleCoset w I I) :
    (fun c ↦ (c.1, c.2.1)) '' threeStepChainsRight σ hI b u v w z = twoStepChains σ hI b u z := by
  refine subset_antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨hc.1.1, hc.2⟩
  · obtain ⟨r, hr, hr'⟩ := exists_relPosition_eq_iff.mpr ⟨z, hz, hc.2⟩
    exact ⟨(c.1, c.2, r), ⟨⟨hc.1, hr, hr'⟩, hc.2⟩, rfl⟩

/-- If the product of `IuI` and `IvI` is exact, then forgetting the coset between the first two
steps is a bijection from the chains with steps `u`, `v`, `w` to those with steps `u v`, `w`. -/
theorem bijOn_threeStepChains_left (h : IsExactMul I u v) :
    Set.BijOn (fun c ↦ (c.1, c.2.2)) (threeStepChains σ hI b u v w)
      (twoStepChains σ hI b (u * v) w) := by
  rw [← threeStepChainsLeft_eq h.mul_subset, ← image_threeStepChainsLeft
    (h.mul_eq ▸ mem_doubleCoset_self I I _)]
  refine Set.InjOn.bijOn_image ?_
  rintro ⟨p, q, r⟩ hc ⟨p', q', r'⟩ hc' he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact congrArg (p, ·, r) ((h.existsUnique_relPosition_eq hc.2).unique ⟨hc.1.1, hc.1.2.1⟩
    ⟨hc'.1.1, hc'.1.2.1⟩)

/-- If the product of `IvI` and `IwI` is exact, then forgetting the coset between the last two
steps is a bijection from the chains with steps `u`, `v`, `w` to those with steps `u`, `v w`. -/
theorem bijOn_threeStepChains_right (h : IsExactMul I v w) :
    Set.BijOn (fun c ↦ (c.1, c.2.1)) (threeStepChains σ hI b u v w)
      (twoStepChains σ hI b u (v * w)) := by
  rw [← threeStepChainsRight_eq h.mul_subset, ← image_threeStepChainsRight
    (h.mul_eq ▸ mem_doubleCoset_self I I _)]
  refine Set.InjOn.bijOn_image ?_
  rintro ⟨p, q, r⟩ hc ⟨p', q', r'⟩ hc' he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact congrArg (p, q, ·) ((h.existsUnique_relPosition_eq hc.2).unique hc.1.2 hc'.1.2)

end TauCeti.ADLV
