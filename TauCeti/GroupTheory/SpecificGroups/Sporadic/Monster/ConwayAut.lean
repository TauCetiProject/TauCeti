/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.ShortElements
import TauCeti.GroupTheory.Automorphism.Outer.Basic
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Order
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.ParkerLoop

/-!
# The automorphisms of Conway's group `Q_x` above `Co₁`

Conway's group `Q_x`, the diagonal extension of the Parker loop, is an extraspecial group of order
`2 ^ 25` whose quotient by its centre is the Leech lattice modulo two, `Λ / 2Λ`
(`TauCeti.BinaryGolay.leechModTwoHom`). Every automorphism of `Q_x` preserves the centre, so it
induces an automorphism of `Λ / 2Λ` (`TauCeti.BinaryGolay.leechModTwoAutHom`), and the
automorphisms inducing the identity are exactly the inner ones
(`TauCeti.BinaryGolay.ker_leechModTwoAutHom`), because `Q_x` is finite and extraspecial.

The first Conway group `Co₁` acts faithfully on `Λ / 2Λ`. The automorphisms of `Q_x` that induce
on `Λ / 2Λ` the action of an element of `Co₁` form the subgroup `TauCeti.BinaryGolay.conwayAut`.
The element of `Co₁` is unique, which gives a homomorphism `TauCeti.BinaryGolay.conwayAutHom` to
`Co₁`. It is onto, because every element of `Co₁` lifts to an automorphism of `Q_x`, and its
kernel consists of the inner automorphisms, a copy of `Q_x` modulo its centre. Hence the group is
an extension of `Co₁` by an elementary abelian group of order `2 ^ 24`, of order `2 ^ 24 * |Co₁|`.

A noncentral element of `Q_x` is conjugate to the other element with the same image in `Λ / 2Λ`,
so an automorphism above a given element of `Co₁` can be chosen with a prescribed value at a
noncentral element (`TauCeti.BinaryGolay.exists_conwayAutHom_eq_and_apply_eq`). Hence the
stabilizer of a noncentral element `x` maps onto the stabilizer in `Co₁` of the image of `x`
(`TauCeti.BinaryGolay.map_conwayAutHom_stabilizer`), and the automorphisms in it above the
identity are the conjugations by the centralizer of `x`
(`TauCeti.BinaryGolay.ker_conwayAutHom_inf_stabilizer`).

The group preserves the short elements of `Q_x`, the elements above the classes of the minimal
vectors of the Leech lattice, so it acts on the module `98280_x`
(`TauCeti.BinaryGolay.shortRep`). It is transitive on the `196560` short elements, and the
stabilizer of a short element has order `2 ^ 23 * |Co₂|`
(`TauCeti.BinaryGolay.natCard_stabilizer_conwayAut_of_mem_shortElements`): it is an extension of
the stabilizer in `Co₁` of the class of a minimal vector, of the order of the second Conway
group, by a group of order `2 ^ 23`. The group also contains the automorphisms of `Q_x` given by
the standard automorphisms of the Parker loop.

In Conway's construction of the Monster, the involution centralizer `2^{1+24}.Co₁` acts on its
normal subgroup `Q_x` by conjugation, and the automorphisms it induces are those above `Co₁`; the
stabilizer of a short element then corresponds to the centralizer of a short involution, of shape
`2^{1+23}.Co₂`. That construction is not carried out in this file.

## Main definitions

* `TauCeti.BinaryGolay.leechModTwoAutHom`: the automorphism of `Λ / 2Λ` induced by an
  automorphism of `Q_x`.
* `TauCeti.BinaryGolay.conwayAut`: the group of the automorphisms of `Q_x` above `Co₁`.
* `TauCeti.BinaryGolay.conwayAutHom`: the homomorphism from that group onto `Co₁`.

## Main results

* `TauCeti.BinaryGolay.ker_leechModTwoAutHom`: the automorphisms of `Q_x` acting trivially on
  `Λ / 2Λ` are the inner automorphisms.
* `TauCeti.BinaryGolay.mem_conwayAut_iff`: an automorphism of `Q_x` is above `Co₁` exactly when
  some element of `Co₁` induces the same map of `Λ / 2Λ`.
* `TauCeti.BinaryGolay.leechModTwoHom_conwayAut_apply`: the homomorphism from `Q_x` onto
  `Λ / 2Λ` is equivariant for the automorphisms above `Co₁`.
* `TauCeti.BinaryGolay.conwayAutHom_surjective`, `TauCeti.BinaryGolay.ker_conwayAutHom`: the
  homomorphism to `Co₁` is onto, with kernel the inner automorphisms
  (`TauCeti.BinaryGolay.range_conj_le_conwayAut`, `TauCeti.BinaryGolay.conwayAutHom_eq_one_iff`).
* `TauCeti.BinaryGolay.natCard_conwayAut`: the group has order `2 ^ 24 * |Co₁|`.
* `TauCeti.BinaryGolay.toMulAut_mem_conwayAut`, `TauCeti.BinaryGolay.conwayAutHom_toMulAut`: the
  standard automorphisms of the loop are above `Co₁`, over the coordinate permutations.
* `TauCeti.BinaryGolay.exists_conwayAutHom_eq_and_apply_eq`: an automorphism above a given
  element of `Co₁` with a prescribed value at a noncentral element.
* `TauCeti.BinaryGolay.map_conwayAutHom_stabilizer`,
  `TauCeti.BinaryGolay.ker_conwayAutHom_inf_stabilizer`: the stabilizer of a noncentral element
  maps onto the stabilizer of its image in `Co₁`, and its automorphisms above the identity are
  the conjugations by the centralizer of the element.
* `TauCeti.BinaryGolay.conwayAut_le_shortAut`: the automorphisms above `Co₁` preserve the short
  elements.
* `TauCeti.BinaryGolay.exists_conwayAut_apply_eq_of_mem_shortElements`,
  `TauCeti.BinaryGolay.orbit_conwayAut_of_mem_shortElements`: they are transitive on the short
  elements.
* `TauCeti.BinaryGolay.natCard_stabilizer_conwayAut_of_mem_shortElements`: the stabilizer of a
  short element has order `2 ^ 23 * |Co₂|`.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1.
-/

public section

noncomputable section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop Sporadic

variable (θ : LoopFactorSet code)

/-! ### The action of the automorphisms of `Q_x` on the Leech lattice modulo two -/

/-- **The automorphism of the Leech lattice modulo two induced by an automorphism of `Q_x`**: an
automorphism of Conway's group `Q_x` preserves the centre, the kernel of
`TauCeti.BinaryGolay.leechModTwoHom`, so it induces an automorphism of the quotient `Λ / 2Λ`. -/
def leechModTwoAutHom : MulAut (DiagonalExtension θ) →*
    MulAut (Multiplicative (QuotSMulTop (2 : ℤ) leechLattice)) :=
  (MulAut.congr (centerQuotientEquivLeechModTwo θ)).toMonoidHom.comp
    (MulAut.mapQuotient (Subgroup.center (DiagonalExtension θ)))

/-- The automorphism of `Λ / 2Λ` induced by an automorphism `α` of `Q_x` sends the image of `x`
to the image of `α x`. -/
@[simp]
theorem leechModTwoAutHom_apply_leechModTwoHom (α : MulAut (DiagonalExtension θ))
    (x : DiagonalExtension θ) :
    leechModTwoAutHom θ α (leechModTwoHom θ x) = leechModTwoHom θ (α x) := by
  simp [leechModTwoAutHom, ← centerQuotientEquivLeechModTwo_mk]

/-- **The automorphisms of `Q_x` acting trivially on the Leech lattice modulo two are the inner
automorphisms**, because `Q_x` is a finite extraspecial group. -/
theorem ker_leechModTwoAutHom :
    (leechModTwoAutHom θ).ker = (MulAut.conj : DiagonalExtension θ →* _).range := by
  rw [leechModTwoAutHom, MonoidHom.ker_comp_of_injective _ _ (MulAut.congr _).injective,
    (isExtraspecial_diagonalExtension_codeLoop θ).ker_mapQuotient_center]

/-! ### The automorphisms above `Co₁` -/

/-- The action of `Co₁` on the Leech lattice modulo two, as automorphisms of its multiplicative
copy, the quotient of `Q_x` by its centre. -/
private def co1ModTwoAutHom : Co1 →* MulAut (Multiplicative (QuotSMulTop (2 : ℤ) leechLattice)) :=
  (MulAutMultiplicative (QuotSMulTop (2 : ℤ) leechLattice)).symm.toMonoidHom.comp
    (DistribMulAction.toAddAut Co1 (QuotSMulTop (2 : ℤ) leechLattice))

private theorem co1ModTwoAutHom_apply (g : Co1)
    (v : Multiplicative (QuotSMulTop (2 : ℤ) leechLattice)) :
    co1ModTwoAutHom g v = .ofAdd (g • v.toAdd) := by
  simp [co1ModTwoAutHom]

private theorem co1ModTwoAutHom_injective : Function.Injective co1ModTwoAutHom := fun g h hgh ↦
  FaithfulSMul.eq_of_smul_eq_smul fun v : QuotSMulTop (2 : ℤ) leechLattice ↦ by
    simpa [co1ModTwoAutHom_apply] using DFunLike.congr_fun hgh (.ofAdd v)

variable {θ} in
/-- The automorphism of `Λ / 2Λ` induced by an automorphism `α` of `Q_x` is the action of the
element `g` of `Co₁` exactly when the image of `α x` is `g` applied to the image of `x`, for
every `x`. -/
private theorem leechModTwoAutHom_eq_co1ModTwoAutHom_iff {α : MulAut (DiagonalExtension θ)}
    {g : Co1} :
    leechModTwoAutHom θ α = co1ModTwoAutHom g ↔
      ∀ x, leechModTwoHom θ (α x) = .ofAdd (g • (leechModTwoHom θ x).toAdd) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ MulEquiv.ext fun v ↦ ?_⟩
  · rw [← leechModTwoAutHom_apply_leechModTwoHom, h, co1ModTwoAutHom_apply]
  · obtain ⟨x, rfl⟩ := leechModTwoHom_surjective θ v
    rw [leechModTwoAutHom_apply_leechModTwoHom, h, co1ModTwoAutHom_apply]

/-- **The group of the automorphisms of Conway's group `Q_x` above `Co₁`**: the automorphisms of
`Q_x` that induce on its quotient by the centre, the Leech lattice modulo two, the action of an
element of the first Conway group. -/
def conwayAut : Subgroup (MulAut (DiagonalExtension θ)) :=
  co1ModTwoAutHom.range.comap (leechModTwoAutHom θ)

variable {θ}

/-- An automorphism of `Q_x` is above `Co₁` exactly when the automorphism it induces on the Leech
lattice modulo two is the action of an element of `Co₁`. -/
private theorem mem_conwayAut_iff_mem_range {α : MulAut (DiagonalExtension θ)} :
    α ∈ conwayAut θ ↔ leechModTwoAutHom θ α ∈ co1ModTwoAutHom.range :=
  Iff.rfl

/-- An automorphism `α` of `Q_x` is above `Co₁` exactly when some element `g` of `Co₁` induces the
same map of the Leech lattice modulo two: the image of `α x` is `g` applied to the image of
`x`. -/
theorem mem_conwayAut_iff {α : MulAut (DiagonalExtension θ)} :
    α ∈ conwayAut θ ↔ ∃ g : Co1, ∀ x,
      leechModTwoHom θ (α x) = .ofAdd (g • (leechModTwoHom θ x).toAdd) := by
  rw [mem_conwayAut_iff_mem_range, MonoidHom.mem_range]
  exact exists_congr fun g ↦ eq_comm.trans leechModTwoAutHom_eq_co1ModTwoAutHom_iff

variable (θ) in
/-- **The homomorphism to `Co₁` from the group of the automorphisms of `Q_x` above `Co₁`**,
sending an automorphism to the element of the first Conway group that induces the same map of the
Leech lattice modulo two. That element is unique, because `Co₁` acts faithfully. -/
def conwayAutHom : conwayAut θ →* Co1 :=
  (MonoidHom.ofInjective co1ModTwoAutHom_injective).symm.toMonoidHom.comp
    (((leechModTwoAutHom θ).comp (conwayAut θ).subtype).codRestrict co1ModTwoAutHom.range
      fun α ↦ mem_conwayAut_iff_mem_range.mp α.property)

/-- The element of `Co₁` below an automorphism of `Q_x` acts on the Leech lattice modulo two as
the automorphism induced by it. -/
private theorem co1ModTwoAutHom_conwayAutHom (α : conwayAut θ) :
    co1ModTwoAutHom (conwayAutHom θ α) = leechModTwoAutHom θ α := by
  simp [conwayAutHom, ← MonoidHom.ofInjective_apply co1ModTwoAutHom_injective]

/-- The element of `Co₁` below an automorphism `α` of `Q_x` is `g` exactly when `g` induces the
same map of the Leech lattice modulo two as `α`. -/
theorem conwayAutHom_eq_iff {α : conwayAut θ} {g : Co1} :
    conwayAutHom θ α = g ↔ ∀ x, leechModTwoHom θ ((α : MulAut (DiagonalExtension θ)) x) =
      .ofAdd (g • (leechModTwoHom θ x).toAdd) := by
  rw [← leechModTwoAutHom_eq_co1ModTwoAutHom_iff, ← co1ModTwoAutHom_conwayAutHom,
    co1ModTwoAutHom_injective.eq_iff]

/-- **The homomorphism from `Q_x` onto the Leech lattice modulo two is equivariant for the
automorphisms above `Co₁`**: the image of `α x` is the element `TauCeti.BinaryGolay.conwayAutHom`
of `Co₁` below `α` applied to the image of `x`. -/
theorem leechModTwoHom_conwayAut_apply (α : conwayAut θ) (x : DiagonalExtension θ) :
    leechModTwoHom θ ((α : MulAut (DiagonalExtension θ)) x) =
      .ofAdd (conwayAutHom θ α • (leechModTwoHom θ x).toAdd) :=
  conwayAutHom_eq_iff.mp rfl x

variable (θ) in
/-- **Every element of `Co₁` is below an automorphism of `Q_x`**: the homomorphism
`TauCeti.BinaryGolay.conwayAutHom` is onto the first Conway group. -/
theorem conwayAutHom_surjective : Function.Surjective (conwayAutHom θ) := fun g ↦
  let ⟨α, hα⟩ := Co1.exists_mulAut_leechModTwoHom_eq θ g
  ⟨⟨α, mem_conwayAut_iff.mpr ⟨g, hα⟩⟩, conwayAutHom_eq_iff.mpr hα⟩

/-! ### The inner automorphisms -/

variable (θ) in
/-- **The inner automorphisms of `Q_x` are above `Co₁`**: they induce the identity of the Leech
lattice modulo two. -/
theorem range_conj_le_conwayAut :
    (MulAut.conj : DiagonalExtension θ →* _).range ≤ conwayAut θ := by
  rw [← ker_leechModTwoAutHom, conwayAut]
  exact MonoidHom.ker_le_comap _ _

variable (θ) in
/-- Conjugation by an element of `Q_x` is an automorphism above `Co₁`. -/
theorem conj_mem_conwayAut (y : DiagonalExtension θ) : MulAut.conj y ∈ conwayAut θ :=
  range_conj_le_conwayAut θ ⟨y, rfl⟩

/-- An automorphism of `Q_x` above `Co₁` is above the identity exactly when it is inner. -/
theorem conwayAutHom_eq_one_iff {α : conwayAut θ} :
    conwayAutHom θ α = 1 ↔ ∃ y, MulAut.conj y = (α : MulAut (DiagonalExtension θ)) := by
  -- Both sides say that `α` induces the identity of the Leech lattice modulo two.
  rw [← MonoidHom.mem_range, ← ker_leechModTwoAutHom, MonoidHom.mem_ker,
    ← co1ModTwoAutHom_conwayAutHom, map_eq_one_iff _ co1ModTwoAutHom_injective]

/-- The inner automorphisms of `Q_x` are above the identity of `Co₁`. -/
@[simp]
theorem conwayAutHom_conj (y : DiagonalExtension θ) :
    conwayAutHom θ ⟨MulAut.conj y, conj_mem_conwayAut θ y⟩ = 1 :=
  conwayAutHom_eq_one_iff.mpr ⟨y, rfl⟩

variable (θ) in
/-- **The kernel of the homomorphism to `Co₁` consists of the inner automorphisms of `Q_x`.** -/
theorem ker_conwayAutHom :
    (conwayAutHom θ).ker =
      (MulAut.conj : DiagonalExtension θ →* _).range.subgroupOf (conwayAut θ) := by
  ext α
  rw [MonoidHom.mem_ker, conwayAutHom_eq_one_iff, Subgroup.mem_subgroupOf, MonoidHom.mem_range]

variable (θ) in
/-- **The group of the automorphisms of `Q_x` above `Co₁` has order `2 ^ 24 * |Co₁|`**, the
order of a group of shape `2^24.Co₁`: it maps onto `Co₁`, and the kernel is the group of inner
automorphisms of `Q_x`, a copy of the Leech lattice modulo two. -/
theorem natCard_conwayAut : Nat.card (conwayAut θ) = 69755919563168164085760000 := by
  -- The kernel is the group of inner automorphisms, a copy of `Q_x` modulo its centre, which is
  -- the Leech lattice modulo two.
  have hker : Nat.card (conwayAutHom θ).ker = 2 ^ 24 := by
    rw [ker_conwayAutHom,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (range_conj_le_conwayAut θ)).toEquiv,
      ← Nat.card_congr (MulAut.quotientCenterEquivRangeConj (DiagonalExtension θ)).toEquiv,
      Nat.card_congr (centerQuotientEquivLeechModTwo θ).toEquiv,
      Nat.card_congr Multiplicative.toAdd, natCard_quotSMulTop_two_leechLattice]
  rw [← Subgroup.card_mul_index (conwayAutHom θ).ker, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (conwayAutHom_surjective θ), Subgroup.card_top, hker, card_Co1]
  norm_num

/-! ### Standard automorphisms -/

/-- **The standard automorphisms of the loop are above `Co₁`**: a standard automorphism above
the coordinate permutation `σ` acts on `Q_x`, and induces on the Leech lattice modulo two the
action of the coordinate permutation `π_σ` in `Co₁`. -/
theorem toMulAut_mem_conwayAut (p : standardAut θ) :
    MulDistribMulAction.toMulAut (standardAut θ) (DiagonalExtension θ) p ∈ conwayAut θ :=
  mem_conwayAut_iff.mpr ⟨_, leechModTwoHom_smul θ p⟩

/-- The element of `Co₁` below the automorphism of `Q_x` given by a standard automorphism of the
loop above the coordinate permutation `σ` is the coordinate permutation `π_σ`. -/
theorem conwayAutHom_toMulAut (p : standardAut θ) :
    conwayAutHom θ ⟨_, toMulAut_mem_conwayAut p⟩ =
      (Co0.coordPermHom ((AdditiveCode.permutationAutToAddSubgroupMulEquiv
        BinaryGolay.code).symm p.val.2) : Co1) :=
  conwayAutHom_eq_iff.mpr (leechModTwoHom_smul θ p)

/-! ### Automorphisms with a prescribed value, and stabilizers -/

/-- **An automorphism above a given element of `Co₁` with a prescribed value**: if `x` is a
noncentral element of `Q_x` and the image of `y` in the Leech lattice modulo two is `g` applied
to the image of `x`, for `g` in `Co₁`, then some automorphism of `Q_x` above `g` sends `x` to `y`.
Any automorphism above `g` sends `x` to `y` or to the other element with the same image as `y`,
and the two are conjugate in `Q_x`, because `Q_x` is extraspecial. -/
theorem exists_conwayAutHom_eq_and_apply_eq {x y : DiagonalExtension θ}
    (hx : x ∉ Subgroup.center (DiagonalExtension θ)) {g : Co1}
    (h : leechModTwoHom θ y = .ofAdd (g • (leechModTwoHom θ x).toAdd)) :
    ∃ α : conwayAut θ, conwayAutHom θ α = g ∧ (α : MulAut (DiagonalExtension θ)) x = y := by
  obtain ⟨α, rfl⟩ := conwayAutHom_surjective θ g
  -- The elements `α x` and `y` have the same image, and `α x` is not central, so they are
  -- conjugate.
  have hαx : (α : MulAut (DiagonalExtension θ)) x ∉ Subgroup.center (DiagonalExtension θ) :=
    fun hc ↦ hx (Subgroup.comap_center_le_center (MulEquiv.injective _) (Subgroup.mem_comap.mpr hc))
  have hy : y * ((α : MulAut (DiagonalExtension θ)) x)⁻¹ ∈
      Subgroup.center (DiagonalExtension θ) := by
    rw [← ker_leechModTwoHom, MonoidHom.mem_ker, map_mul, map_inv, h,
      ← leechModTwoHom_conwayAut_apply, mul_inv_cancel]
  obtain ⟨c, hc⟩ := isConj_iff.mp
    (((isExtraspecial_diagonalExtension_codeLoop θ).isConj_iff_mul_inv_mem_center hαx).mpr hy)
  exact ⟨⟨MulAut.conj c, conj_mem_conwayAut θ c⟩ * α,
    by rw [map_mul, conwayAutHom_conj, one_mul], by simpa using hc⟩

/-- **The stabilizer of a noncentral element of `Q_x` among the automorphisms above `Co₁` maps
onto the stabilizer in `Co₁` of its image** in the Leech lattice modulo two. -/
theorem map_conwayAutHom_stabilizer {x : DiagonalExtension θ}
    (hx : x ∉ Subgroup.center (DiagonalExtension θ)) :
    (MulAction.stabilizer (conwayAut θ) x).map (conwayAutHom θ) =
      MulAction.stabilizer Co1 (leechModTwoHom θ x).toAdd := by
  ext g
  simp only [Subgroup.mem_map, MulAction.mem_stabilizer_iff, Subgroup.smul_def, MulAut.smul_def]
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨α, hα, rfl⟩
    have h := leechModTwoHom_conwayAut_apply α x
    rw [hα] at h
    exact Multiplicative.ofAdd.injective (h.symm.trans (ofAdd_toAdd _).symm)
  · obtain ⟨α, rfl, hα⟩ := exists_conwayAutHom_eq_and_apply_eq hx (y := x) (g := g)
      (by rw [hg, ofAdd_toAdd])
    exact ⟨α, hα, rfl⟩

/-- **The automorphisms above the identity of `Co₁` that fix an element `x` of `Q_x` are the
conjugations by the elements commuting with `x`.** Together with
`TauCeti.BinaryGolay.map_conwayAutHom_stabilizer` this describes the stabilizer of a noncentral
`x` as an extension of the stabilizer of its image in `Co₁` by the centralizer of `x` in `Q_x`
modulo the centre. -/
theorem ker_conwayAutHom_inf_stabilizer (x : DiagonalExtension θ) :
    (conwayAutHom θ).ker ⊓ MulAction.stabilizer (conwayAut θ) x =
      ((Subgroup.centralizer {x}).map MulAut.conj).subgroupOf (conwayAut θ) := by
  ext α
  simp only [Subgroup.mem_inf, MonoidHom.mem_ker, conwayAutHom_eq_one_iff,
    MulAction.mem_stabilizer_iff, Subgroup.smul_def, MulAut.smul_def, Subgroup.mem_subgroupOf,
    Subgroup.mem_map]
  have hfix (c : DiagonalExtension θ) :
      MulAut.conj c x = x ↔ c ∈ Subgroup.centralizer {x} := by
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, MulAut.conj_apply,
      mul_inv_eq_iff_eq_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨c, hc⟩, hα⟩
    rw [← hc, hfix] at hα
    exact ⟨c, hα, hc⟩
  · rintro ⟨c, hcx, hc⟩
    exact ⟨⟨c, hc⟩, by rwa [← hc, hfix]⟩

/-! ### The action on the short elements -/

variable (θ) in
/-- **The automorphisms of `Q_x` above `Co₁` preserve the short elements**, because `Co₁`
preserves the classes of the minimal vectors in the Leech lattice modulo two. Hence the group
`TauCeti.BinaryGolay.conwayAut` acts on the module `98280_x` through
`TauCeti.BinaryGolay.shortRep`. -/
theorem conwayAut_le_shortAut : conwayAut θ ≤ shortAut θ := fun α hα ↦ by
  obtain ⟨g, hg⟩ := mem_conwayAut_iff.mp hα
  refine mem_shortAut_iff.mpr fun x ↦ ?_
  rw [mem_shortElements_iff, hg, toAdd_ofAdd, Co1.smul_mem_normClassesModTwo_four_iff,
    mem_shortElements_iff]

/-- **The automorphisms of `Q_x` above `Co₁` are transitive on the short elements**: `Co₁` is
transitive on the classes of the minimal vectors in the Leech lattice modulo two, and the two
short elements above a class are conjugate in `Q_x`. -/
theorem exists_conwayAut_apply_eq_of_mem_shortElements {x y : DiagonalExtension θ}
    (hx : x ∈ shortElements θ) (hy : y ∈ shortElements θ) :
    ∃ α : conwayAut θ, (α : MulAut (DiagonalExtension θ)) x = y := by
  obtain ⟨g, hg⟩ := Co1.exists_smul_eq_of_mem_normClassesModTwo_four
    (mem_shortElements_iff.mp hx) (mem_shortElements_iff.mp hy)
  obtain ⟨α, -, hα⟩ := exists_conwayAutHom_eq_and_apply_eq (notMem_center_of_mem_shortElements hx)
    (y := y) (g := g) (by rw [hg, ofAdd_toAdd])
  exact ⟨α, hα⟩

/-- **The short elements of `Q_x` form one orbit of the automorphisms above `Co₁`.** -/
theorem orbit_conwayAut_of_mem_shortElements {x : DiagonalExtension θ}
    (hx : x ∈ shortElements θ) : MulAction.orbit (conwayAut θ) x = shortElements θ := by
  ext y
  simp only [MulAction.mem_orbit_iff, Subgroup.smul_def, MulAut.smul_def]
  refine ⟨?_, exists_conwayAut_apply_eq_of_mem_shortElements hx⟩
  rintro ⟨α, rfl⟩
  exact (mem_shortAut_iff.mp (conwayAut_le_shortAut θ α.property) x).mpr hx

/-- **The stabilizer of a short element of `Q_x` among the automorphisms above `Co₁` has order
`2 ^ 23 * |Co₂|`**, which is `354883595661213696000`: the group has order `2 ^ 24 * |Co₁|` and
is transitive on the `196560` short elements. The stabilizer is an extension of the stabilizer
in `Co₁` of a class of a minimal vector, of the order of the second Conway group, by a group of
order `2 ^ 23`. -/
theorem natCard_stabilizer_conwayAut_of_mem_shortElements {x : DiagonalExtension θ}
    (hx : x ∈ shortElements θ) :
    Nat.card (MulAction.stabilizer (conwayAut θ) x) = 354883595661213696000 := by
  have h := (MulAction.stabilizer (conwayAut θ) x).index_mul_card
  rw [MulAction.index_stabilizer, orbit_conwayAut_of_mem_shortElements hx, ncard_shortElements,
    natCard_conwayAut] at h
  omega

end TauCeti.BinaryGolay
