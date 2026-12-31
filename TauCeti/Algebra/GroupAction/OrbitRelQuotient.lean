/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Data.Setoid.Basic
import TauCeti.GroupTheory.Index.Basic

/-!
# Generic orbit-relation quotient helpers

This file records small generic additions to Mathlib's `MulAction.orbitRel.Quotient` API.
Normalizer and normalizer-quotient actions on subgroup orbit spaces live in
`TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer`, and induced maps of orbit spaces from
equivariant maps and invariant subsets live in
`TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map`.

## Main declarations

* `TauCeti.MulAction.orbitRelQuotientBotEquiv`: the quotient by the trivial subgroup is the
  original space.
* `TauCeti.MulAction.transversalEquivOrbitRelQuotient`: a set meeting every orbit, such that a
  group element carrying one of its points into it fixes that point, is a set of orbit
  representatives.
* `TauCeti.MulAction.mk_eq_iff_mem_orbit_out`: a point lies in an orbit exactly when it lies in
  the orbit of the chosen representative `Quotient.out`.
* `TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq`: two points have the same
  orbit class exactly when one is a translate of the other.
* `TauCeti.MulAction.exists_smul_out_eq`: every point of an orbit is a translate of the chosen
  representative `Quotient.out` of that orbit.
* `TauCeti.MulAction.apply_out_mk_of_smul_invariant`: an invariant function takes the same value at
  a point and at the chosen representative of its orbit. So such a function `F` gives the function
  `q ↦ F q.out` on the orbit space, and this is compatible with actions that commute with that of
  the group (`TauCeti.MulAction.apply_smul_out_of_smul_invariant`).
* `TauCeti.MulAction.injOn_quotientMk_slice`: if the slice map `(g, s) ↦ g • σ s` is injective
  on `G × U`, then distinct points of `U` lie in distinct orbits.
* `TauCeti.MulAction.injOn_quotientMk_of_disjoint_smul` and
  `TauCeti.AddAction.injOn_quotientMk_of_disjoint_vadd`: the orbit projection is injective on a
  set disjoint from each of its nontrivial translates.
* `TauCeti.MulAction.subsingleton_orbitRelQuotient`: a pretransitive action has at most one
  orbit, so its orbit space is finite.
* `TauCeti.MulAction.card_orbitRelQuotient_eq_one`: a pretransitive action on a nonempty type
  has exactly one orbit, and `TauCeti.MulAction.card_orbitRelQuotient_eq_one_iff`: conversely,
  an action with exactly one orbit is a pretransitive action on a nonempty type.
* `TauCeti.MulAction.card_orbitRelQuotient_anti`: if there are finitely many `H`-orbits,
  enlarging the acting subgroup `H` can only decrease the number of orbits.
* `TauCeti.MulAction.natCard_le_natCard_orbitRelQuotient_mul_natCard`: for finite `G`, there are at
  most `|G|` times as many points as orbits.
* `TauCeti.MulAction.orbitRelQuotientMapOfLE_bot_eq_iff`: equality after the bottom-to-`H`
  quotient map is membership in an `H`-orbit.
* `TauCeti.MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem`: in a cancellative
  action, two translates `g • x` and `k • x` have the same `H`-orbit class exactly when
  `g * k⁻¹ ∈ H`; this holds for an arbitrary subgroup.
* `TauCeti.MulAction.orbitRelQuotient_smul_eq_base_iff`: in a cancellative action, a
  translate has the same `H`-orbit class as the base point exactly when the translator is in
  `H`.
* `TauCeti.MulAction.orbitRelQuotientCongr` and `TauCeti.AddAction.orbitRelQuotientCongr`: an
  equivalence carrying one action to another along a group isomorphism induces an equivalence of
  orbit spaces.
* `TauCeti.MulAction.orbitRelQuotientSMulEquiv`: translation by `g` identifies the orbits of a
  subgroup `H` with those of its conjugate `gHg⁻¹`.
  It is functorial in `g` (`TauCeti.MulAction.orbitRelQuotientSMulEquiv_one`,
  `TauCeti.MulAction.orbitRelQuotientSMulEquiv_symm`,
  `TauCeti.MulAction.orbitRelQuotientSMulEquiv_trans`), natural in inclusions of subgroups
  (`TauCeti.MulAction.map_of_le_orbitRelQuotientSMulEquiv`), and commutes with each action that
  commutes with the action of `G` (`TauCeti.MulAction.orbitRelQuotientSMulEquiv_smul`).
* `TauCeti.MulAction.orbitRelQuotientLift`: a `G`-invariant map descends to the orbit space,
  uniquely (`TauCeti.MulAction.eq_orbitRelQuotientLift_iff`). A surjection invariant under a
  generating set bounds the number of orbits from below on a finite type
  (`TauCeti.MulAction.card_le_card_orbitRelQuotient_closure_of_surjective`).
* `TauCeti.MulAction.orbitRelQuotientRec`: a `G`-invariant section of the pullback of a family
  `V` over the orbit space descends to a section of `V`, uniquely
  (`TauCeti.MulAction.eq_orbitRelQuotientRec_iff`), and every section of `V` is the descent of its
  pullback (`TauCeti.MulAction.orbitRelQuotientRec_apply_mk`).
* `TauCeti.MulAction.stabilizer_smul_le_iff_of_normal`: whether a point stabilizer lies in a
  normal subgroup depends only on the orbit of the point.
* `TauCeti.MulAction.stabilizer_le_normalCore_iff`: the normal core of a subgroup contains the
  stabilizer of a point exactly when the subgroup contains the stabilizers along its orbit.
* `TauCeti.MulAction.stabilizer_sigma_mk`: the stabilizer of a sigma point is its fibre
  stabilizer.
* `TauCeti.MulAction.orbitRelQuotientSigmaEquiv`: the orbit space of a componentwise sigma
  action is the sigma type of the fibre orbit spaces.
* `TauCeti.MulAction.orbitRelQuotientSumEquiv`: the orbit space of an action on `X ⊕ Y` is the
  sum of the orbit spaces of `X` and `Y`.
* `TauCeti.MulAction.equivSubgroupOrbitsQuotientGroup_symm_mk` and
  `TauCeti.MulAction.equivSubgroupOrbitsQuotientGroup_mapOfLE`: the representative convention of
  Mathlib's `equivSubgroupOrbitsQuotientGroup` and its naturality in subgroup inclusions.
* `MulAction.orbitRel.Quotient.instMulActionQuotientGroup`: for a normal subgroup `H`, the
  quotient group `G ⧸ H` acts on the space of `H`-orbits by translating representatives
  (`MulAction.orbitRel.Quotient.mk_smul_mk`), and its additive version;
  `Subgroup.orbitRelQuotientEquiv` (and `AddSubgroup.orbitRelQuotientEquiv`) identifies the
  `(G ⧸ N)`-orbits on `N`-orbits with the `G`-orbits, and
  `Subgroup.stabilizer_quotientGroup_orbitRelQuotient_mk`,
  `Subgroup.comap_stabilizer_quotientGroup_orbitRelQuotient_mk`, and
  `Subgroup.card_orbit_quotientGroup_mul_card_orbit_normal` (with their additive versions)
  compute the stabilizer in `G ⧸ N` of an `N`-orbit, its preimage in `G`, and the orbit-size
  factorization across `N`; `MonoidHom.apply_mem_map_stabilizer_iff` (and its additive version)
  reads the image of a stabilizer under a homomorphism on the orbits of its kernel.
* `MulAction.orbitRel.Quotient.instMulActionOfSMulCommClass`: an action commuting with that of
  `K` acts on the space of `K`-orbits by translating representatives
  (`MulAction.orbitRel.Quotient.smul_mk`, `MulAction.orbitRel.Quotient.smul_comp_mk`,
  `MulAction.orbitRel.Quotient.smul_comp_prodMap_mk`), and its additive version.
* `TauCeti.AddAction.orbitRelQuotientEquivMultiplicative` and
  `TauCeti.MulAction.orbitRelQuotientEquivAdditive`: the canonical equivalences of orbit spaces
  identifying an action of `G` with the corresponding action of `Multiplicative G` or `Additive G`.
-/

public section

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X]

/-- The orbit relation of a trivial group is equality. -/
@[simp]
theorem MulAction.orbitRel_of_subsingleton [Subsingleton G] : MulAction.orbitRel G X = ⊥ := by
  ext x y
  simp [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subsingleton.elim _ (1 : G), eq_comm]

/-- Quotienting a group action by the trivial subgroup gives back the original space. -/
def MulAction.orbitRelQuotientBotEquiv :
    MulAction.orbitRel.Quotient (⊥ : Subgroup G) X ≃ X :=
  (Quotient.congrRight fun _ _ ↦ by rw [MulAction.orbitRel_of_subsingleton]).trans
    Setoid.quotientBotEquiv

/-- The bottom-subgroup quotient equivalence sends a class to its representative. -/
@[simp]
lemma MulAction.orbitRelQuotientBotEquiv_mk (x : X) :
    MulAction.orbitRelQuotientBotEquiv
        (G := G) (X := X) (Quotient.mk'' x :
          MulAction.orbitRel.Quotient (⊥ : Subgroup G) X) = x :=
  (MulAction.orbitRelQuotientBotEquiv (G := G) (X := X)).right_inv x

/-- The inverse bottom-subgroup quotient equivalence sends a point to its quotient class. -/
@[simp]
lemma MulAction.orbitRelQuotientBotEquiv_symm_apply (x : X) :
    (MulAction.orbitRelQuotientBotEquiv (G := G) (X := X)).symm x =
      (Quotient.mk'' x : MulAction.orbitRel.Quotient (⊥ : Subgroup G) X) :=
  ((MulAction.orbitRelQuotientBotEquiv (G := G) (X := X)).eq_symm_apply).mpr
    (MulAction.orbitRelQuotientBotEquiv_mk (G := G) (X := X) x)

/-- A set `s` meeting every orbit, such that a group element carrying a point of `s` into `s`
fixes that point, is a set of orbit representatives: sending a point of `s` to its orbit is a
bijection onto the orbit space. -/
noncomputable def MulAction.transversalEquivOrbitRelQuotient {s : Set X}
    (hex : ∀ x : X, ∃ g : G, g • x ∈ s)
    (hfix : ∀ x ∈ s, ∀ g : G, g • x ∈ s → g • x = x) : s ≃ MulAction.orbitRel.Quotient G X :=
  Equiv.ofBijective (fun x ↦ Quotient.mk'' x.val)
    ⟨fun x y h ↦ (Quotient.exact h).elim fun g (hg : g • (y : X) = x) ↦
      Subtype.ext <| hg.symm.trans <| hfix _ y.property g <| hg ▸ x.property,
    Quotient.ind fun x ↦ (hex x).elim fun g hg ↦
      ⟨⟨g • x, hg⟩, MulAction.orbitRel.Quotient.quotient_smul_eq⟩⟩

/-- `transversalEquivOrbitRelQuotient` sends a point of `s` to its orbit. -/
@[simp]
lemma MulAction.transversalEquivOrbitRelQuotient_apply {s : Set X}
    (hex : ∀ x : X, ∃ g : G, g • x ∈ s)
    (hfix : ∀ x ∈ s, ∀ g : G, g • x ∈ s → g • x = x) (x : s) :
    MulAction.transversalEquivOrbitRelQuotient hex hfix x = Quotient.mk'' (x : X) :=
  (rfl)

/-- The inverse of `transversalEquivOrbitRelQuotient` sends the orbit of `x ∈ s` back to `x`. -/
@[simp]
lemma MulAction.transversalEquivOrbitRelQuotient_symm_mk {s : Set X}
    (hex : ∀ x : X, ∃ g : G, g • x ∈ s)
    (hfix : ∀ x ∈ s, ∀ g : G, g • x ∈ s → g • x = x) (x : s) :
    (MulAction.transversalEquivOrbitRelQuotient hex hfix).symm (Quotient.mk'' (x : X)) = x :=
  (MulAction.transversalEquivOrbitRelQuotient hex hfix).symm_apply_apply x

/-- The inverse of `transversalEquivOrbitRelQuotient` picks the point of `s` in the given orbit. -/
lemma MulAction.transversalEquivOrbitRelQuotient_symm_mk_mem_orbit {s : Set X}
    (hex : ∀ x : X, ∃ g : G, g • x ∈ s) (hfix : ∀ x ∈ s, ∀ g : G, g • x ∈ s → g • x = x) (x : X) :
    ((MulAction.transversalEquivOrbitRelQuotient hex hfix).symm (Quotient.mk'' x) : X) ∈
      MulAction.orbit G x :=
  Quotient.exact <| (MulAction.transversalEquivOrbitRelQuotient hex hfix).apply_symm_apply _

/-- Two points have the same orbit class exactly when one is a translate of the other. -/
@[to_additive
/-- Two points have the same orbit class exactly when one is a translate of the other. -/]
lemma MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq {x y : X} :
    Quotient.mk (MulAction.orbitRel G X) x = Quotient.mk _ y ↔ ∃ g : G, g • x = y := by
  rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

/-- Equality of bottom-subgroup orbit classes is equality of representatives. -/
@[simp]
lemma MulAction.orbitRelQuotientBot_mk_eq_iff (x y : X) :
    (Quotient.mk'' x : MulAction.orbitRel.Quotient (⊥ : Subgroup G) X) =
        Quotient.mk'' y ↔
      x = y := by
  rw [← MulAction.orbitRelQuotientBotEquiv_symm_apply,
    ← MulAction.orbitRelQuotientBotEquiv_symm_apply, Equiv.apply_eq_iff_eq]

/-- Orbit relations are monotone in the acting subgroup. -/
lemma MulAction.orbitRel_le_of_subgroup_le {H K : Subgroup G} (hHK : H ≤ K) :
    MulAction.orbitRel H X ≤ MulAction.orbitRel K X := by
  intro x y h
  rw [MulAction.orbitRel_apply] at h ⊢
  rcases h with ⟨g, hg⟩
  exact ⟨⟨g.val, hHK g.property⟩, hg⟩

/-- Translating by elements of `G` that agree modulo the normal subgroup `H` sends points in the
same `H`-orbit to points in the same `H`-orbit. -/
@[to_additive
/-- Translating by elements of `G` that agree modulo the normal subgroup `H` sends points in the
same `H`-orbit to points in the same `H`-orbit. -/]
theorem _root_.Subgroup.orbitRel_smul_smul_of_inv_mul_mem (H : Subgroup G) [H.Normal]
    {g g' : G} {p q : X} (hg : g⁻¹ * g' ∈ H) (hpq : MulAction.orbitRel H X p q) :
    MulAction.orbitRel H X (g • p) (g' • q) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hpq ⊢
  obtain ⟨⟨h, hh⟩, rfl⟩ := hpq
  refine ⟨⟨g * h * g'⁻¹, ?_⟩, ?_⟩
  · have hk : g * (h * (g⁻¹ * g')⁻¹) * g⁻¹ ∈ H :=
      ‹H.Normal›.conj_mem _ (H.mul_mem hh (H.inv_mem hg)) g
    simpa [mul_assoc] using hk
  · simp [MulAction.subgroup_smul_def, smul_smul, mul_assoc]

/-- **A point lies in an orbit exactly when it lies in the orbit of the chosen representative.**
This combines Mathlib's `MulAction.orbitRel.Quotient.mem_orbit` and
`MulAction.orbitRel.Quotient.orbit_eq_orbit_out`. -/
@[to_additive AddAction.mk_eq_iff_mem_orbit_out
  /-- **A point lies in an orbit exactly when it lies in the orbit of the chosen representative.**
This combines Mathlib's `AddAction.orbitRel.Quotient.mem_orbit` and
`AddAction.orbitRel.Quotient.orbit_eq_orbit_out`. -/]
theorem MulAction.mk_eq_iff_mem_orbit_out {y : X} {ω : MulAction.orbitRel.Quotient G X} :
    (Quotient.mk'' y : MulAction.orbitRel.Quotient G X) = ω ↔
      y ∈ _root_.MulAction.orbit G ω.out := by
  rw [← MulAction.orbitRel.Quotient.mem_orbit,
    MulAction.orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq']

/-- **Every point of an orbit is a translate of its chosen representative.** This is Mathlib's
`MulAction.orbitRel.Quotient.orbit_eq_orbit_out` in existential form. -/
@[to_additive AddAction.exists_vadd_out_eq /-- **Every point of an orbit is a translate of its
chosen representative.** This is Mathlib's `AddAction.orbitRel.Quotient.orbit_eq_orbit_out` in
existential form. -/]
lemma MulAction.exists_smul_out_eq {y : X} {ω : MulAction.orbitRel.Quotient G X}
    (h : (Quotient.mk'' y : MulAction.orbitRel.Quotient G X) = ω) : ∃ g : G, g • ω.out = y :=
  MulAction.mem_orbit_iff.1 <| MulAction.mk_eq_iff_mem_orbit_out.1 h

/-- An invariant function takes the same value at `x` and at the chosen representative of the orbit
of `x`. -/
@[to_additive AddAction.apply_out_mk_of_vadd_invariant /-- An invariant function takes the same
value at `x` and at the chosen representative of the orbit of `x`. -/]
theorem MulAction.apply_out_mk_of_smul_invariant {β : Type*} {F : X → β}
    (hF : ∀ (g : G) (x : X), F (g • x) = F x) (x : X) :
    F (Quotient.mk (MulAction.orbitRel G X) x).out = F x := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_out_eq (G := G) (y := x) rfl
  rw [← hF g, hg]

/-- **Slices meet each orbit at most once.** If the slice map `(g, s) ↦ g • σ s` is injective on
`G × U`, then distinct points of `U` lie in distinct orbits. -/
theorem MulAction.injOn_quotientMk_slice {S : Type*} {σ : S → X} {U : Set S}
    (hinj : Set.InjOn (fun p : G × S ↦ p.1 • σ p.2) (Set.univ ×ˢ U)) :
    Set.InjOn (fun s ↦ Quotient.mk (MulAction.orbitRel G X) (σ s)) U := by
  intro s hs s' hs' hss'
  obtain ⟨g, hg⟩ := Quotient.exact hss'
  have h1 := hinj (x₁ := (g, s')) (x₂ := (1, s)) ⟨Set.mem_univ _, hs'⟩ ⟨Set.mem_univ _, hs⟩
    (by simpa only [one_smul] using hg)
  exact (Prod.ext_iff.1 h1).2.symm

open scoped Pointwise in
/-- The orbit projection is injective on a set disjoint from each of its nontrivial translates. -/
@[to_additive AddAction.injOn_quotientMk_of_disjoint_vadd
/-- The additive orbit projection is injective on a set disjoint from each of its nontrivial
translates. -/]
theorem MulAction.injOn_quotientMk_of_disjoint_smul {U : Set X}
    (hU : ∀ g : G, g ≠ 1 → Disjoint (g • U) U) :
    Set.InjOn (Quotient.mk'' : X → _root_.MulAction.orbitRel.Quotient G X) U := by
  intro x hx y hy hxy
  obtain ⟨g, rfl⟩ :=
    _root_.MulAction.mem_orbit_iff.mp (_root_.MulAction.orbitRel_apply.mp (Quotient.exact hxy))
  have hg_one : g = 1 := by
    by_contra hg_ne
    exact Set.disjoint_left.mp (hU g hg_ne) (Set.smul_mem_smul_set hy) hx
  rw [hg_one, one_smul]

/-- **A pretransitive action has at most one orbit**: Mathlib's
`MulAction.pretransitive_iff_subsingleton_quotient` as an instance. In particular the orbit space
is finite. -/
instance MulAction.subsingleton_orbitRelQuotient [MulAction.IsPretransitive G X] :
    Subsingleton (MulAction.orbitRel.Quotient G X) :=
  (MulAction.pretransitive_iff_subsingleton_quotient G X).1 ‹_›

/-- **A pretransitive action on a nonempty type has one orbit.** This is Mathlib's
`MulAction.pretransitive_iff_unique_quotient_of_nonempty` in counting form. -/
@[simp]
theorem MulAction.card_orbitRelQuotient_eq_one [Nonempty X] [MulAction.IsPretransitive G X] :
    Nat.card (MulAction.orbitRel.Quotient G X) = 1 :=
  let _ := ((MulAction.pretransitive_iff_unique_quotient_of_nonempty G X).mp ‹_›).some
  Nat.card_unique

/-- **An action has exactly one orbit iff it is a pretransitive action on a nonempty type.** -/
theorem MulAction.card_orbitRelQuotient_eq_one_iff :
    Nat.card (MulAction.orbitRel.Quotient G X) = 1 ↔
      Nonempty X ∧ MulAction.IsPretransitive G X := by
  rw [Nat.card_eq_one_iff_unique, and_comm, nonempty_quotient_iff,
    MulAction.pretransitive_iff_subsingleton_quotient]

/-- If there are finitely many `H`-orbits, enlarging the acting subgroup from `H` to `K` can only
decrease the number of orbits. Finiteness is needed because `Nat.card` of an infinite type is
`0`. -/
theorem MulAction.card_orbitRelQuotient_anti {H K : Subgroup G} (hHK : H ≤ K)
    [Finite (MulAction.orbitRel.Quotient H X)] :
    Nat.card (MulAction.orbitRel.Quotient K X) ≤
      Nat.card (MulAction.orbitRel.Quotient H X) := by
  let f := Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (G := G) (X := X) hHK)
  exact Nat.card_le_card_of_surjective f (Setoid.map_of_le_surjective _)

variable (G X) in
/-- For a finite group `G` acting on `X`, the number of points of `X` is at most the number of
orbits times the order of `G`. If `X` is infinite, its `Nat.card` is `0`. -/
theorem MulAction.natCard_le_natCard_orbitRelQuotient_mul_natCard [Finite G] :
    Nat.card X ≤ Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G := by
  rcases finite_or_infinite X with hX | hX
  · rw [← Nat.card_prod]
    exact Nat.card_le_card_of_surjective (fun q ↦ q.2 • q.1.out) fun x ↦
      have ⟨g, hg⟩ := MulAction.exists_smul_out_eq (G := G) (y := x) rfl
      ⟨(_, g), hg⟩
  · simp

/-- The map from the bottom-subgroup quotient to the `H`-quotient is the `H`-orbit class map
under the bottom quotient equivalence. -/
@[simp]
lemma MulAction.orbitRelQuotientMapOfLE_bot_eq (H : Subgroup G) :
    Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (G := G) (X := X)
        (bot_le : (⊥ : Subgroup G) ≤ H)) =
      (fun x : X => (Quotient.mk'' x : MulAction.orbitRel.Quotient H X)) ∘
        MulAction.orbitRelQuotientBotEquiv (G := G) (X := X) := by
  ext x
  refine Quotient.inductionOn x ?_
  intro x
  rfl

/-- Equality in an `H`-orbit quotient can be checked after choosing representatives through
the bottom-subgroup quotient. -/
lemma MulAction.orbitRelQuotientMapOfLE_bot_eq_iff (H : Subgroup G)
    (x y : MulAction.orbitRel.Quotient (⊥ : Subgroup G) X) :
    Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (G := G) (X := X)
        (bot_le : (⊥ : Subgroup G) ≤ H)) x =
        Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (G := G) (X := X)
          (bot_le : (⊥ : Subgroup G) ≤ H)) y ↔
      MulAction.orbitRelQuotientBotEquiv (G := G) (X := X) x ∈
        MulAction.orbit H (MulAction.orbitRelQuotientBotEquiv (G := G) (X := X) y) := by
  simp [MulAction.orbitRelQuotientMapOfLE_bot_eq, Quotient.eq'', MulAction.orbitRel_apply]

/-- In a cancellative action, two translates `g • x` and `k • x` have the same subgroup-orbit class
exactly when `g * k⁻¹ ∈ H`, that is, when `g` and `k` lie in the same right coset `H g = H k`.
This holds for an arbitrary subgroup; the normalizer criterion
`orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem_of_mem_normalizer` specializes it to the normalizer
acting freely, and `orbitRelQuotient_smul_eq_smul_iff_normalizerQuotientMk_inv_eq` rephrases that
in `N(H) / H`. -/
lemma MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem [IsCancelSMul G X] (H : Subgroup G)
    (x : X) (g k : G) : (Quotient.mk'' (g • x) : MulAction.orbitRel.Quotient H X) =
        Quotient.mk'' (k • x) ↔
      g * k⁻¹ ∈ H := by
  constructor
  · intro h
    rw [Quotient.eq'', MulAction.orbitRel_apply] at h
    rcases h with ⟨l, hl⟩
    have hmul : ((l : G) * k) • x = g • x := by
      simpa [Subgroup.smul_def, smul_smul] using hl
    have hg : (l : G) * k = g := IsCancelSMul.right_cancel _ _ x hmul
    simp [← hg, mul_assoc]
  · intro hg
    rw [Quotient.eq'', MulAction.orbitRel_apply]
    exact ⟨⟨g * k⁻¹, hg⟩, by simp [Subgroup.smul_def, smul_smul]⟩

/-- In a cancellative action, a translate has the same subgroup-orbit quotient class as the
base point exactly when the translating group element belongs to the subgroup. -/
lemma MulAction.orbitRelQuotient_smul_eq_base_iff [IsCancelSMul G X] (H : Subgroup G) (g : G)
    (x : X) :
    (Quotient.mk'' (g • x) : MulAction.orbitRel.Quotient H X) =
        Quotient.mk'' x ↔
      g ∈ H := by
  simpa using MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem H x g 1

/-- Mathlib's subgroup-orbit quotient equivalence sends the coset of `g` back to the orbit
class of `g⁻¹ • x`. This records the representative convention once, so later lemmas can
rewrite through a named theorem rather than relying directly on definitional equality. -/
@[simp]
lemma MulAction.equivSubgroupOrbitsQuotientGroup_symm_mk
    [MulAction.IsPretransitive G X] [IsCancelSMul G X]
    (H : Subgroup G) (x : X) (g : G) : (MulAction.equivSubgroupOrbitsQuotientGroup x H).symm
        (QuotientGroup.mk (s := H) g) =
      (Quotient.mk'' (g⁻¹ • x) : MulAction.orbitRel.Quotient H X) :=
  rfl

/-- The subgroup-orbit quotient equivalence sends the orbit class of `g • x` to the coset
of `g⁻¹`. -/
@[simp]
lemma MulAction.equivSubgroupOrbitsQuotientGroup_apply_smul
    [MulAction.IsPretransitive G X] [IsCancelSMul G X] (H : Subgroup G) (x : X) (g : G) :
    MulAction.equivSubgroupOrbitsQuotientGroup x H
        (Quotient.mk'' (g • x) : MulAction.orbitRel.Quotient H X) =
      QuotientGroup.mk (s := H) g⁻¹ := by
  simpa [MulAction.equivSubgroupOrbitsQuotientGroup_symm_mk, inv_inv] using
    (MulAction.equivSubgroupOrbitsQuotientGroup x H).apply_symm_apply
    (QuotientGroup.mk (s := H) g⁻¹)

/-- The subgroup-orbit quotient equivalence is natural in subgroup inclusions. -/
@[simp]
lemma MulAction.equivSubgroupOrbitsQuotientGroup_mapOfLE
    [MulAction.IsPretransitive G X] [IsCancelSMul G X] {H K : Subgroup G} (hHK : H ≤ K) (x₀ : X)
    (x : MulAction.orbitRel.Quotient H X) :
    Subgroup.quotientMapOfLE hHK
        (MulAction.equivSubgroupOrbitsQuotientGroup x₀ H x) =
      MulAction.equivSubgroupOrbitsQuotientGroup x₀ K
        (Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (G := G) (X := X) hHK) x) := by
  refine Quotient.inductionOn x ?_
  intro x'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ x'
  rw [← hg]
  rw [MulAction.equivSubgroupOrbitsQuotientGroup_apply_smul]
  rw [TauCeti.Setoid.map_of_le_mk]
  rw [MulAction.equivSubgroupOrbitsQuotientGroup_apply_smul, Subgroup.quotientMapOfLE_apply_mk]

section Congr

variable {H Y : Type*} [Group H] [MulAction H Y]

/-- **An equivariant equivalence induces an equivalence of orbit spaces**: if `e : X ≃ Y` carries
the `G`-action to the `H`-action along a group isomorphism `φ : G ≃* H`, it maps the `G`-orbits
onto the `H`-orbits. -/
@[to_additive AddAction.orbitRelQuotientCongr
  /-- **An equivariant equivalence induces an equivalence of additive orbit spaces**: if `e : X ≃ Y`
carries the additive `G`-action to the `H`-action along an additive group isomorphism `φ : G ≃+ H`,
it maps the `G`-orbits onto the `H`-orbits. -/]
def MulAction.orbitRelQuotientCongr (φ : G ≃* H) (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) :
    MulAction.orbitRel.Quotient G X ≃ MulAction.orbitRel.Quotient H Y :=
  -- both orbit relations unfold to an existential over the acting group; reindex it along `φ`
  Quotient.congr e fun _ _ ↦ φ.toEquiv.exists_congr fun _ ↦ by simp [← he]

/-- `orbitRelQuotientCongr φ e he` sends the orbit of `x` to the orbit of `e x`. -/
@[to_additive (attr := simp) AddAction.orbitRelQuotientCongr_mk
  /-- `AddAction.orbitRelQuotientCongr φ e he` sends the orbit of `x` to the orbit of `e x`. -/]
theorem MulAction.orbitRelQuotientCongr_mk (φ : G ≃* H) (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) (x : X) :
    MulAction.orbitRelQuotientCongr φ e he (Quotient.mk'' x) = Quotient.mk'' (e x) :=
  (rfl)

/-- The inverse of `orbitRelQuotientCongr φ e he` sends the orbit of `y` to the orbit of
`e.symm y`. -/
@[to_additive (attr := simp) AddAction.orbitRelQuotientCongr_symm_mk
  /-- The inverse of `AddAction.orbitRelQuotientCongr φ e he` sends the orbit of `y` to the orbit of
`e.symm y`. -/]
theorem MulAction.orbitRelQuotientCongr_symm_mk (φ : G ≃* H) (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) (y : Y) :
    (MulAction.orbitRelQuotientCongr φ e he).symm (Quotient.mk'' y) = Quotient.mk'' (e.symm y) :=
  (rfl)

end Congr

section SMulEquiv

open scoped Pointwise

/-- **Translation identifies the orbits of conjugate subgroups.** If `K = gHg⁻¹`, translation by
`g` carries the `H`-orbits bijectively onto the `K`-orbits. The equation is taken as a hypothesis
so that `K` may be any expression for the conjugate subgroup. -/
noncomputable def MulAction.orbitRelQuotientSMulEquiv (g : G) {H K : Subgroup G}
    (hHK : ConjAct.toConjAct g • H = K) :
    MulAction.orbitRel.Quotient H X ≃ MulAction.orbitRel.Quotient K X :=
  MulAction.orbitRelQuotientCongr ((Subgroup.equivSMul (ConjAct.toConjAct g) H).trans
      (MulEquiv.subgroupCongr hHK)) (MulAction.toPerm g) fun h a ↦ by
    simp [Subgroup.smul_def, ConjAct.smul_def, mul_smul]

/-- `orbitRelQuotientSMulEquiv g hHK` is the orbit-space equivalence `orbitRelQuotientCongr`
induced by translation by `g`, along the conjugation isomorphism `H ≃* K`. -/
theorem MulAction.orbitRelQuotientSMulEquiv_eq_orbitRelQuotientCongr (g : G) {H K : Subgroup G}
    (hHK : ConjAct.toConjAct g • H = K) :
    MulAction.orbitRelQuotientSMulEquiv (X := X) g hHK =
      MulAction.orbitRelQuotientCongr ((Subgroup.equivSMul (ConjAct.toConjAct g) H).trans
        (MulEquiv.subgroupCongr hHK)) (MulAction.toPerm g) fun h a ↦ by
          simp [Subgroup.smul_def, ConjAct.smul_def, mul_smul] :=
  (rfl)

/-- `orbitRelQuotientSMulEquiv g hHK` sends the `H`-orbit of `a` to the `K`-orbit of `g • a`. -/
@[simp]
theorem MulAction.orbitRelQuotientSMulEquiv_mk (g : G) {H K : Subgroup G}
    (hHK : ConjAct.toConjAct g • H = K) (a : X) :
    MulAction.orbitRelQuotientSMulEquiv g hHK (Quotient.mk'' a) = Quotient.mk'' (g • a) :=
  MulAction.orbitRelQuotientCongr_mk _ _ _ a

/-- The inverse of `orbitRelQuotientSMulEquiv g hHK` sends the `K`-orbit of `a` to the `H`-orbit
of `g⁻¹ • a`. -/
@[simp]
theorem MulAction.orbitRelQuotientSMulEquiv_symm_mk (g : G) {H K : Subgroup G}
    (hHK : ConjAct.toConjAct g • H = K) (a : X) :
    (MulAction.orbitRelQuotientSMulEquiv g hHK).symm (Quotient.mk'' a) = Quotient.mk'' (g⁻¹ • a) :=
  MulAction.orbitRelQuotientCongr_symm_mk _ _ _ a

/-- Translation by `1` is the identity on the orbit space of a subgroup. -/
@[simp]
theorem MulAction.orbitRelQuotientSMulEquiv_one {H : Subgroup G}
    (hH : ConjAct.toConjAct (1 : G) • H = H) :
    MulAction.orbitRelQuotientSMulEquiv (X := X) 1 hH = Equiv.refl _ := by
  refine Equiv.ext fun q => ?_
  induction q using Quotient.inductionOn with
  | h a => simp only [MulAction.orbitRelQuotientSMulEquiv_mk, one_smul, Equiv.refl_apply]

/-- The inverse of translation by `g` is translation by `g⁻¹`. -/
theorem MulAction.orbitRelQuotientSMulEquiv_symm (g : G) {H K : Subgroup G}
    (hHK : ConjAct.toConjAct g • H = K) (hKH : ConjAct.toConjAct g⁻¹ • K = H) :
    (MulAction.orbitRelQuotientSMulEquiv (X := X) g hHK).symm =
      MulAction.orbitRelQuotientSMulEquiv g⁻¹ hKH := by
  refine Equiv.ext fun q => ?_
  induction q using Quotient.inductionOn with
  | h a => simp only [MulAction.orbitRelQuotientSMulEquiv_symm_mk,
      MulAction.orbitRelQuotientSMulEquiv_mk]

/-- **Composition law.** Translating by `g` and then by `k` is translating by `k * g`, as maps
between orbit spaces of the subgroups `H`, `gHg⁻¹` and `kgHg⁻¹k⁻¹`. -/
theorem MulAction.orbitRelQuotientSMulEquiv_trans (g k : G) {H K L : Subgroup G}
    (hHK : ConjAct.toConjAct g • H = K) (hKL : ConjAct.toConjAct k • K = L)
    (hHL : ConjAct.toConjAct (k * g) • H = L) :
    (MulAction.orbitRelQuotientSMulEquiv (X := X) g hHK).trans
        (MulAction.orbitRelQuotientSMulEquiv k hKL) =
      MulAction.orbitRelQuotientSMulEquiv (k * g) hHL := by
  refine Equiv.ext fun q => ?_
  induction q using Quotient.inductionOn with
  | h a => simp only [Equiv.trans_apply, MulAction.orbitRelQuotientSMulEquiv_mk, smul_smul]

/-- **Naturality in the subgroup.** For `H ≤ H'`, passing from `H`-orbits to `H'`-orbits commutes
with translation by `g` onto the orbit spaces of the conjugates `gHg⁻¹ ≤ gH'g⁻¹`. The conjugates
are written out, so that both sides are determined by `g`, `H`, `H'` and `q`. -/
@[simp]
theorem MulAction.map_of_le_orbitRelQuotientSMulEquiv (g : G) {H H' : Subgroup G} (hH : H ≤ H')
    (q : MulAction.orbitRel.Quotient H X) :
    Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (G := G) (X := X)
        (H := ConjAct.toConjAct g • H) (K := ConjAct.toConjAct g • H')
        (Subgroup.pointwise_smul_le_pointwise_smul_iff.2 hH))
        (MulAction.orbitRelQuotientSMulEquiv g (rfl : ConjAct.toConjAct g • H = _) q) =
      MulAction.orbitRelQuotientSMulEquiv g (rfl : ConjAct.toConjAct g • H' = _)
        (Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (G := G) (X := X) hH) q) := by
  induction q using Quotient.inductionOn with
  | h a =>
    simp only [MulAction.orbitRelQuotientSMulEquiv_mk, TauCeti.Setoid.map_of_le_mk]

end SMulEquiv

/-- **Containment of stabilizers in a normal subgroup is an orbit property.** The stabilizers
along an orbit are conjugate, so one of them lies in a normal subgroup `N` exactly when the other
does. -/
@[to_additive /-- **Containment of stabilizers in a normal subgroup is an orbit property.** The
stabilizers along an orbit are conjugate, so one of them lies in a normal subgroup `N` exactly when
the other does. -/]
theorem MulAction.stabilizer_smul_le_iff_of_normal {N : Subgroup G} [N.Normal] {g : G} {x : X} :
    _root_.MulAction.stabilizer G (g • x) ≤ N ↔ _root_.MulAction.stabilizer G x ≤ N := by
  conv_lhs => rw [_root_.MulAction.stabilizer_smul_eq_stabilizer_map_conj,
    ← Subgroup.Normal.map_conj_eq N g]
  exact Subgroup.map_le_map_iff_of_injective (MulAut.conj g).injective

/-- **Containment of a stabilizer in the normal core.** The stabilizer of `g • x` is the conjugate
by `g` of that of `x`, so the normal core of `H` contains the stabilizer of `x` exactly when `H`
contains the stabilizers of all points in the orbit of `x`. -/
@[to_additive AddAction.stabilizer_le_normalCore_iff
/-- **Containment of a stabilizer in the normal core.** The stabilizer of `g +ᵥ x` is the conjugate
by `g` of that of `x`, so the normal core of `H` contains the stabilizer of `x` exactly when `H`
contains the stabilizers of all points in the orbit of `x`. -/]
theorem MulAction.stabilizer_le_normalCore_iff {H : Subgroup G} {x : X} :
    _root_.MulAction.stabilizer G x ≤ H.normalCore ↔
      ∀ g : G, _root_.MulAction.stabilizer G (g • x) ≤ H :=
  ⟨fun h _ ↦ (MulAction.stabilizer_smul_le_iff_of_normal.2 h).trans H.normalCore_le,
    fun h s hs g ↦ h g <| by
      simpa [_root_.MulAction.mem_stabilizer_iff, mul_smul] using hs⟩

section Sum

variable {Y : Type*} [MulAction G Y]

/-- **The orbits of an action on a sum are those of the two summands**: `G` acts on `X ⊕ Y`
summandwise, so its orbit space is the sum of the orbit spaces of `X` and `Y`. -/
def MulAction.orbitRelQuotientSumEquiv :
    MulAction.orbitRel.Quotient G (X ⊕ Y) ≃
      MulAction.orbitRel.Quotient G X ⊕ MulAction.orbitRel.Quotient G Y where
  toFun := Quotient.lift (Sum.map Quotient.mk'' Quotient.mk'') <| by
    rintro (x | y) (x' | y') ⟨g, ⟨⟩⟩ <;> simp
  invFun := Sum.elim
    (Quotient.map' Sum.inl fun _ _ ⟨g, hg⟩ ↦ ⟨g, congrArg Sum.inl hg⟩)
    (Quotient.map' Sum.inr fun _ _ ⟨g, hg⟩ ↦ ⟨g, congrArg Sum.inr hg⟩)
  left_inv := by rintro ⟨x | y⟩ <;> rfl
  right_inv := by rintro (q | q) <;> induction q using Quotient.inductionOn <;> rfl

/-- `orbitRelQuotientSumEquiv` sends the orbit of `x : X ⊕ Y` to the orbit of its summand: the
orbit of `Sum.inl a` goes to `Sum.inl` of the orbit of `a`, and that of `Sum.inr b` to `Sum.inr`
of the orbit of `b`. -/
@[simp]
theorem MulAction.orbitRelQuotientSumEquiv_mk (x : X ⊕ Y) :
    MulAction.orbitRelQuotientSumEquiv (Quotient.mk'' x : MulAction.orbitRel.Quotient G (X ⊕ Y)) =
      x.map Quotient.mk'' Quotient.mk'' :=
  (rfl)

/-- The inverse of `orbitRelQuotientSumEquiv` sends `Sum.inl` of the orbit of `x` to the orbit of
`Sum.inl x`. -/
@[simp]
theorem MulAction.orbitRelQuotientSumEquiv_symm_inl_mk (x : X) :
    (MulAction.orbitRelQuotientSumEquiv (G := G) (Y := Y)).symm (.inl (Quotient.mk'' x)) =
      Quotient.mk'' (Sum.inl x) :=
  (rfl)

/-- The inverse of `orbitRelQuotientSumEquiv` sends `Sum.inr` of the orbit of `y` to the orbit of
`Sum.inr y`. -/
@[simp]
theorem MulAction.orbitRelQuotientSumEquiv_symm_inr_mk (y : Y) :
    (MulAction.orbitRelQuotientSumEquiv (G := G) (X := X)).symm (.inr (Quotient.mk'' y)) =
      Quotient.mk'' (Sum.inr y) :=
  (rfl)

end Sum

section Sigma

variable {ι : Type*} {Y : ι → Type*} [∀ i, MulAction G (Y i)]

/-- The stabilizer of a point in a sigma type is its stabilizer in its fibre. -/
@[simp]
theorem MulAction.stabilizer_sigma_mk (i : ι) (y : Y i) :
    MulAction.stabilizer G (Sigma.mk i y) = MulAction.stabilizer G y := by
  ext g
  simp

/-- The orbit space of a componentwise sigma action is the sigma type of the fibre orbit
spaces. No transitivity or nonemptiness hypotheses are needed. -/
def MulAction.orbitRelQuotientSigmaEquiv :
    MulAction.orbitRel.Quotient G (Σ i, Y i) ≃ Σ i, MulAction.orbitRel.Quotient G (Y i) where
  toFun := Quotient.lift (fun y ↦ Sigma.mk y.1 (Quotient.mk'' y.2)) <| by
    rintro ⟨i, y⟩ ⟨j, z⟩ ⟨g, hg⟩
    cases congrArg Sigma.fst hg
    exact congrArg (Sigma.mk i) (Quotient.sound ⟨g, by simpa using hg⟩)
  invFun q := Quotient.map' (s₁ := MulAction.orbitRel G (Y q.1))
    (s₂ := MulAction.orbitRel G (Σ i, Y i)) (Sigma.mk q.1)
    (fun _ _ ⟨g, hg⟩ ↦ ⟨g, by simp only [Sigma.smul_mk, hg]⟩) q.2
  left_inv := by rintro ⟨i, y⟩; rfl
  right_inv := by
    rintro ⟨i, q⟩
    induction q using Quotient.inductionOn
    rfl

/-- The sigma orbit equivalence sends a point to its fibre index and its fibre orbit. -/
@[simp]
theorem MulAction.orbitRelQuotientSigmaEquiv_mk (y : Σ i, Y i) :
    MulAction.orbitRelQuotientSigmaEquiv
        (Quotient.mk'' y : MulAction.orbitRel.Quotient G (Σ i, Y i)) =
      Sigma.mk y.1 (Quotient.mk'' y.2) :=
  (rfl)

/-- The inverse sends a fibre orbit to the orbit of the corresponding sigma point. -/
@[simp]
theorem MulAction.orbitRelQuotientSigmaEquiv_symm_mk (i : ι) (y : Y i) :
    (MulAction.orbitRelQuotientSigmaEquiv (G := G) (Y := Y)).symm
        ⟨i, Quotient.mk'' y⟩ = Quotient.mk'' (Sigma.mk i y) :=
  (rfl)

end Sigma

section Lift

variable {Y Z : Type*}

/-- **Descent of an invariant map to the orbit space.** A map `f : X → Y` that is invariant under
the action of `G` factors through the orbit projection `X → MulAction.orbitRel.Quotient G X`. -/
@[to_additive AddAction.orbitRelQuotientLift
  /-- **Descent of an invariant map to the orbit space.** A map invariant under an additive group
action factors through the orbit projection. -/]
def MulAction.orbitRelQuotientLift (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = f x) :
    MulAction.orbitRel.Quotient G X → Y :=
  Quotient.lift f <| by
    rintro _ x ⟨g, rfl⟩
    exact hf g x

variable {f : X → Y} {hf : ∀ (g : G) (x : X), f (g • x) = f x}

/-- The descent of `f` sends the orbit of `x` to `f x`. -/
@[to_additive (attr := simp) AddAction.orbitRelQuotientLift_mk
  /-- The descent of `f` sends the orbit of `x` to `f x`. -/]
theorem MulAction.orbitRelQuotientLift_mk (x : X) :
    MulAction.orbitRelQuotientLift f hf (Quotient.mk (MulAction.orbitRel G X) x) = f x :=
  (rfl)

/-- The descent of `f` composed with the orbit projection is `f`. -/
@[to_additive (attr := simp) AddAction.orbitRelQuotientLift_comp_mk
  /-- The descent of `f` composed with the orbit projection is `f`. -/]
theorem MulAction.orbitRelQuotientLift_comp_mk :
    MulAction.orbitRelQuotientLift f hf ∘ Quotient.mk (MulAction.orbitRel G X) = f :=
  (rfl)

/-- **Uniqueness of the descent**: a map out of the orbit space is the descent of `f` exactly when
its composite with the orbit projection is `f`. -/
@[to_additive AddAction.eq_orbitRelQuotientLift_iff
  /-- **Uniqueness of the descent**: a map out of the orbit space is the descent of `f` exactly
when its composite with the orbit projection is `f`. -/]
theorem MulAction.eq_orbitRelQuotientLift_iff {φ : MulAction.orbitRel.Quotient G X → Y} :
    φ = MulAction.orbitRelQuotientLift f hf ↔ φ ∘ Quotient.mk (MulAction.orbitRel G X) = f :=
  (Quotient.mk_surjective.injective_comp_right.eq_iff' MulAction.orbitRelQuotientLift_comp_mk).symm

/-- Postcomposing the descent of `f` with a map `h` gives the descent of `h ∘ f`. -/
@[to_additive AddAction.comp_orbitRelQuotientLift
  /-- Postcomposing the descent of `f` with a map `h` gives the descent of `h ∘ f`. -/]
theorem MulAction.comp_orbitRelQuotientLift (h : Y → Z) :
    h ∘ MulAction.orbitRelQuotientLift f hf =
      MulAction.orbitRelQuotientLift (h ∘ f) fun g x ↦ congrArg h (hf g x) :=
  MulAction.eq_orbitRelQuotientLift_iff.2 (rfl)

/-- The descent of a pair of invariant maps is the pair of their descents. -/
@[to_additive AddAction.orbitRelQuotientLift_prodMk
  /-- The descent of a pair of invariant maps is the pair of their descents. -/]
theorem MulAction.orbitRelQuotientLift_prodMk {f' : X → Z}
    (hf' : ∀ (g : G) (x : X), f' (g • x) = f' x) :
    MulAction.orbitRelQuotientLift (fun x ↦ (f x, f' x))
        (fun g x ↦ Prod.ext (hf g x) (hf' g x)) =
      fun q ↦ (MulAction.orbitRelQuotientLift f hf q, MulAction.orbitRelQuotientLift f' hf' q) :=
  funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- **Counting orbits by an invariant surjection.** If a surjection `f : X → Y` is invariant under
each element of a set `S ⊆ G`, then `Y` has at most as many points as `X` has orbits under the
subgroup generated by `S`. Finiteness of the orbit quotient is needed because `Nat.card` of an
infinite type is `0`; it holds when `X` is finite. -/
theorem MulAction.card_le_card_orbitRelQuotient_closure_of_surjective {S : Set G}
    [Finite (MulAction.orbitRel.Quotient (Subgroup.closure S) X)]
    (hS : ∀ g ∈ S, ∀ x, f (g • x) = f x) (hsurj : Function.Surjective f) :
    Nat.card Y ≤ Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure S) X) := by
  have hG : ∀ g ∈ Subgroup.closure S, ∀ x, f (g • x) = f x := fun g hg ↦ by
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact hS g hg
    | one => simp
    | mul g g' _ _ ih ih' => intro x; rw [mul_smul, ih, ih']
    | inv g _ ih => intro x; rw [← ih (g⁻¹ • x), smul_inv_smul]
  refine Nat.card_le_card_of_surjective
    (MulAction.orbitRelQuotientLift f fun g x ↦ hG g g.property x) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨Quotient.mk _ x, MulAction.orbitRelQuotientLift_mk x⟩

end Lift

section Rec

variable {V : MulAction.orbitRel.Quotient G X → Sort*}

/-- **Descent of an invariant section to the orbit space.** Let `t` assign to each `x : X` an
element of the fibre `V` over the orbit of `x`, that is, let `t` be a section of the pullback of
`V` along the orbit projection. If `t` is invariant under `G`, in the sense that `t (g • x)` and
`t x` agree as elements of the fibres over the equal orbits of `g • x` and `x` (a heterogeneous
equality), then `t` descends to a section of `V` over the orbit space. -/
def MulAction.orbitRelQuotientRec (t : ∀ x : X, V (Quotient.mk (MulAction.orbitRel G X) x))
    (ht : ∀ (g : G) (x : X), t (g • x) ≍ t x) (q : MulAction.orbitRel.Quotient G X) : V q :=
  Quotient.hrecOn q t <| by
    rintro _ x ⟨g, rfl⟩
    exact ht g x

variable {t : ∀ x : X, V (Quotient.mk (MulAction.orbitRel G X) x)}
  {ht : ∀ (g : G) (x : X), t (g • x) ≍ t x}

/-- The descent of `t` takes the value `t x` at the orbit of `x`. -/
@[simp]
theorem MulAction.orbitRelQuotientRec_mk (x : X) :
    MulAction.orbitRelQuotientRec t ht (Quotient.mk (MulAction.orbitRel G X) x) = t x :=
  (rfl)

/-- **Uniqueness of the descent of a section**: a section over the orbit space is the descent of
`t` exactly when its value at the orbit of every `x` is `t x`. -/
theorem MulAction.eq_orbitRelQuotientRec_iff {s : ∀ q : MulAction.orbitRel.Quotient G X, V q} :
    s = MulAction.orbitRelQuotientRec t ht ↔
      ∀ x, s (Quotient.mk (MulAction.orbitRel G X) x) = t x := by
  refine ⟨fun h x ↦ h ▸ MulAction.orbitRelQuotientRec_mk x, fun h ↦ funext fun q ↦ ?_⟩
  induction q using Quotient.inductionOn with
  | h x => exact h x

/-- The pullback of a section `s` over the orbit space along the orbit projection is invariant
under `G`. -/
theorem MulAction.apply_mk_smul_heq (s : ∀ q : MulAction.orbitRel.Quotient G X, V q) (g : G)
    (x : X) :
    s (Quotient.mk (MulAction.orbitRel G X) (g • x)) ≍ s (Quotient.mk (MulAction.orbitRel G X) x) :=
  congr_arg_heq s (Quotient.sound ⟨g, rfl⟩)

/-- A section over the orbit space is the descent of its pullback along the orbit projection. -/
@[simp]
theorem MulAction.orbitRelQuotientRec_apply_mk (s : ∀ q : MulAction.orbitRel.Quotient G X, V q) :
    MulAction.orbitRelQuotientRec (fun x ↦ s (Quotient.mk (MulAction.orbitRel G X) x))
      (MulAction.apply_mk_smul_heq s) = s :=
  (MulAction.eq_orbitRelQuotientRec_iff.2 fun _ ↦ rfl).symm

end Rec

end TauCeti

/-! ### The quotient group action on orbits of a normal subgroup -/

namespace MulAction.orbitRel.Quotient

variable {G P : Type*} [Group G] (H : Subgroup G) [MulAction G P] [H.Normal]

/-- The quotient group `G ⧸ H` acts on the space of `H`-orbits by translating representatives. -/
@[to_additive /-- The quotient group `G ⧸ H` acts on the space of `H`-orbits by translating
representatives. -/]
instance instSMulQuotientGroup : SMul (G ⧸ H) (orbitRel.Quotient H P) where
  smul := Quotient.map₂ (· • ·) fun _ _ hg _ _ hpq =>
    H.orbitRel_smul_smul_of_inv_mul_mem (QuotientGroup.leftRel_apply.1 hg) hpq

/-- The action of `G ⧸ H` on `H`-orbits is computed on representatives. -/
@[to_additive (attr := simp) /-- The action of `G ⧸ H` on `H`-orbits is computed on
representatives. -/]
theorem mk_smul_mk (g : G) (p : P) :
    (g : G ⧸ H) • (Quotient.mk'' p : orbitRel.Quotient H P) = Quotient.mk'' (g • p) :=
  rfl

/-- The quotient group `G ⧸ H` acts on the space of `H`-orbits. -/
@[to_additive /-- The quotient group `G ⧸ H` acts on the space of `H`-orbits. -/]
instance instMulActionQuotientGroup : MulAction (G ⧸ H) (orbitRel.Quotient H P) where
  one_smul x := by
    induction x using Quotient.inductionOn with
    | h p => rw [← QuotientGroup.mk_one, mk_smul_mk, one_smul]
  mul_smul g g' x := by
    induction g using QuotientGroup.induction_on with | H g =>
    induction g' using QuotientGroup.induction_on with | H g' =>
    induction x using Quotient.inductionOn with
    | h p => rw [← QuotientGroup.mk_mul, mk_smul_mk, mk_smul_mk, mk_smul_mk, mul_smul]

end MulAction.orbitRel.Quotient

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Orbits of a quotient group on normal-subgroup orbits.** For a normal subgroup `N` of `G`
acting on `X`, the `(G ⧸ N)`-orbits on the `N`-orbit space identify with the `G`-orbits on `X`. -/
@[to_additive
  /-- **Orbits of a quotient group on normal-subgroup orbits.** For a normal additive subgroup `N`
  of `G` acting on `X`, the `(G ⧸ N)`-orbits on the `N`-orbit space identify with the `G`-orbits on
  `X`. -/]
def orbitRelQuotientEquiv (N : Subgroup G) [N.Normal] :
    MulAction.orbitRel.Quotient (G ⧸ N) (MulAction.orbitRel.Quotient N X) ≃
      MulAction.orbitRel.Quotient G X where
  toFun := Quotient.lift
    (Quotient.lift (fun x ↦ (Quotient.mk'' x : MulAction.orbitRel.Quotient G X))
      fun _ _ ⟨n, hn⟩ ↦ Quotient.sound' ⟨(n : G), hn⟩)
    fun ω₁ ω₂ h ↦ by
      induction ω₁ using Quotient.inductionOn with | h x =>
      induction ω₂ using Quotient.inductionOn with | h y =>
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      induction g using QuotientGroup.induction_on with | H g =>
      rw [MulAction.orbitRel.Quotient.mk_smul_mk] at hg
      obtain ⟨n, hn⟩ :=
        MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact' hg))
      exact Quotient.sound' (MulAction.orbitRel_apply.mpr
        (MulAction.mem_orbit_iff.mpr ⟨(n : G)⁻¹ * g, by
          rw [mul_smul, inv_smul_eq_iff, ← Subgroup.smul_def, hn]⟩))
  invFun := Quotient.lift
    (fun x ↦ Quotient.mk'' (Quotient.mk'' x : MulAction.orbitRel.Quotient N X))
    fun _ _ h ↦ by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      exact Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
        ⟨(g : G ⧸ N), by rw [MulAction.orbitRel.Quotient.mk_smul_mk, hg]⟩))
  left_inv q := by
    induction q using Quotient.inductionOn with | h ω =>
    induction ω using Quotient.inductionOn with | h x =>
    rfl
  right_inv q := by
    induction q using Quotient.inductionOn with | h x =>
    rfl

/-- `orbitRelQuotientEquiv` sends the `(G ⧸ N)`-orbit of the `N`-orbit of `x` to the `G`-orbit of
`x`. -/
@[to_additive (attr := simp)
  /-- `orbitRelQuotientEquiv` sends the `(G ⧸ N)`-orbit of the `N`-orbit of `x` to the `G`-orbit
  of `x`. -/]
theorem orbitRelQuotientEquiv_mk (N : Subgroup G) [N.Normal] (x : X) :
    orbitRelQuotientEquiv N
        (Quotient.mk'' (Quotient.mk'' x : MulAction.orbitRel.Quotient N X)) =
      Quotient.mk'' x :=
  (rfl)

/-- The fibres of the orbit projection for a normal subgroup are the orbits of the quotient
group acting on the space of subgroup orbits. -/
theorem map_of_le_eq_map_of_le_iff_mem_orbit (N : Subgroup G) [N.Normal]
    {p q : MulAction.orbitRel.Quotient N X} :
    Setoid.map_of_le (MulAction.orbitRel_subgroup_le N) p =
        Setoid.map_of_le (MulAction.orbitRel_subgroup_le N) q ↔
      p ∈ MulAction.orbit (G ⧸ N) q := by
  have key (p : MulAction.orbitRel.Quotient N X) :
      Setoid.map_of_le (MulAction.orbitRel_subgroup_le N) p =
        N.orbitRelQuotientEquiv (Quotient.mk'' p) := by
    induction p using Quotient.inductionOn with
    | h x => exact (TauCeti.Setoid.map_of_le_mk _ x).trans (N.orbitRelQuotientEquiv_mk x).symm
  rw [key, key, EmbeddingLike.apply_eq_iff_eq, Quotient.eq'', MulAction.orbitRel_apply]

/-- The inverse of `orbitRelQuotientEquiv` sends the `G`-orbit of `x` to the `(G ⧸ N)`-orbit of
the `N`-orbit of `x`. -/
@[to_additive (attr := simp)
  /-- The inverse of `orbitRelQuotientEquiv` sends the `G`-orbit of `x` to the `(G ⧸ N)`-orbit of
  the `N`-orbit of `x`. -/]
theorem orbitRelQuotientEquiv_symm_mk (N : Subgroup G) [N.Normal] (x : X) :
    (orbitRelQuotientEquiv N).symm (Quotient.mk'' x) =
      Quotient.mk'' (Quotient.mk'' x : MulAction.orbitRel.Quotient N X) :=
  (rfl)

section Stabilizer

open MulAction

/-- **Stabilizer of an `N`-orbit in `G ⧸ N`.** An element of `G ⧸ N` stabilizes the `N`-orbit of
`x` exactly when it is the image of an element of `stabilizer G x`. -/
@[to_additive
  /-- **Stabilizer of an `N`-orbit in `G ⧸ N`.** An element of the additive quotient group `G ⧸ N`
  stabilizes the `N`-orbit of `x` exactly when it is the image of an element of
  `AddAction.stabilizer G x`. -/]
theorem stabilizer_quotientGroup_orbitRelQuotient_mk (N : Subgroup G) [N.Normal] (x : X) :
    stabilizer (G ⧸ N) (_root_.Quotient.mk'' x : orbitRel.Quotient N X) =
      (stabilizer G x).map (QuotientGroup.mk' N) := by
  ext q
  induction q using QuotientGroup.induction_on with | H g =>
  simp only [mem_stabilizer_iff, orbitRel.Quotient.mk_smul_mk, Subgroup.mem_map,
    QuotientGroup.mk'_apply]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (_root_.Quotient.exact' h))
    refine ⟨(n : G)⁻¹ * g, ?_, ?_⟩
    · rw [mul_smul, inv_smul_eq_iff, ← Subgroup.smul_def, hn]
    · rw [QuotientGroup.eq, mul_inv_rev, inv_inv]
      exact ‹N.Normal›.conj_mem' n n.property g
  · rintro ⟨s, hs, hsg⟩
    have hns : s⁻¹ * g ∈ N := QuotientGroup.eq.mp hsg
    have hgn : g * s⁻¹ ∈ N := ‹N.Normal›.mem_comm hns
    exact _root_.Quotient.sound' (orbitRel_apply.mpr (mem_orbit_iff.mpr
      ⟨⟨g * s⁻¹, hgn⟩, by rw [Subgroup.smul_def, mul_smul]; congr 1; rw [inv_smul_eq_iff, hs]⟩))

/-- **Preimage of the stabilizer of an `N`-orbit.** The elements of `G` whose coset stabilizes the
`N`-orbit of `x` form the join `N ⊔ stabilizer G x`. -/
@[to_additive
  /-- **Preimage of the stabilizer of an `N`-orbit.** The elements of `G` whose coset stabilizes
  the `N`-orbit of `x` form the join `N ⊔ AddAction.stabilizer G x`. -/]
theorem comap_stabilizer_quotientGroup_orbitRelQuotient_mk (N : Subgroup G) [N.Normal] (x : X) :
    (stabilizer (G ⧸ N) (_root_.Quotient.mk'' x : orbitRel.Quotient N X)).comap
        (QuotientGroup.mk' N) =
      N ⊔ stabilizer G x := by
  rw [stabilizer_quotientGroup_orbitRelQuotient_mk, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
    sup_comm]

/-- **Images of stabilizers under a homomorphism.** For a homomorphism `π : G →* T`, the image
`π g` lies in the image of the stabilizer of `x` exactly when `g` fixes the `ker π`-orbit of `x`,
that is, when `g • x` and `x` lie in one orbit of the kernel. -/
@[to_additive
  /-- **Images of stabilizers under a homomorphism.** For a homomorphism `π : G →+ T`, the image
  `π g` lies in the image of the stabilizer of `x` exactly when `g` fixes the `ker π`-orbit of `x`,
  that is, when `g +ᵥ x` and `x` lie in one orbit of the kernel. -/]
theorem _root_.MonoidHom.apply_mem_map_stabilizer_iff {T : Type*} [Group T] (π : G →* T) (g : G)
    (x : X) : π g ∈ (stabilizer G x).map π ↔
      Quotient.mk (orbitRel π.ker X) (g • x) = Quotient.mk _ x := by
  rw [← Subgroup.mem_comap, Subgroup.comap_map_eq, sup_comm,
    ← comap_stabilizer_quotientGroup_orbitRelQuotient_mk, Subgroup.mem_comap, mem_stabilizer_iff]
  -- The action of `G ⧸ ker π` on orbits is computed on representatives.
  exact Iff.rfl

/-- **Orbit-size factorization across a normal subgroup.** For a normal subgroup `N` of `G`, the
size of the `(G ⧸ N)`-orbit of the `N`-orbit of `x`, times the size of the `N`-orbit of `x`, equals
the size of the `G`-orbit of `x`. No finiteness hypothesis is needed. -/
@[to_additive card_orbit_quotientAddGroup_mul_card_orbit_normal
  /-- **Orbit-size factorization across a normal additive subgroup.** For a normal additive subgroup
  `N` of `G`, the size of the `(G ⧸ N)`-orbit of the `N`-orbit of `x`, times the size of the
  `N`-orbit of `x`, equals the size of the `G`-orbit of `x`. No finiteness hypothesis is needed. -/]
theorem card_orbit_quotientGroup_mul_card_orbit_normal (N : Subgroup G) [N.Normal] (x : X) :
    Nat.card (orbit (G ⧸ N) (_root_.Quotient.mk'' x : orbitRel.Quotient N X)) *
        Nat.card (orbit N x) =
      Nat.card (orbit G x) := by
  calc
    Nat.card (orbit (G ⧸ N) (_root_.Quotient.mk'' x : orbitRel.Quotient N X)) *
        Nat.card (orbit N x)
      = (stabilizer (G ⧸ N) (_root_.Quotient.mk'' x : orbitRel.Quotient N X)).index *
          (stabilizer N x).index := by
        rw [Nat.card_congr (orbitEquivQuotientStabilizer _ _),
          Nat.card_congr (orbitEquivQuotientStabilizer _ _),
          Subgroup.index_eq_card, Subgroup.index_eq_card]
    _ = (N ⊔ stabilizer G x).index * (stabilizer G x).relIndex N := by
        rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N),
          comap_stabilizer_quotientGroup_orbitRelQuotient_mk, ← stabilizer_subgroupOf,
          Subgroup.relIndex]
    _ = (stabilizer G x).relIndex (stabilizer G x ⊔ N) * (stabilizer G x ⊔ N).index := by
        rw [Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal,
          sup_comm, mul_comm]
    _ = (stabilizer G x).index := Subgroup.relIndex_mul_index le_sup_left
    _ = Nat.card (orbit G x) := by
        rw [Nat.card_congr (orbitEquivQuotientStabilizer G x), Subgroup.index_eq_card]

end Stabilizer

end Subgroup

/-! ### Commuting actions on orbit spaces -/

namespace MulAction.orbitRel.Quotient

variable {L K Z : Type*} [Group K] [MulAction K Z]

/-- An action on `Z` commuting with the action of `K` acts on the space of `K`-orbits, by
translating representatives. -/
@[to_additive /-- An additive action on `Z` commuting with the additive action of `K` acts on the
space of `K`-orbits, by translating representatives. -/]
instance instSMulOfSMulCommClass [SMul L Z] [SMulCommClass L K Z] :
    SMul L (orbitRel.Quotient K Z) where
  smul l := Quotient.map (l • ·) fun _ z' hz ↦ by
    obtain ⟨k, rfl⟩ := MulAction.orbitRel_apply.1 hz
    exact MulAction.orbitRel_apply.2 ⟨k, (smul_comm l k z').symm⟩

/-- The action of a commuting action on `K`-orbits is computed on representatives. -/
@[to_additive (attr := simp) /-- The action of a commuting additive action on `K`-orbits is
computed on representatives. -/]
theorem smul_mk [SMul L Z] [SMulCommClass L K Z] (l : L) (z : Z) :
    l • Quotient.mk (orbitRel K Z) z = Quotient.mk (orbitRel K Z) (l • z) :=
  rfl

/-- The orbit projection intertwines a commuting action with its action on `K`-orbits. -/
@[to_additive /-- The orbit projection intertwines a commuting additive action with its action on
`K`-orbits. -/]
theorem smul_comp_mk [SMul L Z] [SMulCommClass L K Z] (l : L) :
    (fun q : orbitRel.Quotient K Z ↦ l • q) ∘ Quotient.mk (orbitRel K Z) =
      Quotient.mk (orbitRel K Z) ∘ fun z : Z ↦ l • z :=
  rfl

/-- The orbit projection intertwines a commuting action, viewed as a map on pairs, with its
action on `K`-orbits. -/
@[to_additive vadd_comp_prodMap_mk /-- The orbit projection intertwines a commuting additive
action, viewed as a map on pairs, with its action on `K`-orbits. -/]
theorem smul_comp_prodMap_mk [SMul L Z] [SMulCommClass L K Z] :
    (fun p : L × orbitRel.Quotient K Z ↦ p.1 • p.2) ∘ Prod.map id (Quotient.mk (orbitRel K Z)) =
      Quotient.mk (orbitRel K Z) ∘ fun p : L × Z ↦ p.1 • p.2 :=
  rfl

/-- A monoid action on `Z` commuting with the action of `K` descends to a monoid action on the
space of `K`-orbits. -/
@[to_additive /-- An additive monoid action on `Z` commuting with the additive action of `K`
descends to an additive monoid action on the space of `K`-orbits. -/]
instance instMulActionOfSMulCommClass [Monoid L] [MulAction L Z] [SMulCommClass L K Z] :
    MulAction L (orbitRel.Quotient K Z) where
  one_smul q := by
    induction q using Quotient.inductionOn with
    | h z => rw [smul_mk, one_smul]
  mul_smul l l' q := by
    induction q using Quotient.inductionOn with
    | h z => rw [smul_mk, smul_mk, smul_mk, mul_smul]

end MulAction.orbitRel.Quotient

namespace TauCeti

section SMulEquivComm

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Translation between conjugate orbit spaces is equivariant.** If `L` acts on `X` and the
action commutes with that of `G`, then each `l : L` commutes with `orbitRelQuotientSMulEquiv g hHK`,
where `l` acts on each orbit space by translating representatives. -/
@[simp]
theorem MulAction.orbitRelQuotientSMulEquiv_smul {L : Type*} [SMul L X] [SMulCommClass L G X]
    (g : G) {H K : Subgroup G} (hHK : ConjAct.toConjAct g • H = K) (l : L)
    (q : MulAction.orbitRel.Quotient H X) :
    MulAction.orbitRelQuotientSMulEquiv g hHK (l • q) =
      l • MulAction.orbitRelQuotientSMulEquiv g hHK q := by
  induction q using Quotient.inductionOn with
  | h a =>
    simp only [MulAction.orbitRel.Quotient.smul_mk, MulAction.orbitRelQuotientSMulEquiv_mk,
      (smul_comm l g a).symm]

end SMulEquivComm

/-- If an action of `L` commutes with that of `G`, then the function on the orbit space attached to
the translate of a `G`-invariant function by `l` is the translate by `l` of the function attached to
it. -/
@[to_additive AddAction.apply_vadd_out_of_vadd_invariant /-- If an additive action of `L` commutes
with that of `G`, then the function on the orbit space attached to the translate of a `G`-invariant
function by `l` is the translate by `l` of the function attached to it. -/]
theorem MulAction.apply_smul_out_of_smul_invariant {G X L β : Type*} [Group G] [MulAction G X]
    [SMul L X] [SMulCommClass L G X] {F : X → β} (hF : ∀ (g : G) (x : X), F (g • x) = F x) (l : L)
    (q : MulAction.orbitRel.Quotient G X) : F (l • q.out) = F (l • q).out := by
  rw [← MulAction.apply_out_mk_of_smul_invariant hF, ← MulAction.orbitRel.Quotient.smul_mk,
    Quotient.out_eq]

/-! ### Orbit spaces of `Multiplicative` and `Additive` actions -/

/-- Canonical equivalence identifying the orbit space of an additive action of `G` on `X` with the
orbit space of the corresponding multiplicative action of `Multiplicative G` on `X`. -/
def AddAction.orbitRelQuotientEquivMultiplicative {G X : Type*} [AddGroup G] [AddAction G X] :
    _root_.AddAction.orbitRel.Quotient G X ≃ MulAction.orbitRel.Quotient (Multiplicative G) X :=
  Quotient.congrRight fun _ _ ↦ by simp [_root_.AddAction.orbitRel_apply, MulAction.orbitRel_apply]

/-- `AddAction.orbitRelQuotientEquivMultiplicative` preserves orbit representatives. -/
@[simp]
theorem AddAction.orbitRelQuotientEquivMultiplicative_mk {G X : Type*} [AddGroup G]
    [AddAction G X] (x : X) :
    AddAction.orbitRelQuotientEquivMultiplicative
      (Quotient.mk (_root_.AddAction.orbitRel G X) x) =
      Quotient.mk (MulAction.orbitRel (Multiplicative G) X) x :=
  (rfl)

/-- The inverse of `AddAction.orbitRelQuotientEquivMultiplicative` preserves orbit
representatives. -/
@[simp]
theorem AddAction.orbitRelQuotientEquivMultiplicative_symm_mk {G X : Type*} [AddGroup G]
    [AddAction G X] (x : X) :
    (AddAction.orbitRelQuotientEquivMultiplicative (G := G) (X := X)).symm
      (Quotient.mk (MulAction.orbitRel (Multiplicative G) X) x) =
      Quotient.mk (_root_.AddAction.orbitRel G X) x :=
  (rfl)

/-- Canonical equivalence identifying the orbit space of a multiplicative action of `G` on `X` with
the orbit space of the corresponding additive action of `Additive G` on `X`. -/
def MulAction.orbitRelQuotientEquivAdditive {G X : Type*} [Group G] [MulAction G X] :
    MulAction.orbitRel.Quotient G X ≃ _root_.AddAction.orbitRel.Quotient (Additive G) X :=
  Quotient.congrRight fun _ _ ↦ by simp [MulAction.orbitRel_apply, _root_.AddAction.orbitRel_apply]

/-- `MulAction.orbitRelQuotientEquivAdditive` preserves orbit representatives. -/
@[simp]
theorem MulAction.orbitRelQuotientEquivAdditive_mk {G X : Type*} [Group G] [MulAction G X]
    (x : X) :
    MulAction.orbitRelQuotientEquivAdditive (Quotient.mk (MulAction.orbitRel G X) x) =
      Quotient.mk (_root_.AddAction.orbitRel (Additive G) X) x :=
  (rfl)

/-- The inverse of `MulAction.orbitRelQuotientEquivAdditive` preserves orbit representatives. -/
@[simp]
theorem MulAction.orbitRelQuotientEquivAdditive_symm_mk {G X : Type*} [Group G] [MulAction G X]
    (x : X) :
    (MulAction.orbitRelQuotientEquivAdditive (G := G) (X := X)).symm
      (Quotient.mk (_root_.AddAction.orbitRel (Additive G) X) x) =
      Quotient.mk (MulAction.orbitRel G X) x :=
  (rfl)

end TauCeti
