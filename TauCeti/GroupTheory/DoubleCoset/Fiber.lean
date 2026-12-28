/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Orbits

/-!
# Fibres of maps between orbit spaces

For any subgroup `K` of `H`, `Subgroup.exists_orbit_eq_iUnion_orbit_map` writes each
`H`-orbit as a union of orbits under `K.map H.subtype`. It selects one point of the
original orbit for each coset in `H ⧸ K`.

If `H` has finite index in `K`, every fibre of the map from `H`-orbits to `K`-orbits
is finite. The cosets of `H` in `K` cover each fibre by translating a representative of
the larger orbit. This applies even when the ambient action has nontrivial stabilizers.
So there are finitely many `H`-orbits when there are finitely many `K`-orbits, and the number
of `H`-orbits is at most the number of `K`-orbits times the relative index.

When the stabilizer of the representative acts trivially on the coset space, distinct
cosets give distinct `H`-orbits. The resulting equivalence counts the fibre by the
subgroup index, with no finite-index assumption. For an infinite index, both `Nat.card`
and the index are zero. In particular, a `K`-orbit such that `H` contains the stabilizers in
`K` of its points consists of exactly `[K : H]` orbits of `H`
(`TauCeti.natCard_preimage_map_of_le_orbitRel_of_stabilizer_le`); this holds for an action with
trivial stabilizers (`TauCeti.natCard_preimage_map_of_le_orbitRel`). When
the stabilizers act trivially at every point, the number of `H`-orbits is the number of
`K`-orbits times the relative index (`TauCeti.natCard_orbitRelQuotient_eq_relIndex_mul`).

In general, the stabilizer of the representative acts on the coset space, and its orbit
space is exactly the fibre of the map between orbit spaces. Thus two cosets give the same
point of the fibre precisely when they lie in the same stabilizer orbit. In geometric
applications satisfying the relevant hypotheses, these identifications can describe
ramification. Summing over the `K`-orbits counts the `H`-orbits
(`TauCeti.natCard_orbitRelQuotient_eq_finsum`).
-/

public noncomputable section

open MulAction

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X]

/-- A coset determines a point in the fibre over the orbit of `x`. -/
noncomputable def cosetToOrbitRelMapFiber {H K : Subgroup G} (h : H ≤ K) (x : X) :
    K ⧸ H.subgroupOf K →
      {q : orbitRel.Quotient H X //
        Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h) q =
          Quotient.mk'' x} :=
  fun c => ⟨orbitOfCosetTranslate (𝒢 := H) (ℋ := K) x c, by
    induction c using QuotientGroup.induction_on with
    | H k =>
      simp only [orbitOfCosetTranslate_mk, TauCeti.Setoid.map_of_le_mk]
      exact Quotient.sound (orbitRel_apply.mpr (mem_orbit _ k⁻¹))⟩

/-- The coset-to-fibre map sends a coset to the orbit of its inverse translate. -/
@[simp]
theorem cosetToOrbitRelMapFiber_apply {H K : Subgroup G} (h : H ≤ K) (x : X)
    (q : K ⧸ H.subgroupOf K) :
    (cosetToOrbitRelMapFiber h x q).val = orbitOfCosetTranslate x q :=
  (rfl)

/-- Every orbit in the fibre is represented by a coset. -/
theorem cosetToOrbitRelMapFiber_surjective {H K : Subgroup G} (h : H ≤ K) (x : X) :
    Function.Surjective (cosetToOrbitRelMapFiber h x) := by
  intro q
  let y : X := q.val.out
  have hy : (Quotient.mk'' y : orbitRel.Quotient K X) = Quotient.mk'' x := by
    calc
      _ = Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h)
          (Quotient.mk'' y : orbitRel.Quotient H X) :=
        (TauCeti.Setoid.map_of_le_mk _ y).symm
      _ = Quotient.mk'' x :=
        (congrArg (Setoid.map_of_le
          (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h))
          (Quotient.out_eq q.val)).trans q.property
  rw [Quotient.eq'', orbitRel_apply, mem_orbit_iff] at hy
  obtain ⟨k, hk⟩ := hy
  refine ⟨((k⁻¹ : K) : K ⧸ H.subgroupOf K), Subtype.ext ?_⟩
  simp only [cosetToOrbitRelMapFiber_apply, orbitOfCosetTranslate_mk]
  have heq := congrArg (fun z : X =>
    (Quotient.mk'' z : orbitRel.Quotient H X)) hk
  have heq' : (Quotient.mk'' ((k : G) • x) : orbitRel.Quotient H X) =
      Quotient.mk'' y := by simpa [Subgroup.smul_def] using heq
  simpa only [Subgroup.coe_inv, inv_inv] using heq'.trans (Quotient.out_eq q.val)

/-- The fibre over the orbit of `x` of the map from `H`-orbits to `K`-orbits is the set of
`H`-orbits of the translates `k⁻¹ • x`, `k ∈ K`, indexed by the cosets of `H` in `K`. -/
theorem preimage_map_of_le_mk_eq_range_orbitOfCosetTranslate {H K : Subgroup G} (h : H ≤ K)
    (x : X) :
    Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h) ⁻¹'
        {Quotient.mk'' x} =
      Set.range (orbitOfCosetTranslate (𝒢 := H) (ℋ := K) x) := by
  ext q
  refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := cosetToOrbitRelMapFiber_surjective h x ⟨q, hq⟩
    exact ⟨c, (cosetToOrbitRelMapFiber_apply h x c).symm.trans (congrArg Subtype.val hc)⟩
  · rintro ⟨c, rfl⟩
    have := (cosetToOrbitRelMapFiber h x c).property
    rwa [cosetToOrbitRelMapFiber_apply] at this

/-- A point belongs to the larger orbit if and only if its smaller orbit
is the orbit of a coset translate. -/
theorem mem_orbit_iff_exists_orbitOfCosetTranslate_eq {H K : Subgroup G} (h : H ≤ K)
    (x z : X) : z ∈ orbit K x ↔
      ∃ c : K ⧸ H.subgroupOf K, orbitOfCosetTranslate x c = Quotient.mk'' z := by
  simpa only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, TauCeti.Setoid.map_of_le_mk,
    Quotient.eq'', orbitRel_apply] using
    Set.ext_iff.mp (preimage_map_of_le_mk_eq_range_orbitOfCosetTranslate h x)
      (Quotient.mk'' z : orbitRel.Quotient H X)

/-- Every fibre of the orbit map for a finite-index subgroup inclusion is finite. -/
theorem finite_fiber_orbitRel_map_of_isFiniteRelIndex {H K : Subgroup G}
    (h : H ≤ K) [H.IsFiniteRelIndex K] (p : orbitRel.Quotient K X) :
    Finite {q : orbitRel.Quotient H X //
      Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h) q = p} := by
  induction p using Quotient.inductionOn with
  | h x =>
    have : (H.subgroupOf K).FiniteIndex := inferInstance
    have : Finite (K ⧸ H.subgroupOf K) := inferInstance
    exact Finite.of_surjective (cosetToOrbitRelMapFiber h x)
      (cosetToOrbitRelMapFiber_surjective h x)

/-- A finite-index subgroup of a subgroup with finitely many orbits has finitely many orbits:
the fibres of the map between the orbit spaces are finite. -/
theorem finite_orbitRelQuotient_of_le {H K : Subgroup G} (h : H ≤ K) [H.IsFiniteRelIndex K]
    [Finite (orbitRel.Quotient K X)] : Finite (orbitRel.Quotient H X) :=
  have := finite_fiber_orbitRel_map_of_isFiniteRelIndex (X := X) h
  Finite.of_equiv _ (Equiv.sigmaFiberEquiv
    (Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h)))

/-- `J` has finitely many orbits when it has finite relative index in `K` and `K` has finitely
many orbits. The inclusion `J ≤ K` is not needed. -/
theorem finite_orbitRelQuotient_of_isFiniteRelIndex (J K : Subgroup G) [J.IsFiniteRelIndex K]
    [Finite (orbitRel.Quotient K X)] : Finite (orbitRel.Quotient J X) := by
  have : (J ⊓ K).IsFiniteRelIndex K :=
    ⟨by rw [Subgroup.inf_relIndex_right]; exact Subgroup.relIndex_ne_zero⟩
  have : Finite (orbitRel.Quotient (J ⊓ K : Subgroup G) X) :=
    finite_orbitRelQuotient_of_le (X := X) (inf_le_right : J ⊓ K ≤ K)
  exact .of_surjective _ (Setoid.map_of_le_surjective
    (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) (inf_le_left : J ⊓ K ≤ J)))

/-- Restricting the action from `K` to `J` increases the orbit count by at most a factor
of `[K : J]`. The inequality uses the convention `Nat.card = 0` for infinite types. -/
theorem natCard_orbitRelQuotient_le_mul_relIndex {J K : Subgroup G} (hJK : J ≤ K)
    [J.IsFiniteRelIndex K] :
    Nat.card (orbitRel.Quotient J X) ≤ Nat.card (orbitRel.Quotient K X) * J.relIndex K := by
  classical
  let f : orbitRel.Quotient J X → orbitRel.Quotient K X :=
    Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le hJK)
  have hsurj : Function.Surjective f := Setoid.map_of_le_surjective _
  by_cases hfin : Finite (orbitRel.Quotient K X)
  · have : (J.subgroupOf K).FiniteIndex := inferInstance
    have hfiber (q : orbitRel.Quotient K X) :
        ∃ g : (K ⧸ J.subgroupOf K) → {p // f p = q}, Function.Surjective g := by
      induction q using Quotient.inductionOn with
      | h x => exact ⟨cosetToOrbitRelMapFiber hJK x, cosetToOrbitRelMapFiber_surjective hJK x⟩
    choose g hg using hfiber
    let e := Equiv.sigmaFiberEquiv f
    have h : Function.Surjective (fun p : orbitRel.Quotient K X × (K ⧸ J.subgroupOf K) ↦
        e ⟨p.1, g p.1 p.2⟩) := by
      intro q
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective q
      obtain ⟨c, rfl⟩ := hg a b
      exact ⟨(a, c), rfl⟩
    simpa only [Nat.card_prod, ← Subgroup.index_eq_card, Subgroup.relIndex] using
      Nat.card_le_card_of_surjective _ h
  · have hfin' : ¬ Finite (orbitRel.Quotient J X) := fun h ↦ hfin (Finite.of_surjective f hsurj)
    have := not_finite_iff_infinite.mp hfin'
    simp [Nat.card_eq_zero_of_infinite]

/-- The orbit count of `J` is at most the orbit count of `K` times the relative index of `J` in `K`,
when `J` has finite relative index in `K` and `K` has finitely many orbits. The inclusion `J ≤ K`
is not needed. -/
theorem natCard_orbitRelQuotient_le_mul_relIndex_of_finite (J K : Subgroup G)
    [J.IsFiniteRelIndex K] [Finite (orbitRel.Quotient K X)] :
    Nat.card (orbitRel.Quotient J X) ≤ Nat.card (orbitRel.Quotient K X) * J.relIndex K := by
  have : (J ⊓ K).IsFiniteRelIndex K :=
    ⟨by rw [Subgroup.inf_relIndex_right]; exact Subgroup.relIndex_ne_zero⟩
  have := finite_orbitRelQuotient_of_isFiniteRelIndex (X := X) (J ⊓ K) K
  refine (Nat.card_le_card_of_surjective _ (Setoid.map_of_le_surjective
    (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X)
      (inf_le_left : J ⊓ K ≤ J)))).trans ?_
  rw [← Subgroup.inf_relIndex_right J K]
  exact natCard_orbitRelQuotient_le_mul_relIndex inf_le_right

/-- The fibre over the orbit of `x` is the orbit space for the action of the stabilizer of
`x` on the cosets of the smaller subgroup.

The stabilizer acts by left translation. Two cosets determine the same smaller-subgroup
orbit precisely when they lie in the same stabilizer orbit. -/
noncomputable def stabilizerOrbitRelQuotientEquivOrbitRelMapFiber {H K : Subgroup G}
    (h : H ≤ K) (x : X) :
    orbitRel.Quotient (stabilizer K x) (K ⧸ H.subgroupOf K) ≃
      {q : orbitRel.Quotient H X //
        Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h) q =
          Quotient.mk'' x} := by
  refine (Quotient.congrRight fun a b ↦ ?_).trans
    (Setoid.quotientKerEquivOfSurjective (cosetToOrbitRelMapFiber h x)
      (cosetToOrbitRelMapFiber_surjective h x))
  rw [Setoid.ker_def, ← Subtype.val_inj, cosetToOrbitRelMapFiber_apply,
    cosetToOrbitRelMapFiber_apply, orbitRel_apply, orbitOfCosetTranslate_eq_iff h x]

/-- The stabilizer-orbit equivalence sends the orbit of a coset to the smaller-subgroup
orbit of the corresponding inverse translate. -/
@[simp]
theorem stabilizerOrbitRelQuotientEquivOrbitRelMapFiber_mk {H K : Subgroup G}
    (h : H ≤ K) (x : X) (q : K ⧸ H.subgroupOf K) :
    (stabilizerOrbitRelQuotientEquivOrbitRelMapFiber h x (Quotient.mk'' q)).val =
      orbitOfCosetTranslate x q := by
  rw [stabilizerOrbitRelQuotientEquivOrbitRelMapFiber, Equiv.trans_apply,
    Setoid.quotientKerEquivOfSurjective, Setoid.quotientKerEquivOfRightInverse_apply]
  -- `Quotient.congrRight` only changes the relation, not the class, so `Setoid.kerLift` still
  -- evaluates at `q`; Mathlib has no evaluation lemma for `Quotient.congrRight`, and
  -- `Quot.congr_mk` does not match the `Quotient.mk''` spelling, so this step is definitional.
  exact (congrArg Subtype.val (Setoid.kerLift_mk (cosetToOrbitRelMapFiber h x) q)).trans
    (cosetToOrbitRelMapFiber_apply h x q)

/-- The cardinality of an orbit-map fibre is the number of stabilizer-orbits on the
subgroup coset space. Several cosets can lie in one stabilizer orbit and hence determine
the same point of the fibre. In geometric applications satisfying the relevant hypotheses,
these identifications can describe ramification. -/
theorem card_fiber_orbitRel_map_eq_card_stabilizerOrbitRelQuotient {H K : Subgroup G}
    (h : H ≤ K) (x : X) :
    Nat.card {q : orbitRel.Quotient H X //
      Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h) q =
        Quotient.mk'' x} =
      Nat.card (orbitRel.Quotient (stabilizer K x) (K ⧸ H.subgroupOf K)) :=
  Nat.card_congr (stabilizerOrbitRelQuotientEquivOrbitRelMapFiber h x).symm

/-- If the stabilizer acts trivially on the coset space, the fibre of an orbit map is
indexed exactly by the cosets of the smaller subgroup in the larger one. -/
noncomputable def cosetsEquivOrbitRelMapFiber {H K : Subgroup G} (h : H ≤ K)
    (x : X) (hx : stabilizer K x ≤ (H.subgroupOf K).normalCore) :
    (K ⧸ H.subgroupOf K) ≃
      {q : orbitRel.Quotient H X //
        Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h) q =
          Quotient.mk'' x} := by
  refine Equiv.ofBijective (cosetToOrbitRelMapFiber h x) ⟨?_,
    cosetToOrbitRelMapFiber_surjective h x⟩
  · intro a b hab
    have heq : orbitOfCosetTranslate (𝒢 := H) (ℋ := K) x a =
        orbitOfCosetTranslate (𝒢 := H) (ℋ := K) x b := congrArg Subtype.val hab
    obtain ⟨s, hs⟩ := (orbitOfCosetTranslate_eq_iff h x a b).mp heq
    have hsfix : (s : K) • b = b := by
      have hker : (s : K) ∈ (MulAction.toPermHom K (K ⧸ H.subgroupOf K)).ker := by
        rw [← Subgroup.normalCore_eq_ker]
        exact hx s.property
      rw [MonoidHom.mem_ker, MulAction.toPermHom_apply] at hker
      exact congrArg (fun e : Equiv.Perm (K ⧸ H.subgroupOf K) => e b) hker
    exact hs.symm.trans hsfix

/-- A coset maps to the smaller-subgroup orbit of the inverse translate. -/
@[simp]
theorem cosetsEquivOrbitRelMapFiber_apply {H K : Subgroup G} (h : H ≤ K)
    (x : X) (hx : stabilizer K x ≤ (H.subgroupOf K).normalCore)
    (q : K ⧸ H.subgroupOf K) :
    (cosetsEquivOrbitRelMapFiber h x hx q).val = orbitOfCosetTranslate x q :=
  (rfl)

/-- The fibre cardinality equals the subgroup index when the stabilizer acts trivially
on the coset space. -/
theorem card_fiber_orbitRel_map_of_stabilizer_le_normalCore {H K : Subgroup G} (h : H ≤ K)
    (x : X) (hx : stabilizer K x ≤ (H.subgroupOf K).normalCore) :
    Nat.card {q : orbitRel.Quotient H X //
      Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h) q =
        Quotient.mk'' x} = (H.subgroupOf K).index := by
  rw [← Nat.card_congr (cosetsEquivOrbitRelMapFiber h x hx)]
  exact (H.subgroupOf K).index_eq_card.symm

/-- **A `K`-orbit consists of `[K : H]` orbits of `H` when `H` contains the stabilizers.** For
`H ≤ K`, if `H` contains the stabilizers in `K` of the points of a `K`-orbit `ω`, then the fibre
over `ω` of the map from `H`-orbits to `K`-orbits has `[K : H]` elements. Both sides are `0` when
the index is infinite. -/
theorem natCard_preimage_map_of_le_orbitRel_of_stabilizer_le {H K : Subgroup G} (h : H ≤ K)
    (ω : orbitRel.Quotient K X) (hstab : ∀ x ∈ ω.orbit, stabilizer K x ≤ H.subgroupOf K) :
    Nat.card (Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h) ⁻¹'
      {ω}) = H.relIndex K := by
  induction ω using Quotient.inductionOn with
  | h x =>
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
      Set.mem_preimage.trans Set.mem_singleton_iff)).trans
        (card_fiber_orbitRel_map_of_stabilizer_le_normalCore h x
          (TauCeti.MulAction.stabilizer_le_normalCore_iff.2 fun k ↦
            hstab (k • x) (by simp)))

/-- **Each `K`-orbit consists of `[K : H]` orbits of `H`.** For `H ≤ K` and an action whose
stabilizers in `K` are trivial, the fibres of the map from `H`-orbits to `K`-orbits have `[K : H]`
elements. -/
theorem natCard_preimage_map_of_le_orbitRel {H K : Subgroup G} [IsCancelSMul K X] (h : H ≤ K)
    (ω : orbitRel.Quotient K X) :
    Nat.card (Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h) ⁻¹'
      {ω}) = H.relIndex K :=
  natCard_preimage_map_of_le_orbitRel_of_stabilizer_le h ω
    fun x _ ↦ (IsCancelSMul.stabilizer_eq_bot x).trans_le bot_le

/-- **Counting orbits through the fibres.** If `H ≤ K` has finite index, then for any
representatives `c q` of the `K`-orbits `q`, the number of `H`-orbits is the sum over `q` of the
number of orbits of the stabilizer of `c q` in `K` on `K ⧸ H`. With the convention
`Nat.card = 0` for infinite types, both sides vanish when there are infinitely many `K`-orbits. -/
theorem natCard_orbitRelQuotient_eq_finsum {H K : Subgroup G} (h : H ≤ K) [H.IsFiniteRelIndex K]
    (c : orbitRel.Quotient K X → X) (hc : ∀ q, Quotient.mk'' (c q) = q) :
    Nat.card (orbitRel.Quotient H X) =
      ∑ᶠ q, Nat.card (orbitRel.Quotient (stabilizer K (c q)) (K ⧸ H.subgroupOf K)) := by
  let f := Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h)
  by_cases hfin : Finite (orbitRel.Quotient K X)
  · have := Fintype.ofFinite (orbitRel.Quotient K X)
    have := finite_fiber_orbitRel_map_of_isFiniteRelIndex (X := X) h
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    conv_lhs => rw [← hc q]
    exact card_fiber_orbitRel_map_eq_card_stabilizerOrbitRelQuotient h (c q)
  · -- Both sides vanish: there are infinitely many `H`-orbits, and every summand is positive.
    have : Infinite (orbitRel.Quotient K X) := not_finite_iff_infinite.mp hfin
    have : Infinite (orbitRel.Quotient H X) := .of_surjective f (Setoid.map_of_le_surjective _)
    rw [Nat.card_eq_zero_of_infinite, finsum_of_infinite_support]
    exact Set.infinite_univ.mono fun q _ ↦ Nat.card_pos.ne'

/-- **Counting orbits when the stabilizers act trivially.** If every stabilizer in `K` lies in
the normal core of `H` in `K`, the number of `H`-orbits is `[K : H]` times the number of
`K`-orbits. No finiteness is assumed: with the convention `Nat.card = 0` for infinite types, both
sides vanish when either factor on the right is infinite. -/
theorem natCard_orbitRelQuotient_eq_relIndex_mul {H K : Subgroup G} (h : H ≤ K)
    (hx : ∀ x : X, stabilizer K x ≤ (H.subgroupOf K).normalCore) :
    Nat.card (orbitRel.Quotient H X) = H.relIndex K * Nat.card (orbitRel.Quotient K X) := by
  let f := Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := X) h)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), ← Nat.card_congr (Equiv.sigmaCongrRight
      fun q ↦ (cosetsEquivOrbitRelMapFiber h q.out (hx _)).trans
        (Equiv.subtypeEquivRight fun p ↦ by rw [Quotient.out_eq'])),
    Nat.card_congr (Equiv.sigmaEquivProd _ _), Nat.card_prod, Subgroup.relIndex,
    Subgroup.index_eq_card, mul_comm]

end TauCeti

open Set in
/-- For a subgroup `K` of `H`, an `H`-orbit is the union of the smaller orbits
based at points of that orbit, indexed by the cosets of `K` in `H`. -/
theorem Subgroup.exists_orbit_eq_iUnion_orbit_map {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (K : Subgroup H) (y : X) :
    ∃ x : H ⧸ K → X, (∀ c, x c ∈ orbit H y) ∧
      orbit H y = ⋃ c, orbit (K.map H.subtype) (x c) := by
  let L := K.map H.subtype
  have h : L ≤ H := Subgroup.map_subtype_le K
  have he : L.subgroupOf H = K := Subgroup.comap_map_eq_self_of_injective H.subtype_injective K
  suffices ∃ x : H ⧸ L.subgroupOf H → X, (∀ c, x c ∈ orbit H y) ∧
      orbit H y = ⋃ c, orbit L (x c) by
    rw [he] at this
    exact this
  let F : H ⧸ L.subgroupOf H → orbitRel.Quotient L X := TauCeti.orbitOfCosetTranslate y
  have hf := TauCeti.mem_orbit_iff_exists_orbitOfCosetTranslate_eq h y
  refine ⟨fun c ↦ (F c).out, fun c ↦ (hf _).mpr ⟨c, (Quotient.out_eq (F c)).symm⟩, ?_⟩
  ext z
  rw [hf, mem_iUnion]
  refine exists_congr fun c ↦ ?_
  rw [← orbitRel.Quotient.orbit_eq_orbit_out (F c) Quotient.out_eq']
  exact eq_comm.trans orbitRel.Quotient.mem_orbit.symm
