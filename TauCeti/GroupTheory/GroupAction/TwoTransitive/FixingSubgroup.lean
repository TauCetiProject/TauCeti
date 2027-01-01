/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.GroupTheory.GroupAction.Blocks
import TauCeti.GroupTheory.GroupAction.FixingSubgroup
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Regular.MultipleTransitivity
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Normal subgroups and stabilizers of several points

Let `G` act on `Ω`, let `T` be a normal subgroup of `G`, and let `s` be a finite set of `k`
points. Write `T_s` for `fixingSubgroup T s` and `G_s` for `fixingSubgroup G s`. When `G` is
multiply transitive, `G_s` is transitive or 2-transitive on the points outside `s`, and it
normalizes `T_s`. This gives three obstructions to multiple transitivity of a group that
normalizes `T`:

* if `G` is `(k + 1)`-transitive, then the orbits of `T_s` on the points outside `s` all have the
  same cardinality;
* if `Ω` is finite and `G` is faithful and `(k + 2)`-transitive, then a subgroup `Q` of `G_s`
  that is normalized by `G_s` and regular on the points outside `s` is elementary abelian;
* if `G` is `(k + 2)`-transitive and `T_s` moves some point, then `T_s` is transitive on the
  points outside `s`.

The points outside `s` are the carrier of Mathlib's `SubMulAction.ofFixingSubgroup`, and the
transitivity of `G_s` on them is `SubMulAction.ofFixingSubgroup.isMultiplyPretransitive`. Inside
`G_s` the group `T_s` is `T.subgroupOf (fixingSubgroup G s)`, which is normal there: the two have
the same orbits (`Subgroup.orbit_fixingSubgroup_eq_orbit_subgroupOf`).

## Main statements

* `Subgroup.orbit_fixingSubgroup_eq_orbit_subgroupOf`: the orbits of `T_s` are the orbits of `T`
  as a subgroup of `G_s`.
* `Subgroup.ncard_orbit_fixingSubgroup_eq`: in a `(k + 1)`-transitive group, the orbits of `T_s`
  outside `s` have equal cardinalities.
* `Subgroup.exists_prime_pow_eq_one_of_regular_of_le_normalizer`: in a faithful
  `(k + 2)`-transitive group of finite degree, a subgroup of `G_s` that is normalized by `G_s` and
  regular outside `s` is elementary abelian.
* `Subgroup.exists_prime_pow_eq_one_of_regular_of_characteristic`: if `G` is faithful of finite
  degree and a `(k + 2)`-transitive group of permutations normalizes the image of `G`, then a
  characteristic subgroup of `G_s` that is regular outside `s` is elementary abelian.
* `Subgroup.isPretransitive_ofFixingSubgroup_of_normal`: in a `(k + 2)`-transitive group, if
  `T_s` moves some point then it is transitive outside `s`.

## References

* P. J. Cameron, *Notes on classical groups*, §2.3, p. 20: a 2-transitive group is primitive, and
  a nontrivial normal subgroup of a faithful primitive group is transitive (proof of
  Theorem 2.7).
-/

public section

open MulAction

namespace Subgroup

open SubMulAction

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- The orbits of the subgroup `fixingSubgroup T s` of `T` are the orbits of `T` seen as a
subgroup of `fixingSubgroup G s`: both groups consist of the elements of `T` that fix `s`
pointwise. -/
@[to_additive /-- The orbits of the additive subgroup `fixingAddSubgroup T s` of `T` are the
orbits of `T` seen as an additive subgroup of `fixingAddSubgroup G s`. -/]
theorem orbit_fixingSubgroup_eq_orbit_subgroupOf (T : Subgroup G) (s : Set Ω) (a : Ω) :
    orbit (fixingSubgroup T s) a = orbit (T.subgroupOf (fixingSubgroup G s)) a := by
  rw [← TauCeti.fixingSubgroup_subgroupOf, orbit_subgroupOf, orbit_subgroupOf, inf_comm]

/-- **Unequal orbits.** Let `G` be `(k + 1)`-transitive, let `T` be a normal subgroup of `G`, and
let `s` be a finite set of `k` points. Then the orbits of `fixingSubgroup T s` on the points
outside `s` all have the same cardinality. -/
theorem ncard_orbit_fixingSubgroup_eq (T : Subgroup G) [T.Normal] {s : Set Ω} {k : ℕ}
    (hs : s.Finite) (hk : s.ncard = k) [IsMultiplyPretransitive G Ω (k + 1)] {a b : Ω}
    (ha : a ∉ s) (hb : b ∉ s) :
    (orbit (fixingSubgroup T s) a).ncard = (orbit (fixingSubgroup T s) b).ncard := by
  have : Finite s := hs.to_subtype
  have : IsPretransitive (fixingSubgroup G s) (ofFixingSubgroup G s) :=
    is_one_pretransitive_iff.mp (ofFixingSubgroup.isMultiplyPretransitive G s (by rw [hk]))
  -- An element `g` of `G_s` with `g • a = b` normalizes `T_s` and carries its orbits.
  obtain ⟨g, hg⟩ :=
    exists_smul_eq (fixingSubgroup G s)
      (⟨a, (mem_ofFixingSubgroup_iff G).mpr ha⟩ : ofFixingSubgroup G s)
      ⟨b, (mem_ofFixingSubgroup_iff G).mpr hb⟩
  have hgab : g • a = b := by
    simpa only [SubMulAction.val_smul] using Subtype.ext_iff.mp hg
  rw [orbit_fixingSubgroup_eq_orbit_subgroupOf, orbit_fixingSubgroup_eq_orbit_subgroupOf, ← hgab,
    ← smul_orbit_eq_orbit_smul, Set.ncard_smul_set]

/-- **Regular subgroups of stabilizers.** Let `G` act faithfully and `(k + 2)`-transitively on a
finite type `Ω`, and let `s` be a set of `k` points. Let `Q` be a subgroup of
`fixingSubgroup G s` that is normalized by `fixingSubgroup G s` and regular on the points outside
`s`. Then `Q` is elementary abelian: it is commutative and there is a prime `p` with `x ^ p = 1`
for all `x : Q`. -/
theorem exists_prime_pow_eq_one_of_regular_of_le_normalizer [Finite Ω] [FaithfulSMul G Ω]
    {s : Set Ω} {k : ℕ} (hk : s.ncard = k) [IsMultiplyPretransitive G Ω (k + 2)]
    (Q : Subgroup G) (hQ : Q ≤ fixingSubgroup G s)
    (hnorm : fixingSubgroup G s ≤ normalizer (Q : Set G))
    (hreg : ∀ a b : Ω, a ∉ s → b ∉ s → ∃! q : Q, q • a = b) :
    IsMulCommutative Q ∧ ∃ p : ℕ, p.Prime ∧ ∀ x : Q, x ^ p = 1 := by
  rcases isEmpty_or_nonempty (ofFixingSubgroup G s) with hX | hX
  · -- No point lies outside `s`, so `Q` fixes every point and is trivial.
    have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by_contra fun hy ↦
      hX.false ⟨y, (mem_ofFixingSubgroup_iff G).mpr hy⟩
    have hQ1 (x : Q) : x = 1 := by
      have hx := hQ x.property
      rw [hs, TauCeti.fixingSubgroup_univ, mem_bot] at hx
      exact OneMemClass.coe_eq_one.mp hx
    exact ⟨⟨⟨fun x y ↦ by rw [hQ1 x, hQ1 y]⟩⟩, 2, Nat.prime_two, fun x ↦ by rw [hQ1 x, one_pow]⟩
  -- `Q` is a regular normal subgroup of the 2-transitive group `G_s` on the points outside `s`.
  let e := subgroupOfEquivOfLe hQ
  have : IsMultiplyPretransitive (fixingSubgroup G s) (ofFixingSubgroup G s) 2 :=
    ofFixingSubgroup.isMultiplyPretransitive G s (by rw [hk])
  have : (Q.subgroupOf (fixingSubgroup G s)).Normal :=
    (normal_subgroupOf_iff_le_normalizer hQ).mpr hnorm
  have : IsPretransitive (Q.subgroupOf (fixingSubgroup G s)) (ofFixingSubgroup G s) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨q, hq, -⟩ := hreg x y (notMem_of_mem_ofFixingSubgroup x)
      (notMem_of_mem_ofFixingSubgroup y)
    exact ⟨e.symm q, Subtype.ext (by
      simpa only [e, SubMulAction.val_smul, Subgroup.smul_def,
        subgroupOfEquivOfLe_symm_apply_coe_coe] using hq)⟩
  have : IsCancelSMul (Q.subgroupOf (fixingSubgroup G s)) (ofFixingSubgroup G s) := by
    refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun n x hn ↦ e.map_eq_one_iff.mp ?_
    have hx := notMem_of_mem_ofFixingSubgroup x
    refine (hreg x x hx hx).unique ?_ (one_smul Q (x : Ω))
    simpa only [e, SubMulAction.val_smul, Subgroup.smul_def, subgroupOfEquivOfLe_apply_coe]
      using Subtype.ext_iff.mp hn
  obtain ⟨hc, p, hp, hpN, -⟩ :=
    (Q.subgroupOf (fixingSubgroup G s)).exists_prime_pow_eq_one_of_regular_normal
      (Ω := ofFixingSubgroup G s)
  refine ⟨e.isMulCommutative.mp hc, p, hp, fun x ↦ ?_⟩
  simpa only [map_pow, map_one, MulEquiv.apply_symm_apply] using congrArg e (hpN (e.symm x))

/-- **Groups normalizing `G`.** Let `G` act faithfully on a finite type `Ω`, and let `s` be a set of
`k` points. Let `Q` be a characteristic subgroup of `fixingSubgroup G s` that is regular on the
points outside `s`. If some `(k + 2)`-transitive group `K` of permutations of `Ω` normalizes the
image of `G`, then `Q` is elementary abelian: it is commutative and there is a prime `p` with
`x ^ p = 1` for all `x : Q`. The group `K` need not contain the image of `G`. -/
theorem exists_prime_pow_eq_one_of_regular_of_characteristic [Finite Ω] [FaithfulSMul G Ω]
    {s : Set Ω} {k : ℕ} (hk : s.ncard = k) (Q : Subgroup G) (hQ : Q ≤ fixingSubgroup G s)
    [(Q.subgroupOf (fixingSubgroup G s)).Characteristic]
    (hreg : ∀ a b : Ω, a ∉ s → b ∉ s → ∃! q : Q, q • a = b) {K : Subgroup (Equiv.Perm Ω)}
    (hK : K ≤ normalizer (toPermHom G Ω).range) [IsMultiplyPretransitive K Ω (k + 2)] :
    IsMulCommutative Q ∧ ∃ p : ℕ, p.Prime ∧ ∀ x : Q, x ^ p = 1 := by
  set ρ := toPermHom G Ω
  have hρ : Function.Injective ρ := toPerm_injective
  let N := normalizer (ρ.range : Set (Equiv.Perm Ω))
  -- By definition, `K` and `N` act on `(k + 2)`-tuples through the action of `Equiv.Perm Ω`.
  have : IsMultiplyPretransitive N Ω (k + 2) := @IsPretransitive.of_le _ (Fin (k + 2) ↪ Ω)
    _ _ _ _ _ _ _ hK ‹IsMultiplyPretransitive K Ω (k + 2)›
  have hF : (fixingSubgroup G s).map ρ = ρ.range ⊓ fixingSubgroup (Equiv.Perm Ω) s := by
    rw [← map_comap_eq]
    exact congrArg (map ρ) (ext fun g ↦ by simp [ρ, mem_fixingSubgroup_iff])
  -- An element of `N` fixing `s` pointwise normalizes the image of `fixingSubgroup G s`, so of `Q`.
  have hconj : fixingSubgroup N s ≤ (normalizer (Q.map ρ : Set _)).comap N.subtype := fun n hn ↦ by
    rw [← TauCeti.fixingSubgroup_subgroupOf, mem_subgroupOf] at hn
    exact normalizer_map_le_normalizer_map_of_characteristic hρ.injOn hQ
      (hF ▸ inf_normalizer_le_normalizer_inf ⟨n.property, le_normalizer hn⟩)
  -- The group `Q`, as a subgroup of `N`. By definition `e q` acts on `Ω` as `q` does.
  let e : Q ≃* (Q.map ρ).subgroupOf N := (Q.equivMapOfInjective ρ hρ).trans
    (subgroupOfEquivOfLe ((map_le_range _ _).trans le_normalizer)).symm
  have he (q : Q) (x : Ω) : (e q : N) • x = q • x := rfl
  refine (exists_prime_pow_eq_one_of_regular_of_le_normalizer hk ((Q.map ρ).subgroupOf N)
    ?_ (hconj.trans (le_normalizer_comap N.subtype)) fun a b ha hb ↦ ?_).imp
    e.isMulCommutative.mpr fun ⟨p, hp, hpow⟩ ↦
      ⟨p, hp, fun x ↦ e.injective (by rw [map_pow, hpow, map_one])⟩
  · rw [← TauCeti.fixingSubgroup_subgroupOf]
    exact subgroupOf_mono N ((map_mono hQ).trans (hF.le.trans inf_le_right))
  · refine (e.toEquiv.existsUnique_congr fun u ↦ ?_).mp (hreg a b ha hb)
    rw [← he, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, Subgroup.smul_def (e u)]

/-- **Transitive stabilizers.** Let `G` be `(k + 2)`-transitive, let `T` be a normal subgroup of
`G`, and let `s` be a finite set of `k` points. If `fixingSubgroup T s` moves some point, then it
is transitive on the points outside `s`. The action of `G` need not be faithful. -/
theorem isPretransitive_ofFixingSubgroup_of_normal (T : Subgroup G) [T.Normal] {s : Set Ω}
    {k : ℕ} (hs : s.Finite) (hk : s.ncard = k) [IsMultiplyPretransitive G Ω (k + 2)]
    (hT : fixedPoints (fixingSubgroup T s) Ω ≠ Set.univ) :
    IsPretransitive (fixingSubgroup T s) (ofFixingSubgroup T s) := by
  have : Finite s := hs.to_subtype
  have : IsPreprimitive (fixingSubgroup G s) (ofFixingSubgroup G s) :=
    isPreprimitive_of_is_two_pretransitive
      (ofFixingSubgroup.isMultiplyPretransitive G s (by rw [hk]))
  -- A point `a` moved by `T_s` lies outside `s`, and `T` inside `G_s` moves it too.
  obtain ⟨a, ha⟩ := Set.ne_univ_iff_exists_notMem _ |>.mp hT
  have has : a ∉ s := fun h ↦ ha <| mem_fixedPoints.mpr fun t ↦
    (Subgroup.smul_def t a).trans ((mem_fixingSubgroup_iff T).mp t.property a h)
  have : IsPretransitive (T.subgroupOf (fixingSubgroup G s)) (ofFixingSubgroup G s) := by
    refine IsQuasiPreprimitive.isPretransitive_of_normal fun hfix ↦ ha ?_
    refine mem_fixedPoints.mpr fun t ↦ ?_
    obtain ⟨n, hn⟩ : t • a ∈ orbit (T.subgroupOf (fixingSubgroup G s)) a := by
      rw [← orbit_fixingSubgroup_eq_orbit_subgroupOf]
      exact mem_orbit a t
    rw [← hn]
    simpa only [Subgroup.smul_def, SubMulAction.val_smul] using Subtype.ext_iff.mp
      (mem_fixedPoints.mp (Set.eq_univ_iff_forall.mp hfix
        ⟨a, (mem_ofFixingSubgroup_iff G).mpr has⟩) n)
  -- Transitivity of `T` inside `G_s` gives transitivity of `T_s`, as the orbits agree.
  refine ⟨fun x y ↦ ?_⟩
  have hx : (x : Ω) ∈ ofFixingSubgroup G s :=
    (mem_ofFixingSubgroup_iff G).mpr (notMem_of_mem_ofFixingSubgroup x)
  have hy : (y : Ω) ∈ ofFixingSubgroup G s :=
    (mem_ofFixingSubgroup_iff G).mpr (notMem_of_mem_ofFixingSubgroup y)
  obtain ⟨n, hn⟩ := exists_smul_eq (T.subgroupOf (fixingSubgroup G s))
    (⟨x, hx⟩ : ofFixingSubgroup G s) ⟨y, hy⟩
  obtain ⟨t, ht⟩ : (y : Ω) ∈ orbit (fixingSubgroup T s) (x : Ω) := by
    rw [orbit_fixingSubgroup_eq_orbit_subgroupOf]
    exact ⟨n, by simpa only [Subgroup.smul_def, SubMulAction.val_smul] using Subtype.ext_iff.mp hn⟩
  exact ⟨t, Subtype.ext (by rwa [SubMulAction.val_smul])⟩

end Subgroup
