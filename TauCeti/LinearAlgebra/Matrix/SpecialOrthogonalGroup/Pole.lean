/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.LinearAlgebra.Matrix.Action
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Axis
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Stabilizer

import TauCeti.GroupTheory.GroupAction.FixedPoints
import TauCeti.GroupTheory.GroupAction.Orbit.TwoFixedPoints
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# The poles of a finite group of rotations

Let `K` be a group of rotations of `ℝ³`, a subgroup of `SO(3) = Matrix.specialOrthogonalGroup
(Fin 3) ℝ`, acting on `ℝ³` by matrix multiplication. A **pole** of `K` is a unit vector fixed by
some nonidentity element of `K`: a point where the axis of a nonidentity rotation of `K` meets the
unit sphere. The poles form a `K`-stable subset of `ℝ³`, since `k` carries the poles of `g` to the
poles of `k g k⁻¹`, so `K` permutes them (`TauCeti.Matrix.SpecialOrthogonalGroup.poles`).

A nonidentity rotation fixes exactly two unit vectors, the two endpoints of its axis
(`Matrix.exists_setOf_mulVec_eq_self_eq_pair_of_mem_specialOrthogonalGroup`). So the poles come in
antipodal pairs `{p, -p}`, every nonidentity element of `K` fixes exactly two of them
(`card_fixedBy_poles`), and every pole is fixed by a nonidentity element of `K`
(`poles.exists_ne_one_smul_eq`). These are the two hypotheses of the counting theorems of
`TauCeti.GroupTheory.GroupAction.Orbit.TwoFixedPoints`, which therefore apply to the action of a
finite `K` on its poles: with `m₁, …, mₛ` the orders of the stabilizers of the `s` orbits of
poles, they give the **pole-orbit equation**

`Σⱼ (1 - 1 / mⱼ) = 2 - 2 / |K|`

(`TauCeti.finsum_one_sub_inv_cardStabilizerOnOrbit_eq_two_sub_two_div_natCard`). For nontrivial
`K` there are two or three orbits of poles (`TauCeti.natCard_orbitRel_quotient_eq_two_or_three`).
With two orbits all of `K` fixes every pole
(`TauCeti.stabilizer_eq_top_of_natCard_orbitRel_quotient_eq_two`): `K` is a group of rotations
about a single axis, hence cyclic. With three orbits the stabilizer orders and `|K|` are
`(2, 2, n; 2n)`, `(2, 3, 3; 12)`, `(2, 3, 4; 24)` or `(2, 3, 5; 60)`
(`TauCeti.exists_equiv_cardStabilizerOnOrbit_of_natCard_orbitRel_quotient_eq_three`): the orders of
the dihedral, tetrahedral, octahedral and icosahedral rotation groups. In particular a finite group
of rotations of odd order fixes each of its poles (`TauCeti.stabilizer_eq_top_of_odd_natCard`). This
is the start of the classical classification of the finite subgroups of `SO(3)`, and through the
double cover `SU(2) → SO(3)` of those of `SU(2)`.

## Main definitions

All declarations are in the namespace `TauCeti.Matrix.SpecialOrthogonalGroup`.

* `poles K`: the poles of a group `K` of rotations, as a `K`-stable subset of `ℝ³`.

## Main results

* `neg_mem_poles`, `poles.stabilizer_neg`: the antipode `-p` of a pole `p` is a pole with the
  same stabilizer.
* `fixedBy_poles_eq_pair`, `exists_fixedBy_poles_eq_pair`: the poles fixed by a nonidentity
  element of `K` are a pair `{p, -p}`, and `card_fixedBy_poles`: there are exactly two of them.
* `poles.exists_ne_one_smul_eq`: every pole is fixed by a nonidentity element of `K`.
* `nonempty_poles_iff`: `K` has a pole exactly when it is nontrivial.
* `smul_eq_or_eq_neg_of_natCard_orbit_le_two`: for finite `K`, a pole with at most two images
  spans a line preserved by `K`.
* `poles.smul_eq_self_of_isCyclic`: a cyclic group of rotations fixes every pole.
* `isCyclic_of_card_orbitRel_quotient_poles_eq_two`: if a finite `K` has two orbits of poles, it is
  cyclic.
* A finite group of rotations has finitely many poles, and the stabilizer of a pole is cyclic,
  instances deduced from `TauCeti.finite_of_forall_natCard_fixedBy_eq_two` and
  `isCyclic_stabilizer_of_ne_zero`.

## References

* M. Artin, *Algebra*, second edition, Pearson, 2011, Section 6.12 (the finite subgroups of the
  rotation group, counted through their poles).
-/

public section

open Matrix MulAction

namespace TauCeti.Matrix.SpecialOrthogonalGroup

variable {K : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}

/-- The **poles** of a group `K` of rotations of `ℝ³`: the unit vectors fixed by some nonidentity
element of `K`, as a `K`-stable subset of `ℝ³`. -/
def poles (K : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) : SubMulAction K (Fin 3 → ℝ) where
  carrier := {p | p ⬝ᵥ p = 1 ∧ ∃ g : K, g ≠ 1 ∧ g • p = p}
  smul_mem' k p := by
    rintro ⟨hp, g, hg, hgp⟩
    refine ⟨?_, k * g * k⁻¹, by simpa using hg, by rw [mul_smul, mul_smul, inv_smul_smul, hgp]⟩
    -- A rotation preserves the dot product.
    have hk := (mem_specialOrthogonalGroup_iff.mp (k : specialOrthogonalGroup (Fin 3) ℝ).property).1
    simpa [Subgroup.smul_def, Submonoid.smul_def, hp] using
      mem_orthogonalGroup_iff_dotProduct_mulVec.mp hk p p

@[simp]
theorem mem_poles {p : Fin 3 → ℝ} : p ∈ poles K ↔ p ⬝ᵥ p = 1 ∧ ∃ g : K, g ≠ 1 ∧ g • p = p :=
  Iff.rfl

/-- The antipode of a vector is a pole exactly when the vector is. -/
theorem neg_mem_poles {p : Fin 3 → ℝ} : -p ∈ poles K ↔ p ∈ poles K := by
  suffices ∀ {p : Fin 3 → ℝ}, p ∈ poles K → -p ∈ poles K from
    ⟨fun h ↦ neg_neg p ▸ this h, this⟩
  rintro p ⟨hp, g, hg, hgp⟩
  exact ⟨by rw [neg_dotProduct, dotProduct_neg, neg_neg, hp], g, hg, by rw [smul_neg, hgp]⟩

namespace poles

/-- A pole is a unit vector. -/
@[simp]
theorem coe_dotProduct_self (p : poles K) : (p : Fin 3 → ℝ) ⬝ᵥ p = 1 :=
  p.property.1

/-- A pole is nonzero. -/
@[simp]
theorem coe_ne_zero (p : poles K) : (p : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
  simpa [h] using coe_dotProduct_self p

/-- The antipodal map on the poles. -/
instance : InvolutiveNeg (poles K) where
  neg p := ⟨-p, neg_mem_poles.mpr p.property⟩
  neg_neg p := Subtype.ext (neg_neg (p : Fin 3 → ℝ))

@[simp, norm_cast]
theorem coe_neg (p : poles K) : ((-p : poles K) : Fin 3 → ℝ) = -p :=
  rfl

/-- An element of `K` acts on a pole by multiplying it by its matrix. -/
theorem coe_smul_eq_mulVec (k : K) (p : poles K) :
    ((k • p : poles K) : Fin 3 → ℝ) =
      ((k : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ p :=
  rfl

/-- A pole is distinct from its antipode. -/
theorem neg_ne_self (p : poles K) : -p ≠ p :=
  mt (congrArg Subtype.val) (_root_.neg_ne_self.mpr (coe_ne_zero p))

/-- The action of `K` on the poles commutes with the antipodal map. -/
@[simp]
theorem smul_neg (k : K) (p : poles K) : k • -p = -(k • p) :=
  Subtype.ext (by
    rw [SubMulAction.val_smul, coe_neg, coe_neg, SubMulAction.val_smul, _root_.smul_neg])

/-- A pole and its antipode have the same stabilizer.

Not a `simp` lemma: `simp` tries `IsCancelSMul.stabilizer_eq_bot` on both sides, whose instance
search times out in large environments. -/
theorem stabilizer_neg (p : poles K) : stabilizer K (-p) = stabilizer K p := by
  ext k
  simp only [mem_stabilizer_iff, smul_neg, neg_inj]

/-- **Every pole is fixed by a nonidentity element of `K`**, by definition. -/
theorem exists_ne_one_smul_eq (p : poles K) : ∃ g : K, g ≠ 1 ∧ g • p = p := by
  obtain ⟨-, g, hg, hgp⟩ := p.property
  exact ⟨g, hg, Subtype.ext (by rw [SubMulAction.val_smul, hgp])⟩

end poles

/-- **The poles fixed by a nonidentity element `g` of `K` are a pole `p` fixed by `g` and its
antipode `-p`.** -/
theorem fixedBy_poles_eq_pair {g : K} (hg : g ≠ 1) {p : poles K} (hgp : g • p = p) :
    fixedBy (poles K) g = {p, -p} := by
  have hgp' : g • (p : Fin 3 → ℝ) = p := by rw [← SubMulAction.val_smul, hgp]
  have hpair := setOf_mulVec_eq_self_eq_pair_of_mem_specialOrthogonalGroup
    (g : specialOrthogonalGroup (Fin 3) ℝ).property (by simpa using hg)
    (by simpa [Subgroup.smul_def, Submonoid.smul_def, smul_eq_mulVec] using hgp')
  ext q
  have hq := Set.ext_iff.mp hpair q
  simp only [Set.mem_ofPred_eq, poles.coe_dotProduct_self, true_and, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hq
  simp only [mem_fixedBy, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
    SubMulAction.val_smul, poles.coe_neg, Subgroup.smul_def, Submonoid.smul_def, smul_eq_mulVec,
    hq]

/-- **A nonidentity element of `K` fixes a pair `{p, -p}` of poles**, the two endpoints of its axis
on the unit sphere. -/
theorem exists_fixedBy_poles_eq_pair {g : K} (hg : g ≠ 1) :
    ∃ p : poles K, fixedBy (poles K) g = {p, -p} := by
  obtain ⟨v, hv, hgv⟩ := exists_dotProduct_self_eq_one_mulVec_eq_self_of_mem_specialOrthogonalGroup
    (by decide) (g : specialOrthogonalGroup (Fin 3) ℝ).property
  have hgv' : g • v = v := by simpa [Subgroup.smul_def, Submonoid.smul_def] using hgv
  exact ⟨⟨v, hv, g, hg, hgv'⟩,
    fixedBy_poles_eq_pair hg (Subtype.ext (by rw [SubMulAction.val_smul]; exact hgv'))⟩

/-- **A nonidentity element of `K` fixes exactly two poles.** -/
theorem card_fixedBy_poles {g : K} (hg : g ≠ 1) : Nat.card (fixedBy (poles K) g) = 2 := by
  obtain ⟨p, hp⟩ := exists_fixedBy_poles_eq_pair hg
  rw [Nat.card_coe_set_eq, hp, Set.ncard_pair (poles.neg_ne_self p).symm]

/-- **A group of rotations has a pole exactly when it is nontrivial.** -/
theorem nonempty_poles_iff : Nonempty (poles K) ↔ Nontrivial K :=
  ⟨fun ⟨⟨_, _, g, hg, _⟩⟩ ↦ nontrivial_of_ne g 1 hg,
    fun _ ↦ TauCeti.nonempty_of_forall_natCard_fixedBy_eq_two fun _ ↦ card_fixedBy_poles⟩

instance [Nontrivial K] : Nonempty (poles K) :=
  nonempty_poles_iff.mpr ‹_›

instance [Subsingleton K] : IsEmpty (poles K) :=
  not_nonempty_iff.mp fun h ↦ not_nontrivial K (nonempty_poles_iff.mp h)

/-- **A finite group of rotations has finitely many poles**: each nonidentity element contributes
the two endpoints of its axis. -/
instance [Finite K] : Finite (poles K) :=
  TauCeti.finite_of_forall_natCard_fixedBy_eq_two (fun _ ↦ card_fixedBy_poles)
    poles.exists_ne_one_smul_eq

/-- The stabilizer of a pole is nontrivial. -/
instance (p : poles K) : Nontrivial (stabilizer K p) := by
  obtain ⟨g, hg, hgp⟩ := poles.exists_ne_one_smul_eq p
  exact (Subgroup.nontrivial_iff_exists_ne_one _).mpr ⟨g, mem_stabilizer_iff.mpr hgp, hg⟩

/-- **A pole with at most two images spans an invariant axis.** If the orbit of a pole `p` of a
finite group `K` of rotations has at most two points, then every element of `K` fixes `p` or sends
it to its antipode `-p`, so `K` preserves the line through `p`. The orbits of poles of a cyclic
group of rotations are single points, and a dihedral group of order `2n` has the orbit `{p, -p}`
of the endpoints of its axis of order `n`. -/
theorem smul_eq_or_eq_neg_of_natCard_orbit_le_two [Finite K] {p : poles K}
    (hp : Nat.card (orbit K p) ≤ 2) (k : K) : k • p = p ∨ k • p = -p := by
  refine or_iff_not_imp_left.mpr fun hkp ↦ ?_
  -- A nonidentity rotation `g` fixing `p` permutes the orbit `{p, k • p}`, so it fixes `k • p`.
  obtain ⟨g, hg⟩ := exists_ne (1 : stabilizer K p)
  have hgp : (g : K) • p = p := mem_stabilizer_iff.mp g.property
  have hgk : (g : K) • k • p = k • p := by
    by_contra hne
    have hpg : p ≠ (g : K) • k • p := fun h ↦ hkp <| by
      rw [← inv_smul_smul (g : K) (k • p), ← h, inv_smul_eq_iff, hgp]
    rw [Nat.card_coe_set_eq] at hp
    exact hp.not_gt ((Set.two_lt_ncard_iff).mpr ⟨p, k • p, (g : K) • k • p, mem_orbit_self p,
      mem_orbit p k, by rw [← mul_smul]; exact mem_orbit p _, Ne.symm hkp, hpg, Ne.symm hne⟩)
  -- The poles fixed by `g` are `p` and `-p`.
  have hmem : k • p ∈ fixedBy (poles K) (g : K) := mem_fixedBy.mpr hgk
  rw [fixedBy_poles_eq_pair (fun h ↦ hg (Subtype.ext h)) hgp] at hmem
  exact hmem.resolve_left hkp

/-- **The stabilizer of a pole is cyclic**, for a finite group of rotations: it is a finite group
of rotations about the axis through the pole (`isCyclic_stabilizer_of_ne_zero`). -/
instance [Finite K] (p : poles K) : IsCyclic (stabilizer K p) := by
  rw [SubMulAction.stabilizer_of_subMul]
  exact isCyclic_stabilizer_of_ne_zero K (poles.coe_ne_zero p)

/-- A cyclic group of rotations fixes each of its poles, even for an infinite cyclic group. -/
theorem poles.smul_eq_self_of_isCyclic [IsCyclic K] (k : K) (p : poles K) : k • p = p := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic K)
  obtain ⟨h, hh, hp⟩ := poles.exists_ne_one_smul_eq p
  have hg1 : g ≠ 1 := by
    rintro rfl
    have : h ∈ Subgroup.zpowers (1 : K) := by rw [hg]; exact Subgroup.mem_top _
    exact hh (by simpa using this)
  obtain ⟨q, hq⟩ := exists_fixedBy_poles_eq_pair hg1
  have hfix : q ∈ fixedPoints K (poles K) := by
    rw [← TauCeti.fixedPoints_top, ← hg, TauCeti.fixedPoints_zpowers, hq]
    exact Set.mem_insert _ _
  -- The axis of the generator is also the axis of the rotation fixing p.
  have hmem : p ∈ fixedBy (poles K) h := mem_fixedBy.mpr hp
  rw [fixedBy_poles_eq_pair hh (mem_fixedPoints.mp hfix h)] at hmem
  rcases hmem with rfl | rfl
  · exact mem_fixedPoints.mp hfix k
  · rw [poles.smul_neg, mem_fixedPoints.mp hfix k]

/-- **In the two-orbit case, `K` is cyclic.** If a finite group `K` of rotations has exactly two
orbits of poles, then `K` fixes every pole
(`TauCeti.stabilizer_eq_top_of_natCard_orbitRel_quotient_eq_two`), so it is the stabilizer of a
pole, which is cyclic. -/
theorem isCyclic_of_card_orbitRel_quotient_poles_eq_two [Finite K]
    (h : Nat.card (orbitRel.Quotient K (poles K)) = 2) : IsCyclic K := by
  obtain ⟨ω⟩ : Nonempty (orbitRel.Quotient K (poles K)) := (Nat.card_pos_iff.mp (by omega)).1
  rw [← (Subgroup.topEquiv (G := K)).isCyclic,
    ← TauCeti.stabilizer_eq_top_of_natCard_orbitRel_quotient_eq_two
      (fun _ ↦ card_fixedBy_poles) h ω.out]
  infer_instance

end TauCeti.Matrix.SpecialOrthogonalGroup
