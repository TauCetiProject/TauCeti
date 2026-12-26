/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.GroupTheory.Sylow
import TauCeti.Topology.Compactification.OnePoint.Stabilizer
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.SpecificGroups.Affine.Sylow
import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.OneDimensional

/-!
# Projective fixed points in defining characteristic

Over an algebraically closed field of characteristic `p`, a nontrivial finite
`p`-subgroup of `PGL₂` fixes exactly one point of the projective line. Indeed a
nonidentity central element has a fixed point and cannot fix two, since the
pointwise stabilizer of a pair is a copy of the multiplicative group.

Consequently a finite subgroup of order divisible by `p` fixes a point exactly
when its Sylow `p`-subgroup is normal. For the reverse passage from a fixed point
to normality, `OnePoint.pglStabilizerInftyEquiv` identifies its stabilizer in
suitable coordinates with the affine group. This implication works over any field
of characteristic `p` and for infinite subgroups as well.

See J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes
elliptiques*, §2.3 (1972), p. 280.
-/

public section

open Matrix OnePoint MulAction
open scoped MatrixGroups

variable {K : Type*} [Field K] [DecidableEq K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- A nonidentity projective transformation of `p`-power order in characteristic `p`
fixes at most one point, even over an imperfect field. -/
theorem Matrix.ProjGenLinGroup.subsingleton_fixedBy_of_pow_eq_one {g : PGL(2, K)}
    (hg : g ≠ 1) {n : ℕ} (hn : g ^ p ^ n = 1) :
    (fixedBy (OnePoint K) g).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  obtain ⟨a, -, ha, hb⟩ := exists_smul_zero_infty_eq hxy
  let c := MulAut.conj (ProjGenLinGroup.mk a)⁻¹
  have hc : c g ∈ fixingSubgroup PGL(2, K) {((0 : K) : OnePoint K), ∞} := by
    rw [mem_fixedBy] at hx hy
    simp only [mem_fixingSubgroup_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, c, MulAut.conj_apply, inv_inv, mul_smul,
      inv_smul_eq_iff, pglMk_smul, ha, hb, hx, hy, and_self]
  let u := pglFixingZeroInftyEquiv (K := K)
  have hu : u ⟨c g, hc⟩ ^ p ^ n = 1 := by
    rw [← map_pow, map_eq_one_iff u u.injective]
    exact Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one, ← map_pow, hn, map_one])
  apply hg
  apply c.injective
  rw [map_one]
  suffices (⟨c g, hc⟩ : fixingSubgroup PGL(2, K) {((0 : K) : OnePoint K), ∞}) = 1 from
    congrArg Subtype.val this
  apply u.injective
  rw [map_one]
  apply Units.ext
  apply iterateFrobenius_inj K p n
  rw [iterateFrobenius_def, ← Units.val_pow_eq_pow_val, hu, Units.val_one, map_one]

open Subgroup

variable {H : Subgroup PGL(2, K)}

/-- In a subgroup fixing a rational point of the projective line, every Sylow
subgroup in defining characteristic is normal. -/
theorem Sylow.normal_of_mem_fixedPoints_onePoint (P : Sylow p H) {x : OnePoint K}
    (hx : x ∈ fixedPoints H (OnePoint K)) : P.toSubgroup.Normal := by
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq PSL(2, K) (∞ : OnePoint K) x
  have ha' : x = ProjectiveSpecialLinearGroup.toPGL a • (∞ : OnePoint K) := by
    rw [ProjectiveSpecialLinearGroup.toPGL_smul, ha]
  let e := ((stabilizerEquivStabilizer ha').symm.trans pglStabilizerInftyEquiv).trans
    (TauCeti.AffineGroup.mulEquivAffineEquiv K).symm
  have hle := mem_fixedPoints_iff_le_stabilizer.mp hx
  rw [MonoidHom.sylow_eq_comap_affineTranslationSubgroup
    (e.toMonoidHom.comp (inclusion hle)) (e.injective.comp (inclusion_injective hle)) P]
  infer_instance

variable [IsAlgClosed K]

/-- A nontrivial finite `p`-subgroup of the projective linear group in characteristic
`p` has a unique common fixed point on the projective line. -/
theorem Subgroup.existsUnique_mem_fixedPoints_onePoint_of_isPGroup [Finite H] (hH : IsPGroup p H)
    (hne : H ≠ ⊥) : ∃! x : OnePoint K, x ∈ fixedPoints H (OnePoint K) := by
  have := H.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨z, hz⟩ := ne_bot_iff_exists_ne_one.mp hH.bot_lt_center.ne'
  have hz' : H.subtype z ≠ 1 := fun h ↦ hz (Subtype.ext (Subtype.ext h))
  obtain ⟨n, hn⟩ := hH.exists_pow_pow_eq_one_map H.subtype z
  have hu := ProjGenLinGroup.subsingleton_fixedBy_of_pow_eq_one hz' hn
  obtain ⟨a, ha⟩ := ProjGenLinGroup.mk_surjective (H.subtype z)
  obtain ⟨b, hb⟩ := a.exists_psl_forall_smul_eq_smul
  obtain ⟨x, hx⟩ := b.exists_smul_eq_self
  have hfix : H.subtype z • x = x := by rw [← ha, pglMk_smul, ← hb, hx]
  refine ⟨x, fun g ↦ hu ?_ hfix, fun y hy ↦ hu (hy z) hfix⟩
  rw [mem_fixedBy, Subgroup.smul_def]
  have hc := congrArg H.subtype (mem_center_iff.mp z.property g)
  rw [map_mul, map_mul] at hc
  rw [← H.subtype_apply g, ← mul_smul, ← hc, mul_smul, hfix]

/-- A nontrivial finite normal `p`-subgroup forces a unique fixed point for the
whole projective group in characteristic `p`. -/
theorem Subgroup.existsUnique_mem_fixedPoints_onePoint_of_normal (N : Subgroup H) [Finite N]
    [N.Normal] (hN : IsPGroup p N) (hne : N ≠ ⊥) :
    ∃! x : OnePoint K, x ∈ fixedPoints H (OnePoint K) := by
  have := Finite.of_equiv N (N.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
  have hfix : ∃! x : OnePoint K, x ∈ fixedPoints N (OnePoint K) := by
    simpa using existsUnique_mem_fixedPoints_onePoint_of_isPGroup
      (hN.map H.subtype) ((N.map_eq_bot_iff_of_injective H.subtype_injective).not.mpr hne)
  obtain ⟨x, hx, hu⟩ := hfix
  exact ⟨x, fun g ↦ hu _ (smul_mem_fixedPoints_of_normal g hx), fun y hy ↦ hu y fun n ↦ hy n⟩

/-- For a finite projective subgroup of order divisible by the characteristic,
normality of a Sylow subgroup in that characteristic is equivalent to fixing a point. -/
theorem Sylow.normal_iff_nonempty_fixedPoints_onePoint [Finite H] (P : Sylow p H)
    (hd : p ∣ Nat.card H) :
    P.toSubgroup.Normal ↔ (fixedPoints H (OnePoint K)).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hx⟩ ↦ P.normal_of_mem_fixedPoints_onePoint hx⟩
  exact (existsUnique_mem_fixedPoints_onePoint_of_normal P.toSubgroup P.isPGroup
    (P.ne_bot_of_dvd_card hd)).exists
