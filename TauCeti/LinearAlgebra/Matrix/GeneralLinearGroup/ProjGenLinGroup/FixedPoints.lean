/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.GroupTheory.Sylow
public import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Matrix.CharP
import TauCeti.Topology.Compactification.OnePoint.Stabilizer
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.SpecificGroups.Affine.Sylow
import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.OneDimensional

/-!
# Projective fixed points in defining characteristic

Over a perfect field of characteristic `p`, a nontrivial finite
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
theorem Matrix.ProjGenLinGroup.subsingleton_fixedBy_of_pow_pow_eq_one {g : PGL(2, K)}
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
  have h := (ExpChar.pow_prime_pow_mul_eq_one_iff p n 1 ((u ⟨c g, hc⟩ : Kˣ) : K)).mp (by
    rw [mul_one, ← Units.val_pow_eq_pow_val, hu, Units.val_one])
  simpa using h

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

variable [PerfectRing K p]

/-- Over a perfect field of characteristic `p`, a projective transformation of
`p`-power order fixes a point of the projective line. -/
theorem Matrix.ProjGenLinGroup.exists_smul_eq_self_of_pow_pow_eq_one {g : PGL(2, K)}
    {n : ℕ} (hn : g ^ p ^ n = 1) : ∃ x : OnePoint K, g • x = x := by
  obtain ⟨a, rfl⟩ := mk_surjective g
  rw [← map_pow, mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hn
  obtain ⟨c, hc⟩ := hn
  -- Taking the Frobenius root of the scalar makes the difference nilpotent.
  obtain ⟨μ, rfl⟩ := (iterateFrobeniusEquiv K p n).surjective c
  have hpow : ((a : Matrix (Fin 2) (Fin 2) K) - scalar (Fin 2) μ) ^ p ^ n = 0 := by
    rw [sub_pow_expChar_pow_of_commute p n (scalar_commute μ (Commute.all μ) _).symm,
      ← map_pow, ← iterateFrobeniusEquiv_def, hc, Units.val_pow_eq_pow_val, sub_self]
  have hdet := congrArg Matrix.det hpow
  rw [det_pow, det_zero, pow_eq_zero_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)] at hdet
  obtain ⟨v, hv, hav⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [sub_mulVec, sub_eq_zero] at hav
  obtain ⟨x, hx⟩ := (equivProjectivization K).surjective (Projectivization.mk K v hv)
  refine ⟨x, (equivProjectivization K).injective ?_⟩
  rw [pglMk_smul, equivProjectivization_smul, hx, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff']
  refine ⟨μ, Eq.trans ?_ hav.symm⟩
  ext i
  simp [scalar_apply, mulVec_diagonal]

/-- Over a perfect field of characteristic `p`, a nontrivial finite `p`-subgroup
of `PGL₂` has a unique common fixed point on the projective line. -/
theorem IsPGroup.existsUnique_mem_fixedPoints_onePoint [Finite H] (hH : IsPGroup p H)
    (hne : H ≠ ⊥) : ∃! x : OnePoint K, x ∈ fixedPoints H (OnePoint K) := by
  obtain ⟨z, hzH, hz, hcent⟩ := hH.exists_ne_one_le_centralizer hne
  obtain ⟨n, hn⟩ := hH.exists_pow_pow_eq_one_map H.subtype ⟨z, hzH⟩
  have hu := ProjGenLinGroup.subsingleton_fixedBy_of_pow_pow_eq_one hz hn
  obtain ⟨x, hfix⟩ := ProjGenLinGroup.exists_smul_eq_self_of_pow_pow_eq_one hn
  refine ⟨x, fun g ↦ hu ?_ hfix, fun y hy ↦ hu (hy ⟨z, hzH⟩) hfix⟩
  have comm := (mem_centralizer_singleton_iff.mp (hcent g.property)).symm
  exact (smul_mem_of_set_mem_fixedBy (fixedBy_mem_fixedBy_of_commute comm)).mpr hfix

/-- Over a perfect field of characteristic `p`, a nontrivial finite normal `p`-subgroup
forces a unique fixed point for the whole projective group. -/
theorem Subgroup.existsUnique_mem_fixedPoints_onePoint_of_normal (N : Subgroup H) [Finite N]
    [N.Normal] (hN : IsPGroup p N) (hne : N ≠ ⊥) :
    ∃! x : OnePoint K, x ∈ fixedPoints H (OnePoint K) := by
  have := Finite.of_equiv N (N.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
  have hfix : ∃! x : OnePoint K, x ∈ fixedPoints N (OnePoint K) := by
    simpa using (hN.map H.subtype).existsUnique_mem_fixedPoints_onePoint
      ((N.map_eq_bot_iff_of_injective H.subtype_injective).not.mpr hne)
  obtain ⟨x, hx, hu⟩ := hfix
  exact ⟨x, fun g ↦ hu _ (smul_mem_fixedPoints_of_normal g hx), fun y hy ↦ hu y fun n ↦ hy n⟩

/-- Over a perfect field of characteristic `p`, a finite projective subgroup of order
divisible by `p` fixes a point exactly when its Sylow `p`-subgroup is normal. -/
theorem Sylow.normal_iff_nonempty_fixedPoints_onePoint [Finite H] (P : Sylow p H)
    (hd : p ∣ Nat.card H) :
    P.toSubgroup.Normal ↔ (fixedPoints H (OnePoint K)).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hx⟩ ↦ P.normal_of_mem_fixedPoints_onePoint hx⟩
  exact (existsUnique_mem_fixedPoints_onePoint_of_normal P.toSubgroup P.isPGroup
    (P.ne_bot_of_dvd_card hd)).exists
