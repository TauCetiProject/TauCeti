/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.GroupTheory.Sylow
public import Mathlib.FieldTheory.Perfect
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InvariantLine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage
import TauCeti.GroupTheory.GroupAction.FixedPoints
import TauCeti.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
import TauCeti.RingTheory.RootsOfUnity.PPower
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.PrimePower
import TauCeti.Topology.Compactification.OnePoint.Stabilizer
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.SpecificGroups.Affine.Sylow
import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.OneDimensional

/-!
# Projective fixed points in defining characteristic

Over a perfect field of characteristic `p`, a nontrivial
`p`-subgroup of `PGL₂` fixes exactly one point of the projective line. Indeed a
nonidentity element fixes a unique point. Moving it to infinity, the vanishing
discriminants of lifts of group elements force all of them to be upper triangular.

The normalizer preserves this unique point. Thus a two-dimensional representation
whose projective image normalizes a nontrivial `p`-subgroup has an invariant line.

A finite subgroup of order divisible by `p` fixes a point exactly
when its Sylow `p`-subgroup is normal. For the reverse passage from a fixed point
to normality, `OnePoint.pglStabilizerInftyEquiv` identifies its stabilizer in
suitable coordinates with the affine group. This implication works over any field
of characteristic `p` and for infinite subgroups as well.

See J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes
elliptiques*, §2.3 (1972), p. 280.
-/

public section

open Matrix OnePoint MulAction
open scoped MatrixGroups Pointwise

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

section

variable [DecidableEq K]

/-- A nonidentity projective transformation of `p`-power order in characteristic `p`
fixes at most one point, even over an imperfect field. -/
theorem Matrix.ProjGenLinGroup.subsingleton_fixedBy_of_pow_pow_eq_one {g : PGL(2, K)}
    (hg : g ≠ 1) {n : ℕ} (hn : g ^ p ^ n = 1) :
    (fixedBy (OnePoint K) g).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  obtain ⟨a, -, ha, hb⟩ := exists_smul_zero_infty_eq hxy
  have h : (ProjGenLinGroup.mk a)⁻¹ • ({x, y} : Set (OnePoint K)) =
      {((0 : K) : OnePoint K), ∞} := by
    rw [inv_smul_eq_iff, Set.smul_set_insert, Set.smul_set_singleton, pglMk_smul, pglMk_smul,
      ha, hb]
  let u := (SubMulAction.fixingSubgroupEquivFixingSubgroup h).trans pglFixingZeroInftyEquiv
  have hg' : g ∈ fixingSubgroup PGL(2, K) ({x, y} : Set (OnePoint K)) := by
    rw [mem_fixedBy] at hx hy
    simp [mem_fixingSubgroup_iff, hx, hy]
  apply hg
  suffices (⟨g, hg'⟩ : fixingSubgroup PGL(2, K) ({x, y} : Set (OnePoint K))) = 1 from
    congrArg Subtype.val this
  apply u.injective
  rw [map_one, ← Subgroup.mem_bot, ← TauCeti.pPowerRootsOfUnity_eq_bot p K,
    TauCeti.mem_pPowerRootsOfUnity_iff]
  exact ⟨n, by rw [← map_pow, map_eq_one_iff u u.injective]; exact Subtype.ext hn⟩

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
  obtain ⟨a, rfl⟩ := ProjGenLinGroup.mk_surjective g
  obtain ⟨μ, hpow⟩ := ProjGenLinGroup.exists_sub_scalar_pow_pow_eq_zero_of_mk_pow_pow_eq_one hn
  have hdet := congrArg Matrix.det hpow
  rw [det_pow, det_zero, pow_eq_zero_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)] at hdet
  obtain ⟨v, hv, hav⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [sub_mulVec, sub_eq_zero] at hav
  obtain ⟨x, hx⟩ := (equivProjectivization K).surjective (Projectivization.mk K v hv)
  refine ⟨x, (equivProjectivization K).injective ?_⟩
  rw [pglMk_smul, equivProjectivization_smul, hx]
  refine TauCeti.Projectivization.smul_mk_eq_mk_of_smul_eq_smul hv hv (c := μ) (hav.trans ?_)
  ext i
  simp [scalar_apply, mulVec_diagonal]

omit [DecidableEq K] in
private theorem discr_eq_zero_of_mem (hH : IsPGroup p H) {a : GL (Fin 2) K}
    (ha : ProjGenLinGroup.mk a ∈ H) : a.val.discr = 0 := by
  obtain ⟨n, hn⟩ := hH.exists_pow_pow_eq_one_map H.subtype ⟨_, ha⟩
  exact ProjGenLinGroup.discr_eq_zero_of_mk_pow_pow_eq_one hn

-- For upper triangular A with equal diagonal entries, the discriminants of B, AB
-- and A²B force the lower left entry of B to vanish, even in characteristic two.
omit [DecidableEq K] in
private theorem lowerLeft_eq_zero {a b : GL (Fin 2) K} (ha : a 1 0 = 0)
    (hd : a 0 0 = a 1 1) (hu : a 0 1 ≠ 0) (hb : b.val.discr = 0)
    (h₁ : (a.val * b.val).discr = 0) (h₂ : (a.val * (a.val * b.val)).discr = 0) :
    b 1 0 = 0 := by
  have hn := GeneralLinearGroup.d_ne_zero_of_c_eq_zero ha
  simp only [discr_fin_two, det_mul, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    det_fin_two, ha, hd, zero_mul, mul_zero, zero_add, sub_zero] at hb h₁ h₂
  by_cases h : (2 : K) = 0
  · have he : (a 0 1 * b 1 0) ^ 2 = 0 := by
      linear_combination h₁ - (a 1 1) ^ 2 * hb - a 1 1 * a 0 1 * b 1 0 * (b 0 0 + b 1 1) * h
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp he)).resolve_left hu
  have he : 2 * (a 1 1) ^ 2 * (a 0 1 * b 1 0) ^ 2 = 0 := by
    linear_combination h₂ - 2 * (a 1 1) ^ 2 * h₁ + (a 1 1) ^ 4 * hb
  simpa [h, hn, hu] using he

private theorem smul_infty_of_isPGroup (hH : IsPGroup p H) {z g : PGL(2, K)}
    (hzH : z ∈ H) (hz : z ≠ 1) (hx : z • (∞ : OnePoint K) = ∞) (hg : g ∈ H) :
    g • (∞ : OnePoint K) = ∞ := by
  obtain ⟨a, rfl⟩ := ProjGenLinGroup.mk_surjective z
  obtain ⟨b, rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [pglMk_smul, smul_infty_eq_self_iff] at hx ⊢
  rw [Ne, ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hz
  obtain ⟨hd, hu⟩ := (Matrix.isParabolic_iff_of_upperTriangular hx).mp
    ⟨hz, discr_eq_zero_of_mem hH hzH⟩
  exact lowerLeft_eq_zero hx hd hu (discr_eq_zero_of_mem hH hg)
    (discr_eq_zero_of_mem hH (a := a * b) (by rw [map_mul]; exact H.mul_mem hzH hg))
    (discr_eq_zero_of_mem hH (a := a * (a * b))
      (by rw [map_mul, map_mul]; exact H.mul_mem hzH (H.mul_mem hzH hg)))

/-- Over a perfect field of characteristic `p`, a nontrivial `p`-subgroup
of `PGL₂` has a unique common fixed point on the projective line. -/
theorem IsPGroup.existsUnique_mem_fixedPoints_onePoint (hH : IsPGroup p H)
    (hne : H ≠ ⊥) : ∃! x : OnePoint K, x ∈ fixedPoints H (OnePoint K) := by
  obtain ⟨⟨z, hzH⟩, hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hz' : z ≠ 1 := fun h ↦ hz (Subtype.ext h)
  obtain ⟨n, hn⟩ := hH.exists_pow_pow_eq_one_map H.subtype ⟨z, hzH⟩
  have hu := ProjGenLinGroup.subsingleton_fixedBy_of_pow_pow_eq_one hz' hn
  obtain ⟨x, hfix⟩ := ProjGenLinGroup.exists_smul_eq_self_of_pow_pow_eq_one hn
  refine ⟨x, mem_fixedPoints.mpr fun g ↦ ?_, fun y hy ↦ hu (hy ⟨z, hzH⟩) hfix⟩
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq PSL(2, K) x (∞ : OnePoint K)
  let a := ProjectiveSpecialLinearGroup.toPGL b
  have ha : a • x = ∞ := by rw [ProjectiveSpecialLinearGroup.toPGL_smul, hb]
  let c := MulAut.conj a
  have h := smul_infty_of_isPGroup (hH.map c.toMonoidHom) (mem_map_of_mem c.toMonoidHom hzH)
    ((map_ne_one_iff c c.injective).mpr hz') (by
      simpa [c, MulAut.conj_apply, mul_smul, ← ha] using (hfix : z • x = x))
    (mem_map_of_mem c.toMonoidHom g.property)
  rw [Subgroup.smul_def]
  simpa [c, MulAut.conj_apply, mul_smul, ← ha] using h

/-- Over a perfect field of characteristic `p`, if a subgroup `H` of `PGL₂` has a
nontrivial normal `p`-subgroup, then `H` fixes exactly one point of the projective line. -/
theorem Subgroup.existsUnique_mem_fixedPoints_onePoint_of_normal (N : Subgroup H)
    [N.Normal] (hN : IsPGroup p N) (hne : N ≠ ⊥) :
    ∃! x : OnePoint K, x ∈ fixedPoints H (OnePoint K) := by
  have hfix : ∃! x : OnePoint K, x ∈ fixedPoints N (OnePoint K) := by
    simpa using (hN.map H.subtype).existsUnique_mem_fixedPoints_onePoint
      ((N.map_eq_bot_iff_of_injective H.subtype_injective).not.mpr hne)
  obtain ⟨x, hx, hu⟩ := hfix
  exact ⟨x, fun g ↦ hu _ (smul_mem_fixedPoints_of_normal g hx), fun y hy ↦ hu y fun n ↦ hy n⟩

/-- Over a perfect field of characteristic `p`, a projective subgroup with a nontrivial
Sylow `p`-subgroup fixes a point exactly when that Sylow subgroup is normal. For finite `H`,
apply this to `P.ne_bot_of_dvd_card hd` given `hd : p ∣ Nat.card H`. -/
theorem Sylow.normal_iff_nonempty_fixedPoints_onePoint (P : Sylow p H)
    (hP : P.toSubgroup ≠ ⊥) :
    P.toSubgroup.Normal ↔ (fixedPoints H (OnePoint K)).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hx⟩ ↦ P.normal_of_mem_fixedPoints_onePoint hx⟩
  exact (existsUnique_mem_fixedPoints_onePoint_of_normal P.toSubgroup P.isPGroup hP).exists

end

namespace MonoidHom

variable {G : Type*} [Group G] {ρ : G →* GL (Fin 2) K}

/-- A two-dimensional representation has an invariant line exactly when its projective
image fixes a point of the projective line. -/
theorem hasInvariantLine_iff_nonempty_fixedPoints_onePoint [DecidableEq K] :
    ρ.HasInvariantLine ↔ (fixedPoints ρ.projectiveImage (OnePoint K)).Nonempty := by
  rw [hasInvariantLine_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨x, hx⟩ := (equivProjectivization K).surjective (Projectivization.mk K v hv)
    refine ⟨x, fun g ↦ (equivProjectivization K).injective ?_⟩
    obtain ⟨u, hu⟩ := ρ.mem_projectiveImage.mp g.property
    obtain ⟨c, hc⟩ := h u
    rw [Subgroup.smul_def, ← hu, pglMk_smul, equivProjectivization_smul, hx]
    exact TauCeti.Projectivization.smul_mk_eq_mk_of_smul_eq_smul hv hv (c := c) hc
  · rintro ⟨x, hx⟩
    let L := equivProjectivization K x
    refine ⟨L.rep, L.rep_ne_zero, fun g ↦ ?_⟩
    have he := congrArg (equivProjectivization K) (hx ⟨_, ρ.mk_mem_projectiveImage g⟩)
    rw [Subgroup.smul_def, Subgroup.coe_mk, pglMk_smul, equivProjectivization_smul,
      ← (equivProjectivization K x).mk_rep, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff'] at he
    obtain ⟨c, hc⟩ := he
    exact ⟨c, hc.symm⟩

variable [PerfectRing K p]

/-- Over a perfect field of characteristic `p`, a representation whose projective image
normalizes a nontrivial `p`-subgroup of `PGL(2, K)` has an invariant line. -/
theorem hasInvariantLine_of_le_normalizer {Q : Subgroup PGL(2, K)} (hQ : IsPGroup p Q)
    (hQ₁ : Q ≠ ⊥) (hρ : ρ.projectiveImage ≤ Subgroup.normalizer Q) : ρ.HasInvariantLine := by
  classical
  obtain ⟨x, hx, hu⟩ := hQ.existsUnique_mem_fixedPoints_onePoint hQ₁
  refine hasInvariantLine_iff_nonempty_fixedPoints_onePoint.mpr ⟨x, fun g ↦ ?_⟩
  exact hu _ (TauCeti.smul_mem_fixedPoints_of_mem_normalizer (hρ g.property) hx)

/-- **The projective image of a two-dimensional representation without an invariant line has no
nontrivial normal `p`-subgroup**, over a perfect field of characteristic `p`. -/
theorem eq_bot_of_isPGroup_of_not_hasInvariantLine (hρ : ¬ ρ.HasInvariantLine)
    (N : Subgroup ρ.projectiveImage) [N.Normal] (hN : IsPGroup p N) : N = ⊥ := by
  by_contra hN₁
  refine hρ (hasInvariantLine_of_le_normalizer (Q := N.map ρ.projectiveImage.subtype)
    (hN.map _) ?_ ?_)
  · rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ ρ.projectiveImage.subtype_injective]
  · have := Subgroup.le_normalizer_map (H := N) ρ.projectiveImage.subtype
    rwa [Subgroup.normalizer_eq_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at this

/-- Over a perfect field of characteristic `p`, the projective image of a two-dimensional
representation without an invariant line is not isomorphic to any group with a nontrivial normal
`p`-subgroup. -/
theorem isEmpty_mulEquiv_of_isPGroup (hρ : ¬ ρ.HasInvariantLine) {H : Type*} [Group H]
    {N : Subgroup H} [N.Normal] (hN : IsPGroup p N) (hN₁ : N ≠ ⊥) :
    IsEmpty (ρ.projectiveImage ≃* H) := by
  refine ⟨fun e ↦ hN₁ ?_⟩
  rw [← Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective N,
    eq_bot_of_isPGroup_of_not_hasInvariantLine hρ (N.comap e.toMonoidHom)
      (hN.comap_of_injective _ e.injective), Subgroup.map_bot]

end MonoidHom
