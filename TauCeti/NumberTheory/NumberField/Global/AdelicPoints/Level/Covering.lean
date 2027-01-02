/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.ProperAction
public import TauCeti.Topology.Covering.IsFiniteCover
public import Mathlib.Topology.Covering.Quotient
import TauCeti.GroupTheory.DoubleCoset.Refinement
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.Group.Quotient.Covering
import TauCeti.Topology.Algebra.Group.Quotient.MapComap
import TauCeti.Topology.Covering.Equivariant
import TauCeti.Topology.Covering.Quotient

/-!
# Coverings between level quotients

Let `G = Spec H` be an affine group of finite type over a number field `K`, let `U' ≤ U` be levels
in `G(𝔸_{K,f})`, with `U` compact and `U'` open, and let `K_∞` be a subgroup of `G(K_∞)`. The level
map `X_{U'} → X_U` between the level quotients `X_U = G(K)\G(𝔸_K)/K_∞U` is proper for every `K_∞`
(`TauCeti.AdelicPoints.LevelQuotient.isProperMap_levelMap`). This file shows that it is a finite
covering map of degree `[U : U']`, and a principal `U/U'`-covering when `U'` is normal in `U`, under
two conditions.

* The arithmetic groups `Γ_{x,U} = G(K) ∩ x U x⁻¹` are torsion free. This holds when `U` is neat
  (`TauCeti.AdelicPoints.IsNeatLevel.isMulTorsionFree`). As the rational stabilizers of the points
  of `G(𝔸_K)/K_∞U` are finite subgroups of these groups, `G(K)` then acts freely.
* `K_∞` is closed, `K_∞ ∩ G(𝔸_K)^1` is compact, and `K_∞` and `G(𝔸_K)^1` generate `G(𝔸_K)`. Then
  `G(K)` acts properly discontinuously on `G(𝔸_K)/K_∞U`
  (`TauCeti.AdelicPoints.properlyDiscontinuousSMul_quotient_levelSubgroup`). For `G` connected
  reductive, let `A_G` be the largest `ℚ`-split torus in the centre of `Res_{K/ℚ} G`. A subgroup
  `K_∞` which contains the identity component `A_G(ℝ)^0` and is compact modulo it is an example, by
  `TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.SplitComponent`.

The projection `G(𝔸_K)/K_∞U' → G(𝔸_K)/K_∞U` is a local homeomorphism, and the level map is the map
it induces on the orbit spaces of `G(K)`. So the level map is a local homeomorphism as soon as the
orbit projection of `G(K)` on `G(𝔸_K)/K_∞U` is a quotient covering map. It is then a principal
covering if `U'` is normal in `U`, and a finite covering if `U'` has finite index in `U`, as
`X_{U'}` is a quotient of the principal covering for the normal core of `U'` in `U`. The orbit
projection is a quotient covering map if `G(K)` acts properly discontinuously and the arithmetic
groups `Γ_{x,U}` are torsion free. Neither the compactness of `U` nor the closedness of `K_∞` is
needed for these statements.

The generation condition cannot be dropped: over
`K = ℚ(√2)` there are levels `U' ≤ U` of `𝔾ₘ` with `U` neat, and a discrete `K_∞` meeting
`G(𝔸_K)^1` trivially, for which `X_{U'} → X_U` is not a covering map. The degree and the freeness of
the action of `U/U'` do not need it: they only need that `G(K)` acts freely on `G(𝔸_K)/K_∞U`.

## Main declarations

* `TauCeti.AdelicPoints.LevelQuotient.isProperMap_levelMap`: level maps are proper for `U` compact.
  `TauCeti.AdelicPoints.LevelQuotient.isProperMap_levelMap_of_compactSpace_quotient` assumes only
  that `U/U'` is compact.
* `TauCeti.AdelicPoints.stabilizer_quotientGroup_mk_levelSubgroup_eq_bot`,
  `TauCeti.AdelicPoints.isCancelSMul_quotient_levelSubgroup`: `G(K)` acts freely on `G(𝔸_K)/K_∞U`
  when `U` and `K_∞ ∩ G(𝔸_K)^1` are compact and the arithmetic groups of `U` are torsion free.
  Instead of the two compactness conditions one can assume proper discontinuity
  (`TauCeti.AdelicPoints.isCancelSMul_quotient_levelSubgroup_of_properlyDiscontinuousSMul`).
* `isQuotientCoveringMap_quotientMk_levelSubgroup_of_properlyDiscontinuousSMul` (in the namespace
  `TauCeti.AdelicPoints`): the orbit projection of `G(K)` on `G(𝔸_K)/K_∞U` is a quotient covering
  map if the action is properly discontinuous and the arithmetic groups of `U` are torsion free.
* `TauCeti.AdelicPoints.LevelQuotient.isLocalHomeomorph_levelMap_of_isQuotientCoveringMap`,
  `TauCeti.AdelicPoints.LevelQuotient.isLocalHomeomorph_levelMap_of_properlyDiscontinuousSMul`: the
  level map is a local homeomorphism.
* `TauCeti.AdelicPoints.LevelQuotient.isFiniteCover_levelMap_of_isQuotientCoveringMap`,
  `TauCeti.AdelicPoints.LevelQuotient.isFiniteCover_levelMap_of_properlyDiscontinuousSMul` and
  `TauCeti.AdelicPoints.LevelQuotient.isFiniteCover_levelMap`: the level map is a finite covering.
* `TauCeti.AdelicPoints.LevelQuotient.natCard_preimage_levelMap`: the `Nat.card` of its fibres is
  `U'.relIndex U`, when `U` and `K_∞ ∩ G(𝔸_K)^1` are compact and the arithmetic groups of `U` are
  torsion free. For `U'` of finite index this is the number of points; for infinite index both sides
  are `0` by convention. The same holds if `G(K)` acts freely
  (`TauCeti.AdelicPoints.LevelQuotient.natCard_preimage_levelMap_of_isCancelSMul`), and if it acts
  properly discontinuously and the arithmetic groups of `U` are torsion free
  (`TauCeti.AdelicPoints.LevelQuotient.natCard_preimage_levelMap_of_properlyDiscontinuousSMul`).
* `TauCeti.AdelicPoints.LevelQuotient.mulActionQuotientSubgroupOf`: the action of `U/U'` on
  `X_{U'}` for `U'` normal in `U`, by `[u] • [x] = [x u⁻¹]`. Its orbits are the fibres of the level
  map (`TauCeti.AdelicPoints.LevelQuotient.levelMap_eq_levelMap_iff_mem_orbit`), and it is free when
  `G(K)` acts freely
  (`TauCeti.AdelicPoints.LevelQuotient.isCancelSMul_quotientSubgroupOf_of_isCancelSMul`).
* `TauCeti.AdelicPoints.LevelQuotient.isQuotientCoveringMap_levelMap_of_isQuotientCoveringMap`,
  `TauCeti.AdelicPoints.LevelQuotient.isQuotientCoveringMap_levelMap_of_properlyDiscontinuousSMul`
  and `TauCeti.AdelicPoints.LevelQuotient.isQuotientCoveringMap_levelMap`:
  the level map is a principal covering for this action.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, pp. 57–58.
* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §2, p. 13.
-/

public section

open IsDedekindDomain NumberField MulAction Topology

namespace TauCeti.AdelicPoints

namespace LevelQuotient

section General

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]
  {U U' : Subgroup (FiniteAdelicPoints R K H)} {Kinf : Subgroup (InfinitePoints K H)}

/-- The projection `G(𝔸_K)/K_∞U' → G(𝔸_K)/K_∞U` is proper if `U/U'` is compact. -/
private theorem isProperMap_quotientMapOfLE_levelSubgroup (h : U' ≤ U)
    [CompactSpace (U ⧸ U'.subgroupOf U)] (Kinf : Subgroup (InfinitePoints K H)) :
    IsProperMap (Subgroup.quotientMapOfLE (levelSubgroup_mono h (le_refl Kinf))) := by
  -- The coset space `K_∞U/K_∞U'` is the image of the compact space `U/U'`.
  let f : U →* levelSubgroup U Kinf :=
    ((finiteEmbed R K H).comp U.subtype).codRestrict _ fun u ↦ by simp [Kinf.one_mem]
  have hf : Continuous f := (continuous_finiteEmbed.comp continuous_subtypeVal).subtype_mk _
  have hfu (u : U) : (f u : AdelicPoints R K H) = finiteEmbed R K H u :=
    congrArg Subtype.val (MonoidHom.codRestrict_apply _ _ _ u)
  have hcomap : ((levelSubgroup U' Kinf).subgroupOf (levelSubgroup U Kinf)).comap f =
      U'.subgroupOf U := by
    ext u
    simp [hfu, Subgroup.mem_subgroupOf, Kinf.one_mem]
  have : CompactSpace
      (U ⧸ ((levelSubgroup U' Kinf).subgroupOf (levelSubgroup U Kinf)).comap f) := by
    rwa [hcomap]
  have : CompactSpace (levelSubgroup U Kinf ⧸
      (levelSubgroup U' Kinf).subgroupOf (levelSubgroup U Kinf)) := by
    refine Function.Surjective.compactSpace (f := QuotientGroup.mapComap f _)
      (QuotientGroup.continuous_mapComap hf _) (QuotientGroup.mk_surjective.forall.2 fun x ↦
        ⟨((⟨_, (mem_levelSubgroup_iff.1 x.property).2⟩ : U) : U ⧸ _), ?_⟩)
    rw [QuotientGroup.mapComap_mk, QuotientGroup.eq]
    simpa [Subgroup.mem_subgroupOf, hfu, U'.one_mem] using (mem_levelSubgroup_iff.1 x.property).1
  exact Subgroup.isProperMap_quotientMapOfLE (levelSubgroup_mono h le_rfl)

/-- **Level maps are proper if `U/U'` is compact**, for a fixed archimedean level. Neither `U` nor
`U'` need be compact. -/
theorem isProperMap_levelMap_of_compactSpace_quotient (h : U' ≤ U)
    [CompactSpace (U ⧸ U'.subgroupOf U)] (Kinf : Subgroup (InfinitePoints K H)) :
    IsProperMap (levelMap h (le_refl Kinf) (R := R)) := by
  rw [levelMap_eq_comp_orbitRelQuotientMap]
  exact (orbitRelQuotientHomeomorph U Kinf).symm.isProperMap.comp
    ((MulActionHom.isProperMap_orbitRelQuotientMap _
      (by simpa using isProperMap_quotientMapOfLE_levelSubgroup h Kinf)
      Function.surjective_id).comp (orbitRelQuotientHomeomorph U' Kinf).isProperMap)

/-- **Level maps are proper**, for a compact level `U` and a fixed archimedean level. The smaller
level `U'` is arbitrary. -/
theorem isProperMap_levelMap (h : U' ≤ U) (hU : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (Kinf : Subgroup (InfinitePoints K H)) :
    IsProperMap (levelMap h (le_refl Kinf) (R := R)) :=
  have := isCompact_iff_compactSpace.1 hU
  isProperMap_levelMap_of_compactSpace_quotient h Kinf

/-! ### The action of `U/U'` -/

/-- **The fibres of the level map**: two classes in `X_{U'}` have the same image in `X_U` exactly
when they differ by the right translation by an element of `U`. -/
theorem levelMap_mk_eq_levelMap_mk_iff (h : U' ≤ U) {x y : AdelicPoints R K H} :
    levelMap h (le_refl Kinf) (mk U' Kinf x) = levelMap h le_rfl (mk U' Kinf y) ↔
      ∃ u ∈ U, mk U' Kinf x = mk U' Kinf (y * finiteEmbed R K H u) := by
  rw [levelMap_mk h le_rfl y, mk_def U, levelMap_def, DoubleCoset.quotientMapOfLERight_eq_mk_iff]
  simp only [← mk_def]
  constructor
  · rintro ⟨k, hk, hxy⟩
    -- Only the finite component of `k` matters, as `K_∞` is the same at both levels.
    refine ⟨finiteProjection R K H k, (mem_levelSubgroup_iff.1 hk).2, hxy.trans ?_⟩
    refine (mk_mul_of_mem (k := k⁻¹ * finiteEmbed R K H (finiteProjection R K H k)) ?_).symm.trans
      (by simp [mul_assoc])
    simpa [U'.one_mem] using (mem_levelSubgroup_iff.1 hk).1
  · rintro ⟨u, hu, hxy⟩
    exact ⟨finiteEmbed R K H u, by simp [hu, Kinf.one_mem], hxy⟩

/-- An element of `U` normalizes a level `U' ≤ U` which is normal in `U`. -/
private theorem mem_iff_of_normal (h : U' ≤ U) [(U'.subgroupOf U).Normal] (u : U)
    (v : FiniteAdelicPoints R K H) :
    v ∈ U' ↔ (((u⁻¹ : U) : FiniteAdelicPoints R K H))⁻¹ * v * (u⁻¹ : U) ∈ U' := by
  simpa using Subgroup.mem_normalizer_iff.1
    ((Subgroup.normal_subgroupOf_iff_le_normalizer h).1 inferInstance u.property) v

variable (Kinf) in
/-- The elements of `U` act on `X_{U'}`, for `U'` normal in `U`, by the Hecke translations
`[x] ↦ [x u⁻¹]`. -/
private noncomputable def translateHom (h : U' ≤ U) [(U'.subgroupOf U).Normal] :
    U →* Equiv.Perm (LevelQuotient U' Kinf) where
  toFun u := (translate (Kinf := Kinf) _ (mem_iff_of_normal h u)).toEquiv
  map_one' := by
    ext q
    obtain ⟨x, rfl⟩ := mk_surjective _ _ q
    simp
  map_mul' u v := by
    ext q
    obtain ⟨x, rfl⟩ := mk_surjective _ _ q
    simp [mul_assoc]

private theorem translateHom_apply (h : U' ≤ U) [(U'.subgroupOf U).Normal] (u : U)
    (q : LevelQuotient U' Kinf) :
    translateHom Kinf h u q = translate _ (mem_iff_of_normal h u) q :=
  rfl

variable (Kinf) in
/-- **The action of `U/U'` on `X_{U'}`**, for a level `U'` normal in `U`: the class of `u ∈ U` sends
`[x]` to `[x u⁻¹]`. It is a left action, so it is the right translation action of `U/U'` composed
with inversion. -/
@[instance_reducible]
noncomputable def mulActionQuotientSubgroupOf (h : U' ≤ U) [(U'.subgroupOf U).Normal] :
    MulAction (U ⧸ U'.subgroupOf U) (LevelQuotient U' Kinf) :=
  MulAction.compHom _ <| QuotientGroup.lift (U'.subgroupOf U) (translateHom Kinf h) fun u hu ↦ by
    rw [MonoidHom.mem_ker]
    ext q
    obtain ⟨x, rfl⟩ := mk_surjective _ _ q
    simpa [translateHom_apply] using
      mk_mul_finiteEmbed_of_mem (U'.inv_mem (Subgroup.mem_subgroupOf.1 hu))

/-- The class of `u ∈ U` acts on `X_{U'}` as the Hecke translation by `u⁻¹`. -/
private theorem quotientGroup_mk_smul_eq_translate (h : U' ≤ U) [(U'.subgroupOf U).Normal] (u : U)
    (q : LevelQuotient U' Kinf) :
    letI := mulActionQuotientSubgroupOf Kinf h
    (u : U ⧸ U'.subgroupOf U) • q = translate _ (mem_iff_of_normal h u) q := by
  let := mulActionQuotientSubgroupOf Kinf h
  rw [MulAction.compHom_smul_def, QuotientGroup.lift_mk, Equiv.Perm.smul_def, translateHom_apply]

/-- The class of `u ∈ U` sends the class of `x` in `X_{U'}` to the class of `x u⁻¹`. -/
@[simp]
theorem quotientGroup_mk_smul_mk (h : U' ≤ U) [(U'.subgroupOf U).Normal] (u : U)
    (x : AdelicPoints R K H) :
    letI := mulActionQuotientSubgroupOf Kinf h
    (u : U ⧸ U'.subgroupOf U) • mk U' Kinf x =
      mk U' Kinf (x * (finiteEmbed R K H u)⁻¹) := by
  rw [quotientGroup_mk_smul_eq_translate, translate_mk]
  simp

/-- `U/U'` acts on `X_{U'}` by homeomorphisms. -/
theorem continuousConstSMul_quotientSubgroupOf (h : U' ≤ U) [(U'.subgroupOf U).Normal] :
    letI := mulActionQuotientSubgroupOf Kinf h
    ContinuousConstSMul (U ⧸ U'.subgroupOf U) (LevelQuotient U' Kinf) := by
  let := mulActionQuotientSubgroupOf Kinf h
  refine ⟨QuotientGroup.mk_surjective.forall.2 fun u ↦ ?_⟩
  simp only [quotientGroup_mk_smul_eq_translate]
  exact (translate _ (mem_iff_of_normal h u)).continuous

/-- **The fibres of the level map are the orbits of `U/U'`**, for a level `U'` normal in `U`: the
group `U/U'` acts transitively on each fibre of `X_{U'} → X_U`. -/
theorem levelMap_eq_levelMap_iff_mem_orbit (h : U' ≤ U) [(U'.subgroupOf U).Normal]
    {p q : LevelQuotient U' Kinf} :
    letI := mulActionQuotientSubgroupOf Kinf h
    levelMap h (le_refl Kinf) p = levelMap h le_rfl q ↔ p ∈ orbit (U ⧸ U'.subgroupOf U) q := by
  let := mulActionQuotientSubgroupOf Kinf h
  obtain ⟨x, rfl⟩ := mk_surjective _ _ p
  obtain ⟨y, rfl⟩ := mk_surjective _ _ q
  rw [levelMap_mk_eq_levelMap_mk_iff, mem_orbit_iff, QuotientGroup.mk_surjective.exists]
  constructor
  · rintro ⟨u, hu, hxy⟩
    exact ⟨⟨u, hu⟩⁻¹, by rw [quotientGroup_mk_smul_mk, hxy]; simp⟩
  · rintro ⟨u, hu⟩
    exact ⟨(u : FiniteAdelicPoints R K H)⁻¹, U.inv_mem u.property, by
      rw [← hu, quotientGroup_mk_smul_mk, map_inv]⟩

/-! ### Free actions of the rational points -/

/-- **The degree of the level map is `[U : U']`** if the rational points act freely on
`G(𝔸_K)/K_∞U`: the `Nat.card` of every fibre of `X_{U'} → X_U` is `U'.relIndex U`. For `U'` of
finite index in `U` this is the number of points of the fibre. If the index is infinite, then so are
the fibres, and both sides are `0` by convention. -/
theorem natCard_preimage_levelMap_of_isCancelSMul (h : U' ≤ U)
    [IsCancelSMul (WithConv (H →ₐ[K] K)) (AdelicPoints R K H ⧸ levelSubgroup U Kinf)]
    (q : LevelQuotient U Kinf) :
    Nat.card (levelMap h (le_refl Kinf) ⁻¹' {q}) = U'.relIndex U := by
  obtain ⟨x, rfl⟩ := mk_surjective U Kinf q
  rw [← relIndex_levelSubgroup U U' Kinf, levelMap_def, mk_def]
  refine DoubleCoset.natCard_fiber_quotientMapOfLERight_of_le_normalCore _
    (levelSubgroup_mono h le_rfl) x ?_
  -- The stabilizer of `x K_∞U` in the image of `G(K)` is trivial, hence so is its conjugate
  -- `K_∞U ∩ x⁻¹ G(K) x`.
  have hst : (stabilizer (AdelicPoints R K H)
      (x : AdelicPoints R K H ⧸ levelSubgroup U Kinf)).comap (diagonal R K H) = ⊥ := by
    rw [← isCancelSMul_iff_stabilizer_eq_bot.1 ‹_› (x : AdelicPoints R K H ⧸ levelSubgroup U Kinf)]
    ext γ
    rw [Subgroup.mem_comap, mem_stabilizer_iff, mem_stabilizer_iff, rational_smul_quotientGroup_mk,
      Quotient.smul_coe, smul_eq_mul]
  have hs := ((diagonal R K H).comap_stabilizer_eq_ker_iff _).1
    (hst.trans (eq_bot_iff.2 (hst ▸ Subgroup.ker_le_comap _ _)).symm)
  rw [stabilizer_eq_mackeySubgroup_subgroupOf, Subgroup.subgroupOf_eq_bot, disjoint_iff,
    inf_eq_left.2 mackeySubgroup_le_right] at hs
  have hc := natCard_mackeySubgroup_inv_subgroupOf (diagonal R K H).range (levelSubgroup U Kinf) x
  rw [hs, Subgroup.card_bot] at hc
  exact (Subgroup.eq_bot_of_card_eq _ hc).le.trans bot_le

/-- **If the rational points act freely on `G(𝔸_K)/K_∞U`, then `U/U'` acts freely on `X_{U'}`**, for
`U'` normal in `U`. -/
theorem isCancelSMul_quotientSubgroupOf_of_isCancelSMul
    (h : U' ≤ U) [(U'.subgroupOf U).Normal] [IsCancelSMul (WithConv (H →ₐ[K] K))
      (AdelicPoints R K H ⧸ levelSubgroup U Kinf)] :
    letI := mulActionQuotientSubgroupOf Kinf h
    IsCancelSMul (U ⧸ U'.subgroupOf U) (LevelQuotient U' Kinf) := by
  let := mulActionQuotientSubgroupOf Kinf h
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun g q hq ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  rw [quotientGroup_mk_smul_mk, mk_eq_mk_iff] at hq
  obtain ⟨γ, k, hk, hx⟩ := hq
  -- The rational point `γ` fixes the coset `x K_∞U`, so it is trivial and `u⁻¹ k = 1`.
  have hγk : x⁻¹ * diagonal R K H γ * x =
      k⁻¹ * finiteEmbed R K H u := by
    rw [← mul_inv_eq_iff_eq_mul, eq_inv_iff_mul_eq_one]
    simpa only [mul_assoc, inv_mul_eq_one] using hx
  have hγ : γ = 1 := by
    rw [← Subgroup.mem_bot, ← isCancelSMul_iff_stabilizer_eq_bot.1 ‹_›
      (x : AdelicPoints R K H ⧸ levelSubgroup U Kinf), mem_stabilizer_quotientGroup_mk_iff, hγk]
    exact mul_mem (inv_mem (levelSubgroup_mono h le_rfl hk)) (by simp [Kinf.one_mem])
  rw [hγ, map_one, mul_one, inv_mul_cancel, eq_comm, inv_mul_eq_one] at hγk
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  simpa [hγk] using (mem_levelSubgroup_iff.1 hk).2

/-! ### Coverings -/

/-- **Level maps are local homeomorphisms** if `U'` is open and the orbit projection of the rational
points on `G(𝔸_K)/K_∞U` is a quotient covering map. -/
theorem isLocalHomeomorph_levelMap_of_isQuotientCoveringMap (h : U' ≤ U)
    (hU' : IsOpen (U' : Set (FiniteAdelicPoints R K H)))
    (hq : IsQuotientCoveringMap (Quotient.mk (orbitRel (WithConv (H →ₐ[K] K))
      (AdelicPoints R K H ⧸ levelSubgroup U Kinf))) (WithConv (H →ₐ[K] K))) :
    IsLocalHomeomorph (levelMap h (le_refl Kinf) (R := R)) := by
  have hlocal : IsLocalHomeomorph
      (Subgroup.quotientMapOfLE (levelSubgroup_mono h (le_refl Kinf))) := by
    refine Subgroup.isLocalHomeomorph_quotientMapOfLE (levelSubgroup_mono h le_rfl) ?_
    convert hU'.preimage (continuous_finiteProjection.comp continuous_subtypeVal)
    ext x
    simp [Subgroup.mem_subgroupOf, (mem_levelSubgroup_iff.1 x.property).1]
  rw [levelMap_eq_comp_orbitRelQuotientMap]
  have := (Subgroup.quotientMapOfLEMulActionHom (WithConv (H →ₐ[K] K))
    (levelSubgroup_mono h le_rfl)).isLocalHomeomorph_orbitRelQuotientMap (by simpa using hlocal) hq
  exact (orbitRelQuotientHomeomorph U Kinf).symm.isLocalHomeomorph.comp
    (this.comp (orbitRelQuotientHomeomorph U' Kinf).isLocalHomeomorph)

/-- **Level maps are principal coverings at normal levels** if `U'` is open and the orbit projection
of the rational points on `G(𝔸_K)/K_∞U` is a quotient covering map: if `U'` is normal in `U`, then
`X_{U'} → X_U` is a principal covering for the group `U/U'`, which can be infinite. -/
theorem isQuotientCoveringMap_levelMap_of_isQuotientCoveringMap (h : U' ≤ U)
    [(U'.subgroupOf U).Normal] (hU' : IsOpen (U' : Set (FiniteAdelicPoints R K H)))
    (hq : IsQuotientCoveringMap (Quotient.mk (orbitRel (WithConv (H →ₐ[K] K))
      (AdelicPoints R K H ⧸ levelSubgroup U Kinf))) (WithConv (H →ₐ[K] K))) :
    letI := mulActionQuotientSubgroupOf Kinf h
    IsQuotientCoveringMap (levelMap h (le_refl Kinf) (R := R)) (U ⧸ U'.subgroupOf U) := by
  let := mulActionQuotientSubgroupOf Kinf h
  have := hq.isCancelSMul
  have := isCancelSMul_quotientSubgroupOf_of_isCancelSMul (Kinf := Kinf) h
  have := continuousConstSMul_quotientSubgroupOf (Kinf := Kinf) h
  have hqm := (isOpenQuotientMap_levelMap h (le_refl Kinf) (R := R)).isQuotientMap
  exact hqm.isQuotientCoveringMap_of_isLocallyInjective
    (isLocalHomeomorph_levelMap_of_isQuotientCoveringMap h hU' hq).isLocallyInjective
    (levelMap_eq_levelMap_iff_mem_orbit h)

/-- For levels `V ≤ U' ≤ U` with `V` normal in `U`, the fibres of `X_V → X_{U'}` are the orbits of
the image of `U'` in `U/V`. -/
private theorem levelMap_eq_levelMap_iff_mem_orbit_map {V : Subgroup (FiniteAdelicPoints R K H)}
    (hV : V ≤ U') (h : U' ≤ U) [(V.subgroupOf U).Normal] {p q : LevelQuotient V Kinf} :
    letI := mulActionQuotientSubgroupOf Kinf (hV.trans h)
    levelMap hV (le_refl Kinf) p = levelMap hV le_rfl q ↔
      p ∈ orbit ((U'.subgroupOf U).map (QuotientGroup.mk' (V.subgroupOf U))) q := by
  let := mulActionQuotientSubgroupOf Kinf (hV.trans h)
  obtain ⟨x, rfl⟩ := mk_surjective _ _ p
  obtain ⟨y, rfl⟩ := mk_surjective _ _ q
  rw [levelMap_mk_eq_levelMap_mk_iff, mem_orbit_iff]
  constructor
  · rintro ⟨u, hu, hxy⟩
    refine ⟨⟨_, Subgroup.mem_map_of_mem _
      (Subgroup.mem_subgroupOf.2 (U'.inv_mem hu) : (⟨u, h hu⟩⁻¹ : U) ∈ U'.subgroupOf U)⟩, ?_⟩
    rw [Subgroup.mk_smul, QuotientGroup.mk'_apply, quotientGroup_mk_smul_mk, hxy]
    simp
  · rintro ⟨⟨g, hg⟩, hxy⟩
    obtain ⟨u, hu, hug⟩ := Subgroup.mem_map.1 hg
    refine ⟨_, U'.inv_mem (Subgroup.mem_subgroupOf.1 hu), ?_⟩
    rw [← hxy, Subgroup.mk_smul, ← hug, QuotientGroup.mk'_apply, quotientGroup_mk_smul_mk, map_inv]

/-- **Level maps are finite coverings** if `U'` is open and of finite index in `U` and the orbit
projection of the rational points on `G(𝔸_K)/K_∞U` is a quotient covering map. -/
theorem isFiniteCover_levelMap_of_isQuotientCoveringMap (h : U' ≤ U) [U'.IsFiniteRelIndex U]
    (hU' : IsOpen (U' : Set (FiniteAdelicPoints R K H)))
    (hq : IsQuotientCoveringMap (Quotient.mk (orbitRel (WithConv (H →ₐ[K] K))
      (AdelicPoints R K H ⧸ levelSubgroup U Kinf))) (WithConv (H →ₐ[K] K))) :
    IsFiniteCover (levelMap h (le_refl Kinf) (R := R)) := by
  -- For the normal core `V` of `U'` in `U`, the map `X_V → X_U` is a principal covering, and
  -- `X_{U'}` is the quotient of `X_V` by the subgroup `U'/V` of `U/V`.
  let V := (U'.subgroupOf U).normalCore.map U.subtype
  have hVU' : V ≤ U' := Subgroup.map_le_iff_le_comap.2 (U'.subgroupOf U).normalCore_le
  have hV : V.subgroupOf U = (U'.subgroupOf U).normalCore :=
    Subgroup.comap_map_eq_self_of_injective U.subtype_injective _
  have : (V.subgroupOf U).Normal := hV ▸ inferInstance
  have hVo : IsOpen (V : Set (FiniteAdelicPoints R K H)) := by
    have : (Subgroup.normalizer (U'.subgroupOf U : Set U)).FiniteIndex :=
      Subgroup.finiteIndex_of_le Subgroup.le_normalizer
    exact (Subgroup.isOpen_mono h hU').isOpenMap_subtypeVal _
      (Subgroup.isOpen_normalCore (K := U'.subgroupOf U) (hU'.preimage continuous_subtypeVal))
  have hVq := isQuotientCoveringMap_levelMap_of_isQuotientCoveringMap (hVU'.trans h) hVo hq
  let := mulActionQuotientSubgroupOf Kinf (hVU'.trans h)
  have := hq.isCancelSMul
  refine ⟨hVq.isCoveringMap_of_comp
    (hVq.subgroup (isOpenQuotientMap_levelMap hVU' (le_refl Kinf)).isQuotientMap
      (levelMap_eq_levelMap_iff_mem_orbit_map hVU' h))
    (funext (levelMap_levelMap hVU' le_rfl h le_rfl)), levelMap_surjective _ _, fun q ↦ ?_⟩
  refine Nat.finite_of_card_ne_zero ?_
  rw [natCard_preimage_levelMap_of_isCancelSMul h q]
  exact Subgroup.IsFiniteRelIndex.relIndex_ne_zero

end General

end LevelQuotient

section FreeAction

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]
  {U U' : Subgroup (FiniteAdelicPoints R K H)} {Kinf : Subgroup (InfinitePoints K H)}

/-- A finite rational stabilizer of `x K_∞U` is trivial when the arithmetic group `Γ_{x_f,U}`, which
contains it, is torsion free. -/
private theorem stabilizer_quotientGroup_mk_levelSubgroup_eq_bot_of_finite {x : AdelicPoints R K H}
    (htf : IsMulTorsionFree (levelArithmetic (finiteProjection R K H x) U))
    [Finite (stabilizer (WithConv (H →ₐ[K] K)) (x : AdelicPoints R K H ⧸ levelSubgroup U Kinf))] :
    stabilizer (WithConv (H →ₐ[K] K)) (x : AdelicPoints R K H ⧸ levelSubgroup U Kinf) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun γ hγ ↦ ?_
  have h := (Subgroup.inclusion (stabilizer_quotientGroup_mk_levelSubgroup_le x)).isOfFinOrder
    (x := ⟨γ, hγ⟩) (isOfFinOrder_of_finite _)
  exact congrArg Subtype.val ((isOfFinOrder_iff_eq_one _).1 h)

/-- **If the rational points act properly discontinuously on `G(𝔸_K)/K_∞U` and the arithmetic groups
of `U` are torsion free, then the action is free.** -/
theorem isCancelSMul_quotient_levelSubgroup_of_properlyDiscontinuousSMul
    (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    [ProperlyDiscontinuousSMul (WithConv (H →ₐ[K] K))
      (AdelicPoints R K H ⧸ levelSubgroup U Kinf)] :
    IsCancelSMul (WithConv (H →ₐ[K] K)) (AdelicPoints R K H ⧸ levelSubgroup U Kinf) :=
  isCancelSMul_iff_stabilizer_eq_bot.2 <| QuotientGroup.mk_surjective.forall.2 fun _ ↦
    stabilizer_quotientGroup_mk_levelSubgroup_eq_bot_of_finite (htf _)

/-- **The degree of the level map is `[U : U']` when the rational points act properly
discontinuously** on `G(𝔸_K)/K_∞U` and the arithmetic groups `Γ_{x,U}` are torsion free: the
`Nat.card` of every fibre is `U'.relIndex U`. If the index is infinite, both sides are `0` by
convention. -/
theorem LevelQuotient.natCard_preimage_levelMap_of_properlyDiscontinuousSMul
    (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U)) (h : U' ≤ U)
    [ProperlyDiscontinuousSMul (WithConv (H →ₐ[K] K))
      (AdelicPoints R K H ⧸ levelSubgroup U Kinf)] (q : LevelQuotient U Kinf) :
    Nat.card (levelMap h (le_refl Kinf) ⁻¹' {q}) = U'.relIndex U := by
  have := isCancelSMul_quotient_levelSubgroup_of_properlyDiscontinuousSMul (Kinf := Kinf) htf
  exact natCard_preimage_levelMap_of_isCancelSMul h q

end FreeAction

section TorsionFree

variable {K H : Type*} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.FiniteType K H]
  {U U' : Subgroup (FiniteAdelicPoints (𝓞 K) K H)} {Kinf : Subgroup (InfinitePoints K H)}

/-- **The rational stabilizer of `x K_∞U` is trivial when the arithmetic group `Γ_{x_f,U}` is
torsion free**, for instance at a neat level (`TauCeti.AdelicPoints.IsNeatLevel.isMulTorsionFree`).
Here `U` and `K_∞ ∩ G(𝔸_K)^1` are compact, so that the stabilizer is finite. -/
theorem stabilizer_quotientGroup_mk_levelSubgroup_eq_bot
    {x : AdelicPoints (𝓞 K) K H}
    (htf : IsMulTorsionFree (levelArithmetic (finiteProjection (𝓞 K) K H x) U))
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) :
    stabilizer (WithConv (H →ₐ[K] K)) (x : AdelicPoints (𝓞 K) K H ⧸ levelSubgroup U Kinf) = ⊥ := by
  have := finite_stabilizer_quotientGroup_mk_levelSubgroup hU hK x
  exact stabilizer_quotientGroup_mk_levelSubgroup_eq_bot_of_finite htf

/-- **The rational points act freely on `G(𝔸_K)/K_∞U` when the arithmetic groups of `U` are torsion
free**, for `U` and `K_∞ ∩ G(𝔸_K)^1` compact. -/
theorem isCancelSMul_quotient_levelSubgroup
    (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) :
    IsCancelSMul (WithConv (H →ₐ[K] K)) (AdelicPoints (𝓞 K) K H ⧸ levelSubgroup U Kinf) :=
  isCancelSMul_iff_stabilizer_eq_bot.2 <| QuotientGroup.mk_surjective.forall.2 fun _ ↦
    stabilizer_quotientGroup_mk_levelSubgroup_eq_bot (htf _) hU hK

/-- **The orbit projection of the rational points on `G(𝔸_K)/K_∞U` is a quotient covering map** if
the action is properly discontinuous, `U` is closed and the arithmetic groups `Γ_{x,U}` are torsion
free. Here `K_∞` need not be closed, so that the coset space need not be Hausdorff. -/
theorem isQuotientCoveringMap_quotientMk_levelSubgroup_of_properlyDiscontinuousSMul
    (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (hU : IsClosed (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    [ProperlyDiscontinuousSMul (WithConv (H →ₐ[K] K))
      (AdelicPoints (𝓞 K) K H ⧸ levelSubgroup U Kinf)] :
    IsQuotientCoveringMap (Quotient.mk (orbitRel (WithConv (H →ₐ[K] K))
      (AdelicPoints (𝓞 K) K H ⧸ levelSubgroup U Kinf))) (WithConv (H →ₐ[K] K)) := by
  -- The coset space for the closure of `K_∞` is Hausdorff, and disjoint translates pull back.
  have := properlyDiscontinuousSMul_quotient_levelSubgroup_closure (U := U) (Kinf := Kinf)
  have := isCancelSMul_quotient_levelSubgroup_of_properlyDiscontinuousSMul
    (Kinf := Kinf.topologicalClosure) htf
  have : IsClosed (levelSubgroup U Kinf.topologicalClosure : Set (AdelicPoints (𝓞 K) K H)) :=
    isClosed_levelSubgroup hU Kinf.isClosed_topologicalClosure
  have hle := levelSubgroup_mono (le_refl U) Kinf.le_topologicalClosure
  exact (Subgroup.quotientMapOfLEMulActionHom (WithConv (H →ₐ[K] K))
    hle).isQuotientCoveringMap_orbitRelQuotientMk _
      (by simpa using Subgroup.continuous_quotientMapOfLE hle)
      isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

namespace LevelQuotient

/-- **Level maps are local homeomorphisms when the rational points act properly discontinuously.**
Let `U' ≤ U` be levels with `U'` open, such that the arithmetic groups `Γ_{x,U}` are torsion free.
If `G(K)` acts properly discontinuously on `G(𝔸_K)/K_∞U`, then `X_{U'} → X_U` is a local
homeomorphism. Here `U` need not be compact and `K_∞` need not be closed. -/
theorem isLocalHomeomorph_levelMap_of_properlyDiscontinuousSMul
    (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U)) (h : U' ≤ U)
    (hU' : IsOpen (U' : Set (FiniteAdelicPoints (𝓞 K) K H)))
    [ProperlyDiscontinuousSMul (WithConv (H →ₐ[K] K))
      (AdelicPoints (𝓞 K) K H ⧸ levelSubgroup U Kinf)] :
    IsLocalHomeomorph (levelMap h (le_refl Kinf) (R := 𝓞 K)) :=
  isLocalHomeomorph_levelMap_of_isQuotientCoveringMap h hU' <|
    isQuotientCoveringMap_quotientMk_levelSubgroup_of_properlyDiscontinuousSMul htf
      (U.isClosed_of_isOpen (Subgroup.isOpen_mono h hU'))

/-- **Level maps are finite coverings when the rational points act properly discontinuously.** Let
`U' ≤ U` be levels with `U'` open and of finite index in `U`, such that the arithmetic groups
`Γ_{x,U}` are torsion free. If `G(K)` acts properly discontinuously on `G(𝔸_K)/K_∞U`, then
`X_{U'} → X_U` is a finite covering map. Here `U` need not be compact and `K_∞` need not be
closed. -/
theorem isFiniteCover_levelMap_of_properlyDiscontinuousSMul
    (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (h : U' ≤ U) [U'.IsFiniteRelIndex U] (hU' : IsOpen (U' : Set (FiniteAdelicPoints (𝓞 K) K H)))
    [ProperlyDiscontinuousSMul (WithConv (H →ₐ[K] K))
      (AdelicPoints (𝓞 K) K H ⧸ levelSubgroup U Kinf)] :
    IsFiniteCover (levelMap h (le_refl Kinf) (R := 𝓞 K)) :=
  isFiniteCover_levelMap_of_isQuotientCoveringMap h hU' <|
    isQuotientCoveringMap_quotientMk_levelSubgroup_of_properlyDiscontinuousSMul htf
      (U.isClosed_of_isOpen (Subgroup.isOpen_mono h hU'))

/-- **Level maps are finite coverings.** Let `U' ≤ U` be levels with `U` compact and `U'` open, such
that the arithmetic groups `Γ_{x,U}` are torsion free, for instance with `U` neat
(`TauCeti.AdelicPoints.IsNeatLevel.isMulTorsionFree`). Let `K_∞` be closed, with `K_∞ ∩ G(𝔸_K)^1`
compact, and such that `K_∞` and `G(𝔸_K)^1` generate `G(𝔸_K)`. Then `X_{U'} → X_U` is a finite
covering map. Its degree is computed in
`TauCeti.AdelicPoints.LevelQuotient.natCard_preimage_levelMap`. -/
theorem isFiniteCover_levelMap (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (h : U' ≤ U) (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hU' : IsOpen (U' : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hKc : IsClosed (Kinf : Set (InfinitePoints K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H)))
    (hKH : levelSubgroup ⊥ Kinf ⊔ normOne K H = ⊤) :
    IsFiniteCover (levelMap h (le_refl Kinf) (R := 𝓞 K)) := by
  have := properlyDiscontinuousSMul_quotient_levelSubgroup hU hKc hK hKH
  have := Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact hU' hU
  exact isFiniteCover_levelMap_of_properlyDiscontinuousSMul htf h hU'

/-- **The degree of the level map is `[U : U']`.** If the arithmetic groups `Γ_{x,U}` are torsion
free and `U` and `K_∞ ∩ G(𝔸_K)^1` are compact, the `Nat.card` of every fibre of `X_{U'} → X_U` is
`U'.relIndex U`. If the index is infinite, both sides are `0` by convention. -/
theorem natCard_preimage_levelMap (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (h : U' ≤ U) (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) (q : LevelQuotient U Kinf) :
    Nat.card (levelMap h (le_refl Kinf) ⁻¹' {q}) = U'.relIndex U := by
  have := isCancelSMul_quotient_levelSubgroup (Kinf := Kinf) htf hU hK
  exact natCard_preimage_levelMap_of_isCancelSMul h q

/-- **`U/U'` acts freely on `X_{U'}`**, for `U'` normal in `U`, when the arithmetic groups `Γ_{x,U}`
are torsion free and `U` and `K_∞ ∩ G(𝔸_K)^1` are compact. -/
theorem isCancelSMul_quotientSubgroupOf (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (h : U' ≤ U) [(U'.subgroupOf U).Normal]
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) :
    letI := mulActionQuotientSubgroupOf Kinf h
    IsCancelSMul (U ⧸ U'.subgroupOf U) (LevelQuotient U' Kinf) := by
  have := isCancelSMul_quotient_levelSubgroup htf hU hK
  exact isCancelSMul_quotientSubgroupOf_of_isCancelSMul h

/-- **Level maps are principal coverings at normal levels when the rational points act properly
discontinuously.** Let `U' ≤ U` be levels with `U'` open and normal in `U`, such that the arithmetic
groups `Γ_{x,U}` are torsion free. If `G(K)` acts properly discontinuously on `G(𝔸_K)/K_∞U`, then
`X_{U'} → X_U` is a principal covering for the group `U/U'`. Here `U` need not be compact, so that
`U/U'` can be infinite, and `K_∞` need not be closed. -/
theorem isQuotientCoveringMap_levelMap_of_properlyDiscontinuousSMul
    (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U)) (h : U' ≤ U) [(U'.subgroupOf U).Normal]
    (hU' : IsOpen (U' : Set (FiniteAdelicPoints (𝓞 K) K H)))
    [ProperlyDiscontinuousSMul (WithConv (H →ₐ[K] K))
      (AdelicPoints (𝓞 K) K H ⧸ levelSubgroup U Kinf)] :
    letI := mulActionQuotientSubgroupOf Kinf h
    IsQuotientCoveringMap (levelMap h (le_refl Kinf) (R := 𝓞 K)) (U ⧸ U'.subgroupOf U) :=
  isQuotientCoveringMap_levelMap_of_isQuotientCoveringMap h hU' <|
    isQuotientCoveringMap_quotientMk_levelSubgroup_of_properlyDiscontinuousSMul htf
      (U.isClosed_of_isOpen (Subgroup.isOpen_mono h hU'))

/-- **Level maps are principal coverings at normal levels.** In the situation of
`TauCeti.AdelicPoints.LevelQuotient.isFiniteCover_levelMap`, for instance for `U` neat, let `U'` be
normal in `U`. Then `X_{U'} → X_U` is a principal covering for the group `U/U'`: the group acts
freely and by homeomorphisms on `X_{U'}`, simply transitively on each fibre, and every point of
`X_{U'}` has a neighbourhood which is disjoint from its translates. -/
theorem isQuotientCoveringMap_levelMap (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (h : U' ≤ U) [(U'.subgroupOf U).Normal]
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hU' : IsOpen (U' : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hKc : IsClosed (Kinf : Set (InfinitePoints K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H)))
    (hKH : levelSubgroup ⊥ Kinf ⊔ normOne K H = ⊤) :
    letI := mulActionQuotientSubgroupOf Kinf h
    IsQuotientCoveringMap (levelMap h (le_refl Kinf) (R := 𝓞 K)) (U ⧸ U'.subgroupOf U) :=
  have := properlyDiscontinuousSMul_quotient_levelSubgroup hU hKc hK hKH
  isQuotientCoveringMap_levelMap_of_properlyDiscontinuousSMul htf h hU'

end LevelQuotient

end TorsionFree

end TauCeti.AdelicPoints
