/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.ProperAction
public import TauCeti.Topology.Covering.IsFiniteCover
public import Mathlib.Topology.Covering.Quotient
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.DoubleCoset.Refinement
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.Group.Quotient.Covering
import TauCeti.Topology.Covering.Equivariant
import TauCeti.Topology.Covering.Proper

/-!
# Coverings between level quotients

Let `G = Spec H` be an affine group of finite type over a number field `K`, let `U' ≤ U` be levels
in `G(𝔸_{K,f})`, with `U` compact and `U'` open in `U`, and let `K_∞` be a subgroup of `G(K_∞)`.
The level map `X_{U'} → X_U` between the level quotients `X_U = G(K)\G(𝔸_K)/K_∞U` is proper for
every `K_∞` (`TauCeti.AdelicPoints.LevelQuotient.isProperMap_levelMap`). This file shows that it is
a finite covering map of degree `[U : U']`, and a principal `U/U'`-covering when `U'` is normal in
`U`, under two conditions.

* The arithmetic groups `Γ_{x,U} = G(K) ∩ x U x⁻¹` are torsion free. This holds when `U` is neat
  (`TauCeti.AdelicPoints.IsNeatLevel.isMulTorsionFree`). As the rational stabilizers of the points
  of `G(𝔸_K)/K_∞U` are finite subgroups of these groups, `G(K)` then acts freely.
* `K_∞` is closed, `K_∞ ∩ G(𝔸_K)^1` is compact, and `K_∞` and `G(𝔸_K)^1` generate `G(𝔸_K)`. Then
  `G(K)` acts properly discontinuously on `G(𝔸_K)/K_∞U`
  (`TauCeti.AdelicPoints.properlyDiscontinuousSMul_quotient_levelSubgroup`). For `G` connected
  reductive, let `A_G` be the largest `ℚ`-split torus in the centre of `Res_{K/ℚ} G`. A closed `K_∞`
  which contains the identity component `A_G(ℝ)^0` and is compact modulo it is an example; this is
  not proved here.

The projection `G(𝔸_K)/K_∞U' → G(𝔸_K)/K_∞U` is a proper local homeomorphism, and the level map is
the map it induces on the orbit spaces of `G(K)`. The generation condition cannot be dropped: over
`K = ℚ(√2)` there are levels `U' ≤ U` of `𝔾ₘ` with `U` neat, and a discrete `K_∞` meeting
`G(𝔸_K)^1` trivially, for which `X_{U'} → X_U` is not a covering map. The degree and the freeness of
the action of `U/U'` do not need it.

## Main declarations

* `TauCeti.AdelicPoints.LevelQuotient.isProperMap_levelMap`: level maps are proper.
* `TauCeti.AdelicPoints.stabilizer_quotientGroup_mk_levelSubgroup_eq_bot`,
  `TauCeti.AdelicPoints.isCancelSMul_quotient_levelSubgroup`: `G(K)` acts freely on `G(𝔸_K)/K_∞U`
  when the arithmetic groups of `U` are torsion free.
* `TauCeti.AdelicPoints.comap_diagonal_levelSubgroup_eq_bot`: then `K_∞U` contains no nontrivial
  rational point.
* `TauCeti.AdelicPoints.LevelQuotient.isFiniteCover_levelMap`: the level map is a finite covering.
* `TauCeti.AdelicPoints.LevelQuotient.quotientEquivPreimageLevelMap`: its fibre over `[x]` is
  `U/U'`, by `u ↦ [x u]`, so it has `[U : U']` points
  (`TauCeti.AdelicPoints.LevelQuotient.natCard_preimage_levelMap`).
* `TauCeti.AdelicPoints.LevelQuotient.mulActionQuotientSubgroupOf`: the action of `U/U'` on
  `X_{U'}` for `U'` normal in `U`, by `[u] • [x] = [x u⁻¹]`. Its orbits are the fibres of the level
  map (`TauCeti.AdelicPoints.LevelQuotient.levelMap_eq_levelMap_iff_mem_orbit`).
* `TauCeti.AdelicPoints.LevelQuotient.isQuotientCoveringMap_levelMap`: the level map is a principal
  covering for this action.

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

variable (U Kinf) in
/-- The embedding of `U` in `K_∞U`, with trivial infinite component. -/
private noncomputable def levelEmbed : U →* levelSubgroup U Kinf :=
  ((finiteEmbed R K H).comp U.subtype).codRestrict _ fun u ↦ by simp [Kinf.one_mem]

private theorem coe_levelEmbed (u : U) :
    (levelEmbed U Kinf u : AdelicPoints R K H) = finiteEmbed R K H u :=
  rfl

/-- The preimage of `K_∞U'` in `U` is `U'`. -/
private theorem comap_levelEmbed (U' : Subgroup (FiniteAdelicPoints R K H)) :
    ((levelSubgroup U' Kinf).subgroupOf (levelSubgroup U Kinf)).comap (levelEmbed U Kinf) =
      U'.subgroupOf U := by
  ext u
  simp [Subgroup.mem_subgroupOf, coe_levelEmbed, Kinf.one_mem]

/-- The group `U` meets every coset of `K_∞U'` in `K_∞U`. -/
private theorem surjective_mk_levelEmbed (U' : Subgroup (FiniteAdelicPoints R K H)) :
    Function.Surjective fun u : U ↦ (levelEmbed U Kinf u :
      levelSubgroup U Kinf ⧸ (levelSubgroup U' Kinf).subgroupOf (levelSubgroup U Kinf)) :=
  QuotientGroup.mk_surjective.forall.2 fun x ↦
    ⟨⟨_, (mem_levelSubgroup_iff.1 x.property).2⟩, QuotientGroup.eq.2 <| by
      simpa [Subgroup.mem_subgroupOf, coe_levelEmbed, U'.one_mem] using
        (mem_levelSubgroup_iff.1 x.property).1⟩

/-- The projection `G(𝔸_K)/K_∞U' → G(𝔸_K)/K_∞U` is proper for `U` compact. -/
private theorem isProperMap_quotientMapOfLE_levelSubgroup (h : U' ≤ U)
    (hU : IsCompact (U : Set (FiniteAdelicPoints R K H))) (Kinf : Subgroup (InfinitePoints K H)) :
    IsProperMap (Subgroup.quotientMapOfLE (levelSubgroup_mono h (le_refl Kinf))) := by
  -- The coset space `K_∞U/K_∞U'` is the image of the compact group `U`.
  have : CompactSpace (levelSubgroup U Kinf ⧸
      (levelSubgroup U' Kinf).subgroupOf (levelSubgroup U Kinf)) := by
    have := isCompact_iff_compactSpace.1 hU
    have hf : Continuous (levelEmbed U Kinf) :=
      (continuous_finiteEmbed.comp continuous_subtypeVal).subtype_mk _
    exact (surjective_mk_levelEmbed U').compactSpace (QuotientGroup.continuous_mk.comp hf)
  exact Subgroup.isProperMap_quotientMapOfLE (levelSubgroup_mono h le_rfl)

/-- **Level maps are proper**, for a compact level `U` and a fixed archimedean level. The smaller
level `U'` is arbitrary. -/
theorem isProperMap_levelMap (h : U' ≤ U) (hU : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (Kinf : Subgroup (InfinitePoints K H)) :
    IsProperMap (levelMap h (le_refl Kinf) (R := R)) := by
  rw [levelMap_eq_comp_orbitRelQuotientMap]
  exact (orbitRelQuotientHomeomorph U Kinf).symm.isProperMap.comp
    ((MulActionHom.isProperMap_orbitRelQuotientMap _
      (by simpa using isProperMap_quotientMapOfLE_levelSubgroup h hU Kinf)
      Function.surjective_id).comp (orbitRelQuotientHomeomorph U' Kinf).isProperMap)

/-! ### The action of `U/U'` -/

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
  obtain ⟨y, rfl⟩ := mk_surjective _ _ q
  rw [levelMap_mk h le_rfl y, levelMap_eq_mk_iff, mem_orbit_iff, QuotientGroup.mk_surjective.exists]
  constructor
  · rintro ⟨u, hu, hxy⟩
    exact ⟨⟨u, hu⟩⁻¹, by rw [quotientGroup_mk_smul_mk, hxy]; simp⟩
  · rintro ⟨u, hu⟩
    exact ⟨(u : FiniteAdelicPoints R K H)⁻¹, U.inv_mem u.property, by
      rw [← hu, quotientGroup_mk_smul_mk, map_inv]⟩

end General

end LevelQuotient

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
  refine (Subgroup.eq_bot_iff_forall _).2 fun γ hγ ↦ ?_
  have h := (Subgroup.inclusion (stabilizer_quotientGroup_mk_levelSubgroup_le x)).isOfFinOrder
    (x := ⟨γ, hγ⟩) (isOfFinOrder_of_finite _)
  exact congrArg Subtype.val ((isOfFinOrder_iff_eq_one _).1 h)

/-- A rational point `γ` with `x⁻¹ γ x ∈ K_∞U` fixes the coset `x K_∞U`, so it is trivial when
`Γ_{x_f,U}` is torsion free. -/
private theorem eq_one_of_conj_diagonal_mem_levelSubgroup
    {x : AdelicPoints (𝓞 K) K H} {γ : WithConv (H →ₐ[K] K)}
    (htf : IsMulTorsionFree (levelArithmetic (finiteProjection (𝓞 K) K H x) U))
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H)))
    (hγ : x⁻¹ * diagonal (𝓞 K) K H γ * x ∈ levelSubgroup U Kinf) : γ = 1 := by
  rwa [← mem_stabilizer_quotientGroup_mk_iff,
    stabilizer_quotientGroup_mk_levelSubgroup_eq_bot htf hU hK, Subgroup.mem_bot] at hγ

/-- **Only the trivial rational point lies in `K_∞U`** when the arithmetic group `Γ_{1,U}` is
torsion free, for `U` and `K_∞ ∩ G(𝔸_K)^1` compact. In particular no nontrivial rational point of
the centre lies in `K_∞U`. -/
theorem comap_diagonal_levelSubgroup_eq_bot
    (htf : IsMulTorsionFree (levelArithmetic (1 : FiniteAdelicPoints (𝓞 K) K H) U))
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) :
    (levelSubgroup U Kinf).comap (diagonal (𝓞 K) K H) = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun γ hγ ↦
    eq_one_of_conj_diagonal_mem_levelSubgroup (x := 1) (by rwa [map_one]) hU hK (by simpa using hγ)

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

namespace LevelQuotient

/-- **Level maps are finite coverings.** Let `U' ≤ U` be levels with `U` compact and `U'` open in
`U`, such that the arithmetic groups `Γ_{x,U}` are torsion free, for instance with `U` neat
(`TauCeti.AdelicPoints.IsNeatLevel.isMulTorsionFree`). Let `K_∞` be closed, with `K_∞ ∩ G(𝔸_K)^1`
compact, and such that `K_∞` and `G(𝔸_K)^1` generate `G(𝔸_K)`. Then `X_{U'} → X_U` is a finite
covering map. Its degree is computed in
`TauCeti.AdelicPoints.LevelQuotient.natCard_preimage_levelMap`. -/
theorem isFiniteCover_levelMap (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (h : U' ≤ U) (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hU' : IsOpen (U'.subgroupOf U : Set U))
    (hKc : IsClosed (Kinf : Set (InfinitePoints K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H)))
    (hKH : levelSubgroup ⊥ Kinf ⊔ normOne K H = ⊤) :
    IsFiniteCover (levelMap h (le_refl Kinf) (R := 𝓞 K)) := by
  have := isCancelSMul_quotient_levelSubgroup htf hU hK
  have := properlyDiscontinuousSMul_quotient_levelSubgroup hU hKc hK hKH
  have : IsClosed (levelSubgroup U Kinf : Set (AdelicPoints (𝓞 K) K H)) :=
    isClosed_levelSubgroup hU.isClosed hKc
  have : IsClosed (levelSubgroup U' Kinf : Set (AdelicPoints (𝓞 K) K H)) :=
    isClosed_levelSubgroup (Subgroup.isClosed_of_isOpen_subgroupOf h hU.isClosed hU') hKc
  have hlocal : IsLocalHomeomorph
      (Subgroup.quotientMapOfLE (levelSubgroup_mono h (le_refl Kinf))) := by
    refine Subgroup.isLocalHomeomorph_quotientMapOfLE (levelSubgroup_mono h le_rfl) ?_
    convert hU'.preimage ((continuous_finiteProjection.comp continuous_subtypeVal).subtype_mk
      fun x ↦ (mem_levelSubgroup_iff.1 x.property).2)
    ext x
    simp [Subgroup.mem_subgroupOf, (mem_levelSubgroup_iff.1 x.property).1]
  have hcov : IsCoveringMap (levelMap h (le_refl Kinf) (R := 𝓞 K)) := by
    rw [levelMap_eq_comp_orbitRelQuotientMap]
    have := (Subgroup.quotientMapOfLEMulActionHom (WithConv (H →ₐ[K] K))
      (levelSubgroup_mono h le_rfl)).isCoveringMap_orbitRelQuotientMap (by simpa using hlocal)
      (by simpa using isProperMap_quotientMapOfLE_levelSubgroup h hU Kinf)
      isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    exact (this.comp_homeomorph _).homeomorph_comp _
  exact ⟨hcov, levelMap_surjective _ _,
    hcov.isProperMap_iff_finite_fiber.1 (isProperMap_levelMap h hU Kinf)⟩

/-- If the arithmetic group `Γ_{x_f,U}` is torsion free, only the identity of `K_∞U` is conjugate by
`x` to a rational point. -/
private theorem mackeySubgroup_range_diagonal_levelSubgroup_eq_bot (x : AdelicPoints (𝓞 K) K H)
    (htf : IsMulTorsionFree (levelArithmetic (finiteProjection (𝓞 K) K H x) U))
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) :
    mackeySubgroup x⁻¹ (diagonal (𝓞 K) K H).range (levelSubgroup U Kinf) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun y hy ↦ ?_
  obtain ⟨hy, γ, hγ⟩ := mem_mackeySubgroup_iff.1 hy
  have hy' : x⁻¹ * diagonal (𝓞 K) K H γ * x = y := by rw [hγ]; group
  have hγ1 : γ = 1 := eq_one_of_conj_diagonal_mem_levelSubgroup htf hU hK (by rwa [hy'])
  simpa [hγ1] using hy'.symm

/-- **The fibre of the level map as a coset space.** If the arithmetic group `Γ_{x_f,U}` is torsion
free and `U` and `K_∞ ∩ G(𝔸_K)^1` are compact, then `u ↦ [x u]` is a bijection of `U/U'` with the
fibre of `X_{U'} → X_U` over `[x]`. -/
noncomputable def quotientEquivPreimageLevelMap (x : AdelicPoints (𝓞 K) K H)
    (htf : IsMulTorsionFree (levelArithmetic (finiteProjection (𝓞 K) K H x) U))
    (h : U' ≤ U) (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) :
    U ⧸ U'.subgroupOf U ≃ levelMap h (le_refl Kinf) ⁻¹' {mk U Kinf x} :=
  calc
    _ ≃ U ⧸ ((levelSubgroup U' Kinf).subgroupOf (levelSubgroup U Kinf)).comap (levelEmbed U Kinf) :=
      Subgroup.quotientEquivOfEq (comap_levelEmbed U').symm
    _ ≃ levelSubgroup U Kinf ⧸ (levelSubgroup U' Kinf).subgroupOf (levelSubgroup U Kinf) :=
      QuotientGroup.congrComapOfSurjectiveMk _ _ (surjective_mk_levelEmbed U')
    -- The rational stabilizer of `x K_∞U` is trivial, so its double cosets are left cosets.
    _ ≃ DoubleCoset.Quotient _ _ :=
      (DoubleCoset.quotientEquivOfLENormalCore
        (H := (mackeySubgroup x⁻¹ (diagonal (𝓞 K) K H).range (levelSubgroup U Kinf)).subgroupOf _)
        (by simp [mackeySubgroup_range_diagonal_levelSubgroup_eq_bot x htf hU hK])).symm
    _ ≃ {q // DoubleCoset.quotientMapOfLERight _ (levelSubgroup_mono h (le_refl Kinf)) q =
          DoubleCoset.mk _ _ x} :=
      DoubleCoset.quotientEquivFiberQuotientMapOfLERight _ _ x
    _ ≃ levelMap h (le_refl Kinf) ⁻¹' {mk U Kinf x} :=
      Equiv.subtypeEquivRight fun q ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff, levelMap_def, mk_def]

/-- The class of `u ∈ U` corresponds to the point `[x u]` of the fibre over `[x]`. -/
@[simp]
theorem coe_quotientEquivPreimageLevelMap_mk (x : AdelicPoints (𝓞 K) K H)
    (htf : IsMulTorsionFree (levelArithmetic (finiteProjection (𝓞 K) K H x) U))
    (h : U' ≤ U) (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) (u : U) :
    (quotientEquivPreimageLevelMap x htf h hU hK u : LevelQuotient U' Kinf) =
      mk U' Kinf (x * finiteEmbed (𝓞 K) K H u) := by
  simp only [quotientEquivPreimageLevelMap, Trans.trans]
  simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, Subgroup.quotientEquivOfEq_mk,
    QuotientGroup.congrComapOfSurjectiveMk_mk,
    DoubleCoset.quotientEquivOfLENormalCore_symm_apply_mk,
    DoubleCoset.quotientEquivFiberQuotientMapOfLERight_apply_mk, coe_levelEmbed, mk_def]

/-- Let the arithmetic group `Γ_{x_f,U}` be torsion free and `U` and `K_∞ ∩ G(𝔸_K)^1` compact. For
`U' ≤ U` and `u, v ∈ U`, the classes of `x u` and `x v` in `X_{U'}` agree exactly when `u` and `v`
have the same class in `U/U'`. -/
theorem mk_mul_finiteEmbed_eq_mk_mul_finiteEmbed_iff (x : AdelicPoints (𝓞 K) K H)
    (htf : IsMulTorsionFree (levelArithmetic (finiteProjection (𝓞 K) K H x) U))
    (h : U' ≤ U) (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H)))
    {u v : FiniteAdelicPoints (𝓞 K) K H} (hu : u ∈ U) (hv : v ∈ U) :
    mk U' Kinf (x * finiteEmbed (𝓞 K) K H u) = mk U' Kinf (x * finiteEmbed (𝓞 K) K H v) ↔
      u⁻¹ * v ∈ U' := by
  rw [← coe_quotientEquivPreimageLevelMap_mk x htf h hU hK ⟨u, hu⟩,
    ← coe_quotientEquivPreimageLevelMap_mk x htf h hU hK ⟨v, hv⟩, Subtype.coe_inj,
    EmbeddingLike.apply_eq_iff_eq, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
    Subgroup.coe_inv]

/-- **The degree of the level map is `[U : U']`.** If the arithmetic groups `Γ_{x,U}` are torsion
free and `U` and `K_∞ ∩ G(𝔸_K)^1` are compact, every fibre of `X_{U'} → X_U` has `[U : U']` points.
If the index is infinite, both sides are `0`. -/
theorem natCard_preimage_levelMap (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (h : U' ≤ U) (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) (q : LevelQuotient U Kinf) :
    Nat.card (levelMap h (le_refl Kinf) ⁻¹' {q}) = U'.relIndex U := by
  obtain ⟨x, rfl⟩ := mk_surjective U Kinf q
  rw [← Nat.card_congr (quotientEquivPreimageLevelMap x (htf _) h hU hK), Subgroup.relIndex,
    Subgroup.index_eq_card]

/-- **`U/U'` acts freely on `X_{U'}`**, for `U'` normal in `U`, when the arithmetic groups `Γ_{x,U}`
are torsion free and `U` and `K_∞ ∩ G(𝔸_K)^1` are compact. -/
theorem isCancelSMul_quotientSubgroupOf (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (h : U' ≤ U) [(U'.subgroupOf U).Normal]
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) :
    letI := mulActionQuotientSubgroupOf Kinf h
    IsCancelSMul (U ⧸ U'.subgroupOf U) (LevelQuotient U' Kinf) := by
  let := mulActionQuotientSubgroupOf Kinf h
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun g q hq ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  rw [quotientGroup_mk_smul_mk, ← map_inv] at hq
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  simpa using (mk_mul_finiteEmbed_eq_mk_mul_finiteEmbed_iff x (htf _) h hU hK
    (U.inv_mem u.property) U.one_mem).1 (by simpa using hq)

/-- **Level maps are principal coverings at normal levels.** In the situation of
`TauCeti.AdelicPoints.LevelQuotient.isFiniteCover_levelMap`, for instance for `U` neat, let `U'` be
normal in `U`. Then `X_{U'} → X_U` is a principal covering for the group `U/U'`: the group acts
freely and by homeomorphisms on `X_{U'}`, simply transitively on each fibre, and every point of
`X_{U'}` has a neighbourhood which is disjoint from its translates. -/
theorem isQuotientCoveringMap_levelMap (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (h : U' ≤ U) [(U'.subgroupOf U).Normal]
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hU' : IsOpen (U'.subgroupOf U : Set U))
    (hKc : IsClosed (Kinf : Set (InfinitePoints K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H)))
    (hKH : levelSubgroup ⊥ Kinf ⊔ normOne K H = ⊤) :
    letI := mulActionQuotientSubgroupOf Kinf h
    IsQuotientCoveringMap (levelMap h (le_refl Kinf) (R := 𝓞 K)) (U ⧸ U'.subgroupOf U) :=
  let := mulActionQuotientSubgroupOf Kinf h
  (isQuotientCoveringMap_iff_isCoveringMap_and _ _).2
    ⟨(isFiniteCover_levelMap htf h hU hU' hKc hK hKH).isCoveringMap, levelMap_surjective _ _,
      continuousConstSMul_quotientSubgroupOf h, isCancelSMul_quotientSubgroupOf htf h hU hK,
      levelMap_eq_levelMap_iff_mem_orbit h⟩

end LevelQuotient

end TorsionFree

end TauCeti.AdelicPoints
