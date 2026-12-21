/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Normalizer
public import TauCeti.GroupTheory.GroupAction.Effective

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.Conjugate
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The orbit-type decomposition of a singular reduced space

Let a Lie group `G` act smoothly and properly on a manifold `M` with a coadjoint-equivariant moment
map `μ : M → 𝔤*`, and let `O` be the coadjoint orbit of a value `c ∈ 𝔤*`. The singular reduced space
`μ⁻¹(O) / G` is in general not a manifold. In the reduction of Lerman–Sjamaar and Bates–Lerman it is
the union of its strata, which are manifolds: for a subgroup `K` of `G` and `d : ℕ`, the orbit-type
piece

`P = {y ∈ M | G_y = K, dim (T_y M)^K = d, μ y = c}`

of the level carries a free action of the Weyl group `W = N_{G_c}(K) / K`, and the stratum `P / W`
is a smooth manifold with a reduced symplectic form (`isManifold_orbitTypeStratum` and
`existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum`). Here `W` is the faithful
quotient `N_{G_c}(K) ⧸ ker` of the action on `P`, which is `N_{G_c}(K) / K` for nonempty `P`. This
file places the strata inside the reduced space. Unless stated otherwise, the declarations named
below are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* **The stratum map.** Sending the `W`-orbit of a point of `P` to its `G`-orbit is a map
  `P / W → μ⁻¹(O) / G` (`orbitTypeStratumMap`). It is continuous and injective: an element of `G`
  carrying a point of `P` into `P` normalizes `K` and fixes `c`
  (`mem_normalizer_inf_stabilizer_of_smul_mem_orbitTypeLevelSubMulAction`).
* **The strata are embedded.** The stratum map is a topological embedding, so the stratum `P / W`
  is homeomorphic to its image, with the subspace topology of the reduced space. This holds when
  `O` is locally closed in `𝔤*` and `G` is σ-compact
  (`isEmbedding_orbitTypeStratumMap_of_isLocallyClosed`), and, with no hypothesis on `G`, when `c`
  is fixed by the coadjoint action, for instance `c = 0` (`isEmbedding_orbitTypeStratumMap`).
* **The strata partition the reduced space.** The `G`-orbit of a point `x` of `μ⁻¹(O)` lies in
  the stratum of `(K, d)` exactly when some translate of `x` lies in `P`
  (`mk_mem_range_orbitTypeStratumMap_iff`). Every orbit lies in some stratum
  (`exists_mem_range_orbitTypeStratumMap`). The data `(K, d)` and `(a K a⁻¹, d)`, for `a ∈ G_c`,
  give the same stratum (`range_orbitTypeStratumMap_map_conj`), and two strata which meet arise in
  this way from one another (`exists_eq_map_conj_of_mem_range_orbitTypeStratumMap`), so they are
  equal (`range_orbitTypeStratumMap_eq_of_mem`).

**The embedding.** By the criterion `SubMulAction.isEmbedding_orbitRelQuotientMap` it suffices
that, near a point `s` of `P`, every point `y` whose `G`-orbit meets `P` has a translate in `P`
arbitrarily close to `s`. First `y` has a translate on the level `μ⁻¹(c)` near `s`: at a
coadjoint-fixed value `y` already lies on the level, and at a locally closed orbit this is the
embedding `μ⁻¹(c) / G_c → M / G` (`isEmbedding_orbitRelQuotientMap_levelSubMulAction`) read back on
`M` (`SubMulAction.eventually_exists_smul_mem_and_smul_mem_of_isEmbedding`). Then the slice theorem
for the proper action of the closed subgroup `G_c`, a Lie group by the closed-subgroup theorem,
moves that translate by `G_c` to a point `w` near `s` whose stabilizer in `G_c` lies in `K`
(`ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le`). As `w` lies on the level,
`G_w ≤ G_c`, so `G_w ≤ K`; and `G_w` is conjugate to `K`. A compact subgroup of a Lie group
conjugate to a subgroup of itself equals it (`TauCeti.Lie.map_conj_eq_of_map_conj_le`), so
`G_w = K`, and the conjugating element normalizes `K` and preserves `d`
(`TauCeti.smul_mem_fixedPointsOfFinrank_iff`): `w ∈ P`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitTypeStratumMap`: the map from the stratum
  `P / W` to the reduced space `μ⁻¹(O) / G`.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `orbitTypeStratumMap_injective`, `continuous_orbitTypeStratumMap`: the stratum map is a
  continuous injection.
* `isEmbedding_orbitTypeStratumMap_of_isLocallyClosed`, `isEmbedding_orbitTypeStratumMap`: it is a
  topological embedding at a locally closed coadjoint orbit and at a coadjoint-fixed value.
* `exists_mem_range_orbitTypeStratumMap`, `range_orbitTypeStratumMap_eq_of_mem`: the strata cover
  the reduced space, and two strata which meet are equal.

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2 (the decomposition of `μ⁻¹(0) / G` into the strata
  `(μ⁻¹(0) ∩ M_K) / (N(K) / K)`).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15 (the decomposition of the reduced space at a locally closed
  coadjoint orbit).
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in Mathematics
  222, Birkhäuser, 2004, Theorem 8.1.1.
-/

public section

noncomputable section

open Filter MulAction Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {K : Subgroup G} {d : ℕ} {c : Module.Dual ℝ (GroupLieAlgebra I G)}

variable (h : σ.IsEquivariantMomentMap μ)

/-! ### The stratum map -/

/-- A point of the orbit-type piece of the level `μ⁻¹(c)` lies in the preimage `μ⁻¹(O)` of the
coadjoint orbit of `c`. -/
theorem mem_orbitPreimageSubMulAction_of_mem_orbitTypeLevelSubMulAction {y : M}
    (hy : y ∈ h.orbitTypeLevelSubMulAction K d c) : y ∈ h.orbitPreimageSubMulAction c :=
  h.mem_orbitPreimageSubMulAction_of_mem_levelSubMulAction
    (h.mem_levelSubMulAction.2 (h.mem_orbitTypeLevelSubMulAction.1 hy).2.2)

variable (K d c) in
/-- **The stratum in the reduced space.** The map from the stratum `P / W` of orbit type `(K)`, the
orbit space of the orbit-type piece `P` of the level `μ⁻¹(c)` under the Weyl group
`W = N_{G_c}(K) ⧸ ker`, to the reduced space `μ⁻¹(O) / G` at the coadjoint orbit `O` of `c`,
sending the `W`-orbit of a point to its `G`-orbit. -/
def orbitTypeStratumMap :
    orbitRel.Quotient
        (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker)
        (h.orbitTypeLevelSubMulAction K d c) →
      orbitRel.Quotient G (h.orbitPreimageSubMulAction c) :=
  Quotient.lift
    (fun y ↦ Quotient.mk _
      ⟨y, h.mem_orbitPreimageSubMulAction_of_mem_orbitTypeLevelSubMulAction y.property⟩)
    fun y y' hyy' ↦ by
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1
        ((orbitRel_quotientKerToPermHom_iff _ _ y y').1 hyy'))
      have hg' : (g : G) • (y' : M) = y := (SubMulAction.val_smul g y').symm.trans
        (congrArg Subtype.val hg)
      exact Quotient.sound (orbitRel_apply.2 ⟨(g : G), Subtype.ext hg'⟩)

/-- The stratum map sends the `W`-orbit of a point of the orbit-type piece to its `G`-orbit. -/
@[simp]
theorem orbitTypeStratumMap_mk (y : h.orbitTypeLevelSubMulAction K d c) :
    h.orbitTypeStratumMap K d c (Quotient.mk _ y) =
      Quotient.mk _
        ⟨y, h.mem_orbitPreimageSubMulAction_of_mem_orbitTypeLevelSubMulAction y.property⟩ :=
  (rfl)

/-- **The stratum map is injective.** Two points of the orbit-type piece in the same `G`-orbit lie
in the same orbit of the Weyl group, since an element of `G` carrying one to the other normalizes
`K` and fixes `c`. -/
theorem orbitTypeStratumMap_injective : Function.Injective (h.orbitTypeStratumMap K d c) := by
  intro q q' hqq'
  induction q using Quotient.inductionOn with | h y =>
  induction q' using Quotient.inductionOn with | h y' =>
  rw [orbitTypeStratumMap_mk, orbitTypeStratumMap_mk] at hqq'
  obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hqq'))
  have hg' : g • (y' : M) = y :=
    (SubMulAction.val_smul g _).symm.trans (congrArg Subtype.val hg)
  refine Quotient.sound ((orbitRel_quotientKerToPermHom_iff _ _ y y').2
    (orbitRel_apply.2 ⟨⟨g, ?_⟩, Subtype.ext hg'⟩))
  exact h.mem_normalizer_inf_stabilizer_of_smul_mem_orbitTypeLevelSubMulAction y'.property
    (hg' ▸ y.property)

/-- The stratum map is continuous for the quotient topologies. -/
theorem continuous_orbitTypeStratumMap : Continuous (h.orbitTypeStratumMap K d c) :=
  continuous_quot_mk.comp (continuous_subtypeVal.subtype_mk _) |>.quotient_lift _

/-- **The orbits in a stratum.** The `G`-orbit of a point `x` of `μ⁻¹(O)` lies in the stratum of
orbit type `(K)` and dimension `d` exactly when some translate of `x` lies in the orbit-type piece
of the level `μ⁻¹(c)`. -/
theorem mk_mem_range_orbitTypeStratumMap_iff (x : h.orbitPreimageSubMulAction c) :
    Quotient.mk _ x ∈ range (h.orbitTypeStratumMap K d c) ↔
      ∃ g : G, g • (x : M) ∈ h.orbitTypeLevelSubMulAction K d c := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | h y =>
    rw [orbitTypeStratumMap_mk] at hq
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hq))
    exact ⟨g, ((SubMulAction.val_smul g x).symm.trans (congrArg Subtype.val hg)) ▸ y.property⟩
  · rintro ⟨g, hg⟩
    refine ⟨Quotient.mk _ ⟨g • (x : M), hg⟩, ?_⟩
    rw [orbitTypeStratumMap_mk]
    exact Quotient.sound (orbitRel_apply.2 ⟨g, rfl⟩)

/-! ### The strata partition the reduced space -/

/-- **The strata cover the reduced space.** Every `G`-orbit of `μ⁻¹(O)` lies in the stratum of
orbit type `(K)` and dimension `d` for some subgroup `K` and some `d`: those of a point of the
orbit on the level `μ⁻¹(c)`. -/
theorem exists_mem_range_orbitTypeStratumMap
    (q : orbitRel.Quotient G (h.orbitPreimageSubMulAction c)) :
    ∃ (K : Subgroup G) (d : ℕ), q ∈ range (h.orbitTypeStratumMap K d c) := by
  induction q using Quotient.inductionOn with | h x =>
  obtain ⟨g, hg⟩ := h.mem_orbitPreimageSubMulAction.1 x.property
  -- The translate `g⁻¹ • x` lies on the level `μ⁻¹(c)`.
  have hc : μ (g⁻¹ • (x : M)) = c := by
    rw [h.apply_smul, ← hg, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self]
  refine ⟨stabilizer G (g⁻¹ • (x : M)),
    Module.finrank ℝ (fixedTangentSubspace I' (stabilizer G (g⁻¹ • (x : M))) (g⁻¹ • (x : M))),
    (h.mk_mem_range_orbitTypeStratumMap_iff x).2 ⟨g⁻¹, h.mem_orbitTypeLevelSubMulAction.2
      ⟨rfl, mem_fixedPointsOfFinrank.2 ⟨mem_fixedPoints_stabilizer _, rfl⟩, hc⟩⟩⟩

/-- **Conjugate data give the same stratum.** Translating the orbit-type piece of `(K, d)` by
`a ∈ G_c` gives that of `(a K a⁻¹, d)`, so the two strata have the same image in the reduced
space. -/
theorem range_orbitTypeStratumMap_map_conj {a : G}
    (ha : a ∈ (Lie.coadjointRepresentation ℝ I G).stabilizer c) :
    range (h.orbitTypeStratumMap (K.map (MulAut.conj a).toMonoidHom) d c) =
      range (h.orbitTypeStratumMap K d c) := by
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I') (n := ∞) (G := G) (M := M)
  -- `y ↦ a • y` carries the piece of `(K, d)` onto that of `(a K a⁻¹, d)`.
  have hmem {y : M} : a • y ∈ h.orbitTypeLevelSubMulAction (K.map (MulAut.conj a).toMonoidHom) d c ↔
      y ∈ h.orbitTypeLevelSubMulAction K d c := by
    simp only [mem_orbitTypeLevelSubMulAction, stabilizer_smul_eq_stabilizer_map_conj,
      smul_mem_fixedPointsOfFinrank_map_conj_iff (n := ∞) (by simp),
      (Subgroup.map_injective (f := (MulAut.conj a).toMonoidHom) (MulAut.conj a).injective).eq_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · simpa only [inv_smul_smul] using h.apply_smul_eq_of_mem_stabilizer (inv_mem ha) hy
    · exact h.apply_smul_eq_of_mem_stabilizer ha hy
  ext q
  induction q using Quotient.inductionOn with | h x =>
  rw [mk_mem_range_orbitTypeStratumMap_iff, mk_mem_range_orbitTypeStratumMap_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨a⁻¹ * g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨a * g, ?_⟩⟩
  · rwa [← hmem, mul_smul, smul_inv_smul]
  · rwa [mul_smul, hmem]

/-- **Strata which meet come from conjugate data.** If the strata of `(K, d)` and of `(K', d')`
contain a common orbit, then `K' = a K a⁻¹` for some `a ∈ G_c`, and `d' = d`. -/
theorem exists_eq_map_conj_of_mem_range_orbitTypeStratumMap {K' : Subgroup G} {d' : ℕ}
    {q : orbitRel.Quotient G (h.orbitPreimageSubMulAction c)}
    (hq : q ∈ range (h.orbitTypeStratumMap K d c))
    (hq' : q ∈ range (h.orbitTypeStratumMap K' d' c)) :
    ∃ a ∈ (Lie.coadjointRepresentation ℝ I G).stabilizer c,
      K' = K.map (MulAut.conj a).toMonoidHom ∧ d' = d := by
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I') (n := ∞) (G := G) (M := M)
  induction q using Quotient.inductionOn with | h x =>
  obtain ⟨g, hg⟩ := (h.mk_mem_range_orbitTypeStratumMap_iff x).1 hq
  obtain ⟨g', hg'⟩ := (h.mk_mem_range_orbitTypeStratumMap_iff x).1 hq'
  obtain ⟨hgK, hgd, hgc⟩ := h.mem_orbitTypeLevelSubMulAction.1 hg
  obtain ⟨hg'K, hg'd, hg'c⟩ := h.mem_orbitTypeLevelSubMulAction.1 hg'
  -- `a = g' g⁻¹` carries `g • x` to `g' • x`.
  have hx : g' • (x : M) = (g' * g⁻¹) • g • (x : M) := by rw [smul_smul, inv_mul_cancel_right]
  rw [hx] at hg'K hg'd hg'c
  rw [stabilizer_smul_eq_stabilizer_map_conj, hgK] at hg'K
  subst hg'K
  refine ⟨g' * g⁻¹, h.mem_stabilizer_coadjointRepresentation_of_apply_eq hgc hg'c, rfl, ?_⟩
  have hd := (smul_mem_fixedPointsOfFinrank_map_conj_iff (n := ∞) (by simp) (g' * g⁻¹)).2 hgd
  exact (mem_fixedPointsOfFinrank.1 hg'd).2.symm.trans (mem_fixedPointsOfFinrank.1 hd).2

/-- **Two strata which meet are equal.** If the strata of `(K, d)` and of `(K', d')` contain a
common orbit of the reduced space, they have the same image: the strata partition the reduced
space. -/
theorem range_orbitTypeStratumMap_eq_of_mem {K' : Subgroup G} {d' : ℕ}
    {q : orbitRel.Quotient G (h.orbitPreimageSubMulAction c)}
    (hq : q ∈ range (h.orbitTypeStratumMap K d c))
    (hq' : q ∈ range (h.orbitTypeStratumMap K' d' c)) :
    range (h.orbitTypeStratumMap K' d' c) = range (h.orbitTypeStratumMap K d c) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h.exists_eq_map_conj_of_mem_range_orbitTypeStratumMap hq hq'
  exact h.range_orbitTypeStratumMap_map_conj ha

/-! ### The strata are embedded -/

section Embedding

variable [I.Boundaryless] [I'.Boundaryless] [ProperSMul G M]

/-- The orbit map `P / N_{G_c}(K) → M / G` of the orbit-type piece `P` of the level `μ⁻¹(c)` is a
topological embedding, provided points near the level whose orbit meets it have translates on the
level arbitrarily close by. -/
private theorem isEmbedding_orbitRelQuotientMap_orbitTypeLevelSubMulAction
    (hlev : ∀ s ∈ h.levelSubMulAction c, ∀ O ∈ 𝓝 s, ∀ᶠ y in 𝓝 s,
      (∃ g : G, g • y ∈ h.levelSubMulAction c) →
        ∃ g : G, g • y ∈ h.levelSubMulAction c ∧ g • y ∈ O) :
    IsEmbedding (h.orbitTypeLevelSubMulAction K d c).orbitRelQuotientMap := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I') (n := ∞) (G := G) (M := M)
  -- The coadjoint stabilizer `G_c` is closed, hence a Lie group acting smoothly and properly.
  have hGc := Lie.isClosed_stabilizer_coadjointRepresentation I c
  let D := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hGc
  let _ := D.chartedSpace
  have := D.lieGroup
  have := D.finiteDimensional
  have := D.contMDiffSMul (I'' := I') (M := M)
  have : IsClosed ((Lie.coadjointRepresentation ℝ I G).stabilizer c : Set G) := hGc
  refine (h.orbitTypeLevelSubMulAction K d c).isEmbedding_orbitRelQuotientMap
    (fun _ _ hy hgy ↦ h.mem_normalizer_inf_stabilizer_of_smul_mem_orbitTypeLevelSubMulAction hy hgy)
    fun s hs O hO ↦ ?_
  obtain ⟨hsK, -, hsc⟩ := h.mem_orbitTypeLevelSubMulAction.1 hs
  have hKc : IsCompact (K : Set G) := hsK ▸ ProperSMul.isCompact_stabilizer s
  -- Near `s`, every point has a `G_c`-translate in `O` whose stabilizer in `G_c` lies in `G_s`.
  obtain ⟨U, hU, hsU, -, hstab⟩ :=
    ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le
      𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c)).toSubmodule) I'
      (G := ↥((Lie.coadjointRepresentation ℝ I G).stabilizer c)) s hO
  -- A point `y` whose orbit meets `P` has a translate `g₁ • y` on the level in `U`.
  filter_upwards [hlev s (h.mem_levelSubMulAction.2 hsc) U (hU.mem_nhds hsU)] with y hy ⟨g₀, hg₀⟩
  obtain ⟨hg₀K, hg₀d, hg₀c⟩ := h.mem_orbitTypeLevelSubMulAction.1 hg₀
  obtain ⟨g₁, hg₁c, hg₁U⟩ := hy ⟨g₀, h.mem_levelSubMulAction.2 hg₀c⟩
  obtain ⟨k, hkO, hkK⟩ := hstab _ hg₁U
  have hw : k • g₁ • y = ((k : G) * g₁) • y := by rw [Subgroup.smul_def, mul_smul]
  rw [hw, ← stabilizer_subgroupOf, ← stabilizer_subgroupOf, hsK] at hkK
  rw [hw] at hkO
  -- `w = (k g₁) • y` lies on the level, so its stabilizer lies in `G_c`, hence in `G_s = K`.
  have hwc : μ (((k : G) * g₁) • y) = c := by
    rw [mul_smul]
    exact h.apply_smul_eq_of_mem_stabilizer k.property (h.mem_levelSubMulAction.1 hg₁c)
  have hle : stabilizer G (((k : G) * g₁) • y) ≤ K := fun x hx ↦ by
    have hxc := hwc ▸ h.stabilizer_le_stabilizer_coadjointRepresentation _ hx
    have hx' : (⟨x, hxc⟩ : ↥((Lie.coadjointRepresentation ℝ I G).stabilizer c)) ∈
        (stabilizer G (((k : G) * g₁) • y)).subgroupOf _ := Subgroup.mem_subgroupOf.2 hx
    exact Subgroup.mem_subgroupOf.1 (hkK hx')
  -- `w = a • g₀ • y` has stabilizer `a K a⁻¹ ≤ K`, so `a K a⁻¹ = K` as `K` is compact.
  have hwa : ((k : G) * g₁) • y = ((k : G) * g₁ * g₀⁻¹) • g₀ • y := by
    rw [smul_smul, inv_mul_cancel_right]
  have hconj : stabilizer G (((k : G) * g₁) • y) =
      K.map (MulAut.conj ((k : G) * g₁ * g₀⁻¹)).toMonoidHom := by
    rw [hwa, stabilizer_smul_eq_stabilizer_map_conj, hg₀K]
  have hwK := hconj.trans (Lie.map_conj_eq_of_map_conj_le (I := I) hKc _ (hconj ▸ hle))
  have ha := (stabilizer_smul_eq_iff_mem_normalizer hg₀K).1 (hwa ▸ hwK)
  refine ⟨(k : G) * g₁, h.mem_orbitTypeLevelSubMulAction.2 ⟨hwK, ?_, hwc⟩, hkO⟩
  rw [hwa]
  exact (smul_mem_fixedPointsOfFinrank_iff (n := ∞) (by simp) ha).2 hg₀d

/-- The stratum map is a topological embedding, provided points near the level `μ⁻¹(c)` whose
orbit meets it have translates on the level arbitrarily close by. -/
private theorem isEmbedding_orbitTypeStratumMap_of_forall
    (hlev : ∀ s ∈ h.levelSubMulAction c, ∀ O ∈ 𝓝 s, ∀ᶠ y in 𝓝 s,
      (∃ g : G, g • y ∈ h.levelSubMulAction c) →
        ∃ g : G, g • y ∈ h.levelSubMulAction c ∧ g • y ∈ O) :
    IsEmbedding (h.orbitTypeStratumMap K d c) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  -- The stratum is the orbit space of the piece under `N_{G_c}(K)`, which has the same orbits as
  -- the Weyl group.
  let e : orbitRel.Quotient
        (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker)
        (h.orbitTypeLevelSubMulAction K d c) ≃ₜ
      orbitRel.Quotient
        ↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.orbitTypeLevelSubMulAction K d c) :=
    { toFun := Quotient.map' id fun a b ↦ (orbitRel_quotientKerToPermHom_iff _ _ a b).1
      invFun := Quotient.map' id fun a b ↦ (orbitRel_quotientKerToPermHom_iff _ _ a b).2
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      continuous_toFun := continuous_id.quotient_map' _
      continuous_invFun := continuous_id.quotient_map' _ }
  -- Both maps into `M / G` factor through the embedding `μ⁻¹(O) / G → M / G`.
  have hT := (h.orbitPreimageSubMulAction c).subtype.isEmbedding_orbitRelQuotientMap
    IsEmbedding.subtypeVal Function.surjective_id
  have hcomp : (h.orbitPreimageSubMulAction c).subtype.orbitRelQuotientMap ∘
      h.orbitTypeStratumMap K d c =
        (h.orbitTypeLevelSubMulAction K d c).orbitRelQuotientMap ∘ e :=
    funext fun q ↦ Quotient.inductionOn q fun y ↦ by
      rw [Function.comp_apply, Function.comp_apply, orbitTypeStratumMap_mk,
        MulActionHom.orbitRelQuotientMap_mk, show e (Quotient.mk _ y) = Quotient.mk _ y from rfl,
        SubMulAction.orbitRelQuotientMap_mk]
      rfl
  rw [← hT.of_comp_iff, hcomp]
  exact (h.isEmbedding_orbitRelQuotientMap_orbitTypeLevelSubMulAction hlev).comp e.isEmbedding

/-- **The strata of the reduced space at a locally closed coadjoint orbit are embedded.** Let a
σ-compact Lie group `G` act smoothly and properly on `M` with an equivariant moment map `μ`, and let
the coadjoint orbit `O` of `c` be locally closed in `𝔤*`. Then the stratum map
`P / W → μ⁻¹(O) / G` of every orbit-type piece `P` of the level `μ⁻¹(c)` is a topological
embedding: the stratum, with its quotient topology, is a subspace of the reduced space. -/
theorem isEmbedding_orbitTypeStratumMap_of_isLocallyClosed
    [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))] [SigmaCompactSpace G]
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))) :
    IsEmbedding (h.orbitTypeStratumMap K d c) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  exact h.isEmbedding_orbitTypeStratumMap_of_forall fun _ hs _ hO' ↦
    (h.levelSubMulAction c).eventually_exists_smul_mem_and_smul_mem_of_isEmbedding
      (h.isEmbedding_orbitRelQuotientMap_levelSubMulAction hO) hs hO'

/-- **The strata of the reduced space at a coadjoint-fixed value are embedded.** Let a Lie group `G`
act smoothly and properly on `M` with an equivariant moment map `μ`, and let `c` be fixed by the
coadjoint action, for instance `c = 0`. Then the stratum map `P / W → μ⁻¹(c) / G` of every
orbit-type piece `P` of the level `μ⁻¹(c)` is a topological embedding. -/
theorem isEmbedding_orbitTypeStratumMap
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g c = c) :
    IsEmbedding (h.orbitTypeStratumMap K d c) :=
  h.isEmbedding_orbitTypeStratumMap_of_forall fun _ _ _ hO ↦ by
    -- The level is `G`-invariant, so a point whose orbit meets it lies on it.
    filter_upwards [hO] with y hyO ⟨g, hg⟩
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul, h.mem_levelSubMulAction]
    simpa only [inv_smul_smul] using h.apply_smul_eq_of_mem_stabilizer
      (Representation.mem_stabilizer.2 (hc g⁻¹)) (h.mem_levelSubMulAction.1 hg)

end Embedding

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
