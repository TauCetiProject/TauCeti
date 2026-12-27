/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Submanifold
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Equivariant
public import TauCeti.Topology.Algebra.GroupAction.SubMulAction
public import Mathlib.Topology.Homotopy.Basic

import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.TubularNeighborhood.DeformationRetract
import TauCeti.GroupTheory.GroupAction.FixedPoints
import TauCeti.Topology.ContinuousMap.Glue.DisjointOpen
import TauCeti.Topology.VectorBundle.Smul

/-!
# The fixed set is an equivariant deformation retract of an invariant neighbourhood

Let a group `K` act on a Riemannian manifold `N` by smooth isometries. This file shows that the
common fixed set `N^K` is an *equivariant* strong deformation retract of a `K`-invariant open
neighbourhood `W`, inside any prescribed open neighbourhood: there are a retraction
`r : W → N^K` and a homotopy `H : [0, 1] × W → W` from `r` to the identity, fixing `N^K` at all
times, such that every stage `H_t` commutes with the action of `K`
(`TauCeti.exists_deformation_fixedPoints_subset`). The same holds for a smooth action of a compact
Lie group, with no metric given (`TauCeti.exists_deformation_fixedPoints_subset_of_compactSpace`).

Because every stage `H_t` is equivariant, the deformation passes to the Borel constructions, where
it retracts `EK ×_K W` onto `EK ×_K N^K = BK × N^K`. This is the comparison of a neighbourhood of
the fixed locus with the fixed locus itself on which the localization theorem of equivariant
cohomology rests; the comparison of `N` with `W` comes from the nonzero weights.

* **One fixed submanifold.** Let `f : M → N` be a smooth embedding of a submanifold of fixed points.
  The normal exponential is a `K`-equivariant diffeomorphism `Φ` from an open disc bundle
  `{ν | ‖ν‖ < r}` of the normal bundle, on which `K` acts linearly through the isotropy
  representation, onto an invariant open neighbourhood `W` of `f(M)`
  (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_normalExp_fixedNormalRepresentation`). The
  deformation is the fibre scaling `ν ↦ t • ν` read through `Φ`, the straight-line deformation of
  the tube (`TauCeti.IsTubularNeighborhood.deformation`). It commutes with the action because the
  isotropy representation is linear on each fibre
  (`TauCeti.SmoothEmbedding.exists_deformation_subset_of_forall_smul_eq`).
* **The whole fixed set.** The fixed set is the disjoint union of the finitely many closed sets
  `N^K_d` of the fixed points at which the fixed tangent subspace has dimension `d`
  (`TauCeti.fixedPointsOfFinrank`), each an embedded submanifold
  (`TauCeti.exists_isSmoothEmbedding_fixedPointsOfFinrank`). Since `N` is normal, these closed sets
  have pairwise disjoint open neighbourhoods (`Pairwise.exists_mem_filter_basis_of_disjoint` applied
  to their neighbourhood filters, `disjoint_nhdsSet_nhdsSet`), which contain invariant tubes
  around them with equivariant deformations. These glue to a deformation of the union of the tubes
  (`TauCeti.exists_continuousMap_prod_iUnion`).

Neither compactness of `N` nor completeness of the metric is used. The fixed set may have
components of different dimensions.

## Main results

* `TauCeti.SmoothEmbedding.exists_deformation_subset_of_forall_smul_eq`: a submanifold of fixed
  points of a group of isometries is an equivariant strong deformation retract of an invariant
  open neighbourhood.
* `TauCeti.exists_deformation_fixedPoints_subset`: the fixed set of a group of isometries is an
  equivariant strong deformation retract of an invariant open neighbourhood.
* `TauCeti.exists_deformation_fixedPoints_subset_of_compactSpace`: the same for a smooth action of
  a compact Lie group.
* `TauCeti.exists_subMulAction_homotopy_fixedPoints_of_compactSpace`: the same for a group `T`
  acting through a compact Lie group, in terms of `T`-equivariant maps.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Chapter VI, §2 (equivariant tubular neighbourhoods).
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984),
  1–28 (the localization theorem).
-/

public section

noncomputable section

open Bundle Function Manifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti

section Deformation

variable {N : Type*} [TopologicalSpace N]

/-- A deformation `Γ : [0, 1] × W → N` of a set `W` onto a subset `F`, fixing `F`, whose stages
commute with an action of `K`: it maps `W` into itself, ends in `F` at time `0`, is the identity at
time `1` and on `F`, and `Γ (t, k • w) = k • Γ (t, w)`. -/
private structure IsEquivariantDeformation (K : Type*) [SMul K N] (F W : Set N)
    (Γ : C(unitInterval × W, N)) : Prop where
  /-- Every stage maps `W` into itself. -/
  mapsTo : ∀ t w, Γ (t, w) ∈ W
  /-- At time `0` the deformation ends in `F`. -/
  zero_mem : ∀ w, Γ (0, w) ∈ F
  /-- At time `1` the deformation is the identity. -/
  one_eq : ∀ w, Γ (1, w) = w
  /-- The deformation fixes `F` at all times. -/
  eq_of_mem : ∀ t (w : W), (w : N) ∈ F → Γ (t, w) = w
  /-- Every stage commutes with the action. -/
  smul : ∀ t (k : K) (w : W) (hkw : k • (w : N) ∈ W), Γ (t, ⟨k • (w : N), hkw⟩) = k • Γ (t, w)

/-- The empty set deforms onto itself. -/
private theorem exists_isEquivariantDeformation_empty (K : Type*) [SMul K N] (F : Set N) :
    ∃ Γ : C(unitInterval × (∅ : Set N), N), IsEquivariantDeformation K F ∅ Γ :=
  ⟨⟨fun p ↦ p.2, continuous_subtypeVal.comp continuous_snd⟩, fun _ w ↦ absurd w.property id,
    fun w ↦ absurd w.property id, fun w ↦ absurd w.property id,
    fun _ w ↦ absurd w.property id, fun _ _ w ↦ absurd w.property id⟩

/-- An equivariant deformation of `W` onto `F` is a retraction `r : W → F` together with a homotopy
from `r` to the identity of `W` relative to `F`, whose stages commute with the action. -/
private theorem IsEquivariantDeformation.exists_homotopyRel {K : Type*} [SMul K N] {F W : Set N}
    (hFW : F ⊆ W) {Γ : C(unitInterval × W, N)} (hΓ : IsEquivariantDeformation K F W Γ) :
    ∃ r : C(W, F), (∀ b, r (ContinuousMap.inclusion hFW b) = b) ∧
      ∃ H : ((ContinuousMap.inclusion hFW).comp r).HomotopyRel (ContinuousMap.id W)
          {w | (w : N) ∈ F},
        ∀ (t : unitInterval) (k : K) (w : W) (hkw : k • (w : N) ∈ W),
          (H (t, ⟨k • (w : N), hkw⟩) : N) = k • (H (t, w) : N) := by
  let r : C(W, F) :=
    ⟨fun w ↦ ⟨Γ (0, w), hΓ.zero_mem w⟩,
      (Γ.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r, fun b ↦ Subtype.ext (hΓ.eq_of_mem 0 _ b.property), ?_⟩
  refine ⟨{ toFun := fun p ↦ ⟨Γ p, hΓ.mapsTo p.1 p.2⟩
            continuous_toFun := Γ.continuous.subtype_mk _
            map_zero_left := fun w ↦ rfl
            map_one_left := fun w ↦ Subtype.ext (hΓ.one_eq w)
            prop' := fun t w hw ↦
              Subtype.ext ((hΓ.eq_of_mem t w hw).trans (hΓ.eq_of_mem 0 w hw).symm) },
    hΓ.smul⟩

end Deformation

namespace SmoothEmbedding

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless] [T2Space N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {K : Type*} [Group K] [MulAction K N] [ContMDiffConstSMul J ∞ K N]

/-- The equivariant deformation of an invariant tube onto a nonempty submanifold of fixed points:
the fibre scaling of the normal bundle, read through the equivariant normal exponential. -/
private theorem exists_isEquivariantDeformation_of_nonempty [Nonempty M]
    (f : SmoothEmbedding I J ∞ M N) (hf : ∀ (k : K) (x : M), k • f x = f x)
    (hK : ∀ (k : K) (y : N) (u w : TangentSpace J y),
      inner ℝ (mfderiv J J (k • ·) y u) (mfderiv J J (k • ·) y w) = inner ℝ u w)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ W : Set N, IsOpen W ∧ range f ⊆ W ∧ W ⊆ O ∧ (∀ (k : K) y, k • y ∈ W ↔ y ∈ W) ∧
      ∃ Γ : C(unitInterval × W, N), IsEquivariantDeformation K (range f) W Γ := by
  let P := EuclideanSpace ℝ (Fin (Module.finrank ℝ V - Module.finrank ℝ E))
  have hdim : Module.finrank ℝ P = _ := finrank_euclideanSpace_fin
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let := f.normalSpaceFiberBundle hn hdim
  have := f.normalSpaceVectorBundle hn hdim
  let ν : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  obtain ⟨Φ, ρr, hΦ, hr, hsource, hΦO, hρ, htgt, hequiv, -⟩ :=
    f.exists_partialDiffeomorph_normalExp_fixedNormalRepresentation hf hK hdim hO hfO
  -- The disc bundle `Φ.source` and the normal exponential `Φ` form a tubular neighbourhood of `f`.
  have hzero (x : M) : (⟨x, 0⟩ : TotalSpace P ν) ∈ Φ.source := by
    rw [hsource, Set.mem_ofPred_eq]
    dsimp only
    exact (norm_zero (E := ν x)).trans_lt (hr x)
  have hΦzero (x : M) : Φ ⟨x, 0⟩ = f x := by
    simpa [hΦ, zeroSection] using f.normalExp_zeroSection hn x
  -- Each fibre of the disc bundle is a ball about `0`.
  have hstar (x : M) : StarConvex ℝ 0 {v : ν x | (⟨x, v⟩ : TotalSpace P ν) ∈ Φ.source} := by
    have hball : {v : ν x | (⟨x, v⟩ : TotalSpace P ν) ∈ Φ.source} = Metric.ball 0 (ρr x) := by
      ext v
      rw [Set.mem_ofPred_eq, hsource, Set.mem_ofPred_eq, mem_ball_zero_iff]
    rw [hball]
    exact (convex_ball _ _).starConvex (Metric.mem_ball_self (hr x))
  let φ := Φ.source.domRestrict Φ
  have T : IsTubularNeighborhood f Φ.source φ :=
    ⟨Φ.open_source, hzero, hstar, Φ.toOpenPartialHomeomorph.isOpenEmbedding_restrict,
      f.isEmbedding, hΦzero,
      (continuous_subtypeVal.comp continuous_fst).smul_totalSpace
        (continuous_subtypeVal.comp continuous_snd)⟩
  have hrange : range φ = Φ.target := (range_domRestrict _ _).trans Φ.image_source_eq_target
  -- The deformation of the tube is the fibre scaling of the normal bundle, read through `Φ`.
  let Γ : C(unitInterval × range φ, N) := ⟨fun p ↦ T.deformation p, by fun_prop⟩
  refine ⟨range φ, hrange ▸ Φ.open_target, T.range_f_subset, hrange ▸ hΦO, hrange ▸ htgt, Γ,
    fun t w ↦ (T.deformation (t, w)).property, fun w ↦ ?_, fun w ↦ ?_, fun t w hw ↦ ?_, ?_⟩
  · rw [show Γ (0, w) = _ from congrArg Subtype.val (T.deformation.apply_zero w),
      ContinuousMap.comp_apply, T.coe_coreMap_apply]
    exact mem_range_self _
  · exact congrArg Subtype.val (T.deformation.apply_one w)
  · exact congrArg Subtype.val (T.deformation.eq_snd t (T.range_coreMap ▸ hw))
  · rintro t k ⟨_, u, rfl⟩ hkw
    have hku : (⟨k • φ u, hkw⟩ : range φ) =
        ⟨φ ⟨_, (hρ k u).2 u.property⟩, mem_range_self _⟩ :=
      Subtype.ext (hequiv k u).symm
    simp only [Γ, ContinuousMap.coe_mk, hku, T.deformation_apply_mk]
    simp only [φ, Set.domRestrict_apply, T.coe_radialContraction]
    rw [← hequiv]
    -- Fibre scaling commutes with the isotropy representation, which is linear on each fibre.
    dsimp only
    rw [map_smul]

/-- The equivariant deformation of an invariant tube onto a submanifold of fixed points. -/
private theorem exists_isEquivariantDeformation (f : SmoothEmbedding I J ∞ M N)
    (hf : ∀ (k : K) (x : M), k • f x = f x)
    (hK : ∀ (k : K) (y : N) (u w : TangentSpace J y),
      inner ℝ (mfderiv J J (k • ·) y u) (mfderiv J J (k • ·) y w) = inner ℝ u w)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ W : Set N, IsOpen W ∧ range f ⊆ W ∧ W ⊆ O ∧ (∀ (k : K) y, k • y ∈ W ↔ y ∈ W) ∧
      ∃ Γ : C(unitInterval × W, N), IsEquivariantDeformation K (range f) W Γ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · -- With no fixed submanifold, the empty tube works.
    exact ⟨∅, isOpen_empty, by simp [range_eq_empty], empty_subset _, by simp,
      exists_isEquivariantDeformation_empty K _⟩
  · exact f.exists_isEquivariantDeformation_of_nonempty hf hK hO hfO

/-- **A submanifold of fixed points is an equivariant deformation retract of an invariant tube.**
Let a group `K` act on a Riemannian manifold `N` by smooth isometries, and let `f : M → N` be a
smooth embedding of a submanifold of fixed points. Every open neighbourhood `O` of `f(M)` contains a
`K`-invariant open neighbourhood `W` of `f(M)` with a retraction `r : W → f(M)` and a homotopy `H`
from `r` to the identity of `W`, fixing `f(M)` at all times, whose stages commute with the action:
`H_t (k • w) = k • H_t w`. No topology on `K` and no compactness is used. -/
theorem exists_deformation_subset_of_forall_smul_eq (f : SmoothEmbedding I J ∞ M N)
    (hf : ∀ (k : K) (x : M), k • f x = f x)
    (hK : ∀ (k : K) (y : N) (u w : TangentSpace J y),
      inner ℝ (mfderiv J J (k • ·) y u) (mfderiv J J (k • ·) y w) = inner ℝ u w)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ W : Set N, IsOpen W ∧ W ⊆ O ∧ (∀ (k : K) y, k • y ∈ W ↔ y ∈ W) ∧ ∃ hfW : range f ⊆ W,
      ∃ r : C(W, range f), (∀ b, r (ContinuousMap.inclusion hfW b) = b) ∧
        ∃ H : ((ContinuousMap.inclusion hfW).comp r).HomotopyRel (ContinuousMap.id W)
            {w | (w : N) ∈ range f},
          ∀ (t : unitInterval) (k : K) (w : W) (hkw : k • (w : N) ∈ W),
            (H (t, ⟨k • (w : N), hkw⟩) : N) = k • (H (t, w) : N) := by
  obtain ⟨W, hWo, hfW, hWO, hWK, Γ, hΓ⟩ := f.exists_isEquivariantDeformation hf hK hO hfO
  exact ⟨W, hWo, hWO, hWK, hfW, hΓ.exists_homotopyRel hfW⟩

end SmoothEmbedding

section FixedPoints

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [SecondCountableTopology N]

section Isometry

variable [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]
  {K : Type*} [Group K] [MulAction K N] [ContMDiffConstSMul I ∞ K N]

/-- An equivariant tube around the part `N^K_d` of the fixed set of dimension `d`, inside a given
open neighbourhood `U` of it. -/
private theorem exists_isEquivariantDeformation_fixedPointsOfFinrank
    (hK : ∀ (k : K) (y : N) (u w : TangentSpace I y),
      inner ℝ (mfderiv I I (k • ·) y u) (mfderiv I I (k • ·) y w) = inner ℝ u w)
    (d : ℕ) {U : Set N} (hU : IsOpen U) (hdU : fixedPointsOfFinrank I K N d ⊆ U) :
    ∃ W : Set N, IsOpen W ∧ fixedPointsOfFinrank I K N d ⊆ W ∧ W ⊆ U ∧
      (∀ (k : K) y, k • y ∈ W ↔ y ∈ W) ∧
      ∃ Γ : C(unitInterval × W, N),
        IsEquivariantDeformation K (fixedPointsOfFinrank I K N d) W Γ := by
  rcases (fixedPointsOfFinrank I K N d).eq_empty_or_nonempty with hd | ⟨p, hp⟩
  · exact ⟨∅, isOpen_empty, hd.subset, empty_subset _, by simp,
      exists_isEquivariantDeformation_empty K _⟩
  -- `N^K_d` is a submanifold modelled on the fixed tangent subspace at `p`, of dimension `d`.
  let L : Submodule ℝ E := fixedTangentSubspace I K p
  obtain ⟨C, hman, hemb, -⟩ := exists_isSmoothEmbedding_fixedPointsOfFinrank hK (L := L)
    (mem_fixedPointsOfFinrank.1 hp).2
  let := C
  have := hman
  let f := SmoothEmbedding.ofIsSmoothEmbedding _ hemb
  have hfd : range f = fixedPointsOfFinrank I K N d := by
    rw [SmoothEmbedding.coe_ofIsSmoothEmbedding, Subtype.range_coe]
  have hf (k : K) (x : fixedPointsOfFinrank I K N d) : k • f x = f x := by
    simpa only [f, SmoothEmbedding.ofIsSmoothEmbedding_apply] using
      (mem_fixedPointsOfFinrank.1 x.property).1 k
  rw [← hfd] at hdU ⊢
  exact f.exists_isEquivariantDeformation hf hK hU hdU

/-- **The fixed set of a group of isometries is an equivariant deformation retract of an invariant
neighbourhood.** Let a group `K` act on a Riemannian manifold `N` by smooth isometries. Every open
neighbourhood `O` of the fixed set `N^K` contains a `K`-invariant open neighbourhood `W` of `N^K`
with a retraction `r : W → N^K` and a homotopy `H` from `r` to the identity of `W`, fixing `N^K` at
all times, whose stages commute with the action: `H_t (k • w) = k • H_t w`. The fixed set may have
components of different dimensions; no topology on `K` and no compactness is used. -/
theorem exists_deformation_fixedPoints_subset
    (hK : ∀ (k : K) (y : N) (u w : TangentSpace I y),
      inner ℝ (mfderiv I I (k • ·) y u) (mfderiv I I (k • ·) y w) = inner ℝ u w)
    {O : Set N} (hO : IsOpen O) (hFO : MulAction.fixedPoints K N ⊆ O) :
    ∃ W : Set N, IsOpen W ∧ W ⊆ O ∧ (∀ (k : K) y, k • y ∈ W ↔ y ∈ W) ∧
      ∃ hFW : MulAction.fixedPoints K N ⊆ W,
      ∃ r : C(W, MulAction.fixedPoints K N), (∀ b, r (ContinuousMap.inclusion hFW b) = b) ∧
        ∃ H : ((ContinuousMap.inclusion hFW).comp r).HomotopyRel (ContinuousMap.id W)
            {w | (w : N) ∈ MulAction.fixedPoints K N},
          ∀ (t : unitInterval) (k : K) (w : W) (hkw : k • (w : N) ∈ W),
            (H (t, ⟨k • (w : N), hkw⟩) : N) = k • (H (t, w) : N) := by
  -- The fixed set is the disjoint union of the closed sets `N^K_d`, `d ≤ dim N`.
  let F : Fin (Module.finrank ℝ E + 1) → Set N := fun d ↦ fixedPointsOfFinrank I K N d
  have hFix : MulAction.fixedPoints K N = ⋃ d, F d := by
    refine Subset.antisymm (fun y hy ↦ mem_iUnion.2 ⟨⟨_, Nat.lt_succ_of_le
      (Submodule.finrank_le (fixedTangentSubspace I K y))⟩, mem_fixedPointsOfFinrank.2 ⟨hy, rfl⟩⟩)
      (iUnion_subset fun d ↦ fixedPointsOfFinrank_subset_fixedPoints _)
  -- Since `N` is normal, the `F d` have pairwise disjoint open neighbourhoods `U d`.
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  have hFd : Pairwise (Disjoint on fun d ↦ 𝓝ˢ (F d)) := fun d d' hdd' ↦
    disjoint_nhdsSet_nhdsSet (isClosed_fixedPointsOfFinrank hK d)
      (isClosed_fixedPointsOfFinrank hK d')
      ((pairwise_disjoint_fixedPointsOfFinrank I K N).comp_of_injective Fin.val_injective hdd')
  obtain ⟨U, hU, hUd⟩ := hFd.exists_mem_filter_basis_of_disjoint fun d ↦ hasBasis_nhdsSet (F d)
  -- Each `F d` has an equivariant tube inside `O ∩ U d`; these tubes are pairwise disjoint.
  choose W hWo hFW hWU hWK Γ hΓ using fun d : Fin (Module.finrank ℝ E + 1) ↦
    exists_isEquivariantDeformation_fixedPointsOfFinrank hK d (hO.inter (hU d).1)
      fun y hy ↦ ⟨hFO (fixedPointsOfFinrank_subset_fixedPoints _ hy), (hU d).2 hy⟩
  have hWd : Pairwise (Disjoint on W) := fun d d' hdd' ↦
    (hUd hdd').mono (fun y hy ↦ (hWU d hy).2) fun y hy ↦ (hWU d' hy).2
  -- The deformations glue on the union of the tubes.
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_prod_iUnion hWo hWd Γ
  have hmem {y : N} : y ∈ ⋃ d, W d ↔ ∃ d, y ∈ W d := mem_iUnion
  have hFW' : MulAction.fixedPoints K N ⊆ ⋃ d, W d := hFix ▸ iUnion_mono hFW
  refine ⟨⋃ d, W d, isOpen_iUnion hWo, iUnion_subset fun d ↦ (hWU d).trans inter_subset_left,
    fun k y ↦ by simp only [hmem, hWK], hFW',
    IsEquivariantDeformation.exists_homotopyRel (Γ := Ψ) hFW' ?_⟩
  refine ⟨fun t w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, fun t w hw ↦ ?_, fun t k w hkw ↦ ?_⟩ <;>
    obtain ⟨d, hd⟩ := hmem.1 w.property
  · rw [hΨ d t w hd]
    exact mem_iUnion_of_mem d ((hΓ d).mapsTo t _)
  · rw [hΨ d 0 w hd, hFix]
    exact mem_iUnion_of_mem d ((hΓ d).zero_mem _)
  · rw [hΨ d 1 w hd]
    exact (hΓ d).one_eq _
  · rw [hΨ d t w hd]
    rw [hFix] at hw
    obtain ⟨d', hd'⟩ := mem_iUnion.1 hw
    obtain rfl : d = d' := by_contra fun hne ↦ (hWd hne).ne_of_mem hd (hFW d' hd') rfl
    exact (hΓ d).eq_of_mem t _ hd'
  · rw [hΨ d t _ ((hWK d k w).2 hd), hΨ d t w hd]
    exact (hΓ d).smul t k ⟨w, hd⟩ ((hWK d k w).2 hd)

end Isometry

variable {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (IK : ModelWithCorners ℝ EK HK) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [ChartedSpace HK K] [IsManifold IK ∞ K]
  [MulAction K N] [ContMDiffSMul IK I ∞ K N]

variable (I) in
include I IK in
/-- **The fixed set of a compact Lie group is an equivariant deformation retract of an invariant
neighbourhood.** Let a compact Lie group `K` act smoothly on a second countable manifold `N`, for
instance a torus. Every open neighbourhood `O` of the fixed set `N^K` contains a `K`-invariant open
neighbourhood `W` of `N^K` with a retraction `r : W → N^K` and a homotopy `H` from `r` to the
identity of `W`, fixing `N^K` at all times, whose stages commute with the action:
`H_t (k • w) = k • H_t w`. No metric is given: the deformation is built from the normal exponential
of an invariant metric obtained by averaging. -/
theorem exists_deformation_fixedPoints_subset_of_compactSpace
    {O : Set N} (hO : IsOpen O) (hFO : MulAction.fixedPoints K N ⊆ O) :
    ∃ W : Set N, IsOpen W ∧ W ⊆ O ∧ (∀ (k : K) y, k • y ∈ W ↔ y ∈ W) ∧
      ∃ hFW : MulAction.fixedPoints K N ⊆ W,
      ∃ r : C(W, MulAction.fixedPoints K N), (∀ b, r (ContinuousMap.inclusion hFW b) = b) ∧
        ∃ H : ((ContinuousMap.inclusion hFW).comp r).HomotopyRel (ContinuousMap.id W)
            {w | (w : N) ∈ MulAction.fixedPoints K N},
          ∀ (t : unitInterval) (k : K) (w : W) (hkw : k • (w : N) ∈ W),
            (H (t, ⟨k • (w : N), hkw⟩) : N) = k • (H (t, w) : N) := by
  have : ContMDiffConstSMul I ∞ K N := ContMDiffSMul.contMDiffConstSMul IK
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  -- Prove it for a `K`-invariant smooth metric, obtained by averaging.
  exact of_forall_riemannianBundle_inner_mfderiv (I := I) (M := N) IK K fun hK ↦
    exists_deformation_fixedPoints_subset hK hO hFO

variable (I) in
include I IK in
/-- **The fixed locus as an equivariant deformation retract, through equivariant maps.** Let a
compact Lie group `K` act smoothly on a second countable manifold `N`, and let a group `T` act on
`N` through `K`: each `t` acts as an element `φ t` of `K`, and the points fixed by `T` are fixed by
`K`. Then the fixed locus `N^T` has a `T`-invariant open neighbourhood `V` with a continuous
`T`-equivariant retraction `r : V → N^T`, and a homotopy through `T`-equivariant maps from `r`,
followed by the inclusion `N^T → V`, to the identity of `V`. -/
theorem exists_subMulAction_homotopy_fixedPoints_of_compactSpace {T : Type*} [Group T]
    [MulAction T N] (φ : T → K) (hφ : ∀ (t : T) (x : N), t • x = φ t • x)
    (hfix : MulAction.fixedPoints T N ⊆ MulAction.fixedPoints K N) :
    ∃ (V : SubMulAction T N) (hFV : SubMulAction.fixedPoints T N ≤ V)
      (r : V →[T] SubMulAction.fixedPoints T N) (hr : Continuous r), IsOpen (V : Set N) ∧
      (∀ x, r (SubMulAction.inclusionOfLE hFV x) = x) ∧
      ∃ D : ContinuousMap.Homotopy ⟨SubMulAction.inclusionOfLE hFV ∘ r,
          (SubMulAction.continuous_inclusionOfLE hFV).comp hr⟩ (ContinuousMap.id V),
        ∀ (s : unitInterval) (t : T) (v : V), D (s, t • v) = t • D (s, v) := by
  -- The fixed set of `K` is an equivariant deformation retract of an invariant open `W`.
  have hKT := fixedPoints_subset_fixedPoints_of_smul_eq φ hφ
  obtain ⟨W, hWo, -, hWinv, hFW, r, hr, D, hD⟩ :=
    exists_deformation_fixedPoints_subset_of_compactSpace (N := N) (K := K) I IK
      isOpen_univ (subset_univ _)
  -- Read `W` as a sub-`T`-action, and the retraction as a `T`-map.
  let V : SubMulAction T N :=
    { carrier := W
      smul_mem' t x hx := by rw [hφ]; exact (hWinv _ x).mpr hx }
  have hFV : SubMulAction.fixedPoints T N ≤ V :=
    fun x hx ↦ hFW (hfix (SubMulAction.mem_fixedPoints.mp hx))
  let r' : V →[T] SubMulAction.fixedPoints T N :=
    { toFun v := ⟨r ⟨v, v.property⟩,
        SubMulAction.mem_fixedPoints.mpr (hKT (r ⟨v, v.property⟩).property)⟩
      map_smul' t v := by
        -- The deformation is equivariant at time `0`, so `r` is constant on `K`-orbits.
        have h0 := hD 0 (φ t) ⟨v, v.property⟩ (by rw [← hφ]; exact (t • v).property)
        simp only [D.apply_zero, ContinuousMap.comp_apply, ContinuousMap.inclusion_apply_coe] at h0
        rw [SubMulAction.fixedPoints.smul_eq_self]
        refine Subtype.ext ?_
        simp only [SubMulAction.val_smul, hφ]
        exact h0.trans ((r ⟨v, v.property⟩).property (φ t)) }
  have hr'_apply (v : V) : (r' v : N) = r ⟨v, v.property⟩ := rfl
  have hi_apply (x) : (SubMulAction.inclusionOfLE hFV x : N) = x := by simp
  have hr' : Continuous r' :=
    (r.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtypeVal.subtype_mk _
  refine ⟨V, hFV, r', hr', hWo, fun b ↦ ?_, ?_⟩
  · -- `r'` is a left inverse of the inclusion, since `r` retracts `W` onto the fixed set of `K`.
    have hb : (b : N) ∈ MulAction.fixedPoints K N :=
      hfix (SubMulAction.mem_fixedPoints.mp b.property)
    have e : (⟨SubMulAction.inclusionOfLE hFV b, (SubMulAction.inclusionOfLE hFV b).property⟩ : W) =
        ContinuousMap.inclusion hFW ⟨b, hb⟩ :=
      Subtype.ext (by simp only [ContinuousMap.inclusion_apply_coe, hi_apply])
    exact Subtype.ext (by rw [hr'_apply, e, hr])
  · -- The deformation, read on `V`.
    let D' : ContinuousMap.Homotopy ⟨SubMulAction.inclusionOfLE hFV ∘ r',
        (SubMulAction.continuous_inclusionOfLE hFV).comp hr'⟩ (ContinuousMap.id V) :=
      { toFun p := ⟨D (p.1, ⟨p.2, p.2.property⟩), (D (p.1, ⟨p.2, p.2.property⟩)).property⟩
        continuous_toFun := (continuous_subtypeVal.comp (D.continuous.comp (continuous_fst.prodMk
          ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)))).subtype_mk _
        map_zero_left v := Subtype.ext (by
          simp only [D.apply_zero, ContinuousMap.comp_apply, ContinuousMap.inclusion_apply_coe,
            ContinuousMap.coe_mk, Function.comp_apply, hi_apply, hr'_apply])
        map_one_left v := Subtype.ext (by simp only [D.apply_one, ContinuousMap.id_apply]) }
    have hD'_apply (p : unitInterval × V) : (D' p : N) = D (p.1, ⟨p.2, p.2.property⟩) := rfl
    refine ⟨D', fun s t v ↦ Subtype.ext ?_⟩
    have hw : φ t • (v : N) ∈ W := by rw [← hφ]; exact (t • v).property
    simpa only [SubMulAction.val_smul, hD'_apply, hφ] using hD s (φ t) ⟨v, v.property⟩ hw

end FixedPoints

end TauCeti
