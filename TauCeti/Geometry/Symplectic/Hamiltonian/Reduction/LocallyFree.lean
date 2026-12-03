/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace
public import TauCeti.Geometry.Symplectic.Manifold.Opens

import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Topology.Algebra.GroupAction.SliceChart

/-!
# The level form on the slices of a locally free level

Let a Lie group `G` act smoothly and properly by symplectomorphisms on a symplectic manifold
`(M, σ)`, with coadjoint-equivariant moment map `μ : M → 𝔤*`, let `c` be a regular value of `μ`,
and let `G_c` be the coadjoint stabilizer of `c`, acting on the level `Z = μ⁻¹(c)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction`), a smooth manifold with
inclusion `i : Z → M`. When `G_c` acts only *locally freely* on `Z`, with finite but possibly
nontrivial stabilizers, the orbit space `Z / G_c` is an orbifold rather than a manifold, and the
reduced symplectic form lives on its orbifold charts. This file constructs those charts together
with their symplectic forms.

**Local freeness.** At a point `z ∈ Z`, the isotropy algebra of `G_c` acting on `Z` is trivial
exactly when the stabilizer of `z` in `G` is discrete
(`isotropy_levelSubMulAction_eq_bot_iff`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). Where `σ` is nondegenerate this is also exactly
when `dμ_z` is surjective
(`differential_surjective_iff_discreteTopology_stabilizer_levelSubMulAction`, in the same
namespace), so a level on which `G_c` acts locally freely is a regular level.

**The null directions of the level form.** At a point `z ∈ Z` where `σ` is nondegenerate, a
tangent vector `u ∈ T_z Z` satisfies `σ(di u, di u') = 0` for every `u' ∈ T_z Z` exactly when `u`
lies in the orbit tangent space `Lie(G_c) · z` of `G_c`
(`forall_eval₂_mfderiv_coe_eq_zero_iff_mem_orbitTangent`, in the same namespace). Indeed
`T_z Z = ker dμ_z` is the `σ`-orthogonal of `𝔤 · z`, so the null directions are carried into
`ker dμ_z ∩ 𝔤 · z = 𝔤_c · z`, and the inclusion carries `Lie(G_c) · z` onto `𝔤_c · z`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.map_mfderiv_coe_orbitTangent_levelSubMulAction`).
This is the kernel formula `ker (i^* σ)_z = 𝔤_c · z`, with no freeness of the action.

**Slices.** Consequently `i^* σ` is nondegenerate on every submanifold of `Z` transverse to the
`G_c`-orbits: if `s : S → Z` has injective differential at `v` whose image is a complement of
`Lie(G_c) · s(v)`, then `(i ∘ s)^* σ` is nondegenerate at `v`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero`).
At a locally free point `x ∈ Z`, the finite-isotropy slice theorem
(`ProperSMul.exists_slice_of_isotropy_eq_bot`) supplies such a slice `s : V → Z` through `x` on a
neighbourhood `U` of `0` in a complement `V ⊆ T_x Z` of `Lie(G_c) · x`, invariant under the linear
action `ρ` of the finite stabilizer `K = (G_c)_x` by its differentials. Points of `U` on one
`G_c`-orbit differ by an element of `K`, and `v ↦ [s v]` is a continuous open map `U → Z / G_c`,
so it identifies `U / K` with an open subset of `Z / G_c`: an orbifold chart. On this chart
(`exists_slice_isSymplectic_mpullback`, in the same namespace):

* the pulled back level form `(i ∘ s)^* σ` is a symplectic form on `U`: it is closed because `σ`
  is, and nondegenerate by the transversality of the slice;
* it is invariant under the arrows `ρ k`, `k ∈ K`, of the chart, since `s (ρ k v) = k • s v` and
  `G` preserves `σ`.

Every element of `K` is kept, including those acting trivially on the slice: for the circle
acting on `ℂ²` with weights `(2, 2)` every point of a nonzero level has stabilizer `ℤ / 2`, and
the chart retains it. No freeness of `G_c` on the level and no quotient manifold is used.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `isotropy_levelSubMulAction_eq_bot_iff`: `G_c` is locally free at a point of the level exactly
  when its stabilizer in `G` is discrete.
* `forall_eval₂_mfderiv_coe_eq_zero_iff_mem_orbitTangent`: the null directions of the level form
  are the orbit directions of `G_c`.
* `eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero`: the level form is nondegenerate on a slice
  transverse to the orbits.
* `exists_slice_isSymplectic_mpullback`: at a locally free point, a finite-isotropy slice on which
  the level form pulls back to a symplectic form invariant under the stabilizer.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.5 (reduction at values with finite stabilizers, and orbifolds).
* E. Meinrenken, *Symplectic geometry*, lecture notes, University of Toronto, 2000, Theorem 8.2
  (`c` is a regular value exactly when the stabilizers along `μ⁻¹(c)` are discrete).
-/

public section

noncomputable section

open Module Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {n : ℕ}
  (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)

/-! ### Locally free points of the level -/

/-- **Local freeness on the level.** At a point `z` of the regular level `μ⁻¹(c)`, the isotropy
algebra of the coadjoint stabilizer `G_c`, with the Lie group structure `d`, acting on the level is
trivial exactly when the stabilizer of `z` in `G` is discrete. -/
theorem isotropy_levelSubMulAction_eq_bot_iff [T2Space M] (z : h.levelSubMulAction c) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        𝓘(ℝ, Fin n → ℝ) (h.levelSubMulAction c)).isotropy z = ⊥ ↔
      DiscreteTopology (MulAction.stabilizer G (z : M)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let := d.chartedSpace
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
  rw [← h.discreteTopology_stabilizer_levelSubMulAction_iff,
    Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (I := 𝓘(ℝ, F))
      (I' := 𝓘(ℝ, Fin n → ℝ))]

/-! ### The null directions of the level form -/

/-- **The null directions of the level form are the stabilizer orbit directions.** At a point
`z` of the regular level `μ⁻¹(c)` where `σ` is nondegenerate, a tangent vector `u` to the level
satisfies `σ(di u, di u') = 0` for every tangent vector `u'` to the level exactly when `u` lies in
the orbit tangent space of the coadjoint stabilizer `G_c`, with the Lie group structure `d`. Here
`i` is the inclusion of the level. -/
theorem forall_eval₂_mfderiv_coe_eq_zero_iff_mem_orbitTangent (z : h.levelSubMulAction c)
    (hσz : (σ.bilinFormAt (z : M)).Nondegenerate) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    ∀ u : TangentSpace 𝓘(ℝ, Fin n → ℝ) z,
        (∀ u', SmoothBundleForm.eval₂ σ (z : M)
            (mfderiv 𝓘(ℝ, Fin n → ℝ) I' (Subtype.val : h.levelSubMulAction c → M) z u)
            (mfderiv 𝓘(ℝ, Fin n → ℝ) I' (Subtype.val : h.levelSubMulAction c → M) z u') = 0) ↔
          u ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, F)
            ((Lie.coadjointRepresentation ℝ I G).stabilizer c) 𝓘(ℝ, Fin n → ℝ)
            (h.levelSubMulAction c)).orbitTangent z := by
  let := d.chartedSpace
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  intro u
  have hz : μ z = c := h.mem_levelSubMulAction.1 z.property
  set di := (mfderiv 𝓘(ℝ, Fin n → ℝ) I' (Subtype.val : h.levelSubMulAction c → M) z).toLinearMap
  have hdi : Function.Injective di := hemb.isImmersion.mfderiv_injective (by simp) z
  have hrange := h.range_mfderiv_coe_levelSubMulAction hreg hn z
  -- `di` carries the orbit directions of `G_c` onto `𝔤_c · z`.
  have hmap := h.map_mfderiv_coe_orbitTangent_levelSubMulAction hreg hn d z
  constructor
  · intro hu
    -- `di u` lies in `ker dμ_z` and is `σ`-orthogonal to it, and these vectors form `𝔤_c · z`.
    have hmem : di u ∈ LinearMap.ker (h.differential z) ⊓
        (σ.bilinFormAt (z : M)).orthogonal (LinearMap.ker (h.differential z)) := by
      refine ⟨hrange ▸ ⟨u, rfl⟩, (LinearMap.BilinForm.mem_orthogonal_iff).2 fun w hw ↦ ?_⟩
      obtain ⟨u', rfl⟩ := hrange ▸ hw
      rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_swap]
      exact neg_eq_zero.2 (hu u')
    rw [h.ker_differential_inf_orthogonal hσz (h.momentCocycle_eq_zero z), hz, ← hmap] at hmem
    obtain ⟨o, ho, hou⟩ := hmem
    exact hdi hou ▸ ho
  · intro hu u'
    -- `di u` lies in `𝔤_c · z ⊆ 𝔤 · z` and `di u'` in its `σ`-orthogonal `ker dμ_z`.
    obtain ⟨η, -, hη⟩ := hmap ▸ Submodule.mem_map_of_mem (f := di) hu
    have hu' : di u' ∈ LinearMap.ker (h.differential z) := hrange ▸ ⟨u', rfl⟩
    rw [h.ker_differential, LinearMap.BilinForm.mem_orthogonal_iff] at hu'
    have := hu' (di u) (hη ▸ (InfinitesimalAction.mem_orbitTangent_iff _ _).2
      ⟨η, by rw [InfinitesimalAction.eval_apply]⟩)
    rwa [SmoothForm.bilinFormAt_apply] at this

/-- **The level form is nondegenerate on slices.** Let `s : S → μ⁻¹(c)` be a map into the regular
level whose differential at `v` is injective with image a complement of the
orbit tangent space of the coadjoint stabilizer `G_c` at `s v`. If `σ` is nondegenerate at `s v`,
then the pullback of `σ` along `i ∘ s`, for the inclusion `i` of the level, is nondegenerate at
`v`: a tangent vector `w` at `v` with
`σ(d(i ∘ s) w, d(i ∘ s) w') = 0` for every `w'` is zero. -/
theorem eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero {ES HS S : Type*} [NormedAddCommGroup ES]
    [NormedSpace ℝ ES] [TopologicalSpace HS] {J : ModelWithCorners ℝ ES HS} [TopologicalSpace S]
    [ChartedSpace HS S] (s : S → h.levelSubMulAction c) {v : S}
    (hσv : (σ.bilinFormAt (s v : M)).Nondegenerate) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    Function.Injective (mfderiv J 𝓘(ℝ, Fin n → ℝ) s v) →
      IsCompl ((InfinitesimalAction.fundamental 𝓘(ℝ, F)
          ((Lie.coadjointRepresentation ℝ I G).stabilizer c) 𝓘(ℝ, Fin n → ℝ)
          (h.levelSubMulAction c)).orbitTangent (s v))
        (LinearMap.range (mfderiv J 𝓘(ℝ, Fin n → ℝ) s v).toLinearMap) →
      ∀ w : TangentSpace J v,
        (∀ w', SmoothBundleForm.eval₂ σ (s v : M)
            (mfderiv J I' (fun y ↦ (s y : M)) v w) (mfderiv J I' (fun y ↦ (s y : M)) v w') = 0) →
          w = 0 := by
  let := d.chartedSpace
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  intro hinj hcompl w hw
  -- Where `s` is not differentiable its differential vanishes, so injectivity forces `w = 0`.
  by_cases hs : MDifferentiableAt J 𝓘(ℝ, Fin n → ℝ) s v
  swap
  · exact hinj (by rw [mfderiv_zero_of_not_mdifferentiableAt hs]; rfl)
  set O := (InfinitesimalAction.fundamental 𝓘(ℝ, F)
    ((Lie.coadjointRepresentation ℝ I G).stabilizer c) 𝓘(ℝ, Fin n → ℝ)
    (h.levelSubMulAction c)).orbitTangent (s v)
  set ds := mfderiv J 𝓘(ℝ, Fin n → ℝ) s v
  set di := mfderiv 𝓘(ℝ, Fin n → ℝ) I' (Subtype.val : h.levelSubMulAction c → M) (s v)
  -- The differential of `i ∘ s` is `di ∘ ds`.
  have hcomp (w : TangentSpace J v) : mfderiv J I' (fun y ↦ (s y : M)) v w = di (ds w) :=
    mfderiv_comp_apply (I' := 𝓘(ℝ, Fin n → ℝ)) (g := Subtype.val) v
      (hemb.contMDiff.mdifferentiableAt (by simp)) hs w
  have hnull := h.forall_eval₂_mfderiv_coe_eq_zero_iff_mem_orbitTangent hreg hn d (s v) hσv
  -- `ds w` is null for the level form: it pairs to zero with the image of `ds`, by hypothesis,
  -- and with the orbit directions, which are null.
  have hdsw : ds w ∈ O := by
    refine (hnull (ds w)).1 fun u' ↦ ?_
    obtain ⟨o, ho, r, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hcompl.sup_eq_top ▸
      Submodule.mem_top (x := u'))
    have h1 : SmoothBundleForm.eval₂ σ (s v : M) (di (ds w)) (di o) = 0 := by
      rw [SmoothBundleForm.eval₂_swap, (hnull o).2 ho (ds w), neg_zero]
    have h2 := hw w'
    rw [hcomp, hcomp] at h2
    rw [map_add, SmoothBundleForm.eval₂_add_right, h1, zero_add]
    exact h2
  -- It lies in the image of `ds` too, so it is zero, and `ds` is injective.
  have hzero : ds w = 0 := (Submodule.disjoint_def.1 hcompl.disjoint) _ hdsw ⟨w, rfl⟩
  exact hinj (hzero.trans (map_zero ds).symm)

/-! ### Symplectic slices at locally free points -/

omit [FiniteDimensional ℝ F] in
/-- **Symplectic slices of a locally free level.** Let `G` act properly by symplectomorphisms on a
symplectic manifold `(M, σ)`, let `c` be a regular value of the equivariant moment map `μ`, and let
`x` be a point of the level `μ⁻¹(c)` with discrete stabilizer in `G`, so that the coadjoint
stabilizer `G_c`, with the Lie group structure `d`, acts locally freely at `x` and its stabilizer
`K` of `x` is finite. There are a complement `V` of the orbit tangent space of `G_c` in the tangent
space `T_x μ⁻¹(c)`, the representation `ρ` of `K` on `V` by the differentials `dk_x`, a slice
`s : V → μ⁻¹(c)` through `s 0 = x` and an open neighbourhood `U` of `0` in `V`, such that

* the slice map `(g, v) ↦ g • s v` is a local diffeomorphism on `G_c × U`;
* each `k ∈ K` maps `U` to itself by `ρ k`, through maps `r k : U → U`, and `s (ρ k v) = k • s v`;
* for `v, w ∈ U`, an element `g ∈ G_c` carries `s v` to `s w` exactly when `g ∈ K` and
  `ρ g v = w`;
* the map `v ↦ [s v]` from `U` to the reduced space `μ⁻¹(c) / G_c` is continuous and open;
* the level form, pulled back to `U` along `i ∘ s` for the inclusion `i` of the level, is a
  symplectic form on `U`, invariant under each `r k`.

So `v ↦ [s v]` identifies `U / K` with an open neighbourhood of the orbit of `x` in the reduced
space `μ⁻¹(c) / G_c`: an orbifold chart, on which the pulled back level form is a symplectic form
invariant under the arrows `ρ k`. -/
theorem exists_slice_isSymplectic_mpullback [ProperSMul G M] (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (x : h.levelSubMulAction c) (hx : DiscreteTopology (MulAction.stabilizer G (x : M))) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    ∃ (V : Submodule ℝ (Fin n → ℝ))
      (ρ : ContRepresentation ℝ
        (MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) x) V)
      (s : V → h.levelSubMulAction c) (U : Opens V)
      (r : MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) x → U → U)
      (hs : ContMDiff 𝓘(ℝ, V) I' ∞ (fun v : U ↦ (s v : M)))
      (hr : ∀ k, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (r k)),
      (∀ k v, (ρ k v : Fin n → ℝ) =
        mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (fun y : h.levelSubMulAction c ↦ (k : _) • y) x
          (v : Fin n → ℝ)) ∧
      (0 : V) ∈ U ∧ s 0 = x ∧
      IsLocalDiffeomorphOn (𝓘(ℝ, F).prod 𝓘(ℝ, V)) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × V ↦ p.1 • s p.2)
        (univ ×ˢ (U : Set V)) ∧
      (∀ k (v : U), (r k v : V) = ρ k v ∧ s (ρ k v) = (k : _) • s v) ∧
      (∀ (g : (Lie.coadjointRepresentation ℝ I G).stabilizer c), ∀ v ∈ U, ∀ w ∈ U,
        g • s v = s w ↔ ∃ hg : g ∈ MulAction.stabilizer _ x, ρ ⟨g, hg⟩ v = w) ∧
      Continuous (fun v : U ↦ Quotient.mk (MulAction.orbitRel
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)) (s v)) ∧
      IsOpenMap (fun v : U ↦ Quotient.mk (MulAction.orbitRel
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)) (s v)) ∧
      IsSymplectic (SmoothForm.mpullback _ hs σ) ∧
      ∀ k, SmoothForm.mpullback (r k) (hr k) (SmoothForm.mpullback _ hs σ) =
        SmoothForm.mpullback _ hs σ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  let := d.chartedSpace
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  have := h.properSMul_levelSubMulAction (c := c)
  have := d.finiteDimensional
  have hiso := (h.isotropy_levelSubMulAction_eq_bot_iff hreg hn d x).2 hx
  obtain ⟨V, ρ, s, U, -, hρ, hU, h0U, hs0, -, hsU, hloc, hUinv, hiff⟩ :=
    ProperSMul.exists_slice_of_isotropy_eq_bot 𝓘(ℝ, F) hiso
  let U' : Opens V := ⟨U, hU⟩
  have hsU' : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (fun v : U' ↦ s v) := fun v ↦
    ((hsU v v.property).contMDiffAt (hU.mem_nhds v.property)).comp v
      contMDiff_subtypeVal.contMDiffAt
  have hs : ContMDiff 𝓘(ℝ, V) I' ∞ (fun v : U' ↦ (s v : M)) := hemb.contMDiff.comp hsU'
  let r (k : MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) x)
      (v : U') : U' := ⟨ρ k v, (hUinv k v v.property).1⟩
  have hr (k) : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (r k) :=
    (ContMDiff.subtypeVal_comp_iff U' (r k)).1
      ((ρ k).contDiff.contMDiff.comp contMDiff_subtypeVal)
  refine ⟨V, ρ, s, U', r, hs, hr, hρ, h0U, hs0, hloc, fun k v ↦ ⟨rfl, (hUinv k v v.property).2⟩,
    hiff, continuous_quot_mk.comp hsU'.continuous,
    TauCeti.MulAction.isOpenMap_quotientMk_slice hU hloc.isLocalHomeomorphOn,
    ⟨hσ.isClosed.mpullback _ _, ?_⟩, fun k ↦ ?_⟩
  · -- Nondegeneracy: the slice is transverse to the orbits at each of its points.
    rw [isNondegenerate_iff_separatingLeft]
    intro v w hw
    have hvU : (v : V) ∈ U := v.property
    obtain ⟨-, hinj, hcompl⟩ := (isLocalDiffeomorphAt_smul_slice_iff (I := 𝓘(ℝ, F))
      hsU hU hvU).1 (hloc ⟨(1, v), mem_univ _, hvU⟩)
    refine h.eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero hreg hn d s
      (hσ.isNondegenerate.nondegenerate_bilinFormAt (s v : M)) hinj hcompl w fun w' ↦ ?_
    -- On the open set `U` the differential of `i ∘ s` is that of the slice map on `V`.
    exact (eval₂_mpullback_comp_subtype_val (g := fun y : V ↦ (s y : M)) hs σ v w w').symm.trans
      (hw w')
  · -- Invariance: `i ∘ s ∘ r k` is `i ∘ s` followed by `k`, which preserves `σ`.
    rw [SmoothForm.mpullback_mpullback_of_comp_eq (hr k) hs hs
      (ContMDiffSMul.contMDiff_const_smul (I := I)
        ((k : (Lie.coadjointRepresentation ℝ I G).stabilizer c) : G))
      (funext fun v ↦ ?_), hG]
    simp only [Function.comp_apply]
    rw [(hUinv k v v.property).2, SubMulAction.val_smul, Subgroup.smul_def]

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
