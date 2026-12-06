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
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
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
exactly when the stabilizer of `z` in `G` is discrete: the stabilizer of `z` in `G_c` is discrete
exactly when its stabilizer in `G` is (`discreteTopology_stabilizer_levelSubMulAction_iff`, in the
namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), and a stabilizer is discrete exactly
when its isotropy algebra is trivial
(`TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot`).
Where `σ` is nondegenerate this is also exactly when `dμ_z` is surjective
(`differential_surjective_iff_discreteTopology_stabilizer_levelSubMulAction`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), so a level on which `G_c` acts locally freely is
a regular level.

**The null directions of the level form.** At a point `z ∈ Z` where `σ` is nondegenerate, the
kernel of the level form `(i^* σ)_z` on `T_z Z` is the orbit tangent space `Lie(G_c) · z` of
`G_c` (`ker_bilinFormAt_mpullback_coe_levelSubMulAction`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). This is the kernel formula
`ker (i^* σ)_z = 𝔤_c · z`, with no freeness of the action.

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

**Transitions.** Two such charts are related by the group elements carrying points of one slice
to points of the other. If `g • s₁ v₁ = s₂ v₂` for a second slice `s₂`, then near `v₁` there are a
map `γ` to `G_c` and a map `φ` to the second slice, smooth at `v₁`, with `γ v₁ = g`, `φ v₁ = v₂` and
`γ v • s₁ v = s₂ (φ v)` (`TauCeti.exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff`). The
element `γ v` varies with `v`, but the level form is `G_c`-invariant and vanishes on the orbit
directions of `G_c`, so it does not see `γ`: the transition `φ` pulls the form of the second chart
back to that of the first at `v₁`
(`mpullback_mpullback_eq_of_eventually_smul_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). This holds for every arrow `g` between the two
charts, not only for one transition per pair of orbits.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero`: the level form is nondegenerate on a slice
  transverse to the orbits.
* `exists_slice_isSymplectic_mpullback`: at a locally free point, a finite-isotropy slice on which
  the level form pulls back to a symplectic form invariant under the stabilizer.
* `mpullback_mpullback_eq_of_eventually_smul_eq`: the transitions between slices pull the level
  form of one slice back to that of the other.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.5 (reduction at values with finite stabilizers, and orbifolds).
* E. Meinrenken, *Symplectic geometry*, lecture notes, University of Toronto, 2000, Theorem 8.2
  (`c` is a regular value exactly when the stabilizers along `μ⁻¹(c)` are discrete).
-/

public section

noncomputable section

open Module Set TopologicalSpace
open scoped Manifold ContDiff Topology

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

/-! ### Nondegeneracy on slices -/

omit [FiniteDimensional ℝ F] in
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
    haveI := d.finiteDimensional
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
  have := d.finiteDimensional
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
  set ds := mfderiv J 𝓘(ℝ, Fin n → ℝ) s v
  set di := mfderiv 𝓘(ℝ, Fin n → ℝ) I' (Subtype.val : h.levelSubMulAction c → M) (s v)
  -- The differential of `i ∘ s` is `di ∘ ds`.
  have hcomp (w : TangentSpace J v) : mfderiv J I' (fun y ↦ (s y : M)) v w = di (ds w) :=
    mfderiv_comp_apply (I' := 𝓘(ℝ, Fin n → ℝ)) (g := Subtype.val) v
      (hemb.contMDiff.mdifferentiableAt (by simp)) hs w
  -- The level form is nondegenerate on the image of `ds`, a complement of its kernel, the
  -- orbit tangent space.
  have hnd := (SmoothForm.isAlt_bilinFormAt _ _).isRefl.nondegenerate_restrict_of_isCompl_ker
    ((h.ker_bilinFormAt_mpullback_coe_levelSubMulAction hreg hn d (s v) hσv).symm ▸ hcompl).symm
  have hzero : (⟨ds w, w, rfl⟩ : LinearMap.range ds.toLinearMap) = 0 :=
    hnd.1 _ fun ⟨_, w', hw'⟩ ↦ by
      subst hw'
      have h2 := hw w'
      rw [hcomp, hcomp] at h2
      rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback]
      exact h2
  -- So `ds w = 0`, and `ds` is injective.
  exact hinj ((congrArg Subtype.val hzero).trans (map_zero ds).symm)

/-! ### Symplectic slices at locally free points -/

omit [FiniteDimensional ℝ F] in
/-- **Symplectic slices of a locally free level.** Let `G` act properly by symplectomorphisms on a
symplectic manifold `(M, σ)`, let `c` be a regular value of the equivariant moment map `μ`, and let
`x` be a point of the level `μ⁻¹(c)` with discrete stabilizer in `G`, so that the coadjoint
stabilizer `G_c`, with the Lie group structure `d`, acts locally freely at `x` and its stabilizer
`K` of `x` is finite. There are a complement `V` of the orbit tangent space of `G_c` in the tangent
space `T_x μ⁻¹(c)`, the representation `ρ` of `K` on `V` by the differentials `dk_x`, a slice
`s : V → μ⁻¹(c)` through `s 0 = x` with derivative the inclusion of `V` at `0`, and an open
neighbourhood `U` of `0` in `V`, such that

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
    haveI := d.finiteDimensional
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    (MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) x :
        Set ((Lie.coadjointRepresentation ℝ I G).stabilizer c)).Finite ∧
    ∃ (V : Submodule ℝ (Fin n → ℝ))
      (ρ : ContRepresentation ℝ
        (MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) x) V)
      (s : V → h.levelSubMulAction c) (U : Opens V)
      (r : MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) x → U → U)
      (hs : ContMDiff 𝓘(ℝ, V) I' ∞ (fun v : U ↦ (s v : M)))
      (hr : ∀ k, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (r k)),
      IsCompl ((InfinitesimalAction.fundamental 𝓘(ℝ, F)
          ((Lie.coadjointRepresentation ℝ I G).stabilizer c) 𝓘(ℝ, Fin n → ℝ)
          (h.levelSubMulAction c)).orbitTangent x) V ∧
      (∀ k v, (ρ k v : Fin n → ℝ) =
        mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (fun y : h.levelSubMulAction c ↦ (k : _) • y) x
          (v : Fin n → ℝ)) ∧
      (0 : V) ∈ U ∧ s 0 = x ∧
      (∀ v : V, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) s 0 v = (v : Fin n → ℝ)) ∧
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
  have hiso := (Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (I := 𝓘(ℝ, F))
    (I' := 𝓘(ℝ, Fin n → ℝ))).1 ((h.discreteTopology_stabilizer_levelSubMulAction_iff x).2 hx)
  obtain ⟨V, ρ, s, U, hcomplV, hρ, hU, h0U, hs0, hsL, hsU, hloc, hUinv, hiff⟩ :=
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
  refine ⟨ProperSMul.finite_stabilizer_of_isotropy_eq_bot 𝓘(ℝ, F) hiso, V, ρ, s, U', r, hs, hr,
    hcomplV, hρ, h0U, hs0, hsL, hloc, fun k v ↦ ⟨rfl, (hUinv k v v.property).2⟩,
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

/-! ### Compatibility of the slice forms along transitions -/

omit [FiniteDimensional ℝ F] in
/-- **The slice forms agree along the transitions between slices.** Let `s₁ : P → μ⁻¹(c)` and
`s₂ : S → μ⁻¹(c)` be maps into the regular level, such as two slices, and let a map `γ` to the
coadjoint stabilizer `G_c` and a map `φ : P → S` satisfy `γ v • s₁ v = s₂ (φ v)` for `v` near
`v₁`, with `γ`, `s₁` and `φ` differentiable at `v₁` and `s₂` differentiable at `φ v₁`. Then `φ`
pulls the form `(i ∘ s₂)^* σ` back to `(i ∘ s₁)^* σ` at `v₁`, for the inclusion `i` of the level:
the level form is `G_c`-invariant and vanishes on the orbit directions of `G_c`, so the varying
group element `γ v` is invisible to it. The group `G` only has to preserve `σ`; no nondegeneracy
is needed. -/
theorem mpullback_mpullback_eq_of_eventually_smul_eq
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {JS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
    {s₁ : P → h.levelSubMulAction c} {s₂ : S → h.levelSubMulAction c}
    {γ : P → (Lie.coadjointRepresentation ℝ I G).stabilizer c} {φ : P → S} {v₁ : P} :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    MDifferentiableAt J 𝓘(ℝ, F) γ v₁ → MDifferentiableAt J 𝓘(ℝ, Fin n → ℝ) s₁ v₁ →
      MDifferentiableAt J JS φ v₁ → MDifferentiableAt JS 𝓘(ℝ, Fin n → ℝ) s₂ (φ v₁) →
      (∀ᶠ v in 𝓝 v₁, γ v • s₁ v = s₂ (φ v)) →
      TauCeti.mpullback J JS φ (TauCeti.mpullback JS I' (fun w ↦ (s₂ w : M)) σ.val) v₁ =
        TauCeti.mpullback J I' (fun v ↦ (s₁ v : M)) σ.val v₁ := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  intro hγ hs₁ hφ hs₂ hrel
  have hi (z : h.levelSubMulAction c) :
      MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I' (Subtype.val : h.levelSubMulAction c → M) z :=
    hemb.contMDiff.mdifferentiableAt (by simp)
  -- `s₁` and `s₂ ∘ φ` are related by `γ`, so they pull the level form `i^* σ`, which is
  -- `G_c`-invariant and vanishes on the orbit directions, back to the same form at `v₁`.
  have hβ := SmoothForm.mpullback_eq_of_eventually_smul_eq (I := 𝓘(ℝ, F))
    (h.mpullback_smul_mpullback_coe_levelSubMulAction hreg hn d hG)
    (h.mpullback_coe_levelSubMulAction_apply_eq_zero_of_mem_orbitTangent hreg hn d) hγ hs₁
    (f₂ := s₂ ∘ φ) hrel
  rw [SmoothForm.coe_mpullback] at hβ
  -- Both sides are these pullbacks, by the chain rule through the inclusion `i`; the maps
  -- `fun w ↦ (s₂ w : M)` of the statement are the composites `Subtype.val ∘ s₂` by definition.
  calc TauCeti.mpullback J JS φ (TauCeti.mpullback JS I' (Subtype.val ∘ s₂) σ.val) v₁
      = TauCeti.mpullback J JS φ (TauCeti.mpullback JS 𝓘(ℝ, Fin n → ℝ) s₂
          (TauCeti.mpullback 𝓘(ℝ, Fin n → ℝ) I' Subtype.val σ.val)) v₁ :=
        mpullback_apply_congr (mpullback_comp_at hs₂ (hi _) σ.val)
    _ = TauCeti.mpullback J 𝓘(ℝ, Fin n → ℝ) (s₂ ∘ φ)
          (TauCeti.mpullback 𝓘(ℝ, Fin n → ℝ) I' Subtype.val σ.val) v₁ :=
        (mpullback_comp_at hφ hs₂ _).symm
    _ = TauCeti.mpullback J 𝓘(ℝ, Fin n → ℝ) s₁
          (TauCeti.mpullback 𝓘(ℝ, Fin n → ℝ) I' Subtype.val σ.val) v₁ := hβ
    _ = TauCeti.mpullback J I' (Subtype.val ∘ s₁) σ.val v₁ := (mpullback_comp_at hs₁ (hi _) _).symm

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
