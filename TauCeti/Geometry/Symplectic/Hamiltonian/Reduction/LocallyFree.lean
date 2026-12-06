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
import TauCeti.Geometry.Manifold.GroupAction.Slice.Chart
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
to points of the other. If `g ∈ G_c` carries a point `s₁ v₁` of one slice to a point `s₂ v₂` of
another, then near `v₁` the slice map of `s₂` gives a transition `φ`, with `φ v₁ = v₂`, and a map
`γ` to `G_c`, with `γ v₁ = g`, both smooth at `v₁`, such that `γ v • s₁ v = s₂ (φ v)`
(`TauCeti.exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff`); the other elements of `G_c`
carrying `s₁ v` into the second slice differ from `γ v` by the stabilizer of that slice. The
element `γ v` varies with `v`, but the level form is `G_c`-invariant and vanishes on the orbit
directions of `G_c`, since `σ(ξ_M, u) = ⟨dμ u, ξ⟩` vanishes for `u` tangent to the level, so it
does not see `γ`. This holds for any maps into an arbitrary regular level
(`mpullback_mpullback_eq_of_eventually_smul_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`, with the level form API in
`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace`). Hence the transition `φ`
pulls the level form of the second slice back to that of the first near `v₁`
(`exists_contMDiffAt_smul_eq_slice_and_mpullback_mpullback_eq`). This holds for every arrow `g`
between the two charts, not only for one transition per pair of orbits, and neither statement
uses the nondegeneracy of `σ`.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero`: the level form is nondegenerate on a slice
  transverse to the orbits.
* `exists_slice_isSymplectic_mpullback`: at a locally free point, a finite-isotropy slice on which
  the level form pulls back to a symplectic form invariant under the stabilizer.
* `exists_contMDiffAt_smul_eq_slice_and_mpullback_mpullback_eq`: the transitions into a slice
  through a given element of `G_c`, smooth and unique up to the stabilizer of the slice, preserve
  the level form.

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

/-! ### Transitions between slices -/

omit [FiniteDimensional ℝ F] in
/-- **Arrow charts of a locally free level preserve the level form.** Let `s₂ : V → μ⁻¹(c)` be a
slice whose slice map `(g, w) ↦ g • s₂ w` is a local diffeomorphism on `G_c × U₂`, for an open
`U₂`, and on which `g ∈ G_c` carries `s₂ v` to `s₂ w`, for `v, w ∈ U₂`, exactly when `g` lies in
a set `K` and `A g v = w`; the slices of `exists_slice_isSymplectic_mpullback`, with `K` the
finite stabilizer and `A` its linear action, are of this kind. Let `s₁ : P → μ⁻¹(c)` be smooth at
`v₁`, for instance another such slice, and let `g ∈ G_c` carry `s₁ v₁` to `s₂ v₂` with
`v₂ ∈ U₂`. Then there are `γ : P → G_c` and a transition `φ : P → V`, smooth at `v₁`, with
`γ v₁ = g` and `φ v₁ = v₂`, such that for `v` near `v₁`:

* `φ v ∈ U₂` and `γ v • s₁ v = s₂ (φ v)`;
* for `w ∈ U₂`, an element `k ∈ G_c` carries `s₁ v` to `s₂ w` exactly when `k (γ v)⁻¹ ∈ K` and
  `A (k (γ v)⁻¹) (φ v) = w`;
* `φ` pulls the level form of `s₂` back to that of `s₁` at `v`:
  `φ^* ((i ∘ s₂)^* σ) = (i ∘ s₁)^* σ`, for the inclusion `i` of the level. -/
theorem exists_contMDiffAt_smul_eq_slice_and_mpullback_mpullback_eq
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s₂ : V → h.levelSubMulAction c}
    {U₂ : Set V} (hU₂ : IsOpen U₂)
    {K : Set ((Lie.coadjointRepresentation ℝ I G).stabilizer c)} {A : K → V → V}
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold J 1 P]
    {s₁ : P → h.levelSubMulAction c} {v₁ : P} {g : (Lie.coadjointRepresentation ℝ I G).stabilizer c}
    {v₂ : V} (hv₂ : v₂ ∈ U₂) (hg : g • s₁ v₁ = s₂ v₂) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    IsLocalDiffeomorphOn (𝓘(ℝ, F).prod 𝓘(ℝ, V)) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun q : (Lie.coadjointRepresentation ℝ I G).stabilizer c × V ↦ q.1 • s₂ q.2)
        (univ ×ˢ U₂) →
      (∀ (k : (Lie.coadjointRepresentation ℝ I G).stabilizer c), ∀ v ∈ U₂, ∀ w ∈ U₂,
        k • s₂ v = s₂ w ↔ ∃ hk : k ∈ K, A ⟨k, hk⟩ v = w) →
      ContMDiffAt J 𝓘(ℝ, Fin n → ℝ) ∞ s₁ v₁ →
      ∃ (γ : P → (Lie.coadjointRepresentation ℝ I G).stabilizer c) (φ : P → V),
        ContMDiffAt J 𝓘(ℝ, F) ∞ γ v₁ ∧ ContMDiffAt J 𝓘(ℝ, V) ∞ φ v₁ ∧ γ v₁ = g ∧ φ v₁ = v₂ ∧
        ∀ᶠ v in 𝓝 v₁, φ v ∈ U₂ ∧ γ v • s₁ v = s₂ (φ v) ∧
          (∀ k : (Lie.coadjointRepresentation ℝ I G).stabilizer c, ∀ w ∈ U₂,
            k • s₁ v = s₂ w ↔ ∃ hk : k * (γ v)⁻¹ ∈ K, A ⟨_, hk⟩ (φ v) = w) ∧
          mpullback J 𝓘(ℝ, V) φ (mpullback 𝓘(ℝ, V) I' (fun y ↦ (s₂ y : M)) σ.val) v =
            mpullback J I' (fun y ↦ (s₁ y : M)) σ.val v := by
  let := d.chartedSpace
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
  intro hloc hiff hs₁
  obtain ⟨γ, φ, hγ, hφ, hγv₁, hφv₁, hev⟩ :=
    exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff hU₂ hloc hiff hs₁ hv₂ hg
  refine ⟨γ, φ, hγ, hφ, hγv₁, hφv₁, ?_⟩
  -- The maps `γ`, `φ` and `s₁`, smooth at `v₁`, are `C¹` at every point near `v₁`.
  have hγ1 := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hγ.of_le (by simp))
  have hφ1 := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hφ.of_le (by simp))
  have hs₁1 := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hs₁.of_le (by simp))
  filter_upwards [hev, eventually_eventually_nhds.2 hev, hγ1, hφ1, hs₁1]
    with v ⟨hφU, hrel, hK⟩ hev' hγv hφv hs₁v
  refine ⟨hφU, hrel, hK, ?_⟩
  -- The slice `s₂` is smooth on `U₂`, as the slice map restricted to `{1} × U₂`.
  have hs₂ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) s₂ (φ v) := by
    have hA := ((hloc ⟨(1, φ v), mem_univ _, hφU⟩).contMDiffAt.mdifferentiableAt
      (by simp)).comp (φ v) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    simpa only [Function.comp_def, one_smul] using hA
  exact h.mpullback_mpullback_eq_of_eventually_smul_eq hreg hn d hG
    (hγv.mdifferentiableAt one_ne_zero) (hs₁v.mdifferentiableAt one_ne_zero)
    (hφv.mdifferentiableAt one_ne_zero) hs₂ (hev'.mono fun _ h' ↦ h'.2.1)

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
