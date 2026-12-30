/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy
public import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
public import TauCeti.Geometry.Symplectic.Manifold.Opens

import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Topology.Algebra.GroupAction.SliceChart

/-!
# Symplectic slices of a form whose kernel is the orbit tangent space

Let a Lie group `G` act smoothly on a manifold `Z`, let `ι : Z → P` be a smooth map and `σ` a
closed two-form on `P`, and suppose that at every point `y` of `Z` the kernel of the pulled back
form `(ι^* σ)_y` is the orbit tangent space `𝔤 · y`. This is the situation of symplectic
reduction: `Z` is a level of a moment map, `ι` is its inclusion, and the kernel formula
`ker (ι^* σ)_y = 𝔤 · y` holds there. The form `ι^* σ` then becomes symplectic on every slice
transverse to the orbits, and on the orbifold charts of `Z / G` built from such slices.

* **Nondegeneracy on slices.** If `s : S → Z` has injective differential at `v`, with image a
  complement of the kernel of `(ι^* σ)_{s v}`, then `(ι ∘ s)^* σ` is nondegenerate at `v`
  (`TauCeti.SmoothTwoForm.eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero`). When the slice map
  `(g, v) ↦ g • s v` is a local diffeomorphism on `G × U`, the differential of `s` is injective
  on `U` with image a complement of `𝔤 · s v`, so `(ι ∘ s)^* σ` is a symplectic form on `U`
  (`TauCeti.SmoothTwoForm.isSymplectic_mpullback_slice`). The same holds for a map `s : X → Z`
  from any boundaryless manifold `X` whose slice map is a local diffeomorphism `G × X → Z`, such as
  a disjoint union of slices through countably many orbits
  (`TauCeti.SmoothTwoForm.isSymplectic_mpullback_of_isLocalDiffeomorph_smul`). And conversely, when
  the isotropy algebras along `s` are trivial and `dim X + dim G = dim Z`, nondegeneracy of the
  pullback to `X` makes the slice map a local diffeomorphism
  (`TauCeti.SmoothTwoForm.isLocalDiffeomorph_smul_of_isNondegenerate_mpullback`).
* **Orbifold charts.** If moreover the action is proper, `G` preserves `ι^* σ`, and the isotropy
  algebra at `x` is trivial, the finite-isotropy slice theorem
  (`ProperSMul.exists_slice_of_isotropy_eq_bot`) gives a slice `s : U → Z` through `x`, invariant
  under the linear action of the finite stabilizer `K` of `x`, such that `v ↦ [s v]` identifies
  `U / K` with an open subset of `Z / G`. On `U` the form `(ι ∘ s)^* σ` is a `K`-invariant
  symplectic form (`TauCeti.SmoothTwoForm.exists_slice_isSymplectic_mpullback`).

These statements are the common core of the orbifold charts of a reduced space at a locally free
regular level (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_slice_isSymplectic_mpullback`)
and of the charts on the quotients of simple polytopes
(`TauCeti.Toric.exists_slice_isSymplectic_mpullback`).

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm`.

* `eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero`: the pulled back form is nondegenerate on a
  complement of its kernel.
* `isSymplectic_mpullback_of_isLocalDiffeomorph_smul`: it is symplectic on a manifold of slices
  transverse to the orbits.
* `isSymplectic_mpullback_slice`: it is symplectic on a slice transverse to the orbits.
* `isLocalDiffeomorph_smul_of_isNondegenerate_mpullback`: slices on which a two-form vanishing in
  the orbit directions is nondegenerate have a slice map that is a local diffeomorphism.
* `exists_slice_isSymplectic_mpullback`: at a locally free point, a finite-isotropy slice on which
  it is a symplectic form invariant under the stabilizer.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.5 (reduction at values with finite stabilizers, and orbifolds).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  {ι : Z → P} (hι : ContMDiff IZ IP ∞ ι) (σ : SmoothTwoForm IP P)

/-! ### Nondegeneracy on slices -/

/-- **The pulled back form is nondegenerate on a complement of its kernel.** Let `s : S → Z` have
injective differential at `v`, with image a complement of the kernel of `ι^* σ` at `s v`. Then the
pullback of `σ` along `ι ∘ s` is nondegenerate at `v`: a tangent vector `w` at `v` with
`σ(d(ι ∘ s) w, d(ι ∘ s) w') = 0` for every `w'` is zero. -/
theorem eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero {ES HS S : Type*} [NormedAddCommGroup ES]
    [NormedSpace ℝ ES] [TopologicalSpace HS] {J : ModelWithCorners ℝ ES HS} [TopologicalSpace S]
    [ChartedSpace HS S] (s : S → Z) {v : S} (hinj : Function.Injective (mfderiv J IZ s v))
    (hcompl : IsCompl (LinearMap.ker ((SmoothForm.mpullback ι hι σ).bilinFormAt (s v)))
      (LinearMap.range (mfderiv J IZ s v).toLinearMap))
    (w : TangentSpace J v)
    (hw : ∀ w', SmoothBundleForm.eval₂ σ (ι (s v)) (mfderiv J IP (fun y ↦ ι (s y)) v w)
      (mfderiv J IP (fun y ↦ ι (s y)) v w') = 0) :
    w = 0 := by
  -- Where `s` is not differentiable its differential vanishes, so injectivity forces `w = 0`.
  by_cases hs : MDifferentiableAt J IZ s v
  swap
  · exact hinj (by rw [mfderiv_zero_of_not_mdifferentiableAt hs]; rfl)
  set ds := mfderiv J IZ s v
  set di := mfderiv IZ IP ι (s v)
  -- The differential of `ι ∘ s` is `di ∘ ds`.
  have hcomp (w : TangentSpace J v) : mfderiv J IP (fun y ↦ ι (s y)) v w = di (ds w) :=
    mfderiv_comp_apply (I' := IZ) (g := ι) v (hι.mdifferentiableAt (by simp)) hs w
  -- The pulled back form is nondegenerate on the image of `ds`, a complement of its kernel.
  have hnd := (SmoothForm.isAlt_bilinFormAt _ _).isRefl.nondegenerate_restrict_of_isCompl_ker
    hcompl.symm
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

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G] [MulAction G Z] [ContMDiffSMul IG IZ ∞ G Z]

/-- **The pulled back form is symplectic on a manifold of slices.** Let `σ` be closed, with
`ker (ι^* σ)_y = 𝔤 · y` at every point `y` of `Z`, and let `s : X → Z` be a map from a
boundaryless manifold `X` whose slice map `(g, x) ↦ g • s x` is a smooth local diffeomorphism
`G × X → Z`. Then the pullback of `σ` to `X` along `ι ∘ s` is a symplectic form on `X`. Unlike in
`TauCeti.SmoothTwoForm.isSymplectic_mpullback_slice`, `X` need not be an open subset of a vector
space: it can be a disjoint union of slices through countably many orbits, as in
`TauCeti.exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot`. -/
theorem isSymplectic_mpullback_of_isLocalDiffeomorph_smul [CompleteSpace EG] [CompleteSpace EZ]
    (hσ : σ.IsClosed)
    (hker : ∀ y, LinearMap.ker ((SmoothForm.mpullback ι hι σ).bilinFormAt y) =
      (InfinitesimalAction.fundamental IG G IZ Z).orbitTangent y)
    {ES HS X : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES]
    [TopologicalSpace HS] {J : ModelWithCorners ℝ ES HS} [TopologicalSpace X] [ChartedSpace HS X]
    [IsManifold J ∞ X] [BoundarylessManifold J X] {s : X → Z}
    (hloc : IsLocalDiffeomorph (IG.prod J) IZ ∞ fun p : G × X ↦ p.1 • s p.2) :
    IsSymplectic (SmoothForm.mpullback (fun x ↦ ι (s x))
      (hι.comp (contMDiff_of_contMDiff_smul_slice hloc.contMDiff)) σ) := by
  have hs := contMDiff_of_contMDiff_smul_slice hloc.contMDiff
  refine ⟨hσ.mpullback _ (hι.comp hs), ?_⟩
  -- Nondegeneracy: the slice is transverse to the orbits at each of its points.
  rw [isNondegenerate_iff_separatingLeft]
  intro x w hw
  obtain ⟨-, hinj, hcompl⟩ := (isLocalDiffeomorphAt_smul_slice_iff (I := IG) hs.contMDiffOn
    isOpen_univ (mem_univ x)).1 (hloc (1, x))
  exact eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero hι σ s hinj (hker (s x) ▸ hcompl) w
    fun w' ↦ (SmoothForm.eval₂_mpullback _ _ σ x w w').symm.trans (hw w')

/-- **The pulled back form is symplectic on slices.** Let `σ` be closed, with
`ker (ι^* σ)_y = 𝔤 · y` at every point `y` of `Z`, and let `s : W → Z` have slice map
`(g, v) ↦ g • s v` a local diffeomorphism on `G × U`, for an open subset `U` of `W`. Then the
pullback of `σ` to `U` along `ι ∘ s` is a symplectic form on `U`. -/
theorem isSymplectic_mpullback_slice [CompleteSpace EG] [CompleteSpace EZ] (hσ : σ.IsClosed)
    (hker : ∀ y, LinearMap.ker ((SmoothForm.mpullback ι hι σ).bilinFormAt y) =
      (InfinitesimalAction.fundamental IG G IZ Z).orbitTangent y)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {s : W → Z}
    {U : Opens W} (hs : ContMDiff 𝓘(ℝ, W) IP ∞ (fun v : U ↦ ι (s v)))
    (hloc : IsLocalDiffeomorphOn (IG.prod 𝓘(ℝ, W)) IZ ∞ (fun p : G × W ↦ p.1 • s p.2)
      (univ ×ˢ (U : Set W))) :
    IsSymplectic (SmoothForm.mpullback _ hs σ) :=
  -- On `G × U`, the slice map is that on `G × W` composed with the inclusion of an open subset.
  isSymplectic_mpullback_of_isLocalDiffeomorph_smul hι σ hσ hker fun p ↦
    -- Both sides send `(g, v)` to `g • s v`: the coercion of `Diffeomorph.refl` unfolds to `id`.
    IsLocalDiffeomorphAt.comp
      (hf := ((Diffeomorph.refl IG G ∞).isLocalDiffeomorph p.1).prodMap
        (isLocalDiffeomorph_subtype_val p.2))
      (hg := hloc ⟨(p.1, (p.2 : W)), mem_univ _, p.2.property⟩)

/-- **Nondegeneracy on a slice makes it transverse to the orbits.** Let `α` be a two-form on `Z`
which vanishes when one of its arguments is tangent to an orbit of `G`. Let `s : X → Z` be a smooth
map from a boundaryless manifold with `dim X + dim G = dim Z`, such that the isotropy algebras along
`s` are trivial and `s^* α` is nondegenerate. Then the slice map `(g, x) ↦ g • s x` is a local
diffeomorphism `G × X → Z`. This is a converse to
`TauCeti.SmoothTwoForm.isSymplectic_mpullback_of_isLocalDiffeomorph_smul`: for an explicit family of
slices, computing the pulled back form is enough to see that the slices sweep out orbifold charts
of the orbit space. -/
theorem isLocalDiffeomorph_smul_of_isNondegenerate_mpullback [FiniteDimensional ℝ EG]
    [FiniteDimensional ℝ EZ] {α : SmoothTwoForm IZ Z}
    {ES HS X : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
    [TopologicalSpace HS] {J : ModelWithCorners ℝ ES HS} [TopologicalSpace X] [ChartedSpace HS X]
    [IsManifold J ∞ X] [BoundarylessManifold J X] {s : X → Z} (hs : ContMDiff J IZ ∞ s)
    (hker : ∀ x, (InfinitesimalAction.fundamental IG G IZ Z).orbitTangent (s x) ≤
      LinearMap.ker (α.bilinFormAt (s x)))
    (hfree : ∀ x, (InfinitesimalAction.fundamental IG G IZ Z).isotropy (s x) = ⊥)
    (hα : IsNondegenerate (SmoothForm.mpullback s hs α))
    (hdim : Module.finrank ℝ ES + Module.finrank ℝ EG = Module.finrank ℝ EZ) :
    IsLocalDiffeomorph (IG.prod J) IZ ∞ fun p : G × X ↦ p.1 • s p.2 := by
  rintro ⟨g, x⟩
  -- A tangent vector of the slice sent by `ds` into the null directions of `α` vanishes.
  have hzero (w : TangentSpace J x)
      (hw : mfderiv J IZ s x w ∈ LinearMap.ker (α.bilinFormAt (s x))) : w = 0 := by
    refine isNondegenerate_iff_separatingLeft.1 hα x w fun w' ↦ ?_
    rw [SmoothForm.eval₂_mpullback, ← SmoothForm.bilinFormAt_apply,
      LinearMap.mem_ker.1 hw, LinearMap.zero_apply]
  have hinj : Function.Injective (mfderiv J IZ s x) :=
    (injective_iff_map_eq_zero _).2 fun w hw ↦ hzero w (by rw [hw]; exact zero_mem _)
  have hdisj : Disjoint ((InfinitesimalAction.fundamental IG G IZ Z).orbitTangent (s x))
      (LinearMap.range (mfderiv J IZ s x).toLinearMap) := by
    rw [Submodule.disjoint_def]
    rintro _ hu ⟨w, rfl⟩
    exact (congrArg _ (hzero w (hker x hu))).trans (map_zero _)
  -- The dimensions of `𝔤 · s x` and of the slice add up to that of `Z`.
  have hcompl : IsCompl ((InfinitesimalAction.fundamental IG G IZ Z).orbitTangent (s x))
      (LinearMap.range (mfderiv J IZ s x).toLinearMap) := by
    have h₁ : Module.finrank ℝ ((InfinitesimalAction.fundamental IG G IZ Z).orbitTangent (s x)) =
        Module.finrank ℝ EG :=
      InfinitesimalAction.finrank_orbitTangent_of_isotropy_eq_bot _ _ (hfree x)
    have h₂ : Module.finrank ℝ (LinearMap.range (mfderiv J IZ s x).toLinearMap) =
        Module.finrank ℝ ES := LinearMap.finrank_range_of_inj hinj
    have h₃ : Module.finrank ℝ (TangentSpace IZ (s x)) = Module.finrank ℝ EZ := rfl
    exact (Submodule.isCompl_iff_disjoint _ _ (by omega)).2 hdisj
  exact ((isLocalDiffeomorphAt_smul_slice_iff (I := IG) (G := G) hs.contMDiffOn isOpen_univ
    (mem_univ x)).2 ⟨hfree x, hinj, hcompl⟩).eventually_forall_smul_slice.self_of_nhds g

/-! ### Symplectic slices at locally free points -/

/-- **Symplectic orbifold charts at locally free points.** Let `G` act properly on `Z`, let `σ` be
closed, with `G`-invariant pullback `ι^* σ` whose kernel at every point `y` is the orbit tangent
space `𝔤 · y`, and let `x` be a point with trivial isotropy algebra. Then the stabilizer `K` of
`x` is finite, and there are a complement `V` of `𝔤 · x` in `T_x Z`, the representation `ρ` of `K`
on `V` by the differentials `dk_x`, a slice `s : V → Z` through `s 0 = x` with derivative the
inclusion of `V` at `0`, and an open neighbourhood `U` of `0` in `V`, such that

* the slice map `(g, v) ↦ g • s v` is a local diffeomorphism on `G × U`;
* each `k ∈ K` maps `U` to itself by `ρ k`, through maps `r k : U → U`, and `s (ρ k v) = k • s v`;
* for `v, w ∈ U`, an element `g ∈ G` carries `s v` to `s w` exactly when `g ∈ K` and `ρ g v = w`;
* the map `v ↦ [s v]` from `U` to the orbit space `Z / G` is continuous and open;
* the pullback of `σ` to `U` along `ι ∘ s` is a symplectic form on `U`, invariant under each
  `r k`.

So `v ↦ [s v]` identifies `U / K` with an open neighbourhood of the orbit of `x` in `Z / G`: an
orbifold chart, on which the pullback of `σ` along `ι ∘ s` is a symplectic form invariant under the
arrows `ρ k`. Every element of `K` is retained. -/
theorem exists_slice_isSymplectic_mpullback [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EZ]
    [IZ.Boundaryless] [ProperSMul G Z] (hσ : σ.IsClosed)
    (hker : ∀ y, LinearMap.ker ((SmoothForm.mpullback ι hι σ).bilinFormAt y) =
      (InfinitesimalAction.fundamental IG G IZ Z).orbitTangent y)
    (hG : ∀ g : G, SmoothForm.mpullback (fun y : Z ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) (SmoothForm.mpullback ι hι σ) =
        SmoothForm.mpullback ι hι σ)
    {x : Z} (hx : (InfinitesimalAction.fundamental IG G IZ Z).isotropy x = ⊥) :
    (MulAction.stabilizer G x : Set G).Finite ∧
    ∃ (V : Submodule ℝ EZ) (ρ : ContRepresentation ℝ (MulAction.stabilizer G x) V) (s : V → Z)
      (U : Opens V) (r : MulAction.stabilizer G x → U → U)
      (hs : ContMDiff 𝓘(ℝ, V) IP ∞ (fun v : U ↦ ι (s v)))
      (hr : ∀ k, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (r k)),
      IsCompl ((InfinitesimalAction.fundamental IG G IZ Z).orbitTangent x) V ∧
      (∀ k v, (ρ k v : EZ) = mfderiv IZ IZ (fun y : Z ↦ (k : G) • y) x (v : EZ)) ∧
      (0 : V) ∈ U ∧ s 0 = x ∧
      (∀ v : V, mfderiv 𝓘(ℝ, V) IZ s 0 v = (v : EZ)) ∧
      IsLocalDiffeomorphOn (IG.prod 𝓘(ℝ, V)) IZ ∞ (fun p : G × V ↦ p.1 • s p.2)
        (univ ×ˢ (U : Set V)) ∧
      (∀ k (v : U), (r k v : V) = ρ k v ∧ s (ρ k v) = (k : G) • s v) ∧
      (∀ g : G, ∀ v ∈ U, ∀ w ∈ U,
        g • s v = s w ↔ ∃ hg : g ∈ MulAction.stabilizer G x, ρ ⟨g, hg⟩ v = w) ∧
      Continuous (fun v : U ↦ Quotient.mk (MulAction.orbitRel G Z) (s v)) ∧
      IsOpenMap (fun v : U ↦ Quotient.mk (MulAction.orbitRel G Z) (s v)) ∧
      IsSymplectic (SmoothForm.mpullback _ hs σ) ∧
      ∀ k, SmoothForm.mpullback (r k) (hr k) (SmoothForm.mpullback _ hs σ) =
        SmoothForm.mpullback _ hs σ := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : T2Space Z := t2Space_of_properSMul_of_t1Group (G := G)
  obtain ⟨V, ρ, s, U, hcomplV, hρ, hU, h0U, hs0, hsL, hsU, hloc, hUinv, hiff⟩ :=
    ProperSMul.exists_slice_of_isotropy_eq_bot IG hx
  let U' : Opens V := ⟨U, hU⟩
  have hsU' : ContMDiff 𝓘(ℝ, V) IZ ∞ (fun v : U' ↦ s v) := fun v ↦
    ((hsU v v.property).contMDiffAt (hU.mem_nhds v.property)).comp v
      contMDiff_subtypeVal.contMDiffAt
  have hs : ContMDiff 𝓘(ℝ, V) IP ∞ (fun v : U' ↦ ι (s v)) := hι.comp hsU'
  let r (k : MulAction.stabilizer G x) (v : U') : U' := ⟨ρ k v, (hUinv k v v.property).1⟩
  have hr (k) : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (r k) :=
    (ContMDiff.subtypeVal_comp_iff U' (r k)).1
      ((ρ k).contDiff.contMDiff.comp contMDiff_subtypeVal)
  refine ⟨ProperSMul.finite_stabilizer_of_isotropy_eq_bot IG hx, V, ρ, s, U', r, hs, hr,
    hcomplV, hρ, h0U, hs0, hsL, hloc, fun k v ↦ ⟨rfl, (hUinv k v v.property).2⟩, hiff,
    continuous_quot_mk.comp hsU'.continuous,
    TauCeti.MulAction.isOpenMap_quotientMk_slice hU hloc.isLocalHomeomorphOn,
    isSymplectic_mpullback_slice hι σ hσ hker hs hloc, fun k ↦ ?_⟩
  -- Invariance: `ι ∘ s ∘ r k` is `ι ∘ s` followed by `k`, which preserves `ι^* σ`.
  have hk := ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IZ) (n := ∞) (k : G) (M := Z)
  rw [SmoothForm.mpullback_mpullback_of_comp_eq (hr k) hs hsU' (hι.comp hk)
      (funext fun v ↦ congrArg ι (hUinv k v v.property).2),
    ← SmoothForm.mpullback_mpullback _ _ hk hι, hG]
  -- Pulling `σ` back along `ι` and then along `s` is pulling it back along `v ↦ ι (s v)`.
  exact SmoothForm.mpullback_mpullback _ _ hsU' hι σ

end TauCeti.SmoothTwoForm
