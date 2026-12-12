/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Linear
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Tube
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Slices of proper actions from equivariant local additions

Let a real Lie group `G` act smoothly and properly on a manifold `M`, and let `K` be the stabilizer
of a point `x`. A *local addition* is a smooth map `η` from a neighbourhood of the zero section in
the tangent bundle to `M` with `η 0_y = y`, such as the exponential map of a Riemannian metric
(Kriegl–Michor, §42.4). Following Diez–Rudolph, a slice at `x` is obtained by moving from `x` in
the directions normal to the orbit along such an `η`:

`S = {η v | v ∈ N_x, v small}`,

for a `K`-invariant complement `N_x` of the orbit tangent space `𝔤 · x` in `T_x M`. This file
proves that this works for every local addition that is equivariant at `x` and adapted to the
orbit: let `L : V → T_x M` be a `K`-equivariant linear map from a representation `V` of `K`, onto
the normal directions, and let

* `η 0_x = x`, and `η` be smooth near `0_x` in the tangent bundle;
* `η (dk_x v) = k • η v` for `k ∈ K` and `v ∈ T_x M` near `0` (equivariance at `x`);
* the differential at `0` of `v ↦ η (L v)` be injective with range a complement of `𝔤 · x`
  (`η` is adapted to the orbit along `L`).

**The slice.** On Banach manifolds, if `K` is an embedded Lie subgroup whose Lie algebra contains
the isotropy algebra `𝔤_x`, then `v ↦ η (L v)` restricts to a linear slice at `x` on a
`K`-invariant open neighbourhood `W` of `0` in `V` (`TauCeti.exists_isLinearSlice_localAddition`):
`S = η (L W)` is a slice at `x` in the sense of Diez–Rudolph, `K`-equivariantly diffeomorphic to the
open subset `W` of the representation `V`. This is the general slice theorem of Diez–Rudolph
(§3.1), with equivariance of `η` required only under `K` and at `x`, by the slice theorem
`TauCeti.exists_isLinearSlice_of_eventually` applied to `v ↦ η (L v)`.

**The tube.** In finite dimensions, the slice is moreover the fibre of a tube:
`[g, v] ↦ g • η (L v)` is a `G`-equivariant diffeomorphism from `G ×_K W` onto an open
`G`-invariant neighbourhood of the orbit `G • x`
(`TauCeti.BalancedProduct.exists_partialDiffeomorph_smul_localAddition`), the tube of the slice
(`TauCeti.IsLinearSlice.exists_partialDiffeomorph_liftRightTranslation`). The manifold structure
of `G ×_K W` is that of the quotient by a free proper action of `K`, which is available in finite
dimensions. There the hypotheses on `K` are automatic: the stabilizer is closed, hence an embedded
Lie subgroup with Lie algebra `𝔤_x` (`TauCeti.exists_isLinearSlice_of_finiteDimensional`), and
`𝔤 · x` has a `K`-invariant complement
(`TauCeti.exists_isCompl_orbitTangent_contRepresentation_of_isCompact_stabilizer`). The proof
applies `TauCeti.BalancedProduct.exists_partialDiffeomorph_smul_of_eventually` to `v ↦ η (L v)`.

**The Riemannian exponential map.** For a Riemannian metric preserved by the action of `K`, the
exponential map is such a local addition: it is smooth near the zero section, `exp_x 0 = x`, an
isometry fixing `x` intertwines `exp_x` with its differential
(`TauCeti.riemannianExp_mfderiv_smul_of_smul_eq`), and the differential of `exp_x` at `0` is the
identity. So for an injective `K`-equivariant `L` with range a complement of `𝔤 · x`, for
instance the inclusion of the orthogonal complement of `𝔤 · x`, the map
`[g, v] ↦ g • exp_x (L v)` is a `G`-equivariant diffeomorphism from `G ×_K W` onto an open
`G`-invariant neighbourhood of the orbit
(`TauCeti.BalancedProduct.exists_partialDiffeomorph_smul_riemannianExp`). A metric invariant
under the compact group `K` is the Haar average of any metric.

## Main results

* `TauCeti.eventually_contMDiffAt_and_map_smul_localAddition`: `v ↦ η (L v)` is smooth and
  `K`-equivariant near `0` for a local addition `η` equivariant at `x`.
* `TauCeti.exists_isLinearSlice_localAddition`: on Banach manifolds, `v ↦ η (L v)` restricts to a
  linear slice for a local addition `η` equivariant at `x` and adapted to the orbit.
* `TauCeti.BalancedProduct.exists_partialDiffeomorph_smul_localAddition`: the tube
  `[g, v] ↦ g • η (L v)` of a local addition `η` equivariant at `x` and adapted to the orbit.
* `TauCeti.BalancedProduct.exists_partialDiffeomorph_smul_riemannianExp`: the tube
  `[g, v] ↦ g • exp_x (L v)` of a Riemannian metric preserved by the stabilizer.

## References

* T. Diez and G. Rudolph, *Slice theorem and orbit type stratification in infinite dimensions*,
  Differential Geometry and its Applications **65** (2019), Section 3.1 (local additions adapted
  to a submanifold, and the general slice theorem).
* A. Kriegl and P. W. Michor, *The Convenient Setting of Global Analysis*, Mathematical Surveys
  and Monographs 53, American Mathematical Society, 1997, Section 42.4 (local additions).
* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Theorem 1.25 and its proof (the slice `exp_x (B)` for an invariant metric).
-/

public section

open Bundle Filter Function Set Manifold MulAction Module TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Germ

variable {G : Type*} [Group G] {K : Subgroup G}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul K V]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] [MulAction G M]

/-- **The slice map of a local addition near `0`.** Let `η` be a map from the tangent bundle to `M`
with `η 0_x = x`, smooth near `0_x`, and `K`-equivariant near `0` in `T_x M`, and let
`L : V → T_x M` be a continuous linear map intertwining the actions of `K`. Then `v ↦ η (L v)`
sends `0` to `x`, and it is smooth and `K`-equivariant near `0`. -/
theorem eventually_contMDiffAt_and_map_smul_localAddition {x : M}
    (L : V →L[ℝ] TangentSpace IM x)
    (hL : ∀ (k : K) (v : V), L (k • v) = mfderiv IM IM (fun y : M ↦ (k : G) • y) x (L v))
    {η : TangentBundle IM M → M} (hη0 : η ⟨x, 0⟩ = x)
    (hη : ∀ᶠ v in 𝓝 (⟨x, 0⟩ : TangentBundle IM M), ContMDiffAt IM.tangent IM ∞ η v)
    (hηK : ∀ᶠ v in 𝓝 (0 : TangentSpace IM x), ∀ k : K,
      η ⟨x, mfderiv IM IM (fun y : M ↦ (k : G) • y) x v⟩ = (k : G) • η ⟨x, v⟩) :
    η ⟨x, L 0⟩ = x ∧ (∀ᶠ v in 𝓝 0, ContMDiffAt 𝓘(ℝ, V) IM ∞ (fun v ↦ η ⟨x, L v⟩) v) ∧
      ∀ᶠ v in 𝓝 0, ∀ k : K, η ⟨x, L (k • v)⟩ = (k : G) • η ⟨x, L v⟩ := by
  -- `v ↦ ⟨x, L v⟩` is a smooth map into the tangent bundle, sending `0` to `0_x`. Its smoothness
  -- is that of `L` read as a map into the model space `EM` of `T_x M`, which carries the norm.
  let L' : V →L[ℝ] EM := L
  have hmk : ContMDiff 𝓘(ℝ, V) IM.tangent ∞ fun v : V ↦ (⟨x, L v⟩ : TangentBundle IM M) :=
    contMDiff_tangentBundle_mk_constBase L'.contMDiff x
  have hmk0 : Tendsto (fun v : V ↦ (⟨x, L v⟩ : TangentBundle IM M)) (𝓝 0) (𝓝 ⟨x, 0⟩) := by
    simpa using hmk.continuous.tendsto 0
  have hL0 : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  refine ⟨by rw [map_zero]; exact hη0, (hmk0.eventually hη).mono fun v hv ↦
      hv.comp (f := fun v : V ↦ (⟨x, L v⟩ : TangentBundle IM M)) v (hmk v),
    (hL0.eventually hηK).mono fun v hv k ↦ by rw [hL]; exact hv k⟩

end Germ

section Banach

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [DistribMulAction K V] [ContinuousSMul K V]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [ContMDiffSMul I IM ∞ G M]

/-- **The slice theorem for a local addition** (Diez–Rudolph, §3.1). Let `G` act properly on a
Banach manifold `M`, let `K` be the stabilizer of `x`, an embedded Lie subgroup whose Lie algebra
contains the isotropy algebra `𝔤_x`, and let `L : V → T_x M` be a linear map from a Banach space
`V` on which `K` acts continuously and linearly, intertwining this action with the tangent
representation at `x`: `L (k • v) = dk_x (L v)`. Let `η` be a map from the tangent bundle to `M`,
such as a local addition, with

* `η 0_x = x`, and `η` smooth near `0_x`;
* `η (dk_x v) = k • η v` for `k ∈ K` and `v ∈ T_x M` near `0`;
* the differential at `0` of `v ↦ η (L v)` injective with range a complement of the orbit tangent
  space `𝔤 · x`.

Then `v ↦ η (L v)` restricts to a linear slice at `x` on a `K`-invariant open neighbourhood of `0`
in `V`. -/
theorem exists_isLinearSlice_localAddition [ProperSMul G M] (d : Lie.EmbeddedLieSubgroupData I K F)
    {x : M} (hK : (K : Set G) = stabilizer G x)
    (hiso : let _ := d.chartedSpace
      ((InfinitesimalAction.fundamental I G IM M).isotropy x).toSubmodule ≤
        (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range)
    (L : V →L[ℝ] TangentSpace IM x)
    (hL : ∀ (k : K) (v : V), L (k • v) = mfderiv IM IM (fun y : M ↦ (k : G) • y) x (L v))
    {η : TangentBundle IM M → M} (hη0 : η ⟨x, 0⟩ = x)
    (hη : ∀ᶠ v in 𝓝 (⟨x, 0⟩ : TangentBundle IM M), ContMDiffAt IM.tangent IM ∞ η v)
    (hηK : ∀ᶠ v in 𝓝 (0 : TangentSpace IM x), ∀ k : K,
      η ⟨x, mfderiv IM IM (fun y : M ↦ (k : G) • y) x v⟩ = (k : G) • η ⟨x, v⟩)
    (hinj : Injective (mfderiv 𝓘(ℝ, V) IM (fun v ↦ η ⟨x, L v⟩) 0))
    (hcompl : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent x)
      (LinearMap.range (mfderiv 𝓘(ℝ, V) IM (fun v ↦ η ⟨x, L v⟩) 0).toLinearMap)) :
    ∃ W : Set V, IsLinearSlice I IM K (fun v ↦ η ⟨x, L v⟩) W := by
  obtain ⟨h0, hσ, hσK⟩ := eventually_contMDiffAt_and_map_smul_localAddition L hL hη0 hη hηK
  exact exists_isLinearSlice_of_eventually d hσ hσK (by rw [h0]; exact hK)
    (by rw [h0]; exact hiso) hinj (by rw [h0]; exact hcompl)

end Banach

end TauCeti

namespace TauCeti.BalancedProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-- **The tube for an equivariant local addition.** Let `G` act properly on a boundaryless manifold
`M`, let `K` be the stabilizer of `x`, with a Lie group structure, and let `L : V → T_x M` be a
linear map from a finite-dimensional representation `V` of `K` intertwining the action of `K` on
`V` with its tangent representation at `x`: `L (k • v) = dk_x (L v)`. Let `η` be a map from the
tangent bundle to `M`, such as a local addition, with

* `η 0_x = x`, and `η` smooth near `0_x`;
* `η (dk_x v) = k • η v` for `k ∈ K` and `v ∈ T_x M` near `0`;
* the differential at `0` of `v ↦ η (L v)` injective with range a complement of the orbit tangent
  space `𝔤 · x`.

Then there are a `K`-invariant open neighbourhood `W` of `0` in `V` and a partial diffeomorphism
`Φ` of `G ×_K V` into `M`, with source the classes `[g, v]` with `v ∈ W`, given there by
`Φ [g, v] = g • η (L v)`, with target the open `G`-invariant neighbourhood `G • η (L W)` of the
orbit `G • x`, and with `G`-equivariant inverse. -/
theorem exists_partialDiffeomorph_smul_localAddition [CompleteSpace EM] [ProperSMul G M]
    [BoundarylessManifold IM M] {x : M} (hK : (K : Set G) = stabilizer G x)
    (L : V →L[ℝ] TangentSpace IM x)
    (hL : ∀ (k : K) (v : V), L (k • v) = mfderiv IM IM (fun y : M ↦ (k : G) • y) x (L v))
    {η : TangentBundle IM M → M} (hη0 : η ⟨x, 0⟩ = x)
    (hη : ∀ᶠ v in 𝓝 (⟨x, 0⟩ : TangentBundle IM M), ContMDiffAt IM.tangent IM ∞ η v)
    (hηK : ∀ᶠ v in 𝓝 (0 : TangentSpace IM x), ∀ k : K,
      η ⟨x, mfderiv IM IM (fun y : M ↦ (k : G) • y) x v⟩ = (k : G) • η ⟨x, v⟩)
    (hinj : Injective (mfderiv 𝓘(ℝ, V) IM (fun v ↦ η ⟨x, L v⟩) 0))
    (hcompl : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent x)
      (LinearMap.range (mfderiv 𝓘(ℝ, V) IM (fun v ↦ η ⟨x, L v⟩) 0).toLinearMap)) :
    letI := rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
    ∃ (W : Set V) (Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) IM
        (BalancedProduct K K.RightTranslation V) M ∞),
      IsOpen W ∧ (0 : V) ∈ W ∧ (∀ k : K, ∀ v ∈ W, k • v ∈ W) ∧
      Φ.source = {y | ∃ g, ∃ v ∈ W, y = mk K (K.toRightTranslation g) v} ∧
      (∀ g : G, ∀ v ∈ W, Φ (mk K (K.toRightTranslation g) v) = g • η ⟨x, L v⟩) ∧
      Φ.target = {y | ∃ g : G, ∃ v ∈ W, y = g • η ⟨x, L v⟩} ∧
      ∀ g : G, ∀ y ∈ Φ.target, Φ.symm (g • y) = g • Φ.symm y := by
  obtain ⟨h0, hσ, hσK⟩ := eventually_contMDiffAt_and_map_smul_localAddition L hL hη0 hη hηK
  exact exists_partialDiffeomorph_smul_of_eventually hσ hσK (by rw [h0]; exact hK) hinj
    (by rw [h0]; exact hcompl)

section Exponential

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [RiemannianBundle fun y : M ↦ TangentSpace IM y]
  [IsContMDiffRiemannianBundle IM ∞ EM fun y : M ↦ TangentSpace IM y]

/-- **The tube for the Riemannian exponential map.** Let `G` act properly on a Riemannian
manifold `M`, let `K` be the stabilizer of `x`, with a Lie group structure, acting by isometries,
and let `L : V → T_x M` be an injective linear map from a finite-dimensional representation `V` of
`K`, with range a complement of the orbit tangent space `𝔤 · x`, intertwining the action of `K` on
`V` with its tangent representation at `x`: `L (k • v) = dk_x (L v)`. Then there are a
`K`-invariant open neighbourhood `W` of `0` in `V` and a partial diffeomorphism `Φ` of `G ×_K V`
into `M`, with source the classes `[g, v]` with `v ∈ W`, given there by
`Φ [g, v] = g • exp_x (L v)`, with target the open `G`-invariant neighbourhood `G • exp_x (L W)`
of the orbit `G • x`, and with `G`-equivariant inverse. -/
theorem exists_partialDiffeomorph_smul_riemannianExp [ProperSMul G M] {x : M}
    (hK : (K : Set G) = stabilizer G x)
    (hiso : ∀ (k : K) (y : M) (v w : TangentSpace IM y),
      inner ℝ (mfderiv IM IM ((k : G) • ·) y v) (mfderiv IM IM ((k : G) • ·) y w) = inner ℝ v w)
    (L : V →L[ℝ] TangentSpace IM x)
    (hL : ∀ (k : K) (v : V), L (k • v) = mfderiv IM IM (fun y : M ↦ (k : G) • y) x (L v))
    (hLinj : Injective L)
    (hLc : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent x)
      (LinearMap.range L.toLinearMap)) :
    letI := rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
    ∃ (W : Set V) (Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) IM
        (BalancedProduct K K.RightTranslation V) M ∞),
      IsOpen W ∧ (0 : V) ∈ W ∧ (∀ k : K, ∀ v ∈ W, k • v ∈ W) ∧
      Φ.source = {y | ∃ g, ∃ v ∈ W, y = mk K (K.toRightTranslation g) v} ∧
      (∀ g : G, ∀ v ∈ W,
        Φ (mk K (K.toRightTranslation g) v) = g • riemannianExp IM M x (L v)) ∧
      Φ.target = {y | ∃ g : G, ∃ v ∈ W, y = g • riemannianExp IM M x (L v)} ∧
      ∀ g : G, ∀ y ∈ Φ.target, Φ.symm (g • y) = g • Φ.symm y := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have : ContMDiffConstSMul IM ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  have hx (k : K) : (k : G) • x = x := by
    rw [← mem_stabilizer_iff, ← SetLike.mem_coe, ← hK]
    exact k.property
  -- The differential of `v ↦ exp_x (L v)` at `0` is `L`, as that of `exp_x` at `0` is the identity.
  have hd : mfderiv 𝓘(ℝ, V) IM (fun v ↦ riemannianExp IM M x (L v)) 0 = L := by
    have hexp : MDifferentiableAt 𝓘(ℝ, TangentSpace IM x) IM (riemannianExp IM M x) 0 :=
      (contMDiffAt_riemannianExp (zero_mem_expDomain x)).mdifferentiableAt (by simp)
    have h := mfderiv_comp_of_eq (x := (0 : V)) hexp L.mdifferentiableAt (map_zero L)
    rw [L.mfderiv_eq] at h
    ext v
    -- `mfderiv_congr_point` moves the base point of the differential of `exp_x` from `L 0` to `0`.
    exact (DFunLike.congr_fun h v).trans <|
      (DFunLike.congr_fun (mfderiv_congr_point (I := 𝓘(ℝ, TangentSpace IM x)) (I' := IM)
        (f := riemannianExp IM M x) (map_zero L)) (L v)).trans
        (mfderiv_riemannianExp_apply_zero (I := IM) x (L v))
  have hU := isOpen_setOfPred_mem_expDomain (I := IM) (M := M)
  exact exists_partialDiffeomorph_smul_localAddition (η := fun z ↦ riemannianExp IM M z.proj z.snd)
    hK L hL (riemannianExp_zero x)
    (Filter.mem_of_superset (hU.mem_nhds (zero_mem_expDomain x)) fun z hz ↦
      contMDiffOn_riemannianExp_tangentBundle.contMDiffAt (hU.mem_nhds hz))
    (Eventually.of_forall fun v k ↦ riemannianExp_mfderiv_smul_of_smul_eq (hiso k) (hx k) v)
    (by rw [← hd] at hLinj; exact hLinj) (by rw [← hd] at hLc; exact hLc)

end Exponential

end TauCeti.BalancedProduct
