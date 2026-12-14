/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Map
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Noncompact

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Equivariant tubular neighbourhoods of invariant submanifolds

Let a group `K` act on a manifold `M` and on a Riemannian manifold `N`, by smooth maps whose
differentials preserve the metric on `N`, and let `f : M → N` be an equivariant smooth embedding,
`k • f x = f (k • x)`. Its image is an invariant submanifold, such as an orbit, whose points are
moved by the action. Each `k` gives the commuting square `(k • ·) ∘ f = f ∘ (k • ·)`, so it acts on
the normal bundle of `f` by the induced bundle map (`TauCeti.SmoothEmbedding.normalBundleMap`),
sending the class of a tangent vector `w` at `f x` to the class of `d(k •)_(f x) w` at `f (k • x)`.
This file shows that the normal exponential tubular neighbourhood of `f` is equivariant for this
action. For a submanifold of fixed points this is the isotropy representation on the normal
spaces, the case of the trivial action on `M`, derived from the results here in
`TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Equivariant`.

* **Orthogonal representatives are equivariant.** The differential of `k` at `f x` is a linear
  isometry carrying the tangent space of the submanifold at `f x` onto its tangent space at
  `f (k • x)`, since it maps the first into the second and both have the dimension of `M`. So it
  maps orthogonal complements onto orthogonal complements: the orthogonal representative of the
  image of `ν` is `d(k •)_(f x)` applied to the orthogonal representative of `ν`
  (`TauCeti.SmoothEmbedding.normalRepresentative_normalMap_smul`). Hence `K` preserves the norms
  of the metric induced on the normal spaces
  (`TauCeti.SmoothEmbedding.normalRiemannianMetric_inner_normalMap_smul`).
* **The normal exponential is equivariant.** Isometries intertwine Riemannian exponential maps, so
  the normal exponential of the image of `ν` is `k • exp^⊥(ν)`
  (`TauCeti.SmoothEmbedding.normalExp_normalBundleMap_smul`).
* **Invariant radii give equivariant discs.** If the normal exponential is a diffeomorphism from
  the open disc bundle `{ν | ‖ν‖ < r}` of a radius `r` constant on the orbits, then this disc
  bundle and its image are invariant, and the diffeomorphism and its inverse are equivariant
  (`TauCeti.SmoothEmbedding.partialDiffeomorph_normalExp_normalBundleMap_smul`).
* **Equivariant tubular neighbourhood.** For a compact group acting continuously on `M`, there is
  a positive continuous radius `r` on `M`, constant on the orbits, such that the normal
  exponential is a diffeomorphism from the open disc bundle `{ν | ‖ν‖ < r}` onto an open
  neighbourhood of `f(M)` inside any prescribed open neighbourhood. The disc bundle and its image
  are invariant, and the diffeomorphism and its inverse are equivariant
  (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_normalExp_normalBundleMap_smul`). The radius
  is the minimum over the orbit of a radius given by the non-equivariant theorem
  (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_normalExp_norm_lt_subset`); compactness of
  the group makes this minimum positive and continuous
  (`TauCeti.exists_continuous_pos_le_smul_eq`). Neither compactness of `M` nor closedness
  of `f(M)` is used.

This applies to an orbit `G • p ≅ G ⧸ G_p` of a smooth action of a compact Lie group, with its
induced action of `G`, and to every compact invariant submanifold.

## Main results

* `TauCeti.SmoothEmbedding.normalRepresentative_normalMap_smul`: orthogonal normal representatives
  are equivariant.
* `TauCeti.SmoothEmbedding.normalRiemannianMetric_inner_normalMap_smul`: the action on the normal
  bundle preserves the induced metric.
* `TauCeti.SmoothEmbedding.normalExp_normalBundleMap_smul`: the normal exponential is equivariant.
* `TauCeti.SmoothEmbedding.partialDiffeomorph_normalExp_normalBundleMap_smul`: the normal
  exponential on the disc bundle of an orbit-invariant radius is equivariant, as is its inverse.
* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_normalExp_normalBundleMap_smul`: the
  equivariant tubular neighbourhood theorem for an invariant submanifold of a compact group of
  isometries.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Chapter VI, §2 (equivariant tubular neighbourhoods of invariant submanifolds by the exponential
  map of an invariant metric).
-/

public noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothEmbedding

section Normal

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {n : ℕ∞ω} {K : Type*} [SMul K M] [SMul K N]
  (f : SmoothEmbedding I J n M N) (hf : ∀ (k : K) (x : M), k • f x = f (k • x))

/-- The differential of `k •` at `f x`, read in the tangent space at `f (k • x)`. -/
private def smulTangentMap (k : K) (x : M) :
    TangentSpace J (f x) →L[ℝ] TangentSpace J (f (k • x)) :=
  (tangentSpaceCast J (k • f x) (f (k • x))).toContinuousLinearMap.comp
    (mfderiv J J (fun y : N ↦ k • y) (f x))

omit [FiniteDimensional ℝ V] in
include hf in
/-- If the differential of `k •` at `f x` preserves the metric, so does `smulTangentMap`. -/
private theorem inner_smulTangentMap {k : K} {x : M}
    (hK : ∀ u w : TangentSpace J (f x),
      inner ℝ (mfderiv J J (k • ·) (f x) u) (mfderiv J J (k • ·) (f x) w) = inner ℝ u w)
    (u w : TangentSpace J (f x)) :
    inner ℝ (smulTangentMap f k x u) (smulTangentMap f k x w) = inner ℝ u w :=
  (inner_tangentSpace_congr (I := J) (hf k x).symm rfl rfl).trans (hK u w)

include hf in
/-- The differential of `k •` at `f x` carries the tangent space of the submanifold at `f x` onto
its tangent space at `f (k • x)`, when it preserves the metric. -/
private theorem map_smulTangentMap_tangentRange (hn : n ≠ 0) {k : K} {x : M}
    (hK : ∀ u w : TangentSpace J (f x),
      inner ℝ (mfderiv J J (k • ·) (f x) u) (mfderiv J J (k • ·) (f x) w) = inner ℝ u w) :
    (f.isImmersion.tangentRange x hn).map (smulTangentMap f k x).toLinearMap =
      f.isImmersion.tangentRange (k • x) hn := by
  have hsq : (fun y : N ↦ k • y) ∘ f =ᶠ[𝓝 x] f ∘ (fun y : M ↦ k • y) :=
    EventuallyEq.of_eq (funext (hf k))
  have : FiniteDimensional ℝ (TangentSpace J (f (k • x))) := inferInstanceAs (FiniteDimensional ℝ V)
  -- An isometry is injective.
  have hinj : Function.Injective (smulTangentMap f k x) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    have h := inner_smulTangentMap f hf hK u u
    rw [hu, inner_zero_left] at h
    exact inner_self_eq_zero.1 h.symm
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.map_le_iff_le_comap.2 (f.tangentRange_le_comap_mfderiv f hn hn hsq)) ?_
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _).symm,
    Manifold.IsImmersion.tangentRange_def, Manifold.IsImmersion.tangentRange_def,
    LinearMap.finrank_range_of_inj (f.isImmersion.mfderiv_injective hn x),
    LinearMap.finrank_range_of_inj (f.isImmersion.mfderiv_injective hn (k • x)),
    finrank_tangentSpace, finrank_tangentSpace]

include hf in
/-- **Orthogonal normal representatives are equivariant.** If the differential of `k •` at `f x`
preserves the metric, then the orthogonal representative of the image of a normal vector `ν` at
`x` under the normal map of the square `(k • ·) ∘ f = f ∘ (k • ·)` is `d(k •)_(f x)` applied to the
orthogonal representative of `ν`. -/
theorem normalRepresentative_normalMap_smul (x : M) (hn : n ≠ 0) (k : K)
    (hK : ∀ u w : TangentSpace J (f x),
      inner ℝ (mfderiv J J (k • ·) (f x) u) (mfderiv J J (k • ·) (f x) w) = inner ℝ u w)
    (ν : f.isImmersion.NormalSpace x hn) :
    f.normalRepresentative (k • x) hn
        (f.normalMap f hn hn (u := fun y : M ↦ k • y) (v := fun y : N ↦ k • y)
          (EventuallyEq.of_eq (funext (hf k))) ν) =
      tangentSpaceCast J (k • f x) (f (k • x))
        (mfderiv J J (fun y : N ↦ k • y) (f x) (f.normalRepresentative x hn ν)) := by
  refine (f.normalRepresentative_eq_iff (k • x) hn _ _).2 ⟨?_, ?_⟩
  · -- The image of the tangent space at `f x` is the tangent space at `f (k • x)`.
    refine (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_
    rw [← f.map_smulTangentMap_tangentRange hf hn hK] at hu
    obtain ⟨u, hu, rfl⟩ := hu
    exact (f.inner_smulTangentMap hf hK u _).trans
      (Submodule.inner_right_of_mem_orthogonal hu (f.normalRepresentative_mem_orthogonal x hn ν))
  · conv_rhs => rw [← f.normalClass_normalRepresentative x hn ν]
    rw [normalMap_normalClass]

include hf in
/-- **The action on the normal bundle preserves the induced metric.** If the differential of
`k •` at `f x` preserves the metric, then the normal map of the square
`(k • ·) ∘ f = f ∘ (k • ·)` at `x` preserves the metric induced on the normal spaces by orthogonal
representatives. -/
theorem normalRiemannianMetric_inner_normalMap_smul (x : M) (hn : n ≠ 0) (k : K)
    (hK : ∀ u w : TangentSpace J (f x),
      inner ℝ (mfderiv J J (k • ·) (f x) u) (mfderiv J J (k • ·) (f x) w) = inner ℝ u w)
    (ν μ : f.isImmersion.NormalSpace x hn) :
    (f.normalRiemannianMetric hn).inner (k • x)
        (f.normalMap f hn hn (u := fun y : M ↦ k • y) (v := fun y : N ↦ k • y)
          (EventuallyEq.of_eq (funext (hf k))) ν)
        (f.normalMap f hn hn (u := fun y : M ↦ k • y) (v := fun y : N ↦ k • y)
          (EventuallyEq.of_eq (funext (hf k))) μ) =
      (f.normalRiemannianMetric hn).inner x ν μ := by
  rw [normalRiemannianMetric_inner, normalRiemannianMetric_inner,
    f.normalRepresentative_normalMap_smul hf x hn k hK,
    f.normalRepresentative_normalMap_smul hf x hn k hK]
  exact f.inner_smulTangentMap hf hK _ _

end Normal

section Exp

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [J.Boundaryless] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {n : ℕ∞ω} {K : Type*} [Group K] [MulAction K M] [MulAction K N] [ContMDiffConstSMul J ∞ K N]
  (f : SmoothEmbedding I J n M N) (hf : ∀ (k : K) (x : M), k • f x = f (k • x))

include hf in
/-- **The normal exponential is equivariant.** For a group acting on `N` by smooth maps preserving
the metric, the normal exponential of an equivariant embedding intertwines the action on the
normal bundle, by the maps of the squares `(k • ·) ∘ f = f ∘ (k • ·)`, with the action on `N`. -/
theorem normalExp_normalBundleMap_smul {P : Type*} (hn : n ≠ 0)
    (hK : ∀ (k : K) (y : N) (u w : TangentSpace J y),
      inner ℝ (mfderiv J J (k • ·) y u) (mfderiv J J (k • ·) y w) = inner ℝ u w)
    (k : K) (p : TotalSpace P fun x ↦ f.isImmersion.NormalSpace x hn) :
    f.normalExp (P := P) hn (f.normalBundleMap (K' := P) f hn hn (funext (hf k)) p) =
      k • f.normalExp (P := P) hn p := by
  rw [normalExp_apply, normalExp_apply, normalBundleMap_apply,
    f.normalRepresentative_normalMap_smul hf p.proj hn k (hK k (f p.proj))]
  refine (apply_eq_of_tangentSpaceCast (Manifold.riemannianExp J N) (hf k p.proj) rfl).symm.trans
    ?_
  exact riemannianExp_mfderiv_smul (hK k) (f p.proj) _

end Exp

section Tubular

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless] [T2Space N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {K : Type*} [Group K] [MulAction K M] [MulAction K N] [ContMDiffConstSMul J ∞ K N]

omit [I.Boundaryless] [SecondCountableTopology N] in
/-- **Normal exponential discs of an invariant radius are equivariant.** Let a group `K` act on
`M`, and on a Riemannian manifold `N` by smooth maps preserving the metric, and let `f` be an
equivariant smooth embedding, `k • f x = f (k • x)`. Let `Φ` be a partial diffeomorphism, equal to
the normal exponential, whose source is the open disc bundle `{ν | ‖ν‖ < r}` of the normal bundle,
for the metric induced by orthogonal representatives, of a radius `r` constant on the orbits of
`K`. Then its source and target are invariant under `K`, acting on the normal bundle by the maps
`ρ k` of the squares `(k • ·) ∘ f = f ∘ (k • ·)`, and `Φ` intertwines the two actions:
`Φ (ρ k ν) = k • Φ ν`, and `Φ⁻¹ (k • y) = ρ k (Φ⁻¹ y)` on the target. -/
theorem partialDiffeomorph_normalExp_normalBundleMap_smul (f : SmoothEmbedding I J ∞ M N)
    (hf : ∀ (k : K) (x : M), k • f x = f (k • x))
    (hK : ∀ (k : K) (y : N) (u w : TangentSpace J y),
      inner ℝ (mfderiv J J (k • ·) y u) (mfderiv J J (k • ·) y w) = inner ℝ u w)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    let ν : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
    let ρ : K → TotalSpace P ν → TotalSpace P ν := fun k ↦
      f.normalBundleMap f hn hn (u := fun x : M ↦ k • x) (v := fun y : N ↦ k • y) (funext (hf k))
    ∀ (Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, P)) J (TotalSpace P ν) N ∞) (r : M → ℝ),
      ⇑Φ = f.normalExp hn → (∀ (k : K) x, r (k • x) = r x) →
      Φ.source = {p : TotalSpace P ν | ‖p.snd‖ < r p.proj} →
      (∀ k p, ρ k p ∈ Φ.source ↔ p ∈ Φ.source) ∧ (∀ (k : K) y, k • y ∈ Φ.target ↔ y ∈ Φ.target) ∧
      (∀ k p, Φ (ρ k p) = k • Φ p) ∧
      ∀ (k : K), ∀ y ∈ Φ.target, Φ.symm (k • y) = ρ k (Φ.symm y) := by
  intro hn ν ρ Φ r hΦ hrK hsource
  let := f.normalSpaceFiberBundle hn hdim
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  have hρ (k : K) (p : TotalSpace P ν) : ρ k p = ⟨k • p.proj,
      f.normalMap f hn hn (u := fun x : M ↦ k • x) (v := fun y : N ↦ k • y)
        (EventuallyEq.of_eq (funext (hf k))) p.snd⟩ :=
    normalBundleMap_apply _ _ _ _ _ _
  -- The action on the normal bundle preserves the fibre norms, so the disc bundle is invariant.
  have hnorm (k : K) (p : TotalSpace P ν) : ‖(ρ k p).snd‖ = ‖p.snd‖ := by
    rw [hρ, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    exact f.normalRiemannianMetric_inner_normalMap_smul hf p.proj hn k (hK k _) p.snd p.snd
  have hsmul_source (k : K) (p : TotalSpace P ν) : ρ k p ∈ Φ.source ↔ p ∈ Φ.source := by
    simp only [hsource, mem_ofPred_eq, hnorm]
    simp only [hρ, hrK]
  have hequiv (k : K) (p : TotalSpace P ν) : Φ (ρ k p) = k • Φ p :=
    hΦ ▸ f.normalExp_normalBundleMap_smul hf hn hK k p
  -- The target is the image of the invariant source, hence invariant.
  have hsmul_target (k : K) {y : N} (hy : y ∈ Φ.target) : k • y ∈ Φ.target := by
    rw [← Φ.toPartialEquiv.image_source_eq_target] at hy ⊢
    obtain ⟨p, hp, rfl⟩ := hy
    exact ⟨ρ k p, (hsmul_source k p).2 hp, hequiv k p⟩
  refine ⟨hsmul_source, fun k y ↦ ⟨fun hy ↦ by simpa using hsmul_target k⁻¹ hy, hsmul_target k⟩,
    hequiv, fun k y hy ↦ ?_⟩
  -- Apply the inverse to `Φ (ρ k p) = k • Φ p = k • y`, with `p = Φ⁻¹ y`.
  have h : Φ (ρ k (Φ.symm y)) = k • y := (hequiv k _).trans (congrArg (k • ·) (Φ.right_inv hy))
  rw [← h]
  exact Φ.left_inv ((hsmul_source k _).2 (Φ.map_target hy))

/-- **Equivariant tubular neighbourhood of an invariant submanifold.** Let a compact group `K` act
continuously on `M`, and on a Riemannian manifold `N` by smooth maps preserving the metric, and let
`f` be an equivariant smooth embedding, `k • f x = f (k • x)`. Then there are a positive continuous
radius `r` on `M`, constant on the orbits of `K`, and a partial diffeomorphism `Φ`, equal to the
normal exponential, from the open disc bundle `{ν | ‖ν‖ < r}` of the normal bundle, for the
metric induced by orthogonal representatives, onto an open subset of any prescribed open
neighbourhood `O` of `f(M)`. Its source and target are invariant under `K`, acting on the normal
bundle by the maps `ρ k` of the squares `(k • ·) ∘ f = f ∘ (k • ·)`, and `Φ` intertwines the two
actions: `Φ (ρ k ν) = k • Φ ν`, and `Φ⁻¹ (k • y) = ρ k (Φ⁻¹ y)` on the target. Nonemptiness of `M`
is used only to define the inverse away from the target. -/
theorem exists_partialDiffeomorph_normalExp_normalBundleMap_smul [Nonempty M] [TopologicalSpace K]
    [CompactSpace K] [ContinuousSMul K M]
    (f : SmoothEmbedding I J ∞ M N) (hf : ∀ (k : K) (x : M), k • f x = f (k • x))
    (hK : ∀ (k : K) (y : N) (u w : TangentSpace J y),
      inner ℝ (mfderiv J J (k • ·) y u) (mfderiv J J (k • ·) y w) = inner ℝ u w)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    let ν : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
    let ρ : K → TotalSpace P ν → TotalSpace P ν := fun k ↦
      f.normalBundleMap f hn hn (u := fun x : M ↦ k • x) (v := fun y : N ↦ k • y) (funext (hf k))
    ∃ (Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, P)) J (TotalSpace P ν) N ∞) (r : M → ℝ),
      ⇑Φ = f.normalExp hn ∧ Continuous r ∧ (∀ x, 0 < r x) ∧ (∀ (k : K) x, r (k • x) = r x) ∧
      Φ.source = {p : TotalSpace P ν | ‖p.snd‖ < r p.proj} ∧ Φ.target ⊆ O ∧
      (∀ k p, ρ k p ∈ Φ.source ↔ p ∈ Φ.source) ∧ (∀ (k : K) y, k • y ∈ Φ.target ↔ y ∈ Φ.target) ∧
      (∀ k p, Φ (ρ k p) = k • Φ p) ∧
      ∀ (k : K), ∀ y ∈ Φ.target, Φ.symm (k • y) = ρ k (Φ.symm y) := by
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let := f.normalSpaceFiberBundle hn hdim
  let ν : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let := f.normalSpaceVectorBundle hn hdim
  let := f.isContMDiffRiemannianBundle_normalRiemannianMetric (m := ∞) hn (by simp) hdim
  let : IsContinuousRiemannianBundle P ν :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨Φ₀, r₀, hΦ₀, hr₀, hsource₀, hΦ₀O⟩ :=
    f.exists_partialDiffeomorph_normalExp_norm_lt_subset hdim hO hfO
  -- Shrink the radius to its minimum over each orbit, and restrict to the smaller disc bundle.
  obtain ⟨r, hrc, hr, hrle, hrK⟩ :=
    TauCeti.exists_continuous_pos_le_smul_eq K r₀.contMDiff.continuous hr₀
  let D := {p : TotalSpace P ν | ‖p.snd‖ < r p.proj}
  have hD : IsOpen D := isOpen_lt (TauCeti.continuous_norm_bundle P ν)
    (hrc.comp (FiberBundle.continuous_proj P ν))
  have hDsource : D ⊆ Φ₀.source := fun p hp ↦ hsource₀ ▸ hp.trans_le (hrle p.proj)
  set Φ := Φ₀.restrOpen D hD
  have hΦ : ⇑Φ = f.normalExp hn := by rw [PartialDiffeomorph.coe_restrOpen, hΦ₀]
  have hsource : Φ.source = D := by
    rw [PartialDiffeomorph.restrOpen_source, inter_eq_right.2 hDsource]
  refine ⟨Φ, r, hΦ, hrc, hr, hrK, hsource, ?_,
    f.partialDiffeomorph_normalExp_normalBundleMap_smul hf hK hdim Φ r hΦ hrK hsource⟩
  rw [PartialDiffeomorph.restrOpen_target]
  exact inter_subset_left.trans hΦ₀O

end Tubular


end TauCeti.SmoothEmbedding
