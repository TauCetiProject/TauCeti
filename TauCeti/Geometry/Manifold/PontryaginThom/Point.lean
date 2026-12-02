/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.CoordinateBall
public import TauCeti.Geometry.Manifold.PontryaginThom.Degree

/-!
# The Pontryagin–Thom collapse of a point

A point `x` of a space `M` charted on a real normed space `E` of dimension `k` is a framed
submanifold of codimension `k`: a coordinate ball around `x`, read on `ℝᵏ`, is a framed tube
`τ : Unit × ℝᵏ → M` around the constant map at `x` (`TauCeti.exists_isFramedTube_point`). Its
Pontryagin–Thom collapse `c : M → Sᵏ` sends the open ball `τ(ℝᵏ)` homeomorphically onto the
complement of a point of the sphere and collapses everything outside it to that point. For
`M = T²` and `k = 2` this is the collapse `T² → S²` of the complement of a disc.

Along a tube around a point, the collapse is a local homeomorphism on the whole tube
(`TauCeti.IsFramedTube.isLocalHomeomorphOn_pontryaginThomCollapse_point`): there it is the normal
coordinate `τ(v) ↦ v`, followed by the inclusion of `ℝᵏ` into its one-point compactification. The
point `x` is the only preimage of the image of the origin, so when `M` is a compact oriented
`k`-manifold, `k ≥ 1`, the collapse onto the sphere has degree `±1`
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`). In particular
every nonempty closed oriented manifold of positive dimension `k` has a map of degree `±1` onto `Sᵏ`
(`TauCeti.exists_degree_eq_one_or_eq_neg_one_sphere`).

The sign is the sign of the framing. Fix an orientation of `ℝᵏ`. Along the framing
`v ↦ τ ((), v)` the collapse is the chart `ℝᵏ → Sᵏ` of the complement of the basepoint, so by the
chain rule for local indices the local index of the collapse at `x` is the sign of this chart times
the sign of the framing, both read against the chosen orientation of `ℝᵏ`
(`TauCeti.IsFramedTube.localIndex_pontryaginThomSphereMap_eq_localIndex_mul_localIndex`, for a
point of any framed core).
Hence the degree is that product
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex`), and it
is `1` exactly when the two signs agree: when `Sᵏ` is oriented by the chart, exactly when the
framing agrees with the orientation of `M`
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_iff`).

## Main results

* `TauCeti.exists_isFramedTube_point`: a framed tube with fibre `ℝᵏ` around a point.
* `TauCeti.IsFramedTube.isLocalHomeomorphOn_pontryaginThomCollapse_point`: the collapse along a
  tube around a point is a local homeomorphism on the tube.
* `TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`: the collapse
  of a point of a compact oriented manifold onto the sphere has degree `±1`.
* `TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_localIndex`: this degree is the
  local index of the collapse at the point.
* `TauCeti.IsFramedTube.localIndex_pontryaginThomSphereMap_eq_localIndex_mul_localIndex`: the
  local index of the collapse at a framed point is the sign of the chart of the sphere times the
  sign of the framing.
* `TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex`,
  `TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_iff`: the degree of the collapse
  of a framed point is this product of signs, and is `1` exactly when the two signs agree.
* `TauCeti.exists_degree_eq_one_or_eq_neg_one_sphere`: a nonempty compact oriented `k`-manifold,
  `k ≥ 1`, has a map of degree `±1` onto `Sᵏ`.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia,
  1965, §7 (the Pontryagin construction).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.2 (the quotient
  map collapsing the complement of an open ball has degree `±1`).
-/

public section

open Function Metric Module Set Topology

namespace TauCeti

/-- **A framed tube around a point.** In a space `M` charted on a real normed space `E` of
dimension `k`, every point `x` is the core of a framed tube `Unit × ℝᵏ → M`: a coordinate ball
around `x`, parametrized by `ℝᵏ` with the origin at `x`. -/
theorem exists_isFramedTube_point {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (hE : finrank ℝ E = k) (x : M) :
    ∃ τ : Unit × (Fin k → ℝ) → M, IsFramedTube (fun _ : Unit ↦ x) τ := by
  obtain ⟨κ, hκ, hκ₀⟩ := isOpen_univ.exists_isOpenEmbedding_apply_zero_eq (E := E) (mem_univ x)
  let ℓ : (Fin k → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun, hE])
  refine ⟨fun p ↦ (κ (ℓ p.2) : M), ⟨?_, fun _ ↦ by simp [hκ₀]⟩⟩
  exact isOpen_univ.isOpenEmbedding_subtypeVal.comp
    (hκ.comp (ℓ.toHomeomorph.isOpenEmbedding.comp (Homeomorph.punitProd _).isOpenEmbedding))

namespace IsFramedTube

variable {M V : Type*} [TopologicalSpace M] [TopologicalSpace V] [Zero V] {x : M}
  {τ : Unit × V → M}

/-- **The collapse along a tube around a point is a local homeomorphism on the tube.** On the
image of a framed tube `τ : Unit × V → M` around a point, the Pontryagin–Thom collapse is the
normal coordinate `τ(v) ↦ v`, followed by the inclusion of `V` into `OnePoint V`. -/
theorem isLocalHomeomorphOn_pontryaginThomCollapse_point (h : IsFramedTube (fun _ : Unit ↦ x) τ) :
    IsLocalHomeomorphOn (pontryaginThomCollapse τ) (range τ) := by
  let e := h.isOpenEmbedding.toOpenPartialHomeomorph τ
  -- The normal coordinate `snd ∘ τ⁻¹` is a local homeomorphism on its source, the tube.
  let ν := e.symm.trans (Homeomorph.punitProd V).toOpenPartialHomeomorph
  have hν : IsLocalHomeomorphOn (Prod.snd ∘ e.symm) (range τ) := by
    have hs : ν.source = range τ := by
      simp [ν, e]
    have := hs ▸ IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn ν
    simpa [ν, OpenPartialHomeomorph.coe_trans, Homeomorph.coe_punitProd] using this
  exact isLocalHomeomorphOn_pontryaginThomCollapse_comp (σ := id) h.isOpenEmbedding.injective
    (fun m hm ↦ Filter.eventually_of_mem (h.isOpenEmbedding.isOpen_range.mem_nhds hm)
      fun y hy ↦ h.isOpenEmbedding.toOpenPartialHomeomorph_right_inv τ hy) hν

section Sign

variable {S N E : Type} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N] {k : ℕ}
  (oV : HomologicalOrientation (Fin k → ℝ) (Fin k → ℝ) k) (o : HomologicalOrientation N E k)
  (o' : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (EuclideanSpace ℝ (Fin k)) k)
  (hE : finrank ℝ E = k)

include hE in
/-- **The local index of the collapse at a framed point is the sign of its framing.** Let
`τ : S × ℝᵏ → N` be a framed tube in an oriented `k`-manifold around a core `f : S → N`, and let
`s` be an isolated point of `S`. Fix an orientation `oV` of `ℝᵏ`. The local index of the collapse
`N → Sᵏ` at `f s` is the product of two signs: that of the chart `ℝᵏ → Sᵏ` of the complement of
the basepoint, comparing `oV` with the orientation of the sphere, and that of the framing
`v ↦ τ (s, v)` at the origin, comparing `oV` with the orientation of `N`. The product does not
depend on `oV`. So the local index is `1` exactly when the framing at `f s` and the chart of the
sphere induce the same orientation on `ℝᵏ`. -/
theorem localIndex_pontryaginThomSphereMap_eq_localIndex_mul_localIndex {f : S → N}
    {τ : S × (Fin k → ℝ) → N} (h : IsFramedTube f τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {s : S} (hs : IsOpen ({s} : Set S)) :
    o.localIndex o' (pontryaginThomSphereMap h.isOpenEmbedding s₀) (f s) =
      oV.localIndex o' ((onePointHomeomorphSphere k s₀ : C(OnePoint (Fin k → ℝ), _)).comp
          ⟨((↑) : (Fin k → ℝ) → OnePoint (Fin k → ℝ)), OnePoint.continuous_coe⟩) 0 *
        oV.localIndex o ⟨fun v ↦ τ (s, v), h.isOpenEmbedding.continuous.comp (.prodMk_right s)⟩
          0 := by
  set τs : C(Fin k → ℝ, N) :=
    ⟨fun v ↦ τ (s, v), h.isOpenEmbedding.continuous.comp (.prodMk_right s)⟩
  -- The framing at `s` is the tube around the single point `f s`, read on `ℝᵏ`.
  have hτs : IsOpenEmbedding τs :=
    (h.comp_prodMap_const hs).isOpenEmbedding.comp (Homeomorph.punitProd _).symm.isOpenEmbedding
  -- Along the framing, the collapse is the chart `ℝᵏ → Sᵏ`; the chain rule splits its index.
  have hcomp : (pontryaginThomSphereMap h.isOpenEmbedding s₀).comp τs =
      (onePointHomeomorphSphere k s₀ : C(OnePoint (Fin k → ℝ), _)).comp
        ⟨((↑) : (Fin k → ℝ) → OnePoint (Fin k → ℝ)), OnePoint.continuous_coe⟩ :=
    ContinuousMap.ext fun v ↦ by simp [τs]
  have hchain := oV.localIndex_comp_of_isOpenEmbedding o o' finrank_euclideanSpace_fin
    (g := pontryaginThomSphereMap h.isOpenEmbedding s₀) hτs 0
  have hτs₀ : τs 0 = f s := h.apply_zero s
  rw [hcomp, hτs₀] at hchain
  -- The framing has local index `±1`, whose square is `1`.
  rw [hchain, mul_assoc]
  rcases oV.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o hE
    hτs.isLocalHomeomorph.isLocalHomeomorphOn (mem_univ 0) with h₁ | h₁ <;> simp [h₁]

end Sign

section Degree

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {k : ℕ}
  (o : HomologicalOrientation M E k)
  (o' : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (EuclideanSpace ℝ (Fin k)) k)
  (hE : finrank ℝ E = k)

/-- **The collapse of a point has degree `±1`.** For a framed tube `τ : Unit × ℝᵏ → M` around a
point of a compact oriented `k`-manifold, `k ≥ 1`, the Pontryagin–Thom collapse `M → Sᵏ` has
degree `1` or `-1`: the point is the only preimage of the image of the origin, and the collapse is
a local homeomorphism there. -/
theorem degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one {x : M}
    {τ : Unit × (Fin k → ℝ) → M} (h : IsFramedTube (fun _ : Unit ↦ x) τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) = 1 ∨
      o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) = -1 := by
  have hx : x ∈ range τ := ⟨((), 0), h.apply_zero ()⟩
  have hloc : IsLocalHomeomorphOn (pontryaginThomSphereMap h.isOpenEmbedding s₀) {x} := by
    rw [coe_pontryaginThomSphereMap]
    exact ((onePointHomeomorphSphere k s₀).isLocalHomeomorph.isLocalHomeomorphOn.comp
      h.isLocalHomeomorphOn_pontryaginThomCollapse_point (mapsTo_univ _ _)).mono
        (singleton_subset_iff.2 hx)
  simpa using h.degree_pontryaginThomSphereMap_comp_eq_one_or_eq_neg_one o o' hE s₀ hk
    (ContinuousMap.id M) (x := x) (by simp) (by simpa using hloc)

/-- **The degree of the collapse of a framed point is its local index.** For a framed tube around
a single point `x` of a compact oriented `k`-manifold, `k ≥ 1`, the degree of the collapse
`M → Sᵏ` is its local index at `x`. -/
theorem degree_pontryaginThomSphereMap_point_eq_localIndex {x : M} {τ : Unit × (Fin k → ℝ) → M}
    (h : IsFramedTube (fun _ : Unit ↦ x) τ) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) =
      o.localIndex o' (pontryaginThomSphereMap h.isOpenEmbedding s₀) x := by
  have hfin : (ContinuousMap.id M ⁻¹' range fun _ : Unit ↦ x).Finite := by simp
  have hset : hfin.toFinset = {x} := by simp
  simpa [hset] using h.degree_pontryaginThomSphereMap_comp_eq_sum_localIndex o o' hE s₀ hk
    (ContinuousMap.id M) hfin

variable (oV : HomologicalOrientation (Fin k → ℝ) (Fin k → ℝ) k)

/-- **The degree of the collapse of a framed point is the sign of its framing.** For a framed
tube `τ : Unit × ℝᵏ → M` around a point of a compact oriented `k`-manifold, `k ≥ 1`, and an
orientation `oV` of `ℝᵏ`, the degree of the collapse `M → Sᵏ` is the sign of the chart `ℝᵏ → Sᵏ`
of the complement of the basepoint times the sign of the framing `v ↦ τ ((), v)`, both read
against `oV`. -/
theorem degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex {x : M}
    {τ : Unit × (Fin k → ℝ) → M} (h : IsFramedTube (fun _ : Unit ↦ x) τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) =
      oV.localIndex o' ((onePointHomeomorphSphere k s₀ : C(OnePoint (Fin k → ℝ), _)).comp
          ⟨((↑) : (Fin k → ℝ) → OnePoint (Fin k → ℝ)), OnePoint.continuous_coe⟩) 0 *
        oV.localIndex o ⟨fun v ↦ τ ((), v), h.isOpenEmbedding.continuous.comp (.prodMk_right ())⟩
          0 := by
  rw [h.degree_pontryaginThomSphereMap_point_eq_localIndex o o' hE s₀ hk]
  exact h.localIndex_pontryaginThomSphereMap_eq_localIndex_mul_localIndex oV o o' hE s₀
    (isOpen_discrete _)

/-- **The collapse of a framed point has degree `1` exactly when the framing is positive.** For a
framed tube `τ : Unit × ℝᵏ → M` around a point of a compact oriented `k`-manifold, `k ≥ 1`, the
collapse `M → Sᵏ` has degree `1` exactly when the framing `v ↦ τ ((), v)` and the chart
`ℝᵏ → Sᵏ` of the complement of the basepoint carry one orientation `oV` of `ℝᵏ` to orientations
of the same sign: the framing agrees with the orientation of `M` exactly when the chart agrees
with that of `Sᵏ`. -/
theorem degree_pontryaginThomSphereMap_point_eq_one_iff {x : M} {τ : Unit × (Fin k → ℝ) → M}
    (h : IsFramedTube (fun _ : Unit ↦ x) τ) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) = 1 ↔
      oV.localIndex o ⟨fun v ↦ τ ((), v), h.isOpenEmbedding.continuous.comp (.prodMk_right ())⟩
          0 =
        oV.localIndex o' ((onePointHomeomorphSphere k s₀ : C(OnePoint (Fin k → ℝ), _)).comp
          ⟨((↑) : (Fin k → ℝ) → OnePoint (Fin k → ℝ)), OnePoint.continuous_coe⟩) 0 := by
  rw [h.degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex o o' hE oV s₀ hk]
  set τ₀ : C(Fin k → ℝ, M) :=
    ⟨fun v ↦ τ ((), v), h.isOpenEmbedding.continuous.comp (.prodMk_right ())⟩
  set ι : C(Fin k → ℝ, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (onePointHomeomorphSphere k s₀ : C(OnePoint (Fin k → ℝ), _)).comp
      ⟨((↑) : (Fin k → ℝ) → OnePoint (Fin k → ℝ)), OnePoint.continuous_coe⟩
  -- Both the framing and the chart of the sphere are open embeddings, of local index `±1`.
  have hτ : IsOpenEmbedding τ₀ :=
    h.isOpenEmbedding.comp (Homeomorph.punitProd _).symm.isOpenEmbedding
  have hι : IsOpenEmbedding ι :=
    (onePointHomeomorphSphere k s₀).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  rcases oV.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o hE
      hτ.isLocalHomeomorph.isLocalHomeomorphOn (mem_univ 0) with h₁ | h₁ <;>
    rcases oV.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o' finrank_euclideanSpace_fin
      hι.isLocalHomeomorph.isLocalHomeomorphOn (mem_univ 0) with h₂ | h₂ <;>
    simp [h₁, h₂]

end Degree

end IsFramedTube

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {k : ℕ}

/-- **A map of degree `±1` onto the sphere.** A nonempty compact oriented `k`-manifold, `k ≥ 1`,
has a map of degree `1` or `-1` onto `Sᵏ`; for instance, the Pontryagin–Thom collapse of a point
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`). -/
theorem exists_degree_eq_one_or_eq_neg_one_sphere [Nonempty M] (o : HomologicalOrientation M E k)
    (o' : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (EuclideanSpace ℝ (Fin k)) k)
    (hE : finrank ℝ E = k) (hk : 1 ≤ k) :
    ∃ c : C(M, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1),
      o.degree o' hE c = 1 ∨ o.degree o' hE c = -1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨τ, h⟩ := exists_isFramedTube_point hE x
  let s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨_, h.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one o o' hE s₀ hk⟩

end TauCeti
