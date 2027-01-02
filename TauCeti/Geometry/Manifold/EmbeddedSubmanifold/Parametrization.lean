/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.TangentCone.Embedding
import TauCeti.Analysis.Normed.Module.FiniteDimension.LeftInverse

/-!
# Local parametrizations of an embedded submanifold with a retraction

Let `A` be a subset of a normed space `E`. `TauCeti.IsLocalParametrization 𝕜 r ψ ρ T O A` says that
`ψ : F → E` is a `C^r` parametrization of the part `A ∩ O` of `A` in an open set `O` by an open set
`T` of a normed space `F`, and that `ρ : E → F` is a `C^r` map on `O` with values in `T` that
inverts it: `ρ (ψ t) = t` for `t ∈ T`. So `ψ ∘ ρ` retracts `O` onto `A ∩ O`. Near each of its points
a `C^r` embedded `k`-submanifold has such a parametrization by an open ball of `ℝ^k`
(`TauCeti.IsEmbeddedSubmanifoldAt.exists_isLocalParametrization`).

The retraction extends the objects given in the coordinates `t` to an open subset of `E`: a function
`φ` on `T` to `φ ∘ ρ`, and the vector field `Y` on `T`, read as the tangent field `dψ(Y)` of `A`, to
`y ↦ dψ_{ρ y} (Y (ρ y))`. The function `y ↦ y - ψ (ρ y)` vanishes on `O` exactly at the points of
`A` (`TauCeti.IsLocalParametrization.mem_iff`), and the kernel of its derivative at a point of `A`
is the tangent space of `A`
(`TauCeti.IsLocalParametrization.ker_one_sub_fderiv_comp_fderiv_eq_range_fderiv`).

## Main results

* `TauCeti.IsEmbeddedSubmanifoldAt.exists_isLocalParametrization`: existence, with `O` in a given
  neighbourhood and `T` a ball.
* `TauCeti.IsEmbeddedSubmanifoldAt.exists_isOpen_isConnected_inter`: a submanifold is connected in
  arbitrarily small open neighbourhoods of each of its points.
* `TauCeti.exists_countable_cover_isLocalParametrization`: countably many of them, around points of
  the submanifold, cover an embedded submanifold.
* `TauCeti.IsLocalParametrization.fderiv_retraction_comp_fderiv`: `dρ ∘ dψ = 1`, so `ψ` is an
  immersion (`TauCeti.IsLocalParametrization.injective_fderiv`).
* `TauCeti.IsLocalParametrization.coe_range_fderiv_eq_tangentConeAt`: the range of `dψ_t`
  is the tangent cone of `A` at `ψ t`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

section Defs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `IsLocalParametrization 𝕜 r ψ ρ T O A`: the map `ψ : F → E` is a `C^r` parametrization of
`A ∩ O` by the open set `T`, and `ρ`, of class `C^r` on the open set `O` with values in `T`, is a
left inverse of `ψ` on `T`. -/
structure IsLocalParametrization (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (r : ℕ∞ω)
    (ψ : F → E) (ρ : E → F) (T : Set F) (O A : Set E) : Prop where
  /-- The parameter domain is open. -/
  isOpen_source : IsOpen T
  /-- The ambient domain is open. -/
  isOpen_target : IsOpen O
  /-- The parametrization is `C^r`. -/
  contDiffOn : ContDiffOn 𝕜 r ψ T
  /-- The retraction is `C^r`. -/
  contDiffOn_retraction : ContDiffOn 𝕜 r ρ O
  /-- The retraction takes values in the parameter domain. -/
  mapsTo_retraction : MapsTo ρ O T
  /-- The retraction inverts the parametrization. -/
  leftInvOn : LeftInvOn ρ ψ T
  /-- The parametrization is onto the part of `A` in `O`. -/
  image_eq : ψ '' T = A ∩ O

namespace IsLocalParametrization

variable {r : ℕ∞ω} {ψ : F → E} {ρ : E → F} {T : Set F} {O A : Set E} {t : F} {y : E}

/-- A local parametrization is injective. -/
theorem injOn (h : IsLocalParametrization 𝕜 r ψ ρ T O A) : InjOn ψ T :=
  h.leftInvOn.injOn

/-- A local parametrization maps the parameter domain into `A ∩ O`. -/
theorem apply_mem (h : IsLocalParametrization 𝕜 r ψ ρ T O A) (ht : t ∈ T) : ψ t ∈ A ∩ O :=
  h.image_eq ▸ mem_image_of_mem ψ ht

/-- The retraction is the identity on `A ∩ O`. -/
theorem apply_retraction (h : IsLocalParametrization 𝕜 r ψ ρ T O A) (hy : y ∈ A ∩ O) :
    ψ (ρ y) = y := by
  obtain ⟨t, ht, rfl⟩ := h.image_eq ▸ hy
  rw [h.leftInvOn ht]

/-- A point of `O` lies in `A` exactly when it is fixed by `ψ ∘ ρ`. -/
theorem mem_iff (h : IsLocalParametrization 𝕜 r ψ ρ T O A) (hy : y ∈ O) : y ∈ A ↔ ψ (ρ y) = y :=
  ⟨fun hA ↦ h.apply_retraction ⟨hA, hy⟩, fun he ↦ he ▸ (h.apply_mem (h.mapsTo_retraction hy)).1⟩

/-- A local parametrization of class `C^r'` is one of class `C^r` for `r ≤ r'`. -/
theorem of_le {r' : ℕ∞ω} (h : IsLocalParametrization 𝕜 r' ψ ρ T O A) (hr : r ≤ r') :
    IsLocalParametrization 𝕜 r ψ ρ T O A :=
  { h with
    contDiffOn := h.contDiffOn.of_le hr
    contDiffOn_retraction := h.contDiffOn_retraction.of_le hr }

/-- A local parametrization is `C^r` at the points of the parameter domain. -/
theorem contDiffAt (h : IsLocalParametrization 𝕜 r ψ ρ T O A) (ht : t ∈ T) :
    ContDiffAt 𝕜 r ψ t :=
  h.contDiffOn.contDiffAt (h.isOpen_source.mem_nhds ht)

/-- The retraction of a local parametrization is `C^r` at the points of `O`. -/
theorem contDiffAt_retraction (h : IsLocalParametrization 𝕜 r ψ ρ T O A) (hy : y ∈ O) :
    ContDiffAt 𝕜 r ρ y :=
  h.contDiffOn_retraction.contDiffAt (h.isOpen_target.mem_nhds hy)

/-- The derivatives of the retraction and the parametrization compose to the identity. -/
theorem fderiv_retraction_comp_fderiv (h : IsLocalParametrization 𝕜 r ψ ρ T O A) (hr : r ≠ 0)
    (ht : t ∈ T) : fderiv 𝕜 ρ (ψ t) ∘L fderiv 𝕜 ψ t = 1 :=
  fderiv_comp_fderiv_eq_id_of_eqOn_comp_id (h.isOpen_source.uniqueDiffWithinAt ht)
    ((h.contDiffAt ht).differentiableAt hr)
    ((h.contDiffAt_retraction (h.apply_mem ht).2).differentiableAt hr) h.leftInvOn ht

/-- A local parametrization is an immersion. -/
theorem injective_fderiv (h : IsLocalParametrization 𝕜 r ψ ρ T O A) (hr : r ≠ 0) (ht : t ∈ T) :
    Injective (fderiv 𝕜 ψ t) :=
  LeftInverse.injective (g := fderiv 𝕜 ρ (ψ t)) fun v ↦
    congr($(h.fderiv_retraction_comp_fderiv hr ht) v)

/-- The defining function `y ↦ y - ψ (ρ y)` of `A` in `O` has derivative `v ↦ v - dψ (dρ v)` at
every `y ∈ O`. -/
theorem hasFDerivAt_sub_comp_retraction (h : IsLocalParametrization 𝕜 r ψ ρ T O A) (hr : r ≠ 0)
    (hy : y ∈ O) :
    HasFDerivAt (fun z ↦ z - ψ (ρ z)) (1 - fderiv 𝕜 ψ (ρ y) ∘L fderiv 𝕜 ρ y) y :=
  (hasFDerivAt_id y).sub <|
    ((h.contDiffAt (h.mapsTo_retraction hy)).differentiableAt hr).hasFDerivAt.comp y
      ((h.contDiffAt_retraction hy).differentiableAt hr).hasFDerivAt

/-- The kernel of the derivative of the defining function `y ↦ y - ψ (ρ y)` at the point `ψ t` of
`A` is the range of `dψ_t`. -/
theorem ker_one_sub_fderiv_comp_fderiv_eq_range_fderiv (h : IsLocalParametrization 𝕜 r ψ ρ T O A)
    (hr : r ≠ 0) (ht : t ∈ T) :
    (1 - fderiv 𝕜 ψ t ∘L fderiv 𝕜 ρ (ψ t)).ker = (fderiv 𝕜 ψ t).range := by
  have hinv : LeftInverse (fderiv 𝕜 ρ (ψ t)).toLinearMap (fderiv 𝕜 ψ t).toLinearMap := fun u ↦
    congr($(h.fderiv_retraction_comp_fderiv hr ht) u)
  rw [LinearMap.range_eq_ker_of_leftInverse hinv, ← LinearMap.ker_neg]
  congr 1
  ext v
  simp

/-- **The tangent space in a parametrization.** The range of the derivative of a local
parametrization is the tangent cone of the parametrized set. -/
theorem coe_range_fderiv_eq_tangentConeAt (h : IsLocalParametrization 𝕜 r ψ ρ T O A)
    (hr : r ≠ 0) (ht : t ∈ T) :
    ((fderiv 𝕜 ψ t).range : Set E) = tangentConeAt 𝕜 A (ψ t) := by
  have h' := (((h.contDiffAt ht).differentiableAt hr).hasFDerivAt.hasFDerivWithinAt
    ).image_tangentConeAt_of_leftInvOn (((h.contDiffAt_retraction (h.apply_mem ht).2
      ).differentiableAt hr).hasFDerivAt.hasFDerivWithinAt) (by
        rw [insert_eq_of_mem ht]
        exact h.leftInvOn)
  rwa [tangentConeAt_of_mem_nhds (h.isOpen_source.mem_nhds ht), image_univ, h.image_eq,
    tangentConeAt_inter_nhds (h.isOpen_target.mem_nhds (h.apply_mem ht).2)] at h'

/-- A set covered by the domains of local parametrizations is the union of their images. -/
theorem iUnion_image_eq {ι : Type*} {ψ : ι → F → E} {ρ : ι → E → F} {T : ι → Set F}
    {O : ι → Set E} (h : ∀ i, IsLocalParametrization 𝕜 r (ψ i) (ρ i) (T i) (O i) A)
    (hA : A ⊆ ⋃ i, O i) : ⋃ i, ψ i '' T i = A := by
  simp only [(h _).image_eq, ← inter_iUnion]
  exact inter_eq_left.2 hA

end IsLocalParametrization

end Defs

/-- **An embedded submanifold has local parametrizations with a retraction.** If `A` is a `C^r`
embedded `k`-submanifold near a point `x ∈ A`, then every neighbourhood `N` of `x` contains an open
`O ∋ x` such that `A ∩ O` is parametrized by an open ball of `ℝ^k`, with a `C^r` retraction of
`O`. -/
theorem IsEmbeddedSubmanifoldAt.exists_isLocalParametrization {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ∞ω} {k : ℕ} {A N : Set E} {x : E}
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k A x) (hx : x ∈ A) (hN : N ∈ 𝓝 x) :
    ∃ (ψ : EuclideanSpace ℝ (Fin k) → E) (ρ : E → EuclideanSpace ℝ (Fin k)) (O : Set E) (ε : ℝ),
      x ∈ O ∧ O ⊆ N ∧ IsLocalParametrization ℝ r ψ ρ (Metric.ball (ρ x) ε) O A := by
  obtain ⟨L, φ, hL, hxφ, hA, hφ, hφ'⟩ := isEmbeddedSubmanifoldAt_iff.1 h
  rw [contMDiffOn_iff_contDiffOn] at hφ hφ'
  -- `i` parametrizes the model subspace by `ℝ^k` and `p` is a projection onto it.
  have : FiniteDimensional ℝ L := Module.finite_of_rank_eq_nat hL
  obtain ⟨i, p, hp, hiL⟩ := L.exists_leftInverse_range_eq_of_finrank_eq
    (F := EuclideanSpace ℝ (Fin k)) (by simp [Module.finrank_eq_of_rank_eq hL])
  have hip (z : E) (hz : z ∈ L) : i (p z) = z :=
    (hiL.ge hz).elim fun t ht ↦ ht ▸ congrArg i (hp t)
  have hφx : φ x ∈ L := (hA.mem_iff hxφ).1 hx
  -- A ball around the coordinates of `x` is mapped into `N ∩ φ.source`.
  have hψ : ContinuousAt (fun t ↦ φ.symm (i t)) (p (φ x)) := by
    refine ContinuousAt.comp (g := φ.symm) ?_ i.continuous.continuousAt
    rw [hip _ hφx]
    exact φ.continuousAt_symm (φ.map_source hxφ)
  have hN' : ∀ᶠ t in 𝓝 (p (φ x)), i t ∈ φ.target ∧ φ.symm (i t) ∈ interior N := by
    refine (i.continuous.continuousAt.eventually_mem (φ.open_target.mem_nhds ?_)).and
      (hψ.eventually_mem (isOpen_interior.mem_nhds ?_))
    · rw [hip _ hφx]
      exact φ.map_source hxφ
    · rw [hip _ hφx, φ.left_inv hxφ]
      exact mem_interior_iff_mem_nhds.2 hN
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hN'
  have hρ : ContinuousOn (fun y ↦ p (φ y)) φ.source := p.continuous.comp_continuousOn φ.continuousOn
  refine ⟨fun t ↦ φ.symm (i t), fun y ↦ p (φ y),
    interior N ∩ (φ.source ∩ (fun y ↦ p (φ y)) ⁻¹' Metric.ball (p (φ x)) ε), ε,
    ⟨mem_interior_iff_mem_nhds.2 hN, hxφ, Metric.mem_ball_self hε⟩,
    inter_subset_left.trans interior_subset,
    { isOpen_source := Metric.isOpen_ball
      isOpen_target := isOpen_interior.inter (hρ.isOpen_inter_preimage φ.open_source
        Metric.isOpen_ball)
      contDiffOn := hφ'.comp i.contDiff.contDiffOn fun t ht ↦ (hball t ht).1
      contDiffOn_retraction := p.contDiff.comp_contDiffOn
        (hφ.mono (inter_subset_right.trans inter_subset_left))
      mapsTo_retraction := fun y hy ↦ hy.2.2
      leftInvOn := fun t ht ↦ by
        simp only [φ.right_inv (hball t ht).1]
        exact hp t
      image_eq := ?_ }⟩
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hs := φ.map_target (hball t ht).1
    refine ⟨(hA.mem_iff hs).2 ?_, (hball t ht).2, hs, ?_⟩
    · rw [φ.right_inv (hball t ht).1]
      exact hiL.le ⟨t, rfl⟩
    · rw [mem_preimage, φ.right_inv (hball t ht).1, hp]
      exact ht
  · rintro ⟨hyA, -, hys, hyb⟩
    exact ⟨p (φ y), hyb, by simp only [hip _ ((hA.mem_iff hys).1 hyA), φ.left_inv hys]⟩

/-- **An embedded submanifold is locally connected.** If `A` is a `C^r` embedded `k`-submanifold
near a point `x ∈ A`, then every neighbourhood `N` of `x` contains an open `O ∋ x` with `A ∩ O`
connected. -/
theorem IsEmbeddedSubmanifoldAt.exists_isOpen_isConnected_inter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ∞ω} {k : ℕ} {A N : Set E} {x : E}
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k A x) (hx : x ∈ A) (hN : N ∈ 𝓝 x) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ O ⊆ N ∧ IsConnected (A ∩ O) := by
  obtain ⟨ψ, ρ, O, ε, hxO, hON, hψ⟩ := h.exists_isLocalParametrization hx hN
  exact ⟨O, hψ.isOpen_target, hxO, hON, ⟨x, hx, hxO⟩, hψ.image_eq ▸
    (convex_ball _ _).isPreconnected.image ψ hψ.contDiffOn.continuousOn⟩

/-- **A submanifold is covered by countably many local parametrizations** by balls of `ℝ^k`. They
are indexed by points `x` of the submanifold, and the one with index `x` is a parametrization
around `x`. -/
theorem exists_countable_cover_isLocalParametrization {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] {r : ℕ∞ω} {k : ℕ} {S : Set E}
    (h : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) :
    ∃ (I : Set E) (ψ : E → EuclideanSpace ℝ (Fin k) → E) (ρ : E → E → EuclideanSpace ℝ (Fin k))
      (O : E → Set E) (ε : E → ℝ), I ⊆ S ∧ I.Countable ∧ S ⊆ ⋃ x ∈ I, O x ∧ (∀ x ∈ I, x ∈ O x) ∧
        ∀ x ∈ I, IsLocalParametrization ℝ r (ψ x) (ρ x) (Metric.ball (ρ x x) (ε x)) (O x) S := by
  choose! ψ ρ O ε hxO _ hψ using fun x hx ↦ (h x hx).exists_isLocalParametrization hx univ_mem
  obtain ⟨I, hIS, hI, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin fun x hx ↦
    mem_nhdsWithin_of_mem_nhds ((hψ x hx).isOpen_target.mem_nhds (hxO x hx))
  exact ⟨I, ψ, ρ, O, ε, hIS, hI, hcover, fun x hx ↦ hxO x (hIS hx), fun x hx ↦ hψ x (hIS hx)⟩

end TauCeti
