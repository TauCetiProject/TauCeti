/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Invariance of domain with parameters

A continuous family, parametrised by an arbitrary topological space `B`, of maps between finite
dimensional real normed spaces of the same dimension, which are injective where defined, has open
total image: if `O ⊆ B × E` is open, `f : B × E → F` is continuous on `O` and
`w ↦ (w.1, f w)` is injective on `O`, then the image of `O` under this map is open in `B × F`. No
assumption is made on `B`, so this does not follow from invariance of domain applied to
`B × E`.

This is the openness statement used to show that a fibre-preserving injective germ between
trivial bundles is a homeomorphism onto an open set, as in Kister's theorem.

## Main results

* `IsOpen.image_fst_prodMk_of_continuousOn_of_injOn`: invariance of domain with parameters.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Germ.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu.
-/

public section

open Set Topology Filter Metric Module

variable {B E F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- If `k` is within `δ / 2` of `g` on a closed ball, `g` is injective there and covers the ball
of radius `δ` about `g y₀`, and `k` maps the open ball to an open set, then `k` covers the ball
of radius `δ / 2` about `g y₀`. -/
private theorem ball_subset_image_of_dist_lt {g k : E → F} {y₀ : E} {ε δ : ℝ} (hε : 0 < ε)
    (hk : ContinuousOn k (closedBall y₀ ε)) (hg : InjOn g (closedBall y₀ ε))
    (hopen : IsOpen (k '' ball y₀ ε)) (hcover : closedBall (g y₀) δ ⊆ g '' ball y₀ ε)
    (hclose : ∀ y ∈ closedBall y₀ ε, dist (k y) (g y) < δ / 2) :
    ball (g y₀) (δ / 2) ⊆ k '' ball y₀ ε := by
  have hsplit : ball (g y₀) (δ / 2) ⊆ k '' ball y₀ ε ∪ (k '' closedBall y₀ ε)ᶜ := by
    intro v hv
    by_cases h : v ∈ k '' closedBall y₀ ε
    · obtain ⟨y, hy, rfl⟩ := h
      refine Or.inl ⟨y, ?_, rfl⟩
      rcases (mem_closedBall.mp hy).lt_or_eq with hlt | heq
      · exact hlt
      have hm : g y ∈ closedBall (g y₀) δ := by
        rw [mem_closedBall]
        have h₁ := dist_triangle (g y) (k y) (g y₀)
        have h₂ := hclose y hy
        rw [dist_comm] at h₂
        have h₃ := mem_ball.mp hv
        linarith
      obtain ⟨z, hz, hzy⟩ := hcover hm
      rw [hg (ball_subset_closedBall hz) hy hzy, mem_ball, heq] at hz
      exact absurd hz (lt_irrefl _)
    · exact Or.inr h
  have hcl : IsClosed (k '' closedBall y₀ ε) :=
    ((isCompact_closedBall y₀ ε).image_of_continuousOn hk).isClosed
  refine (convex_ball _ _).isPreconnected.subset_left_of_subset_union hopen hcl.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hsplit ?_
  exact ⟨k y₀, mem_ball.mpr (hclose y₀ (mem_closedBall_self hε.le)), y₀, mem_ball_self hε, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- **Invariance of domain with parameters.** Let `E` and `F` be finite dimensional real normed
spaces of the same dimension, `B` any topological space, `O ⊆ B × E` open and `f : B × E → F`
continuous on `O`. If `w ↦ (w.1, f w)` is injective on `O`, then it maps `O` onto an open subset
of `B × F`. -/
theorem IsOpen.image_fst_prodMk_of_continuousOn_of_injOn {O : Set (B × E)} (hO : IsOpen O)
    {f : B × E → F} (hf : ContinuousOn f O) (hinj : InjOn (fun w => (w.1, f w)) O)
    (hEF : finrank ℝ E = finrank ℝ F) : IsOpen ((fun w => (w.1, f w)) '' O) := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- `E` is infinite dimensional, so `F` is trivial and the map is the first projection.
    have : Subsingleton F :=
      finrank_zero_iff.1 (hEF ▸ finrank_of_not_finite hE)
    have h : (fun w => (w.1, f w)) '' O = Prod.fst ⁻¹' (Prod.fst '' O) := by
      ext ⟨b, v⟩
      constructor
      · rintro ⟨w, hw, h⟩
        exact ⟨w, hw, (Prod.mk.inj h).1⟩
      · rintro ⟨w, hw, h⟩
        exact ⟨w, hw, Prod.ext h (Subsingleton.elim _ _)⟩
    rw [h]
    exact (isOpenMap_fst _ hO).preimage continuous_fst
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨b₀, y₀⟩, h₀, rfl⟩
  obtain ⟨U, T, hU, hT, hbU, hyT, hUT⟩ := isOpen_prod_iff.mp hO b₀ y₀ h₀
  obtain ⟨ε, hε, hεT⟩ := nhds_basis_closedBall.mem_iff.mp (hT.mem_nhds hyT)
  have hsub : ∀ b ∈ U, ∀ y ∈ closedBall y₀ ε, (b, y) ∈ O := fun b hb y hy => hUT ⟨hb, hεT hy⟩
  have hcont : ∀ b ∈ U, ContinuousOn (fun y => f (b, y)) (closedBall y₀ ε) := fun b hb =>
    hf.comp (Continuous.prodMk_right b).continuousOn fun y hy => hsub b hb y hy
  have hinjb : ∀ b ∈ U, InjOn (fun y => f (b, y)) (closedBall y₀ ε) := fun b hb y hy z hz h =>
    congrArg Prod.snd (hinj (hsub b hb y hy) (hsub b hb z hz) (Prod.ext rfl h))
  have hopen : ∀ b ∈ U, IsOpen ((fun y => f (b, y)) '' ball y₀ ε) := fun b hb =>
    isOpen_ball.image_of_continuousOn_of_injOn ((hcont b hb).mono ball_subset_closedBall)
      ((hinjb b hb).mono ball_subset_closedBall) hEF
  obtain ⟨δ, hδ, hδy⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hopen b₀ hbU).mem_nhds (mem_image_of_mem _ (mem_ball_self hε)))
  have htube : ∀ᶠ b in 𝓝 b₀, ∀ y ∈ closedBall y₀ ε, dist (f (b, y)) (f (b₀, y)) < δ / 2 := by
    refine (isCompact_closedBall y₀ ε).eventually_forall_of_forall_eventually fun y hy => ?_
    have h₁ : ContinuousAt f (b₀, y) := hf.continuousAt (hO.mem_nhds (hsub b₀ hbU y hy))
    have h₂ : ContinuousAt (fun w : B × E => f (b₀, w.2)) (b₀, y) :=
      ContinuousAt.comp (g := f) (f := fun w : B × E => (b₀, w.2)) h₁
        (continuousAt_const.prodMk continuousAt_snd)
    exact (h₁.dist h₂).eventually_lt continuousAt_const (by simpa using half_pos hδ)
  obtain ⟨V, hV, hVo, hbV⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hbU) htube)
  refine mem_of_superset (prod_mem_nhds (hVo.mem_nhds hbV)
    (ball_mem_nhds (f (b₀, y₀)) (half_pos hδ))) ?_
  rintro ⟨b, u⟩ ⟨hb, hu⟩
  have hbU' := (hV hb).1
  obtain ⟨y, hy, hyu⟩ := ball_subset_image_of_dist_lt hε (hcont b hbU') (hinjb b₀ hbU)
    (hopen b hbU') hδy (hV hb).2 hu
  exact ⟨(b, y), hsub b hbU' y (ball_subset_closedBall hy), Prod.ext rfl hyu⟩
