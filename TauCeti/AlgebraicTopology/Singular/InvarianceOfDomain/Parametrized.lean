/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Normed.Module.Ball.ImageContainment
public import TauCeti.Topology.Homeomorph.CompactOpen
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Invariance of domain with parameters

Let `E` and `F` be real normed spaces, `F` finite dimensional, with the same `finrank`, and let `B`
be any topological space. If `O ⊆ B × E` is open, `f : B × E → F` is continuous on `O` and
`w ↦ (w.1, f w)` is injective on `O`, then this map is an open embedding of `O` into `B × F`. No
assumption is made on `B`, so this does not follow from invariance of domain applied to `B × E`.
The case of an infinite dimensional `E` is the case of rank zero: then `F` is trivial and the map is
the first projection.

This is the openness statement used to show that a fibre-preserving injective germ between
trivial bundles is a homeomorphism onto an open set, as in Kister's theorem. As a consequence, a
family of homeomorphisms between finite dimensional spaces which is jointly continuous has jointly
continuous inverses, so it is continuous into `E ≃ₜ F`.

## Main results

* `IsOpen.image_fst_prodMk_of_continuousOn_of_injOn`: invariance of domain with parameters.
* `IsOpen.isOpenEmbedding_restrict_fst_prodMk_of_continuousOn_of_injOn`: the same as an open
  embedding.
* `TauCeti.continuous_uncurry_homeomorph_symm`,
  `TauCeti.continuous_homeomorph_of_continuous_uncurry`: continuity of the inverses of a jointly
  continuous family of homeomorphisms.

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

omit [FiniteDimensional ℝ E] in
/-- **Invariance of domain with parameters.** Let `E` and `F` be real normed spaces with `F` finite
dimensional and the same `finrank`, `B` any topological space, `O ⊆ B × E` open and `f : B × E → F`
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
  obtain ⟨δ, hδ, hδy⟩ := nhds_basis_ball.mem_iff.mp
    ((hopen b₀ hbU).mem_nhds (mem_image_of_mem _ (mem_ball_self hε)))
  have hsep (y : E) (hy : y ∈ sphere y₀ ε) : δ ≤ dist (f (b₀, y)) (f (b₀, y₀)) :=
    le_of_not_gt fun h => by
      obtain ⟨z, hz, hzy⟩ := hδy (mem_ball.mpr h)
      have := hinjb b₀ hbU (ball_subset_closedBall hz) (sphere_subset_closedBall hy) hzy
      exact (mem_ball.mp (this ▸ hz)).ne (mem_sphere.mp hy)
  have htube : ∀ᶠ b in 𝓝 b₀, ∀ y ∈ closedBall y₀ ε, dist (f (b, y)) (f (b₀, y)) < δ / 2 := by
    rw [← hU.nhdsWithin_eq hbU]
    exact (isCompact_closedBall y₀ ε).eventually_forall_dist_lt_of_continuousOn
      (f := fun b y => f (b, y)) (hf.mono fun w hw => hsub w.1 hw.1 w.2 hw.2) hbU (half_pos hδ)
  obtain ⟨V, hV, hVo, hbV⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hbU) htube)
  refine mem_of_superset (prod_mem_nhds (hVo.mem_nhds hbV)
    (ball_mem_nhds (f (b₀, y₀)) (half_pos hδ))) ?_
  rintro ⟨b, u⟩ ⟨hb, hu⟩
  have hbU' := (hV hb).1
  obtain ⟨y, hy, hyu⟩ := (hopen b hbU').ball_subset_image_of_dist_lt
    ((isCompact_closedBall y₀ ε).image_of_continuousOn (hcont b hbU')).isClosed hε hsep
    ((hV hb).2 y₀ (mem_closedBall_self hε.le))
    (fun y hy => ((hV hb).2 y (sphere_subset_closedBall hy)).le) hu
  exact ⟨(b, y), hsub b hbU' y (ball_subset_closedBall hy), Prod.ext rfl hyu⟩

omit [FiniteDimensional ℝ E] in
/-- Under the hypotheses of invariance of domain with parameters, `w ↦ (w.1, f w)` restricted to `O`
is an open embedding. -/
theorem IsOpen.isOpenEmbedding_restrict_fst_prodMk_of_continuousOn_of_injOn {O : Set (B × E)}
    (hO : IsOpen O) {f : B × E → F} (hf : ContinuousOn f O)
    (hinj : InjOn (fun w => (w.1, f w)) O) (hEF : finrank ℝ E = finrank ℝ F) :
    IsOpenEmbedding (O.domRestrict fun w => (w.1, f w)) := by
  refine .of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_fst.prodMk hf))
    (injOn_iff_injective.mp hinj) fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  rw [image_domRestrict]
  exact (hV.inter hO).image_fst_prodMk_of_continuousOn_of_injOn (hf.mono inter_subset_right)
    (hinj.mono inter_subset_right) hEF

namespace TauCeti

variable {Z : Type*} [TopologicalSpace Z]

omit [FiniteDimensional ℝ E] in
/-- If a family of homeomorphisms between real normed spaces of the same finite dimension is jointly
continuous, then so is the family of inverses. -/
theorem continuous_uncurry_homeomorph_symm (hEF : finrank ℝ E = finrank ℝ F) {h : Z → E ≃ₜ F}
    (hh : Continuous fun w : Z × E => h w.1 w.2) :
    Continuous fun w : Z × F => (h w.1).symm w.2 := by
  let Φ : Z × E ≃ Z × F :=
    ⟨fun w => (w.1, h w.1 w.2), fun w => (w.1, (h w.1).symm w.2), fun w => by simp,
      fun w => by simp⟩
  have hΦ : IsOpenMap Φ := fun U hU =>
    hU.image_fst_prodMk_of_continuousOn_of_injOn (f := fun w => h w.1 w.2) hh.continuousOn
      Φ.injective.injOn hEF
  exact continuous_snd.comp
    (Φ.toHomeomorphOfContinuousOpen (continuous_fst.prodMk hh) hΦ).symm.continuous

omit [FiniteDimensional ℝ E] in
/-- A jointly continuous family of homeomorphisms between real normed spaces of the same finite
dimension is continuous into the space of homeomorphisms. -/
theorem continuous_homeomorph_of_continuous_uncurry (hEF : finrank ℝ E = finrank ℝ F)
    {h : Z → E ≃ₜ F} (hh : Continuous fun w : Z × E => h w.1 w.2) : Continuous h :=
  continuous_homeomorph_iff.2
    ⟨ContinuousMap.continuous_of_continuous_uncurry (fun z => (h z).toContinuousMap) hh,
      ContinuousMap.continuous_of_continuous_uncurry (fun z => (h z).symm.toContinuousMap)
        (continuous_uncurry_homeomorph_symm hEF hh)⟩

end TauCeti
