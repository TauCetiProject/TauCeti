/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Cech
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Leray
import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.Bergman.Finiteness
import TauCeti.Geometry.Manifold.CoordinateBall
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas

/-!
# Finite dimensionality of `H¹(X, 𝒪(L))` on a compact Riemann surface

Let `L` be a holomorphic line bundle, with any normed rank-one model `F`, on a compact Hausdorff
Riemann surface `X`. The first Čech cohomology `H¹(X, 𝒪(L))` of its sheaf of holomorphic sections
is a finite-dimensional complex vector space (Forster, Theorem 14.9 and §29). For the trivial line
bundle this is the finite dimensionality of `H¹(X, 𝒪)` for the holomorphic structure sheaf.

The proof combines two inputs, with Čech cochains read in holomorphic frames of `L`.

* On a coordinate disc contained in the base set of a holomorphic trivialization, the sheaf
  `𝒪(L)` is isomorphic to `𝒪` (`Bundle.Trivialization.holomorphicSectionSheafIso`), so such discs
  are acyclic for `𝒪(L)` (`TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Leray`).
  They form a neighbourhood basis, so on a compact surface the degree-one Leray theorem computes
  `H¹(X, 𝒪(L))` on every finite cover by opens with vanishing `H¹`.
* The Bergman-space argument of `TauCeti.RiemannSurface.ChartBergman`, with the overlap scalars
  `g i j` the actual transition functions between the frames: for three nested families
  `W'' ≤ W' ≤ W` of frame discs with relatively compact closures, finitely many square-integrable
  cocycles on `W'` span every holomorphic Čech `1`-cocycle on `W''` up to holomorphic coboundaries
  (`ChartBergman.exists_finset_forall_cocycle_eq_add_smul_sub`). Read through the native sections
  of `𝒪(L)` and the classical description of degree one Čech cohomology of a cover
  (`TauCeti.Topology.CechOne`), this says that the Čech `H¹` of the cover `W''` is finitely
  generated (`ChartBergman.finite_homology_one_cechComplex_holomorphicSectionSheaf`, in
  `TauCeti.Analysis.Complex.RiemannSurface.Cohomology.Bergman.Finiteness`).

A finite cover by coordinate balls `(e i).preimageBall (c i) (r i)` whose concentric balls of
radius `8 r i` are still coordinate balls inside the base set of a trivialization
(`TauCeti.exists_finite_preimageBall_cover_baseSet`) gives such nested families, with radii
`r i < 2 r i < 4 r i < 8 r i`.

## Main results

* `TauCeti.RiemannSurface.finiteDimensional_holomorphicSectionCechCohomology_one`:
  `H¹(X, 𝒪(L))` is finite-dimensional on every compact Hausdorff Riemann surface.
* `TauCeti.RiemannSurface.finiteDimensional_cechCohomology_one_holomorphicStructureSheafModules`:
  `H¹(X, 𝒪)` is finite-dimensional on every compact Hausdorff Riemann surface.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §§12–14 (Theorem 14.9) and §29.
-/

public noncomputable section

open Bundle CategoryTheory Metric Opposite Set TopologicalSpace Topology
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ω F V 𝓘(ℂ)]

namespace TauCeti.RiemannSurface

/-- **Finiteness of `H¹(X, 𝒪(L))`** (Forster 14.9, §29). On a compact Hausdorff Riemann surface,
the first Čech cohomology of the sheaf of holomorphic sections of a holomorphic line bundle, with
any normed rank-one model, is a finite-dimensional complex vector space. -/
theorem finiteDimensional_holomorphicSectionCechCohomology_one [CompactSpace X] [T2Space X]
    (hF : Module.finrank ℂ F = 1) :
    FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1) := by
  have : Module.Finite ℂ F := Module.finite_of_finrank_eq_succ hF
  obtain ⟨q⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (hF.trans (Module.finrank_self ℂ).symm)
  -- Coordinate balls `B i = (e i).preimageBall (c i) (r i)` covering `X`, with `8 r i` in range
  -- and the ball of radius `8 r i` inside the base set of a trivialization `τ i`.
  obtain ⟨ι, _, e, c, r, k, hatlas, hr, hK, hτ, hcov⟩ :=
    exists_finite_preimageBall_cover_baseSet (H := ℂ) 8 (F := F) (V := V)
  let τ (i : ι) := trivializationAt F V (k i)
  have he (i : ι) : e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X :=
    IsManifold.subset_maximalAtlas (hatlas i)
  have hτa (i : ι) := Trivialization.mem_maximalAtlas_of_memTrivializationAtlas 𝓘(ℂ) ω (τ i)
  have hsmall (i : ι) (a : ℝ) (ha : a ≤ 8) : closedBall (c i) (a * r i) ⊆ (e i).target :=
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right ha (hr i).le)).trans (hK i)
  have hlt (i : ι) {a b : ℝ} (hab : a < b) : a * r i < b * r i :=
    mul_lt_mul_of_pos_right hab (hr i)
  -- The innermost family `B`, written with `one_mul` so that it matches the cover.
  have hB (i : ι) : (e i).preimageBall (c i) (r i) =
      ⟨(e i).source ∩ e i ⁻¹' eball (c i) (.ofReal (r i)),
        (e i).isOpen_inter_preimage isOpen_eball⟩ := by
    ext x
    rw [SetLike.mem_coe, OpenPartialHomeomorph.mem_preimageBall, Opens.coe_mk, eball_ofReal]
    rfl
  have hfin := ChartBergman.finite_homology_one_cechComplex_holomorphicSectionSheaf τ
    (fun _ ↦ q) hτa he
    (W := fun i ↦ (e i).preimageBall (c i) (4 * r i))
    (W' := fun i ↦ (e i).preimageBall (c i) (2 * r i))
    (W'' := fun i ↦ (e i).preimageBall (c i) (r i)) (R := fun i ↦ .ofReal (8 * r i))
    (fun i ↦ by rw [eball_ofReal]; exact ball_subset_closedBall.trans (hK i))
    (fun i ↦ hτ i 8 le_rfl)
    (fun i ↦ (e i).isCompact_closure_preimageBall (hsmall i 4 (by norm_num)))
    (fun i ↦ by
      rw [eball_ofReal, ← OpenPartialHomeomorph.coe_preimageBall]
      exact (e i).closure_preimageBall_subset (hsmall i 4 (by norm_num)) (hlt i (by norm_num)))
    (fun i ↦ (e i).closure_preimageBall_subset (hsmall i 2 (by norm_num)) (hlt i (by norm_num)))
    (fun i ↦ by
      simpa only [one_mul] using (e i).closure_preimageBall_subset (hsmall i 1 (by norm_num))
        (hlt i (by norm_num : (1 : ℝ) < 2)))
    (.mk hcov)
  refine (Sheaf.finite_cechCohomology_one_iff_finite_homology_cechComplex _
    (fun W hW ↦ exists_finite_cover_subsingleton_H'_one_holomorphicSectionSheaf hF W hW)
    (fun i ↦ (e i).preimageBall (c i) (r i)) hcov fun i ↦ ?_).2 hfin
  have hT : eball (c i) (.ofReal (r i)) ⊆ (e i).target := by
    rw [eball_ofReal]
    simpa only [one_mul] using ball_subset_closedBall.trans (hsmall i 1 (by norm_num))
  rw [hB]
  exact (τ i).subsingleton_H'_one_holomorphicSectionSheaf_chart_eball q (hτa i) (he i) hT
    (by simpa only [one_mul] using hτ i 1 (by norm_num))

/-- **Finiteness of `H¹(X, 𝒪(L))` for line bundles with model fibre `ℂ`.** -/
instance finiteDimensional_holomorphicSectionCechCohomology_one_complex
    {L : X → Type} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [∀ x, TopologicalSpace (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ)] [CompactSpace X] [T2Space X] :
    FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ L 1) :=
  finiteDimensional_holomorphicSectionCechCohomology_one (Module.finrank_self ℂ)

/-- **Finiteness of `H¹(X, 𝒪)`** (Forster 14.9). On a compact Hausdorff Riemann surface the first
Čech cohomology of the holomorphic structure sheaf is a finite-dimensional complex vector space:
it is the cohomology of the trivial line bundle. -/
instance finiteDimensional_cechCohomology_one_holomorphicStructureSheafModules [CompactSpace X]
    [T2Space X] :
    FiniteDimensional ℂ ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) X).obj) :=
  (holomorphicSectionCechCohomology.trivialIso 𝓘(ℂ) X 1).toLinearEquiv.finiteDimensional

end TauCeti.RiemannSurface
