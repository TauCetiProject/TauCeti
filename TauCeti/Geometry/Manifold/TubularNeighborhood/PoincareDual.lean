/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
import TauCeti.Topology.VectorBundle.Thom.IntegralCoefficients
import TauCeti.Topology.VectorBundle.Thom.IntersectionPairing

/-!
# Poincaré duals of classes supported on a submanifold

Let `f : M → N` be a smooth embedding with closed image in a closed oriented `n`-manifold, and let
`p + q = n`. If a class `c ∈ Hᵖ(N; ℤ)` comes from the relative group `Hᵖ(N, N ∖ f(M); ℤ)`, then its
Poincaré dual is the image under `f` of a class of `H_q(M; ℤ)`
(`TauCeti.SmoothEmbedding.exists_poincareDualEquiv_eq_map`): by excision, `c` is the extension of a
relative class of a tubular neighborhood, and capping such an extension with the fundamental class
gives a class carried by the core of the tube. Neither `M` nor its normal bundle has to be oriented,
and `p` need not be the codimension of `M`. For `p = q = 2` in a four-manifold,
`TauCeti.SmoothEmbedding.exists_secondPoincareDualEquiv_eq_map` states the result in
`TauCeti.secondHomology N`, where the intersection form lives.

In a four-manifold, the Euler class of an oriented plane bundle with a section vanishing only on
`f(M)` is of this form. In this way every class in `H₂(N; ℤ)` is carried by an embedded surface, the
zero set of a generic section of a line bundle.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Section 6 and Proposition 12.8.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics 20, AMS, 1999, Proposition 1.2.3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Set Bundle AlgebraicTopology
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E V H M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V V} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

/-- **The Poincaré dual of a class supported on a submanifold is carried by the submanifold**: if
`c ∈ Hᵖ(N; ℤ)` is the image of a class of `Hᵖ(N, N ∖ f(M); ℤ)`, for a smooth embedding `f : M → N`
with closed image in a closed oriented `n`-manifold, and `p + q = n`, then `PD(c) = f_* w` for some
`w ∈ H_q(M; ℤ)`. -/
theorem exists_poincareDualEquiv_eq_map (f : SmoothEmbedding I J ∞ M N)
    (hf : IsClosed (range f)) {n p q : ℕ} (o : HomologicalOrientation N V n)
    (hV : finrank ℝ V = n) (h : p + q = n)
    {c : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) p}
    (hc : c ∈ range ((TopPair.ofSubset ((range f)ᶜ : Set (TopCat.of N))).singularCohomologyπ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p)) :
    ∃ w : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
        (TopCat.of M),
      o.poincareDualEquiv hV h ((TopCat.of N).uliftIntegralCohomologyEquiv p c) =
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) w := by
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact V N
  obtain ⟨r, rfl⟩ := hc
  let P := EuclideanSpace ℝ (Fin (finrank ℝ V - finrank ℝ E))
  have hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E := finrank_euclideanSpace_fin
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let := f.normalSpaceFiberBundle hn hdim
  have := f.normalSpaceVectorBundle hn hdim
  let g : C(M, N) := ⟨f, f.contMDiff.continuous⟩
  have hΦ := f.isOpenEmbedding_tube hdim
  have hΦf : ∀ b, f.tube hdim (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) b) = g b :=
    f.tube_zeroSection hdim
  have hr := tubeExtension_singularCohomologyMap_tubePairMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) P _ hΦ hΦf hf r
  have hr' := uliftIntegralCohomologyEquiv_tubeExtension hΦ hΦf hf p
    (TopPair.singularCohomologyMap (tubePairMap P _ (f.tube hdim) hΦ.injective hΦf) p r)
  rw [hr] at hr'
  exact ⟨_, (congrArg _ hr').trans (poincareDualEquiv_tubeExtension o hV hΦ hΦf hf h _)⟩

/-- **The Poincaré dual of a degree two class supported on a submanifold of a four-manifold**: the
case `p = q = 2` of `TauCeti.SmoothEmbedding.exists_poincareDualEquiv_eq_map`, with the dual in
`TauCeti.secondHomology N`. If `c ∈ H²(N; ℤ)` is the image of a class of `H²(N, N ∖ f(M); ℤ)`, then
`PD(c) = f_* z` for some `z ∈ H₂(M; ℤ)`. -/
theorem exists_secondPoincareDualEquiv_eq_map (f : SmoothEmbedding I J ∞ M N)
    (hf : IsClosed (range f)) (o : HomologicalOrientation N V 4) (hV : finrank ℝ V = 4)
    {c : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hc : c ∈ range ((TopPair.ofSubset ((range f)ᶜ : Set (TopCat.of N))).singularCohomologyπ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)) :
    ∃ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of M),
      o.secondPoincareDualEquiv hV rfl ((TopCat.of N).uliftIntegralCohomologyEquiv 2 c) =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩)).hom z := by
  obtain ⟨w, hw⟩ := f.exists_poincareDualEquiv_eq_map hf o hV (p := 2) (q := 2) rfl hc
  let g : C(M, N) := ⟨f, f.contMDiff.continuous⟩
  refine ⟨(uliftIntHomologyIso (TopCat.of M) 2).inv.hom w,
    (uliftIntHomologyIso (TopCat.of N) 2).toLinearEquiv.injective ?_⟩
  refine (o.uliftIntHomologyIso_hom_secondPoincareDualEquiv hV rfl _).trans (hw.trans ?_)
  have hnat := ConcreteCategory.congr_hom
    (homologyMap_comp_uliftIntHomologyIso_hom (TopCat.ofHom g) 2)
    ((uliftIntHomologyIso (TopCat.of M) 2).inv.hom w)
  -- `homologyMap_comp_uliftIntHomologyIso_hom` is stated on `SSet.homologyMap`, which is
  -- `singularHomologyFunctor.map` only up to unfolding, so it is composed as a term.
  refine Eq.trans ?_ hnat.symm
  refine congrArg
    (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom g)) (ModuleCat.of ℤ ℤ) 2).hom ?_
  exact ((uliftIntHomologyIso (TopCat.of M) 2).inv_hom_id_apply w).symm

end TauCeti.SmoothEmbedding
