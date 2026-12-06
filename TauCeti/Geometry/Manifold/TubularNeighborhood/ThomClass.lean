/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Topology.VectorBundle.Thom.Tube

/-!
# The normal Euler class of an embedding extends to the ambient manifold

Let `f : M → N` be a smooth embedding with closed image between boundaryless manifolds, `N`
Hausdorff and second countable, and let `o` be an orientation of its intrinsic normal bundle
`N_f`, of rank `r + 1`. The tubular neighbourhood theorem
(`TauCeti.SmoothEmbedding.exists_diffeomorph_normalBundle_subset`) gives an open embedding of the
total space of `N_f` into `N` restricting to `f` on the zero section, a tube in the sense of
`TauCeti.Topology.VectorBundle.Thom.Tube`. The tubular extension of the Thom class of `o` is a
class `η ∈ Hʳ⁺¹(N; ℤ)` which vanishes on `N ∖ f(M)` and pulls back along `f` to the Euler class
`e(N_f, o)` (`TauCeti.SmoothEmbedding.exists_singularCohomologyMap_eq_eulerClass`): the
self-intersection formula `f^* f_!(1) = e(N_f, o)` for the embedding.

For a closed oriented surface `C` embedded in a closed oriented four-manifold, `η` is the
Poincaré dual of `f_*[C]` (not proved here), so that the normal Euler number `⟨e(N_f, o), [C]⟩` is
the self-intersection number `f_*[C] · f_*[C]`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6 (the Thom class of the normal bundle of a submanifold and its
  self-intersection).
-/

public section

noncomputable section

open Bundle CategoryTheory Set
open scoped Manifold ContDiff

universe w

namespace TauCeti.SmoothEmbedding

variable {E H G : Type*} {V P M N : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SecondCountableTopology N]

/-- **The self-intersection formula for a smooth embedding.** For a smooth embedding `f : M → N`
with closed image and an orientation `o` of its normal bundle `N_f` of rank `r + 1`, there is a
class `η ∈ Hʳ⁺¹(N; ℤ)` vanishing on `N ∖ f(M)` whose pullback along `f` is the Euler class
`e(N_f, o)`: the tubular extension of the Thom class of `o`. -/
theorem exists_singularCohomologyMap_eq_eulerClass (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (hf : IsClosed (range f)) {r : ℕ} (hP : Module.finrank ℝ P = r + 1) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    haveI := f.normalSpaceVectorBundle hn hdim
    ∀ o : VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin (r + 1)),
      ∃ η : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{w} ℤ)) (r + 1),
        TopCat.singularCohomologyMap (TopPair.ofSubset (X := TopCat.of N) (range f)ᶜ).map (r + 1)
            η = 0 ∧
          TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) (r + 1) η =
            o.eulerClass hP := by
  intro hn o
  let := f.normalSpaceFiberBundle hn hdim
  have := f.normalSpaceVectorBundle hn hdim
  -- The tubular neighbourhood theorem, read as an open embedding of the whole normal bundle.
  obtain ⟨W, -, Ψ, hΨ⟩ := f.exists_diffeomorph_normalBundle_subset (P := P) hdim isOpen_univ
    (subset_univ _)
  let Φ : C(TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn), N) :=
    ⟨fun v ↦ Ψ v, continuous_subtypeVal.comp Ψ.continuous⟩
  have hΦ : Topology.IsOpenEmbedding Φ :=
    W.isOpen.isOpenEmbedding_subtypeVal.comp Ψ.toHomeomorph.isOpenEmbedding
  let f' : C(M, N) := ⟨f, f.contMDiff.continuous⟩
  have hΦf : ∀ x, Φ (zeroSection P _ x) = f' x := hΨ
  refine ⟨tubeExtension _ ℤ _ P _ hΦ hΦf hf (r + 1) (o.thomClass hP), ?_,
    o.singularCohomologyMap_tubeExtension_thomClass hP hΦ hΦf hf⟩
  exact ConcreteCategory.congr_hom (tubeExtension_comp_singularCohomologyMap_map _ ℤ _ P _ hΦ hΦf hf
    (r + 1)) (o.thomClass hP)

end TauCeti.SmoothEmbedding
