/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.ProperEmbedding
public import TauCeti.Geometry.Manifold.Complex.Stein.Biholomorph
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Proper holomorphic embeddings of and into Stein manifolds

Let `f : X → Y` be an injective proper map of complex charted spaces whose differential
`mfderiv I J f x` is injective at every point `x : X`. When `Y` is a Stein manifold and the
source model is finite-dimensional, `X` inherits the Stein property
(`TauCeti.IsSteinManifold.of_isProperMap_of_injective_mfderiv`):

* the source hull lies in the preimage of the ambient hull of the image
  (`MDifferentiable.mapsTo_mholomorphicHull`); for a compact original set this preimage is compact
  by properness, and the source hull is a closed subset of it;
* global holomorphic functions on `Y` separate points of `X` after composition with `f`;
* at each `x : X`, composing a global holomorphic coordinate map `G : Y → F` at `f x` with `f` and
  with a continuous `ℂ`-linear left inverse `F →L[ℂ] E` of the injective differential of `G ∘ f` at
  `x` produces a global holomorphic map `X → E` with injective differential at `x`.

Neither `IsManifold` nor boundarylessness is needed for this inheritance. Together with the
induced analytic manifold structure on closed complex analytic submanifolds
(`TauCeti.IsMAnalyticSubmanifold.exists_isSteinManifold_of_isClosed`), this yields **Steinness of
holomorphic graphs** (`MDifferentiable.exists_isSteinManifold_range_graph`) for any holomorphic map
from a nonempty boundaryless `C¹` Stein manifold `X` into a boundaryless `C¹` complex manifold `Y`,
both with finite-dimensional models (the graph is closed in `X × Y` when `Y` is Hausdorff).

## References

* R. Narasimhan, *Imbedding of holomorphically complete complex spaces*, American Journal of
  Mathematics **82** (1960), 917–934.
* R. Remmert, *Sur les espaces analytiques holomorphiquement séparables et holomorphiquement
  convexes*, Comptes Rendus de l'Académie des Sciences **243** (1956), 118–121.
* H. Grauert and R. Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften **236**, Springer, 1979, Chapter IV.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland,
  1990, §5.1 and §5.3.
-/

public noncomputable section

open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Inheritance of the Stein property -/

section Inheritance

variable {E F H H' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  [TopologicalSpace H'] {J : ModelWithCorners ℂ F H'}
  [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Y] [ChartedSpace H' Y]

/-- **Proper injective holomorphic immersions into Stein manifolds have Stein source.** Let
`f : X → Y` be an injective proper map into a Stein manifold `Y` from a source with
finite-dimensional model `E`
such that `mfderiv I J f x` is injective at every `x : X`. Then `X` is a Stein manifold. Neither
`IsManifold` nor boundarylessness is needed, and holomorphy of `f` is derived from injectivity
of `mfderiv`. -/
theorem IsSteinManifold.of_isProperMap_of_injective_mfderiv [FiniteDimensional ℂ E]
    [IsSteinManifold J Y] {f : X → Y}
    (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) :
    IsSteinManifold I X := by
  have hf : MDifferentiable I J f := fun x ↦ mdifferentiableAt_of_mfderiv_injective (hdf x)
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    have hsub : mholomorphicHull I K ⊆ f ⁻¹' mholomorphicHull J (f '' K) :=
      hf.mapsTo_mholomorphicHull K
    exact (hprop.isCompact_preimage
      (IsSteinManifold.isCompact_mholomorphicHull (hK.image hf.continuous)))
      |>.of_isClosed_subset isClosed_mholomorphicHull hsub
  · intro x y hxy
    obtain ⟨g, hg, hne⟩ :=
      IsSteinManifold.exists_mdifferentiable_apply_ne (I := J) (hinj.ne hxy)
    exact ⟨g ∘ f, hg.comp hf, hne⟩
  · intro x
    obtain ⟨G, hG, hG_inj⟩ :=
      IsSteinManifold.exists_mdifferentiable_injective_mfderiv (I := J) (f x)
    have hcomp_inj : Injective (mvfderiv I (G ∘ f) x) :=
      injective_mvfderiv_iff.2 (injective_mfderiv_comp hG_inj (hdf x))
    obtain ⟨P, hP⟩ :=
      ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain
        (f := mvfderiv I (G ∘ f) x ∘L (tangentSpaceCastModel I x).symm.toContinuousLinearMap)
        (hcomp_inj.comp (tangentSpaceCastModel I x).symm.injective)
    refine ⟨P ∘ G ∘ f, P.mdifferentiable.comp (hG.comp hf), injective_mvfderiv_iff.1 ?_⟩
    have hderiv (u) : mvfderiv I (P ∘ G ∘ f) x u = tangentSpaceCastModel I x u := by
      rw [P.mvfderiv_comp_apply (hG.comp hf x)]
      simpa using hP (tangentSpaceCastModel I x u)
    intro u v huv
    exact (tangentSpaceCastModel I x).injective (by rw [← hderiv u, ← hderiv v, huv])

/-- Every closed `d`-dimensional complex analytic submanifold `s` of a boundaryless `C¹` Stein
manifold `Y` admits an induced `C^ω` complex manifold structure modelled on `Fin d → ℂ` for which
the inclusion `Subtype.val : s → Y` is a `C^ω` smooth embedding and `s` is a Stein manifold. -/
theorem IsMAnalyticSubmanifold.exists_isSteinManifold_of_isClosed [J.Boundaryless]
    [IsManifold J 1 Y] [IsSteinManifold J Y] {N d : ℕ} {e_F : F ≃L[ℂ] Fin N → ℂ} {s : Set Y}
    (hs : IsMAnalyticSubmanifold J e_F d s) (hcl : IsClosed s) :
    ∃ C : ChartedSpace (Fin d → ℂ) s, letI := C
      IsManifold 𝓘(ℂ, Fin d → ℂ) ω s ∧
        IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) J ω (Subtype.val : s → Y) ∧
        IsSteinManifold 𝓘(ℂ, Fin d → ℂ) s := by
  have : FiniteDimensional ℂ F := e_F.symm.toLinearEquiv.finiteDimensional
  have : IsManifold J ω Y := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  obtain ⟨C, hM, hemb⟩ := hs.exists_isSmoothEmbedding
  let _ := C
  refine ⟨C, hM, hemb, IsSteinManifold.of_isProperMap_of_injective_mfderiv
    Subtype.val_injective hcl.isProperMap_subtypeVal (hemb.isImmersion.mfderiv_injective (by simp))⟩

/-- The graph `Set.range (fun x ↦ (x, g x))` of a holomorphic map `g : X → Y` from a nonempty
boundaryless `C¹` Stein manifold `X` into a boundaryless `C¹` complex manifold `Y`, both with
finite-dimensional models (as witnessed by the coordinates `e_prod` on `E × F`), admits an induced
`C^ω` complex manifold structure modelled on `Fin (Module.finrank ℂ E) → ℂ` for which the
inclusion into `X × Y` is a `C^ω` smooth embedding and the graph is a Stein manifold. When `Y` is
Hausdorff, the graph is also closed in `X × Y` by `Continuous.isClosed_graph`. -/
theorem _root_.MDifferentiable.exists_isSteinManifold_range_graph [Nonempty X]
    [I.Boundaryless] [J.Boundaryless] [IsManifold I 1 X] [IsManifold J 1 Y]
    [IsSteinManifold I X]
    {N : ℕ} (e_prod : (E × F) ≃L[ℂ] Fin N → ℂ) {g : X → Y} (hg : MDifferentiable I J g) :
    ∃ C : ChartedSpace (Fin (Module.finrank ℂ E) → ℂ) (Set.range fun x ↦ (x, g x)),
      letI := C
      IsManifold 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) ω (Set.range fun x ↦ (x, g x)) ∧
        IsSmoothEmbedding 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) (I.prod J) ω
          (Subtype.val : (Set.range fun x ↦ (x, g x)) → X × Y) ∧
        IsSteinManifold 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) (Set.range fun x ↦ (x, g x)) := by
  have : FiniteDimensional ℂ (E × F) := e_prod.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ E :=
    Module.Finite.of_surjective (LinearMap.fst ℂ E F) LinearMap.fst_surjective
  have : FiniteDimensional ℂ F :=
    Module.Finite.of_surjective (LinearMap.snd ℂ E F) LinearMap.snd_surjective
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have : IsManifold I ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have : IsManifold J ω Y := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  obtain ⟨C, hM, hemb⟩ := (hg.isMAnalyticSubmanifold_range_graph e_prod).exists_isSmoothEmbedding
  let _ := C
  obtain ⟨Φ, -⟩ := (hg.isSmoothEmbedding_graph ω).exists_diffeomorph_of_range_eq hemb
    Subtype.range_coe.symm
  exact ⟨C, hM, hemb, Φ.isSteinManifold (by simp)⟩

end Inheritance

end TauCeti
