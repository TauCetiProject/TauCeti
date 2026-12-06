/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.ProperEmbedding
public import TauCeti.Geometry.Manifold.Complex.Stein.Biholomorph
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Instances.Nat
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Proper holomorphic embeddings of and into Stein manifolds

Let `f : X → Y` be an injective proper map of complex charted spaces whose differential
`mfderiv I J f x` is injective at every point `x : X`. When `Y` is a Stein manifold with
finite-dimensional model space, `X` inherits the Stein property
(`TauCeti.IsSteinManifold.of_isProperMap_of_injective_mfderiv`):

* holomorphic hulls pull back into holomorphic hulls along `f`
  (`MDifferentiable.mapsTo_mholomorphicHull`), so closedness of hulls and properness of `f` make
  compact hulls compact;
* global holomorphic functions on `Y` separate points of `X` after composition with `f`;
* at each `x : X`, composing a global holomorphic coordinate map `G : Y → F` at `f x` with `f` and
  with a continuous `ℂ`-linear left inverse `F →L[ℂ] E` of the injective differential of `G ∘ f` at
  `x` produces a global holomorphic map `X → E` with injective differential at `x`.

Neither `IsManifold` nor boundarylessness is needed for this inheritance. Together with the
induced analytic manifold structure on closed complex analytic submanifolds
(`TauCeti.IsMAnalyticSubmanifold.exists_isSteinManifold_of_isClosed`), this yields:

* **Steinness of holomorphic graphs** (`MDifferentiable.exists_isSteinManifold_range_graph`) for
  any holomorphic map from a nonempty boundaryless `C¹` Stein manifold `X` into a boundaryless `C¹`
  complex manifold `Y` (closed in `X × Y` when `Y` is Hausdorff);
* **Zero-dimensional Remmert–Narasimhan embedding**
  (`TauCeti.exists_contMDiff_isProperMap_of_subsingleton`): every second-countable complex charted
  space with zero-dimensional model embeds properly and `C^ω`-holomorphically into `Fin 1 → ℂ` with
  everywhere injective differential;
* **No holomorphic immersions from compact positive-dimensional complex manifolds into Stein
  manifolds** (`TauCeti.not_forall_injective_mfderiv_of_compactSpace`,
  `TauCeti.not_forall_injective_mfderiv_onePoint`): on a nonempty compact boundaryless `C¹` complex
  manifold with nontrivial model space (such as the Riemann sphere `OnePoint ℂ`), every global
  holomorphic map into a normed space is locally constant, obstructing everywhere-injective
  differentials into any Stein target even without assuming properness or injectivity of the map.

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
`f : X → Y` be an injective proper map into a Stein manifold `Y` with finite-dimensional model `F`
such that `mfderiv I J f x` is injective at every `x : X`. Then `X` is a Stein manifold. Neither
`IsManifold` nor boundarylessness is needed, and holomorphy of `f` as well as
finite-dimensionality of `E` (when `X` is nonempty) are derived from injectivity of `mfderiv`. -/
theorem IsSteinManifold.of_isProperMap_of_injective_mfderiv [FiniteDimensional ℂ F]
    [IsSteinManifold J Y] {f : X → Y}
    (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) :
    IsSteinManifold I X where
  isCompact_mholomorphicHull {K} hK := by
    have hf : MDifferentiable I J f := fun z ↦ mdifferentiableAt_of_mfderiv_injective (hdf z)
    have hsub : mholomorphicHull I K ⊆ f ⁻¹' mholomorphicHull J (f '' K) :=
      hf.mapsTo_mholomorphicHull K
    exact (hprop.isCompact_preimage
      (IsSteinManifold.isCompact_mholomorphicHull (hK.image hf.continuous)))
      |>.of_isClosed_subset isClosed_mholomorphicHull hsub
  exists_mdifferentiable_apply_ne {x y} hxy := by
    have hf : MDifferentiable I J f := fun z ↦ mdifferentiableAt_of_mfderiv_injective (hdf z)
    obtain ⟨g, hg, hne⟩ :=
      IsSteinManifold.exists_mdifferentiable_apply_ne (I := J) (hinj.ne hxy)
    exact ⟨g ∘ f, hg.comp hf, hne⟩
  exists_mdifferentiable_injective_mfderiv x := by
    have : FiniteDimensional ℂ E := finiteDimensional_of_injective_mfderiv (hdf x)
    have hf : MDifferentiable I J f := fun z ↦ mdifferentiableAt_of_mfderiv_injective (hdf z)
    obtain ⟨G, hG, hG_inj⟩ :=
      IsSteinManifold.exists_mdifferentiable_injective_mfderiv (I := J) (f x)
    have hcomp_inj : Injective (mvfderiv I (G ∘ f) x) :=
      injective_mvfderiv_iff.2 (injective_mfderiv_comp hG_inj (hdf x))
    have hD : ((mvfderiv I (G ∘ f) x).comp
        (tangentSpaceCastModel I x).symm.toContinuousLinearMap).HasLeftInverse :=
      .of_injective_of_finiteDimensional
        (hcomp_inj.comp (tangentSpaceCastModel I x).symm.injective)
    let P : F →L[ℂ] E := hD.leftInverse
    refine ⟨P ∘ G ∘ f, P.mdifferentiable.comp (hG.comp hf), injective_mvfderiv_iff.1 ?_⟩
    intro u v huv
    have hu := P.mvfderiv_comp_apply (g := G ∘ f) (hG.comp hf x) u
    have hv := P.mvfderiv_comp_apply (g := G ∘ f) (hG.comp hf x) v
    have hPu : P (mvfderiv I (G ∘ f) x u) = tangentSpaceCastModel I x u := by
      simpa [P] using hD.leftInverse_leftInverse (tangentSpaceCastModel I x u)
    have hPv : P (mvfderiv I (G ∘ f) x v) = tangentSpaceCastModel I x v := by
      simpa [P] using hD.leftInverse_leftInverse (tangentSpaceCastModel I x v)
    exact (tangentSpaceCastModel I x).injective (by rw [← hPu, ← hu, huv, hv, hPv])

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
boundaryless `C¹` Stein manifold `X` into any boundaryless `C¹` complex manifold `Y` admits an
induced `C^ω` complex manifold structure modelled on `Fin (Module.finrank ℂ E) → ℂ` for which the
inclusion into `X × Y` is a `C^ω` smooth embedding and the graph is a Stein manifold (biholomorphic
to `X`). When `Y` is Hausdorff, the graph is also closed in `X × Y` by `Continuous.isClosed_graph`.
-/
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
  have : IsManifold I ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have : IsManifold J ω Y := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  obtain ⟨C, hM, hemb⟩ := (hg.isMAnalyticSubmanifold_range_graph e_prod).exists_isSmoothEmbedding
  let _ := C
  obtain ⟨Φ, -⟩ := (hg.isSmoothEmbedding_graph ω).exists_diffeomorph_of_range_eq hemb
    Subtype.range_coe.symm
  exact ⟨C, hM, hemb, Φ.isSteinManifold (by simp)⟩

end Inheritance

/-! ### Zero-dimensional Remmert–Narasimhan embedding -/

section ZeroDimensional

/-- **The Remmert–Narasimhan embedding in dimension zero.** Every second-countable complex charted
space `X` with zero-dimensional model space `E` is countable and discrete, and admits an injective
proper `C^n` (in particular `C^ω`) map `f : X → (Fin 1 → ℂ)` whose differential is injective at
every point. Neither Hausdorffness nor `IsManifold` needs to be assumed: `I.discreteTopology X`
supplies both. -/
theorem exists_contMDiff_isProperMap_of_subsingleton
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Subsingleton E]
    [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
    (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] [ChartedSpace H X]
    (n : ℕ∞ω) :
    ∃ f : X → (Fin 1 → ℂ), ContMDiff I 𝓘(ℂ, Fin 1 → ℂ) n f ∧
      Injective f ∧ IsProperMap f ∧ ∀ x, Injective (mfderiv I 𝓘(ℂ, Fin 1 → ℂ) f x) := by
  let : DiscreteTopology X := I.discreteTopology X
  let : Countable X := countable_of_Lindelof_of_discrete
  obtain ⟨e, he⟩ := exists_injective_nat X
  have hec : IsClosedEmbedding e :=
    .of_continuous_injective_isClosedMap continuous_of_discreteTopology he
      fun _ _ ↦ isClosed_discrete _
  have hcast : IsClosedEmbedding ((↑) : ℝ → ℂ) :=
    (RCLike.isUniformEmbedding_ofReal (𝕜 := ℂ)).isClosedEmbedding
  have hpi : IsClosedEmbedding (fun z : ℂ ↦ fun _ : Fin 1 ↦ z) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.toHomeomorph.isClosedEmbedding
  have hf := hpi.comp (hcast.comp (Nat.isClosedEmbedding_coe_real.comp hec))
  refine ⟨_, contMDiff_of_discreteTopology, hf.injective, hf.isProperMap, fun x ↦ ?_⟩
  let : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
  exact injective_of_subsingleton _

end ZeroDimensional

/-! ### Non-existence of holomorphic immersions from compact positive-dimensional manifolds -/

section CompactObstruction

variable {E F H H' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℂ F H'}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [CompactSpace X] [Nonempty X]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsSteinManifold J Y]

/-- **No compact positive-dimensional complex manifold immerses holomorphically into a Stein
manifold.** Let `X` be a nonempty compact boundaryless `C¹` complex manifold modelled on a
nontrivial complex normed space `E`, and let `Y` be a Stein manifold. Then no map `f : X → Y` has
everywhere injective complex differential, even without assuming properness or injectivity of `f`.
In particular, `X` admits no proper holomorphic embedding into any Stein manifold such as
`Fin N → ℂ`. -/
theorem not_forall_injective_mfderiv_of_compactSpace (f : X → Y) :
    ¬ ∀ x, Injective (mfderiv I J f x) := by
  intro hdf
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hf : MDifferentiable I J f := fun x ↦ mdifferentiableAt_of_mfderiv_injective (hdf x)
  obtain ⟨G, hG, hG_inj⟩ :=
    IsSteinManifold.exists_mdifferentiable_injective_mfderiv (I := J) (f x₀)
  have hconst : G ∘ f =ᶠ[𝓝 x₀] fun _ ↦ G (f x₀) :=
    (IsLocallyConstant.iff_eventually_eq _).1 (hG.comp hf).isLocallyConstant x₀
  have hzero : mfderiv I 𝓘(ℂ, F) (G ∘ f) x₀ = 0 :=
    hconst.mfderiv_eq.trans mfderiv_const
  exact mfderiv_ne_zero_of_injective (injective_mfderiv_comp hG_inj (hdf x₀)) hzero

/-- The Riemann sphere `OnePoint ℂ` admits no map with everywhere injective complex differential
into any Stein manifold `Y` (and in particular no proper holomorphic embedding into `Fin N → ℂ`). -/
theorem not_forall_injective_mfderiv_onePoint (f : OnePoint ℂ → Y) :
    ¬ ∀ x, Injective (mfderiv 𝓘(ℂ) J f x) :=
  let : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) :=
    IsManifold.of_ne_zero 1 (m := ω) (by simp) inferInstance
  not_forall_injective_mfderiv_of_compactSpace (I := 𝓘(ℂ)) f

end CompactObstruction

end TauCeti
