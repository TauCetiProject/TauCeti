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
`TauCeti.Topology.VectorBundle.Thom.Tube`; `TauCeti.SmoothEmbedding.tube` is a chosen one.
The tubular extension of the Thom class of `o` along it is the class
`η ∈ Hʳ⁺¹(N; ℤ)` (`TauCeti.SmoothEmbedding.normalThomExtension`). It vanishes on `N ∖ f(M)`
(`TauCeti.SmoothEmbedding.singularCohomologyMap_map_normalThomExtension`) and pulls back along `f`
to the Euler class `e(N_f, o)`
(`TauCeti.SmoothEmbedding.singularCohomologyMap_normalThomExtension`). Both facts hold for every
tube. The class `η` itself depends on the chosen tube: the tube is not required to be compatible
with `o`, that is, its fibrewise derivative along the zero section, followed by the projection to
`N_f`, need not preserve `o`. Precomposing a tube with an orientation-reversing automorphism of
`N_f` changes `η` on the corresponding components. So `η` is a tube-dependent extension of the
Euler class, and no Gysin map `f_!` of a smooth embedding is constructed here.

For a closed oriented surface `C` embedded in a closed oriented four-manifold, the tubular
extension along a tube compatible with `o` and with the orientations of `C` and of the ambient
manifold is expected to be the Poincaré dual of `f_*[C]`. That would make the normal Euler number
`⟨e(N_f, o), [C]⟩` the self-intersection number `f_*[C] · f_*[C]`. For an arbitrary tube, with
coefficients in a commutative ring `K` as in `TauCeti.homologyThomMap`, when the ambient manifold
has a fundamental class `[N]`, the core is connected and Hausdorff with a fundamental class, and
the rank of the bundle plus the dimension of the core is the dimension of the ambient manifold, the
tubular extension of a Thom class is Poincaré dual to the image of the fundamental class
`x = i^![N]` of the core, the image of `[N]` under the shriek map of the tube; when moreover the
rank equals the dimension of the core, its cup square on `[N]` is the Euler number on `x`
(`TauCeti.isFundamentalClass_tubeShriek`,
`TauCeti.exists_isFundamentalClass_singularCap_tubeExtension_eq`,
`TauCeti.singularKronecker_singularCup_tubeExtension_self`). The class `η` here has coefficients
`ULift ℤ` over `ℤ`, to which those statements are not transferred, and neither the compatibility
of the chosen tube nor the identification of `x` with `[C]` is proved here.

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

/-- The tubular neighbourhood theorem, read as an open embedding of the whole normal bundle
restricting to `f` on the zero section. -/
private theorem exists_isOpenEmbedding_normalBundle (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    ∃ Φ : C(TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn), N),
      Topology.IsOpenEmbedding Φ ∧ ∀ x, Φ (zeroSection P _ x) = f x := by
  intro hn
  let := f.normalSpaceFiberBundle hn hdim
  obtain ⟨W, -, Ψ, hΨ⟩ := f.exists_diffeomorph_normalBundle_subset (P := P) hdim isOpen_univ
    (subset_univ _)
  exact ⟨⟨fun v ↦ Ψ v, continuous_subtypeVal.comp Ψ.continuous⟩,
    W.isOpen.isOpenEmbedding_subtypeVal.comp Ψ.toHomeomorph.isOpenEmbedding, hΨ⟩

/-- **The tube of a smooth embedding**: an open embedding of the total space of the normal
bundle `N_f` into `N` restricting to `f` on the zero section, chosen by the tubular neighbourhood
theorem (`TauCeti.SmoothEmbedding.exists_diffeomorph_normalBundle_subset`). It is a tube around
`f` in the sense of `TauCeti.Topology.VectorBundle.Thom.Tube`. -/
def tube (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    C(TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn), N) :=
  Classical.choose (f.exists_isOpenEmbedding_normalBundle hdim)

/-- The tube of a smooth embedding is an open embedding. -/
theorem isOpenEmbedding_tube (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    Topology.IsOpenEmbedding (f.tube hdim) :=
  (Classical.choose_spec (f.exists_isOpenEmbedding_normalBundle hdim)).1

/-- The tube of a smooth embedding `f` restricts to `f` on the zero section. -/
@[simp]
theorem tube_zeroSection (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) (x : M) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    f.tube hdim (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) = f x :=
  (Classical.choose_spec (f.exists_isOpenEmbedding_normalBundle hdim)).2 x

/-- **The normal Thom extension of an oriented embedding**: for a smooth embedding `f : M → N` with
closed image and an orientation `o` of its normal bundle `N_f` of rank `r + 1`, the class
`η ∈ Hʳ⁺¹(N; ℤ)` obtained as the tubular extension (`TauCeti.tubeExtension`) of the Thom class of
`o` along the tube `TauCeti.SmoothEmbedding.tube`. It depends on the chosen tube, which is not
required to be compatible with `o`, so it is not claimed to be `f_!(1)` or a Poincaré dual. -/
def normalThomExtension (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (hf : IsClosed (range f)) {r : ℕ} (hP : Module.finrank ℝ P = r + 1) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    haveI := f.normalSpaceVectorBundle hn hdim
    VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin (r + 1)) →
      (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{w} ℤ)) (r + 1) := by
  intro hn
  let := f.normalSpaceFiberBundle hn hdim
  have := f.normalSpaceVectorBundle hn hdim
  exact fun o ↦ tubeExtension _ ℤ _ P _ (f.isOpenEmbedding_tube hdim)
    (f := ⟨f, f.contMDiff.continuous⟩) (f.tube_zeroSection hdim) hf (r + 1) (o.thomClass hP)

/-- The normal Thom extension of `o` is the tubular extension of the Thom class of `o` along the
tube `TauCeti.SmoothEmbedding.tube`; this connects it to the rest of the tube API. -/
theorem normalThomExtension_def (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (hf : IsClosed (range f)) {r : ℕ} (hP : Module.finrank ℝ P = r + 1) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    haveI := f.normalSpaceVectorBundle hn hdim
    ∀ o : VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin (r + 1)),
      f.normalThomExtension hdim hf hP o =
        tubeExtension _ ℤ _ P _ (f.isOpenEmbedding_tube hdim) (f := ⟨f, f.contMDiff.continuous⟩)
          (f.tube_zeroSection hdim) hf (r + 1) (o.thomClass hP) :=
  fun _ ↦ rfl

/-- **The normal Thom extension vanishes off the image**: restricted to `N ∖ f(M)`, the normal
Thom extension of an orientation of `N_f` is zero. -/
@[simp]
theorem singularCohomologyMap_map_normalThomExtension (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (hf : IsClosed (range f)) {r : ℕ} (hP : Module.finrank ℝ P = r + 1) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    haveI := f.normalSpaceVectorBundle hn hdim
    ∀ o : VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin (r + 1)),
      TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨((↑) : ((range f)ᶜ : Set N) → N), continuous_subtypeVal⟩) (r + 1)
          (f.normalThomExtension hdim hf hP o) = 0 := by
  intro hn o
  let := f.normalSpaceFiberBundle hn hdim
  have := f.normalSpaceVectorBundle hn hdim
  exact singularCohomologyMap_map_tubeExtension _ ℤ _ P _ (f.isOpenEmbedding_tube hdim)
    (f := ⟨f, f.contMDiff.continuous⟩) (f.tube_zeroSection hdim) hf (o.thomClass hP)

/-- **The self-intersection formula for a smooth embedding**, `f^* η = e(N_f, o)`: the normal Thom
extension of an orientation `o` of the normal bundle `N_f` pulls back along `f` to the Euler class
of `o`. -/
@[simp]
theorem singularCohomologyMap_normalThomExtension (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (hf : IsClosed (range f)) {r : ℕ} (hP : Module.finrank ℝ P = r + 1) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    haveI := f.normalSpaceVectorBundle hn hdim
    ∀ o : VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin (r + 1)),
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) (r + 1)
        (f.normalThomExtension hdim hf hP o) = o.eulerClass hP := by
  intro hn o
  let := f.normalSpaceFiberBundle hn hdim
  have := f.normalSpaceVectorBundle hn hdim
  exact o.singularCohomologyMap_tubeExtension_thomClass hP (f.isOpenEmbedding_tube hdim)
    (f := ⟨f, f.contMDiff.continuous⟩) (f.tube_zeroSection hdim) hf

end TauCeti.SmoothEmbedding
