/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic

/-!
# The normal Euler class of an embedding extends to the ambient manifold

Let `f : M → N` be a smooth embedding with closed image between boundaryless manifolds, `N`
Hausdorff and second countable, and let `o` be an orientation of its intrinsic normal bundle
`N_f`, of rank `r + 1`. The tubular neighbourhood theorem
(`TauCeti.SmoothEmbedding.exists_diffeomorph_normalBundle_subset`) gives an open embedding of the
total space of `N_f` into `N` restricting to `f` on the zero section, a tube in the sense of
`TauCeti.Topology.VectorBundle.Thom.Tube.Basic`; `TauCeti.SmoothEmbedding.tube` is a chosen one.
The tubular extension of the Thom class of `o` along it is the class
`η ∈ Hʳ⁺¹(N; ℤ)` (`TauCeti.SmoothEmbedding.normalThomExtension`). It vanishes on `N ∖ f(M)`
(`TauCeti.SmoothEmbedding.singularCohomologyMap_map_normalThomExtension`) and pulls back along `f`
to the Euler class `e(N_f, o)`
(`TauCeti.SmoothEmbedding.singularCohomologyMap_normalThomExtension`). Both facts hold for every
tube. For an arbitrary tube the class `η` depends on the tube: precomposing a tube with an
orientation-reversing automorphism of `N_f` changes `η` on the corresponding components. The
chosen tube is compatible with every orientation of `N_f`: it is a diffeomorphism onto its open
image (`TauCeti.SmoothEmbedding.exists_diffeomorph_eq_tube`), and its fibrewise derivative along
the zero section, followed by the projection to `N_f`, is a positive multiple of the identity
(`TauCeti.SmoothEmbedding.exists_pos_normalClass_mfderiv_tube`), so it preserves `o`. No Gysin
map `f_!` of a smooth embedding is constructed here.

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
(`TauCeti.isFundamentalClass_tubeShriek`, `TauCeti.singularCap_tubeExtension_apply`,
`TauCeti.singularKronecker_singularCup_tubeExtension_self`). The class `η` here has coefficients
`ULift ℤ` over `ℤ`, to which those statements are not transferred, and the identification of `x`
with `[C]`, which compares the orientations of `C`, of `N_f` and of the ambient manifold through
the tube, is not proved here; for an embedded pseudoholomorphic curve in a four-manifold it is
made in `TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.Tube`.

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
restricting to `f` on the zero section, which is a diffeomorphism onto its open image and whose
differential along the zero section multiplies the normal classes of vertical vectors by a
positive function. -/
private theorem exists_isOpenEmbedding_normalBundle (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ Φ : C(TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn), N),
      Topology.IsOpenEmbedding Φ ∧ (∀ x, Φ (zeroSection P _ x) = f x) ∧
      ContMDiff (I.prod 𝓘(ℝ, P)) J ∞ Φ ∧
      (∃ (W : TopologicalSpace.Opens N)
        (Ψ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W),
          ∀ p, (Ψ p : N) = Φ p) ∧
      ∃ c : M → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : M) (v : f.isImmersion.NormalSpace x hn),
        f.isImmersion.normalClass x hn
          (mfderiv (I.prod 𝓘(ℝ, P)) J Φ
            (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x)
            ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (0, v))) = c x • v := by
  intro hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  obtain ⟨W, -, Ψ, hΨ, c, hc, hcv⟩ := f.exists_diffeomorph_normalBundle_subset (P := P) hdim
    isOpen_univ (subset_univ _)
  exact ⟨⟨fun v ↦ Ψ v, continuous_subtypeVal.comp Ψ.continuous⟩,
    W.isOpen.isOpenEmbedding_subtypeVal.comp Ψ.toHomeomorph.isOpenEmbedding, hΨ,
    contMDiff_subtypeVal.comp Ψ.contMDiff, ⟨W, Ψ, fun _ ↦ rfl⟩, c, hc, hcv⟩

/-- **The tube of a smooth embedding**: an open embedding of the total space of the normal
bundle `N_f` into `N` restricting to `f` on the zero section, chosen by the tubular neighbourhood
theorem (`TauCeti.SmoothEmbedding.exists_diffeomorph_normalBundle_subset`). It is a tube around
`f` in the sense of `TauCeti.Topology.VectorBundle.Thom.Tube.Basic`, a diffeomorphism onto its
open image (`TauCeti.SmoothEmbedding.exists_diffeomorph_eq_tube`), and its differential along the
zero section preserves every orientation of `N_f`
(`TauCeti.SmoothEmbedding.exists_pos_normalClass_mfderiv_tube`). -/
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
  (Classical.choose_spec (f.exists_isOpenEmbedding_normalBundle hdim)).2.1 x

/-- **The tube of a smooth embedding is a diffeomorphism onto its image**: it is the composite of
a diffeomorphism of the total space of the normal bundle onto an open subset `W` of `N` with the
inclusion of `W`. -/
theorem exists_diffeomorph_eq_tube (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    ∃ (W : TopologicalSpace.Opens N)
      (Ψ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W),
        ∀ p, (Ψ p : N) = f.tube hdim p :=
  (Classical.choose_spec (f.exists_isOpenEmbedding_normalBundle hdim)).2.2.2.1

/-- The tube of a smooth embedding is smooth. -/
theorem contMDiff_tube (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    ContMDiff (I.prod 𝓘(ℝ, P)) J ∞ (f.tube hdim) :=
  (Classical.choose_spec (f.exists_isOpenEmbedding_normalBundle hdim)).2.2.1

/-- **The differential of the tube along the zero section preserves orientations of the normal
bundle.** At the zero vector over `x`, the differential of the tube of a smooth embedding `f`
sends a vertical vector `v ∈ N_f(x)` to a tangent vector of `N` at `f x` whose normal class is
`c x • v`, for a positive function `c`. So, read through the projection `T_{f x} N → N_f(x)`, the
fibre derivative of the tube is a positive multiple of the identity. -/
theorem exists_pos_normalClass_mfderiv_tube (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ c : M → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : M) (v : f.isImmersion.NormalSpace x hn),
      f.isImmersion.normalClass x hn
        (mfderiv (I.prod 𝓘(ℝ, P)) J (f.tube hdim)
          (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x)
          ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (0, v))) = c x • v :=
  (Classical.choose_spec (f.exists_isOpenEmbedding_normalBundle hdim)).2.2.2.2

/-- **The differential of the tube along the core.** At the zero vector over `x`, the differential
of the tube of a smooth embedding `f` sends the image of a tangent vector `u` of `M` under the
differential of the zero section to the image of `u` under the differential of `f`: the tube is
`f` along the zero section. -/
theorem mfderiv_tube_mfderiv_zeroSection (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) (x : M)
    (u : TangentSpace I x) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    mfderiv (I.prod 𝓘(ℝ, P)) J (f.tube hdim)
        (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x)
        (mfderiv I (I.prod 𝓘(ℝ, P)) (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn)) x
          u) =
      mfderiv I J f x u := by
  intro hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have h := (((f.contMDiff_tube hdim) _).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    (mdifferentiableAt_zeroSection ℝ (fun x ↦ f.isImmersion.NormalSpace x hn)).hasMFDerivAt
  rw [(h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (f.tube_zeroSection hdim y).symm)).mfderiv, ContinuousLinearMap.comp_apply]
  -- `tangentSpaceCast` identifies the tangent spaces at `f x` and at the image of `0_x` under the
  -- tube, both the model space `V`, by the identity map.
  rfl

/-- **The normal Thom extension of an oriented embedding**: for a smooth embedding `f : M → N` with
closed image and an orientation `o` of its normal bundle `N_f` of rank `r + 1`, the class
`η ∈ Hʳ⁺¹(N; ℤ)` obtained as the tubular extension (`TauCeti.tubeExtension`) of the Thom class of
`o` along the tube `TauCeti.SmoothEmbedding.tube`, whose fibrewise derivative along the zero
section preserves `o` (`TauCeti.SmoothEmbedding.exists_pos_normalClass_mfderiv_tube`). It is not
claimed to be `f_!(1)` or a Poincaré dual. -/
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
