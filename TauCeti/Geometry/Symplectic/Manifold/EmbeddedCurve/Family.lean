/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
public import TauCeti.Geometry.Symplectic.Manifold.ExceptionalImage
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Geometry.Manifold.LocallyEquiconnected
import TauCeti.Geometry.Manifold.SmoothEmbedding.Nearby
import TauCeti.Geometry.Symplectic.JHolomorphic.UniformConvergence
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Orientation
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Total
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Family
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.NegativeCurve
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Regularity
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Topology.Homotopy.LocallyEquiconnected.Nearby

/-!
# Embedded pseudoholomorphic spheres persist in families of almost complex structures

Let `J_t` be a smooth path of almost complex structures on a closed four-manifold `X`. This file
proves that embedded `J_t`-holomorphic spheres of square at least `-1` persist in their homology
classes when `t` varies a little.

* An embedded `J_{t₀}`-holomorphic sphere `C` with `C · C ≥ -1` is regular, with no genericity
  assumption on `J_{t₀}`
  (`SmoothEmbedding.linearizedCauchyRiemannSmoothL_surjective_of_neg_one_le_intersectionForm`).
  So for `t` near `t₀` there are `J_t`-holomorphic spheres which are close to it in `C¹`
  (`TauCeti.exists_tendsto_isPseudoholomorphic_freezeSmooth`).
* A map close in `C¹` to an embedding of a compact manifold is an embedding, and close maps are
  homotopic. So these spheres are embedded and have the class of `C`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.eventually_exists_homologyClass_eq`).
* For pseudoholomorphic maps uniform convergence implies convergence in `C¹`. So for `t` near `t₀`
  every `J_t`-holomorphic map which is uniformly close to an embedded one is an embedding
  (`TauCeti.eventually_isSmoothEmbedding_of_isPseudoholomorphic_freezeSmooth`).
* The orientation of `X` by `J_t`, and with it the intersection form, does not depend on `t`. So for
  a class `A` with `A · A ≥ -1` the times at which `A` is the class of an embedded sphere form an
  open set (`TauCeti.isOpen_setOf_exists_genus_eq_zero_homologyClass_eq`).
* An embedded curve of negative square is the only curve in its class. So an exceptional sphere
  continues to a unique exceptional sphere for nearby times
  (`TauCeti.eventually_exists_mem_exceptionalImages_embeddedCurveClass_eq_iff`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Sections 3.1 and 3.3.
* H. Hofer, V. Lizan and J.-C. Sikorav, *On genericity for holomorphic curves in four-dimensional
  almost-complex manifolds*, J. Geom. Anal. 7 (1997), 149–159.
-/

public section

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure ContMDiffAlmostComplexStructureFamily
open EmbeddedPseudoholomorphicCurve

section Regular

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [ConnectedSpace S]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
  (J : ContMDiffAlmostComplexStructureFamily I X 𝓘(ℝ, W) W ⊤) {τ₀ : W}
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X)
  (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth τ₀) f)

/-- `f^*(TX, J_{τ₀})` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealEmbeddedCurveFamily :
    VectorBundle ℝ G ((J.freezeSmooth τ₀).pullbackComplexStructure f.toContMDiffMap).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

/-- **Regular embedded curves of genus zero persist.** Let `J_τ` be a smooth family of almost
complex structures on a closed manifold `X` parametrized by `τ` in a finite-dimensional complex
vector space `W`, and let `f : S → X` be an embedded `J_{τ₀}`-holomorphic curve of genus zero,
stated as `0 < χ(S)`, with linearized operator onto. Then for every `τ` near `τ₀` there is an
embedded `J_τ`-holomorphic curve `S → X` homotopic to `f`. -/
theorem SmoothEmbedding.eventually_exists_isPseudoholomorphic_freezeSmooth (hχ : 0 < eulerChar S)
    (hsurj : Surjective (linearizedCauchyRiemannSmoothL G (f := f.toContMDiffMap) hf)) :
    ∀ᶠ τ in 𝓝 τ₀, ∃ f' : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X,
      IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth τ) f' ∧
        f.toContinuousMap.Homotopic f'.toContinuousMap := by
  have := Manifold.locallyEquiconnectedSpace I X
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := .restrictScalars ℝ ‹IsManifold 𝓘(ℂ) ∞ S›
  obtain ⟨V, hV, hVt, hVd⟩ := exists_tendsto_isPseudoholomorphic_freezeSmooth G J hχ
    (v := f.toContMDiffMap) hf hsurj
  have hemb := eventually_isSmoothEmbedding (n := ∞) (by simp) f.isSmoothEmbedding_toFun
    (.of_forall fun τ ↦ (V τ).contMDiff) hVt hVd
  have hhom := eventually_homotopic_of_tendsto (u₀ := f.toContinuousMap)
    (u := fun τ ↦ ⟨V τ, (V τ).contMDiff.continuous⟩) hVt
  filter_upwards [hV, hemb, hhom] with τ hτ hτe hτh
  exact ⟨⟨V τ, hτe⟩, hτ, hτh⟩

omit [T2Space X] [CompactSpace X] [T2Space S] [ConnectedSpace S] in
/-- **Embedded curves are open in the compact-open topology, in families.** Let `J_τ` be a smooth
family of almost complex structures on `X` parametrized by `τ` in a finite-dimensional complex
vector space `W`, and let `u₀` be a smooth embedding of a compact Riemann surface in `X`. Then for
`τ` near `τ₀` every `C¹` `J_τ`-holomorphic map which is uniformly close to `u₀` is an embedding:
for pseudoholomorphic maps, uniform convergence implies convergence in `C¹`. -/
theorem eventually_isSmoothEmbedding_of_isPseudoholomorphic_freezeSmooth
    [TopologicalSpace.MetrizableSpace X] {u₀ : C(S, X)}
    (hu₀ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ u₀) :
    ∀ᶠ p : W × C(S, X) in 𝓝 (τ₀, u₀), ContMDiff 𝓘(ℝ, ℂ) I 1 p.2 →
      IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth p.1) p.2 →
        Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ p.2 := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := .restrictScalars ℝ ‹IsManifold 𝓘(ℂ) ∞ S›
  set A : Set (W × C(S, X)) := {p | ContMDiff 𝓘(ℝ, ℂ) I ∞ p.2 ∧
    IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth p.1) p.2}
  -- A `J_τ`-holomorphic map `u` is the curve `x ↦ (τ, u x)` for the total structure on `W × X`.
  let Γ : W × C(S, X) → C(S, W × X) := fun p ↦ (ContinuousMap.const S p.1).prodMk p.2
  have hΓ : Continuous Γ := ContinuousMap.continuous_prodMk_const
  have hΓA : Tendsto Γ (𝓝[A] (τ₀, u₀)) (𝓝[{v | ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, W).prod I) ∞ v ∧
      IsPseudoholomorphic (ofComplexManifold ℂ S) (J.totalStructure (ofComplexManifold W W)) v}]
        (Γ (τ₀, u₀))) :=
    tendsto_nhdsWithin_iff.2 ⟨hΓ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun p hp ↦ ⟨contMDiff_const.prodMk hp.1,
        (J.isPseudoholomorphic_prodMk_totalStructure_iff _ p.1).2 hp.2⟩⟩
  have hsnd (p : W × C(S, X)) (x : S) (z : ℂ) :
      fderiv ℝ (extChartAt I (u₀ x) ∘ p.2 ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z =
        ContinuousLinearMap.snd ℝ W E ∘L fderiv ℝ (extChartAt (𝓘(ℝ, W).prod I) (τ₀, u₀ x) ∘
          Γ p ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z := by
    have he : extChartAt (𝓘(ℝ, W).prod I) (τ₀, u₀ x) ∘ Γ p ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm =
        fun z ↦ (p.1, (extChartAt I (u₀ x) ∘ p.2 ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z) := by
      funext z
      simp [Γ]
    rw [he]
    by_cases hd : DifferentiableAt ℝ
      (extChartAt I (u₀ x) ∘ p.2 ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z
    · rw [(differentiableAt_const _).fderiv_prodMk hd, ContinuousLinearMap.snd_comp_prod]
    · rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt
        fun h ↦ hd h.snd, ContinuousLinearMap.comp_zero]
  suffices ∀ᶠ p in 𝓝[A] (τ₀, u₀), Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ p.2 from
    (eventually_nhdsWithin_iff.1 this).mono fun p hp h₁ h₂ ↦ hp ⟨h₂.contMDiff h₁, h₂⟩
  refine eventually_isSmoothEmbedding (u := fun p : W × C(S, X) ↦ p.2) (by simp) hu₀
    (eventually_mem_nhdsWithin.mono fun p hp ↦ hp.1) (fun x ↦ ?_)
    fun x ↦ ⟨x, mem_chart_source ℂ x, ?_⟩
  · exact (ContinuousEval.continuous_eval.tendsto (u₀, x)).comp
      ((((continuous_snd.tendsto (τ₀, u₀)).mono_left nhdsWithin_le_nhds).comp
        tendsto_fst).prodMk_nhds tendsto_snd)
  · have h := (tendsto_fderiv_extChartAt_comp_of_isPseudoholomorphic
      (J.totalStructure (ofComplexManifold W W)) (Γ (τ₀, u₀)) (y := (τ₀, u₀ x))
      (mem_extChartAt_target (I := 𝓘(ℝ, ℂ)) x) (by
        rw [extChartAt_to_inv]
        exact mem_extChartAt_source (I := 𝓘(ℝ, W).prod I) (τ₀, u₀ x))).comp
      (hΓA.prodMap (tendsto_id (α := ℂ)))
    have h₀ := hsnd (τ₀, u₀) x (extChartAt 𝓘(ℝ, ℂ) x x)
    dsimp only at h₀
    simp only [hsnd, h₀]
    exact ((ContinuousLinearMap.compL ℝ ℂ (W × E) E
      (ContinuousLinearMap.snd ℝ W E)).continuous.tendsto _).comp h

end Regular

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X]

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "B[" J ", " hE "]" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- **Embedded pseudoholomorphic spheres of square at least `-1` persist.** Let `J_τ` be a smooth
family of almost complex structures on a closed four-manifold `X` parametrized by `τ` in a
finite-dimensional complex vector space `W`, and let `C` be an embedded `J_{τ₀}`-holomorphic sphere
with `C · C ≥ -1`. Then for every `τ` near `τ₀` there is an embedded `J_τ`-holomorphic sphere in the
class of `C`. -/
theorem EmbeddedPseudoholomorphicCurve.eventually_exists_homologyClass_eq
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
    (J : ContMDiffAlmostComplexStructureFamily I X 𝓘(ℝ, W) W ⊤) {τ₀ : W}
    (C : EmbeddedPseudoholomorphicCurve (J.freezeSmooth τ₀)) (hE : finrank ℝ E = 4)
    (hg : RiemannSurface.genus C.carrier = 0)
    (hC : -1 ≤ B[J.freezeSmooth τ₀, hE] C.homologyClass C.homologyClass) :
    ∀ᶠ τ in 𝓝 τ₀, ∃ D : EmbeddedPseudoholomorphicCurve (J.freezeSmooth τ),
      Nonempty (D.carrier ≃ₜ C.carrier) ∧ D.homologyClass = C.homologyClass := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (ℂ × ℂ)) := ⟨by simp [hE]⟩
  have hs := C.toSmoothEmbedding
    |>.linearizedCauchyRiemannSmoothL_surjective_of_neg_one_le_intersectionForm (ℂ × ℂ)
      C.isPseudoholomorphic_toSmoothEmbedding hE hg
      (by rwa [ofSmoothEmbedding_toSmoothEmbedding])
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  have hχ : 0 < eulerChar C.carrier := by
    simp [RiemannSurface.eulerChar_eq_two_of_genus_eq_zero hg]
  refine (C.toSmoothEmbedding.eventually_exists_isPseudoholomorphic_freezeSmooth (ℂ × ℂ) J
    C.isPseudoholomorphic_toSmoothEmbedding hχ hs).mono fun τ ⟨f', hf', h⟩ ↦
      ⟨ofSmoothEmbedding f' hf', ⟨Homeomorph.refl _⟩, ?_⟩
  have h₀ : C.toSmoothEmbedding.toContinuousMap = C.toContinuousMap :=
    DFunLike.coe_injective (C.coe_toContinuousMap.trans C.coe_toSmoothEmbedding.symm).symm
  have h₁ : f'.toContinuousMap = (ofSmoothEmbedding f' hf').toContinuousMap :=
    DFunLike.coe_injective (coe_toContinuousMap (ofSmoothEmbedding f' hf')).symm
  rw [homologyClass_def, homologyClass_def, ← h₀, ← h₁]
  exact ((complexHomologicalOrientation C.carrier).mapFundamentalClass_eq_of_homotopic
    Complex.finrank_real_complex h).symm

/-! ### Paths of almost complex structures -/

section Path

variable (J : ContMDiffAlmostComplexStructureFamily I X 𝓘(ℝ) ℝ ⊤) (hE : finrank ℝ E = 4)

/-- Along a path of almost complex structures, an embedded sphere of square at least `-1`, for the
orientation of `X` by one member of the path, persists in its class for nearby times. -/
private theorem eventually_exists_homologyClass_eq_of_path (s : ℝ) {t₀ : ℝ}
    (C : EmbeddedPseudoholomorphicCurve (J.freezeSmooth t₀))
    (hg : RiemannSurface.genus C.carrier = 0)
    (hC : -1 ≤ B[J.freezeSmooth s, hE] C.homologyClass C.homologyClass) :
    ∀ᶠ t in 𝓝 t₀, ∃ D : EmbeddedPseudoholomorphicCurve (J.freezeSmooth t),
      Nonempty (D.carrier ≃ₜ C.carrier) ∧ D.homologyClass = C.homologyClass := by
  -- Extend the path to a family over `ℂ` which is constant in the imaginary direction.
  let ρ : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ), ℝ⟯ := ⟨Complex.re, Complex.reCLM.contDiff.contMDiff⟩
  have hρt (t : ℝ) : ρ (t : ℂ) = t := Complex.ofReal_re t
  have hρ (t : ℝ) : (J.comp ρ).freezeSmooth (t : ℂ) = J.freezeSmooth t :=
    SmoothAlmostComplexStructure.toEndomorphism_injective <| by
      rw [freezeSmooth_toEndomorphism, J.freeze_comp, freezeSmooth_toEndomorphism, hρt]
  rw [J.orientation_freezeSmooth_eq hE s t₀] at hC
  -- The type of `C` depends on its almost complex structure, so `hρ` cannot be rewritten in it:
  -- the statement is proved for every structure `K` equal to `J_{t₀}`.
  have key (K : SmoothAlmostComplexStructure I X)
      (hKρ : (J.comp ρ).freezeSmooth (t₀ : ℂ) = K) (C : EmbeddedPseudoholomorphicCurve K)
      (hg : RiemannSurface.genus C.carrier = 0)
      (hC : -1 ≤ B[K, hE] C.homologyClass C.homologyClass) :
      ∀ᶠ t in 𝓝 t₀, ∃ D : EmbeddedPseudoholomorphicCurve (J.freezeSmooth t),
        Nonempty (D.carrier ≃ₜ C.carrier) ∧ D.homologyClass = C.homologyClass := by
    subst hKρ
    refine (Complex.continuous_ofReal.tendsto t₀).eventually
      (C.eventually_exists_homologyClass_eq (J.comp ρ) hE hg hC) |>.mono fun t ht ↦ ?_
    rwa [hρ] at ht
  exact key _ (hρ t₀) C hg hC

/-- **The classes of embedded spheres are open in paths of almost complex structures.** Let `J_t` be
a smooth path of almost complex structures on a closed four-manifold `X`, and let `A ∈ H₂(X; ℤ)` be
a class with `A · A ≥ -1` for the orientation of `X` by some, hence every, `J_s`. Then the times `t`
at which `A` is the class of an embedded `J_t`-holomorphic sphere form an open set. -/
theorem isOpen_setOf_exists_genus_eq_zero_homologyClass_eq (s : ℝ) {A : secondHomology X}
    (hA : -1 ≤ B[J.freezeSmooth s, hE] A A) :
    IsOpen {t : ℝ | ∃ C : EmbeddedPseudoholomorphicCurve (J.freezeSmooth t),
      RiemannSurface.genus C.carrier = 0 ∧ C.homologyClass = A} := by
  refine isOpen_iff_mem_nhds.2 fun t₀ ⟨C, hg, hCA⟩ ↦ ?_
  subst hCA
  filter_upwards [eventually_exists_homologyClass_eq_of_path J hE s C hg hA] with t ⟨D, ⟨e⟩, hD⟩
  exact ⟨D, e.toHomotopyEquiv.genus_eq.trans hg, hD⟩

/-- **Exceptional spheres continue uniquely along paths of almost complex structures.** Let `J_t` be
a smooth path of almost complex structures on a closed four-manifold and let `S` be an exceptional
image for `J_{t₀}`: the image of an embedded `J_{t₀}`-holomorphic sphere of square `-1`. Then for
all `t` near `t₀` there is an exceptional image `T` for `J_t` which is the only subset of `X` in the
class of `S`. -/
theorem eventually_exists_mem_exceptionalImages_embeddedCurveClass_eq_iff {t₀ : ℝ} {S : Set X}
    (hS : S ∈ exceptionalImages (J.freezeSmooth t₀) B[J.freezeSmooth t₀, hE]) :
    ∀ᶠ t in 𝓝 t₀, ∃ T ∈ exceptionalImages (J.freezeSmooth t) B[J.freezeSmooth t, hE],
      ∀ T', embeddedCurveClass (J.freezeSmooth t) T' = embeddedCurveClass (J.freezeSmooth t₀) S ↔
        T' = T := by
  obtain ⟨⟨C, rfl, ⟨e⟩⟩, hsq⟩ := mem_exceptionalImages.1 hS
  rw [embeddedCurveClass_range] at hsq ⊢
  filter_upwards [eventually_exists_homologyClass_eq_of_path J hE t₀ C
    e.toHomotopyEquiv.genus_eq_zero hsq.ge] with t ⟨D, ⟨e'⟩, hD⟩
  have hT : range D.toFun ∈ exceptionalImages (J.freezeSmooth t) B[J.freezeSmooth t, hE] :=
    D.range_mem_exceptionalImages_iff.2
      ⟨⟨e'.trans e⟩, by rw [J.orientation_freezeSmooth_eq hE t t₀, hD, hsq]⟩
  refine ⟨_, hT, fun T' ↦ ⟨fun hT' ↦ ?_, fun hT' ↦ by rw [hT', embeddedCurveClass_range, hD]⟩⟩
  exact eq_of_embeddedCurveClass_eq_of_mem_negativeCurveImages
    (exceptionalImages_subset_negativeCurveImages _ hE hT)
    (hT'.trans (by rw [embeddedCurveClass_range, hD]))

end Path

end TauCeti
