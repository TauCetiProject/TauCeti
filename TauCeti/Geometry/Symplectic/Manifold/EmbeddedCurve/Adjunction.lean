/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
public import TauCeti.Topology.VectorBundle.Thom.Tube.Frame
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Topology.VectorBundle.Complex.EulerClass
import TauCeti.Topology.VectorBundle.Complex.Orientation
import TauCeti.Topology.VectorBundle.Orientation.ComplexFiber

/-!
# The adjunction formula for embedded pseudoholomorphic curves

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`, and let
`u : Σ → X` be an embedded `J`-holomorphic curve of genus `g`, in the class `A = u_*[Σ]`. This
file proves that the self-intersection of `A` is the first Chern number of the normal bundle
`N_C` with its complex structure,

`A · A = ⟨c₁(N_C), [Σ]⟩`

(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber`),
which fixes the sign left open in
`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_or_eq_neg`. With
the adjunction identity `⟨c₁(TX, J), A⟩ = 2 - 2g + ⟨c₁(N_C), [Σ]⟩` it gives the **adjunction
formula** `2 g - 2 = A · A + κ · A` for the canonical class `κ = -c₁(TX, J)`
(`TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_genus_sub_two_eq`).

**The proof.** The self-intersection is the Euler number of the Thom class of the complex
orientation of `N_C`, paired with the shriek image of `[X]` under a tube `Φ : N_C → X`
(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self`). By the criterion
`TauCeti.VectorBundleOrientation.`
`tubeShriek_uliftIntCoeffMap_thomClass_intFundamentalClass_eq_of_frame`, that shriek image is
`[Σ]` once a framed chart `τ : ℂ × ℂ → X`, `(w, v) ↦ Φ (Ψ w v)`, carries the product of the
complex local orientations at the origin to the complex local orientation of `X`. Here `φ : ℂ → Σ`
is a holomorphic disc, through a chart, and `Ψ w : ℂ ≃ N_(φ w)` a frame carrying the complex
orientation of `ℂ` to that of the fibres. Along the disc `τ` is pseudoholomorphic, and its
fibre derivative is complex linear modulo the tangent planes of the curve, for the complex
structure of `N_(φ 0)` read on `ℂ` through `Ψ 0`, which orients `ℂ` as usual. So `τ` preserves
orientations at the origin
(`TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_prod_model_orientation`), and
the Koszul sign `(-1) ^ (2 · 2)` of the product orientation is `1`.

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber`:
  `A · A = ⟨c₁(N_C), [Σ]⟩` for the complex orientation of `X`.
* `TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_genus_sub_two_eq`: the adjunction formula
  `2 g - 2 = A · A - ⟨c₁(TX, J), A⟩`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (the adjunction formula).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6 (the Thom class of a tube as the Poincaré dual of its core).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Set Module AlgebraicTopology Topology
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

/-- A Riemann surface has, around each point `b`, a holomorphic disc: an open embedding
`φ : ℂ → S` with `φ 0 = b`, inside a given neighbourhood of `b`, pseudoholomorphic at `0` with
injective derivative there. It is the inverse of a chart after a radial diffeomorphism of `ℂ`
onto a small ball. -/
private theorem exists_isOpenEmbedding_isPseudoholomorphicAt_zero {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] (b : S) {U : Set S}
    (hU : U ∈ 𝓝 b) :
    ∃ φ : C(ℂ, S), IsOpenEmbedding φ ∧ φ 0 = b ∧ range φ ⊆ U ∧
      IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ S) φ 0 ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0) := by
  set χ := chartAt ℂ b
  have hb : χ b ∈ χ.target := χ.map_source (mem_chart_source ℂ b)
  have hV : χ.target ∩ χ.symm ⁻¹' U ∈ 𝓝 (χ b) :=
    Filter.inter_mem (χ.open_target.mem_nhds hb)
      ((χ.continuousAt_symm hb).preimage_mem_nhds (by rwa [χ.left_inv (mem_chart_source ℂ b)]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hmem : ∀ z : ℂ, OpenPartialHomeomorph.univBall (χ b) r z ∈ χ.target ∩ χ.symm ⁻¹' U :=
    fun z ↦ hball (OpenPartialHomeomorph.univBall_mem_ball hr _ z)
  set P := (OpenPartialHomeomorph.univBall (χ b) r).trans χ.symm
  have hPs : P.source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source,
      OpenPartialHomeomorph.symm_source, univ_inter, eq_univ_iff_forall]
    exact fun z ↦ (hmem z).1
  set z := OpenPartialHomeomorph.univBall (χ b) r 0
  -- `φ` is the inverse chart after the radial map, whose derivative at `0` is `r • id`.
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OpenPartialHomeomorph.univBall (χ b) r) 0
      (r • ContinuousLinearMap.id ℝ ℂ) := by
    rw [← OpenPartialHomeomorph.fderiv_univBall_zero hr (χ b)]
    exact ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero
      0).hasFDerivAt.hasMFDerivAt
  have hu : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ ℂ)
      (OpenPartialHomeomorph.univBall (χ b) r) 0 :=
    isPseudoholomorphicAt_of_hasMFDerivAt hd fun w ↦
      (congrArg (r • ·) (ofComplexManifold_apply (E := ℂ) (0 : ℂ) w)).trans
        ((smul_comm r Complex.I (show ℂ from w)).trans
          (ofComplexManifold_apply (E := ℂ) z (r • w)).symm)
  have hχ := isPseudoholomorphicAt_chartAt_symm (E := ℂ) (M := S) (x₀ := b) (hmem 0).1
  rw [← ofComplexManifold_self_eq_constSmooth] at hχ
  -- The inverse chart is the inverse of the extended chart, with invertible derivative.
  have hχe : (χ.symm : ℂ → S) = (extChartAt 𝓘(ℝ, ℂ) b).symm := by
    rw [extChartAt_coe_symm]
    rfl
  have hinv : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) b).symm z).IsInvertible :=
    isInvertible_mfderiv_extChartAt_symm (by simpa [z] using (hmem 0).1)
  refine ⟨⟨P, continuousOn_univ.1 (hPs ▸ P.continuousOn)⟩, P.isOpenEmbedding hPs, ?_,
    ?_, hχ.comp hu, ?_⟩
  · change χ.symm (OpenPartialHomeomorph.univBall (χ b) r 0) = b
    rw [OpenPartialHomeomorph.univBall_apply_zero, χ.left_inv (mem_chart_source ℂ b)]
  · rintro _ ⟨z, rfl⟩
    exact (hmem z).2
  · change Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (χ.symm ∘ OpenPartialHomeomorph.univBall (χ b) r) 0)
    rw [hχe]
    erw [((mdifferentiableAt_of_isInvertible_mfderiv hinv).hasMFDerivAt.comp 0 hd).mfderiv]
    exact fun v w h ↦ smul_right_injective ℂ hr.ne' (hinv.injective h)

private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

section Frame

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ChartedSpace E X] [IsManifold I ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X) (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ)

/-- The derivative at the origin of a framed chart `τ (w, v) = Φ (Ψ w v)` of the tube `Φ` of an
embedding `f` of a surface, along a map `φ : ℂ → S` and a frame `Ψ` of the normal bundle that
reads `σ` in the trivialization at `φ 0`: along `ℂ × {0}` it is the derivative of `f ∘ φ`, along
`{0} × ℂ` it is `Ψ 0` up to a positive factor modulo the tangent plane of `f`, and it is the sum of
the two partial derivatives. -/
private theorem exists_mfderiv_tube_frame (φ : C(ℂ, S))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0) (σ : ℂ ≃L[ℝ] ℂ) :
    letI := f.normalSpaceFiberBundle infty_ne_zero hdim
    letI := f.normalSpaceVectorBundle infty_ne_zero hdim
    ∀ (Ψ : ∀ w, ℂ ≃L[ℝ] f.isImmersion.NormalSpace (φ w) infty_ne_zero)
      (hΨ : Continuous fun q : ℂ × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2)),
      (∀ q : ℂ × ℂ, (trivializationAt ℂ (fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero)
        (φ 0) (TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2))).2 = σ q.2) →
      ∃ r : ℝ, 0 < r ∧
        (∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ (f.tube hdim).comp ⟨_, hΨ⟩ (y, 0)) 0 w =
          mfderiv 𝓘(ℝ, ℂ) I f (φ 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 w)) ∧
        (∀ ν : ℂ, f.isImmersion.normalClass (φ 0) infty_ne_zero
          (mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ (f.tube hdim).comp ⟨_, hΨ⟩ (0, z)) 0 ν) = r • Ψ 0 ν) ∧
        ∀ v : ℂ × ℂ, mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I ((f.tube hdim).comp ⟨_, hΨ⟩) (0, 0) v =
          mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ (f.tube hdim).comp ⟨_, hΨ⟩ (y, 0)) 0 v.1 +
            mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ (f.tube hdim).comp ⟨_, hΨ⟩ (0, z)) 0 v.2 := by
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  intro Ψ hΨ hfib
  let := f.normalSpaceContMDiffVectorBundle (m := ∞) infty_ne_zero (by simp) hdim
  set N : S → Type := fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero
  set e := trivializationAt ℂ N (φ 0)
  set Φ := f.tube hdim
  set c : C(ℂ × ℂ, TotalSpace ℂ N) := ⟨_, hΨ⟩
  set τ := Φ.comp c
  have hc0 : c (0, 0) = zeroSection ℂ N (φ 0) :=
    congrArg (TotalSpace.mk' ℂ (φ 0)) (map_zero (Ψ 0))
  -- The derivative of the frame at the origin.
  set Lc : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
      ((σ : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hcd : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) c (0, 0) Lc := by
    refine TauCeti.Manifold.hasMFDerivAt_totalSpace_iff.2 ⟨?_, ?_⟩
    · have h := hφ.hasMFDerivAt.comp (0, 0)
        (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) ((0, 0) : ℂ × ℂ))
      exact h.congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    · have h := (σ : ℂ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt.comp (0, 0) (hasMFDerivAt_snd
        (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) ((0, 0) : ℂ × ℂ))
      change HasMFDerivAt _ _ (fun q ↦ (e (c q)).2) _ _
      rw [show (fun q ↦ (e (c q)).2) = (σ : ℂ →L[ℝ] ℂ) ∘ Prod.snd from funext hfib]
      exact h.congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  -- The tube at `P = c (0, 0)`, which is the zero vector over `φ 0`.
  set P := c (0, 0)
  have hΦd : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ P :=
    ((f.contMDiff_tube hdim) P).mdifferentiableAt (by simp)
  set D := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ P
  obtain ⟨r, hr, hrv⟩ := f.exists_pos_normalClass_mfderiv_tube hdim
  have hzs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0) :=
    (contMDiff_zeroSection (n := 1) ℝ (F := ℂ) (E := N) _).mdifferentiableAt one_ne_zero
  -- Along the zero section the tube is `f`, and on vertical vectors it is the identity of
  -- normal classes up to the factor `r`.
  have htube : (∀ v : N (φ 0), f.isImmersion.normalClass (φ 0) infty_ne_zero
        (D ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm (0, v))) =
          r (φ 0) • v) ∧
      ∀ u, D (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0) u) =
        mfderiv 𝓘(ℝ, ℂ) I f (φ 0) u := by
    have key : ∀ p, p = zeroSection ℂ N (φ 0) →
        MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ p →
        (∀ v : N (φ 0), f.isImmersion.normalClass (φ 0) infty_ne_zero
          (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ p
            ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm (0, v))) =
          r (φ 0) • v) ∧
        ∀ u, mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ p
            (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0) u) =
          mfderiv 𝓘(ℝ, ℂ) I f (φ 0) u := by
      rintro _ rfl hp
      refine ⟨hrv (φ 0), fun u ↦ ?_⟩
      have h : HasMFDerivAt 𝓘(ℝ, ℂ) I f (φ 0)
          ((mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ (zeroSection ℂ N (φ 0))).comp
            (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0))) :=
        (hp.hasMFDerivAt.comp (φ 0) hzs.hasMFDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ (f.tube_zeroSection hdim x).symm)
      rw [h.mfderiv]
      rfl
    exact key P hc0 hΦd
  -- The derivative of `τ`, split along the zero section and the fibre.
  have hLc : ∀ v : ℂ × ℂ, D (Lc v) =
      D (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 v.1)) +
      D ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm (0, Ψ 0 v.2)) := by
    intro v
    have hv : (Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 v.1, Ψ 0 v.2) = Lc v := by
      rw [Bundle.zeroSectionTangentEquiv_symm_apply,
        Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e
          (FiberBundle.mem_baseSet_trivializationAt' (φ 0))]
      exact Prod.ext rfl (hfib (0, v.2))
    exact (congrArg D (hv.symm.trans (Bundle.zeroSectionTangentEquiv_symm_eq _ _ _))).trans
      (map_add D _ _)
  have hτd : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I τ (0, 0) (D.comp Lc) := by
    have h := hΦd.hasMFDerivAt.comp (0, 0) hcd
    exact h
  have hpart₁ : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 w = D (Lc (w, 0)) := by
    intro w
    have hi : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun y : ℂ ↦ (y, (0 : ℂ))) 0
        ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) (0 : ℂ)).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (0 : ℂ) (0 : ℂ))
    have h : HasMFDerivAt 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0
        ((D.comp Lc).comp ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ))) :=
      HasMFDerivAt.comp (f := fun y : ℂ ↦ (y, (0 : ℂ))) (0 : ℂ) hτd hi
    rw [h.mfderiv]
    rfl
  have hpart₂ : ∀ ν : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 ν = D (Lc (0, ν)) := by
    intro ν
    have hi : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun z : ℂ ↦ ((0 : ℂ), z)) 0
        ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (0 : ℂ) (0 : ℂ)).prodMk
        (hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) (0 : ℂ))
    have h : HasMFDerivAt 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0
        ((D.comp Lc).comp ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ))) :=
      HasMFDerivAt.comp (f := fun z : ℂ ↦ ((0 : ℂ), z)) (0 : ℂ) hτd hi
    rw [h.mfderiv]
    rfl
  -- The two partial derivatives, read in `E`.
  have hLc' : ∀ v : ℂ × ℂ, (D (Lc v) : E) =
      @id E (mfderiv 𝓘(ℝ, ℂ) I f (φ 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 v.1)) +
        @id E (D ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm
          (0, Ψ 0 v.2))) :=
    fun v ↦ (hLc v).trans (congrArg (· + _) (htube.2 _))
  have hd₁ : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 w =
      mfderiv 𝓘(ℝ, ℂ) I f (φ 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 w) := fun w ↦ by
    rw [hpart₁]
    refine (hLc' (w, 0)).trans ?_
    have h0 : D ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm
        (0, Ψ 0 0)) = 0 := by
      rw [map_zero (Ψ 0), Prod.mk_zero_zero,
        map_zero (Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm]
      exact map_zero D
    exact (congrArg (fun x : E ↦
      @id E (mfderiv 𝓘(ℝ, ℂ) I f (φ 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 w)) + x) h0).trans
        (add_zero _)
  have hd₂ : ∀ ν : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 ν =
      D ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm (0, Ψ 0 ν)) := by
    intro ν
    rw [hpart₂]
    refine (hLc' (0, ν)).trans ?_
    have h0 : mfderiv 𝓘(ℝ, ℂ) I f (φ 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 0) = 0 := by
      rw [map_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0)]
      exact map_zero _
    exact (congrArg (fun x : E ↦ x + @id E (D ((Bundle.zeroSectionTangentEquiv
      (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm (0, Ψ 0 ν)))) h0).trans (zero_add _)
  refine ⟨r (φ 0), hr (φ 0), hd₁, fun ν ↦ (congrArg (f.isImmersion.normalClass (φ 0)
    infty_ne_zero) (hd₂ ν)).trans (htube.1 _), fun v ↦ ?_⟩
  have hsplit : Lc v = Lc (v.1, 0) + Lc (0, v.2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact ((congrArg (fun L ↦ L v) hτd.mfderiv).trans ((congrArg D hsplit).trans
    (map_add D _ _))).trans (congrArg₂ (· + ·) (hpart₁ v.1).symm (hpart₂ v.2).symm)

/-- A framed chart `τ (w, v) = Φ (Ψ w v)` of the tube `Φ` of a pseudoholomorphic embedding `f` of
a Riemann surface into an almost complex four-manifold, along a holomorphic disc `φ` and a frame
`Ψ` of the normal bundle carrying the complex orientation of `ℂ` to that of `N_(φ 0)`, preserves
orientations at the origin, for the product of the complex orientations of `ℂ` and the complex
orientation of the four-manifold. -/
private theorem isOrientationPreservingAt_tube_frame [IsManifold 𝓘(ℂ) ∞ S]
    (hE : finrank ℝ E = 4) {J : SmoothAlmostComplexStructure I X}
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (φ : C(ℂ, S))
    (hφJ : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ S) φ 0)
    (hφinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0)) (σ : ℂ ≃L[ℝ] ℂ) :
    letI := f.normalSpaceFiberBundle infty_ne_zero hdim
    letI := f.normalSpaceVectorBundle infty_ne_zero hdim
    ∀ (Ψ : ∀ w, ℂ ≃L[ℝ] f.isImmersion.NormalSpace (φ w) infty_ne_zero)
      (hΨ : Continuous fun q : ℂ × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2)),
      (∀ q : ℂ × ℂ, (trivializationAt ℂ (fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero)
        (φ 0) (TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2))).2 = σ q.2) →
      Complex.orientation.map (Fin 2) (Ψ 0).toLinearEquiv =
        (f.normalComplexStructure infty_ne_zero J hdim fun x ↦
          SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt infty_ne_zero
            (hf.isPseudoholomorphicAt x)).orientation Complex.finrank_real_complex (φ 0) →
      Manifold.Orientation.IsOrientationPreservingAt
        (((ofComplexManifold ℂ ℂ).orientation Complex.finrank_real_complex).prod
          (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation (by simp)))
        (J.orientation hE) ((f.tube hdim).comp ⟨_, hΨ⟩) (0, 0) := by
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  intro Ψ hΨ hfib ho
  have hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x infty_ne_zero)
      (f.isImmersion.tangentRange x infty_ne_zero) := fun x ↦
    SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt infty_ne_zero
      (hf.isPseudoholomorphicAt x)
  set N : S → Type := fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero
  set JN := f.normalComplexStructure infty_ne_zero J hdim hJ
  obtain ⟨r, hr, hd₁, hd₂, hsum⟩ :=
    exists_mfderiv_tube_frame f hdim φ hφJ.mdifferentiableAt σ Ψ hΨ hfib
  set τ := (f.tube hdim).comp ⟨_, hΨ⟩
  have hτ0 : τ (0, 0) = f (φ 0) :=
    (congrArg (f.tube hdim) (congrArg (TotalSpace.mk' ℂ (φ 0)) (map_zero (Ψ 0)))).trans
      (f.tube_zeroSection hdim (φ 0))
  have hJτ : ∀ v : E, J (τ (0, 0)) v = J (f (φ 0)) v := fun v ↦ by rw [hτ0]
  -- The complex structure of `N_C` at `φ 0`, read on `ℂ` through `Ψ 0`, gives the orientation
  -- `Complex.orientation`.
  let JNa := JN.almostComplexStructureAt (φ 0)
  let K : AlmostComplexStructure ℂ := JNa.transport (Ψ 0).symm.toLinearEquiv
  have hkN : finrank ℝ (N (φ 0)) = 2 :=
    (VectorBundle.finrank_eq ℝ ℂ N (φ 0)).trans Complex.finrank_real_complex
  have hKo : K.orientation Complex.finrank_real_complex = Complex.orientation := by
    have he : IsComplexLinearMap JNa K (Ψ 0).symm.toLinearEquiv.toLinearMap :=
      (isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ by simp [K]
    rw [← AlmostComplexStructure.map_orientation he hkN,
      ← JN.orientation_apply Complex.finrank_real_complex (φ 0), ← ho,
      ContinuousLinearEquiv.toLinearEquiv_symm, Orientation.map_symm_map]
  -- Along the disc, `τ` is pseudoholomorphic.
  have hD : ∀ w, mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 (ofComplexManifold ℂ ℂ 0 w) =
      J (τ (0, 0)) (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 w) := fun w ↦
    (hd₁ _).trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) I f (φ 0)) (hφJ.mfderiv_apply_commute w)).trans
      (((hf.isPseudoholomorphicAt (φ 0)).mfderiv_apply_commute _).trans
        ((hJτ _).symm.trans (congrArg (J (τ (0, 0))) (hd₁ w).symm))))
  -- Along the fibre, `τ` is complex linear for `K` modulo the tangent plane of the curve.
  have hl : ∀ ν : ℂ, ∃ w, mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 w =
      J (τ (0, 0)) (mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 ν) -
        mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 (K ν) := fun ν ↦ by
    set n := mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 ν
    set m := mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 (K ν)
    have hK : Ψ 0 (K ν) = JN (φ 0) (Ψ 0 ν) := by simp [K, JNa]
    have hzero : f.isImmersion.normalClass (φ 0) infty_ne_zero
        (J (f (φ 0)) (@id (TangentSpace I (f (φ 0))) n) - @id (TangentSpace I (f (φ 0))) m) =
          0 := by
      rw [map_sub, ← SmoothEmbedding.normalComplexStructureAt_normalClass (hJ (φ 0)),
        show f.isImmersion.normalClass (φ 0) infty_ne_zero (@id (TangentSpace I (f (φ 0))) n) =
          r • Ψ 0 ν from hd₂ ν,
        show f.isImmersion.normalClass (φ 0) infty_ne_zero (@id (TangentSpace I (f (φ 0))) m) =
          r • Ψ 0 (K ν) from hd₂ (K ν),
        hK, map_smul, ← SmoothEmbedding.normalComplexStructure_apply (hdim := hdim), sub_self]
    obtain ⟨u, hu⟩ := (f.isImmersion.mem_tangentRange_iff _ _ _).1
      ((f.isImmersion.normalClass_eq_zero_iff _ _ _).1 hzero)
    obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0).toLinearMap)).1 hφinj u
    refine ⟨w, (hd₁ w).trans (hu.trans ?_)⟩
    exact congrArg (fun x : E ↦ x - @id E m) (hJτ n).symm
  -- The derivative of `τ` is injective: the fibre part is detected by normal classes.
  have hinj : Function.Injective (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I τ (0, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun (v : ℂ × ℂ) hv₀ ↦ ?_
    have hv := (hsum v).symm.trans hv₀
    have h₂ : Ψ 0 v.2 = 0 := by
      have h : r • Ψ 0 v.2 = 0 :=
        calc r • Ψ 0 v.2 = f.isImmersion.normalClass (φ 0) infty_ne_zero
              (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 v.1) +
              f.isImmersion.normalClass (φ 0) infty_ne_zero
                (mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 v.2) := by
              rw [hd₁, Manifold.IsImmersion.normalClass_mfderiv, zero_add]
              exact (hd₂ _).symm
          _ = f.isImmersion.normalClass (φ 0) infty_ne_zero
              (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 v.1 +
                mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 v.2) := (map_add _ _ _).symm
          _ = 0 := (congrArg (f.isImmersion.normalClass (φ 0) infty_ne_zero) hv).trans
              (map_zero _)
      exact (smul_eq_zero.1 h).resolve_left hr.ne'
    have hv₂ : v.2 = 0 := (map_eq_zero_iff _ (Ψ 0).injective).1 h₂
    have hd0 : mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 v.2 = 0 :=
      (congrArg (mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0) hv₂).trans (map_zero _)
    have hv₁ : mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 v.1 = 0 :=
      (add_zero _).symm.trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 v.1 + ·)
        hd0).symm.trans hv)
    have h₁ : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 v.1 = 0 :=
      f.isImmersion.mfderiv_injective infty_ne_zero (φ 0)
        (((hd₁ v.1).symm.trans hv₁).trans (map_zero (mfderiv 𝓘(ℝ, ℂ) I f (φ 0))).symm)
    exact Prod.ext (hφinj (h₁.trans (map_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0)).symm)) hv₂
  have hpres := (ofComplexManifold ℂ ℂ).isOrientationPreservingAt_prod_model_orientation
    Complex.finrank_real_complex K Complex.finrank_real_complex
    (show finrank ℝ E = 2 + 2 by rw [hE]) hD hl hinj
  rwa [hKo] at hpres

end Frame

namespace EmbeddedPseudoholomorphicCurve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (C : EmbeddedPseudoholomorphicCurve J)

/-- The parametrizing Riemann surface of a curve, as a real smooth surface. -/
local instance (C : EmbeddedPseudoholomorphicCurve J) : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier :=
  IsManifold.restrictScalars ℝ C.isManifold

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

/-- **The self-intersection of an embedded pseudoholomorphic curve is its normal Chern number.**
For an embedded pseudoholomorphic curve in the class `A` of a closed almost complex
four-manifold `X`, oriented by its almost complex structure, `A · A = ⟨c₁(N_C), [Σ]⟩`. -/
theorem intersectionForm_homologyClass_self_eq_normalChernNumber (hE : finrank ℝ E = 4) :
    ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl C.homologyClass
      C.homologyClass = C.normalChernNumber hE := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  have hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x infty_ne_zero)
      (f.isImmersion.tangentRange x infty_ne_zero) := fun x ↦
    SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt infty_ne_zero
      (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x)
  set N : C.carrier → Type := fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero
  set JN := f.normalComplexStructure infty_ne_zero J hdim hJ
  set oN := JN.orientation Complex.finrank_real_complex
  set oX := (J.orientation hE).toHomologicalOrientation hE
  set Φ := f.tube hdim
  have hΦ : IsOpenEmbedding Φ := f.isOpenEmbedding_tube hdim
  have hΦf : ∀ b, Φ (zeroSection ℂ N b) = C.toContinuousMap b := fun b ↦
    (f.tube_zeroSection hdim b).trans
      ((congrFun C.coe_toSmoothEmbedding b).trans (congrFun C.coe_toContinuousMap b).symm)
  have hf : IsClosed (range C.toContinuousMap) :=
    (isCompact_range C.toContinuousMap.continuous).isClosed
  -- A frame of `N_C` over a holomorphic disc around a point `b` of the curve.
  obtain ⟨b⟩ := (inferInstance : Nonempty C.carrier)
  set e := trivializationAt ℂ N b
  obtain ⟨t, hto, hbt, σ, hσ⟩ := oN.exists_isOpen_map_orientation b
  obtain ⟨φ, hφ, hφ0, hφU, hφJ, hφinj⟩ := exists_isOpenEmbedding_isPseudoholomorphicAt_zero b
    (Filter.inter_mem (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' b))
      (hto.mem_nhds hbt))
  have hφe : ∀ w, φ w ∈ e.baseSet := fun w ↦ (hφU ⟨w, rfl⟩).1
  let Ψ : ∀ w, ℂ ≃L[ℝ] N (φ w) := fun w ↦ σ.trans (e.continuousLinearEquivAt ℝ (φ w) (hφe w)).symm
  have hΨ : Continuous fun q : ℂ × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2) :=
    e.continuousOn_symm.comp_continuous ((φ.continuous.comp continuous_fst).prodMk
      (σ.continuous.comp continuous_snd)) fun q ↦ ⟨hφe q.1, mem_univ _⟩
  have hoΨ : ∀ w, Complex.orientation.map (Fin 2) (Ψ w).toLinearEquiv = oN (φ w) := fun w ↦
    hσ _ (hφe w) (hφU ⟨w, rfl⟩).2
  have hB : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) φ (S := {0}) (T := {φ 0})
      (fun _ h ↦ hφ.injective h) (1 + 1)
      (Complex.orientation.localOrientation Complex.finrank_real_complex).val =
        (complexHomologicalOrientation C.carrier (φ 0)).val := by
    -- `φ` is pseudoholomorphic at `0` with injective derivative, so it preserves orientations.
    have key :=
      Manifold.Orientation.localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt
      Complex.finrank_real_complex Complex.finrank_real_complex _ _ φ rfl
      (fun _ h ↦ hφ.injective h)
      ((ofComplexManifold ℂ ℂ).isOrientationPreservingAt_orientation Complex.finrank_real_complex
        (J₂ := ofComplexManifold ℂ C.carrier) Complex.finrank_real_complex
        hφJ.mfderiv_apply_commute hφinj)
    rwa [toHomologicalOrientation_orientation_ofComplexManifold,
      toHomologicalOrientation_orientation_ofComplexManifold,
      complexHomologicalOrientation_complex_zero] at key
  have hX : ∀ hτ, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (Φ.comp ⟨_, hΨ⟩) (S := {0})
      (T := {C.toContinuousMap (φ 0)}) hτ (1 + 1 + 2)
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_prod_singleton.ge : ({0} : Set (ℂ × ℂ)) ⊆ {0} ×ˢ {0}) (1 + 1 + 2)
        (localHomologyCross {0} {0} (1 + 1) 2
          ((Complex.orientation.localOrientation Complex.finrank_real_complex).val ⊗ₜ
            (Complex.orientation.localOrientation Complex.finrank_real_complex).val))) =
      (oX (C.toContinuousMap (φ 0))).val := by
    intro hτ
    subst hφ0
    have hfib : ∀ q : ℂ × ℂ, (e (TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2))).2 = σ q.2 := fun q ↦ by
      change (e ⟨φ q.1, (e.continuousLinearEquivAt ℝ (φ q.1) (hφe q.1)).symm (σ q.2)⟩).2 = _
      rw [Trivialization.symm_continuousLinearEquivAt_eq _ (hφe q.1), Trivialization.symmL_apply,
        e.apply_mk_symm (hφe q.1)]
      exact hφe q.1
    -- The framed chart preserves orientations at the origin, so it carries the product of the
    -- complex local orientations of `ℂ` to the complex local orientation of `X`.
    have key :=
      Manifold.Orientation.localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt
      (show finrank ℝ (ℂ × ℂ) = 3 + 1 by simp) (show finrank ℝ E = 3 + 1 by rw [hE]) _ _
      (Φ.comp ⟨_, hΨ⟩)
      ((congrArg Φ (congrArg (TotalSpace.mk' ℂ (φ 0)) (map_zero (Ψ 0)))).trans (hΦf (φ 0))) hτ
      (isOrientationPreservingAt_tube_frame f hdim hE C.isPseudoholomorphic_toSmoothEmbedding φ
        hφJ hφinj σ Ψ hΨ hfib (hoΨ 0))
    -- The product orientation of `ℂ × ℂ` at the origin is the cross product of the two local
    -- orientations of `ℂ`, since `(-1) ^ (2 * 2) = 1`.
    have hprod := Manifold.Orientation.coe_prod_toHomologicalOrientation_apply
      Complex.finrank_real_complex Complex.finrank_real_complex
      ((ofComplexManifold ℂ ℂ).orientation Complex.finrank_real_complex)
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation (by simp)) (0, 0)
    rw [HomologicalOrientation.coe_prod_apply] at hprod
    dsimp only at hprod
    rw [toHomologicalOrientation_orientation_ofComplexManifold,
      complexHomologicalOrientation_complex_zero,
      Manifold.Orientation.toHomologicalOrientation_model_zero,
      show (-1 : ℤ) ^ ((1 + 1) * (1 + 1)) = 1 by norm_num, one_smul] at hprod
    exact (congrArg _ hprod).trans key
  have hsh :=
    oN.tubeShriek_uliftIntCoeffMap_thomClass_intFundamentalClass_eq_of_frame (k := 1) oX hE hΦ hΦf
      hf (complexHomologicalOrientation C.carrier) Complex.finrank_real_complex
      Complex.orientation Complex.finrank_real_complex φ hφ Ψ hΨ hoΨ hB hX
  -- So the self-intersection is the Euler number of the Thom class of `oN`, read in `ULift ℤ`.
  have hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear :=
    Subsingleton.elim _ _
  set u := oN.thomClass Complex.finrank_real_complex
  have ht := isThomClass_eqToHom _ _ hL Complex.finrank_real_complex
    ((thomPair ℂ N).uliftIntCoeffMap 2 u)
    (IsThomClass.uliftIntCoeffMap Complex.finrank_real_complex
      (oN.isThomClass_thomClass Complex.finrank_real_complex))
  rw [C.intersectionForm_homologyClass_self oX hE rfl hΦ hΦf Complex.finrank_real_complex ht]
  erw [hsh]
  rw [singularKronecker_eulerClass_eqToHom _ _ hL,
    singularKronecker_eulerClass_uliftIntCoeffMap_intFundamentalClass, normalChernNumber_def,
    JN.firstChernClass_fiber_eq_eulerClass ℂ Complex.finrank_real_complex,
    VectorBundleOrientation.eulerClass_def]

variable (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- **The adjunction formula.** For an embedded pseudoholomorphic curve of genus `g` in the class
`A` of a closed almost complex four-manifold, oriented by its almost complex structure,
`2 g - 2 = A · A - ⟨c₁(TX, J), A⟩`, that is `2 g - 2 = A · A + κ · A` for the canonical class
`κ = -c₁(TX, J)`. -/
theorem two_mul_genus_sub_two_eq (hE : finrank ℝ E = 4) :
    2 * (RiemannSurface.genus C.carrier : ℤ) - 2 =
      ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl C.homologyClass
          C.homologyClass -
        (((TopCat.of X).singularKronecker ℤ 2
          (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
            C.homologyClass).down := by
  rw [C.intersectionForm_homologyClass_self_eq_normalChernNumber hE,
    C.singularKronecker_firstChernClass_homologyClass_eq G' hE]
  ring

end EmbeddedPseudoholomorphicCurve

end TauCeti
