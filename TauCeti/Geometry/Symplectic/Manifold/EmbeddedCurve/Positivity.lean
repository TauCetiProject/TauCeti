/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Intersection
import Mathlib.LinearAlgebra.Complex.Determinant
import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.RiemannSurface
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Coincidence
import TauCeti.Geometry.Symplectic.Orientation.Plane
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Topology.VectorBundle.Complex.Orientation

/-!
# Distinct embedded pseudoholomorphic curves with intersection number zero are disjoint

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by a homological
orientation, and let `C`, `D` be embedded `J`-holomorphic curves with distinct images. They meet
in finitely many points (`TauCeti.EmbeddedPseudoholomorphicCurve.finite_inter_range_or_range_eq`),
and the intersection number `[C] · [D]` is, up to one global sign, the sum of the local
evaluations along `D` of a Thom class of a tube around `C`
(`TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval`). This file shows
that for the normal tube of `C` (`TauCeti.SmoothEmbedding.tube`) and the Thom class of the complex
orientation of the normal bundle `N_C`, with the complex structure `J_N [w] = [J w]`
(`TauCeti.SmoothEmbedding.normalComplexStructure`), each of these local evaluations is a local
intersection number of `D` with `C` measured by a normal coordinate oriented like `J`, hence
positive (`TauCeti.localEval_tubeCohomologyIso_inv_thomClass_pos_of_isPseudoholomorphic`).

The normal coordinate near a point `C a₀` is the coordinate `ν` of the inverse of the tube in a
frame of `N_C` near `a₀`, composed with the identity or with conjugation so that the frame carries
`Complex.orientation` to the complex orientation of `N_C`. It is smooth because the tube is a
diffeomorphism onto its open image (`TauCeti.SmoothEmbedding.exists_diffeomorph_eq_tube`), and it
vanishes along `C`. Its derivative is oriented like `J` because the differential of the tube along
the zero section is a positive multiple of the identity on normal classes
(`TauCeti.SmoothEmbedding.exists_pos_normalClass_mfderiv_tube`): on the image `n` of a vertical
vector `v`, `dν n` is the coordinate of `v`, and `J n` has the normal class of the image of `J_N v`,
so `dν (J n)` is the coordinate of `J_N v`. The frame preserves complex orientations, which is the
positivity of `Im (conj (dν n) * dν (J n))`
(`TauCeti.AlmostComplexStructure.map_orientation_eq_complex_orientation_iff`).

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `ncard_range_inter_range_le_abs_intersectionForm_homologyClass`: embedded curves with distinct
  images meet in at most `|[C] · [D]|` points.
* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `disjoint_range_of_intersectionForm_homologyClass_eq_zero_of_range_ne`: if moreover
  `[C] · [D] = 0`, they are disjoint.
* `TauCeti.HomologicalOrientation.intersectionForm_embeddedCurveClass_eq_zero_iff_disjoint`: two
  distinct embedded pseudoholomorphic images are disjoint exactly when their intersection number
  vanishes.
* `TauCeti.HomologicalOrientation.pairwise_disjoint_of_embeddedCurveClass_eq_nsmul`: embedded
  pseudoholomorphic images whose classes are multiples of one class `A₀` with `A₀ · A₀ = 0`, such as
  the tori on a square-zero homology ray in Taubes's count, are pairwise disjoint. This supplies the
  compatibility hypothesis of `LinearMap.BilinForm.pairwise_of_apply_self_eq_zero`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893, §1.
-/

public section

open Bundle CategoryTheory MonoidalCategory Set Module AlgebraicTopology Topology Filter
  ComplexConjugate
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E E}
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-! ### Frames, inverses and derivatives -/

/-- **Oriented frames of an oriented plane bundle.** Near every point `b₀` of the base of an
oriented bundle with fibre `ℂ`, the inverses of the trivialization at `b₀`, composed with one
fixed real-linear automorphism `σ` of `ℂ` (the identity or conjugation), carry `Complex.orientation`
to the orientation of the fibres. -/
private theorem exists_isOpen_map_orientation {B : Type*} [TopologicalSpace B] {V : B → Type*}
    [∀ b, AddCommMonoid (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
    (o : VectorBundleOrientation ℂ V (Fin 2)) (b₀ : B) :
    ∃ t : Set B, IsOpen t ∧ b₀ ∈ t ∧ ∃ σ : ℂ ≃L[ℝ] ℂ,
      ∀ b (hb : b ∈ (trivializationAt ℂ V b₀).baseSet), b ∈ t →
        Complex.orientation.map (Fin 2)
          (σ.trans ((trivializationAt ℂ V b₀).continuousLinearEquivAt ℝ b hb).symm).toLinearEquiv =
            o b := by
  set e := trivializationAt ℂ V b₀
  have hb₀ : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  obtain ⟨t, ht, hto, hb₀t⟩ :=
    eventually_nhds_iff.1 (o.eventually_mapOrientation_eq (by simp) e hb₀)
  -- The orientation read in `e` at `b₀` is `±Complex.orientation`, the image of
  -- `Complex.orientation` by the identity or by conjugation.
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ ≃L[ℝ] ℂ,
      Complex.orientation.map (Fin 2) σ.toLinearEquiv = e.mapOrientation (Fin 2) hb₀ (o b₀) := by
    rcases Orientation.eq_or_eq_neg (e.mapOrientation (Fin 2) hb₀ (o b₀)) Complex.orientation
      (by simp) with h | h <;> rw [h]
    · refine ⟨ContinuousLinearEquiv.refl ℝ ℂ, ?_⟩
      rw [show (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv = LinearEquiv.refl ℝ ℂ from
        LinearEquiv.ext fun _ ↦ by simp, Orientation.map_refl]
      rfl
    · refine ⟨Complex.conjCLE, ?_⟩
      rw [Complex.conjCLE_toLinearEquiv]
      exact (Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 (by
        rw [Complex.det_conjAe]
        norm_num)
  refine ⟨t, hto, hb₀t, σ, fun b hb hbt ↦ ?_⟩
  have h1 := ht b hbt hb
  rw [← hσ] at h1
  have hLb : (σ.trans (e.continuousLinearEquivAt ℝ b hb).symm).toLinearEquiv =
      σ.toLinearEquiv.trans (e.linearEquivAt ℝ b hb).symm :=
    LinearEquiv.ext fun ξ ↦ by simp [Trivialization.linearEquivAt_symm_apply]
  rw [hLb, Orientation.map_trans, ← h1, Trivialization.mapOrientation_apply,
    Orientation.map_symm_map]

/-- **The derivative of a fibre coordinate along vertical vectors.** Let `Φ` be a map from the
total space of a vector bundle into `X` and `ν : X → ℂ` a function such that `ν ∘ Φ` restricts to
a linear map `Λ` on the fibre over `b`. Then `dν` sends the image under `dΦ` of the vertical vector
`w` at the zero vector over `b` to `Λ w`. -/
private theorem mvfderiv_mfderiv_zeroSectionTangentEquiv_symm {EB HB B F : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*} [∀ b, AddCommMonoid (V b)]
    [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V] {Φ : TotalSpace F V → X} {ν : X → ℂ} {b : B}
    (hΦ : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) I Φ (zeroSection F V b))
    (hν : MDifferentiableAt I 𝓘(ℝ, ℂ) ν (Φ (zeroSection F V b)))
    (hνΦ : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℂ) (ν ∘ Φ) (zeroSection F V b))
    (Λ : V b →ₗ[ℝ] ℂ) (hΛ : ∀ w, ν (Φ ⟨b, w⟩) = Λ w) (w : V b) :
    mvfderiv I ν (Φ (zeroSection F V b)) (mfderiv (IB.prod 𝓘(ℝ, F)) I Φ (zeroSection F V b)
      ((Bundle.zeroSectionTangentEquiv (I := IB) b).symm (0, w))) = Λ w := by
  have hcd : MDifferentiableAt 𝓘(ℝ) (IB.prod 𝓘(ℝ, F))
      (fun t : ℝ ↦ (⟨b, t • w⟩ : TotalSpace F V)) 0 := by
    simpa only [one_smul] using (TotalSpace.hasMFDerivAt_smul_curve (IB := IB)
      (⟨b, w⟩ : TotalSpace F V) (hasDerivAt_id' (0 : ℝ))).mdifferentiableAt
  have hc0 : (⟨b, (0 : ℝ) • w⟩ : TotalSpace F V) = zeroSection F V b := by
    rw [zero_smul]
    rfl
  -- Along the scalar line through `w`, `ν ∘ Φ` is `t ↦ t • Λ w`.
  have hline : (ν ∘ Φ) ∘ (fun t : ℝ ↦ (⟨b, t • w⟩ : TotalSpace F V)) = fun t ↦ t • Λ w :=
    funext fun t ↦ by simp only [Function.comp_apply, hΛ, map_smul]
  have hd : HasFDerivAt (fun t : ℝ ↦ t • Λ w) ((ContinuousLinearMap.id ℝ ℝ).smulRight (Λ w)) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const _
  rw [← mvfderiv_comp_apply _ hν hΦ, Bundle.zeroSectionTangentEquiv_symm_inr]
  refine (mvfderiv_comp_apply_of_eq (0 : ℝ) hνΦ hcd hc0 (1 : ℝ)).symm.trans ?_
  rw [hline, mvfderiv_eq_fderiv, hd.fderiv]
  -- `NormedSpace.fromTangentSpace 0` is the identity of `ℝ`.
  exact one_smul ℝ (Λ w)

/-- **A function vanishing along an embedding differentiates through normal classes.** If `ν`
vanishes along a smooth embedding `f` near `x`, its derivative at `f x` takes the same value on
tangent vectors with the same normal class. -/
private theorem mvfderiv_eq_of_normalClass_eq {E' H' M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] {k : ℕ∞ω} (f : SmoothEmbedding I' I k M X) (hk : k ≠ 0) {ν : X → ℂ}
    {x : M} (hν : MDifferentiableAt I 𝓘(ℝ, ℂ) ν (f x)) (hf : MDifferentiableAt I' I f x)
    (hν₀ : ∀ᶠ a in 𝓝 x, ν (f a) = 0) {w w' : TangentSpace I (f x)}
    (h : f.isImmersion.normalClass x hk w = f.isImmersion.normalClass x hk w') :
    mvfderiv I ν (f x) w = mvfderiv I ν (f x) w' := by
  obtain ⟨τ, hτ⟩ := LinearMap.mem_range.1 ((f.isImmersion.normalClass_eq_iff x hk _ _).1 h)
  have hd0 : HasMFDerivAt I' 𝓘(ℝ, ℂ) (ν ∘ f) x 0 :=
    (hasMFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hν₀
  have hτ0 : mvfderiv I ν (f x) (mfderiv I' I f x τ) = 0 := by
    rw [← mvfderiv_comp_apply x hν hf τ]
    simp [mvfderiv, hd0.mfderiv]
  have hτ' : mfderiv I' I f x τ = w - w' := hτ
  rw [hτ', map_sub] at hτ0
  exact sub_eq_zero.1 hτ0

/-! ### Positivity through a frame coordinate -/

variable [I.Boundaryless] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}

/-- **Positivity through the coordinate of a trivialization.** Let `Φ` be a tube around
`f : B → X` on a bundle with fibre `ℂ` and orientation `oF`, and let `g : S → X` be
pseudoholomorphic, meeting `f(B)` at an isolated point `z` of `g⁻¹(f(B))`, with `g z = f a₀`.
Read the tube near `a₀` through the trivialization `e` at `a₀` composed with `σ`, which carries
`Complex.orientation` to `oF` near `a₀`, so that `ν = σ⁻¹ ∘ pr₂ ∘ e ∘ Φ⁻¹` is a normal coordinate.
If the core is traced near `f a₀` by an immersed pseudoholomorphic curve `u₀` along which `ν`
vanishes, and `dν` orients the normal directions like `J`, the local evaluation of the Thom class
of `oF` along `g` at `z` is positive. -/
private theorem localEval_pos_of_trivialization (hE : finrank ℝ E = 4) {B : Type}
    [TopologicalSpace B] {F : B → Type} [TopologicalSpace (TotalSpace ℂ F)]
    [∀ b, AddCommMonoid (F b)] [∀ b, Module ℝ (F b)] [∀ b, TopologicalSpace (F b)]
    [FiberBundle ℂ F] [VectorBundle ℝ ℂ F] [Nonempty (TotalSpace ℂ F)]
    (oF : VectorBundleOrientation ℂ F (Fin 2)) {f : C(B, X)} {Φ : C(TotalSpace ℂ F, X)}
    (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection ℂ F b) = f b) (hf : IsClosed (range f))
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
    (g : C(S, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) {z : S}
    (hz : ∀ᶠ x in 𝓝[≠] z, g x ∉ range f) {a₀ : B} (ha₀ : f a₀ = g z) {t : Set B}
    (hto : IsOpen t) (ha₀t : a₀ ∈ t) {σ : ℂ ≃L[ℝ] ℂ}
    (hσ : ∀ b (hb : b ∈ (trivializationAt ℂ F a₀).baseSet), b ∈ t →
      Complex.orientation.map (Fin 2)
        (σ.trans ((trivializationAt ℂ F a₀).continuousLinearEquivAt ℝ b hb).symm).toLinearEquiv =
          oF b)
    {ν : X → ℂ}
    (hνdef : ∀ y,
      ν y = σ.symm ((trivializationAt ℂ F a₀) ((hΦ.toOpenPartialHomeomorph Φ).symm y)).2)
    {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) ∞ S₀] {u₀ : S₀ → X}
    (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 2 u₀) (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀)
    {s₀ : S₀} (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ s₀ ≠ 0) (hs₀ : u₀ s₀ = g z)
    (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ s₀)) (hν₀ : ∀ᶠ s in 𝓝 s₀, ν (u₀ s) = 0)
    {n : TangentSpace I (u₀ s₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ s₀) n) * mvfderiv I ν (u₀ s₀) (J (u₀ s₀) n)).im) :
    0 < ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ F hΦ
        hΦf hf 2).inv (oF.thomClass Complex.finrank_real_complex)) g z).down := by
  set e := trivializationAt ℂ F a₀
  set ι : X → TotalSpace ℂ F := ⇑(hΦ.toOpenPartialHomeomorph Φ).symm
  have hι : ∀ w, ι (Φ w) = w := fun w ↦ hΦ.toOpenPartialHomeomorph_left_inv
  -- The open set `U` around `z` on which `g` meets `f(B)` only at `z` and lifts through `Φ` to the
  -- part of the tube over `t`.
  obtain ⟨V, hVz, hVo, hzV⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hz)
  set W₀ : Set (TotalSpace ℂ F) := TotalSpace.proj ⁻¹' (t ∩ e.baseSet)
  have hW₀ : IsOpen W₀ := (hto.inter e.open_baseSet).preimage (FiberBundle.continuous_proj ℂ F)
  let U : TopologicalSpace.Opens S :=
    ⟨V ∩ g ⁻¹' (Φ '' W₀), hVo.inter ((hΦ.isOpenMap _ hW₀).preimage g.continuous)⟩
  have hzU : z ∈ U := ⟨hzV, zeroSection ℂ F a₀,
    (show a₀ ∈ t ∩ e.baseSet from ⟨ha₀t, FiberBundle.mem_baseSet_trivializationAt' a₀⟩),
    by rw [hΦf, ha₀]⟩
  have hUz : ∀ x ∈ U, g x ∈ range f → x = z := fun x hx hgx ↦
    by_contra fun hxz ↦ hVz x hx.1 hxz hgx
  have hιW : ∀ x : U, ι (g x) ∈ W₀ ∧ Φ (ι (g x)) = g x := by
    intro x
    obtain ⟨w, hw, hwx⟩ := x.property.2
    rw [← hwx, hι]
    exact ⟨hw, rfl⟩
  let h : C(U, TotalSpace ℂ F) := ⟨fun x ↦ ι (g x),
    (hΦ.toOpenPartialHomeomorph Φ).continuousOn_symm.comp_continuous
      (g.continuous.comp continuous_subtypeVal) fun x ↦ by
        rw [hΦ.toOpenPartialHomeomorph_target]
        exact ⟨_, (hιW x).2⟩⟩
  -- The frame `φ` of the fibres along the lift, and the coordinate `c` of the lift in it.
  let φ : ∀ x : U, ℂ ≃L[ℝ] F (h x).proj := fun x ↦
    σ.trans (e.continuousLinearEquivAt ℝ _ (hιW x).1.2).symm
  have hφ : Continuous fun q : U × ℂ ↦ TotalSpace.mk' ℂ (h q.1).proj (φ q.1 q.2) :=
    e.continuousOn_symm.comp_continuous
      (((FiberBundle.continuous_proj ℂ F).comp (h.continuous.comp continuous_fst)).prodMk
        (σ.continuous.comp continuous_snd)) fun q ↦ ⟨(hιW q.1).1.2, mem_univ _⟩
  let c : C(U, ℂ) := ⟨fun x ↦ σ.symm (e (h x)).2, σ.symm.continuous.comp
    (e.continuousOn.comp_continuous h.continuous fun x ↦ e.mem_source.2 (hιW x).1.2).snd⟩
  -- `φ x (c x)` is by definition `e.symm _ (σ (σ⁻¹ (e (h x)).2))`.
  have hc : ∀ x, φ x (c x) = (h x).snd := fun x ↦
    (congrArg (e.symm (h x).proj) (σ.apply_symm_apply _)).trans
      (e.symm_proj_apply (h x) (hιW x).1.2)
  exact localEval_tubeCohomologyIso_inv_thomClass_pos_of_isPseudoholomorphic hE oF hΦ hΦf hf g hg
    hJg ⟨a₀, ha₀⟩ U hzU hUz h (fun x ↦ (hιW x).2) φ hφ
    (fun x ↦ hσ _ (hιW x).1.2 (hιW x).1.1) c hc hu₀ hJu₀ hdu₀ hs₀.symm hν hν₀ hn
    (Eventually.of_forall fun x ↦ (hνdef (g x)).symm)

namespace EmbeddedPseudoholomorphicCurve

variable [FiniteDimensional ℝ E] [T2Space X]

/-- The parametrizing Riemann surface of a curve, as a real smooth surface. -/
local instance (C : EmbeddedPseudoholomorphicCurve J) : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier :=
  IsManifold.restrictScalars ℝ C.isManifold

private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-- **The normal coordinate of an embedded curve is oriented like `J`.** Let `σ` compose with the
inverse of the trivialization at `a₀` of the normal bundle of `C` to a frame carrying
`Complex.orientation` to the complex orientation of `N_C` at `a₀`, and let `ν : X → ℂ` vanish
along `C` near `a₀` and read the normal tube as `σ⁻¹ ∘ pr₂ ∘ e`. Then, for the image `n` of a
vertical vector, `Im (conj (dν n) * dν (J n)) > 0`. -/
private theorem exists_im_conj_mul_pos [SecondCountableTopology X]
    (C : EmbeddedPseudoholomorphicCurve J) (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ)
    (hJ : ∀ x, MapsTo (J (C.toSmoothEmbedding x))
      (C.toSmoothEmbedding.isImmersion.tangentRange x infty_ne_zero)
      (C.toSmoothEmbedding.isImmersion.tangentRange x infty_ne_zero))
    (a₀ : C.carrier) {σ : ℂ ≃L[ℝ] ℂ} {ν : X → ℂ} :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle infty_ne_zero hdim
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle infty_ne_zero hdim
    ∀ (ha₀ : a₀ ∈ (trivializationAt ℂ
        (fun x ↦ C.toSmoothEmbedding.isImmersion.NormalSpace x infty_ne_zero) a₀).baseSet),
      Complex.orientation.map (Fin 2) (σ.trans (Trivialization.continuousLinearEquivAt ℝ
        (trivializationAt ℂ (fun x ↦ C.toSmoothEmbedding.isImmersion.NormalSpace x infty_ne_zero)
          a₀) a₀ ha₀).symm).toLinearEquiv =
        (C.toSmoothEmbedding.normalComplexStructure infty_ne_zero J hdim hJ).orientation
          Complex.finrank_real_complex a₀ →
      MDifferentiableAt I 𝓘(ℝ, ℂ) ν (C.toSmoothEmbedding a₀) →
      (∀ᶠ a in 𝓝 a₀, ν (C.toSmoothEmbedding a) = 0) →
      (∀ w, ν (C.toSmoothEmbedding.tube hdim w) = σ.symm ((trivializationAt ℂ
        (fun x ↦ C.toSmoothEmbedding.isImmersion.NormalSpace x infty_ne_zero) a₀) w).2) →
      ∃ n : TangentSpace I (C.toSmoothEmbedding a₀),
        0 < (conj (mvfderiv I ν (C.toSmoothEmbedding a₀) n) *
          mvfderiv I ν (C.toSmoothEmbedding a₀) (J (C.toSmoothEmbedding a₀) n)).im := by
  intro ha₀e horient hνd hν₀ hνΦ
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  set Fb : C.carrier → Type := fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero
  set JN := f.normalComplexStructure infty_ne_zero J hdim hJ
  set e := trivializationAt ℂ Fb a₀
  set Φ := f.tube hdim
  set L₀ := σ.trans (e.continuousLinearEquivAt ℝ a₀ ha₀e).symm
  have hp : Φ (zeroSection ℂ Fb a₀) = f a₀ := f.tube_zeroSection hdim a₀
  have hΦd : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ (zeroSection ℂ Fb a₀) :=
    ((f.contMDiff_tube hdim) _).mdifferentiableAt (by simp)
  -- On the image of a vertical vector `w`, `dν` is the coordinate `L₀⁻¹ w` of `w`.
  have hvert : ∀ w : Fb a₀, mvfderiv I ν (f a₀)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ (zeroSection ℂ Fb a₀)
        ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) a₀).symm (0, w))) = L₀.symm w := by
    intro w
    rw [← hp]
    -- `L₀⁻¹ w` is by definition `σ⁻¹` of the coordinate of `w` in `e`.
    exact mvfderiv_mfderiv_zeroSectionTangentEquiv_symm hΦd (hp ▸ hνd)
      ((hp ▸ hνd).comp _ hΦd) L₀.symm.toLinearMap (fun w ↦ hνΦ ⟨a₀, w⟩) w
  -- `J n` and the image `m` of `J_N v` have the same normal class, so `dν (J n) = L₀⁻¹ (J_N v)`.
  obtain ⟨r, -, hrv⟩ := f.exists_pos_normalClass_mfderiv_tube hdim
  set v : Fb a₀ := L₀ 1
  set n : TangentSpace I (f a₀) := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ (zeroSection ℂ Fb a₀)
    ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) a₀).symm (0, v))
  set m : TangentSpace I (f a₀) := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ (zeroSection ℂ Fb a₀)
    ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) a₀).symm (0, JN a₀ v))
  have hnorm : f.isImmersion.normalClass a₀ infty_ne_zero (J (f a₀) n) =
      f.isImmersion.normalClass a₀ infty_ne_zero m := by
    refine (SmoothEmbedding.normalComplexStructureAt_normalClass (hJ a₀) n).symm.trans ?_
    rw [(hrv a₀ v : f.isImmersion.normalClass a₀ infty_ne_zero n = r a₀ • v), map_smul,
      (hrv a₀ (JN a₀ v) : f.isImmersion.normalClass a₀ infty_ne_zero m = r a₀ • JN a₀ v),
      SmoothEmbedding.normalComplexStructure_apply]
  have hJn : mvfderiv I ν (f a₀) (J (f a₀) n) = L₀.symm (JN a₀ v) :=
    (mvfderiv_eq_of_normalClass_eq f infty_ne_zero hνd
      (f.contMDiff.mdifferentiableAt (by simp)) hν₀ hnorm).trans (hvert (JN a₀ v))
  have hk : finrank ℝ (Fb a₀) = 2 :=
    (VectorBundle.finrank_eq ℝ ℂ Fb a₀).trans Complex.finrank_real_complex
  -- `L₀⁻¹` carries the complex orientation of `N_C` at `a₀` to `Complex.orientation`.
  have h4 := (AlmostComplexStructure.map_orientation_eq_complex_orientation_iff
    (JN.almostComplexStructureAt a₀) hk L₀.symm.toLinearEquiv
    ((map_ne_zero_iff _ L₀.injective).2 one_ne_zero)).1 (by
      rw [← JN.orientation_apply Complex.finrank_real_complex a₀, ← horient,
        ContinuousLinearEquiv.toLinearEquiv_symm, Orientation.map_symm_map])
  refine ⟨n, ?_⟩
  rw [(hvert v).trans (L₀.symm_apply_apply 1), hJn]
  simpa [v, Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply] using h4

/-- **Local intersection numbers with the normal tube of an embedded curve are positive.** Let
`g : S → X` be a pseudoholomorphic map from a Riemann surface into a four-manifold, meeting the
embedded curve `C` at an isolated point `z` of `g⁻¹(C)`. The local evaluation along `g` at `z` of
the Thom class of the complex orientation of the normal bundle of `C`, extended through the normal
tube of `C`, is positive. -/
private theorem localEval_normalTube_pos (hE : finrank ℝ E = 4)
    (C : EmbeddedPseudoholomorphicCurve J)
    (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ)
    (hJ : ∀ x, MapsTo (J (C.toSmoothEmbedding x))
      (C.toSmoothEmbedding.isImmersion.tangentRange x infty_ne_zero)
      (C.toSmoothEmbedding.isImmersion.tangentRange x infty_ne_zero))
    [SecondCountableTopology X] {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S]
    (g : C(S, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) {z : S}
    (hgz : g z ∈ range C.toContinuousMap) (hz : ∀ᶠ x in 𝓝[≠] z, g x ∉ range C.toContinuousMap) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle infty_ne_zero hdim
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle infty_ne_zero hdim
    ∀ hΦf : ∀ b, C.toSmoothEmbedding.tube hdim
        (zeroSection ℂ (fun x ↦ C.toSmoothEmbedding.isImmersion.NormalSpace x infty_ne_zero) b) =
          C.toContinuousMap b,
    0 < ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ _
        (C.toSmoothEmbedding.isOpenEmbedding_tube hdim) hΦf
        (isCompact_range C.toContinuousMap.continuous).isClosed 2).inv
        (((C.toSmoothEmbedding.normalComplexStructure infty_ne_zero J hdim hJ).orientation
          Complex.finrank_real_complex).thomClass Complex.finrank_real_complex)) g z).down := by
  intro hΦf
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  have : IsManifold 𝓘(ℝ, ℂ) (∞ + 1) C.carrier := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier)
  have : IsManifold I (∞ + 1) X := by simpa using (inferInstance : IsManifold I ∞ X)
  let := f.normalSpaceContMDiffVectorBundle (m := ∞) infty_ne_zero (by simp) hdim
  set Fb : C.carrier → Type := fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero
  set oF := (f.normalComplexStructure infty_ne_zero J hdim hJ).orientation
    Complex.finrank_real_complex
  set Φ := f.tube hdim
  have hΦ : IsOpenEmbedding Φ := f.isOpenEmbedding_tube hdim
  obtain ⟨a₀, ha₀⟩ := hgz
  have : Nonempty (TotalSpace ℂ Fb) := ⟨zeroSection ℂ Fb a₀⟩
  set e := trivializationAt ℂ Fb a₀
  have ha₀e : a₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' a₀
  obtain ⟨t, hto, ha₀t, σ, hσ⟩ := exists_isOpen_map_orientation oF a₀
  -- The normal coordinate `ν = σ⁻¹ ∘ pr₂ ∘ e ∘ Φ⁻¹` is smooth at `C a₀` and vanishes along `C`.
  set ν : X → ℂ := fun y ↦ σ.symm (e ((hΦ.toOpenPartialHomeomorph Φ).symm y)).2
  have hνΦ : ∀ w, ν (Φ w) = σ.symm (e w).2 := fun w ↦ by
    simp only [ν, hΦ.toOpenPartialHomeomorph_left_inv]
  -- On the open image `W` of the tube, `Φ⁻¹` is the inverse of a diffeomorphism `Ψ`.
  obtain ⟨W, Ψ, hΨ⟩ := f.exists_diffeomorph_eq_tube hdim
  have hpW : Φ (zeroSection ℂ Fb a₀) ∈ W := by rw [← hΨ]; exact (Ψ _).property
  have hιΨ : (fun y : W ↦ (hΦ.toOpenPartialHomeomorph Φ).symm y) = fun y ↦ Ψ.symm y :=
    funext fun y ↦ by
      rw [← Ψ.apply_symm_apply y, hΨ, hΦ.toOpenPartialHomeomorph_left_inv, Ψ.symm_apply_apply]
  have hι : ContMDiffAt I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (hΦ.toOpenPartialHomeomorph Φ).symm
      (Φ (zeroSection ℂ Fb a₀)) := by
    have : ContMDiffAt I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun y : W ↦ (hΦ.toOpenPartialHomeomorph Φ).symm y) ⟨_, hpW⟩ := by
      rw [hιΨ]
      exact Ψ.symm.contMDiff.contMDiffAt
    exact contMDiffAt_subtype_iff.1 this
  have hν : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ ν (f a₀) := by
    rw [← f.tube_zeroSection hdim a₀]
    exact σ.symm.contDiff.contMDiff.contMDiffAt.comp _ (contMDiffAt_snd.comp _
      ((e.contMDiffAt (e.mem_source.2 ha₀e)).comp_of_eq hι hΦ.toOpenPartialHomeomorph_left_inv))
  have hν₀ : ∀ᶠ a in 𝓝 a₀, ν (f a) = 0 := by
    filter_upwards [e.open_baseSet.mem_nhds ha₀e] with a ha
    rw [← f.tube_zeroSection hdim a, hνΦ, Trivialization.zeroSection (R := ℝ) e ha, map_zero]
  obtain ⟨n, hn⟩ := exists_im_conj_mul_pos C hdim hJ a₀ ha₀e (hσ a₀ ha₀e ha₀t)
    (hν.mdifferentiableAt (by simp)) hν₀ hνΦ
  exact localEval_pos_of_trivialization hE oF hΦ hΦf
    (isCompact_range C.toContinuousMap.continuous).isClosed g hg hJg hz ha₀ hto ha₀t hσ
    (fun _ ↦ rfl) (f.contMDiff.of_le (by simp)) C.isPseudoholomorphic_toSmoothEmbedding
    (by rw [C.coe_toSmoothEmbedding]; exact C.mfderiv_ne_zero a₀)
    ((congrFun C.coe_toSmoothEmbedding a₀).trans ((congrFun C.coe_toContinuousMap a₀).symm.trans
      ha₀)) (hν.of_le (by simp)) hν₀ hn

/-- Embedded curves with distinct images meet in finitely many points, and `D` maps finitely many
points into the image of `C`. -/
private theorem finite_preimage_range (C D : EmbeddedPseudoholomorphicCurve J)
    (hCD : range C.toFun ≠ range D.toFun) : (D.toFun ⁻¹' range C.toFun).Finite := by
  have h := (C.finite_inter_range_or_range_eq D).resolve_right hCD
  rw [← preimage_inter_range]
  exact (h.preimage D.injective.injOn)

section Compact

variable [CompactSpace X]

/-- **Embedded curves meet in at most `|[C] · [D]|` points.** On a closed oriented four-manifold
with an almost complex structure, two embedded pseudoholomorphic curves with distinct images meet
in at most `|[C] · [D]|` points. -/
theorem ncard_range_inter_range_le_abs_intersectionForm_homologyClass
    (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)
    (C D : EmbeddedPseudoholomorphicCurve J)
    (hCD : range C.toFun ≠ range D.toFun) :
    ((range C.toFun ∩ range D.toFun).ncard : ℤ) ≤
      |o.intersectionForm hE rfl C.homologyClass D.homologyClass| := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  have hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x infty_ne_zero)
      (f.isImmersion.tangentRange x infty_ne_zero) := fun x ↦
    SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt infty_ne_zero
      (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x)
  have hΦf : ∀ b, f.tube hdim (zeroSection ℂ (fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero)
      b) = C.toContinuousMap b := fun b ↦
    (f.tube_zeroSection hdim b).trans
      ((congrFun C.coe_toSmoothEmbedding b).trans (congrFun C.coe_toContinuousMap b).symm)
  have hZ : (D.toContinuousMap ⁻¹' range C.toContinuousMap).Finite := by
    rw [coe_toContinuousMap, coe_toContinuousMap]
    exact finite_preimage_range C D hCD
  -- `z` is an isolated point of the finite set `D⁻¹(C)`.
  have hiso : ∀ z, ∀ᶠ x in 𝓝[≠] z, D.toContinuousMap x ∉ range C.toContinuousMap := fun z ↦ by
    filter_upwards [nhdsWithin_le_nhds ((hZ.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds
      (by simp)), self_mem_nhdsWithin] with x hx hxz using fun h ↦ hx ⟨h, hxz⟩
  have hcard := card_le_abs_intersectionForm_mapFundamentalClass o hE
    (f.isOpenEmbedding_tube hdim) hΦf (isCompact_range C.toContinuousMap.continuous).isClosed
    D.toContinuousMap (complexHomologicalOrientation C.carrier) Complex.finrank_real_complex
    (complexHomologicalOrientation D.carrier) Complex.finrank_real_complex
    Complex.finrank_real_complex rfl C.uliftIntHomologyIso_homologyClass hZ
    (((f.normalComplexStructure infty_ne_zero J hdim hJ).orientation
      Complex.finrank_real_complex).isThomClass_thomClass Complex.finrank_real_complex)
    fun z hz ↦ localEval_normalTube_pos hE C hdim hJ D.toContinuousMap
      (by rw [coe_toContinuousMap]; exact D.contMDiff.of_le (by simp))
      (by rw [coe_toContinuousMap]; exact D.isPseudoholomorphic) hz (hiso z) hΦf
  rw [← homologyClass_def, ← Set.ncard_eq_toFinset_card _ hZ, coe_toContinuousMap,
    coe_toContinuousMap] at hcard
  -- `D` is injective, so it maps `D⁻¹(C)` bijectively onto the intersection.
  rwa [inter_comm, ← image_preimage_eq_range_inter, ncard_image_of_injective _ D.injective]

/-- **Embedded curves with intersection number zero are disjoint.** On a closed oriented
four-manifold with an almost complex structure, two embedded pseudoholomorphic curves with
distinct images and `[C] · [D] = 0` do not meet. -/
theorem disjoint_range_of_intersectionForm_homologyClass_eq_zero_of_range_ne
    (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)
    (C D : EmbeddedPseudoholomorphicCurve J)
    (hCD : range C.toFun ≠ range D.toFun)
    (h0 : o.intersectionForm hE rfl C.homologyClass D.homologyClass = 0) :
    Disjoint (range C.toFun) (range D.toFun) := by
  have h := C.ncard_range_inter_range_le_abs_intersectionForm_homologyClass o hE D hCD
  rw [h0, abs_zero, Nat.cast_nonpos,
    ncard_eq_zero ((C.finite_inter_range_or_range_eq D).resolve_right hCD)] at h
  exact disjoint_iff_inter_eq_empty.2 h

end Compact

end EmbeddedPseudoholomorphicCurve

namespace HomologicalOrientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)

/-- **Distinct embedded pseudoholomorphic images are disjoint exactly when their intersection
number vanishes**, on a closed oriented four-manifold with an almost complex structure. -/
theorem intersectionForm_embeddedCurveClass_eq_zero_iff_disjoint {S T : Set X}
    (hS : IsEmbeddedPseudoholomorphicImage J S) (hT : IsEmbeddedPseudoholomorphicImage J T)
    (hST : S ≠ T) :
    o.intersectionForm hE rfl (embeddedCurveClass J S) (embeddedCurveClass J T) = 0 ↔
      Disjoint S T := by
  refine ⟨fun h0 ↦ ?_, o.intersectionForm_embeddedCurveClass_eq_zero_of_disjoint hE rfl⟩
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  obtain ⟨D, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hT
  rw [embeddedCurveClass_range, embeddedCurveClass_range] at h0
  exact C.disjoint_range_of_intersectionForm_homologyClass_eq_zero_of_range_ne o hE D hST h0

/-- **Embedded images on a square-zero ray are pairwise disjoint.** On a closed oriented
four-manifold with an almost complex structure, embedded pseudoholomorphic images whose classes
are multiples `m S • A₀` of one class `A₀` with `A₀ · A₀ = 0` are pairwise disjoint. These are the
tori on a square-zero homology ray in Taubes's count, which are thus pairwise compatible
configuration candidates. -/
theorem pairwise_disjoint_of_embeddedCurveClass_eq_nsmul {T : Set (Set X)}
    (hT : ∀ S ∈ T, IsEmbeddedPseudoholomorphicImage J S) {A₀ : secondHomology X}
    (hA₀ : o.intersectionForm hE rfl A₀ A₀ = 0) {m : Set X → ℕ}
    (hcls : ∀ S ∈ T, embeddedCurveClass J S = m S • A₀) : T.Pairwise Disjoint :=
  (o.intersectionForm hE rfl).pairwise_of_apply_self_eq_zero hA₀ hcls fun S hS S' hS' hSS' h0 ↦
    (o.intersectionForm_embeddedCurveClass_eq_zero_iff_disjoint hE (hT S hS) (hT S' hS')
      hSS').1 h0

end HomologicalOrientation

end TauCeti
