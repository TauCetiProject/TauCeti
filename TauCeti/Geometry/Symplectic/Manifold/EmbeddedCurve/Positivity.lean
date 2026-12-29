/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.SelfIntersection
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Intersection
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.Tube
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Geometry.Manifold.Immersion.NormalSpace.MVFDeriv
import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection.MVFDeriv
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.RiemannSurface
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Coincidence
import TauCeti.Geometry.Symplectic.Orientation.Plane
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Topology.VectorBundle.Complex.EulerClass
import TauCeti.Topology.VectorBundle.Complex.Orientation
import TauCeti.Topology.VectorBundle.Orientation.ComplexFiber

/-!
# Positivity of intersections of embedded pseudoholomorphic curves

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
`Complex.orientation` to the complex orientation of `N_C`
(`TauCeti.VectorBundleOrientation.exists_isOpen_map_orientation`). It is smooth because the tube
is a diffeomorphism onto its open image (`TauCeti.SmoothEmbedding.exists_diffeomorph_eq_tube`), and
it vanishes along `C`. Its derivative is oriented like `J` because the differential of the tube
along the zero section is a positive multiple of the identity on normal classes
(`TauCeti.SmoothEmbedding.exists_pos_normalClass_mfderiv_tube`): on the image `n` of a vertical
vector `v`, `dν n` is the coordinate of `v`
(`TauCeti.Bundle.mvfderiv_mfderiv_zeroSectionTangentEquiv_symm`), and `J n` has the normal class
of the image of `J_N v`, so `dν (J n)` is the coordinate of `J_N v`
(`Manifold.IsImmersion.mvfderiv_eq_of_normalClass_eq`). The frame preserves complex orientations,
which is the positivity of `Im (conj (dν n) * dν (J n))`
(`TauCeti.AlmostComplexStructure.map_orientation_eq_complex_orientation_iff`).

When `X` is oriented by `J`, the global sign is `+`, because the normal tube of `C` is compatible
with the complex orientations of `C`, of `N_C` and of `X`
(`TauCeti.EmbeddedPseudoholomorphicCurve.`
`tubeShriek_intThomClass_normalComplexStructure_intFundamentalClass`). So `[C] · [D]` is then at
least the number of points in which `C` and `D` meet. The local argument does not use that `D` is
embedded: it applies to every `J`-holomorphic map `g : S → X` from a compact Riemann surface which
maps only finitely many points into the image of `C`, and bounds their number by `[C] · g_*[S]`.

The local intersection number at an isolated point is `1` exactly when the map is transverse to `C`
there (`TauCeti.EmbeddedPseudoholomorphicCurve.localEval_normalTube_eq_one_iff`).

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.localEval_normalTube_pos`: a pseudoholomorphic map from a
  Riemann surface meeting `C` at an isolated point has a positive local intersection number with the
  normal tube of `C` there.
* `TauCeti.EmbeddedPseudoholomorphicCurve.localEval_normalTube_eq_one_iff`: this number is `1` if
  and only if the map is transverse to `C` there.
* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `ncard_preimage_range_le_intersectionForm_mapFundamentalClass`: if `X` is oriented by `J`, a
  closed `J`-holomorphic curve `g : S → X`, possibly singular or multiply covered, which maps only
  finitely many points of `S` into `C` maps at most `[C] · g_*[S]` of them there.
* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `ncard_range_inter_range_le_intersectionForm_homologyClass`: **positivity of intersections**. If
  `X` is oriented by `J`, embedded curves with distinct images meet in at most `[C] · [D]` points.

* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `exists_forall_ncard_range_inter_range_le_mul_and_intersectionForm_homologyClass_self_eq_mul`:
  there is a sign `ε = ±1`, depending only on `C`, such that every embedded curve `D` with a
  different image meets `C` in at most `ε ([C] · [D])` points. The sign is that of the tube of
  `C`, which compares the orientations of `C`, of its normal bundle and of `X`; it does not depend
  on `D`. The same sign relates the self-intersection of `C` to its normal Chern number,
  `[C] · [C] = ε ⟨c₁(N_C), [Σ]⟩` (`TauCeti.EmbeddedPseudoholomorphicCurve.normalChernNumber`):
  the Thom class of the complex orientation of `N_C`, carried to integral coefficients
  (`TopPair.uliftIntCoeffMap`), is an integral Thom class whose Euler number on `[Σ]` is the
  normal Chern number, and the self-intersection of `C` is `ε` times this Euler number
  (`TauCeti.exists_forall_card_le_mul_intersectionForm_mapFundamentalClass_and_self_eq_mul`).
* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `ncard_range_inter_range_le_intersectionForm_homologyClass_of_self_eq`: hence, if
  `[C] · [C] = ⟨c₁(N_C), [Σ]⟩ ≠ 0`, every embedded curve `D` with a different image meets `C` in
  at most `[C] · [D]` points.
* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `ncard_range_inter_range_le_abs_intersectionForm_homologyClass`: embedded curves with distinct
  images meet in at most `|[C] · [D]|` points.
* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `disjoint_range_of_intersectionForm_homologyClass_eq_zero_of_range_ne`: if moreover
  `[C] · [D] = 0`, they are disjoint.
* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `range_eq_of_abs_intersectionForm_homologyClass_le_one`: embedded curves with `|[C] · [D]| ≤ 1`
  and two distinct common points have the same image, as two lines of `CP²` through two points do.
* `TauCeti.SmoothAlmostComplexStructure.ncard_inter_le_intersectionForm_embeddedCurveClass`: if `X`
  is oriented by `J`, distinct embedded pseudoholomorphic images `S` and `T` meet in at most
  `[S] · [T]` points.
* `TauCeti.SmoothAlmostComplexStructure.intersectionForm_embeddedCurveClass_nonneg`: hence, if
  `X` is oriented by `J`, distinct subsets `S` and `T` of `X` have `0 ≤ [S] · [T]` for their
  embedded curve classes.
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

/-! ### Positivity through a frame coordinate -/

variable [I.Boundaryless] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}

/-- **Positivity through the coordinate of a trivialization.** Let `Φ` be a tube around
`f : B → X` on a bundle with fibre `ℂ` and orientation `oF`, and let `g : S → X` be
pseudoholomorphic, meeting `f(B)` at an isolated point `z` of `g⁻¹(f(B))`, with `g z = f a₀`.
Read the tube near `a₀` through the trivialization `e` at `a₀` composed with `σ`, which carries
`Complex.orientation` to `oF` near `a₀`, so that `ν = σ⁻¹ ∘ pr₂ ∘ e ∘ Φ⁻¹` is a normal coordinate.
If the core is traced near `f a₀` by an immersed pseudoholomorphic curve `u₀` along which `ν`
vanishes, and `dν` orients the normal directions like `J`, the local evaluation of the Thom class
of `oF` along `g` at `z` is positive, and it is `1` exactly when `g` is transverse to `u₀`. -/
private theorem localEval_pos_and_eq_one_iff_of_trivialization (hE : finrank ℝ E = 4) {B : Type}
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
    (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 1 u₀) (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀)
    {s₀ : S₀} (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ s₀ ≠ 0) (hs₀ : u₀ s₀ = g z)
    (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ s₀)) (hν₀ : ∀ᶠ s in 𝓝 s₀, ν (u₀ s) = 0)
    {n : TangentSpace I (u₀ s₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ s₀) n) * mvfderiv I ν (u₀ s₀) (J (u₀ s₀) n)).im) :
    0 < ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ F hΦ
          hΦf hf 2).inv (oF.thomClass Complex.finrank_real_complex)) g z).down ∧
      (((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ F hΦ
          hΦf hf 2).inv (oF.thomClass Complex.finrank_real_complex)) g z).down = 1 ↔
        IsCompl ((mfderiv 𝓘(ℝ, ℂ) I u₀ s₀).range : Submodule ℝ E)
          ((mfderiv 𝓘(ℝ, ℂ) I g z).range : Submodule ℝ E)) := by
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
  have hcν : ∀ᶠ x in 𝓝 (⟨z, hzU⟩ : U), c x = ν (g x) :=
    Eventually.of_forall fun x ↦ (hνdef (g x)).symm
  exact ⟨localEval_tubeCohomologyIso_inv_thomClass_pos_of_isPseudoholomorphic hE oF hΦ hΦf hf g hg
      hJg ⟨a₀, ha₀⟩ U hzU hUz h (fun x ↦ (hιW x).2) φ hφ
      (fun x ↦ hσ _ (hιW x).1.2 (hιW x).1.1) c hc hu₀ hJu₀ hdu₀ hs₀.symm hν hν₀ hn hcν,
    localEval_tubeCohomologyIso_inv_thomClass_eq_one_iff_of_isPseudoholomorphic hE oF hΦ hΦf hf g hg
      hJg ⟨a₀, ha₀⟩ U hzU hUz h (fun x ↦ (hιW x).2) φ hφ
      (fun x ↦ hσ _ (hιW x).1.2 (hιW x).1.1) c hc hu₀ hJu₀ hdu₀ hs₀.symm hν hν₀ hn hcν⟩

namespace EmbeddedPseudoholomorphicCurve

variable [FiniteDimensional ℝ E] [T2Space X]

/-- The parametrizing Riemann surface of a curve, as a real smooth surface. -/
local instance isManifoldRestrictScalarsCarrier (C : EmbeddedPseudoholomorphicCurve J) :
    IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier :=
  IsManifold.restrictScalars ℝ C.isManifold

private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-- **The normal coordinate of an embedded curve is smooth and vanishes along the curve.** Let
`ν : X → ℂ` read the normal tube of `C` as `σ⁻¹ ∘ pr₂ ∘ e`, for the trivialization `e` at `a₀` of
the normal bundle of `C` and a linear automorphism `σ` of `ℂ`. Then `ν` is smooth at `C a₀`, and
`ν ∘ C` vanishes near `a₀`. -/
private theorem contMDiffAt_and_eventually_eq_zero_of_tube [SecondCountableTopology X]
    (C : EmbeddedPseudoholomorphicCurve J) (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ)
    (a₀ : C.carrier) {σ : ℂ ≃L[ℝ] ℂ} {ν : X → ℂ} :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle infty_ne_zero hdim
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle infty_ne_zero hdim
    (∀ w, ν (C.toSmoothEmbedding.tube hdim w) = σ.symm ((trivializationAt ℂ
        (fun x ↦ C.toSmoothEmbedding.isImmersion.NormalSpace x infty_ne_zero) a₀) w).2) →
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞ ν (C.toSmoothEmbedding a₀) ∧
        ∀ᶠ a in 𝓝 a₀, ν (C.toSmoothEmbedding a) = 0 := by
  intro hνΦ
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  have : IsManifold 𝓘(ℝ, ℂ) (∞ + 1) C.carrier := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier)
  have : IsManifold I (∞ + 1) X := by simpa using (inferInstance : IsManifold I ∞ X)
  let := f.normalSpaceContMDiffVectorBundle (m := ∞) infty_ne_zero (by simp) hdim
  set Fb : C.carrier → Type := fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero
  set e := trivializationAt ℂ Fb a₀
  have ha₀e : a₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' a₀
  constructor
  · -- On the open image `W` of the tube, `ν` is `σ⁻¹ ∘ pr₂ ∘ e ∘ Ψ⁻¹` for a diffeomorphism `Ψ`.
    obtain ⟨W, Ψ, hΨ⟩ := f.exists_diffeomorph_eq_tube hdim
    have hνΨ : (fun y : W ↦ ν y) = fun y ↦ σ.symm (e (Ψ.symm y)).2 := funext fun y ↦ by
      rw [← hνΦ, ← hΨ, Ψ.apply_symm_apply]
    have h : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y : W ↦ ν y) (Ψ (zeroSection ℂ Fb a₀)) := by
      rw [hνΨ]
      exact σ.symm.contDiff.contMDiff.contMDiffAt.comp _ (contMDiffAt_snd.comp _
        ((e.contMDiffAt (e.mem_source.2 ha₀e)).comp_of_eq Ψ.symm.contMDiff.contMDiffAt
          (Ψ.symm_apply_apply _)))
    rw [← f.tube_zeroSection hdim a₀, ← hΨ]
    exact contMDiffAt_subtype_iff.1 h
  · filter_upwards [e.open_baseSet.mem_nhds ha₀e] with a ha
    rw [← f.tube_zeroSection hdim a, hνΦ, Trivialization.zeroSection (R := ℝ) e ha, map_zero]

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
    exact Bundle.mvfderiv_mfderiv_zeroSectionTangentEquiv_symm hΦd (hp ▸ hνd)
      L₀.symm.toLinearMap (fun w ↦ hνΦ ⟨a₀, w⟩) w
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
    (f.isImmersion.mvfderiv_eq_of_normalClass_eq a₀ infty_ne_zero hνd hν₀ hnorm).trans
      (hvert (JN a₀ v))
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

/-- The two theorems below on the local intersection numbers with the normal tube of an embedded
curve, whose hypotheses are stated and explained there. -/
private theorem localEval_normalTube_pos_and_eq_one_iff (hE : finrank ℝ E = 4)
    (C : EmbeddedPseudoholomorphicCurve J) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ)
    (hJ : ∀ x, MapsTo (J (C.toSmoothEmbedding x))
      (C.toSmoothEmbedding.isImmersion.tangentRange x hn)
      (C.toSmoothEmbedding.isImmersion.tangentRange x hn))
    [SecondCountableTopology X] {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S]
    (g : C(S, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) {z : S}
    (hgz : g z ∈ range C.toContinuousMap) (hz : ∀ᶠ x in 𝓝[≠] z, g x ∉ range C.toContinuousMap) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
    ∀ hΦf : ∀ b, C.toSmoothEmbedding.tube hdim
        (zeroSection ℂ (fun x ↦ C.toSmoothEmbedding.isImmersion.NormalSpace x hn) b) =
          C.toContinuousMap b,
    0 < ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ _
          (C.toSmoothEmbedding.isOpenEmbedding_tube hdim) hΦf
          (isCompact_range C.toContinuousMap.continuous).isClosed 2).inv
          (((C.toSmoothEmbedding.normalComplexStructure hn J hdim hJ).orientation
            Complex.finrank_real_complex).thomClass Complex.finrank_real_complex)) g z).down ∧
      ∀ a, C.toFun a = g z →
        (((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
          ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ _
            (C.toSmoothEmbedding.isOpenEmbedding_tube hdim) hΦf
            (isCompact_range C.toContinuousMap.continuous).isClosed 2).inv
            (((C.toSmoothEmbedding.normalComplexStructure hn J hdim hJ).orientation
              Complex.finrank_real_complex).thomClass Complex.finrank_real_complex)) g z).down = 1 ↔
          IsCompl ((mfderiv 𝓘(ℝ, ℂ) I C.toFun a).range : Submodule ℝ E)
            ((mfderiv 𝓘(ℝ, ℂ) I g z).range : Submodule ℝ E)) := by
  intro hΦf
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  set Fb : C.carrier → Type := fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero
  set oF := (f.normalComplexStructure infty_ne_zero J hdim hJ).orientation
    Complex.finrank_real_complex
  set Φ := f.tube hdim
  have hΦ : IsOpenEmbedding Φ := f.isOpenEmbedding_tube hdim
  obtain ⟨a₀, ha₀⟩ := hgz
  have : Nonempty (TotalSpace ℂ Fb) := ⟨zeroSection ℂ Fb a₀⟩
  set e := trivializationAt ℂ Fb a₀
  have ha₀e : a₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' a₀
  obtain ⟨t, hto, ha₀t, σ, hσ⟩ := oF.exists_isOpen_map_orientation a₀
  -- The normal coordinate `ν = σ⁻¹ ∘ pr₂ ∘ e ∘ Φ⁻¹` is smooth at `C a₀` and vanishes along `C`.
  set ν : X → ℂ := fun y ↦ σ.symm (e ((hΦ.toOpenPartialHomeomorph Φ).symm y)).2
  have hνΦ : ∀ w, ν (Φ w) = σ.symm (e w).2 := fun w ↦ by
    simp only [ν, hΦ.toOpenPartialHomeomorph_left_inv]
  obtain ⟨hν, hν₀⟩ := contMDiffAt_and_eventually_eq_zero_of_tube C hdim a₀ hνΦ
  obtain ⟨n, hn⟩ := exists_im_conj_mul_pos C hdim hJ a₀ ha₀e (hσ a₀ ha₀e ha₀t)
    (hν.mdifferentiableAt (by simp)) hν₀ hνΦ
  obtain ⟨hpos, hone⟩ := localEval_pos_and_eq_one_iff_of_trivialization hE oF hΦ hΦf
    (isCompact_range C.toContinuousMap.continuous).isClosed g hg hJg hz ha₀ hto ha₀t hσ
    (fun _ ↦ rfl) (f.contMDiff.of_le (by simp)) C.isPseudoholomorphic_toSmoothEmbedding
    (by rw [C.coe_toSmoothEmbedding]; exact C.mfderiv_ne_zero a₀)
    ((congrFun C.coe_toSmoothEmbedding a₀).trans ((congrFun C.coe_toContinuousMap a₀).symm.trans
      ha₀)) (hν.of_le (by simp)) hν₀ hn
  refine ⟨hpos, fun a ha ↦ ?_⟩
  obtain rfl : a = a₀ := C.injective (by rw [ha, ← ha₀, C.coe_toContinuousMap])
  have hrange : ((mfderiv 𝓘(ℝ, ℂ) I f a).range : Submodule ℝ E) =
      (mfderiv 𝓘(ℝ, ℂ) I C.toFun a).range := by
    rw [C.coe_toSmoothEmbedding]
  rw [hrange] at hone
  exact hone

/-- **Local intersection numbers with the normal tube of an embedded curve are positive.** Let
`g : S → X` be a pseudoholomorphic map from a Riemann surface into a four-manifold, meeting the
embedded curve `C` at an isolated point `z` of `g⁻¹(C)`. The local evaluation along `g` at `z` of
the Thom class of the complex orientation of the normal bundle of `C`, extended through the normal
tube of `C`, is positive. -/
theorem localEval_normalTube_pos (hE : finrank ℝ E = 4)
    (C : EmbeddedPseudoholomorphicCurve J) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ)
    (hJ : ∀ x, MapsTo (J (C.toSmoothEmbedding x))
      (C.toSmoothEmbedding.isImmersion.tangentRange x hn)
      (C.toSmoothEmbedding.isImmersion.tangentRange x hn))
    [SecondCountableTopology X] {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S]
    (g : C(S, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) {z : S}
    (hgz : g z ∈ range C.toContinuousMap) (hz : ∀ᶠ x in 𝓝[≠] z, g x ∉ range C.toContinuousMap) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
    ∀ hΦf : ∀ b, C.toSmoothEmbedding.tube hdim
        (zeroSection ℂ (fun x ↦ C.toSmoothEmbedding.isImmersion.NormalSpace x hn) b) =
          C.toContinuousMap b,
    0 < ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ _
        (C.toSmoothEmbedding.isOpenEmbedding_tube hdim) hΦf
        (isCompact_range C.toContinuousMap.continuous).isClosed 2).inv
        (((C.toSmoothEmbedding.normalComplexStructure hn J hdim hJ).orientation
          Complex.finrank_real_complex).thomClass Complex.finrank_real_complex)) g z).down :=
  fun hΦf ↦ (localEval_normalTube_pos_and_eq_one_iff hE C hn hdim hJ g hg hJg hgz hz hΦf).1

/-- **The local intersection number with the normal tube of an embedded curve is `1` exactly at a
transverse intersection.** Let `g : S → X` be a pseudoholomorphic map from a Riemann surface into a
four-manifold, meeting the embedded curve `C` at an isolated point `z` of `g⁻¹(C)`, with
`g z = C a`. The local evaluation along `g` at `z` of the Thom class of the complex orientation of
the normal bundle of `C`, extended through the normal tube of `C`, is `1` if and only if the tangent
plane of `C` at `a` and the range of `dg (z)` are complementary. -/
theorem localEval_normalTube_eq_one_iff (hE : finrank ℝ E = 4)
    (C : EmbeddedPseudoholomorphicCurve J) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ)
    (hJ : ∀ x, MapsTo (J (C.toSmoothEmbedding x))
      (C.toSmoothEmbedding.isImmersion.tangentRange x hn)
      (C.toSmoothEmbedding.isImmersion.tangentRange x hn))
    [SecondCountableTopology X] {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S]
    (g : C(S, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) {z : S}
    {a : C.carrier} (hgz : C.toFun a = g z) (hz : ∀ᶠ x in 𝓝[≠] z, g x ∉ range C.toContinuousMap) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
    ∀ hΦf : ∀ b, C.toSmoothEmbedding.tube hdim
        (zeroSection ℂ (fun x ↦ C.toSmoothEmbedding.isImmersion.NormalSpace x hn) b) =
          C.toContinuousMap b,
    ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ _
        (C.toSmoothEmbedding.isOpenEmbedding_tube hdim) hΦf
        (isCompact_range C.toContinuousMap.continuous).isClosed 2).inv
        (((C.toSmoothEmbedding.normalComplexStructure hn J hdim hJ).orientation
          Complex.finrank_real_complex).thomClass Complex.finrank_real_complex)) g z).down = 1 ↔
      IsCompl ((mfderiv 𝓘(ℝ, ℂ) I C.toFun a).range : Submodule ℝ E)
        ((mfderiv 𝓘(ℝ, ℂ) I g z).range : Submodule ℝ E) :=
  fun hΦf ↦ (localEval_normalTube_pos_and_eq_one_iff hE C hn hdim hJ g hg hJg
    ⟨a, by rw [C.coe_toContinuousMap, hgz]⟩ hz hΦf).2 a hgz

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space X] in
/-- As `D` is injective, the points it maps into `C` are as many as the common points of the
images. -/
theorem ncard_preimage_range (C D : EmbeddedPseudoholomorphicCurve J) :
    (D.toContinuousMap ⁻¹' range C.toFun).ncard = (range C.toFun ∩ range D.toFun).ncard := by
  rw [coe_toContinuousMap, inter_comm, ← image_preimage_eq_range_inter,
    ncard_image_of_injective _ D.injective]

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space X] in
/-- The parametrization of an embedded curve, as a continuous map, is of class `C¹`. -/
theorem contMDiff_toContinuousMap (D : EmbeddedPseudoholomorphicCurve J) :
    ContMDiff 𝓘(ℝ, ℂ) I 1 D.toContinuousMap := by
  rw [coe_toContinuousMap]
  exact D.isImmersion.contMDiff

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space X] in
/-- The parametrization of an embedded curve, as a continuous map, is pseudoholomorphic. -/
theorem isPseudoholomorphic_toContinuousMap (D : EmbeddedPseudoholomorphicCurve J) :
    IsPseudoholomorphic (ofComplexManifold ℂ D.carrier) J D.toContinuousMap := by
  rw [coe_toContinuousMap]
  exact D.isPseudoholomorphic

/-- An embedded curve `D` with an image other than that of `C` is not contained in `C`. -/
private theorem not_range_subset_range {C D : EmbeddedPseudoholomorphicCurve J}
    (hCD : range C.toFun ≠ range D.toFun) :
    ¬range D.toContinuousMap ⊆ range C.toFun := by
  rw [coe_toContinuousMap]
  exact fun h ↦ hCD
    (D.isEmbeddedPseudoholomorphicImage.eq_of_subset C.isEmbeddedPseudoholomorphicImage h).symm

/-- **Local intersection numbers with an embedded curve are positive.** If the pseudoholomorphic
map `g` maps finitely many points into the image of the embedded curve `C`, the local evaluation
along `g`, at each of them, of the Thom class of the complex orientation of the normal bundle of
`C`, extended through the normal tube of `C`, is positive. -/
private theorem localEval_normalTube_pos_of_finite [SecondCountableTopology X]
    (hE : finrank ℝ E = 4) (C : EmbeddedPseudoholomorphicCurve J)
    (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ) {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] (g : C(S, X)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g)
    (hZ : (g ⁻¹' range C.toContinuousMap).Finite) {z : S} (hz : g z ∈ range C.toContinuousMap) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle infty_ne_zero hdim
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle infty_ne_zero hdim
    0 < ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ _
        (C.toSmoothEmbedding.isOpenEmbedding_tube hdim)
        (C.toSmoothEmbedding_tube_zeroSection infty_ne_zero hdim)
        (isCompact_range C.toContinuousMap.continuous).isClosed 2).inv
        (((C.toSmoothEmbedding.normalComplexStructure infty_ne_zero J hdim
          (C.mapsTo_tangentRange_toSmoothEmbedding infty_ne_zero)).orientation
          Complex.finrank_real_complex).thomClass Complex.finrank_real_complex)) g z).down :=
  -- The finitely many points of `g⁻¹(C)` are isolated in it.
  localEval_normalTube_pos hE C infty_ne_zero hdim
    (C.mapsTo_tangentRange_toSmoothEmbedding infty_ne_zero) g hg hJg hz
    (nhdsNE_le_cofinite z hZ.compl_mem_cofinite)
    (C.toSmoothEmbedding_tube_zeroSection infty_ne_zero hdim)

section Compact

variable [CompactSpace X]

/-- **The intersection numbers of an embedded curve with the others and its self-intersection
have one sign.** On a closed oriented four-manifold with an almost complex structure, there is a
sign `ε = ±1`, depending only on the embedded pseudoholomorphic curve `C`, such that every embedded
pseudoholomorphic curve `D` whose image differs from that of `C` meets it in at most
`ε ([C] · [D])` points, and such that `[C] · [C] = ε ⟨c₁(N_C), [Σ]⟩` for the normal Chern number
of `C` (`TauCeti.EmbeddedPseudoholomorphicCurve.normalChernNumber`). So the curves meeting `C`
have nonnegative intersection number with it as soon as its self-intersection is its normal Chern
number and this number is not zero. -/
theorem exists_forall_ncard_range_inter_range_le_mul_and_intersectionForm_homologyClass_self_eq_mul
    (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)
    (C : EmbeddedPseudoholomorphicCurve J) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (∀ D : EmbeddedPseudoholomorphicCurve J,
      range C.toFun ≠ range D.toFun →
        ((range C.toFun ∩ range D.toFun).ncard : ℤ) ≤
          ε * o.intersectionForm hE rfl C.homologyClass D.homologyClass) ∧
      o.intersectionForm hE rfl C.homologyClass C.homologyClass = ε * C.normalChernNumber hE := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  have hJ := C.mapsTo_tangentRange_toSmoothEmbedding infty_ne_zero
  have hΦf := C.toSmoothEmbedding_tube_zeroSection infty_ne_zero hdim
  -- The sign is fixed by the normal tube of `C` and the Thom class of the complex orientation.
  obtain ⟨ε, hε, hεD, hself⟩ :=
    exists_forall_card_le_mul_intersectionForm_mapFundamentalClass_and_self_eq_mul o hE
      (f.isOpenEmbedding_tube hdim) hΦf (isCompact_range C.toContinuousMap.continuous).isClosed
      (complexHomologicalOrientation C.carrier) Complex.finrank_real_complex
      Complex.finrank_real_complex rfl C.uliftIntHomologyIso_homologyClass
      (((f.normalComplexStructure infty_ne_zero J hdim hJ).orientation
        Complex.finrank_real_complex).isThomClass_thomClass Complex.finrank_real_complex)
  refine ⟨ε, hε, fun D hCD ↦ ?_, ?_⟩
  · have hZ := (C.finite_preimage_range_or_range_subset_range D.contMDiff_toContinuousMap
      D.isPseudoholomorphic_toContinuousMap).resolve_right (not_range_subset_range hCD)
    rw [← coe_toContinuousMap C] at hZ
    have hcard := hεD D.toContinuousMap (complexHomologicalOrientation D.carrier)
      Complex.finrank_real_complex hZ fun _ ↦
        localEval_normalTube_pos_of_finite hE C hdim _ D.contMDiff_toContinuousMap
          D.isPseudoholomorphic_toContinuousMap hZ
    rwa [← homologyClass_def, ← ncard_eq_toFinset_card _ hZ, coe_toContinuousMap C,
      ncard_preimage_range] at hcard
  · -- The Euler class of the complex orientation of `N_C` is its first Chern class.
    have : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩
    rw [hself, normalChernNumber_def,
      (f.normalComplexStructure infty_ne_zero J hdim hJ).firstChernClass_fiber_eq_eulerClass ℂ
        Complex.finrank_real_complex, VectorBundleOrientation.eulerClass_def]

/-- **Positivity of intersections with a closed curve.** On a closed four-manifold oriented by its
almost complex structure `J`, let `C` be an embedded `J`-holomorphic curve and `g : S → X` a
`J`-holomorphic map from a compact Riemann surface, which may be singular or multiply covered. If
`g` maps only finitely many points of `S` into `C`, then it maps at most `[C] · g_*[S]` of them
there; in particular `0 ≤ [C] · g_*[S]`. By
`TauCeti.EmbeddedPseudoholomorphicCurve.finite_preimage_range_or_range_subset_range`, this holds
when `S` is connected and the image of `g` is not contained in that of `C`. -/
theorem ncard_preimage_range_le_intersectionForm_mapFundamentalClass (hE : finrank ℝ E = 4)
    (C : EmbeddedPseudoholomorphicCurve J) {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] (g : C(S, X))
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g)
    (hZ : (g ⁻¹' range C.toFun).Finite) :
    ((g ⁻¹' range C.toFun).ncard : ℤ) ≤
      ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl C.homologyClass
        ((complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex g) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  have hJ := C.mapsTo_tangentRange_toSmoothEmbedding infty_ne_zero
  have hΦf := C.toSmoothEmbedding_tube_zeroSection infty_ne_zero hdim
  rw [← coe_toContinuousMap C] at hZ
  -- The normal tube of `C` is compatible with the complex orientations, so its sign is `+`.
  have hcard := card_le_intersectionForm_mapFundamentalClass_of_tubeShriek_eq
    ((J.orientation hE).toHomologicalOrientation hE) hE (f.isOpenEmbedding_tube hdim) hΦf
    (isCompact_range C.toContinuousMap.continuous).isClosed g
    (complexHomologicalOrientation C.carrier) Complex.finrank_real_complex
    (complexHomologicalOrientation S) Complex.finrank_real_complex
    ((f.normalComplexStructure infty_ne_zero J hdim hJ).orientation Complex.finrank_real_complex)
    Complex.finrank_real_complex rfl
    (C.tubeShriek_intThomClass_normalComplexStructure_intFundamentalClass hE infty_ne_zero hdim hJ
      hΦf) C.uliftIntHomologyIso_homologyClass hZ fun _ ↦
        localEval_normalTube_pos_of_finite hE C hdim g hg hJg hZ
  rwa [← ncard_eq_toFinset_card _ hZ, coe_toContinuousMap] at hcard

/-- **Positivity of intersections.** On a closed four-manifold oriented by its almost complex
structure `J`, two embedded `J`-holomorphic curves `C` and `D` with distinct images meet in at most
`[C] · [D]` points; in particular `0 ≤ [C] · [D]`. -/
theorem ncard_range_inter_range_le_intersectionForm_homologyClass (hE : finrank ℝ E = 4)
    (C D : EmbeddedPseudoholomorphicCurve J) (hCD : range C.toFun ≠ range D.toFun) :
    ((range C.toFun ∩ range D.toFun).ncard : ℤ) ≤
      ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl C.homologyClass
        D.homologyClass := by
  rw [← ncard_preimage_range, homologyClass_def D]
  exact C.ncard_preimage_range_le_intersectionForm_mapFundamentalClass hE D.toContinuousMap
    D.contMDiff_toContinuousMap D.isPseudoholomorphic_toContinuousMap
    ((C.finite_preimage_range_or_range_subset_range D.contMDiff_toContinuousMap
      D.isPseudoholomorphic_toContinuousMap).resolve_right (not_range_subset_range hCD))

/-- **A curve whose self-intersection is its nonzero normal Chern number meets the others
positively.** On a closed oriented four-manifold with an almost complex structure, if
`[C] · [C] = ⟨c₁(N_C), [Σ]⟩ ≠ 0`, then every embedded pseudoholomorphic curve `D` whose image
differs from that of `C` meets it in at most `[C] · [D]` points; in particular `0 ≤ [C] · [D]`.
Both hypotheses are needed, as the orientations opposite to the complex ones show: in `CP²` a line
`C` then has `[C] · [C] = -1 = -⟨c₁(N_C), [Σ]⟩` and meets another line once, with
`[C] · [D] = -1`; in `T² × S²` a fibre `C = T² × {p}` has `[C] · [C] = 0 = ⟨c₁(N_C), [Σ]⟩` and
meets a section `{q} × S²` once, with `[C] · [D] = -1`. -/
theorem ncard_range_inter_range_le_intersectionForm_homologyClass_of_self_eq
    (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)
    (C : EmbeddedPseudoholomorphicCurve J)
    (hC : o.intersectionForm hE rfl C.homologyClass C.homologyClass = C.normalChernNumber hE)
    (h0 : C.normalChernNumber hE ≠ 0) (D : EmbeddedPseudoholomorphicCurve J)
    (hCD : range C.toFun ≠ range D.toFun) :
    ((range C.toFun ∩ range D.toFun).ncard : ℤ) ≤
      o.intersectionForm hE rfl C.homologyClass D.homologyClass := by
  obtain ⟨ε, hε, hD, hself⟩ :=
    C.exists_forall_ncard_range_inter_range_le_mul_and_intersectionForm_homologyClass_self_eq_mul o
      hE
  rcases hε with rfl | rfl
  · simpa using hD D hCD
  · rw [hC] at hself
    omega

/-- **Embedded curves meet in at most `|[C] · [D]|` points.** On a closed oriented four-manifold
with an almost complex structure, two embedded pseudoholomorphic curves with distinct images meet
in at most `|[C] · [D]|` points. -/
theorem ncard_range_inter_range_le_abs_intersectionForm_homologyClass
    (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)
    (C D : EmbeddedPseudoholomorphicCurve J)
    (hCD : range C.toFun ≠ range D.toFun) :
    ((range C.toFun ∩ range D.toFun).ncard : ℤ) ≤
      |o.intersectionForm hE rfl C.homologyClass D.homologyClass| := by
  obtain ⟨ε, hε, hD, -⟩ :=
    C.exists_forall_ncard_range_inter_range_le_mul_and_intersectionForm_homologyClass_self_eq_mul o
      hE
  refine (hD D hCD).trans ?_
  rcases hε with rfl | rfl
  · exact (one_mul _).trans_le (le_abs_self _)
  · exact (neg_one_mul _).trans_le (neg_le_abs _)

/-- **Embedded curves of intersection number at most one sharing two points coincide.** On a
closed oriented four-manifold with an almost complex structure, two embedded pseudoholomorphic
curves with `|[C] · [D]| ≤ 1` and two distinct common points have the same image: otherwise they
would meet in at most one point. -/
theorem range_eq_of_abs_intersectionForm_homologyClass_le_one
    (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)
    (C D : EmbeddedPseudoholomorphicCurve J)
    (hCD : |o.intersectionForm hE rfl C.homologyClass D.homologyClass| ≤ 1) {p q : X}
    (hpq : p ≠ q) (hp : p ∈ range C.toFun ∩ range D.toFun)
    (hq : q ∈ range C.toFun ∩ range D.toFun) :
    range C.toFun = range D.toFun := by
  by_contra hne
  have h2 : 2 ≤ (range C.toFun ∩ range D.toFun).ncard :=
    (ncard_pair hpq).symm.trans_le (ncard_le_ncard (insert_subset_iff.2 ⟨hp,
      singleton_subset_iff.2 hq⟩) ((C.finite_inter_range_or_range_eq D).resolve_right hne))
  have := (C.ncard_range_inter_range_le_abs_intersectionForm_homologyClass o hE D hne).trans hCD
  omega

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

namespace SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] (J : SmoothAlmostComplexStructure I X)
  (hE : finrank ℝ E = 4)

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- **Embedded images meet in at most `[S] · [T]` points.** On a closed four-manifold oriented by
its almost complex structure, two distinct embedded pseudoholomorphic images `S` and `T` meet in at
most `[S] · [T]` points. -/
theorem ncard_inter_le_intersectionForm_embeddedCurveClass {S T : Set X}
    (hS : IsEmbeddedPseudoholomorphicImage J S) (hT : IsEmbeddedPseudoholomorphicImage J T)
    (hST : S ≠ T) :
    ((S ∩ T).ncard : ℤ) ≤ BJ (embeddedCurveClass J S) (embeddedCurveClass J T) := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  obtain ⟨D, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hT
  rw [embeddedCurveClass_range, embeddedCurveClass_range]
  exact C.ncard_range_inter_range_le_intersectionForm_homologyClass hE D hST

/-- **Positivity of intersections for images.** On a closed four-manifold oriented by its almost
complex structure, `0 ≤ [S] · [T]` for distinct subsets `S` and `T`: two embedded pseudoholomorphic
images meet in at most `[S] · [T]` points, and any other subset has class `0`. -/
theorem intersectionForm_embeddedCurveClass_nonneg {S T : Set X} (hST : S ≠ T) :
    0 ≤ BJ (embeddedCurveClass J S) (embeddedCurveClass J T) := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · by_cases hT : IsEmbeddedPseudoholomorphicImage J T
    · exact (Nat.cast_nonneg _).trans
        (J.ncard_inter_le_intersectionForm_embeddedCurveClass hE hS hT hST)
    · rw [embeddedCurveClass_of_not hT]
      exact (HomologicalOrientation.intersectionForm_eq_zero_of_isOfFinAddOrder_right _ hE rfl
        IsOfFinAddOrder.zero).ge
  · rw [embeddedCurveClass_of_not hS]
    exact (HomologicalOrientation.intersectionForm_eq_zero_of_isOfFinAddOrder_left _ hE rfl
      IsOfFinAddOrder.zero).ge

end SmoothAlmostComplexStructure

end TauCeti
