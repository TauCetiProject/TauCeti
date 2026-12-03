/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.PontryaginThom.SmoothIndependence
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Coordinates
public import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RadialContraction
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection

/-!
# The Pontryagin–Thom collapse depends only on the framing

Let `f : S → M` be an immersion and `τ : S × V → M` a tube around it, with `τ (x, 0) = f x`. The
differential of `τ` along the fibre `V` at a core point `(x, 0)`, read modulo the tangent space of
`f`, is a linear map

`N_τ(x) : V → T_{f x} M ⧸ df(T_x S)`

into the intrinsic normal space of `f` (`Manifold.IsImmersion.NormalSpace`), the **normal framing
induced by `τ`** (`Manifold.IsImmersion.tubeNormalMap`). When `τ` is a local diffeomorphism along
the core it is injective (`Manifold.IsImmersion.injective_tubeNormalMap`), so in the expected
codimension it identifies `V` with the normal space: `τ` frames the normal bundle of `f`.

The collapse of a tube depends, up to homotopy, only on the transition fibre derivative
`TauCeti.transitionFDeriv I J τ₀ τ₁` from a second tube
(`TauCeti.IsFramedTube.pontryaginThomCollapseMap_homotopicRel_of_transitionFDeriv`). This file
identifies that derivative with the change of normal framing:

`N_{τ₀}(x) ∘ transitionFDeriv I J τ₀ τ₁ x = N_{τ₁}(x)`

(`Manifold.IsImmersion.tubeNormalMap_comp_transitionFDeriv`), since `dτ₁(0, v)` and
`dτ₀(0, w)` differ by a vector tangent to `f` when `w` is the normal coordinate of
`dτ₀⁻¹ dτ₁ (0, v)`. Hence the transition fibre derivative is `A` exactly when the normal framing of
`τ₁` is that of `τ₀` composed with `A`
(`Manifold.IsImmersion.transitionFDeriv_eq_iff_tubeNormalMap_eq_comp`), and:

* two smooth tubes inducing the same normal framing, one of them a local diffeomorphism, have
  collapses homotopic relative to the points outside both tubes, so by a based homotopy for a
  base point outside them
  (`TauCeti.IsFramedTube.pontryaginThomCollapseMap_homotopicRel_of_tubeNormalMap_eq`); more
  generally it suffices that the two normal framings differ by a family of linear automorphisms
  homotopic to the identity
  (`TauCeti.IsFramedTube.pontryaginThomCollapseMap_homotopicRel_of_tubeNormalMap`);
* every smooth framing `φ : ν ≅ M × P` of the normal bundle of a smooth embedding of a compact
  manifold is induced by a smooth tube, inside any prescribed neighbourhood of the image
  (`TauCeti.SmoothEmbedding.exists_isFramedTube_tubeNormalMap_eq`): the normal exponential of an
  auxiliary Riemannian metric, which along the zero section sends a normal vector to its
  orthogonal representative (`TauCeti.SmoothEmbedding.mfderiv_normalExp_zeroSection_apply`),
  composed with `φ⁻¹` and with a radial contraction of the fibre into a ball on which the normal
  exponential is a diffeomorphism.

Together, the Pontryagin–Thom collapse of a framed embedding `(f, φ)` of a compact manifold is
well defined up to based homotopy: it can be computed from any smooth tube inducing `φ`, and one
exists. This replaces the isotopy of tubular neighbourhoods by a first-order comparison along the
core.

## Main definitions

* `Manifold.IsImmersion.tubeNormalMap hf hm τ x`: the normal framing induced by the tube `τ` at
  the core point `(x, 0)`.

## Main results

* `Manifold.IsImmersion.tubeNormalMap_comp_transitionFDeriv`,
  `Manifold.IsImmersion.transitionFDeriv_eq_iff_tubeNormalMap_eq_comp`: the transition fibre
  derivative of two tubes is the change of their induced normal framings.
* `Manifold.IsImmersion.tubeNormalMap_comp_prodMap`: reparametrizing the fibre by a map fixing `0`
  composes the induced normal framing with its derivative there.
* `TauCeti.IsFramedTube.pontryaginThomCollapseMap_homotopicRel_of_tubeNormalMap_eq`: tubes
  inducing the same normal framing have homotopic collapses.
* `TauCeti.SmoothEmbedding.exists_isFramedTube_tubeNormalMap_eq`: every smooth framing of the
  normal bundle is induced by a smooth tube.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia,
  1965, §7.
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 4, §5 (uniqueness of tubular neighbourhoods).
-/

public section

open Bundle Function Manifold Set Topology
open scoped ContDiff Manifold

namespace Manifold.IsImmersion

variable {E H S F G M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace G M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {m : WithTop ℕ∞} {f : S → M}

/-- The **normal framing induced by a tube** `τ : S × V → M` around an immersion `f : S → M`, at
the core point `(x, 0)`: the differential of `τ` on the fibre direction `V`, followed by the
projection of `T_{f x} M` onto the normal space `T_{f x} M ⧸ df(T_x S)`
(`Manifold.IsImmersion.NormalSpace`). For a tube that is a local diffeomorphism along the core it
is a linear isomorphism of `V` onto the normal space
(`Manifold.IsImmersion.injective_tubeNormalMap`), so it reads the tube as a framing of the normal
bundle of `f`. -/
noncomputable def tubeNormalMap (hf : IsImmersion I J m f) (hm : m ≠ 0) (τ : S × V → M)
    (x : S) : V →L[ℝ] hf.NormalSpace x hm :=
  (hf.normalClassL x hm : F →L[ℝ] hf.NormalSpace x hm) ∘L
    (mfderiv (I.prod 𝓘(ℝ, V)) J τ (x, 0) : E × V →L[ℝ] F) ∘L ContinuousLinearMap.inr ℝ E V

/-- The induced normal framing sends `v` to the normal class of `dτ_(x,0) (0, v)`. -/
theorem tubeNormalMap_apply (hf : IsImmersion I J m f) (hm : m ≠ 0) (τ : S × V → M) (x : S)
    (v : V) :
    hf.tubeNormalMap hm τ x v =
      hf.normalClass x hm (mfderiv (I.prod 𝓘(ℝ, V)) J τ (x, 0) (0, v)) := by
  simp only [tubeNormalMap, ContinuousLinearMap.coe_comp, comp_apply, normalClassL_apply]
  rfl

/-- Along the slice `S × {y₀}`, a map `τ : S × N' → M` restricting to `f` near `x` has
differential `df` on the base direction: `dτ_(x,y₀) (u, 0) = df_x u`. -/
theorem _root_.MDifferentiableAt.mfderiv_apply_inl_eq_of_eventuallyEq {E' H' N' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N'] [ChartedSpace H' N'] {τ : S × N' → M} {x : S} {y₀ : N'}
    (hτ : MDifferentiableAt (I.prod I') J τ (x, y₀)) (hcore : (fun y ↦ τ (y, y₀)) =ᶠ[𝓝 x] f)
    (u : TangentSpace I x) :
    mfderiv (I.prod I') J τ (x, y₀) (u, 0) = mfderiv I J f x u := by
  have hz : HasMFDerivAt I (I.prod I') (fun y ↦ (y, y₀)) x (ContinuousLinearMap.inl ℝ E E') :=
    (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const y₀ x)
  have h := ((hτ.hasMFDerivAt.comp x hz).congr_of_eventuallyEq_abuse hcore.symm).mfderiv
  rw [h]
  rfl

/-- **The induced normal framings of two tubes differ by their transition fibre derivative.** Let
`τ₀` restrict to `f` near `x` and be differentiable at the core point `(x, 0)` with invertible
differential, as a tube that is a local diffeomorphism is. Then for every map `τ₁`, the normal
framing induced by `τ₁` at `x` is that of `τ₀` composed with the transition fibre derivative
`TauCeti.transitionFDeriv I J τ₀ τ₁ x`. -/
theorem tubeNormalMap_comp_transitionFDeriv (hf : IsImmersion I J m f) (hm : m ≠ 0)
    {τ₀ : S × V → M} (τ₁ : S × V → M) {x : S}
    (hτ₀ : MDifferentiableAt (I.prod 𝓘(ℝ, V)) J τ₀ (x, 0))
    (hinv : (mfderiv (I.prod 𝓘(ℝ, V)) J τ₀ (x, 0)).IsInvertible)
    (hcore : (fun y ↦ τ₀ (y, 0)) =ᶠ[𝓝 x] f) :
    hf.tubeNormalMap hm τ₀ x ∘L TauCeti.transitionFDeriv I J τ₀ τ₁ x =
      hf.tubeNormalMap hm τ₁ x := by
  ext v
  -- Tangent spaces are the model spaces by definition; read the differentials there.
  let d₀ : E × V →L[ℝ] F := mfderiv (I.prod 𝓘(ℝ, V)) J τ₀ (x, 0)
  let d₁ : E × V →L[ℝ] F := mfderiv (I.prod 𝓘(ℝ, V)) J τ₁ (x, 0)
  let df : E →L[ℝ] F := mfderiv I J f x
  let w : E × V := d₀.inverse (d₁ (0, v))
  -- `dτ₁ (0, v) = dτ₀ w = df w.1 + dτ₀ (0, w.2)`, and `df w.1` has zero normal class.
  have hinl : d₀ (w.1, 0) = df w.1 := hτ₀.mfderiv_apply_inl_eq_of_eventuallyEq hcore w.1
  have hsplit : d₁ (0, v) = df w.1 + d₀ (0, w.2) := by
    rw [← hinl, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact (hinv.self_apply_inverse _).symm
  rw [ContinuousLinearMap.comp_apply, tubeNormalMap_apply, tubeNormalMap_apply,
    TauCeti.transitionFDeriv_apply]
  -- The goal compares the normal classes of `dτ₀ (0, w.2)` and `dτ₁ (0, v)`, read in the model
  -- space `F` underlying `T_{f x} M`.
  change hf.normalClass x hm (d₀ (0, w.2)) = hf.normalClass x hm (d₁ (0, v))
  rw [hsplit]
  -- The two representatives differ by `df w.1`, which is tangent to `f`.
  refine (hf.normalClass_eq_iff x hm _ _).2 ⟨-w.1, ?_⟩
  change df (-w.1) = d₀ (0, w.2) - (df w.1 + d₀ (0, w.2))
  rw [map_neg]
  abel

/-- **The normal framing induced by a tube is injective** at a core point `(x, 0)` where the tube
restricts to `f` nearby and has invertible differential: a fibre vector whose image is tangent to
`f` is zero. -/
theorem injective_tubeNormalMap (hf : IsImmersion I J m f) (hm : m ≠ 0) {τ : S × V → M} {x : S}
    (hτ : MDifferentiableAt (I.prod 𝓘(ℝ, V)) J τ (x, 0))
    (hinv : (mfderiv (I.prod 𝓘(ℝ, V)) J τ (x, 0)).IsInvertible)
    (hcore : (fun y ↦ τ (y, 0)) =ᶠ[𝓝 x] f) :
    Injective (hf.tubeNormalMap hm τ x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [tubeNormalMap_apply] at hv
  obtain ⟨u, hu⟩ := (hf.mem_tangentRange_iff x hm _).1 ((hf.normalClass_eq_zero_iff x hm _).1 hv)
  -- Read the differential in the model spaces; it is injective, so `(u, 0) = (0, v)`.
  let d : E × V →L[ℝ] F := mfderiv (I.prod 𝓘(ℝ, V)) J τ (x, 0)
  have hd : d.IsInvertible := hinv
  have hu' : d (u, 0) = d (0, v) :=
    (hτ.mfderiv_apply_inl_eq_of_eventuallyEq hcore u).trans hu
  have h := congrArg d.inverse hu'
  rw [hd.inverse_apply_self, hd.inverse_apply_self] at h
  exact (Prod.mk.inj h).2.symm

/-- **The transition fibre derivative is read off the induced normal framings.** Under the
hypotheses of `Manifold.IsImmersion.tubeNormalMap_comp_transitionFDeriv`, the transition fibre
derivative from `τ₁` to `τ₀` at `x` is `A` exactly when the normal framing induced by `τ₁` is that
of `τ₀` composed with `A`. -/
theorem transitionFDeriv_eq_iff_tubeNormalMap_eq_comp (hf : IsImmersion I J m f) (hm : m ≠ 0)
    {τ₀ : S × V → M} (τ₁ : S × V → M) {x : S}
    (hτ₀ : MDifferentiableAt (I.prod 𝓘(ℝ, V)) J τ₀ (x, 0))
    (hinv : (mfderiv (I.prod 𝓘(ℝ, V)) J τ₀ (x, 0)).IsInvertible)
    (hcore : (fun y ↦ τ₀ (y, 0)) =ᶠ[𝓝 x] f) {A : V →L[ℝ] V} :
    TauCeti.transitionFDeriv I J τ₀ τ₁ x = A ↔
      hf.tubeNormalMap hm τ₁ x = hf.tubeNormalMap hm τ₀ x ∘L A := by
  rw [← tubeNormalMap_comp_transitionFDeriv hf hm τ₁ hτ₀ hinv hcore]
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  exact injective_tubeNormalMap hf hm hτ₀ hinv hcore (DFunLike.congr_fun h v)

/-- **Reparametrizing the fibre of a tube.** If `ρ : V → V` fixes `0` with derivative `A` there,
the tube `τ ∘ (id × ρ)`, which sends `(x, v)` to `τ (x, ρ v)`, induces the normal framing of `τ`
composed with `A`. -/
theorem tubeNormalMap_comp_prodMap (hf : IsImmersion I J m f) (hm : m ≠ 0) {τ : S × V → M}
    {x : S} (hτ : MDifferentiableAt (I.prod 𝓘(ℝ, V)) J τ (x, 0)) {ρ : V → V} {A : V →L[ℝ] V}
    (hρ : HasFDerivAt ρ A 0) (hρ0 : ρ 0 = 0) :
    hf.tubeNormalMap hm (τ ∘ Prod.map id ρ) x = hf.tubeNormalMap hm τ x ∘L A := by
  ext v
  have hd : HasMFDerivAt (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) (Prod.map id ρ) (x, 0) _ :=
    (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, V)) (x, (0 : V))).prodMk
      (hρ.hasMFDerivAt.comp (x, (0 : V)) (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, V)) (x, 0)))
  have h := mfderiv_comp_apply_of_eq (x, (0 : V)) hτ hd.mdifferentiableAt
    (congrArg (Prod.mk x) hρ0) (0, v)
  rw [hd.mfderiv] at h
  rw [ContinuousLinearMap.comp_apply, tubeNormalMap_apply, tubeNormalMap_apply, h]
  -- The differential of `id × ρ` sends `(0, v)` to `(0, A v)`.
  rfl

end Manifold.IsImmersion

namespace TauCeti

variable {E H S F G M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace G M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {m n : WithTop ℕ∞}
  [I.Boundaryless] [CompactSpace S] [IsManifold I n S] [T2Space M]
  {f : S → M} {τ₀ τ₁ : S × V → M}

/-- **The collapse depends only on the induced normal framing, up to homotopy.** Let `τ₀` and
`τ₁` be framed tubes around an immersion `f : S → M` of a compact boundaryless manifold into a
Hausdorff manifold, with `τ₀` a `C^n` local diffeomorphism and `τ₁` a `C^n` map, `n ≥ 1`. If the
normal framing induced by `τ₁` is that of `τ₀` composed with `B (0, ·)`, for a homotopy `B` of
linear automorphisms of `V` ending at the identity, their collapses are homotopic relative to the
points outside both tubes, so by a based homotopy for a base point outside both tubes. -/
theorem IsFramedTube.pontryaginThomCollapseMap_homotopicRel_of_tubeNormalMap
    (hf : IsImmersion I J m f) (hm : m ≠ 0) (h₁ : IsFramedTube f τ₁) (h₀ : IsFramedTube f τ₀)
    (hn : 1 ≤ n) (hτ₀ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, V)) J n τ₀)
    (hτ₁ : ContMDiff (I.prod 𝓘(ℝ, V)) J n τ₁)
    {B : unitInterval × S → (V →L[ℝ] V)ˣ} (hB : Continuous B)
    (hB₀ : ∀ x, hf.tubeNormalMap hm τ₁ x = hf.tubeNormalMap hm τ₀ x ∘L (B (0, x) : V →L[ℝ] V))
    (hB₁ : ∀ x, B (1, x) = 1) :
    (pontryaginThomCollapseMap h₁.isOpenEmbedding).HomotopicRel
      (pontryaginThomCollapseMap h₀.isOpenEmbedding) (range τ₀ ∪ range τ₁)ᶜ := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  refine h₁.pontryaginThomCollapseMap_homotopicRel_of_transitionFDeriv h₀ hn hτ₀ hτ₁ hB
    (fun x ↦ ?_) hB₁
  exact ((hf.transitionFDeriv_eq_iff_tubeNormalMap_eq_comp hm τ₁ ((hτ₀ _).mdifferentiableAt hn0)
    ((hτ₀ _).isInvertible_mfderiv hn0) (.of_forall h₀.apply_zero)).2 (hB₀ x)).symm

/-- **Tubes inducing the same normal framing have homotopic collapses.** Two framed tubes around
an immersion `f : S → M` of a compact boundaryless manifold into a Hausdorff manifold, `τ₀` a
`C^n` local diffeomorphism and `τ₁` a `C^n` map with `n ≥ 1`, which induce the same framing of the
normal bundle of `f` along the whole core, have collapses homotopic relative to the points outside
both tubes. -/
theorem IsFramedTube.pontryaginThomCollapseMap_homotopicRel_of_tubeNormalMap_eq
    (hf : IsImmersion I J m f) (hm : m ≠ 0) (h₁ : IsFramedTube f τ₁) (h₀ : IsFramedTube f τ₀)
    (hn : 1 ≤ n) (hτ₀ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, V)) J n τ₀)
    (hτ₁ : ContMDiff (I.prod 𝓘(ℝ, V)) J n τ₁)
    (hN : ∀ x, hf.tubeNormalMap hm τ₁ x = hf.tubeNormalMap hm τ₀ x) :
    (pontryaginThomCollapseMap h₁.isOpenEmbedding).HomotopicRel
      (pontryaginThomCollapseMap h₀.isOpenEmbedding) (range τ₀ ∪ range τ₁)ᶜ :=
  h₁.pontryaginThomCollapseMap_homotopicRel_of_tubeNormalMap hf hm h₀ hn hτ₀ hτ₁
    continuous_const (fun x ↦ (hN x).trans (ContinuousLinearMap.comp_id _).symm) fun _ ↦ rfl

end TauCeti

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SecondCountableTopology N]

omit [I.Boundaryless] [SecondCountableTopology N] in
/-- The tube `Ψ ∘ σ`, for the normal exponential `Ψ` and a map `σ : M × P → ν` that is a linear map
`L` on the fibre over `x`, induces the normal framing `L` at `x`: the normal exponential sends a
vertical vector at the zero section to its orthogonal representative. -/
private theorem tubeNormalMap_normalExp_comp [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
    (f : SmoothEmbedding I J ∞ M N) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) (x : M) :
    letI := f.normalSpaceFiberBundle hn hdim
    ∀ Ψ : PartialDiffeomorph (I.prod 𝓘(ℝ, P)) J
        (TotalSpace P fun x ↦ f.isImmersion.NormalSpace x hn) N ∞,
      ⇑Ψ = f.normalExp hn → zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x ∈ Ψ.source →
      ∀ σ : M × P → TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn),
      MDifferentiableAt (I.prod 𝓘(ℝ, P)) (I.prod 𝓘(ℝ, P)) σ (x, 0) →
      ∀ L : P →ₗ[ℝ] f.isImmersion.NormalSpace x hn, (∀ u, σ (x, u) = ⟨x, L u⟩) →
      ∀ v, f.isImmersion.tubeNormalMap hn (Ψ ∘ σ) x v = L v := by
  intro Ψ hΨ hzero σ hσ L hσL v
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have : IsManifold I (1 + 1) M := .of_le (n := ∞) (by norm_cast)
  have hσ0 : σ (x, 0) = zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x := by
    rw [hσL, map_zero]
    rfl
  have hΨd : MDifferentiableAt (I.prod 𝓘(ℝ, P)) J Ψ
      (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) :=
    (Ψ.isLocalDiffeomorphAt _ _ _ hzero).mdifferentiableAt (by simp)
  have hTd : MDifferentiableAt (I.prod 𝓘(ℝ, P)) J (Ψ ∘ σ) (x, 0) :=
    (hσ0 ▸ hΨd).comp (x, 0) hσ
  -- Along the fibre line `t ↦ (x, t v)`, the tube is `t ↦ Ψ ⟨x, t L v⟩`.
  have hc : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ, P)) (fun t : ℝ ↦ (x, t • v)) 0 _ :=
    (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := I) x (0 : ℝ)).prodMk
      ((hasFDerivAt_id (0 : ℝ)).smul_const v).hasMFDerivAt
  have hfun : (Ψ ∘ σ) ∘ (fun t : ℝ ↦ (x, t • v)) = fun t : ℝ ↦ Ψ ⟨x, t • L v⟩ := by
    funext t
    rw [comp_apply, comp_apply, hσL, map_smul]
  have h1 : mfderiv (I.prod 𝓘(ℝ, P)) J (Ψ ∘ σ) (x, 0) (0, v) =
      mfderiv 𝓘(ℝ) J (fun t : ℝ ↦ Ψ ⟨x, t • L v⟩) 0 (1 : ℝ) := by
    have := mfderiv_comp_apply_of_eq (g := Ψ ∘ σ) (f := fun t : ℝ ↦ (x, t • v)) (0 : ℝ) hTd
      hc.mdifferentiableAt (by simp) (1 : ℝ)
    rw [hc.mfderiv, hfun] at this
    rw [this]
    -- The velocity of the fibre line is `(0, 1 • v)`.
    exact congrArg _ (Prod.ext rfl (one_smul ℝ v).symm)
  -- The fibre line through `L v` has velocity the vertical vector `L v` at the zero section.
  have hcurve := Bundle.TotalSpace.hasMFDerivAt_smul_curve (IB := I)
    (⟨x, L v⟩ : TotalSpace P fun x ↦ f.isImmersion.NormalSpace x hn) (hasDerivAt_id (0 : ℝ))
  have h2 : mfderiv 𝓘(ℝ) J (fun t : ℝ ↦ Ψ ⟨x, t • L v⟩) 0 (1 : ℝ) =
      mfderiv (I.prod 𝓘(ℝ, P)) J Ψ (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x)
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x).symm (0, L v)) := by
    rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr]
    exact mfderiv_comp_apply_of_eq (g := Ψ)
      (f := fun t : ℝ ↦ (⟨x, t • L v⟩ : TotalSpace P fun x ↦ f.isImmersion.NormalSpace x hn))
      (0 : ℝ) hΨd hcurve.mdifferentiableAt (by simp [zeroSection]) (1 : ℝ)
  -- The normal exponential sends the vertical vector `L v` to its orthogonal representative.
  rw [Manifold.IsImmersion.tubeNormalMap_apply, h1, h2, hΨ,
    mfderiv_normalExp_zeroSection_apply f hn (by simp) hdim x 0 (L v), map_zero, zero_add,
    normalClass_normalRepresentative]

/-- `TauCeti.SmoothEmbedding.exists_isFramedTube_tubeNormalMap_eq` for a given Riemannian metric on
`N`, whose normal exponential gives the tube. -/
private theorem exists_isFramedTube_tubeNormalMap_eq_of_riemannian [Nonempty M] [CompactSpace M]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
    (f : SmoothEmbedding I J ∞ M N) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (φ : Trivialization P (π P fun x ↦ f.isImmersion.NormalSpace x hn)) [φ.IsLinear ℝ]
    (hφ : φ.baseSet = univ)
    (hφs : letI := f.normalSpaceFiberBundle hn hdim
      ContMDiff (I.prod 𝓘(ℝ, P)) (I.prod 𝓘(ℝ, P)) ∞ φ)
    (hφs' : letI := f.normalSpaceFiberBundle hn hdim
      ContMDiff (I.prod 𝓘(ℝ, P)) (I.prod 𝓘(ℝ, P)) ∞ φ.toOpenPartialHomeomorph.symm)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ τ : M × P → N, IsFramedTube f τ ∧ IsLocalDiffeomorph (I.prod 𝓘(ℝ, P)) J ∞ τ ∧
      range τ ⊆ O ∧ ∀ x v, f.isImmersion.tubeNormalMap hn τ x v = φ.symm x v := by
  let := f.normalSpaceFiberBundle hn hdim
  -- The normal exponential of `f` is a partial diffeomorphism `Ψ` from a neighbourhood of the zero
  -- section of `ν` into `O`.
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  obtain ⟨Ψ, hzero, -, hΨO, -, hΨ⟩ :=
    f.exists_partialDiffeomorph_normalExp_subset (P := P) (m := ∞) hn (by simp) (by simp) hdim
      hO hfO
  -- The inverse of the framing is a diffeomorphism `Φ⁻¹ : M × P ≅ ν`, linear on fibres.
  let Φ := φ.toDiffeomorphOfBaseSetEqUniv hφ hφs hφs'
  have hbase (x : M) : x ∈ φ.baseSet := hφ ▸ mem_univ x
  have hΦ (x : M) (u : P) : Φ.symm (x, u) = ⟨x, φ.symm x u⟩ := by
    rw [φ.coe_toDiffeomorphOfBaseSetEqUniv_symm hφ hφs hφs']
    exact (φ.mk_symm (hbase x) u).symm
  have hΦ0 (x : M) : Φ.symm (x, 0) = zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x := by
    rw [hΦ, ← φ.symmₗ_apply (R := ℝ) (hbase x), map_zero]
    rfl
  -- By compactness of `M`, the preimage of the source of `Ψ` contains `M × B(0, r)` for a
  -- Euclidean ball `B(0, r)`, which the radial contraction `ρ` maps `P` onto.
  have hx0 (x : M) : Φ.symm (x, 0) ∈ Ψ.source := (hΦ0 x).symm ▸ hzero x
  obtain ⟨r, hr, hrw⟩ := Euclidean.nhds_basis_ball.eventually_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : P))
      (P := fun y x ↦ Φ.symm (x, y) ∈ Ψ.source) fun x _ ↦
        ((Ψ.open_source.preimage Φ.symm.continuous).preimage continuous_swap).mem_nhds (hx0 x))
  set ρ : P → P := radialContraction (0 : P) (r⁻¹ ^ 2)
  have hsrc (p : M × P) : Φ.symm (p.1, ρ p.2) ∈ Ψ.source :=
    hrw (radialContraction_mem_ball 0 p.2 hr) p.1 (mem_univ _)
  have hρ : IsLocalDiffeomorph 𝓘(ℝ, P) 𝓘(ℝ, P) ∞ ρ :=
    isLocalDiffeomorph_radialContraction 0 le_rfl (by positivity)
  have hρ0 : ρ 0 = 0 := radialContraction_self 0 _
  -- The tube `τ = (Ψ ∘ Φ⁻¹) ∘ (id × ρ)`.
  have hT (q : M × P) (hq : Φ.symm q ∈ Ψ.source) :
      IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, P)) J ∞ (Ψ ∘ Φ.symm) q :=
    (Φ.symm.isLocalDiffeomorph q).comp (hg := Ψ.isLocalDiffeomorphAt _ _ _ hq)
  have hτ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, P)) J ∞ ((Ψ ∘ Φ.symm) ∘ Prod.map _root_.id ρ) := by
    intro p
    have := (((Diffeomorph.refl I M ∞).isLocalDiffeomorph p.1).prodMap (hρ p.2)).comp
      (hg := hT _ (hsrc p))
    rwa [Diffeomorph.coe_refl] at this
  have hinj : Injective ((Ψ ∘ Φ.symm) ∘ Prod.map _root_.id ρ) := fun p q hpq ↦ by
    have h := Φ.symm.injective (Ψ.toOpenPartialHomeomorph.injOn (hsrc p) (hsrc q) hpq)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 ((isEmbedding_radialContraction 0 (by positivity)).injective h2)
  refine ⟨_, ⟨.of_continuous_injective_isOpenMap hτ.contMDiff.continuous hinj hτ.isOpenMap,
    fun x ↦ ?_⟩, hτ, range_subset_iff.2 fun p ↦ hΨO (Ψ.map_source (hsrc p)), fun x v ↦ ?_⟩
  · -- On the core, `τ (x, 0) = Ψ (0_x)`, the normal exponential of the zero vector.
    change Ψ (Φ.symm (x, ρ 0)) = f x
    rw [hρ0, hΦ0]
    exact (congrFun hΨ _).trans (f.normalExp_zeroSection hn x)
  -- The radial contraction has derivative the identity at `0`, so `τ` induces the normal framing
  -- of `Ψ ∘ Φ⁻¹`, which is `φ⁻¹` since `Φ⁻¹` is `φ⁻¹` on each fibre.
  rw [f.isImmersion.tubeNormalMap_comp_prodMap hn ((hT _ (hx0 x)).mdifferentiableAt (by simp))
    (hasFDerivAt_radialContraction_self 0 _) hρ0, ContinuousLinearMap.comp_id]
  refine (tubeNormalMap_normalExp_comp f hn hdim x Ψ hΨ (hzero x) Φ.symm
    ((Φ.symm.isLocalDiffeomorph _).mdifferentiableAt (by simp)) (φ.symmₗ ℝ x) (fun u ↦ ?_)
      v).trans (φ.symmₗ_apply (R := ℝ) (hbase x) v)
  rw [hΦ, φ.symmₗ_apply (R := ℝ) (hbase x)]

/-- **Every smooth framing is induced by a tube.** Let `f : M → N` be a smooth embedding of a
compact boundaryless manifold, and `φ` a smooth framing of its intrinsic normal bundle with smooth
inverse, a global trivialization `ν ≅ M × P` linear on fibres. Then inside any open neighbourhood
`O` of the image of `f` there is a framed tube `τ : M × P → N` around `f` which is a smooth local
diffeomorphism and induces `φ`: its normal framing at every core point is `φ⁻¹`. -/
theorem exists_isFramedTube_tubeNormalMap_eq [CompactSpace M] (f : SmoothEmbedding I J ∞ M N)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (φ : Trivialization P (π P fun x ↦ f.isImmersion.NormalSpace x hn)) [φ.IsLinear ℝ]
    (hφ : φ.baseSet = univ)
    (hφs : letI := f.normalSpaceFiberBundle hn hdim
      ContMDiff (I.prod 𝓘(ℝ, P)) (I.prod 𝓘(ℝ, P)) ∞ φ)
    (hφs' : letI := f.normalSpaceFiberBundle hn hdim
      ContMDiff (I.prod 𝓘(ℝ, P)) (I.prod 𝓘(ℝ, P)) ∞ φ.toOpenPartialHomeomorph.symm)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ τ : M × P → N, IsFramedTube f τ ∧ IsLocalDiffeomorph (I.prod 𝓘(ℝ, P)) J ∞ τ ∧
      range τ ⊆ O ∧ ∀ x v, f.isImmersion.tubeNormalMap hn τ x v = φ.symm x v := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun p ↦ f p.1, ⟨.of_isEmpty _, fun _ ↦ rfl⟩, fun p ↦ isEmptyElim p.1,
      fun _ ⟨p, _⟩ ↦ isEmptyElim p.1, fun x ↦ isEmptyElim x⟩
  -- Choose an auxiliary Riemannian metric on `N`.
  have : LocallyCompactSpace G := J.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := J) (n := ⊤) (F := V)
    (E := fun y : N ↦ TangentSpace J y)
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact exists_isFramedTube_tubeNormalMap_eq_of_riemannian f hn hdim φ hφ hφs hφs' hO hfO

end TauCeti.SmoothEmbedding
