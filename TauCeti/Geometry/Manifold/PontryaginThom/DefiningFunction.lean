/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.EulerClass
public import TauCeti.Geometry.Manifold.PontryaginThom.NormalFraming
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Level
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.LevelTrivialization
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Framed tubes from defining functions

Let `f : M → N` be a smooth embedding of a compact boundaryless manifold, and let `g : N → P` be a
smooth map, constant on the image of `f` near each point and regular there, with `dim P` the
codimension of `f`: the image of `f` is locally a regular level of `g`, as a component of the zero
set of a section is a regular zero set of a transverse defining function. The differential of `g`
identifies the normal space of `f` at each point with `P`, and these identifications trivialize
the normal bundle (`TauCeti.SmoothEmbedding.normalBundleDiffeomorphOfLevel`). Every smooth framing
of the normal bundle is induced by a smooth tube
(`TauCeti.SmoothEmbedding.exists_isFramedTube_tubeNormalMap_eq`), so there is a framed tube
`τ : M × P → N` around `f`, a smooth local diffeomorphism inside any prescribed neighbourhood of
the image, whose fibre directions are framed by `dg`
(`TauCeti.SmoothEmbedding.exists_isFramedTube_tubeNormalMap_eq_normalSpaceEquivOfLevel_symm`):
the derivative of `v ↦ g (τ (x, v))` at `v = 0` is the identity of `P`
(`TauCeti.SmoothEmbedding.exists_isFramedTube_hasFDerivAt`).

If `g` is smooth on a neighbourhood of the image and vanishes on it, the derivatives of
`v ↦ g (τ (x, v))` depend continuously on `(x, v)`, so `g` is close to the normal coordinate of the
tube near the zero section: `‖g (τ (x, v)) - v‖ < ‖v‖` for `v ≠ 0`
(`TauCeti.SmoothEmbedding.exists_isFramedTube_eventually_norm_sub_lt`). This is the hypothesis
under which the zero class of `g` is the class pulled back by the Pontryagin–Thom collapse of the
tube (`TauCeti.IsFramedTube.zeroClass_eq_singularCohomologyMap_pontryaginThomCollapsePairMap`).

Consequently the formula writing the Euler class of an oriented plane bundle as the sum of the
collapse classes of framed tubes around the components of the zero set of a section
(`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse`) needs no tubes
as input. If near each compact embedded component `f i (M i)` the section reads `u i * g i ^ m i`
in a trivialization, with `u i` vanishing nowhere and `g i` a smooth regular defining function of
the component, the tubes framed by the `d(g i)` exist and

`e(E) = ∑ i, m i • c i^* θ`

for their collapses `c i`
(`TauCeti.VectorBundleOrientation.`
`exists_isFramedTube_eulerClass_eq_sum_nsmul_pontryaginThomCollapse`).
For a complex line bundle this is `c₁(E)` written through the Thom classes of the zero cycle
`∑ i, m i • f i (M i)` of the section.

## Main results

* `TauCeti.SmoothEmbedding.exists_isFramedTube_tubeNormalMap_eq_normalSpaceEquivOfLevel_symm`: a
  framed tube whose normal framing is the inverse of the one given by the defining map.
* `TauCeti.SmoothEmbedding.exists_isFramedTube_hasFDerivAt`: a framed tube whose fibre derivative
  of the defining map is the identity along the core.
* `TauCeti.SmoothEmbedding.exists_isFramedTube_eventually_norm_sub_lt`: a framed tube on which the
  defining map is close to the normal coordinate near the zero section.
* `TauCeti.VectorBundleOrientation.`
  `exists_isFramedTube_eulerClass_eq_sum_nsmul_pontryaginThomCollapse`: the Euler class of a
  plane bundle as the sum of the collapse classes of tubes framed by the defining functions of the
  components of the zero set of a section.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §6 (the Thom class of a tubular neighbourhood) and §12 (the Euler class and the
  zeros of a section).
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 4, §5 (tubular neighbourhoods).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

open Bundle Function Manifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SecondCountableTopology N]
  (f : SmoothEmbedding I J ∞ M N) {g : N → P}

/-- **The tube framed by a regular defining map.** Let `f : M → N` be a smooth embedding of a
compact boundaryless manifold into a Hausdorff second countable boundaryless manifold, and let
`g : N → P` be smooth at the points of the image of `f`, locally constant along `f` and regular
there, with `dim M + dim P = dim N`, so that `dg` identifies each normal space of `f` with `P`
(`TauCeti.SmoothEmbedding.normalSpaceEquivOfLevel`). Then inside any open neighbourhood `O` of the
image there is a framed tube `τ : M × P → N` around `f`, a smooth local diffeomorphism, whose
normal framing at each core point is the inverse of that identification. -/
theorem exists_isFramedTube_tubeNormalMap_eq_normalSpaceEquivOfLevel_symm
    (hn : (∞ : ℕ∞ω) ≠ 0) (hg : ∀ x, ContMDiffAt J 𝓘(ℝ, P) ∞ g (f x))
    (hlevel : ∀ x, ∀ᶠ y in 𝓝 x, g (f y) = g (f x))
    (hreg : ∀ x, IsRegularPoint J 𝓘(ℝ, P) g (f x))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ P = Module.finrank ℝ V)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ τ : M × P → N, IsFramedTube f τ ∧ IsLocalDiffeomorph (I.prod 𝓘(ℝ, P)) J ∞ τ ∧
      range τ ⊆ O ∧ ∀ x v, f.isImmersion.tubeNormalMap hn τ x v =
        (f.normalSpaceEquivOfLevel x hn (hlevel x) (hreg x) hdim).symm v := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  have hdim' : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E :=
    Nat.eq_sub_of_add_eq' hdim
  let := f.normalSpaceFiberBundle hn hdim'
  -- The trivialization of the normal bundle by the differential of `g`, as a fibre bundle
  -- trivialization over all of `M`.
  let Φ := f.normalBundleDiffeomorphOfLevel (m := ∞) (by simp) (fun x ↦ by simpa using hg x)
    hlevel hreg hdim
  have hΦ (p : TotalSpace P fun x ↦ f.isImmersion.NormalSpace x hn) :
      Φ p = (p.proj,
        f.normalSpaceEquivOfLevel p.proj hn (hlevel p.proj) (hreg p.proj) hdim p.snd) :=
    f.normalBundleDiffeomorphOfLevel_apply _ _ _ _ _ p
  have hΦs (q : M × P) :
      Φ.symm q = ⟨q.1, (f.normalSpaceEquivOfLevel q.1 hn (hlevel q.1) (hreg q.1) hdim).symm q.2⟩ :=
    f.normalBundleDiffeomorphOfLevel_symm_apply _ _ _ _ _ q
  let φ := Φ.toHomeomorph.toTrivialization fun p ↦ by rw [Diffeomorph.coe_toHomeomorph, hΦ]
  have hφ : ⇑φ = Φ := Homeomorph.coe_toTrivialization _ _
  have hφs : ⇑φ.toOpenPartialHomeomorph.symm = Φ.symm :=
    Homeomorph.coe_toTrivialization_symm _ _
  have : φ.IsLinear ℝ := ⟨fun b _ ↦ by
    have h : (fun v : f.isImmersion.NormalSpace b hn ↦ (φ ⟨b, v⟩).2) =
        f.normalSpaceEquivOfLevel b hn (hlevel b) (hreg b) hdim := by
      funext v
      rw [hφ, hΦ]
    rw [h]
    exact (f.normalSpaceEquivOfLevel b hn (hlevel b) (hreg b) hdim).toLinearMap.isLinear⟩
  obtain ⟨τ, hτ, hτd, hτO, hτN⟩ := f.exists_isFramedTube_tubeNormalMap_eq hn hdim' φ
    (Homeomorph.toTrivialization_baseSet _ _) (hφ ▸ Φ.contMDiff) (hφs ▸ Φ.symm.contMDiff) hO hfO
  refine ⟨τ, hτ, hτd, hτO, fun x v ↦ (hτN x v).trans ?_⟩
  have h := φ.mk_symm (b := x) (by rw [Homeomorph.toTrivialization_baseSet]; trivial) v
  rw [hφs, hΦs] at h
  exact (TotalSpace.mk_inj (b := x)).1 h

/-- **A tube framed by the differential of a defining map.** Let `f : M → N` be a smooth embedding
of a compact boundaryless manifold into a Hausdorff second countable boundaryless manifold, and let
`g : N → P` be smooth at the points of the image of `f`, locally constant along `f` and regular
there, with `dim M + dim P = dim N`. Then inside any open neighbourhood `O` of the image there is a
framed tube `τ : M × P → N` around `f`, a smooth local diffeomorphism, along whose fibres `g` has
derivative the identity at the core: `v ↦ g (τ (x, v))` has derivative `id` at `v = 0`. Its normal
framing is the inverse of the identification of the normal spaces with `P` induced by `dg`. -/
theorem exists_isFramedTube_hasFDerivAt (hg : ∀ x, ContMDiffAt J 𝓘(ℝ, P) ∞ g (f x))
    (hlevel : ∀ x, ∀ᶠ y in 𝓝 x, g (f y) = g (f x))
    (hreg : ∀ x, IsRegularPoint J 𝓘(ℝ, P) g (f x))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ P = Module.finrank ℝ V)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ τ : M × P → N, IsFramedTube f τ ∧ IsLocalDiffeomorph (I.prod 𝓘(ℝ, P)) J ∞ τ ∧
      range τ ⊆ O ∧ ∀ x, HasFDerivAt (fun v ↦ g (τ (x, v))) (ContinuousLinearMap.id ℝ P) 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨τ, hτ, hτd, hτO, hτN⟩ :=
    f.exists_isFramedTube_tubeNormalMap_eq_normalSpaceEquivOfLevel_symm hn hg hlevel hreg hdim hO
      hfO
  refine ⟨τ, hτ, hτd, hτO, fun x ↦ ?_⟩
  set L := f.normalSpaceEquivOfLevel x hn (hlevel x) (hreg x) hdim
  have hτx : MDifferentiableAt (I.prod 𝓘(ℝ, P)) J τ (x, 0) :=
    (hτd (x, 0)).mdifferentiableAt (by simp)
  have hgx : MDifferentiableAt J 𝓘(ℝ, P) g (τ (x, 0)) := by
    rw [hτ.apply_zero]
    exact (hg x).mdifferentiableAt (by simp)
  have hc : HasMFDerivAt 𝓘(ℝ, P) (I.prod 𝓘(ℝ, P)) (fun v : P ↦ (x, v)) 0
      ((0 : P →L[ℝ] E).prod (ContinuousLinearMap.id ℝ P)) :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, P)) (I' := I) x (0 : P)).prodMk (hasMFDerivAt_id 0)
  refine (hgx.hasMFDerivAt.comp (0 : P) (hτx.hasMFDerivAt.comp (0 : P) hc)).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun (w : P) ↦ ?_)
  -- Unfold the composite applied to `w`: `((0).prod id) w` is `(0, w)` by definition. The rewrites
  -- `ContinuousLinearMap.comp_apply` etc. fail here, because the composite of the `mfderiv`s is
  -- formed between tangent spaces, which are the model spaces only up to definitional unfolding.
  change mfderiv J 𝓘(ℝ, P) g (τ (x, 0)) (mfderiv (I.prod 𝓘(ℝ, P)) J τ (x, 0) (0, w)) = w
  -- The fibre direction `w` is sent to a tangent vector whose normal class is `L⁻¹ w`, on which
  -- the differential of `g` is `L`.
  have hN : f.isImmersion.normalClass x hn (mfderiv (I.prod 𝓘(ℝ, P)) J τ (x, 0) (0, w)) =
      L.symm w :=
    (Manifold.IsImmersion.tubeNormalMap_apply _ _ _ _ _).symm.trans (hτN x w)
  have h : L (f.isImmersion.normalClass x hn (mfderiv (I.prod 𝓘(ℝ, P)) J τ (x, 0) (0, w))) =
      mfderiv J 𝓘(ℝ, P) g (f x) (mfderiv (I.prod 𝓘(ℝ, P)) J τ (x, 0) (0, w)) :=
    f.normalSpaceEquivOfLevel_normalClass x hn (hlevel x) (hreg x) hdim _
  rw [hN, L.apply_symm_apply] at h
  -- The differential of `g` is taken at `τ (x, 0)`, which is `f x`.
  have key : ∀ y (_ : y = f x) (v : V),
      mfderiv J 𝓘(ℝ, P) g y v = mfderiv J 𝓘(ℝ, P) g (f x) v := by
    rintro _ rfl v
    rfl
  exact (key _ (hτ.apply_zero x) _).trans h.symm

/-- **A defining function is close to the normal coordinate of the tube it frames.** Let `f` be a
smooth embedding of a compact boundaryless manifold into a Hausdorff second countable boundaryless
manifold, and let `g : N → P` be smooth on an open neighbourhood `U` of the image of `f`, vanish on
it and be regular there, with `dim M + dim P = dim N`. Then inside any open neighbourhood `O` of the
image there is a framed tube `τ : M × P → N` around `f`, a smooth local diffeomorphism, along
whose fibres `g` has derivative the identity at the core, with `‖g (τ (x, v)) - v‖ < ‖v‖` for
`v ≠ 0` near the zero section. -/
theorem exists_isFramedTube_eventually_norm_sub_lt {U : Set N} (hU : IsOpen U)
    (hfU : range f ⊆ U) (hg : ContMDiffOn J 𝓘(ℝ, P) ∞ g U) (hgf : ∀ x, g (f x) = 0)
    (hreg : ∀ x, IsRegularPoint J 𝓘(ℝ, P) g (f x))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ P = Module.finrank ℝ V)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ τ : M × P → N, IsFramedTube f τ ∧ IsLocalDiffeomorph (I.prod 𝓘(ℝ, P)) J ∞ τ ∧
      range τ ⊆ O ∧ (∀ x, HasFDerivAt (fun v ↦ g (τ (x, v))) (ContinuousLinearMap.id ℝ P) 0) ∧
      ∀ᶠ q in 𝓝ˢ {q : M × P | q.2 = 0}, q.2 ≠ 0 → ‖g (τ q) - q.2‖ < ‖q.2‖ := by
  obtain ⟨τ, hτ, hτd, hτO, hτg⟩ := f.exists_isFramedTube_hasFDerivAt
    (fun x ↦ (hg (f x) (hfU (mem_range_self x))).contMDiffAt
      (hU.mem_nhds (hfU (mem_range_self x))))
    (fun x ↦ .of_forall fun y ↦ by rw [hgf, hgf]) hreg hdim (hO.inter hU) (subset_inter hfO hfU)
  refine ⟨τ, hτ, hτd, fun _ hq ↦ (hτO hq).1, hτg, ?_⟩
  have hgτ : ContMDiff (I.prod 𝓘(ℝ, P)) 𝓘(ℝ, P) ∞ (fun q ↦ g (τ q)) :=
    hg.comp_contMDiff hτd.contMDiff fun q ↦ (hτO (mem_range_self q)).2
  have hfib (x : M) : ContDiff ℝ ∞ (fun v ↦ g (τ (x, v))) :=
    contMDiff_iff_contDiff.1 (hgτ.comp (contMDiff_const.prodMk contMDiff_id))
  let D : M × P → P →L[ℝ] P := fun q ↦ fderiv ℝ (fun v ↦ g (τ (q.1, v))) q.2
  have hD₀ (x : M) : D (x, 0) = ContinuousLinearMap.id ℝ P := (hτg x).fderiv
  refine hτ.eventually_norm_sub_lt_of_hasFDerivAt hgf
    (.of_forall fun q ↦ ((hfib q.1).differentiable (by simp) q.2).hasFDerivAt)
    (fun x ↦ continuousAt_clm_apply.2 fun w ↦ ?_) hD₀
  have h := (hgτ.contMDiffOn (s := univ)).contMDiffOn_mvfderiv_snd_apply (m := 0) isOpen_univ
    (A := fun _ ↦ w)
    (contMDiff_tangentBundle_mk_modelSpace contMDiff_snd contMDiff_const).contMDiffOn (by simp)
  refine (h.continuousOn.continuousAt Filter.univ_mem).congr (.of_forall fun q ↦ ?_)
  exact mvfderiv_eq_fderiv_apply _ _ _

end TauCeti.SmoothEmbedding

namespace TauCeti.VectorBundleOrientation

variable {F F' H G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ F H} {J : ModelWithCorners ℝ F' G} [I.Boundaryless] [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [SecondCountableTopology N] {E : N → Type}
  [TopologicalSpace (TotalSpace ℂ E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]
  (o : VectorBundleOrientation ℂ E (Fin 2)) {s : ∀ b, E b}
  (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b))
  {ι : Type*} [Fintype ι] {M : ι → Type} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, CompactSpace (M i)]
  {f : ∀ i, SmoothEmbedding I J ∞ (M i) N}

include hs in
/-- **The Euler class of a plane bundle from defining functions of the zeros of a section.** Let
`s` be a continuous section of the oriented plane bundle `E → N`, nonzero off the union of the
pairwise disjoint images of smooth embeddings `f i : M i → N` of compact boundaryless manifolds of
codimension two. Suppose that each image has an open neighbourhood `W i` meeting the union of the
images only in it, with a linear trivialization `e i` over `W i` reading the orientation as the
complex one, in which the fibre coordinate of `s` is `u i * g i ^ m i`, for `u i` vanishing nowhere
and `g i : N → ℂ` smooth on `W i`, vanishing on `W i` exactly on the image of `f i`, and regular
there. Let `θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)`
selected by the complex orientation. Then there are framed tubes `τ i : M i × ℂ → W i` around the
`f i`, smooth local diffeomorphisms framed by the differentials of the `g i`
(`v ↦ g i (τ i (x, v))` has derivative the identity at `v = 0`), whose Pontryagin–Thom collapses
`c i : N → ℂ⁺` give `e(E) = ∑ i, m i • c i^* θ`. -/
theorem exists_isFramedTube_eulerClass_eq_sum_nsmul_pontryaginThomCollapse
    (hZd : Pairwise (Disjoint on fun i ↦ range (f i)))
    (hZ : ∀ b ∉ ⋃ i, range (f i), s b ≠ 0) {W : ι → Set N} (hW : ∀ i, IsOpen (W i))
    (hZW : ∀ i, range (f i) ⊆ W i) (hWZ : ∀ i, W i ∩ (range (f i))ᶜ ⊆ (⋃ j, range (f j))ᶜ)
    (e : ι → Trivialization ℂ (π ℂ E)) [∀ i, (e i).IsLinear ℝ] (hWe : ∀ i, W i ⊆ (e i).baseSet)
    (ho : ∀ i b (hb : b ∈ W i),
      (e i).mapOrientation (Fin 2) (hWe i hb) (o b) = Complex.orientation)
    (u : ∀ i, C(W i, ℂ)) (hu : ∀ i x, u i x ≠ 0) (g : ι → N → ℂ)
    (hg : ∀ i, ContMDiffOn J 𝓘(ℝ, ℂ) ∞ (g i) (W i)) (hgf : ∀ i x, g i (f i x) = 0)
    (hg₀ : ∀ i, ∀ b ∈ W i, b ∉ range (f i) → g i b ≠ 0)
    (hreg : ∀ i x, IsRegularPoint J 𝓘(ℝ, ℂ) (g i) (f i x))
    (hdim : Module.finrank ℝ F + 2 = Module.finrank ℝ F') (m : ι → ℕ)
    (hsug : ∀ i (x : W i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    ∃ τ : ∀ i, M i × ℂ → N, ∃ h : ∀ i, IsFramedTube (f i) (τ i),
      (∀ i, IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℂ)) J ∞ (τ i)) ∧ (∀ i, range (τ i) ⊆ W i) ∧
      (∀ i x, HasFDerivAt (fun v ↦ g i (τ i (x, v))) (ContinuousLinearMap.id ℝ ℂ) 0) ∧
      o.eulerClass Complex.finrank_real_complex =
        ∑ i, m i • TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) := by
  have hdim' : Module.finrank ℝ F + Module.finrank ℝ ℂ = Module.finrank ℝ F' := by
    rwa [Complex.finrank_real_complex]
  choose τ hτ hτd hτW hτD hτg using fun i ↦ (f i).exists_isFramedTube_eventually_norm_sub_lt (hW i)
    (hZW i) (hg i) (hgf i) (hreg i) hdim' (hW i) (hZW i)
  refine ⟨τ, hτ, hτd, hτW, hτD, o.eulerClass_eq_sum_nsmul_pontryaginThomCollapse hs hτ hZd hZ hW hZW
    hWZ e hWe ho u (fun i ↦ ⟨(W i).domRestrict (g i), (hg i).continuousOn.domRestrict⟩) hu
    (fun i x hx ↦ hg₀ i x x.property hx) m hsug (fun i ↦ (hτg i).mono fun q hq _ hq₀ ↦ hq hq₀) θ hθ⟩

end TauCeti.VectorBundleOrientation
