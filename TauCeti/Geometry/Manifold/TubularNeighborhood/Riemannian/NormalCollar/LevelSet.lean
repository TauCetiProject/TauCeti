/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Along
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Unit
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Smooth
import Mathlib.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Gradient.RegularValue
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Immersion.LevelSet
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.UnitSection

/-!
# The normal exponential of a regular level set

Let `a` be a regular value of a smooth function `f` on a boundaryless Riemannian manifold `N`, let
`Σ = f⁻¹(a)` with its regular-level structure `TauCeti.regularLevelChartedSpace`, and let
`ν = grad f / |grad f|`, a unit normal field along `Σ`. The normal exponential of `Σ` is

`E (q, r) = exp_q (r ν q)`, `(q, r) ∈ Σ × ℝ`,

that is `TauCeti.Manifold.riemannianExpAlong` for the inclusion of `Σ` and the field `ν`.

* **Tube**: there is a smooth `ε : Σ → (0, ∞)` such that `E` is a diffeomorphism of
  `{(q, r) | |r| < ε q}` onto an open neighbourhood of `Σ`, on which `f (E (q, r)) - a` has the sign
  of `r` (`TauCeti.Manifold.exists_partialDiffeomorph_regularLevel`). The level set need be neither
  compact nor connected. When it is compact, `ε` can be taken constant
  (`TauCeti.Manifold.exists_partialDiffeomorph_regularLevel_of_compactSpace`).
* **Gauss lemma**: on the domain of `E`, `dE(∂_r)` is a unit vector orthogonal to `dE(u, 0)` for
  `u ∈ T_q Σ` (`TauCeti.Manifold.norm_mfderiv_riemannianExpAlong_regularLevel` and
  `TauCeti.Manifold.inner_mfderiv_riemannianExpAlong_regularLevel`).

The tube statement holds for the normal exponential of any two-sided hypersurface
(`Manifold.IsSmoothEmbedding.exists_partialDiffeomorph_riemannianExpAlong`). The sign statement
needs no further shrinking of the tube: `E` is injective there, so a normal geodesic does not return
to `Σ` inside the tube, while `f` increases along it at `r = 0`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 5 (tubular neighbourhoods and Fermi coordinates) and Chapter 6 (the
  Gauss lemma).
* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.10.
-/

public section

noncomputable section

open Bundle Function Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [J.Boundaryless] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

/-! ### The tube of a two-sided hypersurface -/

/-- **The tube of a two-sided hypersurface.** Let `f : M → N` be a smooth embedding of codimension
one into a Riemannian manifold and `ν` a smooth unit normal field along `f`. For some positive
smooth function `r` on `M`, the map `(x, t) ↦ exp_{f x} (t ν x)` is a diffeomorphism of
`{(x, t) | |t| < r x}` onto an open subset of `N`, inside any prescribed open neighbourhood `O` of
`f M`. Nonemptiness of `M` is used only to define the inverse away from the target. -/
theorem _root_.Manifold.IsSmoothEmbedding.exists_partialDiffeomorph_riemannianExpAlong
    [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I ∞ M]
    [SecondCountableTopology N] [Nonempty M]
    {f : M → N} (hf : Manifold.IsSmoothEmbedding I J ∞ f) (hdim : finrank ℝ V = finrank ℝ E + 1)
    (ν : (x : M) → TangentSpace J (f x))
    (hν : ContMDiff I J.tangent ∞ (fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)))
    (hνunit : ∀ x, ‖ν x‖ = 1 ∧ ν x ∈ orthogonalNormalSpace I J f x)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ (r : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞),
      (∀ x, 0 < r x) ∧ c.source = {p | |p.2| < r p.1} ∧ c.target ⊆ O ∧
      c.source ⊆ Manifold.riemannianExpAlongDomain J f ν ∧
      ⇑c = Manifold.riemannianExpAlong J f ν := by
  obtain ⟨f, rfl⟩ : ∃ g : SmoothEmbedding I J ∞ M N, ⇑g = f :=
    ⟨.ofIsSmoothEmbedding f hf, SmoothEmbedding.coe_ofIsSmoothEmbedding f hf⟩
  have hline : finrank ℝ ℝ = finrank ℝ V - finrank ℝ E := by
    rw [hdim, Nat.add_sub_cancel_left, finrank_self]
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let := f.normalSpaceFiberBundle hn hline
  let := f.normalSpaceVectorBundle hn hline
  obtain ⟨u, hu, hu1, huν⟩ := f.exists_intrinsicUnitSection hline ν hν hνunit
  obtain ⟨r, c, hr, hsource, htarget, hdom, hc⟩ :=
    f.exists_partialDiffeomorph_normalCollar_abs_lt hline (finrank_self ℝ) hO hfO u hu hu1
  refine ⟨r, c, hr, hsource, htarget, fun p hp ↦ ?_, funext fun p ↦ ?_⟩
  · have h := hdom p hp
    rw [f.mem_normalExpDomain] at h
    rw [Manifold.mem_riemannianExpAlongDomain, ← huν, ← map_smul]
    exact h
  · rw [hc, f.normalExp_apply, map_smul, huν, Manifold.riemannianExpAlong_def]

namespace Manifold

/-! ### The sign of a defining function on the tube -/

/-- **The sign of a function on the two sides of its level set.** Let `i : M → N` cover the level
set `f⁻¹(a)` and take values in it, and let `ν` be a field along `i` with `df(ν) > 0`. If
`E (x, r) = exp_{i x} (r ν x)` is injective on `{(x, r) | |r| < ε x}`, then `f (E (x, r)) - a` has
the sign of `r` there. -/
theorem sign_sub_riemannianExpAlong {f : N → ℝ} {a : ℝ} (hf : MDifferentiable J 𝓘(ℝ) f)
    {i : M → N} (hi : range i = f ⁻¹' {a}) {ν : (x : M) → TangentSpace J (i x)}
    (hν : ∀ x, 0 < mvfderiv J f (i x) (ν x)) {ε : M → ℝ} (hε : ∀ x, 0 < ε x)
    (hdom : {p : M × ℝ | |p.2| < ε p.1} ⊆ riemannianExpAlongDomain J i ν)
    (hinj : InjOn (riemannianExpAlong J i ν) {p : M × ℝ | |p.2| < ε p.1})
    {p : M × ℝ} (hp : |p.2| < ε p.1) :
    SignType.sign (f (riemannianExpAlong J i ν p) - a) = SignType.sign p.2 := by
  obtain ⟨x, t⟩ := p
  have hval (y : M) : f (i y) = a := hi.subset (mem_range_self y)
  rcases eq_or_ne t 0 with rfl | ht
  · simp [hval]
  have hmem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |s * t| < ε x := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans_lt hp
  -- `g s = t (f (E (x, s t)) - a)` has positive derivative at `0` and no zero on `(0, 1]`.
  let g : ℝ → ℝ := fun s ↦ t * (f (riemannianExpAlong J i ν (x, s * t)) - a)
  have hg0 : g 0 = 0 := by simp [g, hval]
  have hg' : HasDerivAt g (t * (t * mvfderiv J f (i x) (ν x))) 0 := by
    have h := ((hasDerivAt_comp_riemannianExp_smul (hf (i x)) (t • ν x)).sub_const a).const_mul t
    rw [map_smul, smul_eq_mul] at h
    simpa only [g, riemannianExpAlong_def, mul_smul] using h
  have hpos : 0 < deriv g 0 := by
    rw [hg'.deriv, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 ht) (hν x)
  have hgne (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : g s ≠ 0 := fun h ↦ by
    have hfs : f (riemannianExpAlong J i ν (x, s * t)) = a :=
      sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ht)
    obtain ⟨y, hy⟩ := hi.superset hfs
    have := hinj (x₁ := (y, 0)) (by simpa using hε y) (hmem (Ioc_subset_Icc_self hs))
      ((riemannianExpAlong_mk_zero y).trans hy)
    exact mul_ne_zero hs.1.ne' ht (congrArg Prod.snd this).symm
  -- Hence `g` is positive on `(0, 1]`, being positive near `0`.
  have hcont : ContinuousOn g (Ioc 0 1) := by
    refine continuousOn_const.mul ((hf.continuous.comp_continuousOn ?_).sub continuousOn_const)
    have hE : ContinuousOn (fun r ↦ riemannianExpAlong J i ν (x, r))
        (geodesicInterval J N (i x) (ν x)) := by
      rw [riemannianExpAlong_mk]
      exact (isGeodesicCurveOnFrom_maximalGeodesic (i x) (ν x)).isGeodesicCurveOn.continuousOn
    exact hE.comp (continuous_mul_const t).continuousOn fun s hs ↦
      mk_mem_riemannianExpAlongDomain_iff.1 (hdom (hmem (Ioc_subset_Icc_self hs)))
  have hev := (eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hg0).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨s, hs, hs1⟩ := (hev.and (Ioc_mem_nhdsGT one_pos)).exists
  have hgs : 0 < g s := by
    rwa [sub_zero, sign_pos hs1.1, sign_eq_one_iff] at hs
  have hg1 : 0 < g 1 := by
    by_contra! h
    obtain ⟨s', hs', h0⟩ := isPreconnected_Ioc.intermediate_value
      (right_mem_Ioc.2 one_pos) hs1 hcont ⟨h, hgs.le⟩
    exact hgne s' hs' h0
  simp only [g, one_mul] at hg1
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hg1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sign_pos h1, sign_pos h2]
  · rw [sign_neg h1, sign_neg h2]

/-! ### Regular level sets -/

section RegularLevel

variable {f : N → ℝ} {a : ℝ}

omit [T2Space N] in
/-- The unit gradient along the inclusion of a regular level set is smooth. -/
theorem contMDiff_normalize_mgradient_regularLevel {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue J 𝓘(ℝ) f a) (hn : finrank ℝ V - finrank ℝ ℝ = n) :
    letI := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
    ContMDiff 𝓘(ℝ, Fin n → ℝ) J.tangent ∞ fun q : {x : N // f x = a} ↦
      (⟨q, NormedSpace.normalize (mgradient J f q)⟩ : TangentBundle J N) := by
  let := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  exact fun q ↦ (contMDiffAt_normalize_mgradient (n := ∞) (by simpa using hf q)
    (hreg.isRegularPoint q.property).mgradient_ne_zero).comp q
      ((isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hf x) hreg hn).contMDiff q)

omit [T2Space N] [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] in
/-- The unit gradient of `f` is a unit normal vector of a regular level set of `f`. -/
theorem normalize_mgradient_regularLevel_mem_orthogonalNormalSpace {n : ℕ}
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hreg : IsRegularValue J 𝓘(ℝ) f a)
    (hn : finrank ℝ V - finrank ℝ ℝ = n) (q : {x : N // f x = a}) :
    letI := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
    ‖NormedSpace.normalize (mgradient J f q)‖ = 1 ∧
      NormedSpace.normalize (mgradient J f q) ∈
        orthogonalNormalSpace 𝓘(ℝ, Fin n → ℝ) J (Subtype.val : {x : N // f x = a} → N) q := by
  let := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  refine ⟨NormedSpace.norm_normalize (hreg.isRegularPoint q.property).mgradient_ne_zero, ?_⟩
  exact Submodule.smul_mem _ _ (eventually_mgradient_mem_orthogonalNormalSpace
    (.of_forall fun y ↦ y.property.trans q.property.symm)).self_of_nhds

/-- **`dE(∂_r)` is a unit vector** for the normal exponential
`E (q, r) = exp_q (r grad f q / |grad f q|)` of a regular level set of `f`. -/
theorem norm_mfderiv_riemannianExpAlong_regularLevel {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue J 𝓘(ℝ) f a) (hn : finrank ℝ V - finrank ℝ ℝ = n)
    {q : {x : N // f x = a}} {r : ℝ}
    (hqr : (q, r) ∈ riemannianExpAlongDomain J (Subtype.val : {x : N // f x = a} → N)
      fun q ↦ NormedSpace.normalize (mgradient J f q)) :
    letI := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
    ‖mfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ)) J
        (riemannianExpAlong J (Subtype.val : {x : N // f x = a} → N)
          fun q ↦ NormedSpace.normalize (mgradient J f q)) (q, r) (0, (1 : ℝ))‖ = 1 := by
  let := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
  exact (norm_mfderiv_riemannianExpAlong_inr
    ((contMDiff_normalize_mgradient_regularLevel hf hreg hn).of_le (by simp)) hqr).trans
      (normalize_mgradient_regularLevel_mem_orthogonalNormalSpace hf hreg hn q).1

/-- **The Gauss lemma for a regular level set.** For the normal exponential
`E (q, r) = exp_q (r grad f q / |grad f q|)` of a regular level set `Σ` of `f`, the vector
`dE(∂_r)` is orthogonal to `dE(u, 0)` for every `u ∈ T_q Σ`, at every point of the domain. -/
theorem inner_mfderiv_riemannianExpAlong_regularLevel {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue J 𝓘(ℝ) f a) (hn : finrank ℝ V - finrank ℝ ℝ = n)
    {q : {x : N // f x = a}} {r : ℝ}
    (hqr : (q, r) ∈ riemannianExpAlongDomain J (Subtype.val : {x : N // f x = a} → N)
      fun q ↦ NormedSpace.normalize (mgradient J f q)) :
    letI := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
    ∀ u : TangentSpace 𝓘(ℝ, Fin n → ℝ) q,
      ⟪mfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ)) J
          (riemannianExpAlong J (Subtype.val : {x : N // f x = a} → N)
            fun q ↦ NormedSpace.normalize (mgradient J f q)) (q, r) (0, (1 : ℝ)),
        mfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ)) J
          (riemannianExpAlong J (Subtype.val : {x : N // f x = a} → N)
            fun q ↦ NormedSpace.normalize (mgradient J f q)) (q, r) (u, (0 : ℝ))⟫_ℝ = 0 := by
  let := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
  have := isManifold_regularLevel (by simp) (fun x _ ↦ hf x) hreg hn
  have hν := normalize_mgradient_regularLevel_mem_orthogonalNormalSpace hf hreg hn
  exact inner_mfderiv_riemannianExpAlong_eq_zero BoundarylessManifold.isInteriorPoint
    ((contMDiff_normalize_mgradient_regularLevel hf hreg hn).of_le (by simp))
    (.of_forall fun q' ↦ (hν q').1.trans (hν q).1.symm) (hν q).2 hqr

variable [SecondCountableTopology N] [Nonempty {x : N // f x = a}]

/-- **The tube of a regular level set.** Let `a` be a regular value of a smooth function `f` on a
Riemannian manifold, `Σ = f⁻¹(a)` and `E (q, r) = exp_q (r grad f q / |grad f q|)`. There is a
positive smooth function `ε` on `Σ` such that `E` is a diffeomorphism of `{(q, r) | |r| < ε q}` onto
an open neighbourhood of `Σ`, inside any prescribed open neighbourhood `O` of `Σ`, and
`f (E (q, r)) - a` has the sign of `r` there. Neither compactness nor connectedness of `Σ` is
needed. -/
theorem exists_partialDiffeomorph_regularLevel {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue J 𝓘(ℝ) f a) (hn : finrank ℝ V - finrank ℝ ℝ = n)
    {O : Set N} (hO : IsOpen O) (hfO : f ⁻¹' {a} ⊆ O) :
    letI := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
    ∃ (ε : C^∞⟮𝓘(ℝ, Fin n → ℝ), {x : N // f x = a}; 𝓘(ℝ), ℝ⟯)
      (c : PartialDiffeomorph (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)) J ({x : N // f x = a} × ℝ) N ∞),
      (∀ q, 0 < ε q) ∧ c.source = {p | |p.2| < ε p.1} ∧ f ⁻¹' {a} ⊆ c.target ∧ c.target ⊆ O ∧
      c.source ⊆ riemannianExpAlongDomain J (Subtype.val : {x : N // f x = a} → N)
        (fun q ↦ NormedSpace.normalize (mgradient J f q)) ∧
      ⇑c = riemannianExpAlong J (Subtype.val : {x : N // f x = a} → N)
        (fun q ↦ NormedSpace.normalize (mgradient J f q)) ∧
      ∀ p ∈ c.source, SignType.sign (f (c p) - a) = SignType.sign p.2 := by
  let := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
  have := isManifold_regularLevel (by simp) (fun x _ ↦ hf x) hreg hn
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have hdim : finrank ℝ V = finrank ℝ (Fin n → ℝ) + 1 := by
    obtain ⟨q⟩ := ‹Nonempty {x : N // f x = a}›
    have h := (hreg.isRegularPoint q.property).finrank_ker_mfderiv_add_finrank
    rw [finrank_self] at h hn
    rw [finrank_fin_fun]
    omega
  obtain ⟨ε, c, hε, hsource, htarget, hdom, hc⟩ :=
    (isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hf x) hreg
      hn).exists_partialDiffeomorph_riemannianExpAlong hdim
      (fun q ↦ NormedSpace.normalize (mgradient J f q))
      (contMDiff_normalize_mgradient_regularLevel hf hreg hn)
      (normalize_mgradient_regularLevel_mem_orthogonalNormalSpace hf hreg hn) hO
      (Subtype.range_val.trans_subset hfO)
  refine ⟨ε, c, hε, hsource, fun x hx ↦ ?_, htarget, hdom, hc, fun p hp ↦ ?_⟩
  · have h := c.map_source (x := (⟨x, hx⟩, 0)) (by simpa [hsource] using hε ⟨x, hx⟩)
    rwa [hc, riemannianExpAlong_mk_zero] at h
  · rw [hc]
    rw [hsource] at hdom hp
    refine sign_sub_riemannianExpAlong (hf.mdifferentiable (by simp)) Subtype.range_val
      (fun q ↦ ?_) hε hdom ?_ hp
    · rw [mvfderiv_normalize_mgradient]
      exact norm_pos_iff.2 (hreg.isRegularPoint q.property).mgradient_ne_zero
    · have hinj := c.injOn
      rwa [hc, hsource] at hinj

/-- **The tube of a compact regular level set.** If the regular level set `Σ = f⁻¹(a)` is compact,
the radius `ε` of `TauCeti.Manifold.exists_partialDiffeomorph_regularLevel` can be taken constant:
`E (q, r) = exp_q (r grad f q / |grad f q|)` is a diffeomorphism of `Σ × (-ε, ε)` onto an open
neighbourhood of `Σ`, inside any prescribed open neighbourhood `O` of `Σ`, and `f (E (q, r)) - a`
has the sign of `r` there. -/
theorem exists_partialDiffeomorph_regularLevel_of_compactSpace [CompactSpace {x : N // f x = a}]
    {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue J 𝓘(ℝ) f a) (hn : finrank ℝ V - finrank ℝ ℝ = n)
    {O : Set N} (hO : IsOpen O) (hfO : f ⁻¹' {a} ⊆ O) :
    letI := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
    ∃ ε > 0,
      ∃ c : PartialDiffeomorph (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)) J ({x : N // f x = a} × ℝ) N ∞,
      c.source = univ ×ˢ Ioo (-ε) ε ∧ f ⁻¹' {a} ⊆ c.target ∧ c.target ⊆ O ∧
      c.source ⊆ riemannianExpAlongDomain J (Subtype.val : {x : N // f x = a} → N)
        (fun q ↦ NormedSpace.normalize (mgradient J f q)) ∧
      ⇑c = riemannianExpAlong J (Subtype.val : {x : N // f x = a} → N)
        (fun q ↦ NormedSpace.normalize (mgradient J f q)) ∧
      ∀ p ∈ c.source, SignType.sign (f (c p) - a) = SignType.sign p.2 := by
  let := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
  obtain ⟨r, c, hr, hsource, -, htarget, hdom, hc, hsign⟩ :=
    exists_partialDiffeomorph_regularLevel hf hreg hn hO hfO
  obtain ⟨q₀, -, hq₀⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty r.contMDiff.continuous.continuousOn
  have hS : IsOpen ((univ : Set {x : N // f x = a}) ×ˢ Ioo (-r q₀) (r q₀)) :=
    isOpen_univ.prod isOpen_Ioo
  have hle : (univ : Set {x : N // f x = a}) ×ˢ Ioo (-r q₀) (r q₀) ⊆ c.source := by
    rw [hsource]
    exact fun p hp ↦ (abs_lt.2 hp.2).trans_le (hq₀ (mem_univ p.1))
  have hsource' : (c.restrOpen _ hS).source = univ ×ˢ Ioo (-r q₀) (r q₀) := by
    rw [PartialDiffeomorph.restrOpen_source, inter_eq_right.2 hle]
  have hcoe : ⇑(c.restrOpen _ hS) = ⇑c := PartialDiffeomorph.coe_restrOpen ..
  refine ⟨r q₀, hr q₀, c.restrOpen _ hS, hsource', fun x hx ↦ ?_, ?_, ?_, hcoe.trans hc, ?_⟩
  · have h := (c.restrOpen _ hS).map_source (x := (⟨x, hx⟩, 0)) (by
      rw [hsource']
      exact ⟨mem_univ _, by simpa using hr q₀⟩)
    rwa [hcoe, hc, riemannianExpAlong_mk_zero] at h
  · rintro y hy
    obtain ⟨p, hp, rfl⟩ := (c.restrOpen _ hS).image_source_eq_target.superset hy
    rw [hsource'] at hp
    rw [hcoe]
    exact htarget (c.map_source (hle hp))
  · exact hsource'.subset.trans (hle.trans hdom)
  · intro p hp
    rw [hcoe]
    exact hsign p (hle (hsource'.subset hp))

end RegularLevel

end Manifold

end TauCeti
