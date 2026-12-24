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
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.RegularValue
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Immersion.LevelSet

/-!
# The normal exponential of a regular level set

Let `a` be a regular value of a smooth function `f` on a boundaryless Riemannian manifold `N`, let
`Σ = f⁻¹(a)` with its regular-level structure `TauCeti.regularLevelChartedSpace`, and let
`ν = grad f / |grad f|`, a unit normal field along `Σ`. The normal exponential of `Σ` is

`E (q, r) = exp_q (r ν q)`, `(q, r) ∈ Σ × ℝ`,

that is `TauCeti.Manifold.riemannianExpAlong` for the inclusion of `Σ` and the field `ν`.

* **Tube**: there is a smooth `ε : Σ → (0, ∞)` such that `E` is a diffeomorphism of
  `{(q, r) | |r| < ε q}` onto an open neighbourhood of `Σ`, on which `f (E (q, r)) - a` has the sign
  of `r` (`TauCeti.Manifold.exists_partialDiffeomorph_riemannianExpAlong_coe_regularLevel`). The
  level set need be neither compact nor connected. When it is compact, `ε` can be taken constant.
* **Gauss lemma**: on the domain of `E`, `dE(∂_r)` is a unit vector orthogonal to `dE(u, 0)` for
  `u ∈ T_q Σ` (`TauCeti.Manifold.norm_mfderiv_riemannianExpAlong_inr_regularLevel` and
  `TauCeti.Manifold.inner_mfderiv_riemannianExpAlong_regularLevel_eq_zero`).

The tube with a constant radius for a compact level set is
`TauCeti.Manifold.exists_partialDiffeomorph_riemannianExpAlong_coe_regularLevel_of_compactSpace`.

The tube statement holds for the normal exponential of any two-sided hypersurface
(`Manifold.IsSmoothEmbedding.exists_partialDiffeomorph_riemannianExpAlong`), and `ν` is a smooth
unit normal field along `Σ` (`TauCeti.contMDiff_normalize_mgradient_regularLevel`,
`TauCeti.IsRegularValue.norm_normalize_mgradient` and
`TauCeti.normalize_mgradient_regularLevel_mem_orthogonalNormalSpace`). The sign statement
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

variable {V G M N : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [J.Boundaryless] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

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
  have hpos : 0 < t * (t * mvfderiv J f (i x) (ν x)) := by
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.2 ht) (hν x)
  have hgne (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : g s ≠ 0 := fun h ↦ by
    have hfs : f (riemannianExpAlong J i ν (x, s * t)) = a :=
      sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ht)
    obtain ⟨y, hy⟩ := hi.superset hfs
    have := hinj (x₁ := (y, 0)) (by simpa using hε y) (hmem (Ioc_subset_Icc_self hs))
      ((riemannianExpAlong_mk_zero y).trans hy)
    exact mul_ne_zero hs.1.ne' ht (congrArg Prod.snd this).symm
  have hcont : ContinuousOn g (Icc 0 1) := by
    refine continuousOn_const.mul ((hf.continuous.comp_continuousOn ?_).sub continuousOn_const)
    have hE : ContinuousOn (fun r ↦ riemannianExpAlong J i ν (x, r))
        (geodesicInterval J N (i x) (ν x)) := by
      rw [riemannianExpAlong_mk]
      exact (isGeodesicCurveOnFrom_maximalGeodesic (i x) (ν x)).isGeodesicCurveOn.continuousOn
    exact hE.comp (continuous_mul_const t).continuousOn fun s hs ↦
      mk_mem_riemannianExpAlongDomain_iff.1 (hdom (hmem hs))
  -- Hence `g` crosses the level `0` only at `s = 0`, upwards, and is positive at `s = 1`.
  have hg1 : 0 < g 1 := by
    refine lt_image_of_deriv_pos_boundary (g' := fun _ ↦ t * (t * mvfderiv J f (i x) (ν x)))
      hcont (fun s hs hgs ↦ ?_) hg0.ge ⟨one_pos, le_rfl⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact ⟨hg', hpos⟩
    · exact absurd hgs (hgne s ⟨hs0, hs.2⟩)
  simp only [g, one_mul] at hg1
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hg1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sign_pos h1, sign_pos h2]
  · rw [sign_neg h1, sign_neg h2]

/-! ### Regular level sets -/

section RegularLevel

variable {f : N → ℝ} {a : ℝ}

/-- **`dE(∂_r)` is a unit vector** for the normal exponential
`E (q, r) = exp_q (r grad f q / |grad f q|)` of a regular level set of `f`. -/
theorem norm_mfderiv_riemannianExpAlong_inr_regularLevel {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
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
    ((contMDiff_normalize_mgradient_regularLevel hf hreg hn q).of_le (by simp)) hqr).trans
      (hreg.norm_normalize_mgradient q.property)

/-- **The Gauss lemma for a regular level set.** For the normal exponential
`E (q, r) = exp_q (r grad f q / |grad f q|)` of a regular level set `Σ` of `f`, the vector
`dE(∂_r)` is orthogonal to `dE(u, 0)` for every `u ∈ T_q Σ`, at every point of the domain. -/
theorem inner_mfderiv_riemannianExpAlong_regularLevel_eq_zero {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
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
  have hν (q : {x : N // f x = a}) := hreg.norm_normalize_mgradient q.property
  exact inner_mfderiv_riemannianExpAlong_eq_zero BoundarylessManifold.isInteriorPoint
    ((contMDiff_normalize_mgradient_regularLevel hf hreg hn).of_le (by simp))
    (.of_forall fun q' ↦ (hν q').trans (hν q).symm)
    (normalize_mgradient_regularLevel_mem_orthogonalNormalSpace hf hreg hn q) hqr

variable [SecondCountableTopology N] [Nonempty {x : N // f x = a}]

/-- **The tube of a regular level set.** Let `a` be a regular value of a smooth function `f` on a
Riemannian manifold, `Σ = f⁻¹(a)` and `E (q, r) = exp_q (r grad f q / |grad f q|)`. There is a
positive smooth function `ε` on `Σ` such that `E` is a diffeomorphism of `{(q, r) | |r| < ε q}` onto
an open neighbourhood of `Σ`, inside any prescribed open neighbourhood `O` of `Σ`, and
`f (E (q, r)) - a` has the sign of `r` there. Neither compactness nor connectedness of `Σ` is
needed. -/
theorem exists_partialDiffeomorph_riemannianExpAlong_coe_regularLevel {n : ℕ}
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hreg : IsRegularValue J 𝓘(ℝ) f a)
    (hn : finrank ℝ V - finrank ℝ ℝ = n) {O : Set N} (hO : IsOpen O) (hfO : f ⁻¹' {a} ⊆ O) :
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
  obtain ⟨ε, c, hε, hsource, hrange, htarget, hdom, hc⟩ :=
    (isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hf x) hreg
      hn).exists_partialDiffeomorph_riemannianExpAlong hdim
      (fun q ↦ NormedSpace.normalize (mgradient J f q))
      (contMDiff_normalize_mgradient_regularLevel hf hreg hn)
      (fun q ↦ ⟨hreg.norm_normalize_mgradient q.property,
        normalize_mgradient_regularLevel_mem_orthogonalNormalSpace hf hreg hn q⟩) hO
      (Subtype.range_val.trans_subset hfO)
  refine ⟨ε, c, hε, hsource, fun x hx ↦ hrange ⟨⟨x, hx⟩, rfl⟩, htarget, hdom, hc,
    fun p hp ↦ ?_⟩
  · rw [hc]
    rw [hsource] at hdom hp
    refine sign_sub_riemannianExpAlong (hf.mdifferentiable (by simp)) Subtype.range_val
      (fun q ↦ ?_) hε hdom ?_ hp
    · rw [mvfderiv_normalize_mgradient]
      exact norm_pos_iff.2 (hreg.isRegularPoint q.property).mgradient_ne_zero
    · have hinj := c.injOn
      rwa [hc, hsource] at hinj

/-- **The tube of a compact regular level set.** If the regular level set `Σ = f⁻¹(a)` is compact,
the radius `ε` of `TauCeti.Manifold.exists_partialDiffeomorph_riemannianExpAlong_coe_regularLevel`
can be taken constant: `E (q, r) = exp_q (r grad f q / |grad f q|)` is a diffeomorphism of
`Σ × (-ε, ε)` onto an open neighbourhood of `Σ`, inside any prescribed open neighbourhood `O` of
`Σ`, and `f (E (q, r)) - a` has the sign of `r` there. -/
theorem exists_partialDiffeomorph_riemannianExpAlong_coe_regularLevel_of_compactSpace
    [CompactSpace {x : N // f x = a}] {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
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
    exists_partialDiffeomorph_riemannianExpAlong_coe_regularLevel hf hreg hn hO hfO
  obtain ⟨ε, hε, c', hsource', hle, htarget', h0, hc'⟩ :=
    c.exists_source_eq_univ_prod_Ioo r.contMDiff.continuous hr hsource.ge
  refine ⟨ε, hε, c', hsource', fun x hx ↦ ?_, htarget'.trans htarget, hle.trans hdom,
    hc'.trans hc, fun p hp ↦ hc' ▸ hsign p (hle hp)⟩
  simpa [hc, riemannianExpAlong_mk_zero] using h0 ⟨x, hx⟩

end RegularLevel

end Manifold

end TauCeti
