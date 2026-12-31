/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.EveryDegree
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.Comparison
import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.SmallComplex
import TauCeti.Geometry.Manifold.Morse.IsometricChart

/-!
# The Witten integration map is an isomorphism on cohomology, in every degree

Let `f` be a Morse function on a compact oriented manifold `M` modelled on `ℝⁿ`, with a Morse–Smale
adapted pseudo-gradient and orientation data of its unstable manifolds. For every `t : ℝ` the
Witten integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegral`) carries `d_t`-closed forms, for
Witten's differential `d_t = e^{-t f} d e^{t f}`, to Morse cocycles, and `d_t`-exact forms to Morse
coboundaries. This file proves that it induces an isomorphism from the cohomology of `d_t` to the
real Morse cohomology, in every degree. For `t = 0` this says that integration over the unstable
manifolds identifies de Rham cohomology with real Morse cohomology.

No metric appears in the statements, and `t` is arbitrary. Every dimension is allowed, including
zero.

## The argument

Choose a Riemannian metric which is Euclidean near the critical points, in Morse charts. For large
`t`, the map `I_t` is bijective from the small complex `S_t`, spanned by the eigenforms of the
Witten Laplacian with eigenvalue at most `1`, to the Morse cochains
(`IsMorseSmale.eventually_forall_bijective_domRestrict_wittenIntegral` in the namespace
`TauCeti.IsAdaptedPseudoGradient`). Fix such a `t`. The differential `d_t` preserves `S_t`, and
`I_t (d_t θ) = -(I_t θ) ∘ ∂`.

* A Morse cocycle `a` is `I_t s` for some `s` in `S_t`. Then `d_t s` lies in `S_t` and has integral
  `-(a ∘ ∂) = 0`, so `d_t s = 0`.
* Let `α` be `d_t`-closed with `I_t α` a coboundary. By the Hodge theorem `α = s + d_t g` with `s`
  in `S_t`, and `I_t s = b ∘ ∂` is again a coboundary. Write `b = I_t r` with `r` in `S_t`. Then
  `s + d_t r` lies in `S_t` and has integral zero, so it vanishes, and `α = d_t (g - r)`.

Multiplication by `e^{(s - t) f}` carries `d_s` to `d_t`
(`TauCeti.wittenExtDerivₗ_expSMulEquiv_sub`) and `I_s` to `I_t`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegral_expSMulEquiv_sub`), so the result for
one parameter gives it for all of them.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `wittenIntegralHom`: the Witten integration map as a map of cochain complexes, `(-1)^k I_t` in
  degree `k`, from the Witten complex to the real Morse cochain complex.
* `unstableIntegralHom`: integration over the unstable manifolds, as a map of cochain complexes from
  the de Rham complex.
* `deRhamCohomologyEquiv`: the isomorphism from de Rham cohomology to real Morse cohomology.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_wittenExtDerivₗ_eq_zero_and_wittenIntegral_eq`: every Morse cocycle is the integral of a
  `d_t`-closed form.
* `exists_wittenExtDerivₗ_eq_iff_exists_wittenIntegral_eq_comp`: a `d_t`-closed form is `d_t`-exact
  exactly when its integral is a Morse coboundary. The refinement
  `exists_wittenExtDerivₗ_eq_and_wittenIntegral_eq` prescribes the integral of the primitive.
* `eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegral_eq_zero`: in degree zero, `I_t` is injective
  on the kernel of `d_t`.
* `mem_exactForms_iff_exists_unstableIntegral_eq`: the exactness criterion for closed forms, in
  terms of their integrals over the unstable manifolds.
* `quasiIso_wittenIntegralHom`, `quasiIso_unstableIntegralHom`: the two maps of complexes are
  quasi-isomorphisms.

The comparison theorems of `TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.DegreeZero`,
`TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.Exactness` and
`TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.TopDegree` treat degree zero on connected
manifolds, degree one, and the top degree on connected oriented manifolds, by direct arguments. The
first two need no orientation of `M`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the comparison of the
  Witten complex with the Morse complex by integration over the unstable manifolds).
-/

noncomputable section

open Bundle CategoryTheory Filter Function Manifold Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] {k : ℕ}
  {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {X : (x : M) → TangentSpace 𝓘(ℝ, CoordinateSpace n) x}
  {hX : IsAdaptedPseudoGradient (⇑f) X} {𝔬 : MorseOrientation (⇑f) X}
  {hf : IsMorse 𝓘(ℝ, CoordinateSpace n) f}

/-! ### The comparison for one parameter -/

section SmallComplex

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] {m l : ℕ}
  {o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)} {t : ℝ} {Ω : Set ℝ}

/-- If `I_t` is bijective from the spectral subcomplex to the Morse cochains in degree `k` and
injective in degree `k + 1`, every Morse cocycle of degree `k` is the integral of a `d_t`-closed
form. -/
private theorem exists_wittenExtDerivₗ_eq_zero_and_wittenIntegral_eq_of_bijective
    (h : hX.IsMorseSmale) (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m)
    (hsurj : Surjective ((h.wittenIntegral 𝔬 hf t).domRestrict
      (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω)))
    (hinj : Injective ((h.wittenIntegral 𝔬 hf t).domRestrict
      (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω)))
    {a : ({p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
      manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k} →₀ ℤ) →ₗ[ℤ] ℝ}
    (ha : a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ k = 0) :
    ∃ θ, wittenExtDerivₗ f t k θ = 0 ∧ h.wittenIntegral 𝔬 hf t θ = a := by
  obtain ⟨⟨s, hs⟩, rfl⟩ := hsurj a
  rw [LinearMap.domRestrict_apply] at ha
  -- `d_t s` lies in the spectral subcomplex, and its integral is `-(a ∘ ∂) = 0`.
  have hds := wittenExtDerivₗ_mem_pointSpectralSubspace_wittenLaplacian o f t hkl hkl' hs
  refine ⟨s, congrArg Subtype.val (hinj (a₁ := ⟨_, hds⟩) (a₂ := 0) ?_), rfl⟩
  rw [LinearMap.domRestrict_apply, h.wittenIntegral_wittenExtDerivₗ, ha, neg_zero, map_zero]

/-- If `0 ∈ Ω`, every `d_t`-closed form differs from a cocycle of the spectral subcomplex by a
`d_t`-exact form. -/
private theorem exists_mem_wittenSpectralCocycles_expSMulEquiv_sub_mem_exactForms
    (hkl : k + l = m) (hΩ : 0 ∈ Ω) {α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k}
    (hα : wittenExtDerivₗ f t k α = 0) :
    ∃ s ∈ wittenSpectralCocycles o f t hkl Ω,
      expSMulEquiv k f t (α - s) ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M k := by
  obtain ⟨s, hs⟩ := wittenSpectralCocycles.toDeRhamCohomology_surjective o f t hkl hΩ
    (deRhamCohomology.mk _ k ⟨_, (expSMulEquiv_mem_closedForms_iff f t α).2 hα⟩)
  rw [eq_comm, wittenSpectralCocycles.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_mk_iff,
    ← map_sub] at hs
  exact ⟨s, s.property, hs⟩

/-- If `0 ∈ Ω` and `I_t` is injective on the spectral subcomplex in degree `k + 1` and onto the
Morse cochains from degree `k`, a `d_t`-closed form whose integral is a coboundary is
`d_t`-exact. -/
private theorem exists_wittenExtDerivₗ_eq_of_bijective
    (h : hX.IsMorseSmale) (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) (hΩ : 0 ∈ Ω)
    (hsurj : Surjective ((h.wittenIntegral 𝔬 hf t).domRestrict
      (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω)))
    (hinj : Injective ((h.wittenIntegral 𝔬 hf t).domRestrict
      (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω)))
    {α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} (hα : wittenExtDerivₗ f t (k + 1) α = 0)
    {a : ({p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
      manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k} →₀ ℤ) →ₗ[ℤ] ℝ}
    (ha : h.wittenIntegral 𝔬 hf t α = a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ k) :
    ∃ g, wittenExtDerivₗ f t k g = α := by
  -- Write `α = s + d_t g` with `s` in the spectral subcomplex.
  obtain ⟨s, hs, hαs⟩ :=
    exists_mem_wittenSpectralCocycles_expSMulEquiv_sub_mem_exactForms (o := o) hkl hΩ hα
  obtain ⟨g, hg⟩ := (exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms f t _).2 hαs
  -- The integral of `s` is a coboundary `b ∘ ∂`, and `b` is the integral of some `r` in the
  -- spectral subcomplex. So `s + d_t r` lies in it and has integral zero.
  obtain ⟨⟨r, hr⟩, hra⟩ := hsurj (a + h.wittenIntegral 𝔬 hf t g)
  rw [LinearMap.domRestrict_apply] at hra
  have hmem := add_mem ((mem_wittenSpectralCocycles o f t hkl s).1 hs).1
    (wittenExtDerivₗ_mem_pointSpectralSubspace_wittenLaplacian o f t hkl hkl' hr)
  have hzero : s + wittenExtDerivₗ f t k r = 0 :=
    congrArg Subtype.val (hinj (a₁ := ⟨_, hmem⟩) (a₂ := 0) <| by
      rw [LinearMap.domRestrict_apply, map_zero, map_add, h.wittenIntegral_wittenExtDerivₗ, hra,
        ← sub_sub_cancel α s, ← hg, map_sub, ha, h.wittenIntegral_wittenExtDerivₗ,
        LinearMap.add_comp]
      abel)
  exact ⟨g - r, by rw [map_sub, hg, sub_sub, hzero, sub_zero]⟩

/-- If `0 ∈ Ω` and `I_t` is injective on the spectral subcomplex in degree `0`, it is injective on
the kernel of `d_t` on functions. -/
private theorem eq_zero_of_wittenIntegral_eq_zero_of_injective
    (h : hX.IsMorseSmale) (hl : 0 + l = m) (hΩ : 0 ∈ Ω)
    (hinj : Injective ((h.wittenIntegral 𝔬 hf t).domRestrict
      (Module.End.pointSpectralSubspace (wittenLaplacian o f t hl) Ω)))
    {g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} (hg : wittenExtDerivₗ f t 0 g = 0)
    (hg0 : h.wittenIntegral 𝔬 hf t g = 0) : g = 0 := by
  obtain ⟨s, hs, hgs⟩ :=
    exists_mem_wittenSpectralCocycles_expSMulEquiv_sub_mem_exactForms (o := o) hl hΩ hg
  -- There are no exact functions, so `g` lies in the spectral subcomplex.
  rw [exactForms_zero, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff, sub_eq_zero] at hgs
  subst hgs
  exact congrArg Subtype.val (hinj (a₁ := ⟨g, ((mem_wittenSpectralCocycles o f t hl g).1 hs).1⟩)
    (a₂ := 0) (by rw [LinearMap.domRestrict_apply, hg0, map_zero]))

end SmallComplex

/-- In dimension zero every point is critical of index `0`, so a function whose Witten integral
vanishes is zero. -/
private theorem IsMorseSmale.eq_zero_of_wittenIntegral_eq_zero_of_subsingleton
    [Subsingleton (CoordinateSpace n)] (h : hX.IsMorseSmale) {t : ℝ}
    {g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} (hg : h.wittenIntegral 𝔬 hf t g = 0) :
    g = 0 := by
  refine Subtype.ext <| funext fun x ↦ ?_
  ext v
  let p : {p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
      manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = 0} :=
    ⟨⟨x, (criticalPoints_eq_univ_of_subsingleton (I := 𝓘(ℝ, CoordinateSpace n)) (f := f)).symm ▸
      mem_univ x⟩,
      manifoldMorseIndex_eq_zero_of_subsingleton⟩
  have hp := LinearMap.congr_fun hg (Finsupp.single p 1)
  rw [h.wittenIntegral_eq_wittenIntegralZero, 𝔬.wittenIntegralZero_single, LinearMap.zero_apply,
    Int.cast_one, one_mul, mul_eq_zero, mul_eq_zero] at hp
  have hη := 𝔬.augmentationSign_mul_self (R := ℝ) p.property
  rw [Subsingleton.elim v 0]
  exact (hp.resolve_left fun h0 ↦ by simp [h0] at hη).resolve_left (Real.exp_pos _).ne'

/-- For some `t`, the maps `I_t` satisfy the comparison with the Morse complex in all degrees: this
is the case where `I_t` is bijective from the small complex of a metric which is Euclidean near the
critical points, together with the case of dimension zero. -/
private theorem IsMorseSmale.exists_comparison (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n)))) :
    ∃ t : ℝ,
      (∀ g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0, wittenExtDerivₗ f t 0 g = 0 →
        h.wittenIntegral 𝔬 hf t g = 0 → g = 0) ∧
      (∀ (k : ℕ) (a : ({p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
          manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k} →₀ ℤ) →ₗ[ℤ] ℝ),
        a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ k = 0 →
          ∃ θ, wittenExtDerivₗ f t k θ = 0 ∧ h.wittenIntegral 𝔬 hf t θ = a) ∧
      ∀ (k : ℕ) (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)),
        wittenExtDerivₗ f t (k + 1) α = 0 →
          ∀ a, h.wittenIntegral 𝔬 hf t α = a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ k →
            ∃ g, wittenExtDerivₗ f t k g = α := by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨0, fun g _ hg ↦ h.eq_zero_of_wittenIntegral_eq_zero_of_subsingleton hg,
      fun k a _ ↦ ?_, fun k α _ _ _ ↦ ⟨0, ?_⟩⟩
    · obtain ⟨θ, hθ⟩ := h.wittenIntegral_surjective (𝔬 := 𝔬) (hf := hf) 0 a
      exact ⟨θ, by rw [wittenExtDerivₗ_eq_zero_of_finrank_le (by simp), LinearMap.zero_apply], hθ⟩
    · rw [map_zero, α.eq_zero_of_finrank_lt (by simp)]
  have : NeZero n := ⟨hn.ne'⟩
  -- A metric which is Euclidean near the critical points, in Morse charts.
  obtain ⟨g, φ, hφ, -⟩ :=
    isCompact_univ.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_euclideanChart
      hf.contMDiff fun _ _ hx ↦ hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hx
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) := ⟨⟨g.inner, g.contMDiff, g.inner_eq⟩⟩
  obtain ⟨t, ht⟩ := (h.eventually_forall_bijective_domRestrict_wittenIntegral (𝔬 := 𝔬) (hf := hf) o
    (fun x ↦ φ ⟨x, x.property, mem_univ _⟩) (fun x ↦ hφ ⟨x, x.property, mem_univ _⟩)
    one_pos).exists
  have h0 : (0 : ℝ) ∈ Iic 1 := zero_le_one
  refine ⟨t, fun g hg ↦ eq_zero_of_wittenIntegral_eq_zero_of_injective h (zero_add _) h0
    (ht _ _ _).1 hg, fun k a ha ↦ ?_, fun k α hα a ha ↦ ?_⟩
  · rcases le_or_gt (finrank ℝ (CoordinateSpace n)) k with hk | hk
    · obtain ⟨θ, hθ⟩ := h.wittenIntegral_surjective (𝔬 := 𝔬) (hf := hf) t a
      exact ⟨θ, by rw [wittenExtDerivₗ_eq_zero_of_finrank_le hk, LinearMap.zero_apply], hθ⟩
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt hk
      exact exists_wittenExtDerivₗ_eq_zero_and_wittenIntegral_eq_of_bijective (o := o) (l := l) h
        (by omega) (by omega) (ht _ _ _).2 (ht _ _ _).1 ha
  · rcases lt_or_ge (finrank ℝ (CoordinateSpace n)) (k + 1) with hk | hk
    · exact ⟨0, by rw [map_zero, α.eq_zero_of_finrank_lt hk]⟩
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
      exact exists_wittenExtDerivₗ_eq_of_bijective (o := o) (l := l) h
        (by omega) (by omega) h0 (ht _ _ _).2 (ht _ _ _).1 hα ha

/-! ### The comparison for every parameter -/

public section

/-- **The Witten comparison in degree zero: injectivity.** On a compact oriented manifold, for a
Morse–Smale pseudo-gradient, a function `g` with `d_t g = 0` whose Witten integral vanishes is
zero. -/
theorem IsMorseSmale.eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegral_eq_zero
    (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    {t : ℝ} {g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0} (hg : wittenExtDerivₗ f t 0 g = 0)
    (hg0 : h.wittenIntegral 𝔬 hf t g = 0) : g = 0 := by
  obtain ⟨s, hs, -⟩ := h.exists_comparison (𝔬 := 𝔬) (hf := hf) o
  refine (expSMulEquiv 0 f (t - s)).map_eq_zero_iff.1 (hs _ ?_ ?_)
  · rw [wittenExtDerivₗ_expSMulEquiv_sub, hg, map_zero]
  · rw [h.wittenIntegral_expSMulEquiv_sub, hg0]

/-- **The Witten comparison in every degree: surjectivity.** On a compact oriented manifold, for a
Morse–Smale pseudo-gradient and every `t`, every real Morse cocycle `a` of degree `k` is the Witten
integral `I_t θ` of a `k`-form `θ` with `d_t θ = 0`. -/
theorem IsMorseSmale.exists_wittenExtDerivₗ_eq_zero_and_wittenIntegral_eq (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (t : ℝ) {a : ({p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
      manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k} →₀ ℤ) →ₗ[ℤ] ℝ}
    (ha : a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ k = 0) :
    ∃ θ, wittenExtDerivₗ f t k θ = 0 ∧ h.wittenIntegral 𝔬 hf t θ = a := by
  obtain ⟨s, -, hs, -⟩ := h.exists_comparison (𝔬 := 𝔬) (hf := hf) o
  obtain ⟨θ, hθ, rfl⟩ := hs k a ha
  exact ⟨expSMulEquiv k f (s - t) θ, by rw [wittenExtDerivₗ_expSMulEquiv_sub, hθ, map_zero],
    h.wittenIntegral_expSMulEquiv_sub s t θ⟩

/-- **The Witten comparison in every degree: primitives of closed forms.** On a compact oriented
manifold, for a Morse–Smale pseudo-gradient, let `α` be a `(k + 1)`-form with `d_t α = 0` whose
Witten integral is the Morse coboundary `-(a ∘ ∂)`. Then `α = d_t g` for a `k`-form `g` whose Witten
integral is `a`. -/
theorem IsMorseSmale.exists_wittenExtDerivₗ_eq_and_wittenIntegral_eq (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    {t : ℝ} {α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hα : wittenExtDerivₗ f t (k + 1) α = 0)
    {a : ({p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
      manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k} →₀ ℤ) →ₗ[ℤ] ℝ}
    (ha : h.wittenIntegral 𝔬 hf t α = -(a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ k)) :
    ∃ g, wittenExtDerivₗ f t k g = α ∧ h.wittenIntegral 𝔬 hf t g = a := by
  obtain ⟨s, -, -, hs⟩ := h.exists_comparison (𝔬 := 𝔬) (hf := hf) o
  obtain ⟨g, hg⟩ := hs k (expSMulEquiv (k + 1) f (t - s) α)
    (by rw [wittenExtDerivₗ_expSMulEquiv_sub, hα, map_zero]) (-a)
    (by rw [h.wittenIntegral_expSMulEquiv_sub, ha, LinearMap.neg_comp])
  -- `g` is `e^{(t - s) f} g'` for a primitive `g'` of `α`, whose integral differs from `a` by a
  -- cocycle, the integral of a closed form `θ`.
  obtain ⟨g', rfl⟩ := (expSMulEquiv k f (t - s)).surjective g
  rw [wittenExtDerivₗ_expSMulEquiv_sub, EmbeddingLike.apply_eq_iff_eq] at hg
  subst hg
  rw [h.wittenIntegral_wittenExtDerivₗ, neg_inj] at ha
  obtain ⟨θ, hθ, hθa⟩ := h.exists_wittenExtDerivₗ_eq_zero_and_wittenIntegral_eq (𝔬 := 𝔬) (hf := hf)
    o t (a := a - h.wittenIntegral 𝔬 hf t g') (by rw [LinearMap.sub_comp, ha, sub_self])
  exact ⟨g' + θ, by rw [map_add, hθ, add_zero], by rw [map_add, hθa, add_sub_cancel]⟩

/-- **The Witten comparison in every degree: exactness.** On a compact oriented manifold, for a
Morse–Smale pseudo-gradient and every `t`, a `(k + 1)`-form `α` with `d_t α = 0` is exact for the
Witten differential, `α = d_t g`, exactly when its Witten integral `I_t α` is a Morse coboundary
`a ∘ ∂`. -/
theorem IsMorseSmale.exists_wittenExtDerivₗ_eq_iff_exists_wittenIntegral_eq_comp
    (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    {t : ℝ} {α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hα : wittenExtDerivₗ f t (k + 1) α = 0) :
    (∃ g, wittenExtDerivₗ f t k g = α) ↔
      ∃ a, h.wittenIntegral 𝔬 hf t α = a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ k := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨-h.wittenIntegral 𝔬 hf t g, by
      rw [h.wittenIntegral_wittenExtDerivₗ, LinearMap.neg_comp]⟩
  · rintro ⟨a, ha⟩
    obtain ⟨g, hg, -⟩ := h.exists_wittenExtDerivₗ_eq_and_wittenIntegral_eq o hα (a := -a)
      (by rw [ha, LinearMap.neg_comp, neg_neg])
    exact ⟨g, hg⟩

/-- **The Witten comparison for the de Rham complex: exactness.** A closed `(k + 1)`-form `φ` is
exact exactly when its integrals over the unstable manifolds of the critical points of index `k + 1`
are the values of a Morse coboundary `a ∘ ∂`. -/
theorem IsMorseSmale.mem_exactForms_iff_exists_unstableIntegral_eq (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hφ : φ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    φ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) ↔
      ∃ a : ({p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
          manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k} →₀ ℤ) →ₗ[ℤ] ℝ,
        ∀ p : {p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k + 1},
          hX.unstableIntegral (𝔬.orientation p) p.property φ.val =
            a (hX.signedMorseBoundaryAt 𝔬 hf ℤ k (Finsupp.single p 1)) := by
  have hφ' : wittenExtDerivₗ f 0 (k + 1) φ = 0 := by
    rwa [← expSMulEquiv_mem_closedForms_iff, expSMulEquiv_zero, LinearEquiv.refl_apply]
  have hex := exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms f 0 φ
  rw [expSMulEquiv_zero, LinearEquiv.refl_apply] at hex
  rw [← hex,
    h.exists_wittenExtDerivₗ_eq_iff_exists_wittenIntegral_eq_comp (𝔬 := 𝔬) (hf := hf) o hφ']
  refine exists_congr fun a ↦ ⟨fun ha p ↦ ?_, fun ha ↦ Finsupp.lhom_ext' fun p ↦
    LinearMap.ext_ring ?_⟩
  · simpa using LinearMap.congr_fun ha (Finsupp.single p 1)
  · simpa using ha p

/-! ### The comparison map of complexes -/

variable (𝔬 hf) in
/-- **The Witten integration map as a map of cochain complexes**, from the Witten complex of
smooth forms with the differential `d_t` to the real Morse cochain complex. In degree `k` it is
`(-1)^k I_t` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegralHom_f_apply`): the sign
turns `I_t (d_t θ) = -(I_t θ) ∘ ∂` into compatibility with the differentials. -/
def IsMorseSmale.wittenIntegralHom (h : hX.IsMorseSmale) (t : ℝ) :
    wittenComplex f t ⟶ h.signedMorseCochainComplex 𝔬 hf ℝ where
  f k := (wittenComplexXIso f t k).hom ≫
    ModuleCat.ofHom ((-1 : ℝ) ^ k • h.wittenIntegral (k := k) 𝔬 hf t)
  comm' := by
    rintro k _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    -- The terms of the Morse cochain complex are the modules of additive maps only by definition
    -- (`signedMorseCochainComplex_X`), so the composites are evaluated by `change`.
    change (h.signedMorseCochainComplex 𝔬 hf ℝ).d k (k + 1)
        ((-1 : ℝ) ^ k • h.wittenIntegral 𝔬 hf t ((wittenComplexXIso f t k).hom x)) =
      (-1 : ℝ) ^ (k + 1) • h.wittenIntegral 𝔬 hf t
        ((wittenComplexXIso f t (k + 1)).hom ((wittenComplex f t).d k (k + 1) x))
    rw [h.signedMorseCochainComplex_d_apply, wittenComplex_d_apply, Iso.inv_hom_id_apply,
      h.wittenIntegral_wittenExtDerivₗ, pow_succ, mul_neg_one, neg_smul, smul_neg, neg_neg,
      LinearMap.smul_comp]

/-- In degree `k` the comparison map of complexes is `(-1)^k I_t`. -/
@[simp]
theorem IsMorseSmale.wittenIntegralHom_f_apply (h : hX.IsMorseSmale) (t : ℝ)
    (x : (wittenComplex f t).X k) :
    (h.wittenIntegralHom 𝔬 hf t).f k x =
      (-1 : ℝ) ^ k • h.wittenIntegral 𝔬 hf t ((wittenComplexXIso f t k).hom x) :=
  (rfl)

/-- **The Witten integration map is a quasi-isomorphism, for every `t`.** On a compact oriented
manifold, for a Morse–Smale pseudo-gradient, `I_t` induces an isomorphism from the cohomology of the
Witten differential `d_t` to the real Morse cohomology, in every degree. -/
theorem IsMorseSmale.quasiIso_wittenIntegralHom (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (t : ℝ) : QuasiIso (h.wittenIntegralHom 𝔬 hf t) := by
  have hsign (k : ℕ) : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  -- The comparison theorems, with the signs of the map of complexes.
  have hsurj (k : ℕ) (y : ({p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
      manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k} →₀ ℤ) →ₗ[ℤ] ℝ)
      (hy : y ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ k = 0) :
      ∃ θ, wittenExtDerivₗ f t k θ = 0 ∧ (-1 : ℝ) ^ k • h.wittenIntegral 𝔬 hf t θ = y := by
    obtain ⟨θ, hθ, hθy⟩ := h.exists_wittenExtDerivₗ_eq_zero_and_wittenIntegral_eq (𝔬 := 𝔬)
      (hf := hf) o t (a := (-1 : ℝ) ^ k • y) (by rw [LinearMap.smul_comp, hy, smul_zero])
    exact ⟨θ, hθ, by rw [hθy, smul_smul, hsign, one_smul]⟩
  have hexact (k : ℕ) (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1))
      (hθ : wittenExtDerivₗ f t (k + 1) θ = 0)
      (b : ({p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
        manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k} →₀ ℤ) →ₗ[ℤ] ℝ)
      (hb : b ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ k =
        (-1 : ℝ) ^ (k + 1) • h.wittenIntegral 𝔬 hf t θ) : ∃ g, wittenExtDerivₗ f t k g = θ :=
    (h.exists_wittenExtDerivₗ_eq_iff_exists_wittenIntegral_eq_comp o hθ).2
      ⟨(-1 : ℝ) ^ (k + 1) • b, by rw [LinearMap.smul_comp, hb, smul_smul, hsign, one_smul]⟩
  -- A cycle of the Witten complex is a `d_t`-closed form.
  have hcycle {k : ℕ} {x : (wittenComplex f t).X k} (hx : (wittenComplex f t).d k (k + 1) x = 0) :
      wittenExtDerivₗ f t k ((wittenComplexXIso f t k).hom x) = 0 := by
    rw [wittenComplex_d_apply] at hx
    simpa using congrArg (wittenComplexXIso f t (k + 1)).hom hx
  refine ⟨fun k ↦ ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, (ComplexShape.up ℕ).prev k = j := ⟨_, rfl⟩
  refine (HomologicalComplex.moduleCat_quasiIsoAt_iff _ hj (CochainComplex.next ℕ k)).2
    ⟨fun y hy ↦ ?_, fun x hx b hb ↦ ?_⟩
  · obtain ⟨θ, hθ, hθy⟩ := hsurj k y ((h.signedMorseCochainComplex_d_apply k y).symm.trans hy)
    refine ⟨(wittenComplexXIso f t k).inv θ, ?_, 0, ?_⟩
    · rw [wittenComplex_d_apply, Iso.inv_hom_id_apply, hθ, map_zero]
    · rw [h.wittenIntegralHom_f_apply, Iso.inv_hom_id_apply, hθy, sub_self, map_zero]
  · have hb' := hb.trans (h.wittenIntegralHom_f_apply t x)
    cases k with
    | zero =>
      -- There are no coboundaries of degree zero, so the integral of the closed form `x` vanishes.
      rw [HomologicalComplex.shape _ _ _ (by simp [← hj])] at hb'
      have h0 := h.eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegral_eq_zero o (hcycle hx)
        ((smul_eq_zero_iff_right (pow_ne_zero 0 (neg_ne_zero.2 one_ne_zero))).1 hb'.symm)
      exact ⟨0, by simpa using (congrArg (wittenComplexXIso f t 0).inv h0).symm⟩
    | succ k =>
      obtain rfl : k = j := by rw [← hj, CochainComplex.prev_nat_succ]
      obtain ⟨g, hg⟩ := hexact k _ (hcycle hx) b
        ((h.signedMorseCochainComplex_d_apply k b).symm.trans hb')
      refine ⟨(wittenComplexXIso f t k).inv g, ?_⟩
      rw [wittenComplex_d_apply, Iso.inv_hom_id_apply, hg, Iso.hom_inv_id_apply]

/-! ### De Rham cohomology and Morse cohomology -/

variable (𝔬 hf) in
/-- **Integration over the unstable manifolds as a map of cochain complexes**, from the de Rham
complex to the real Morse cochain complex. It is the case `t = 0` of the Witten integration map, and
in degree `k` it sends a form to `(-1)^k` times its integrals over the unstable manifolds
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.unstableIntegralHom_f_apply_single`). -/
def IsMorseSmale.unstableIntegralHom (h : hX.IsMorseSmale) :
    deRhamComplex 𝓘(ℝ, CoordinateSpace n) M ⟶ h.signedMorseCochainComplex 𝔬 hf ℝ :=
  (wittenComplexIso f 0).inv ≫ h.wittenIntegralHom 𝔬 hf 0

/-- In degree `k` integration over the unstable manifolds is `(-1)^k I_0`. -/
@[simp]
theorem IsMorseSmale.unstableIntegralHom_f_apply (h : hX.IsMorseSmale)
    (x : (deRhamComplex 𝓘(ℝ, CoordinateSpace n) M).X k) :
    (h.unstableIntegralHom 𝔬 hf).f k x =
      (-1 : ℝ) ^ k • h.wittenIntegral 𝔬 hf 0 ((deRhamComplexXIso _ k).hom x) := by
  obtain ⟨y, rfl⟩ : ∃ y, (wittenComplexIso f 0).hom.f k y = x :=
    ⟨(wittenComplexIso f 0).inv.f k x, by
      rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id]; rfl⟩
  have hy : (deRhamComplexXIso _ k).hom ((wittenComplexIso f 0).hom.f k y) =
      (wittenComplexXIso f 0 k).hom y := by
    rw [← ModuleCat.comp_apply, wittenComplexIso_hom_f, ModuleCat.comp_apply]
    simp
  rw [hy, ← h.wittenIntegralHom_f_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    unstableIntegralHom, Iso.hom_inv_id_assoc]

/-- The value of `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.unstableIntegralHom` on a `k`-form
`φ`, at a critical point `p` of index `k`: the integral of `φ` over `W^u(p)`, with the sign
`(-1)^k`. -/
-- The value is an additive map on the integral chains, which are the terms of
-- `signedMorseCochainComplex` only by definition, so the target of the morphism applied is named.
theorem IsMorseSmale.unstableIntegralHom_f_apply_single (h : hX.IsMorseSmale)
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k)
    (p : {p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
      manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k}) (m : ℤ) :
    ConcreteCategory.hom (Y := ModuleCat.of ℝ (_ →ₗ[ℤ] ℝ)) ((h.unstableIntegralHom 𝔬 hf).f k)
        ((deRhamComplexXIso _ k).inv φ) (Finsupp.single p m) =
      (-1 : ℝ) ^ k * (m * hX.unstableIntegral (𝔬.orientation p) p.property φ.val) := by
  refine (LinearMap.congr_fun (h.unstableIntegralHom_f_apply _) (Finsupp.single p m)).trans ?_
  rw [Iso.inv_hom_id_apply, LinearMap.smul_apply, h.wittenIntegral_single, expSMulEquiv_zero,
    LinearEquiv.refl_apply, smul_eq_mul]

/-- For every `t`, the Witten integration map is multiplication by `e^{t f}` followed by integration
over the unstable manifolds. -/
@[reassoc (attr := simp)]
theorem IsMorseSmale.wittenComplexIso_hom_comp_unstableIntegralHom (h : hX.IsMorseSmale) (t : ℝ) :
    (wittenComplexIso f t).hom ≫ h.unstableIntegralHom 𝔬 hf = h.wittenIntegralHom 𝔬 hf t := by
  ext k x : 3
  have hx : (deRhamComplexXIso _ k).hom ((wittenComplexIso f t).hom.f k x) =
      expSMulEquiv k f t ((wittenComplexXIso f t k).hom x) := by
    rw [← ModuleCat.comp_apply, wittenComplexIso_hom_f, ModuleCat.comp_apply]
    rfl
  have hI := h.wittenIntegral_expSMulEquiv_sub (𝔬 := 𝔬) (hf := hf) t 0
    ((wittenComplexXIso f t k).hom x)
  rw [sub_zero, ← hx] at hI
  exact (h.unstableIntegralHom_f_apply _).trans ((congrArg _ hI).trans
    (h.wittenIntegralHom_f_apply t x).symm)

/-- **De Rham's theorem for the Morse complex.** On a compact oriented manifold, for a Morse–Smale
pseudo-gradient, integration over the unstable manifolds is a quasi-isomorphism from the de Rham
complex to the real Morse cochain complex. -/
theorem IsMorseSmale.quasiIso_unstableIntegralHom (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n)))) :
    QuasiIso (h.unstableIntegralHom 𝔬 hf) := by
  have := h.quasiIso_wittenIntegralHom (𝔬 := 𝔬) (hf := hf) o 0
  unfold unstableIntegralHom
  infer_instance

variable (𝔬 hf) in
/-- **De Rham cohomology is Morse cohomology.** On a compact oriented manifold, for a Morse–Smale
pseudo-gradient, the isomorphism from de Rham cohomology to real Morse cohomology induced by
integration over the unstable manifolds
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.unstableIntegralHom`). -/
def IsMorseSmale.deRhamCohomologyEquiv (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (k : ℕ) : deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M k ≃ₗ[ℝ]
      (h.signedMorseCochainComplex 𝔬 hf ℝ).homology k :=
  have := h.quasiIso_unstableIntegralHom (𝔬 := 𝔬) (hf := hf) o
  (isoOfQuasiIsoAt (h.unstableIntegralHom 𝔬 hf) k).toLinearEquiv

/-- The isomorphism of de Rham cohomology with Morse cohomology is induced by integration over the
unstable manifolds. -/
@[simp]
theorem IsMorseSmale.deRhamCohomologyEquiv_apply (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (c : deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M k) :
    h.deRhamCohomologyEquiv 𝔬 hf o k c =
      HomologicalComplex.homologyMap (h.unstableIntegralHom 𝔬 hf) k c :=
  (rfl)

end

end IsAdaptedPseudoGradient

end TauCeti
