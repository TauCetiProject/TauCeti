/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.GenusZero
public import TauCeti.Analysis.Complex.RiemannSurface.Genus
public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.RiemannSurface
public import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality

/-!
# Simple spheres and the degree of the coincident-branch quotient

Let `S` be a compact connected Hausdorff Riemann surface, `N` a Hausdorff manifold with a smooth
almost complex structure `J`, and `u : S → N` a nonconstant pseudoholomorphic map of class `C¹`.
In McDuff–Salamon's construction of the simple curve underlying `u` (Proposition 2.5.1), `u`
factors as `u = v ∘ π` through the quotient map `π : S → S / Γ` by the closure `Γ` of the
coincident-branch relation, a finite holomorphic map of some degree `d ≥ 1`
(`TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap`,
`TauCeti.CoincidentBranchQuotient.degree_mk`). This file shows that `d = 1` exactly when `u` is
somewhere injective, and identifies `S / Γ` with the Riemann sphere when `S` is a sphere, so that
for spheres both conditions are also equivalent to simplicity in the sense of
`TauCeti.IsSimpleSphere`: `u` factors through no holomorphic self-map of the sphere of degree
greater than one.

* **Degree one.** `u` is somewhere injective exactly when `π` is injective
  (`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_iff_mk_injective`), exactly when `π` has
  degree one (`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_iff_degree_mk_eq_one`). A
  somewhere injective map factors only through covers of degree one
  (`TauCeti.IsSomewhereInjective.degree_eq_one`), and a cover of degree one is a biholomorphism.
  Conversely, if `π` is injective, the coincident branches of `u` at a point off the preimage
  `B = u⁻¹(u(Crit u))` of the critical values, which form the fibre of `π` through it, reduce to
  the point itself, so `u` has an injective point
  (`TauCeti.isSomewhereInjective_iff_forall_ncard_setOf_germFactorsThrough_eq_one`).
* **The genus.** The genus of `S / Γ` is at most that of `S`
  (`TauCeti.CoincidentBranchQuotient.genus_le`), by the Riemann–Hurwitz formula for `π`. So if `S`
  has genus zero, `S / Γ` is biholomorphic to the Riemann sphere
  (`TauCeti.CoincidentBranchQuotient.nonempty_diffeomorph_onePoint_of_genus_eq_zero`).
* **Spheres.** For a sphere `u : OnePoint ℂ → N`, transporting `π` through a biholomorphism
  `S / Γ ≃ OnePoint ℂ` gives a factorization `u = v ∘ φ` through a holomorphic self-map `φ` of the
  sphere of degree `d` whose fibres are those of `π`
  (`TauCeti.CoincidentBranchQuotient.exists_finiteHolomorphicMap_comp_eq`). Hence `u` is a simple
  sphere exactly when `d = 1`
  (`TauCeti.CoincidentBranchQuotient.isSimpleSphere_iff_degree_mk_eq_one`), exactly when `u` is
  somewhere injective (`TauCeti.isSimpleSphere_iff_isSomewhereInjective`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*,
  arXiv:1011.1690, Definitions 4.4 and 4.5 and Proposition 4.3.
-/

public section

open Function Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.CoincidentBranchQuotient

open SmoothAlmostComplexStructure RiemannSurface

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N}

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] {u : S → N}

omit [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N] in
/-- A `C¹` pseudoholomorphic map is `C²`, by elliptic regularity. -/
private theorem contMDiff_two (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) : ContMDiff 𝓘(ℝ, ℂ) I 2 u :=
  (hJu.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)

/-! ### Somewhere injectivity and the degree of `π` -/

/-- **A somewhere injective curve has a quotient map of degree one.** -/
private theorem degree_mk_eq_one_of_isSomewhereInjective (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (h : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) :
    letI := chartedSpace hu hJu hne
    degree (mk I u) = 1 := by
  -- `S` is nonempty since `u` takes two values, so it is connected.
  have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have := t2Space (contMDiff_two hu hJu) hJu hne
  have hcomp : curve I hu.continuous ∘ finiteHolomorphicMap hu hJu hne = u := by
    rw [coe_finiteHolomorphicMap, curve_comp_mk]
  have hd := IsSomewhereInjective.degree_eq_one (by rwa [hcomp])
    (by rw [hcomp]; exact hu)
  rwa [coe_finiteHolomorphicMap] at hd

/-- **A quotient map of degree one is injective.** -/
private theorem mk_injective_of_degree_mk_eq_one (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (h : letI := chartedSpace hu hJu hne; degree (mk I u) = 1) :
    Injective (mk I u) := by
  -- `S` is nonempty since `u` takes two values, so it is connected.
  have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have := t2Space (contMDiff_two hu hJu) hJu hne
  have hinj := (degree_eq_one_iff_injective (finiteHolomorphicMap hu hJu hne)).1 <| by
    rwa [coe_finiteHolomorphicMap]
  rwa [coe_finiteHolomorphicMap] at hinj

/-- **A curve with an injective quotient map is somewhere injective**: the coincident branches of
`u` at a point off `B`, which form the fibre of `π` through it, reduce to the point itself. -/
private theorem isSomewhereInjective_of_mk_injective (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (h : Injective (mk I u)) : IsSomewhereInjective 𝓘(ℝ, ℂ) I u := by
  -- `S` is nonempty since `u` takes two values, so it is connected.
  have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
  have hu₂ := contMDiff_two hu hJu
  refine (isSomewhereInjective_iff_forall_ncard_setOf_germFactorsThrough_eq_one hu₂ hJu hne).2
    fun z hz ↦ ?_
  rw [← preimage_mk_singleton_mk_of_notMem hu₂ hJu hne hz, ← image_singleton, h.preimage_image,
    ncard_singleton]

/-- **A closed curve is somewhere injective exactly when its quotient map is injective.** A
nonconstant `C¹` pseudoholomorphic map `u` from a compact connected Hausdorff Riemann
surface into a Hausdorff almost complex manifold has an injective point if and only if the quotient
map `π : S → S / Γ` by the closure of its coincident-branch relation is injective. -/
theorem isSomewhereInjective_iff_mk_injective (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    IsSomewhereInjective 𝓘(ℝ, ℂ) I u ↔ Injective (mk I u) :=
  ⟨fun h ↦ mk_injective_of_degree_mk_eq_one hu hJu hne
      (degree_mk_eq_one_of_isSomewhereInjective hu hJu hne h),
    isSomewhereInjective_of_mk_injective hu hJu hne⟩

/-- **A closed curve is somewhere injective exactly when its quotient map has degree one.** A
nonconstant `C¹` pseudoholomorphic map `u` from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold has an injective point if and only if the quotient map
`π : S → S / Γ` by the closure of its coincident-branch relation, a finite holomorphic map for the
atlas of branch charts `TauCeti.CoincidentBranchQuotient.chartedSpace`, has degree one. -/
theorem isSomewhereInjective_iff_degree_mk_eq_one (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    IsSomewhereInjective 𝓘(ℝ, ℂ) I u ↔ degree (mk I u) = 1 :=
  ⟨degree_mk_eq_one_of_isSomewhereInjective hu hJu hne, fun h ↦
    isSomewhereInjective_of_mk_injective hu hJu hne (mk_injective_of_degree_mk_eq_one hu hJu hne h)⟩

/-! ### The genus of the quotient -/

/-- **The quotient by the coincident branches has genus at most that of the source.** For a
nonconstant `C¹` pseudoholomorphic map `u` from a compact connected Hausdorff Riemann surface `S`
into a Hausdorff almost complex manifold, the Riemann surface `S / Γ`, with the atlas of branch
charts `TauCeti.CoincidentBranchQuotient.chartedSpace`, has genus at most the genus of `S`. -/
theorem genus_le (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    haveI := isManifold hu hJu hne 1
    haveI := t2Space ((hJu.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)) hJu hne
    genus (CoincidentBranchQuotient I u) ≤ genus S := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have := t2Space (contMDiff_two hu hJu) hJu hne
  have : PreconnectedSpace (CoincidentBranchQuotient I u) :=
    mk_surjective.denseRange.preconnectedSpace continuous_mk
  exact (finiteHolomorphicMap hu hJu hne).genus_le_genus

end General

/-- **The quotient of a curve of genus zero by its coincident branches is the sphere.** For a
nonconstant `C¹` pseudoholomorphic map `u` from a compact connected Hausdorff Riemann surface `S`
of genus zero into a Hausdorff almost complex manifold, the Riemann surface `S / Γ`, with the atlas
of branch charts `TauCeti.CoincidentBranchQuotient.chartedSpace`, is biholomorphic to the Riemann
sphere. -/
theorem nonempty_diffeomorph_onePoint_of_genus_eq_zero {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [PreconnectedSpace S] [T2Space S]
    {u : S → N} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (hS : genus S = 0) :
    letI := chartedSpace hu hJu hne
    Nonempty (CoincidentBranchQuotient I u ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  -- `S` is nonempty since `u` takes two values, so it is connected.
  have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have := t2Space (contMDiff_two hu hJu) hJu hne
  have h := genus_le hu hJu hne
  rw [hS, Nat.le_zero, ← analyticGenus_eq_genus] at h
  exact analyticGenus_eq_zero_iff_nonempty_diffeomorph_onePoint.1 h

/-! ### Spheres -/

section Sphere

variable {u : OnePoint ℂ → N}

/-- **The quotient of a sphere by its coincident branches is the sphere.** For a nonconstant `C¹`
pseudoholomorphic map `u` of the Riemann sphere into a Hausdorff almost complex manifold, the
Riemann surface `S² / Γ`, with the atlas of branch charts
`TauCeti.CoincidentBranchQuotient.chartedSpace`, is biholomorphic to the Riemann sphere. -/
theorem nonempty_diffeomorph_onePoint (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    Nonempty (CoincidentBranchQuotient I u ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :=
  nonempty_diffeomorph_onePoint_of_genus_eq_zero hu hJu hne genus_onePoint_complex

/-- **A pseudoholomorphic sphere covers a sphere with degree `d`.** A nonconstant `C¹`
pseudoholomorphic map `u` of the Riemann sphere into a Hausdorff almost complex manifold factors as
`u = v ∘ φ` through a holomorphic self-map `φ` of the sphere whose fibres are the fibres of the
quotient map `π : S² → S² / Γ` by the closure of the coincident-branch relation of `u`, and whose
degree is the degree `d` of `π`, with a continuous `v`. -/
theorem exists_finiteHolomorphicMap_comp_eq (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ∃ (φ : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) (v : OnePoint ℂ → N),
      Continuous v ∧ v ∘ φ = u ∧ (∀ z w, φ z = φ w ↔ mk I u z = mk I u w) ∧
        (letI := chartedSpace hu hJu hne; degree φ = degree (mk I u)) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have := t2Space (contMDiff_two hu hJu) hJu hne
  obtain ⟨ψ⟩ := nonempty_diffeomorph_onePoint hu hJu hne
  obtain ⟨q₁, q₂, hq⟩ := exists_mk_ne_mk (I := I) hu.continuous hne
  -- `ψ` as a finite holomorphic map, of degree one since it is injective.
  let Ψ : FiniteHolomorphicMap (CoincidentBranchQuotient I u) (OnePoint ℂ) :=
    .ofMDifferentiable (ψ.mdifferentiable (by simp))
      ⟨mk I u q₁, mk I u q₂, ψ.injective.ne hq⟩
  have hΨinj : Injective Ψ := by simpa [Ψ] using ψ.toEquiv.injective
  have hΨ : degree Ψ = 1 := (degree_eq_one_iff_injective Ψ).2 hΨinj
  refine ⟨Ψ.comp (finiteHolomorphicMap hu hJu hne), curve I hu.continuous ∘ ψ.symm,
    (continuous_curve hu.continuous).comp ψ.symm.continuous, ?_, fun z w ↦ ?_, ?_⟩
  · ext z
    simp [Ψ, curve_mk]
  · simp [Ψ]
  · rw [degree_comp, hΨ, one_mul, coe_finiteHolomorphicMap]

/-- **A pseudoholomorphic sphere is simple exactly when its quotient map has degree one.** A
nonconstant `C¹` pseudoholomorphic map `u` of the Riemann sphere into a Hausdorff almost complex
manifold factors through no holomorphic self-map of the sphere of degree greater than one if and
only if the quotient map `π : S² → S² / Γ` by the closure of its coincident-branch relation, a
finite holomorphic map for the atlas of branch charts
`TauCeti.CoincidentBranchQuotient.chartedSpace`, has degree one. -/
theorem isSimpleSphere_iff_degree_mk_eq_one (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    IsSimpleSphere u ↔ degree (mk I u) = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨φ, v, -, hvφ, -, hφ⟩ := exists_finiteHolomorphicMap_comp_eq hu hJu hne
    exact hφ ▸ h.degree_eq_one φ v hvφ.symm
  · exact ((isSomewhereInjective_iff_degree_mk_eq_one hu hJu hne).2 h).isSimpleSphere hu

end Sphere

end TauCeti.CoincidentBranchQuotient

namespace TauCeti

open SmoothAlmostComplexStructure CoincidentBranchQuotient

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N} {u : OnePoint ℂ → N}

/-- **A pseudoholomorphic sphere is simple exactly when it is somewhere injective.** A `C¹`
pseudoholomorphic map `u` of the Riemann sphere into a Hausdorff almost complex manifold factors
through no holomorphic self-map of the sphere of degree greater than one if and only if it has an
injective point, a point `z` at which `du` is injective and with `u⁻¹(u z) = {z}`. -/
theorem isSimpleSphere_iff_isSomewhereInjective (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u) :
    IsSimpleSphere u ↔ IsSomewhereInjective 𝓘(ℝ, ℂ) I u :=
  ⟨fun h ↦ (isSomewhereInjective_iff_degree_mk_eq_one hu hJu h.nonconstant).2
      ((isSimpleSphere_iff_degree_mk_eq_one hu hJu h.nonconstant).1 h),
    fun h ↦ h.isSimpleSphere hu⟩

end TauCeti
