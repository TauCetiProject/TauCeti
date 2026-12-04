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
import TauCeti.Analysis.Complex.RiemannSurface.Ramification
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Pseudoholomorphic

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
  sphere of degree `d` whose fibres are those of `π`, with a smooth pseudoholomorphic sphere `v`
  (`TauCeti.CoincidentBranchQuotient.exists_finiteHolomorphicMap_comp_eq`). Hence `u` is a simple
  sphere exactly when `d = 1`
  (`TauCeti.CoincidentBranchQuotient.isSimpleSphere_iff_degree_mk_eq_one`), exactly when `u` is
  somewhere injective (`TauCeti.isSimpleSphere_iff_isSomewhereInjective`), exactly when no two
  distinct points carry coincident branches
  (`TauCeti.isSimpleSphere_iff_forall_germFactorsThrough_imp_eq`). The noninjective points of a
  simple sphere form a countable set
  (`TauCeti.IsSimpleSphere.countable_setOf_not_isInjectivePoint`).
* **The factor is simple.** The factor `v` is itself a simple sphere, and `φ` has local
  multiplicity `e_z` at `z` and degree the number of coincident branches at a point off `B`
  (`TauCeti.exists_finiteHolomorphicMap_eq_comp_and_isSimpleSphere`). If `v = w ∘ χ` for a finite
  holomorphic map `χ : S² → S²`, then `u = w ∘ (χ ∘ φ)`. At unramified points, two points with the
  same image under `χ ∘ φ` carry coincident branches of `u`
  (`TauCeti.RiemannSurface.germFactorsThrough_comp_iff`), so they are related by `Γ` and have the
  same image under `φ`. A generic fibre of `χ ∘ φ`, with `deg χ · deg φ` points, then lies in one
  fibre of `φ`, with at most `deg φ` points, so `deg χ = 1`. This counting argument holds for
  finite holomorphic maps `φ : S → Q` and `χ : Q → R` of arbitrary connected Riemann surfaces
  (`TauCeti.degree_eq_one_of_eq_comp_comp`).

The factor `v` is simple in the sense of `TauCeti.IsSimpleSphere`, which asks no regularity, and
it is moreover smooth and pseudoholomorphic on the whole sphere: it is the curve on `S² / Γ`
(`TauCeti.CoincidentBranchQuotient.contMDiff_curve`,
`TauCeti.CoincidentBranchQuotient.isPseudoholomorphic_curve`) read through a biholomorphism
`S² ≃ S² / Γ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*,
  arXiv:1011.1690, Definitions 4.4 and 4.5 and Proposition 4.3.
-/

public section

open Function Set Filter Topology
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

/-- The curve `v` on `S² / Γ`, read through a biholomorphism with the sphere, is smooth. -/
private theorem contMDiff_curve_comp_symm (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (ψ : letI := chartedSpace hu hJu hne
      CoincidentBranchQuotient I u ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :
    letI := chartedSpace hu hJu hne
    ContMDiff 𝓘(ℝ, ℂ) I ∞ (curve I hu.continuous ∘ ψ.symm) := by
  let := chartedSpace hu hJu hne
  exact (contMDiff_curve hu hJu hne).comp (by
    simpa only [modelWithCornersSelf_restrictScalars] using ψ.symm.contMDiff.restrictScalars ℝ)

/-- The curve `v` on `S² / Γ`, read through a biholomorphism with the sphere, is
pseudoholomorphic. -/
private theorem isPseudoholomorphic_curve_comp_symm (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (ψ : letI := chartedSpace hu hJu hne
      CoincidentBranchQuotient I u ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :
    letI := chartedSpace hu hJu hne
    IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J (curve I hu.continuous ∘ ψ.symm) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  exact (isPseudoholomorphic_curve hu hJu hne).comp
    (isPseudoholomorphic_ofComplexManifold_iff.2 (ψ.symm.mdifferentiable (by simp)))

/-- **A pseudoholomorphic sphere covers a sphere with degree `d`.** A nonconstant `C¹`
pseudoholomorphic map `u` of the Riemann sphere into a Hausdorff almost complex manifold factors as
`u = v ∘ φ` through a holomorphic self-map `φ` of the sphere whose fibres are the fibres of the
quotient map `π : S² → S² / Γ` by the closure of the coincident-branch relation of `u`, and whose
degree is the degree `d` of `π`, with a smooth pseudoholomorphic `v`. -/
theorem exists_finiteHolomorphicMap_comp_eq (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ∃ (φ : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) (v : OnePoint ℂ → N),
      ContMDiff 𝓘(ℝ, ℂ) I ∞ v ∧ IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J v ∧
        v ∘ φ = u ∧ (∀ z w, φ z = φ w ↔ mk I u z = mk I u w) ∧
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
    contMDiff_curve_comp_symm hu hJu hne ψ, isPseudoholomorphic_curve_comp_symm hu hJu hne ψ, ?_,
    fun z w ↦ ?_, ?_⟩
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
  · obtain ⟨φ, v, -, -, hvφ, -, hφ⟩ := exists_finiteHolomorphicMap_comp_eq hu hJu hne
    exact hφ ▸ h.degree_eq_one φ v hvφ.symm
  · exact ((isSomewhereInjective_iff_degree_mk_eq_one hu hJu hne).2 h).isSimpleSphere hu

end Sphere

end TauCeti.CoincidentBranchQuotient

namespace TauCeti

open SmoothAlmostComplexStructure CoincidentBranchQuotient RiemannSurface

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N}

section Factor

variable {S Q R : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] [TopologicalSpace Q] [ChartedSpace ℂ Q]
  [IsManifold 𝓘(ℂ) 1 Q] [T2Space Q] [PreconnectedSpace Q] [TopologicalSpace R]
  [ChartedSpace ℂ R] [IsManifold 𝓘(ℂ) 1 R] [T2Space R] [PreconnectedSpace R] {u : S → N}

omit [T2Space N] in
/-- **A factor through the coincident-branch classes is no multiple cover.** Let `u` be a
nonconstant `C¹` pseudoholomorphic map from a compact connected Riemann surface `S`, with the
preimage `B = u⁻¹(u(Crit u))` of its critical values, and let `u = w ∘ χ ∘ φ` for finite
holomorphic maps `φ : S → Q` and `χ : Q → R` of connected Riemann surfaces, where the fibres of `φ`
contain the coincident branches of `u` at the points off `B`. Then `χ` has degree one: a generic
fibre of `χ ∘ φ` lies in a fibre of `φ`, so `deg χ · deg φ ≤ deg φ`. -/
theorem degree_eq_one_of_eq_comp_comp (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {φ : FiniteHolomorphicMap S Q} {χ : FiniteHolomorphicMap Q R} {w : R → N}
    (huw : u = w ∘ χ ∘ φ)
    (hφ : ∀ z ∉ criticalValuePreimage I u, ∀ ζ, GermFactorsThrough u z u ζ → φ z = φ ζ) :
    degree χ = 1 := by
  set F := χ.comp φ
  have huF : u = w ∘ F := by rw [huw, FiniteHolomorphicMap.coe_comp]
  -- A value `y` of `F` off the branch values of `F` and off `F(B)`.
  have hfin : (F.branchValues ∪ F '' criticalValuePreimage I u).Finite :=
    F.finite_branchValues.union ((finite_criticalValuePreimage hu hJu hne).image F)
  have : Nonempty R := let ⟨x₁, _, _⟩ := hne; ⟨F x₁⟩
  have : Infinite R := infinite_of_nontrivial_model (E := ℂ)
  obtain ⟨y, hy⟩ := hfin.infinite_compl.nonempty
  rw [mem_compl_iff, mem_union, not_or] at hy
  obtain ⟨z₀, rfl⟩ := F.surjective y
  have hunr := (F.notMem_branchValues_iff (F z₀)).1 hy.1
  -- The fibre of `F` through `z₀` lies in the fibre of `φ` through `z₀`: at its points, which
  -- are unramified for `F`, the branches of `u = w ∘ F` coincide.
  have hsub : F ⁻¹' {F z₀} ⊆ φ ⁻¹' {φ z₀} := fun z hz ↦ by
    rw [mem_preimage, mem_singleton_iff] at hz ⊢
    refine hφ z (fun hB ↦ hy.2 ⟨z, hB, hz⟩) z₀ ?_
    rw [huF]
    refine (germFactorsThrough_comp_iff (.of_forall fun x ↦ F.holomorphic x)
      (.of_forall fun x ↦ F.holomorphic x) (hunr z₀ rfl) (hunr z hz)).2 ?_
    rw [hz]
    exact .refl w _
  have hF : (F ⁻¹' {F z₀}).ncard = degree F := by
    rw [Set.ncard_eq_toFinset_card _ (F.finite_fiber _)]
    exact (F.card_fiber_eq_degree_iff _).2 hy.1
  have hφle : (φ ⁻¹' {φ z₀}).ncard ≤ degree φ := by
    rw [Set.ncard_eq_toFinset_card _ (φ.finite_fiber _)]
    exact φ.card_fiber_le_degree _
  have hle := (Set.ncard_le_ncard hsub (φ.finite_fiber _)).trans hφle
  have := φ.compactSpace_codomain
  rw [hF, degree_comp] at hle
  have := degree_pos χ
  have := degree_pos φ
  nlinarith

end Factor

variable {u : OnePoint ℂ → N}

omit [T2Space N] in
/-- **A factor through the coincident-branch classes is simple.** Let `u = v ∘ φ` for a finite
holomorphic map `φ` of the sphere whose fibres contain the coincident branches of `u` off `B`.
Every factorization `v = w ∘ χ` through a finite holomorphic map `χ` of the sphere has
`deg χ = 1`, by `TauCeti.degree_eq_one_of_eq_comp_comp`. -/
private theorem isSimpleSphere_of_eq_comp (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {φ : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)}
    {v : OnePoint ℂ → N} (huv : u = v ∘ φ)
    (hφ : ∀ z ∉ criticalValuePreimage I u, ∀ ζ, GermFactorsThrough u z u ζ → φ z = φ ζ) :
    IsSimpleSphere v where
  nonconstant := by
    obtain ⟨x₁, x₂, h⟩ := hne
    exact ⟨φ x₁, φ x₂, by simpa [huv] using h⟩
  degree_eq_one χ w hvw :=
    degree_eq_one_of_eq_comp_comp hu hJu hne (by rw [huv, hvw]; rfl) hφ

/-- **A pseudoholomorphic sphere factors through a simple sphere.** Let `u` be a nonconstant `C¹`
pseudoholomorphic map from the Riemann sphere into a Hausdorff almost complex manifold, with the
preimage `B = u⁻¹(u(Crit u))` of its critical values. Then `u = v ∘ φ` for a finite holomorphic
map `φ` of the sphere to itself and a smooth pseudoholomorphic simple sphere `v`, where

* two points have the same image under `φ` exactly when they are related by the closure `Γ` of the
  coincident-branch relation of `u`;
* the local multiplicity of `φ` at `z` is the local multiplicity `e_z` of the coincident-branch
  relation (`TauCeti.coincidentBranchMultiplicity`);
* the degree of `φ` is the number of points whose branch the branch of `u` at a point `z ∉ B`
  factors holomorphically through.

The map `φ` is the quotient map `S² → S² / Γ` followed by a biholomorphism of the quotient with the
sphere (`TauCeti.CoincidentBranchQuotient.nonempty_diffeomorph_onePoint`). -/
theorem exists_finiteHolomorphicMap_eq_comp_and_isSimpleSphere (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ∃ (φ : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) (v : OnePoint ℂ → N),
      u = v ∘ φ ∧ ContMDiff 𝓘(ℝ, ℂ) I ∞ v ∧
      IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J v ∧ IsSimpleSphere v ∧
      (∀ z ζ, φ z = φ ζ ↔ (z, ζ) ∈ coincidentBranchClosure I u) ∧
      (∀ z, localMultiplicity φ z = coincidentBranchMultiplicity I u z) ∧
      ∀ z ∉ criticalValuePreimage I u, degree φ = {ζ | GermFactorsThrough u z u ζ}.ncard := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have := t2Space (contMDiff_two hu hJu) hJu hne
  obtain ⟨ψ⟩ := nonempty_diffeomorph_onePoint hu hJu hne
  let π := finiteHolomorphicMap hu hJu hne
  have hπ : ⇑π = mk I u := coe_finiteHolomorphicMap hu hJu hne
  have : Nontrivial (CoincidentBranchQuotient I u) :=
    let ⟨_, _, h⟩ := exists_mk_ne_mk (I := I) hu.continuous hne
    ⟨_, _, h⟩
  let φ := (ψ.toFiniteHolomorphicMap (by simp)).comp π
  have hφ (z : OnePoint ℂ) : φ z = ψ (mk I u z) := by
    rw [FiniteHolomorphicMap.coe_comp, comp_apply, Diffeomorph.coe_toFiniteHolomorphicMap, hπ]
  have hfib (z ζ : OnePoint ℂ) : φ z = φ ζ ↔ (z, ζ) ∈ coincidentBranchClosure I u := by
    rw [hφ, hφ]
    exact ψ.injective.eq_iff.trans (mk_eq_mk_iff (contMDiff_two hu hJu) hJu hne)
  let v := curve I hu.continuous ∘ ψ.symm
  have huv : u = v ∘ φ := funext fun z ↦ by
    simp only [v, comp_apply, hφ, Diffeomorph.symm_apply_apply, curve_mk]
  refine ⟨φ, v, huv, contMDiff_curve_comp_symm hu hJu hne ψ,
    isPseudoholomorphic_curve_comp_symm hu hJu hne ψ,
    isSimpleSphere_of_eq_comp hu hJu hne huv fun z hz ζ hzζ ↦ (hfib z ζ).2
      (mem_coincidentBranchClosure_of_germFactorsThrough hz hzζ), hfib, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · rw [localMultiplicity_comp, Diffeomorph.coe_toFiniteHolomorphicMap,
      ψ.localMultiplicity_eq_one (by simp), one_mul, hπ]
    exact localMultiplicity_mk hu hJu hne z
  · rw [degree_comp, Diffeomorph.coe_toFiniteHolomorphicMap, ψ.degree_eq_one (by simp), one_mul,
      hπ]
    exact degree_mk_eq_ncard_setOf_germFactorsThrough hu hJu hne hz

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

/-- **A pseudoholomorphic sphere is simple exactly when it has no coincident branches.** A `C¹`
pseudoholomorphic map `u` from the Riemann sphere into a Hausdorff almost complex manifold is a
simple sphere if and only if the branch of `u` at a point factors holomorphically through the
branch of `u` at no other point. -/
theorem isSimpleSphere_iff_forall_germFactorsThrough_imp_eq (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u) :
    IsSimpleSphere u ↔ ∀ z ζ, GermFactorsThrough u z u ζ → ζ = z :=
  (isSimpleSphere_iff_isSomewhereInjective hu hJu).trans
    (isSomewhereInjective_iff_forall_germFactorsThrough_imp_eq (contMDiff_two hu hJu) hJu)

/-- **A simple sphere has countably many noninjective points.** For a simple `C¹`
pseudoholomorphic map `u` from the Riemann sphere into a Hausdorff almost complex manifold, the
points at which `du` vanishes or which share their value with another point form a countable
set. -/
theorem IsSimpleSphere.countable_setOf_not_isInjectivePoint (h : IsSimpleSphere u)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u) :
    {z | ¬IsInjectivePoint 𝓘(ℝ, ℂ) I u z}.Countable :=
  TauCeti.countable_setOf_not_isInjectivePoint (contMDiff_two hu hJu) hJu
    ((isSimpleSphere_iff_forall_germFactorsThrough_imp_eq hu hJu).1 h)

end TauCeti
