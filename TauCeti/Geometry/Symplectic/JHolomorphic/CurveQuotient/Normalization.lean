/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.RiemannSurface
public import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Pseudoholomorphic
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# A closed curve factors through a somewhere injective curve

Let `S` be a compact connected Hausdorff Riemann surface, `N` a Hausdorff manifold with a smooth
almost complex structure `J`, and `u : S → N` a nonconstant pseudoholomorphic map of class `C¹`,
with the finite preimage `B = u⁻¹(u(Crit u))` of its critical values. In McDuff–Salamon's
construction of the simple curve underlying `u` (Proposition 2.5.1), `u` factors as `u = v ∘ π`
through the quotient map `π : S → S / Γ` by the closure `Γ` of the coincident-branch relation, a
finite holomorphic map onto the compact connected Riemann surface `S / Γ`
(`TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap`), with a smooth pseudoholomorphic curve
`v : S / Γ → N` (`TauCeti.CoincidentBranchQuotient.contMDiff_curve`,
`TauCeti.CoincidentBranchQuotient.isPseudoholomorphic_curve`). This file shows that `v` is
somewhere injective (`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_curve`): it has a point
`q` at which `dv` is injective and with `v⁻¹(v q) = {q}`. So every nonconstant closed
pseudoholomorphic curve factors through a finite holomorphic map onto a compact connected Riemann
surface followed by a somewhere injective curve
(`TauCeti.exists_isSomewhereInjective_comp_finiteHolomorphicMap`), whatever the genus of `S`. The
sphere case, `TauCeti.exists_finiteHolomorphicMap_eq_comp_and_isSimpleSphere` in
`TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Sphere`, is derived from it.

**Degree one.** `u` is somewhere injective exactly when `π` is injective
(`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_iff_mk_injective`), exactly when `π` has
degree one (`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_iff_degree_mk_eq_one`). A
somewhere injective map factors only through covers of degree one
(`TauCeti.IsSomewhereInjective.degree_eq_one`), and a cover of degree one is a biholomorphism.
Conversely, if `π` is injective, the coincident branches of `u` at a point off `B`, which form the
fibre of `π` through it, reduce to the point itself, so `u` has an injective point
(`TauCeti.isSomewhereInjective_iff_forall_ncard_setOf_germFactorsThrough_eq_one`).

**The counting argument.** Let `u = w ∘ χ ∘ φ` for finite holomorphic maps `φ : S → Q` and
`χ : Q → R` of connected Riemann surfaces, where the fibres of `φ` contain the coincident branches
of `u` at the points off `B`. At unramified points, two points with the same image under `χ ∘ φ`
carry coincident branches of `u` (`TauCeti.RiemannSurface.germFactorsThrough_comp_iff`), so they
have the same image under `φ`. A generic fibre of `χ ∘ φ`, with `deg χ · deg φ` points, then lies
in one fibre of `φ`, with at most `deg φ` points, so `deg χ = 1`
(`TauCeti.degree_eq_one_of_eq_comp_comp`).

**The proof.** The curve `v` is itself a nonconstant `C¹` pseudoholomorphic map from a compact
connected Hausdorff Riemann surface, so it is somewhere injective exactly when its own quotient
map `π_v : S / Γ → (S / Γ) / Γ_v` has degree one
(`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_iff_degree_mk_eq_one`). Now
`u = w ∘ π_v ∘ π` for the curve `w` of `v`, and the fibres of `π` contain the coincident branches
of `u` at the points off `B`, since these are related by `Γ`. A generic fibre of `π_v ∘ π`
therefore lies in a fibre of `π`, which forces `deg π_v = 1`
(`TauCeti.degree_eq_one_of_eq_comp_comp`).

As a consequence, `u` is somewhere injective exactly when every factorization `u = v' ∘ π'`
through a finite holomorphic map `π'` onto a connected Riemann surface has `deg π' = 1`
(`TauCeti.isSomewhereInjective_iff_forall_degree_eq_one`): such a map is a simple curve.

## Main results

* `TauCeti.CoincidentBranchQuotient.isSomewhereInjective_iff_degree_mk_eq_one`: `u` is somewhere
  injective exactly when `π` has degree one.
* `TauCeti.degree_eq_one_of_eq_comp_comp`: a factor through a cover whose fibres contain the
  coincident branches of `u` is no multiple cover.
* `TauCeti.CoincidentBranchQuotient.isSomewhereInjective_curve`: the curve `v` on `S / Γ` with
  `u = v ∘ π` is somewhere injective.
* `TauCeti.exists_isSomewhereInjective_comp_finiteHolomorphicMap`: `u` factors as `v ∘ π` through
  a finite holomorphic map `π` onto a compact connected Riemann surface, whose fibres are the
  classes of `Γ` and whose degree is the number of coincident branches at a point off `B`, and a
  smooth pseudoholomorphic somewhere injective `v`.
* `TauCeti.isSomewhereInjective_iff_forall_degree_eq_one`: `u` is somewhere injective exactly
  when it factors through no finite holomorphic map of degree greater than one.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*,
  arXiv:1011.1690, Definition 4.5 and Proposition 4.3.
-/

public section

open Function Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe w

namespace TauCeti

open SmoothAlmostComplexStructure CoincidentBranchQuotient RiemannSurface

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N}
  {S Q R : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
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

end TauCeti

namespace TauCeti.CoincidentBranchQuotient

open SmoothAlmostComplexStructure RiemannSurface

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N}
  {S : Type w} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] {u : S → N}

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
  have := t2Space ((hJu.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)) hJu hne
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
  have := t2Space ((hJu.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)) hJu hne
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
  have hu₂ : ContMDiff 𝓘(ℝ, ℂ) I 2 u :=
    (hJu.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)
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

/-! ### The curve on the quotient -/

/-- **The curve underlying a closed curve is somewhere injective.** Let `u` be a nonconstant `C¹`
pseudoholomorphic map from a compact connected Hausdorff Riemann surface `S` into a Hausdorff
almost complex manifold. Then the curve `v : S / Γ → N` with `u = v ∘ π`, on the Riemann surface
`S / Γ` with the atlas of branch charts `TauCeti.CoincidentBranchQuotient.chartedSpace`, has an
injective point. -/
theorem isSomewhereInjective_curve (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    IsSomewhereInjective 𝓘(ℝ, ℂ) I (curve I hu.continuous) := by
  -- `S` is nonempty since `u` takes two values, so it is connected.
  have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
  have hu₂ : ContMDiff 𝓘(ℝ, ℂ) I 2 u :=
    (hJu.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  have := t2Space hu₂ hJu hne
  set v := curve I hu.continuous
  have hv : ContMDiff 𝓘(ℝ, ℂ) I 1 v :=
    (contMDiff_curve hu hJu hne).of_le (WithTop.coe_le_coe.2 le_top)
  have hJv := isPseudoholomorphic_curve hu hJu hne
  have hnev : ∃ q₁ q₂, v q₁ ≠ v q₂ := by
    obtain ⟨x₁, x₂, h⟩ := hne
    exact ⟨mk I u x₁, mk I u x₂, by simpa only [v, curve_mk] using h⟩
  rw [isSomewhereInjective_iff_degree_mk_eq_one hv hJv hnev]
  let := chartedSpace hv hJv hnev
  have := isManifold hv hJv hnev 1
  have := t2Space ((hJv.contMDiff hv).of_le (WithTop.coe_le_coe.2 le_top)) hJv hnev
  rw [← coe_finiteHolomorphicMap hv hJv hnev]
  refine degree_eq_one_of_eq_comp_comp hu hJu hne (φ := finiteHolomorphicMap hu hJu hne)
    (w := curve I hv.continuous) ?_ fun z hz ζ hzζ ↦ ?_
  · ext z
    simp only [comp_apply, coe_finiteHolomorphicMap, curve_mk, v]
  · rw [coe_finiteHolomorphicMap]
    exact (mk_eq_mk_iff hu₂ hJu hne).2 (mem_coincidentBranchClosure_of_germFactorsThrough hz hzζ)

end TauCeti.CoincidentBranchQuotient

namespace TauCeti

open SmoothAlmostComplexStructure CoincidentBranchQuotient RiemannSurface

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N}
  {S : Type w} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] {u : S → N}

/-- **A closed curve factors through a somewhere injective curve.** Let `u` be a nonconstant `C¹`
pseudoholomorphic map from a compact connected Hausdorff Riemann surface `S` into a Hausdorff
almost complex manifold, with the preimage `B = u⁻¹(u(Crit u))` of its critical values. Then
`u = v ∘ π` for a finite holomorphic map `π : S → S₀` onto a compact connected Hausdorff Riemann
surface `S₀` and a smooth pseudoholomorphic somewhere injective `v : S₀ → N`, where

* two points have the same image under `π` exactly when they are related by the closure `Γ` of the
  coincident-branch relation of `u`;
* the local multiplicity of `π` at `z` is the local multiplicity `e_z` of the coincident-branch
  relation (`TauCeti.coincidentBranchMultiplicity`);
* the degree of `π` is the number of points whose branch the branch of `u` at a point `z ∉ B`
  factors holomorphically through.

The surface `S₀` is the quotient `S / Γ` with its atlas of branch charts. -/
theorem exists_isSomewhereInjective_comp_finiteHolomorphicMap (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ∃ (S₀ : Type w) (_ : TopologicalSpace S₀) (_ : ChartedSpace ℂ S₀) (_ : IsManifold 𝓘(ℂ) ∞ S₀)
      (_ : CompactSpace S₀) (_ : ConnectedSpace S₀) (_ : T2Space S₀)
      (π : FiniteHolomorphicMap S S₀) (v : S₀ → N),
      u = v ∘ π ∧ ContMDiff 𝓘(ℝ, ℂ) I ∞ v ∧ IsPseudoholomorphic (ofComplexManifold ℂ S₀) J v ∧
      IsSomewhereInjective 𝓘(ℝ, ℂ) I v ∧
      (∀ z ζ, π z = π ζ ↔ (z, ζ) ∈ coincidentBranchClosure I u) ∧
      (∀ z, localMultiplicity π z = coincidentBranchMultiplicity I u z) ∧
      ∀ z ∉ criticalValuePreimage I u, degree π = {ζ | GermFactorsThrough u z u ζ}.ncard := by
  have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
  have hu₂ : ContMDiff 𝓘(ℝ, ℂ) I 2 u :=
    (hJu.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  have := t2Space hu₂ hJu hne
  refine ⟨CoincidentBranchQuotient I u, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, finiteHolomorphicMap hu hJu hne, curve I hu.continuous, ?_,
    contMDiff_curve hu hJu hne, isPseudoholomorphic_curve hu hJu hne,
    isSomewhereInjective_curve hu hJu hne, fun z ζ ↦ ?_, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · rw [coe_finiteHolomorphicMap, curve_comp_mk]
  · rw [coe_finiteHolomorphicMap]
    exact mk_eq_mk_iff hu₂ hJu hne
  · rw [coe_finiteHolomorphicMap]
    exact localMultiplicity_mk hu hJu hne z
  · rw [coe_finiteHolomorphicMap]
    exact degree_mk_eq_ncard_setOf_germFactorsThrough hu hJu hne hz

/-- **A closed curve is somewhere injective exactly when it is simple**: a nonconstant `C¹`
pseudoholomorphic map `u` from a compact connected Hausdorff Riemann surface `S` into a Hausdorff
almost complex manifold has an injective point if and only if every factorization `u = v ∘ π`
through a finite holomorphic map `π` onto a connected Hausdorff Riemann surface has `deg π = 1`.
The cover `π` is taken in the universe of `S`, which contains the quotient `S / Γ`. -/
theorem isSomewhereInjective_iff_forall_degree_eq_one (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    IsSomewhereInjective 𝓘(ℝ, ℂ) I u ↔
      ∀ (Q : Type w) [TopologicalSpace Q] [ChartedSpace ℂ Q] [IsManifold 𝓘(ℂ) 1 Q] [T2Space Q]
        [PreconnectedSpace Q] (π : FiniteHolomorphicMap S Q) (v : Q → N), u = v ∘ π →
          degree π = 1 := by
  refine ⟨fun h Q _ _ _ _ _ π v huv ↦ ?_, fun h ↦ ?_⟩
  · subst huv
    exact h.degree_eq_one hu
  · let := chartedSpace hu hJu hne
    have := isManifold hu hJu hne 1
    have := t2Space ((hJu.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)) hJu hne
    have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
    rw [isSomewhereInjective_iff_degree_mk_eq_one hu hJu hne,
      ← coe_finiteHolomorphicMap hu hJu hne]
    refine h _ (finiteHolomorphicMap hu hJu hne) (curve I hu.continuous) ?_
    rw [coe_finiteHolomorphicMap, curve_comp_mk]

end TauCeti
