/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Genus
public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Manifold
public import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.Analysis.Complex.RiemannSurface.Ramification

/-!
# Pseudoholomorphic spheres factor through simple spheres

Let `u : S² → N` be a nonconstant pseudoholomorphic map of class `C²` from the Riemann sphere
`S² = OnePoint ℂ` into a Hausdorff almost complex manifold, with the finite preimage
`B = u⁻¹(u(Crit u))` of its critical values. In McDuff–Salamon's construction of the simple curve
underlying `u` (Proposition 2.5.1), `u` factors as `u = v ∘ π` through the quotient map
`π : S² → S² / Γ` by the closure `Γ` of the coincident-branch relation, a finite holomorphic map
onto a compact connected Riemann surface
(`TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap`), of degree the number `d` of coincident
branches at a point off `B`. This file identifies the quotient with the sphere and shows that the
factor is a simple sphere.

* **The quotient is the sphere.** A compact Riemann surface covered by the sphere has genus zero,
  so `S² / Γ` is biholomorphic to `S²`
  (`TauCeti.CoincidentBranchQuotient.nonempty_diffeomorph_onePoint`). Composing `π` with such a
  biholomorphism gives the factorization `u = v ∘ φ` through a finite holomorphic map
  `φ : S² → S²` whose fibres are the classes of `Γ`, whose local multiplicity at `z` is the local
  multiplicity `e_z` of the coincident-branch relation, and whose degree is `d`, with a continuous
  factor `v : S² → N` (`TauCeti.exists_finiteHolomorphicMap_eq_comp_and_isSimpleSphere`).
* **The factor is simple.** If `v = w ∘ χ` for a finite holomorphic map `χ : S² → S²`, then
  `u = w ∘ (χ ∘ φ)`. At unramified points, two points with the same image under `χ ∘ φ` carry
  coincident branches of `u` (`TauCeti.RiemannSurface.germFactorsThrough_comp_iff`), so they are
  related by `Γ` and have the same image under `φ`. A generic fibre of `χ ∘ φ`, with
  `deg χ · deg φ` points, then lies in one fibre of `φ`, with at most `deg φ` points, so
  `deg χ = 1`.
* **Simplicity is branch degree one.** Hence a simple sphere, which factors through no map of
  degree greater than one, has `d = 1`; conversely `d = 1` gives an injective point
  (`TauCeti.isSomewhereInjective_iff_forall_ncard_setOf_germFactorsThrough_eq_one`), and a sphere
  with an injective point is simple. So for a `C²` pseudoholomorphic sphere, being simple, having
  branch degree one (`TauCeti.isSimpleSphere_iff_degree_mk_eq_one`), having no two distinct
  points with coincident branches
  (`TauCeti.isSimpleSphere_iff_forall_germFactorsThrough_imp_eq`) and having an injective point
  (`TauCeti.isSimpleSphere_iff_isSomewhereInjective`) are equivalent. The noninjective points of a
  simple sphere form a countable set
  (`TauCeti.IsSimpleSphere.countable_setOf_not_isInjectivePoint`).

The homology class of `u` is then `deg φ` times that of `v`, by
`FiniteHolomorphicMap.mapFundamentalClass_complexHomologicalOrientation_comp` in the namespace
`TauCeti.RiemannSurface`.
The factor `v` is continuous and simple in the sense of `TauCeti.IsSimpleSphere`, which asks no
regularity. The descended curve on `S² / Γ` is pseudoholomorphic on the complement of the image of
`B`, for the charts pushed forward from `S²`
(`TauCeti.CoincidentBranchQuotient.isPseudoholomorphic_curve_comp_subtypeVal`); the smoothness and
pseudoholomorphy of `v` on the whole sphere, which need the removal of its singularities at the
finitely many points of `φ(B)`, are not treated here.

## Main results

* `TauCeti.CoincidentBranchQuotient.nonempty_diffeomorph_onePoint`: the quotient of a sphere by its
  coincident branches is biholomorphic to the sphere.
* `TauCeti.exists_finiteHolomorphicMap_eq_comp_and_isSimpleSphere`: a pseudoholomorphic sphere
  factors through a finite holomorphic map of the sphere of degree `d`, with fibres the classes of
  `Γ` and local multiplicities `e_z`, followed by a simple sphere.
* `TauCeti.isSimpleSphere_iff_degree_mk_eq_one`, `TauCeti.isSimpleSphere_iff_isSomewhereInjective`,
  `TauCeti.isSimpleSphere_iff_forall_germFactorsThrough_imp_eq`: a pseudoholomorphic sphere is
  simple exactly when its branch degree is one, exactly when it has an injective point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*, arXiv:1011.1690,
  Proposition 4.3 and Definitions 4.4 and 4.5.
-/

public section

open Function Set Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure RiemannSurface

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N} {u : OnePoint ℂ → N}

/-- **The quotient of a sphere by its coincident branches is the sphere.** For a nonconstant `C²`
pseudoholomorphic map `u` from the Riemann sphere into a Hausdorff almost complex manifold, the
quotient `S² / Γ` by the closure of the coincident-branch relation, with its atlas of branch charts
`TauCeti.CoincidentBranchQuotient.chartedSpace`, is biholomorphic to the Riemann sphere: it is
covered by the sphere, so it has genus zero. -/
theorem CoincidentBranchQuotient.nonempty_diffeomorph_onePoint (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    Nonempty (CoincidentBranchQuotient I u ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :=
  letI := CoincidentBranchQuotient.chartedSpace hu hJu hne
  haveI := CoincidentBranchQuotient.isManifold hu hJu hne
  haveI := CoincidentBranchQuotient.t2Space hu hJu hne
  (CoincidentBranchQuotient.finiteHolomorphicMap hu hJu hne).nonempty_diffeomorph_onePoint

omit [T2Space N] in
/-- **A factor through the coincident-branch classes is simple.** Let `u = v ∘ φ` for a finite
holomorphic map `φ` of the sphere whose fibres contain the coincident branches of `u` off `B`. If
`v = w ∘ χ` for a finite holomorphic map `χ` of the sphere, a generic fibre of `χ ∘ φ` lies in a
fibre of `φ`, so `deg χ · deg φ ≤ deg φ` and `deg χ = 1`. -/
private theorem isSimpleSphere_of_eq_comp (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {φ : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)}
    {v : OnePoint ℂ → N} (huv : u = v ∘ φ)
    (hφ : ∀ z ∉ criticalValuePreimage I u, ∀ ζ, GermFactorsThrough u z u ζ → φ z = φ ζ) :
    IsSimpleSphere v where
  nonconstant := by
    obtain ⟨x₁, x₂, h⟩ := hne
    exact ⟨φ x₁, φ x₂, by simpa [huv] using h⟩
  degree_eq_one χ w hvw := by
    set F := χ.comp φ
    have huF : u = w ∘ F := by rw [huv, hvw, FiniteHolomorphicMap.coe_comp, comp_assoc]
    -- A value `y` of `F` off the branch values of `F` and off `F(B)`.
    have hfin : (F.branchValues ∪ F '' criticalValuePreimage I u).Finite :=
      F.finite_branchValues.union ((finite_criticalValuePreimage hu hJu hne).image F)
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
      exact (Nat.le_add_right _ _).trans (card_fiber_add_sum_localMultiplicity_sub_one φ _).le
    have hle := (Set.ncard_le_ncard hsub (φ.finite_fiber _)).trans hφle
    rw [hF, degree_comp] at hle
    have := degree_pos χ
    have := degree_pos φ
    nlinarith

/-- **A pseudoholomorphic sphere factors through a simple sphere.** Let `u` be a nonconstant `C²`
pseudoholomorphic map from the Riemann sphere into a Hausdorff almost complex manifold, with the
preimage `B = u⁻¹(u(Crit u))` of its critical values. Then `u = v ∘ φ` for a finite holomorphic
map `φ` of the sphere to itself and a continuous simple sphere `v`, where

* two points have the same image under `φ` exactly when they are related by the closure `Γ` of the
  coincident-branch relation of `u`;
* the local multiplicity of `φ` at `z` is the local multiplicity `e_z` of the coincident-branch
  relation (`TauCeti.coincidentBranchMultiplicity`);
* the degree of `φ` is the number of points whose branch the branch of `u` at a point `z ∉ B`
  factors holomorphically through.

The map `φ` is the quotient map `S² → S² / Γ` followed by a biholomorphism of the quotient with the
sphere (`TauCeti.CoincidentBranchQuotient.nonempty_diffeomorph_onePoint`). -/
theorem exists_finiteHolomorphicMap_eq_comp_and_isSimpleSphere (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ∃ (φ : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) (v : OnePoint ℂ → N),
      u = v ∘ φ ∧ Continuous v ∧ IsSimpleSphere v ∧
      (∀ z ζ, φ z = φ ζ ↔ (z, ζ) ∈ coincidentBranchClosure I u) ∧
      (∀ z, localMultiplicity φ z = coincidentBranchMultiplicity I u z) ∧
      ∀ z ∉ criticalValuePreimage I u, degree φ = {ζ | GermFactorsThrough u z u ζ}.ncard := by
  let := CoincidentBranchQuotient.chartedSpace hu hJu hne
  have := CoincidentBranchQuotient.isManifold hu hJu hne
  have := CoincidentBranchQuotient.t2Space hu hJu hne
  obtain ⟨ψ⟩ := CoincidentBranchQuotient.nonempty_diffeomorph_onePoint hu hJu hne
  let π := CoincidentBranchQuotient.finiteHolomorphicMap hu hJu hne
  have hπ : ⇑π = CoincidentBranchQuotient.mk I u :=
    CoincidentBranchQuotient.coe_finiteHolomorphicMap hu hJu hne
  -- The biholomorphism `ψ` as a finite holomorphic map, of degree one and local multiplicity one.
  have hψne : ∃ x x', ψ x ≠ ψ x' := by
    obtain ⟨x₁, x₂, h⟩ := CoincidentBranchQuotient.exists_mk_ne_mk (I := I) hu.continuous hne
    exact ⟨_, _, ψ.injective.ne h⟩
  let ψ' := FiniteHolomorphicMap.ofMDifferentiable (ψ.contMDiff.mdifferentiable (by simp)) hψne
  have hψ' : ⇑ψ' = ψ := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  have hψ'1 : degree ψ' = 1 := by
    obtain ⟨q⟩ : Nonempty (CoincidentBranchQuotient I u) := ⟨π ((0 : ℂ) : OnePoint ℂ)⟩
    exact degree_eq_one_of_injOn ψ' (x := q) univ_mem (hψ' ▸ ψ.injective.injOn)
      fun x h ↦ ψ.injective (hψ' ▸ h)
  have hψ'lm (q : CoincidentBranchQuotient I u) : localMultiplicity ψ' q = 1 := by
    have := localMultiplicity_le_degree ψ' q
    have := localMultiplicity_pos ψ' q
    omega
  let φ := ψ'.comp π
  have hφ (z : OnePoint ℂ) : φ z = ψ (CoincidentBranchQuotient.mk I u z) := by
    rw [FiniteHolomorphicMap.coe_comp, comp_apply, hψ', hπ]
  have hfib (z ζ : OnePoint ℂ) : φ z = φ ζ ↔ (z, ζ) ∈ coincidentBranchClosure I u := by
    rw [hφ, hφ]
    exact ψ.injective.eq_iff.trans (CoincidentBranchQuotient.mk_eq_mk_iff hu hJu hne)
  let v := CoincidentBranchQuotient.curve I hu.continuous ∘ ψ.symm
  have huv : u = v ∘ φ := funext fun z ↦ by
    simp only [v, comp_apply, hφ, Diffeomorph.symm_apply_apply, CoincidentBranchQuotient.curve_mk]
  refine ⟨φ, v, huv, (CoincidentBranchQuotient.continuous_curve _).comp ψ.symm.continuous,
    isSimpleSphere_of_eq_comp (hu.of_le one_le_two) hJu hne huv fun z hz ζ hzζ ↦ (hfib z ζ).2
      (mem_coincidentBranchClosure_of_germFactorsThrough hz hzζ), hfib, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · rw [localMultiplicity_comp, hψ'lm, one_mul, hπ]
    exact CoincidentBranchQuotient.localMultiplicity_mk hu hJu hne z
  · have hzB : CoincidentBranchQuotient.mk I u z ∉
        CoincidentBranchQuotient.mk I u '' criticalValuePreimage I u := fun h ↦ hz (by
      rwa [← CoincidentBranchQuotient.preimage_image_mk_criticalValuePreimage hu.continuous])
    rw [degree_comp, hψ'1, one_mul, hπ, CoincidentBranchQuotient.degree_mk hu hJu hne hzB,
      CoincidentBranchQuotient.preimage_mk_singleton_mk_of_notMem hu hJu hne hz]

/-- **A simple pseudoholomorphic sphere has branch degree one.** For a nonconstant `C²`
pseudoholomorphic map `u` from the Riemann sphere into a Hausdorff almost complex manifold, `u` is a
simple sphere exactly when the quotient map `π : S² → S² / Γ` by the closure of its
coincident-branch relation has degree one, for the atlas of branch charts
`TauCeti.CoincidentBranchQuotient.chartedSpace`. -/
theorem isSimpleSphere_iff_degree_mk_eq_one (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := CoincidentBranchQuotient.chartedSpace hu hJu hne
    IsSimpleSphere u ↔ degree (CoincidentBranchQuotient.mk I u) = 1 := by
  let := CoincidentBranchQuotient.chartedSpace hu hJu hne
  -- Both sides say that the fibres of `π` off `π(B)` are points, through a point `z₀ ∉ B`.
  obtain ⟨z₀, hz₀⟩ := (finite_criticalValuePreimage (hu.of_le one_le_two) hJu hne).infinite_compl
    |>.nonempty
  have hz₀B : CoincidentBranchQuotient.mk I u z₀ ∉
      CoincidentBranchQuotient.mk I u '' criticalValuePreimage I u := fun h ↦ hz₀ (by
    rwa [← CoincidentBranchQuotient.preimage_image_mk_criticalValuePreimage hu.continuous])
  have hd := CoincidentBranchQuotient.degree_mk hu hJu hne hz₀B
  rw [CoincidentBranchQuotient.preimage_mk_singleton_mk_of_notMem hu hJu hne hz₀] at hd
  obtain ⟨φ, v, huv, -, -, -, -, hφ⟩ :=
    exists_finiteHolomorphicMap_eq_comp_and_isSimpleSphere hu hJu hne
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hd, ← hφ z₀ hz₀]
    exact h.degree_eq_one φ v huv
  · refine IsSomewhereInjective.isSimpleSphere ?_ (hu.of_le one_le_two)
    refine (isSomewhereInjective_iff_forall_ncard_setOf_germFactorsThrough_eq_one hu hJu hne).2
      fun z hz ↦ ?_
    rw [← hφ z hz, hφ z₀ hz₀, ← hd, h]

/-- **A pseudoholomorphic sphere is simple exactly when it has an injective point.** A `C²`
pseudoholomorphic map from the Riemann sphere into a Hausdorff almost complex manifold is a simple
sphere if and only if it is somewhere injective. -/
theorem isSimpleSphere_iff_isSomewhereInjective (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u) :
    IsSimpleSphere u ↔ IsSomewhereInjective 𝓘(ℝ, ℂ) I u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isSimpleSphere (hu.of_le one_le_two)⟩
  let := CoincidentBranchQuotient.chartedSpace hu hJu h.nonconstant
  have hd := (isSimpleSphere_iff_degree_mk_eq_one hu hJu h.nonconstant).1 h
  refine (isSomewhereInjective_iff_forall_ncard_setOf_germFactorsThrough_eq_one hu hJu
    h.nonconstant).2 fun z hz ↦ ?_
  have hzB : CoincidentBranchQuotient.mk I u z ∉
      CoincidentBranchQuotient.mk I u '' criticalValuePreimage I u := fun h ↦ hz (by
    rwa [← CoincidentBranchQuotient.preimage_image_mk_criticalValuePreimage hu.continuous])
  rw [← CoincidentBranchQuotient.preimage_mk_singleton_mk_of_notMem hu hJu h.nonconstant hz,
    ← CoincidentBranchQuotient.degree_mk hu hJu h.nonconstant hzB, hd]

/-- **A pseudoholomorphic sphere is simple exactly when it has no coincident branches.** A `C²`
pseudoholomorphic map `u` from the Riemann sphere into a Hausdorff almost complex manifold is a
simple sphere if and only if the branch of `u` at a point factors holomorphically through the
branch of `u` at no other point. -/
theorem isSimpleSphere_iff_forall_germFactorsThrough_imp_eq (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u) :
    IsSimpleSphere u ↔ ∀ z ζ, GermFactorsThrough u z u ζ → ζ = z :=
  (isSimpleSphere_iff_isSomewhereInjective hu hJu).trans
    (isSomewhereInjective_iff_forall_germFactorsThrough_imp_eq hu hJu)

/-- **A simple sphere has countably many noninjective points.** For a simple `C²`
pseudoholomorphic map `u` from the Riemann sphere into a Hausdorff almost complex manifold, the
points at which `du` vanishes or which share their value with another point form a countable
set. -/
theorem IsSimpleSphere.countable_setOf_not_isInjectivePoint (h : IsSimpleSphere u)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u) :
    {z | ¬IsInjectivePoint 𝓘(ℝ, ℂ) I u z}.Countable :=
  TauCeti.countable_setOf_not_isInjectivePoint hu hJu
    ((isSimpleSphere_iff_forall_germFactorsThrough_imp_eq hu hJu).1 h)

end TauCeti
