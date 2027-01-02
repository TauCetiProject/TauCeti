/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Lindelof
public import TauCeti.Analysis.Complex.RiemannSurface.Descent
public import TauCeti.Analysis.Complex.RiemannSurface.SomewhereInjective
public import TauCeti.Geometry.Symplectic.JHolomorphic.BranchDegree
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.DerivedSet
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.Analysis.Complex.RiemannSurface.Ramification
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.Immersion.Family
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.DoublePoints
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Topology.ExtendFrom
import TauCeti.Topology.MapClusterPt
import TauCeti.Topology.Separation.Hausdorff

/-!
# Somewhere injective closed pseudoholomorphic curves

Let `S` be a compact connected Hausdorff Riemann surface, `N` a Hausdorff manifold with a smooth
almost complex structure `J`, and `u : S → N` a nonconstant pseudoholomorphic map of class `C²`.
Off the finite preimage `B = u⁻¹(u(Crit u))` of its critical values, the classes of the
coincident-branch relation `Γ₀` all have the same number `d ≥ 1` of points
(`TauCeti.exists_pos_forall_ncard_setOf_germFactorsThrough_eq`); here `z` and `ζ` are related when
the branch of `u` at `z` factors holomorphically through the branch of `u` at `ζ`
(`TauCeti.RiemannSurface.GermFactorsThrough u z u ζ`). This `d` is the degree of the branched cover
through which `u` factors over its simple curve (McDuff–Salamon, Proposition 2.5.1). This file
shows that `d = 1` exactly when `u` has an injective point, a point `z` with `du(z)` injective and
`u⁻¹(u z) = {z}` (`TauCeti.IsInjectivePoint`), and that the injective points of such a curve are
all points except a countable set of noninjective points, which accumulates at no point where `u`
is immersed. It then shows that the factorization of a closed curve through a somewhere injective
one is unique (McDuff–Salamon, Proposition 2.5.1).

* **Branch degree one everywhere.** If no point of a dense set, such as the complement of `B`, is
  related to another point, then no point of `S` at all is related to another point
  (`TauCeti.RiemannSurface.GermFactorsThrough.eq_of_dense`). A factorization `u = u ∘ φ` near `z`
  with `φ z = ζ ≠ z` relates every point `w` near `z` to `φ w ≠ w`, and some of these `w` lie in
  the dense set.
* **Injective points accumulate.** If no point other than an immersed point `z₀` is related to
  `z₀`, the points near `z₀` other than `z₀` are injective points
  (`TauCeti.eventually_isInjectivePoint_of_forall_germFactorsThrough_imp_eq`). Otherwise there are
  points `z → z₀`, `z ≠ z₀`, with partners `ζ z ≠ z` of the same value, and by compactness the
  partners cluster at some `ζ₀`. If `ζ₀ = z₀` this contradicts the injectivity of `u` near the
  immersed point `z₀`. If `ζ₀ ≠ z₀`, the image under `u` of every neighbourhood of `z₀` meets `u`
  at points `ζ z ≠ ζ₀` accumulating at `ζ₀`, so the branch of `u` at `ζ₀` factors through the one
  at `z₀` (`TauCeti.germFactorsThrough_of_frequently_mem_image`, McDuff–Salamon, Lemma 2.4.3),
  relating the distinct points `ζ₀` and `z₀`.
* **The equivalence.** An injective point `x` lies off `B`
  (`TauCeti.IsInjectivePoint.notMem_criticalValuePreimage`) and is related only to itself, so its
  class has one element and `d = 1`; conversely, if `d = 1` then the noncritical points, which
  exist, are limits of injective points. Hence `u` is somewhere injective exactly when no two
  distinct points of `S` are related
  (`TauCeti.isSomewhereInjective_iff_forall_germFactorsThrough_imp_eq`), exactly when every class
  off `B` has one element
  (`TauCeti.isSomewhereInjective_iff_forall_ncard_setOf_germFactorsThrough_eq_one`).
  For the Riemann sphere, `d = 1` makes `u` a simple sphere: it factors through no holomorphic map
  of the sphere of degree greater than one
  (`TauCeti.isSimpleSphere_of_forall_germFactorsThrough_imp_eq`).
* **The noninjective locus.** For such a curve the injective points are codiscrete within the
  immersed points (`TauCeti.setOf_isInjectivePoint_mem_codiscreteWithin`), so the noninjective
  points, at which `du` vanishes or another point has the same value, accumulate only at the
  finitely many critical points and form a countable set
  (`TauCeti.countable_setOf_not_isInjectivePoint`). No nonempty open subset of a Riemann surface
  is countable (`ChartedSpace.dense_compl_of_countable`), so the injective points are dense
  (`TauCeti.dense_setOf_isInjectivePoint`), and a somewhere injective curve has an injective point
  in every open subset of the target that it meets
  (`TauCeti.IsSomewhereInjective.exists_isInjectivePoint_apply_mem`).
* **Double points.** An immersed somewhere injective curve has finitely many double points, the
  pairs of distinct points with the same image
  (`TauCeti.IsSomewhereInjective.finite_doublePoints`). This only needs the equation near the double
  points (`TauCeti.IsSomewhereInjective.finite_doublePoints_of_eventually_isPseudoholomorphicAt`).
  The double points of an immersion form a compact set. If they accumulate at `(x, y)`, the branch
  of `u` at `y` factors through the branch at `x`, so every point near `y` is again the second
  coordinate of an accumulation point. These second coordinates form an open and closed subset of
  the connected surface, which does not contain an injective point, so it is empty.
* **Uniqueness of the underlying simple curve.** Let `u = v₁ ∘ π₁ = v₂ ∘ π₂` with finite
  holomorphic maps `πᵢ : S → Sᵢ` onto compact connected Riemann surfaces and somewhere injective
  `C²` pseudoholomorphic curves `vᵢ : Sᵢ → N`. At two points `z`, `z'` of `S` where `πᵢ` is
  unramified, the branch of `u` at `z'` factors holomorphically through its branch at `z` exactly
  when `πᵢ z' = πᵢ z` (`TauCeti.IsSomewhereInjective.germFactorsThrough_comp_iff`), by pushing
  changes of coordinate down through local inverses of `πᵢ`
  (`TauCeti.RiemannSurface.germFactorsThrough_comp_iff`). Off a finite subset of `S` the fibres of
  `π₁` and of `π₂` are therefore both described by the germs of `u`, so they coincide; by the open
  mapping theorem they coincide everywhere
  (`TauCeti.RiemannSurface.FiniteHolomorphicMap.apply_eq_of_apply_eq_of_finite`), and two finite
  holomorphic maps with the same fibres differ by a unique biholomorphism
  (`TauCeti.RiemannSurface.FiniteHolomorphicMap.existsUnique_biholomorph_comp_eq`).
* **Curves with image in that of a simple curve.** Let `v` be a somewhere injective closed curve
  and `w` a nonconstant curve with image contained in that of `v`. At a point where `w` is immersed
  and does not take a critical value of `v`, the branch of `w` factors through exactly one branch
  of `v`: through at least one by compactness and accumulation of coincidences, and through at most
  one because no two distinct points of `v` are related. This defines a holomorphic map `φ` with
  `v ∘ φ = w` off a closed discrete set. The fibres of `v` are finite, so `φ` extends continuously
  (`TauCeti.continuous_extendFrom_and_comp_extendFrom_eq`), hence holomorphically. No
  factorization of `w` is assumed, only the containment of images.

## Main results

* `TauCeti.IsSomewhereInjective.germFactorsThrough_iff`: on a somewhere injective closed curve,
  coincident branches occur only at the same point.
* `TauCeti.IsSomewhereInjective.germFactorsThrough_comp_iff`: the coincident branches of
  `v ∘ π` at unramified points lie over the same point of the somewhere injective curve `v`.
* `TauCeti.eventually_isInjectivePoint_of_forall_germFactorsThrough_imp_eq`,
  `TauCeti.setOf_isInjectivePoint_mem_codiscreteWithin`: near an immersed point, the other points
  of a curve of branch degree one are injective points.
* `TauCeti.isSomewhereInjective_iff_forall_germFactorsThrough_imp_eq`,
  `TauCeti.isSomewhereInjective_iff_forall_ncard_setOf_germFactorsThrough_eq_one`: a closed curve
  is somewhere injective exactly when its branch degree `d` is one.
* `TauCeti.isSimpleSphere_of_forall_germFactorsThrough_imp_eq`: a sphere of branch degree one is
  simple.
* `TauCeti.countable_setOf_not_isInjectivePoint`: a closed curve of branch degree one has countably
  many noninjective points.
* `TauCeti.dense_setOf_isInjectivePoint`,
  `TauCeti.IsSomewhereInjective.dense_setOf_isInjectivePoint`: so its injective points are dense.
* `TauCeti.IsSomewhereInjective.exists_isInjectivePoint_apply_mem`: a somewhere injective closed
  curve has an injective point in every open set that it meets.
* `TauCeti.IsSomewhereInjective.finite_doublePoints_of_eventually_isPseudoholomorphicAt`,
  `TauCeti.IsSomewhereInjective.finite_doublePoints`: a somewhere injective immersed closed curve
  has finitely many double points, even if it is pseudoholomorphic only near them.
* `TauCeti.existsUnique_biholomorph_of_isSomewhereInjective`: uniqueness of the factorization of
  a closed pseudoholomorphic curve through a somewhere injective one.
* `TauCeti.IsSomewhereInjective.exists_mdifferentiable_comp_eq_of_range_subset`: a nonconstant curve
  inside the image of a somewhere injective closed curve factors holomorphically through it.
* `TauCeti.IsSomewhereInjective.exists_biholomorph_comp_eq_of_range_subset`: two somewhere injective
  closed curves with the same image differ by a biholomorphism.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Lemma 2.4.3 and Proposition 2.5.1.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*, arXiv:1011.1690,
  Proposition 4.3 and Definitions 4.4 and 4.5.
-/

public section

open Function Set Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure RiemannSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : S → N}

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- An injective point `x` of a map `u : S → N` from a Riemann surface lies outside the preimage
`B = u⁻¹(u(Crit u))` of its critical values: `x` is the only point of its fibre, and `u` is
immersed at `x`. -/
theorem IsInjectivePoint.notMem_criticalValuePreimage {x : S}
    (hx : IsInjectivePoint 𝓘(ℝ, ℂ) I u x) : x ∉ criticalValuePreimage I u := fun hB ↦ by
  obtain ⟨y, hy0, hyx⟩ := mem_criticalValuePreimage.1 hB
  exact mfderiv_ne_zero_of_injective hx.injective_mfderiv (hx.eq_of_apply_eq hyx ▸ hy0)

/-- On a closed curve whose coincident-branch classes off `B = u⁻¹(u(Crit u))` all have one
element, the branch of `u` at a point factors holomorphically through the branch of `u` at no
other point. -/
private theorem eq_of_germFactorsThrough_of_forall_ncard_eq_one [CompactSpace S]
    [PreconnectedSpace S] [T2Space S] (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (h1 : ∀ z ∉ criticalValuePreimage I u, {ζ | GermFactorsThrough u z u ζ}.ncard = 1)
    {z ζ : S} (hzζ : GermFactorsThrough u z u ζ) : ζ = z := by
  have : PerfectSpace S := ChartedSpace.perfectSpace (H := ℂ)
  refine GermFactorsThrough.eq_of_dense (s := (criticalValuePreimage I u)ᶜ) ?_
    (fun y hy ζ' hζ' ↦ ?_) hzζ
  · rw [compl_eq_univ_sdiff]
    exact dense_univ.sdiff_finite (finite_criticalValuePreimage hu hJu hne)
  · -- The class of `y` is a singleton containing `y`, so it is `{y}`.
    obtain ⟨a, ha⟩ := ncard_eq_one.1 (h1 y hy)
    have hya : y = a := mem_singleton_iff.1 (ha ▸ GermFactorsThrough.refl u y)
    exact setOf_germFactorsThrough_eq_singleton_iff.1 (hya ▸ ha) ζ' hζ'

/-- **On a closed curve of branch degree one, the points near an immersed point are injective.**
Let `u : S → N` be a `C²` pseudoholomorphic map from a compact Riemann surface into a Hausdorff
almost complex manifold, immersed at `z₀`, such that the branch of `u` at no point other than `z₀`
factors holomorphically through the branch of `u` at `z₀`. Then every point near `z₀` other than
`z₀` is an injective point of `u`. -/
theorem eventually_isInjectivePoint_of_forall_germFactorsThrough_imp_eq [CompactSpace S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z₀ : S}
    (hd : ∀ ζ, GermFactorsThrough u ζ u z₀ → ζ = z₀)
    (hz₀ : mfderiv 𝓘(ℝ, ℂ) I u z₀ ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀, IsInjectivePoint 𝓘(ℝ, ℂ) I u z := by
  have hinj₀ : Injective (mfderiv 𝓘(ℝ, ℂ) I u z₀) :=
    (hJu.isPseudoholomorphicAt z₀).injective_mfderiv_iff_ne_zero.2 hz₀
  -- `u` is injective on a neighbourhood `t` of `z₀`, and immersed near `z₀`.
  obtain ⟨t, ht, htinj⟩ := (hu z₀).exists_mem_nhds_injOn two_ne_zero hinj₀
  have hD := (hu z₀).eventually_injective_mfderiv_of_injective one_le_two hinj₀
  -- An immersed point that is not an injective point shares its value with another point.
  have hpartner : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) I u z) →
      ¬IsInjectivePoint 𝓘(ℝ, ℂ) I u z → ∃ ζ, ζ ≠ z ∧ u ζ = u z := by
    intro z hz hnz
    by_contra! h
    exact hnz ⟨hz, fun ζ hζ ↦ by_contra fun hne ↦ h ζ hne hζ⟩
  choose! ζ hζne hζu using hpartner
  by_contra hfreq
  -- The filter `F` of the noninjective points near `z₀`, other than `z₀`.
  set F := 𝓝[≠] z₀ ⊓ 𝓟 {z | ¬IsInjectivePoint 𝓘(ℝ, ℂ) I u z}
  have hF : F.NeBot := frequently_iff_neBot.1 (not_eventually.1 hfreq)
  have hFz₀ : F ≤ 𝓝 z₀ := inf_le_left.trans nhdsWithin_le_nhds
  have hFt : ∀ᶠ z in F, z ∈ t ∧ z ≠ z₀ ∧ ζ z ≠ z ∧ u (ζ z) = u z := by
    have hne : ∀ᶠ z in F, z ≠ z₀ := mem_inf_of_left self_mem_nhdsWithin
    have hni : ∀ᶠ z in F, ¬IsInjectivePoint 𝓘(ℝ, ℂ) I u z :=
      mem_inf_of_right (mem_principal_self _)
    filter_upwards [hFz₀ ht, hFz₀ hD, hne, hni] with z hzt hzD hzne hzni
    exact ⟨hzt, hzne, hζne z hzD hzni, hζu z hzD hzni⟩
  -- The partners `ζ z` cluster at some point `ζ₀`.
  obtain ⟨ζ₀, hζ₀⟩ := exists_clusterPt_of_compactSpace (map ζ F)
  have hfr : ∀ s ∈ 𝓝 ζ₀, ∃ᶠ z in F, ζ z ∈ s ∧ z ∈ t ∧ z ≠ z₀ ∧ ζ z ≠ z ∧ u (ζ z) = u z :=
    fun s hs ↦ (frequently_map.1 (hζ₀.frequently hs)).and_eventually hFt
  by_cases hζz₀ : ζ₀ = z₀
  · -- Partners near `z₀` contradict the injectivity of `u` on `t`.
    obtain ⟨z, hζt, hzt, -, hζz, hu'⟩ := (hfr t (hζz₀ ▸ ht)).exists
    exact hζz (htinj hζt hzt hu')
  · -- The values `u z` near `u z₀` are taken at points `ζ z ≠ ζ₀` accumulating at `ζ₀`, so the
    -- branch of `u` at `ζ₀` factors through the branch of `u` at `z₀`.
    have hval : u z₀ = u ζ₀ := eq_of_frequently_mem_image hu.continuous.continuousAt
      hu.continuous.continuousAt fun s hs ↦ ((hfr s hs).mono
        fun z h ↦ ⟨ζ z, h.1, h.2.2.2.2⟩).filter_mono hFz₀
    have hacc : ∀ s ∈ 𝓝 z₀, ∃ᶠ b in 𝓝[≠] ζ₀, u b ∈ u '' s := by
      intro s hs
      rw [frequently_nhdsWithin_iff, frequently_iff]
      intro W hW
      obtain ⟨z, ⟨hζW, hzt, hzne, -, hu'⟩, hzs⟩ := ((hfr W hW).and_eventually (hFz₀ hs)).exists
      refine ⟨ζ z, hζW, ⟨z, hzs, hu'.symm⟩, fun hζ ↦ hzne (htinj hzt (mem_of_mem_nhds ht) ?_)⟩
      rw [← hu', hval, ← mem_singleton_iff.1 hζ]
    exact hζz₀ (hd ζ₀ (germFactorsThrough_of_frequently_mem_image hu hJu
      (hu.of_le one_le_two) hJu hz₀ hacc))

/-- **The noninjective points of a closed curve of branch degree one accumulate only at critical
points.** Let `u : S → N` be a `C²` pseudoholomorphic map from a compact Riemann surface into a
Hausdorff almost complex manifold such that the branch of `u` at a point factors holomorphically
through the branch of `u` at no other point. Then the injective points of `u` are codiscrete within
the points where `u` is immersed. -/
theorem setOf_isInjectivePoint_mem_codiscreteWithin [CompactSpace S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hd : ∀ z ζ, GermFactorsThrough u z u ζ → ζ = z) :
    {z | IsInjectivePoint 𝓘(ℝ, ℂ) I u z} ∈
      codiscreteWithin {z | mfderiv 𝓘(ℝ, ℂ) I u z ≠ 0} :=
  mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun _ hz ↦ mem_of_superset
    (eventually_isInjectivePoint_of_forall_germFactorsThrough_imp_eq hu hJu
      (fun ζ h ↦ (hd ζ _ h).symm) hz)
    subset_union_left

/-- **A closed curve of branch degree one has countably many noninjective points.** Let
`u : S → N` be a `C²` pseudoholomorphic map from a compact Riemann surface into a
Hausdorff almost complex manifold such that the branch of `u` at a point factors holomorphically
through the branch of `u` at no other point. Then the points at which `du` vanishes or which share
their value with another point form a countable set. -/
theorem countable_setOf_not_isInjectivePoint [CompactSpace S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hd : ∀ z ζ, GermFactorsThrough u z u ζ → ζ = z) :
    {z | ¬IsInjectivePoint 𝓘(ℝ, ℂ) I u z}.Countable := by
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  -- By compactness there are finitely many critical points.
  have hcrit : {z | mfderiv 𝓘(ℝ, ℂ) I u z = 0}.Finite :=
    finite_setOf_mfderiv_eq_zero_of_forall_frequently_apply_ne (hu.of_le one_le_two) hJu
      fun z ↦ frequently_apply_ne_of_forall_germFactorsThrough_imp_eq (hd z)
  -- Off these points, the noninjective points form a discrete set.
  have hdisc : IsDiscrete ({z | ¬IsInjectivePoint 𝓘(ℝ, ℂ) I u z} ∩
      {z | mfderiv 𝓘(ℝ, ℂ) I u z ≠ 0}) :=
    isDiscrete_of_codiscreteWithin (by
      simpa only [compl_ofPred, not_not] using
        setOf_isInjectivePoint_mem_codiscreteWithin hu hJu hd)
  refine (((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc).union
    hcrit.countable).mono fun z hz ↦ ?_
  by_cases h0 : mfderiv 𝓘(ℝ, ℂ) I u z = 0
  · exact Or.inr h0
  · exact Or.inl ⟨hz, h0⟩

/-- **The injective points of a closed curve of branch degree one are dense.** Let `u : S → N` be a
`C²` pseudoholomorphic map from a compact Riemann surface into a Hausdorff almost complex
manifold such that the branch of `u` at a point factors holomorphically through the branch of `u`
at no other point. Then the injective points of `u` are dense in `S`: the noninjective points are
countably many (`TauCeti.countable_setOf_not_isInjectivePoint`), and no nonempty open subset of a
Riemann surface is countable. -/
theorem dense_setOf_isInjectivePoint [CompactSpace S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hd : ∀ z ζ, GermFactorsThrough u z u ζ → ζ = z) :
    Dense {z | IsInjectivePoint 𝓘(ℝ, ℂ) I u z} := by
  simpa only [compl_ofPred, not_not] using
    ChartedSpace.dense_compl_of_countable (H := ℂ) (fun t ht ↦ ht.dense_compl ℂ)
      (countable_setOf_not_isInjectivePoint hu hJu hd)

/-- **A closed curve of branch degree one is somewhere injective.** Let `u : S → N` be a `C²`
pseudoholomorphic map from a nonempty compact Riemann surface into a Hausdorff almost complex
manifold such that the branch of `u` at a point factors holomorphically through the branch of `u`
at no other point. Then `u` has an injective point. -/
theorem isSomewhereInjective_of_forall_germFactorsThrough_imp_eq [CompactSpace S]
    [Nonempty S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hd : ∀ z ζ, GermFactorsThrough u z u ζ → ζ = z) : IsSomewhereInjective 𝓘(ℝ, ℂ) I u :=
  isSomewhereInjective_iff.2 (dense_setOf_isInjectivePoint hu hJu hd).nonempty

/-- **A somewhere injective curve has no coincident branches.** Let `u : S → N` be a `C²`
pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff almost
complex manifold with an injective point. Then the branch of `u` at `w'` factors holomorphically
through the branch of `u` at `w` only for `w = w'`. -/
theorem IsSomewhereInjective.germFactorsThrough_iff [CompactSpace S] [ConnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (h : IsSomewhereInjective 𝓘(ℝ, ℂ) I u)
    {w w' : S} : GermFactorsThrough u w' u w ↔ w' = w := by
  refine ⟨fun hww' ↦ ?_, fun h ↦ h ▸ .refl u w'⟩
  obtain ⟨x, hx⟩ := isSomewhereInjective_iff.1 h
  have hne : ∃ x₁ x₂, u x₁ ≠ u x₂ := h.exists_apply_ne
  -- The class of the injective point `x` is `{x}`, so all classes off `B` have one point.
  have hx1 : {ζ | GermFactorsThrough u x u ζ} = {x} :=
    setOf_germFactorsThrough_eq_singleton_iff.2 fun _ hζ ↦ hx.eq_of_apply_eq hζ.apply_eq.symm
  obtain ⟨d, -, hd⟩ := exists_pos_forall_ncard_setOf_germFactorsThrough_eq hu hJu hne
  have hd1 : d = 1 := by rw [← hd x hx.notMem_criticalValuePreimage, hx1, ncard_singleton]
  exact (eq_of_germFactorsThrough_of_forall_ncard_eq_one (hu.of_le one_le_two) hJu hne
    (fun y hy ↦ (hd y hy).trans hd1) hww').symm

/-- **A closed curve is somewhere injective exactly when it has branch degree one.** A `C²`
pseudoholomorphic map `u : S → N` from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold has an injective point if and only if the branch of `u` at a
point factors holomorphically through the branch of `u` at no other point. -/
theorem isSomewhereInjective_iff_forall_germFactorsThrough_imp_eq [CompactSpace S]
    [ConnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) :
    IsSomewhereInjective 𝓘(ℝ, ℂ) I u ↔ ∀ z ζ, GermFactorsThrough u z u ζ → ζ = z :=
  ⟨fun h _ _ hzζ ↦ ((h.germFactorsThrough_iff hu hJu).1 hzζ).symm,
    isSomewhereInjective_of_forall_germFactorsThrough_imp_eq hu hJu⟩

/-- **A closed curve is somewhere injective exactly when its branch degree `d` is one.** A
nonconstant `C²` pseudoholomorphic map `u : S → N` from a compact connected Hausdorff Riemann
surface into a Hausdorff almost complex manifold has an injective point if and only if, for every
point `z` outside the preimage `B = u⁻¹(u(Crit u))` of its critical values, `z` is the only point
through whose branch the branch of `u` at `z` factors holomorphically. -/
theorem isSomewhereInjective_iff_forall_ncard_setOf_germFactorsThrough_eq_one [CompactSpace S]
    [ConnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    IsSomewhereInjective 𝓘(ℝ, ℂ) I u ↔
      ∀ z ∉ criticalValuePreimage I u, {ζ | GermFactorsThrough u z u ζ}.ncard = 1 := by
  rw [isSomewhereInjective_iff_forall_germFactorsThrough_imp_eq hu hJu]
  refine ⟨fun h z _ ↦ ?_, fun h z ζ hzζ ↦ ?_⟩
  · rw [setOf_germFactorsThrough_eq_singleton_iff.2 (h z), ncard_singleton]
  · exact eq_of_germFactorsThrough_of_forall_ncard_eq_one (hu.of_le one_le_two) hJu hne h hzζ

/-- **The injective points of a somewhere injective closed curve are dense.** A somewhere
injective `C²` pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold has a dense set of injective points. -/
theorem IsSomewhereInjective.dense_setOf_isInjectivePoint [CompactSpace S] [ConnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (h : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) : Dense {z | IsInjectivePoint 𝓘(ℝ, ℂ) I u z} :=
  TauCeti.dense_setOf_isInjectivePoint hu hJu
    ((isSomewhereInjective_iff_forall_germFactorsThrough_imp_eq hu hJu).1 h)

/-- **A somewhere injective closed curve has injective points in every open set it meets.** Let
`u` be a somewhere injective `C²` pseudoholomorphic map from a compact connected Hausdorff Riemann
surface into a Hausdorff almost complex manifold, and let `U` be an open subset of the target
containing some point of the image of `u`. Then `u` has an injective point `z` with `u z ∈ U`.

For `U` the complement of a closed region on which the almost complex structure is held fixed,
this is the allowed injective point of the spatially relative transversality theorem: a curve
leaving the fixed region has an injective point outside it. -/
theorem IsSomewhereInjective.exists_isInjectivePoint_apply_mem [CompactSpace S]
    [ConnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (h : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) {U : Set N} (hU : IsOpen U) {z₀ : S}
    (hz₀ : u z₀ ∈ U) : ∃ z, IsInjectivePoint 𝓘(ℝ, ℂ) I u z ∧ u z ∈ U := by
  obtain ⟨z, hzU, hz⟩ := (h.dense_setOf_isInjectivePoint hu hJu).inter_open_nonempty (u ⁻¹' U)
    (hU.preimage hu.continuous) ⟨z₀, hz₀⟩
  exact ⟨z, hz, hzU⟩

/-- Let `u : S → N` be a `C²` map which is pseudoholomorphic on an open set `U` and immersed at a
point `x` of `U`. If the double points of `u` accumulate at a double point `(x, y)` with `y` in `U`,
then the branch of `u` at `y` factors holomorphically through the branch at `x`. -/
private theorem germFactorsThrough_of_mem_derivedSet_doublePoints [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) {U : TopologicalSpace.Opens S}
    (hJu : ∀ x ∈ U, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J u x) {x y : U}
    (huxy : u x = u y) (himm : Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (h : ((x : S), (y : S)) ∈ derivedSet {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}) :
    GermFactorsThrough (u ∘ Subtype.val : U → N) y (u ∘ Subtype.val : U → N) x := by
  have hv : ContMDiff 𝓘(ℝ, ℂ) I 2 (u ∘ Subtype.val : U → N) := hu.comp contMDiff_subtypeVal
  have hJv : IsPseudoholomorphic (ofComplexManifold ℂ U) J (u ∘ Subtype.val : U → N) :=
    isPseudoholomorphic_iff.2 fun z ↦ (hJu z z.property).comp
      ((isPseudoholomorphic_ofComplexManifold_subtype_val (E := ℂ) U).isPseudoholomorphicAt z)
  have hdv : mfderiv 𝓘(ℝ, ℂ) I (u ∘ Subtype.val : U → N) x ≠ 0 := by
    refine mfderiv_ne_zero_of_injective ?_
    rw [mfderiv_comp (I' := 𝓘(ℝ, ℂ)) _ (hu.mdifferentiable two_ne_zero _)
      ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero _)]
    exact himm.comp ((isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (n := 1) (U := U)
      ).isInvertible_mfderiv one_ne_zero _).injective
  obtain ⟨t, ht, hinj⟩ := (hu x).exists_mem_nhds_injOn two_ne_zero himm
  -- The coincidences accumulate at `y`, over points near `x`.
  refine germFactorsThrough_of_frequently_mem_image hv hJv (hv.of_le one_le_two) hJv hdv
    fun s hs ↦ ?_
  rw [nhds_subtype_eq_comap, mem_comap] at hs
  obtain ⟨s', hs', hs⟩ := hs
  rw [frequently_nhdsWithin_iff, nhds_subtype_eq_comap, frequently_comap]
  refine (continuous_snd.tendsto ((x : S), (y : S))).frequently
    (((accPt_iff_frequently.1 h).and_eventually (prod_mem_nhds
      (inter_mem (inter_mem ht hs') (U.isOpen.mem_nhds x.property))
      (U.isOpen.mem_nhds y.property))).mono ?_)
  rintro ⟨a, b⟩ ⟨⟨hab, -, huab⟩, ⟨⟨hat, has⟩, haU⟩, hbU⟩
  refine ⟨⟨b, hbU⟩, rfl, ⟨⟨a, haU⟩, hs has, huab⟩, fun hb ↦ hab ?_⟩
  obtain rfl : b = y := congrArg Subtype.val hb
  exact Prod.ext (hinj hat (mem_of_mem_nhds ht) (huab.trans huxy.symm)) rfl

/-- **An accumulating double point spreads.** Let `u : S → N` be a `C²` map which is
pseudoholomorphic on an open set `U`. If the double points of `u` accumulate at a double point
`(x, y)` with `x` and `y` in `U`, and `u` is immersed at `x`, then every point near `y` is the
second coordinate of a pair at which the double points accumulate. -/
private theorem eventually_mem_image_snd_derivedSet_doublePoints [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) {U : Set S} (hU : IsOpen U)
    (hJu : ∀ x ∈ U, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J u x) {x y : S}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) (huxy : u x = u y)
    (himm : Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (h : (x, y) ∈ derivedSet {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}) :
    ∀ᶠ z in 𝓝 y, z ∈ Prod.snd '' derivedSet {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2} := by
  let U' : TopologicalSpace.Opens S := ⟨U, hU⟩
  have hgerm := germFactorsThrough_of_mem_derivedSet_doublePoints (U := U') (x := ⟨x, hx⟩)
    (y := ⟨y, hy⟩) hu hJu huxy himm h
  obtain ⟨φ, hφy, hφd, hφu⟩ := germFactorsThrough_iff.1 hgerm
  have hφc : ContinuousAt (fun z ↦ (φ z : S)) ⟨y, hy⟩ :=
    continuous_subtypeVal.continuousAt.comp hφd.self_of_nhds.continuousAt
  -- Near `y` the pairs `(φ z, z)` are double points, and they accumulate at each other.
  have hpair : ∀ᶠ z : U' in 𝓝 ⟨y, hy⟩,
      ((φ z : S), (z : S)) ∈ {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2} := by
    have hlim : Tendsto (fun z : U' ↦ ((φ z : S), (z : S))) (𝓝 ⟨y, hy⟩) (𝓝 (x, y)) := by
      simpa only [hφy] using hφc.tendsto.prodMk_nhds continuous_subtypeVal.continuousAt.tendsto
    filter_upwards [hφu, hlim.eventually (isOpen_ne_fun continuous_fst continuous_snd
      |>.mem_nhds hxy)] with z h₁ h₂
    exact ⟨h₂, h₁.symm⟩
  have hpair' := (hpair.eventually_nhds).and (hφd.mono fun z hz ↦ hz.continuousAt)
  rw [nhds_subtype_eq_comap] at hpair'
  filter_upwards [eventually_comap.1 hpair', hU.mem_nhds hy] with z hz hzU
  obtain ⟨hz, hφz⟩ := hz ⟨z, hzU⟩ rfl
  refine ⟨(φ ⟨z, hzU⟩, z), accPt_iff_frequently_nhdsNE.2 ?_, rfl⟩
  have : PerfectSpace U' := ChartedSpace.perfectSpace (H := ℂ)
  have hlim : Tendsto (fun z : U' ↦ ((φ z : S), (z : S))) (𝓝[≠] ⟨z, hzU⟩)
      (𝓝[≠] ((φ ⟨z, hzU⟩ : S), z)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_subtypeVal.continuousAt.comp hφz).tendsto.prodMk_nhds
      continuous_subtypeVal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun w hw h ↦ hw (Subtype.ext (congrArg Prod.snd h))⟩
  exact hlim.frequently (hz.filter_mono nhdsWithin_le_nhds).frequently

/-- **An immersion which is pseudoholomorphic near its double points has finitely many of them.**
Let `u` be a somewhere injective `C²` immersion of a compact connected Hausdorff Riemann surface
into a Hausdorff almost complex manifold, and suppose that `u` is pseudoholomorphic near every point
which has the same image as another point. Then there are finitely many ordered pairs of distinct
points with the same image.

Elsewhere `u` need not satisfy any equation. This applies to an immersed curve obtained from a
pseudoholomorphic one by a modification, supported away from the double points of the result. -/
theorem IsSomewhereInjective.finite_doublePoints_of_eventually_isPseudoholomorphicAt
    [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (h : IsSomewhereInjective 𝓘(ℝ, ℂ) I u)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (hJu : ∀ x y, x ≠ y → u x = u y →
      ∀ᶠ z in 𝓝 x, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J u z) :
    {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.Finite := by
  set D := {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2} with hDdef
  have hD : IsCompact D := by
    convert isCompact_univ.isCompact_doublePoints_of_injective_mfderiv (I := 𝓘(ℝ, ℂ)) (J := I)
      (fun x _ ↦ (hu x).of_le one_le_two) (fun x _ ↦ himm x) using 1
    ext q
    simp [hDdef]
  by_contra hinf
  obtain ⟨q₀, -, hq₀⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hD subset_rfl
  have hsub : derivedSet D ⊆ D := (isClosed_iff_derivedSet_subset D).1 hD.isClosed
  -- The second coordinates of the accumulation points form a closed and open subset of `S`.
  have hclosed : IsClosed (Prod.snd '' derivedSet D) :=
    ((hD.of_isClosed_subset (isClosed_derivedSet D) hsub).image continuous_snd).isClosed
  have hopen : IsOpen (Prod.snd '' derivedSet D) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨x, y⟩, hq, rfl⟩
    obtain ⟨hxy, huxy⟩ := hsub hq
    exact eventually_mem_image_snd_derivedSet_doublePoints hu
      (isOpen_setOfPred_eventually_nhds (p := IsPseudoholomorphicAt (ofComplexManifold ℂ S) J u))
      (fun z hz ↦ Filter.Eventually.self_of_nhds hz) (hJu x y hxy huxy)
      (hJu y x hxy.symm huxy.symm) hxy huxy (himm x) hq
  -- It contains the injective point of `u`, which belongs to no double point.
  obtain ⟨x, hx⟩ := isSomewhereInjective_iff.1 h
  obtain ⟨q, hq, rfl⟩ := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, q₀, hq₀, rfl⟩).symm ▸ mem_univ x
  exact (hsub hq).1 (hx.eq_of_apply_eq (hsub hq).2)

/-- **A simple immersed closed curve has finitely many double points.** Let `u` be a somewhere
injective `C²` pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold, and suppose that `u` is an immersion. Then there are finitely
many ordered pairs of distinct points with the same image. -/
theorem IsSomewhereInjective.finite_doublePoints [CompactSpace S] [ConnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (h : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) :
    {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.Finite :=
  h.finite_doublePoints_of_eventually_isPseudoholomorphicAt hu himm
    fun _ _ _ _ ↦ .of_forall hJu.isPseudoholomorphicAt

/-- **A sphere of branch degree one is simple.** A `C²` pseudoholomorphic map `u` of the Riemann
sphere into a Hausdorff almost complex manifold, such that the branch of `u` at a point
factors holomorphically through the branch of `u` at no other point, factors through no holomorphic
map of the sphere to itself of degree greater than one. -/
theorem isSimpleSphere_of_forall_germFactorsThrough_imp_eq [T2Space N] {u : OnePoint ℂ → N}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (hd : ∀ z ζ, GermFactorsThrough u z u ζ → ζ = z) : IsSimpleSphere u :=
  (isSomewhereInjective_of_forall_germFactorsThrough_imp_eq hu hJu hd).isSimpleSphere
    (hu.of_le one_le_two)

/-- **Coincident branches of a multiple cover lie over one point.** Let `u` be a `C²`
pseudoholomorphic, somewhere injective curve on a compact connected Hausdorff Riemann surface and
`π` a map to it, holomorphic near `z` and `z'` and unramified there. Then the branch of `u ∘ π` at
`z'` factors holomorphically through its branch at `z` exactly when `π z' = π z`. -/
theorem IsSomewhereInjective.germFactorsThrough_comp_iff [CompactSpace S] [ConnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hi : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {π : X → S} {z z' : X}
    (hπz : ∀ᶠ x in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π x)
    (hπz' : ∀ᶠ x in 𝓝 z', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π x)
    (hz : localMultiplicity π z = 1) (hz' : localMultiplicity π z' = 1) :
    GermFactorsThrough (u ∘ π) z' (u ∘ π) z ↔ π z' = π z :=
  (RiemannSurface.germFactorsThrough_comp_iff hπz hπz' hz hz').trans
    (hi.germFactorsThrough_iff hu hJu)

/-- **A curve inside a simple closed curve factors through it.** Let `v : S → N` be a somewhere
injective pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff
almost complex manifold, and `w : S' → N` a nonconstant pseudoholomorphic map from a connected
Riemann surface with image contained in that of `v`, both of class `C²`. Then `w = v ∘ φ` for a
holomorphic map `φ : S' → S`. Both curves may have critical points. -/
theorem IsSomewhereInjective.exists_mdifferentiable_comp_eq_of_range_subset [CompactSpace S]
    [ConnectedSpace S] [T2Space S] [T2Space N] {S' : Type*} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) ∞ S'] [PreconnectedSpace S'] {v : S → N} {w : S' → N}
    (hi : IsSomewhereInjective 𝓘(ℝ, ℂ) I v) (hv : ContMDiff 𝓘(ℝ, ℂ) I 2 v)
    (hJv : IsPseudoholomorphic (ofComplexManifold ℂ S) J v) (hw : ContMDiff 𝓘(ℝ, ℂ) I 2 w)
    (hJw : IsPseudoholomorphic (ofComplexManifold ℂ S') J w) (hne : ∃ x₁ x₂, w x₁ ≠ w x₂)
    (h : range w ⊆ range v) : ∃ φ : S' → S, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ v ∘ φ = w := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 S' := .of_le (n := ∞) (by simp)
  have : PerfectSpace S' := ChartedSpace.perfectSpace (H := ℂ)
  have hv₁ := hv.of_le one_le_two
  have hw₁ := hw.of_le one_le_two
  have hcrit := finite_setOf_mfderiv_eq_zero_of_isPseudoholomorphic hv₁ hJv hi.exists_apply_ne
  -- Away from a closed discrete set, `w` is immersed and avoids the critical values of `v`.
  let A : Set S' := {b | mfderiv 𝓘(ℝ, ℂ) I w b ≠ 0} ∩
    ⋂ y ∈ v '' {a | mfderiv 𝓘(ℝ, ℂ) I v a = 0}, {b | w b ≠ y}
  have hA : A ∈ codiscrete S' :=
    inter_mem (setOf_mfderiv_ne_zero_mem_codiscrete_of_isPseudoholomorphic hw₁ hJw hne)
      ((biInter_mem (hcrit.image v)).2 fun y _ ↦
        setOf_ne_mem_codiscrete_of_isPseudoholomorphic hw₁ hJw hne y)
  -- By compactness of `S`, the branch of `w` at such a point factors through some branch of `v`.
  have hex (b : S') (hb : b ∈ A) : ∃ a, GermFactorsThrough w b v a := by
    have : (𝓝[≠] b).NeBot := perfectSpace_iff_forall_not_isolated.1 ‹_› b
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_forall_mem_nhds_frequently_exists_mem
      (p := fun a b ↦ v a = w b) (l := 𝓝[≠] b) <| Eventually.frequently <| .of_forall fun b' ↦
        (h (mem_range_self b')).imp fun a hab ↦ ⟨mem_univ a, hab⟩
    have hab : w b = v a := eq_of_frequently_mem_image hv.continuous.continuousAt
      hw.continuous.continuousAt fun s hs ↦ (ha s hs).filter_mono nhdsWithin_le_nhds
    exact ⟨a, germFactorsThrough_of_frequently_mem_image hv hJv hw₁ hJw
      (fun hda ↦ mem_iInter₂.1 hb.2 (v a) (mem_image_of_mem v hda) hab) ha⟩
  -- It does so through only one branch, since `v` has no coincident branches.
  have huniq {b : S'} (hb : b ∈ A) {a a' : S} (ha : GermFactorsThrough w b v a)
      (ha' : GermFactorsThrough w b v a') : a = a' :=
    (hi.germFactorsThrough_iff hv hJv).1 ((ha.symm hv₁ hJv hw hJw hb.1).trans ha')
  have : Nonempty S := inferInstance
  choose! φ hφ using hex
  -- So the holomorphic changes of coordinate between the branches are germs of `φ`.
  have hφh (b : S') (hb : b ∈ A) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ b := by
    obtain ⟨ψ, -, hψ, hψg⟩ := (hφ b hb).exists_eventually_germFactorsThrough
    refine hψ.congr_of_eventuallyEq ?_
    filter_upwards [hψg, (mem_codiscrete'.1 hA).1.mem_nhds hb] with y hy hyA
    exact huniq hyA (hφ y hyA) hy
  -- This map extends continuously, hence holomorphically, over the remaining points.
  have hφc : ContinuousOn φ A := fun b hb ↦ (hφh b hb).continuousAt.continuousWithinAt
  obtain ⟨hψc, hψ⟩ := continuous_extendFrom_and_comp_extendFrom_eq hv.continuous.isClosedMap
    hw.continuous hA (fun b _ _ hU ↦ exists_mem_nhds_subset_isConnected_sdiff_singleton
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) b hU)
    (fun b _ ↦ finite_preimage_singleton_of_isPseudoholomorphic hv₁ hJv hi.exists_apply_ne _) hφc
    fun b hb ↦ (hφ b hb).apply_eq.symm
  have hψφ : EqOn (extendFrom A φ) φ A := extendFrom_extends hφc
  refine ⟨_, mdifferentiable_of_continuous_of_mdifferentiableOn_compl (s := Aᶜ) hψc
    (by rwa [compl_compl]) (by
      rw [compl_compl]
      exact fun b hb ↦ (hφh b hb).mdifferentiableWithinAt.congr (fun x hx ↦ hψφ hx) (hψφ hb)), hψ⟩

/-- **Simple closed parametrizations of one image differ by a biholomorphism.** Let `v : S → N` and
`w : S' → N` be somewhere injective pseudoholomorphic maps of class `C²` from compact connected
Hausdorff Riemann surfaces into a Hausdorff almost complex manifold. If the image of `w` is
contained in that of `v`, then `w = v ∘ a` for a biholomorphism `a : S' ≃ S`; in particular the
images are equal. -/
theorem IsSomewhereInjective.exists_biholomorph_comp_eq_of_range_subset [CompactSpace S]
    [ConnectedSpace S] [T2Space S] [T2Space N] {S' : Type*} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) ∞ S'] [CompactSpace S'] [ConnectedSpace S']
    [T2Space S'] {v : S → N} {w : S' → N} (hi : IsSomewhereInjective 𝓘(ℝ, ℂ) I v)
    (hv : ContMDiff 𝓘(ℝ, ℂ) I 2 v) (hJv : IsPseudoholomorphic (ofComplexManifold ℂ S) J v)
    (hiw : IsSomewhereInjective 𝓘(ℝ, ℂ) I w) (hw : ContMDiff 𝓘(ℝ, ℂ) I 2 w)
    (hJw : IsPseudoholomorphic (ofComplexManifold ℂ S') J w) (h : range w ⊆ range v) :
    ∃ a : S' ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S, v ∘ a = w := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 S' := .of_le (n := ∞) (by simp)
  obtain ⟨x, y, hxy⟩ := hiw.exists_apply_ne
  obtain ⟨φ, hφ, rfl⟩ :=
    hi.exists_mdifferentiable_comp_eq_of_range_subset hv hJv hw hJw ⟨x, y, hxy⟩ h
  let π := FiniteHolomorphicMap.ofMDifferentiable hφ ⟨x, y, fun h ↦ hxy (congrArg v h)⟩
  have hπ : ⇑π = φ := FiniteHolomorphicMap.coe_ofMDifferentiable ..
  obtain ⟨a, ha⟩ := IsSomewhereInjective.exists_biholomorph_coe_eq (π := π) (v := v)
    (by rwa [hπ]) (by rw [hπ]; exact hw.of_le one_le_two)
  exact ⟨a, by rw [ha, hπ]⟩

omit [IsManifold 𝓘(ℂ) ∞ S] in
/-- **Uniqueness of the simple curve underlying a closed pseudoholomorphic curve.** Let `S` be a
compact Riemann surface, `π₁ : S → S₁` and `π₂ : S → S₂` finite holomorphic maps onto compact
connected Riemann surfaces, and `v₁ : S₁ → N`, `v₂ : S₂ → N` somewhere injective `C²`
pseudoholomorphic curves with `v₁ ∘ π₁ = v₂ ∘ π₂`. Then there is exactly one biholomorphism
`a : S₁ → S₂` with `a ∘ π₁ = π₂` and `v₂ ∘ a = v₁`. -/
theorem existsUnique_biholomorph_of_isSomewhereInjective [CompactSpace S] [T2Space N]
    {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) ∞ S₁] [ConnectedSpace S₁] [T2Space S₁]
    [TopologicalSpace S₂] [ChartedSpace ℂ S₂] [IsManifold 𝓘(ℂ) ∞ S₂] [ConnectedSpace S₂]
    [T2Space S₂] [IsManifold 𝓘(ℂ) 1 S] (π₁ : FiniteHolomorphicMap S S₁)
    (π₂ : FiniteHolomorphicMap S S₂) {v₁ : S₁ → N} {v₂ : S₂ → N} (hv₁ : ContMDiff 𝓘(ℝ, ℂ) I 2 v₁)
    (hv₂ : ContMDiff 𝓘(ℝ, ℂ) I 2 v₂) (hJv₁ : IsPseudoholomorphic (ofComplexManifold ℂ S₁) J v₁)
    (hJv₂ : IsPseudoholomorphic (ofComplexManifold ℂ S₂) J v₂)
    (hi₁ : IsSomewhereInjective 𝓘(ℝ, ℂ) I v₁) (hi₂ : IsSomewhereInjective 𝓘(ℝ, ℂ) I v₂)
    (h : v₁ ∘ π₁ = v₂ ∘ π₂) :
    ∃! a : S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂, a ∘ π₁ = π₂ ∧ v₂ ∘ a = v₁ := by
  have := π₁.compactSpace_codomain
  have := π₂.compactSpace_codomain
  -- Off a finite set `F`, both covers are unramified.
  set F := π₁ ⁻¹' π₁.branchValues ∪ π₂ ⁻¹' π₂.branchValues
  have hF : F.Finite :=
    (π₁.finite_branchValues.preimage' fun y _ ↦ π₁.finite_fiber y).union
      (π₂.finite_branchValues.preimage' fun y _ ↦ π₂.finite_fiber y)
  have hlm₁ : ∀ z ∉ F, localMultiplicity π₁ z = 1 := fun z hz ↦
    (π₁.notMem_branchValues_iff _).1 (fun h ↦ hz (.inl h)) z rfl
  have hlm₂ : ∀ z ∉ F, localMultiplicity π₂ z = 1 := fun z hz ↦
    (π₂.notMem_branchValues_iff _).1 (fun h ↦ hz (.inr h)) z rfl
  -- There, the fibres of both covers are the classes of coincident branches of `v₁ ∘ π₁`.
  have hfib : ∀ z ∉ F, ∀ z' ∉ F, π₁ z = π₁ z' ↔ π₂ z = π₂ z' := fun z hz z' hz' ↦ by
    rw [eq_comm (a := π₁ z), eq_comm (a := π₂ z),
      ← hi₁.germFactorsThrough_comp_iff hv₁ hJv₁ (.of_forall fun x ↦ π₁.holomorphic x)
        (.of_forall fun x ↦ π₁.holomorphic x) (hlm₁ z hz) (hlm₁ z' hz'), h,
      hi₂.germFactorsThrough_comp_iff hv₂ hJv₂ (.of_forall fun x ↦ π₂.holomorphic x)
        (.of_forall fun x ↦ π₂.holomorphic x) (hlm₂ z hz) (hlm₂ z' hz')]
  -- By the open mapping theorem the fibres coincide everywhere.
  have hfib' : ∀ z z', π₁ z = π₁ z' ↔ π₂ z = π₂ z' := fun z z' ↦
    ⟨π₁.apply_eq_of_apply_eq_of_finite π₂.holomorphic.continuous hF
      (fun x hx x' hx' ↦ (hfib x hx x' hx').1),
     π₂.apply_eq_of_apply_eq_of_finite π₁.holomorphic.continuous hF
      (fun x hx x' hx' ↦ (hfib x hx x' hx').2)⟩
  obtain ⟨a, ha, huniq⟩ := π₁.existsUnique_biholomorph_comp_eq π₂ hfib'
  refine ⟨a, ⟨ha, funext fun y ↦ ?_⟩, fun a' ha' ↦ huniq a' ha'.1⟩
  obtain ⟨x, rfl⟩ := π₁.surjective y
  rw [comp_apply, ← comp_apply (f := a), ha]
  exact (congrFun h x).symm


end TauCeti
