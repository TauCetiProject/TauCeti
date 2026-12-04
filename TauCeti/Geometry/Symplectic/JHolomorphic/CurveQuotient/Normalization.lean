/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Sphere
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Pseudoholomorphic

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
(`TauCeti.exists_isSomewhereInjective_comp_finiteHolomorphicMap`), whatever the genus of `S`. For
spheres this is `TauCeti.exists_finiteHolomorphicMap_eq_comp_and_isSimpleSphere`.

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

namespace TauCeti.CoincidentBranchQuotient

open SmoothAlmostComplexStructure RiemannSurface

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N}
  {S : Type w} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] {u : S → N}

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
