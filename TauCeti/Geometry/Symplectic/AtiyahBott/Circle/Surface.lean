/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Betti
public import TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Moduli

/-!
# Flat circle connections over a closed oriented surface of genus `g`

Let `M` be a closed connected oriented surface, that is a compact connected Hausdorff smooth
surface without boundary with an orientation, of topological genus
`g = TauCeti.RiemannSurface.genus M`. The flat connections `d + i a` on the trivial circle bundle
over `M` are the closed real `1`-forms `a`, and their gauge orbits form the group
`H¹_dR(M) / 2π H¹(M; ℤ)` (`TauCeti.flatCircleModuliEquiv`), a torus `(ℝ / 2πℤ)^b` of dimension
`b = dim H¹_dR(M)` (`TauCeti.flatCircleModuliTorusEquiv`). On a closed oriented surface
`b = 2g` (`TauCeti.Manifold.Orientation.finrank_deRhamCohomology_one_eq_two_mul_genus`), so the
moduli space of flat `U(1)`-connections over `M` is the torus

`(ℝ / 2πℤ)^(2g)`

(`TauCeti.surfaceFlatCircleHolonomyEquiv`), whose coordinates are the holonomies, the periods `∮ a`
modulo `2π`, around `2g` integral homology classes
(`TauCeti.surfaceFlatCircleHolonomyEquiv_mk_apply`). For the torus `g = 1`
(`TauCeti.RiemannSurface.genus_torus`), and the moduli space is the two-torus of
`TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Torus`. The factor `2π` matters: the lattice
`2π H¹(M; ℤ)` is the set of classes with holonomy one, and a lattice `H¹(M; ℤ)` would identify
connections with different holonomies.

The other two cohomology groups of the deformation complex `Ω⁰ → Ω¹ → Ω²` of a flat connection,
which for the abelian group `U(1)` is the de Rham complex, are lines: `H⁰_dR(M) = ℝ`
(`TauCeti.finrank_deRhamCohomology_zero`) is the Lie algebra of the constant gauge
transformations, which form the stabilizer of every connection
(`TauCeti.circleGaugeAction_apply_eq_self_iff`), so the gauge action is not effective; and
`H²_dR(M) = ℝ` (`TauCeti.finrank_deRhamCohomology_top`), so the full second cohomology does not
vanish. The tangent space `H¹_dR(M)` of the moduli torus carries the reduced Atiyah–Bott form
(`TauCeti.deRhamCohomology.atiyahBottForm`), a symplectic form on this space of dimension `2g`.

The equivalence is one of additive groups; no topology or smooth structure on the moduli space is
constructed here.

## Main definitions

* `TauCeti.surfaceFlatCircleHolonomyEquiv`: the flat circle connections over a closed connected
  oriented surface of genus `g`, modulo gauge, are the torus `(ℝ / 2πℤ)^(2g)`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (the torus of flat `U(1)`-connections over a
  surface of genus `g`).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff Real

namespace TauCeti

variable {M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [PathConnectedSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Flat circle connections over a closed oriented surface of genus `g` form the torus
`(ℝ / 2πℤ)^(2g)`.** On a compact connected Hausdorff smooth surface `M` without boundary with an
orientation, the holonomies around `2g` integral homology classes identify the gauge orbits of flat
connections on the trivial circle bundle with `(ℝ / 2πℤ)^(2g)`, for the topological genus `g` of
`M`. The equivalence is one of additive groups. -/
def surfaceFlatCircleHolonomyEquiv (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin 2))
    (hn : finrank ℝ E = 2) :
    haveI := FiniteCWType.of_isManifold M 𝓘(ℝ, E)
    closedForms 𝓘(ℝ, E) M 1 ⧸ circleLogDerivSubgroup 𝓘(ℝ, E) M ≃+
      (Fin (2 * RiemannSurface.genus M) → AddCircle (2 * π)) :=
  haveI : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, E) 1
  (flatCircleModuliTorusEquiv 𝓘(ℝ, E) M).trans (LinearEquiv.funCongrLeft ℤ (AddCircle (2 * π))
    (finCongr (o.finrank_deRhamCohomology_one_eq_two_mul_genus hn).symm)).toAddEquiv

/-- The torus coordinates of the gauge orbit of `d + i a` over a closed oriented surface are the
periods of `a` modulo `2π` on `2g` integral homology classes: the integral homology classes
`TauCeti.deRhamCohomology.integralHomologyClass` of the moduli torus
`TauCeti.flatCircleModuliTorusEquiv`, indexed through `dim H¹_dR(M) = 2g`. -/
@[simp]
theorem surfaceFlatCircleHolonomyEquiv_mk_apply
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)) (hn : finrank ℝ E = 2)
    (a : closedForms 𝓘(ℝ, E) M 1) :
    haveI := FiniteCWType.of_isManifold M 𝓘(ℝ, E)
    haveI : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
      addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, E) 1
    ∀ i : Fin (2 * RiemannSurface.genus M),
      surfaceFlatCircleHolonomyEquiv o hn (QuotientAddGroup.mk a) i =
      ((homologyPeriodHom (a.val : RoughForm 𝓘(ℝ, E) M ℝ 1)
        (deRhamCohomology.integralHomologyClass 𝓘(ℝ, E) M
          (finCongr (o.finrank_deRhamCohomology_one_eq_two_mul_genus hn).symm i)) : ℝ) :
        AddCircle (2 * π)) := by
  intro i
  have : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, E) 1
  simp only [surfaceFlatCircleHolonomyEquiv, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
  -- The reindexing evaluates by precomposition with `finCongr` (`LinearEquiv.funCongrLeft_apply`,
  -- which is `rfl`). It cannot be rewritten here: the finite generation instance inside the
  -- definition is stated for the homology functor, which is `H₁(M; ℤ)` only up to unfolding.
  exact flatCircleModuliTorusEquiv_mk a _

end TauCeti
