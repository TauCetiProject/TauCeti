/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Isogeny
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Measure.FiniteIndex

/-!
# Lattice-normalized measures under an isogeny of tori

Let `f : G → G'` be a continuous homomorphism of compact connected commutative Lie groups, for
instance tori, whose differential `df : 𝔤 → 𝔤'` at the identity is bijective: an *isogeny*, with
finite kernel. On the duals `𝔤*` and `𝔤'*` measure volumes by the Lebesgue measures for which the
weight lattices, dual to the period lattices `Λ_ℤ = (2π)⁻¹ ker(exp)`, have covolume one
(`TauCeti.Toric.IsIntegralLattice.dualMeasure` for `TauCeti.isIntegralLattice_periodLatticeMap`).
The transpose `y ↦ y ∘ df` of the differential carries the second measure to the first divided by
the order of the kernel:

`(y ↦ y ∘ df)_* vol_{𝔤'*} = |ker f|⁻¹ vol_{𝔤*}`

(`ContinuousMonoidHom.map_comp_dualMeasure_periodLatticeMap`).

Indeed `df` maps `Λ_ℤ(G)` injectively onto a sublattice of `Λ_ℤ(G')` of index `|ker f|`
(`ContinuousMonoidHom.index_range_periodLatticeHom`), so this is the general comparison of
lattice-normalized measures along a finite-index map of lattices
(`TauCeti.Toric.IsIntegralLattice.map_comp_dualMeasure_eq_inv_index_smul`).

For example, the squaring map of the circle has kernel `{±1}`, and its differential is
multiplication by `2`: the transpose doubles every covector, and carries the Lebesgue measure
normalized by `ℤ ⊆ ℝ` to half of itself. When a torus `G` acts on a symplectic manifold through `f`,
with finite ineffective kernel `ker f`, its moment map is that of `G'` composed with this transpose,
so this factor `|ker f|⁻¹` is how the finite generic stabilizer enters the Duistermaat–Heckman
density.

## Main results

* `ContinuousMonoidHom.map_comp_dualMeasure_periodLatticeMap`: the transpose of the differential
  carries the lattice-normalized measure of `𝔤'*` to `|ker f|⁻¹` times that of `𝔤*`.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ContDiff Manifold

namespace ContinuousMonoidHom

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E'] [LieGroup I' ∞ G']
  [T2Space G] [BoundarylessManifold I G] [T2Space G'] [BoundarylessManifold I' G']

variable [IsMulCommutative G] [IsMulCommutative G'] [PreconnectedSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G'] [CompactSpace G']
  [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
  [MeasurableSpace (StrongDual ℝ E')] [BorelSpace (StrongDual ℝ E')]

/-- **Lattice-normalized measures under an isogeny.** Let `f : G → G'` be a continuous homomorphism
of compact commutative Lie groups, with `G` connected, whose differential `df` at the identity is
bijective. Then the transpose `y ↦ y ∘ df` carries the Lebesgue measure on `𝔤'*` normalized by the
weight lattice of `G'` to `|ker f|⁻¹` times the Lebesgue measure on `𝔤*` normalized by the weight
lattice of `G`. -/
theorem map_comp_dualMeasure_periodLatticeMap (f : G →ₜ* G')
    (hf : Function.Bijective ((f : G →* G').groupLieAlgebraMap I I')) :
    (isIntegralLattice_periodLatticeMap I' G').dualMeasure.map
        (fun y : StrongDual ℝ E' ↦
          (y.comp ((f : G →* G').groupLieAlgebraMap I I') : StrongDual ℝ E)) =
      (Nat.card f.ker : ENNReal)⁻¹ • (isIntegralLattice_periodLatticeMap I G).dualMeasure := by
  have hlie := (bijective_lieMap_iff_bijective_groupLieAlgebraMap f).2 hf
  let g : E ≃L[ℝ] E' :=
    (LinearEquiv.ofBijective ((f : G →* G').groupLieAlgebraMap I I').toLinearMap
      hf).toContinuousLinearEquiv
  have hg : (g : E →L[ℝ] E') = ((f : G →* G').groupLieAlgebraMap I I' : E →L[ℝ] E') :=
    ContinuousLinearMap.ext fun x ↦ LinearEquiv.ofBijective_apply (hf := hf) _ x
  rw [← hg, ← index_range_periodLatticeHom f hlie]
  exact (isIntegralLattice_periodLatticeMap I G).map_comp_dualMeasure_eq_inv_index_smul
    (isIntegralLattice_periodLatticeMap I' G') _ g
    fun X ↦ (periodLatticeMap_periodLatticeHom f X).symm

end ContinuousMonoidHom
