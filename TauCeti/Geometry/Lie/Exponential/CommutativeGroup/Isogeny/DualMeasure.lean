/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Isogeny
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Measure.FiniteIndex
import TauCeti.Geometry.Lie.Functor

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
(`ContinuousMonoidHom.relIndex_map_lieMap_periodLattice`), so this is the general comparison of
lattice-normalized measures along a finite-index map of lattices
(`TauCeti.Toric.IsIntegralLattice.map_comp_dualMeasure_of_injective`).

For example, the squaring map of the circle has kernel `{±1}`, and its differential is
multiplication by `2`: the transpose doubles every covector, and carries the Lebesgue measure
normalized by `ℤ ⊆ ℝ` to half of itself. When a torus `G` acts on a symplectic manifold through `f`,
with finite ineffective kernel `ker f`, its moment map is that of `G'` composed with this transpose,
so this factor `|ker f|⁻¹` is how the finite generic stabilizer enters the Duistermaat–Heckman
density.

## Main results

All in the namespace `ContinuousMonoidHom`.

* `bijective_lieMap_iff_bijective_groupLieAlgebraMap`: the Lie map of `f` is bijective exactly
  when its differential at the identity is.
* `surjective_of_surjective_lieMap`: a homomorphism onto a connected commutative Lie group with
  surjective Lie map is surjective.
* `index_range_periodLatticeHom`: the period lattice of `G` maps onto a sublattice of index
  `|ker f|` of the period lattice of `G'`.
* `map_comp_dualMeasure_periodLatticeMap`: the transpose of the differential carries the
  lattice-normalized measure of `𝔤'*` to `|ker f|⁻¹` times that of `𝔤*`.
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

/-- The Lie map of `f` is its differential at the identity, read through the identifications of
left-invariant derivations with tangent vectors at the identity used by
`TauCeti.periodLatticeMap`. -/
private theorem leftInvariantDerivationEquivGroupLieAlgebra_lieMap (f : G →ₜ* G')
    (X : LeftInvariantDerivation I G) :
    leftInvariantDerivationEquivGroupLieAlgebra (I := I') (G := G')
        BoundarylessManifold.isInteriorPoint (lieMap (I := I) (I' := I') f X) =
      (f : G →* G').groupLieAlgebraMap I I'
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint X) := by
  have h := leftInvariantDerivationLieEquivGroupLieAlgebra_symm_groupLieAlgebraMap
    (f.toContMDiffMonoidMorphism I I') X
  have hf : (f.toContMDiffMonoidMorphism I I').toMonoidHom = (f : G →* G') :=
    MonoidHom.ext fun x ↦ by simp
  rw [hf, LieEquiv.symm_apply_eq, leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply] at h
  rw [lieMap_def]
  exact h.symm

/-- **The Lie map is bijective exactly when the differential is.** The Lie map of a continuous
homomorphism of Lie groups without boundary is bijective exactly when its differential at the
identity is. -/
theorem bijective_lieMap_iff_bijective_groupLieAlgebraMap (f : G →ₜ* G') :
    Function.Bijective (lieMap (I := I) (I' := I') f) ↔
      Function.Bijective ((f : G →* G').groupLieAlgebraMap I I') := by
  set ε := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  set ε' := leftInvariantDerivationEquivGroupLieAlgebra (I := I') (G := G')
    BoundarylessManifold.isInteriorPoint
  have hconj : ⇑((f : G →* G').groupLieAlgebraMap I I') =
      ε' ∘ lieMap (I := I) (I' := I') f ∘ ε.symm := by
    ext ξ
    simp only [Function.comp_apply, leftInvariantDerivationEquivGroupLieAlgebra_lieMap,
      ε', ε, LinearEquiv.apply_symm_apply]
  rw [hconj, ε'.bijective.of_comp_iff', ε.symm.bijective.of_comp_iff]

/-- **Surjectivity from the Lie map.** A continuous homomorphism onto a connected commutative Lie
group whose Lie map is surjective is surjective: every element of the target is an exponential
`exp Y`, and `Y = df X` gives `f (exp X) = exp Y`. -/
theorem surjective_of_surjective_lieMap [IsMulCommutative G'] [PreconnectedSpace G']
    (f : G →ₜ* G') (hf : Function.Surjective (lieMap (I := I) (I' := I') f)) :
    Function.Surjective f := fun q ↦ by
  obtain ⟨Y, rfl⟩ := lieExp_surjective_of_preconnectedSpace (I := I') (G := G') q
  obtain ⟨X, rfl⟩ := hf Y
  exact ⟨lieExp X, map_lieExp f X⟩

variable [IsMulCommutative G] [IsMulCommutative G'] [PreconnectedSpace G]

/-- **The index of the period lattice under an isogeny**, as the index of the range of the induced
map of period lattices (`ContinuousMonoidHom.periodLatticeHom`): for a continuous homomorphism of
commutative Lie groups with connected source and bijective Lie map, the period lattice of `G` maps
onto a sublattice of index `|ker f|` of the period lattice of `G'`. -/
theorem index_range_periodLatticeHom (f : G →ₜ* G')
    (hf : Function.Bijective (lieMap (I := I) (I' := I') f)) :
    (periodLatticeHom (I := I) (I' := I') f).range.index = Nat.card f.ker := by
  rw [← relIndex_map_lieMap_periodLattice f hf, AddSubgroup.relIndex]
  congr 1
  ext Y
  simp only [AddMonoidHom.mem_range, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map,
    LinearMap.toAddMonoidHom_coe, LieHom.coe_toLinearMap]
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨X, X.property, (coe_periodLatticeHom_apply f X).symm⟩
  · rintro ⟨X, hX, hXY⟩
    exact ⟨⟨X, hX⟩, Subtype.ext ((coe_periodLatticeHom_apply f ⟨X, hX⟩).trans hXY)⟩

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G'] [CompactSpace G']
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
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [← hg, ← index_range_periodLatticeHom f hlie]
  exact (isIntegralLattice_periodLatticeMap I G).map_comp_dualMeasure_of_injective
    (isIntegralLattice_periodLatticeMap I' G') _
    (fun X Y hXY ↦ Subtype.ext (hlie.1 (by
      simpa only [coe_periodLatticeHom_apply] using congrArg Subtype.val hXY))) g
    fun X ↦ (periodLatticeMap_periodLatticeHom f X).symm

end ContinuousMonoidHom
