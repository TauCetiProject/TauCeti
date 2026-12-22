/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation
public import TauCeti.Geometry.Toric.WeightedCircle.Hamiltonian

/-!
# The slice presentation of a weighted circle reduced space

Let `a` and `b` be positive integers. The circle acts on `ℂ²` by the weighted rotations
`u • (z₁, z₂) = (u ^ a z₁, u ^ b z₂)`, a Hamiltonian action on the weighted plane
`TauCeti.Toric.WeightedPlane a b` with moment map `μ(z) = -((a |z₁|² + b |z₂|²) / 2) ψ₀`
(`TauCeti.Toric.WeightedPlane.isEquivariantMomentMap_momentMap`). For `ε > 0` the level
`Z = μ⁻¹(-ε ψ₀)` is the ellipsoid `a |z₁|² + b |z₂|² = 2 ε`, a regular level on which the circle
acts with finite stabilizers: of order `gcd(a, b)` off the two coordinate axes, `a` on the axis
`z₂ = 0` and `b` on the axis `z₁ = 0`. The reduced space `Z / S¹`, the weighted projective line
`ℙ(a, b)` for coprime weights, is therefore an orbifold, and for weights with a common factor its
isotropy is ineffective: for the weights `(2, 2)` every point of `Z` has stabilizer `ℤ / 2`, and
the element `-1` acts trivially on all of `Z`.

This file presents that orbifold by the étale groupoid of a family of slices, with its reduced
symplectic form, as the general theory of locally free levels provides
(`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation`), and computes the
isotropy groups of the presentation.

* **The presentation.** Countably many slices `s : Σ z : S, U z → Z`, modelled on any space of
  dimension `dim Z - 1 = 2`, sweep out the level: the slice map `(u, x) ↦ u • s x` is a local
  diffeomorphism `S¹ × (Σ z : S, U z) → Z` and every point of `Z` is some `u • s x`. The pullback
  of the action groupoid `S¹ ⋉ Z` along `s`, whose arrows from `x` to `y` are the `u` with
  `u • s x = s y`, is a proper étale Lie groupoid, and the level form pulled back to the slices is
  a symplectic form on `Σ z : S, U z` which is invariant under its arrows
  (`TauCeti.Toric.WeightedPlane.exists_isLocalDiffeomorph_smul_sigma_isSymplectic_mpullback`).
* **Isotropy.** For any map `s` into the level, the automorphism group of an object `x` of the
  pullback of `S¹ ⋉ Z` along `s` has as many elements as the stabilizer of the point `s x` of the
  ellipsoid (`TauCeti.Toric.WeightedPlane.natCard_aut_inducedCategory`). So it has `gcd(a, b)`
  elements over a point off the axes
  (`TauCeti.Toric.WeightedPlane.natCard_aut_inducedCategory_of_ne_zero`), which is one for
  coprime weights, `a` elements over a point of the axis `z₂ = 0`
  (`TauCeti.Toric.WeightedPlane.natCard_aut_inducedCategory_of_snd_eq_zero`) and `b` elements
  over a point of the axis `z₁ = 0`
  (`TauCeti.Toric.WeightedPlane.natCard_aut_inducedCategory_of_fst_eq_zero`). For equal weights
  `a = b` every object has exactly `a` automorphisms
  (`TauCeti.Toric.WeightedPlane.natCard_aut_inducedCategory_of_eq`). For the weights `(2, 2)`
  every object of the presentation has two automorphisms, although `-1` acts trivially on the
  whole level `Z`: the presentation keeps the elements acting trivially on the slices, which an
  effective quotient would discard.

The coadjoint stabilizer `G_c` of the value `c = -ε ψ₀` is the whole circle, since the coadjoint
action of a commutative group is trivial; as in
`TauCeti.Toric.WeightedPlane.exists_slice_isSymplectic_mpullback`, its Lie group structure is
supplied as an embedded Lie subgroup structure `d` of the circle.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.5 (reduction at values with finite stabilizers, and the weighted
  circle actions on `ℂ²`).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (weighted projective spaces as
  symplectic quotients).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
-/

public section

noncomputable section

open CategoryTheory Module TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.Toric.WeightedPlane

attribute [local instance] finrank_real_complex_fact' LieGroup.minSmoothness_of_isRCLikeNormedField

variable {a b : ℕ} {ε : ℝ}

/-! ### The slice presentation -/

/-- **The weighted reduced space has a proper étale slice presentation with a symplectic form.**
For positive weights and `ε > 0`, give the coadjoint stabilizer `G_c` of `c = -ε ψ₀` the Lie group
structure `d`. For any model space `F'` with `dim F' + dim G_c = dim μ⁻¹(c)` there are a countable
set `S` of points of the level, open sets `U z ⊆ F'` for `z ∈ S` and a map `s` from
`Σ z : S, U z` to the level such that:

* the slice map `(u, x) ↦ u • s x` is a smooth local diffeomorphism
  `G_c × (Σ z : S, U z) → μ⁻¹(c)`, and every point of the level is `u • s x` for some `u ∈ G_c`
  and `x`;
* the level form pulled back to the slices is a symplectic form on `Σ z : S, U z`;
* for the charts of its total arrows pulled back along the source, the pullback of the action
  groupoid `G_c ⋉ μ⁻¹(c)` along `s` is a proper étale Lie groupoid, and the level form pulled back
  to the slices is an invariant form of it. -/
theorem exists_isLocalDiffeomorph_smul_sigma_isSymplectic_mpullback (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) {n : ℕ}
    (hn : finrank ℝ (WeightedPlane a b) - finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Lie.EmbeddedLieSubgroupData (𝓡 1)
      ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra)) F)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (hF' : finrank ℝ F' + finrank ℝ F = n) :
    letI := d.chartedSpace
    letI := (isEquivariantMomentMap_momentMap a b).levelSubMulActionChartedSpace _
      (differential_surjective_of_apply_eq ha hb hε) hn
    haveI := d.finiteDimensional
    haveI := d.lieGroup
    haveI := (isEquivariantMomentMap_momentMap a b).isManifold_levelSubMulAction
      (differential_surjective_of_apply_eq ha hb hε) hn
    haveI := (isEquivariantMomentMap_momentMap a b).contMDiffSMul_levelSubMulAction
      d.contMDiff_subtypeVal
      ((isEquivariantMomentMap_momentMap a b).isSmoothEmbedding_coe_levelSubMulAction
        (differential_surjective_of_apply_eq ha hb hε) hn)
    haveI := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
      (G := (Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra))
    ∃ (S : Set ((isEquivariantMomentMap_momentMap a b).levelSubMulAction
        ((-ε) • imCircleLieAlgebra))) (_ : S.Countable) (U : S → Opens F')
      (s : (Σ z : S, U z) →
        (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra))
      (hs : IsLocalDiffeomorph (𝓘(ℝ, F).prod 𝓘(ℝ, F')) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun p : (Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
          ((-ε) • imCircleLieAlgebra) × (Σ z : S, U z) ↦ p.1 • s p.2)),
      (∀ y, ∃ (u : (Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
          ((-ε) • imCircleLieAlgebra)) (x : Σ z : S, U z), u • s x = y) ∧
      SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (fun x ↦ (s x : WeightedPlane a b))
        (((isEquivariantMomentMap_momentMap a b).isSmoothEmbedding_coe_levelSubMulAction
          (differential_surjective_of_apply_eq ha hb hε) hn).contMDiff.comp
          (contMDiff_of_contMDiff_smul_slice hs.contMDiff))
        (symplecticForm a b).constSmooth) ∧
      letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs.isLocalHomeomorph).chartedSpaceComap (H := F')
      letI : IsManifold 𝓘(ℝ, F') ∞ (Quiver.Total (InducedCategory
          (ActionCategory ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
            ((-ε) • imCircleLieAlgebra))
            ((isEquivariantMomentMap_momentMap a b).levelSubMulAction
              ((-ε) • imCircleLieAlgebra)))
          fun x : Σ z : S, U z ↦ ActionCategory.objEquiv _ _ (s x))) :=
        (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs.isLocalHomeomorph).isManifold_chartedSpaceComap
      IsProperEtaleGroupoid 𝓘(ℝ, F') 𝓘(ℝ, F') (InducedCategory
          (ActionCategory ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
            ((-ε) • imCircleLieAlgebra))
            ((isEquivariantMomentMap_momentMap a b).levelSubMulAction
              ((-ε) • imCircleLieAlgebra)))
          fun x : Σ z : S, U z ↦ ActionCategory.objEquiv _ _ (s x)) ∧
        SmoothForm.mpullback (fun x ↦ (s x : WeightedPlane a b))
            (((isEquivariantMomentMap_momentMap a b).isSmoothEmbedding_coe_levelSubMulAction
              (differential_surjective_of_apply_eq ha hb hε) hn).contMDiff.comp
              (contMDiff_of_contMDiff_smul_slice hs.contMDiff))
            (symplecticForm a b).constSmooth ∈
          TauCeti.Quiver.invariantForms 𝓘(ℝ, F') 𝓘(ℝ, F')
            ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
              hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
            (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs) ℝ 2 := by
  have h := isEquivariantMomentMap_momentMap a b
  have hreg := differential_surjective_of_apply_eq ha hb hε
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace _ hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
  have := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
    (G := (Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra))
  -- The circle acts properly on the plane, so `G_c` acts properly on the level.
  have := h.properSMul_levelSubMulAction (c := (-ε) • imCircleLieAlgebra)
  -- Every point of a positive level is nonzero, so it has a finite, hence discrete, stabilizer.
  obtain ⟨S, hS, U, s, hs, hcover⟩ :=
    h.exists_isLocalDiffeomorph_smul_sigma_of_discreteTopology_stabilizer hreg hn d
      (fun z ↦ discreteTopology_stabilizer ha hb (ne_zero_of_mem_levelSubMulAction hε z)) hF'
  -- A countable disjoint union of open subsets of `F'` is second countable.
  have := hS.to_subtype
  have hG : ∀ u : Circle, SmoothForm.mpullback (fun x : WeightedPlane a b ↦ u • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) u) (symplecticForm a b).constSmooth =
        (symplecticForm a b).constSmooth :=
    fun u ↦ (symplecticForm a b).mpullback_smul_constSmooth (𝓡 1) (symplecticForm_smul u)
  exact ⟨S, hS, U, s, hs, hcover,
    h.isSymplectic_mpullback_of_isLocalDiffeomorph_smul hreg hn d
      (SymplecticForm.isSymplectic_constSmooth _) hs,
    InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul hs,
    h.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hreg hn d hG hs⟩

/-! ### Isotropy groups of the presentation -/

/-- **The isotropy groups of the presentation are the stabilizers on the ellipsoid.** For any map
`s` into the level of `-ε ψ₀`, the automorphism group of an object `x` of the pullback of the action
groupoid `G_c ⋉ μ⁻¹(-ε ψ₀)` along `s` has as many elements as the stabilizer in the circle of the
point of the ellipsoid `a |z₁|² + b |z₂|² = 2 ε` corresponding to `s x`. -/
theorem natCard_aut_inducedCategory {X : Type*}
    (s : X → (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra))
    (x : X) :
    Nat.card (Aut (C := InducedCategory (ActionCategory
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra))
        ((isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)))
      fun x ↦ ActionCategory.objEquiv _ _ (s x)) x) =
      Nat.card (MulAction.stabilizer Circle (levelHomeomorph a b ε (s x))) := by
  rw [← Nat.card_congr (ActionCategory.stabilizerMulEquivAutInducedCategory _ s x).toEquiv,
    natCard_stabilizer_levelSubMulAction]

/-- **Off the axes the isotropy has order `gcd(a, b)`.** For an object `x` of the pullback of
`G_c ⋉ μ⁻¹(-ε ψ₀)` along a map `s` into the level, if both coordinates of `s x` are nonzero, the
automorphism group of `x` has `gcd(a, b)` elements; it is trivial for coprime weights. -/
theorem natCard_aut_inducedCategory_of_ne_zero (hab : a.gcd b ≠ 0) {X : Type*}
    (s : X → (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra))
    {x : X} (h₁ : (equivProd a b (s x)).1 ≠ 0) (h₂ : (equivProd a b (s x)).2 ≠ 0) :
    Nat.card (Aut (C := InducedCategory (ActionCategory
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra))
        ((isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)))
      fun x ↦ ActionCategory.objEquiv _ _ (s x)) x) = a.gcd b := by
  rw [natCard_aut_inducedCategory]
  exact natCard_stabilizer_weightedEllipsoid_of_ne_zero hab (by rwa [coe_levelHomeomorph_apply])
    (by rwa [coe_levelHomeomorph_apply])

/-- **On the axis `z₂ = 0` the isotropy has order `a`.** For an object `x` of the pullback of
`G_c ⋉ μ⁻¹(-ε ψ₀)` along a map `s` into the level, if the first coordinate of `s x` is nonzero and
the second vanishes, the automorphism group of `x` has `a` elements. -/
theorem natCard_aut_inducedCategory_of_snd_eq_zero (ha : 0 < a) {X : Type*}
    (s : X → (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra))
    {x : X} (h₁ : (equivProd a b (s x)).1 ≠ 0) (h₂ : (equivProd a b (s x)).2 = 0) :
    Nat.card (Aut (C := InducedCategory (ActionCategory
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra))
        ((isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)))
      fun x ↦ ActionCategory.objEquiv _ _ (s x)) x) = a := by
  rw [natCard_aut_inducedCategory]
  exact natCard_stabilizer_weightedEllipsoid_of_snd_eq_zero ha
    (by rwa [coe_levelHomeomorph_apply]) (by rwa [coe_levelHomeomorph_apply])

/-- **On the axis `z₁ = 0` the isotropy has order `b`.** For an object `x` of the pullback of
`G_c ⋉ μ⁻¹(-ε ψ₀)` along a map `s` into the level, if the first coordinate of `s x` vanishes and
the second is nonzero, the automorphism group of `x` has `b` elements. -/
theorem natCard_aut_inducedCategory_of_fst_eq_zero (hb : 0 < b) {X : Type*}
    (s : X → (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra))
    {x : X} (h₁ : (equivProd a b (s x)).1 = 0) (h₂ : (equivProd a b (s x)).2 ≠ 0) :
    Nat.card (Aut (C := InducedCategory (ActionCategory
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra))
        ((isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)))
      fun x ↦ ActionCategory.objEquiv _ _ (s x)) x) = b := by
  rw [natCard_aut_inducedCategory]
  exact natCard_stabilizer_weightedEllipsoid_of_fst_eq_zero hb
    (by rwa [coe_levelHomeomorph_apply]) (by rwa [coe_levelHomeomorph_apply])

/-- **Equal weights give ineffective isotropy at every object.** For equal weights `a = b` and
`ε > 0`, every object of the pullback of `G_c ⋉ μ⁻¹(-ε ψ₀)` along a map `s` into the level has
exactly `a` automorphisms. For the weights `(2, 2)` every object has two automorphisms. -/
theorem natCard_aut_inducedCategory_of_eq (hab : a = b) (hε : 0 < ε) {X : Type*}
    (s : X → (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra))
    (x : X) :
    Nat.card (Aut (C := InducedCategory (ActionCategory
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra))
        ((isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)))
      fun x ↦ ActionCategory.objEquiv _ _ (s x)) x) = a := by
  rw [← Nat.card_congr (ActionCategory.stabilizerMulEquivAutInducedCategory _ s x).toEquiv]
  exact natCard_stabilizer_levelSubMulAction_of_eq hab hε (s x)

end TauCeti.Toric.WeightedPlane
