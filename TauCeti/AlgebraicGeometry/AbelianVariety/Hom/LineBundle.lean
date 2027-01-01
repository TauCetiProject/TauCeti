/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Quadratic
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.ProjectionFormula
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Pullback of line bundles along homomorphisms of abelian varieties

Let `A` and `B` be abelian varieties over a field `K`, and let `f : A ⟶ B` be a homomorphism.

* If `c` is a symmetric line-bundle class on `B`, that is `[-1]^* c = c`, then `f ↦ f^* c` is a
  quadratic map from the group of homomorphisms `A ⟶ B` to the Picard group of `A`, by the theorem
  of the cube.
* The projection formula: `(∏ⱼ f^* aⱼ)_A = deg f · (∏ⱼ aⱼ)_B` for the intersection numbers of `d`
  line-bundle classes `aⱼ` on `B`, if `A` and `B` have dimension at most `d`. If `f` is not an
  isogeny, its degree is zero by convention, and the left side vanishes as well.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.pullbackQuadraticMap`: the quadratic map `f ↦ f^* c`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.eulerIntersectionNumber_pullback_toSchemeHom`: the
  projection formula for homomorphisms of abelian varieties.

## References

* D. Mumford, *Abelian Varieties*, §6 and §19.
* J. S. Milne, *Abelian Varieties* (2008), §5 and the proof of Proposition 10.13.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass
open scoped Hom

universe u

variable {K : Type u} [Field K]

/-- **Pullback of a symmetric class along homomorphisms is quadratic.** For a symmetric
line-bundle class `c` on an abelian variety `B`, that is `[-1]^* c = c`, the map `f ↦ f^* c` as a
quadratic map from the group of homomorphisms `A ⟶ B` to the Picard group of `A`. -/
noncomputable def pullbackQuadraticMap (A : AbelianVariety K) {B : AbelianVariety K}
    {c : LineBundleClass B.toScheme} (hc : pullback ι[B.toOver].left c = c) :
    QuadraticMap ℤ (Additive (A ⟶ B)) (Additive (LineBundleClass A.toScheme)) :=
  (LineBundleClass.normalizedPullbackQuadraticMap (cubeClass_eq_one c) hc A.toOver).comp
    (MonoidHom.mk' Hom.toOverHom Hom.toOverHom_mul).toAdditive.toIntLinearMap

/-- The quadratic map of a symmetric class `c` sends a homomorphism `f` to `f^* c`. -/
@[simp]
theorem pullbackQuadraticMap_apply (A : AbelianVariety K) {B : AbelianVariety K}
    {c : LineBundleClass B.toScheme} (hc : pullback ι[B.toOver].left c = c)
    (f : Additive (A ⟶ B)) :
    pullbackQuadraticMap A hc f = .ofMul (pullback (Hom.toSchemeHom f.toMul) c) := by
  have hunit : pullback (1 : A.toOver ⟶ B.toOver).left c = 1 :=
    pullback_one_point (pullback_one_left_eq_one c)
  simp [pullbackQuadraticMap, hunit, Hom.toSchemeHom]

/-- The polar form of the quadratic map of a symmetric class `c` is the pairing of `c`. -/
@[simp]
theorem polar_pullbackQuadraticMap (A : AbelianVariety K) {B : AbelianVariety K}
    {c : LineBundleClass B.toScheme} (hc : pullback ι[B.toOver].left c = c)
    (f g : Additive (A ⟶ B)) :
    QuadraticMap.polar (pullbackQuadraticMap A hc) f g =
      .ofMul (pairing (G := B.toOver) c (Hom.toOverHom f.toMul) (Hom.toOverHom g.toMul)) := by
  rw [← polar_normalizedPullback]
  simp [QuadraticMap.polar, pullbackQuadraticMap, ← ofMul_mul]

/-- **The projection formula for homomorphisms of abelian varieties.** Let `f : A ⟶ B` be a
homomorphism of abelian varieties of dimension at most `d = |J|`. Then for all line-bundle classes
`aⱼ` on `B`, `(∏ⱼ f^* aⱼ)_A = deg f · (∏ⱼ aⱼ)_B`. If `f` is not an isogeny, both sides vanish. -/
theorem eulerIntersectionNumber_pullback_toSchemeHom {A B : AbelianVariety K} (f : A ⟶ B)
    {J : Type*} [Fintype J] (hA : A.dim ≤ Fintype.card J) (hB : B.dim ≤ Fintype.card J)
    (a : J → LineBundleClass B.toScheme) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    eulerIntersectionNumber K (fun j ↦ pullback (Hom.toSchemeHom f) (a j)) =
      deg f * eulerIntersectionNumber K a := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : IsProper (B.toScheme ↘ Spec (.of K)) := B.isProper
  have : (Hom.toSchemeHom f).IsOver (Spec (.of K)) := ⟨(Hom.toOverHom f).w⟩
  dsimp only
  by_cases hs : Surjective (Hom.toSchemeHom f)
  · rw [eulerIntersectionNumber_pullback_eq_finrank_mul_of_isDominant K _ hA]
    by_cases hf : IsIsogeny f
    · rw [deg_eq_finrank_fieldRange_functionFieldMap hf]
    · -- `B` has smaller dimension than `A`, so the intersection number on `B` vanishes.
      have hlt : B.dim < A.dim := (dim_le_of_surjective f).lt_of_ne fun h ↦
        hf (isIsogeny_of_surjective_of_dim_eq f h.symm)
      rw [eulerIntersectionNumber_eq_zero_of_lt K (hlt.trans_le hA), mul_zero, mul_zero]
  · -- The image of `f` is a proper closed subset of `B`, so its dimension is less than `d`.
    have hcl := (Hom.toSchemeHom f).isClosedMap.isClosed_range
    have hne : Set.range (Hom.toSchemeHom f) ≠ Set.univ := fun h ↦ hs ⟨Set.range_eq_univ.1 h⟩
    have hB' := topologicalKrullDim_ne_top_of_locallyOfFiniteType B.toOver.hom
    rw [(deg_eq_zero_iff f).2 fun hf ↦ hs hf.surjective, Nat.cast_zero, zero_mul,
      eulerIntersectionNumber_pullback_eq_zero_of_lt K _ ((hcl.topologicalKrullDim_lt hne
        (ne_top_of_le_ne_top hB' (topologicalKrullDim_subspace_le _ _))).trans_le hB)]

end TauCeti.AlgebraicGeometry.AbelianVariety
