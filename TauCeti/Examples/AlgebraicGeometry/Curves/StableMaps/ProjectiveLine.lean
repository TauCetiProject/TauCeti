/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Curves.Stability
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic

/-!
# The identity of the projective line as a prestable map

Over a commutative ring `k`, the projective line `ℙ¹_k` with no markings is a pointed
prestable family: it is smooth of relative dimension one and proper, and geometrically connected
since it is geometrically integral. The identity `ℙ¹_k → ℙ¹_k` is a prestable map to `ℙ¹_k` over
`Spec k`, and it has trivial automorphism group: an automorphism `σ` of the source with
`id ∘ σ = id` is the identity. The same source with a constant map has automorphism group that of
the source curve (`TauCeti.AlgebraicGeometry.PrestableMap.autConstMulEquiv`).

Over a field, the identity of `ℙ¹_k` with no markings is a stable map although its pointed source
is not a stable curve: it contracts no component. The constant map from the same source is not
stable, since its only component has log-canonical degree `-2`, while the constant map from
`(ℙ¹_k; 0, 1, ∞)` is stable. Over an algebraically closed field, the source `ℙ¹_k` is not even a
semistable curve (`AlgebraicGeometry.Scheme.IsSemistableCurve`), since its genus is zero.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable (k : Type u) [CommRing k]

/-- The projective line over a commutative ring with no markings, as a pointed prestable family.
Its body is exposed so that its total space unfolds to `ℙ¹_k` in importing modules, where a
prestable map out of it is given by a morphism `ℙ¹_k ⟶ ℙ¹_k` such as a coordinate power. -/
@[expose] def projectiveLinePointedPrestableFamily : PointedPrestableFamily (Spec (.of k)) 0 :=
  PointedPrestableFamily.ofSmooth (projectiveLine k ↘ Spec (.of k)) Fin.elim0
    (fun i ↦ i.elim0) fun i ↦ i.elim0

/-- The total space of the projective line with no markings is `ℙ¹_k`. -/
def projectiveLineFamilyTotalIso :
    (projectiveLinePointedPrestableFamily k).total ≅ projectiveLine k :=
  Iso.refl _

/-- The identification of the total space with `ℙ¹_k` lies over `Spec k`. -/
@[reassoc]
theorem projectiveLineFamilyTotalIso_hom_over :
    (projectiveLineFamilyTotalIso k).hom ≫ (projectiveLine k ↘ Spec (.of k)) =
      (projectiveLinePointedPrestableFamily k).toBase :=
  Category.id_comp _

/-- The identity of the projective line over a commutative ring, as a prestable map to `ℙ¹_k` over
`Spec k` with no markings. -/
@[expose] def projectiveLineIdPrestableMap : PrestableMap (projectiveLine k ↘ Spec (.of k)) 0 where
  curve := projectiveLinePointedPrestableFamily k
  map := 𝟙 (projectiveLine k)
  w := Category.id_comp _

/-- The map of `projectiveLineIdPrestableMap` is the identity of `ℙ¹_k`. -/
@[simp]
theorem projectiveLineIdPrestableMap_map :
    (projectiveLineIdPrestableMap k).map = 𝟙 (projectiveLine k) :=
  rfl

/-- The map of `projectiveLineIdPrestableMap` is the identity, hence a monomorphism. -/
instance : Mono (projectiveLineIdPrestableMap k).map :=
  inferInstanceAs (Mono (𝟙 (projectiveLine k)))

/-- **The identity `ℙ¹_k → ℙ¹_k` with no markings has trivial automorphism group.** -/
example : Subsingleton (Aut (projectiveLineIdPrestableMap k)) :=
  PrestableMap.subsingleton_aut_of_mono _

end TauCeti.AlgebraicGeometry

namespace TauCeti.Examples.StableMapsProjectiveLine

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable {k : Type u} [Field k]

/-- **The identity `ℙ¹_k → ℙ¹_k` with no markings is a stable map**, although its source is not a
stable pointed curve: it contracts no component. -/
theorem isStableMap_projectiveLineIdPrestableMap :
    (projectiveLineIdPrestableMap k).IsStableMap := by
  refine PrestableMap.isStableMap_of_iso_projectiveLine_of_not_subsingleton _ (Iso.refl _)
    (Category.id_comp _) ?_
  -- `ℙ¹_k` has two distinct points, so the identity is not constant.
  rw [projectiveLineIdPrestableMap_map, Set.not_subsingleton_iff]
  exact (Set.nontrivial_univ (α := projectiveLine k)).mono fun x _ ↦ ⟨x, rfl⟩

/-- **The constant map from `ℙ¹_k` with no markings is not stable**: its only component is
contracted and has log-canonical degree `-2`. -/
example : ¬ (PrestableMap.const (projectiveLinePointedPrestableFamily k) (infinitySection k)
    (infinitySection_over k)).IsStableMap := by
  rw [PrestableMap.isStableMap_const_iff_of_iso_projectiveLine _ (Iso.refl _)
    (Category.id_comp _)]
  omega

/-- The markings `0, 1, ∞` of `ℙ¹_k`. -/
def zeroOneInfinity : Fin 3 → (Spec (.of k) ⟶ projectiveLine k) :=
  ![polynomialPoint k (RingHom.id k) 0 0, polynomialPoint k (RingHom.id k) 0 1, infinitySection k]

/-- The projective line with the three markings `0, 1, ∞`. -/
def projectiveLineZeroOneInfinity : PointedPrestableFamily (Spec (.of k)) 3 :=
  PointedPrestableFamily.ofSmooth (projectiveLine k ↘ Spec (.of k)) zeroOneInfinity
    (fun i ↦ by fin_cases i <;> simp [zeroOneInfinity, polynomialPoint_over]) fun i j hij ↦ by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      obtain rfl : y = x := Subsingleton.elim _ _
      -- `[1 : a]` lies in the chart `D₊(X₁)` exactly when `a ≠ 0`.
      have m0 (z : Spec (.of k)) : polynomialPoint k (RingHom.id k) 0 0 z ∉
          Set.range (polynomialChartι k 1) := fun h ↦
        (polynomialPoint_mem_range_polynomialChartι_iff_of_ne k _ zero_ne_one 0 z).1 h
          z.asIdeal.zero_mem
      have m1 (z : Spec (.of k)) : polynomialPoint k (RingHom.id k) 0 1 z ∈
          Set.range (polynomialChartι k 1) :=
        (polynomialPoint_mem_range_polynomialChartι_iff_of_ne k _ zero_ne_one 1 z).2
          (z.asIdeal.ne_top_iff_one.1 z.isPrime.ne_top)
      fin_cases i <;> fin_cases j <;> simp only [zeroOneInfinity] at hy <;>
        first
          | exact absurd rfl hij
          | exact m0 y (hy ▸ m1 y)
          | exact infinitySection_notMem_range_polynomialChartι k y
              (hy ▸ polynomialPoint_mem_range_polynomialChartι k _ 0 _ y)

/-- **The constant map from `(ℙ¹_k; 0, 1, ∞)` is stable.** -/
example : (PrestableMap.const (projectiveLineZeroOneInfinity (k := k)) (infinitySection k)
    (infinitySection_over k)).IsStableMap :=
  (PrestableMap.isStableMap_const_iff_of_iso_projectiveLine _ (Iso.refl _)
    (Category.id_comp _) _ _).2 le_rfl

/-- **The projective line is not a semistable curve**, hence not a stable curve: its genus is
zero. -/
theorem not_isSemistableCurve_projectiveLine [IsAlgClosed k] :
    ¬ (projectiveLine k).IsSemistableCurve k := by
  rw [Scheme.isSemistableCurve_iff_of_smoothLocus_eq_top (Scheme.Hom.smoothLocus_eq_top _),
    ← Scheme.genus_def k, genus_eq_zero]
  omega

/-- **The source of the identity `ℙ¹_k → ℙ¹_k` is not a stable curve**, although the identity is
a stable map. -/
example [IsAlgClosed k] : ¬ (projectiveLine k).IsStableCurve k :=
  fun h ↦ not_isSemistableCurve_projectiveLine h.isSemistableCurve

end TauCeti.Examples.StableMapsProjectiveLine
