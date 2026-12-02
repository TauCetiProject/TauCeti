/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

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
`(ℙ¹_k; 0, 1, ∞)` is stable.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable (k : Type u) [CommRing k]

/-- The projective line over a commutative ring with no markings, as a pointed prestable family. -/
def projectiveLinePointedPrestableFamily : PointedPrestableFamily (Spec (.of k)) 0 :=
  PointedPrestableFamily.ofSmooth (projectiveLine k ↘ Spec (.of k)) Fin.elim0
    (fun i ↦ i.elim0) fun i ↦ i.elim0

/-- The identity of the projective line over a commutative ring, as a prestable map to `ℙ¹_k` over
`Spec k` with no markings. -/
def projectiveLineIdPrestableMap : PrestableMap (projectiveLine k ↘ Spec (.of k)) 0 where
  curve := projectiveLinePointedPrestableFamily k
  map := 𝟙 (projectiveLine k)
  w := Category.id_comp _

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
stable pointed curve: it contracts no component. The points `∞` and `0` of `ℙ¹_k` are distinct, so
the identity is not constant. -/
example : (projectiveLineIdPrestableMap k).IsStableMap := by
  refine PrestableMap.isStableMap_of_iso_projectiveLine _ (Iso.refl _) (Category.id_comp _) ?_
  intro h
  have h' := h ⟨polynomialChartι k 0 (Classical.arbitrary _), rfl⟩
    ⟨infinitySection k (Classical.arbitrary _), rfl⟩
  have h0 : infinitySection k (Classical.arbitrary _) ∈ (Set.range (polynomialChartι k 0))ᶜ := by
    rw [← range_infinitySection]
    exact ⟨_, rfl⟩
  exact h0 ⟨_, h'⟩

/-- **The constant map from `ℙ¹_k` with no markings is not stable**: its only component is
contracted and has log-canonical degree `-2`. -/
example : ¬ (PrestableMap.const (projectiveLinePointedPrestableFamily k) (infinitySection k)
    (infinitySection_over k)).IsStableMap := by
  rw [PrestableMap.isStableMap_const_iff_of_iso_projectiveLine _ (Iso.refl _)
    (Category.id_comp _)]
  omega

/-- The point `a` of the affine chart `D₊(X₀)` of `ℙ¹_k`, with homogeneous coordinates `[1 : a]`,
as a section over `Spec k`. -/
def affineSection (a : k) : Spec (.of k) ⟶ projectiveLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫ polynomialChartι k 0

/-- The point `a` of the affine chart is a section over `Spec k`. -/
@[reassoc (attr := simp)]
theorem affineSection_over (a : k) :
    affineSection a ≫ (projectiveLine k ↘ Spec (.of k)) = 𝟙 _ := by
  rw [affineSection, Category.assoc, polynomialChartι_over, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c
  simp

/-- The point `a` of the affine chart lies in the other chart `D₊(X₁)` exactly when `a ≠ 0`. -/
theorem affineSection_mem_range_iff (a : k) (x : Spec (.of k)) :
    affineSection a x ∈ Set.range (polynomialChartι k 1) ↔ a ≠ 0 := by
  rw [affineSection, Scheme.Hom.comp_apply,
    show (1 : Fin 2) = (0 : Fin 2).rev from rfl, polynomialChartι_mem_range_iff]
  change Polynomial.X ∉ Ideal.comap (Polynomial.evalRingHom a) x.asIdeal ↔ _
  have : x.asIdeal.IsPrime := PrimeSpectrum.isPrime x
  rw [Ideal.mem_comap, x.asIdeal.eq_bot_of_prime]
  simp

/-- The markings `0, 1, ∞` of `ℙ¹_k`. -/
def zeroOneInfinity : Fin 3 → (Spec (.of k) ⟶ projectiveLine k) :=
  ![affineSection 0, affineSection 1, infinitySection k]

/-- The projective line with the three markings `0, 1, ∞`. -/
def projectiveLineZeroOneInfinity : PointedPrestableFamily (Spec (.of k)) 3 :=
  PointedPrestableFamily.ofSmooth (projectiveLine k ↘ Spec (.of k)) zeroOneInfinity
    (fun i ↦ by fin_cases i <;> simp [zeroOneInfinity]) fun i j hij ↦ by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      obtain rfl : y = x := Subsingleton.elim _ _
      have m0 (z : Spec (.of k)) : affineSection 0 z ∉ Set.range (polynomialChartι k 1) := by
        simp only [affineSection_mem_range_iff, ne_eq, not_not]
      have m1 (z : Spec (.of k)) : affineSection 1 z ∈ Set.range (polynomialChartι k 1) :=
        (affineSection_mem_range_iff 1 z).2 one_ne_zero
      have minf (z : Spec (.of k)) :
          infinitySection k z ∉ Set.range (polynomialChartι k 0) := by
        rw [← Set.mem_compl_iff, ← range_infinitySection]
        exact ⟨z, rfl⟩
      have maff (a : k) (z : Spec (.of k)) :
          affineSection a z ∈ Set.range (polynomialChartι k 0) := by
        rw [affineSection, Scheme.Hom.comp_apply]
        exact ⟨_, rfl⟩
      fin_cases i <;> fin_cases j <;> simp only [zeroOneInfinity] at hy <;>
        first
          | exact absurd rfl hij
          | exact m0 y (hy ▸ m1 y)
          | exact minf y (hy ▸ maff _ y)

/-- **The constant map from `(ℙ¹_k; 0, 1, ∞)` is stable.** -/
example : (PrestableMap.const (projectiveLineZeroOneInfinity (k := k)) (infinitySection k)
    (infinitySection_over k)).IsStableMap :=
  (PrestableMap.isStableMap_const_iff_of_iso_projectiveLine _ (Iso.refl _)
    (Category.id_comp _) _ _).2 le_rfl

end TauCeti.Examples.StableMapsProjectiveLine
