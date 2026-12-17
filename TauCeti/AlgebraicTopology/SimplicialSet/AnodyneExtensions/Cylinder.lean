/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# Lifting homotopies along left and right fibrations

The ends `Z ⊗ {0}` and `Z ⊗ {1}` of the cylinder `Z ⊗ Δ[1]` are anodyne extensions
(`SSet.anodyneExtensions_ι₀`, `SSet.anodyneExtensions_ι₁`): they are the images of
`Z ⊗ Λ[1, 0]` and `Z ⊗ Λ[1, 1]`, and the product of `Z` with a horn inclusion is anodyne. So a
homotopy into the base of a Kan fibration lifts, starting from a lift of either of its ends.
More precisely, the start is left anodyne (`SSet.leftAnodyneExtensions_ι₀`) and the end is right
anodyne (`SSet.rightAnodyneExtensions_ι₁`). Likewise the vertices of `Δ[1]` are anodyne
(`SSet.anodyneExtensions_δ`), and hence so is the vertex `1` of the span `Λ[2, 0]`
(`SSet.anodyneExtensions_horn₂₀_vertex_one`).

More generally, a left (resp. right) fibration has the covering homotopy extension property at
the start (resp. end) with respect to every monomorphism `i : A ⟶ B`
(`SSet.exists_lift_cylinder_ι₀_of_mono`,
`SSet.exists_lift_cylinder_ι₁_of_mono`): a homotopy `B ⊗ Δ[1] ⟶ Y` lifts, extending a lift of
one of its ends `B ⊗ {k}` and a compatible lift of its restriction to `A ⊗ Δ[1]`. This is lifting
against the pushout-product of `i` with `Λ[1, k] ⟶ Δ[1]`, the inclusion of
`B ⊗ {k} ∪ A ⊗ Δ[1]` into `B ⊗ Δ[1]`. It is left anodyne for `k = 0` and right anodyne for
`k = 1` (`SSet.leftAnodyneExtensions_pushoutObjObjι`, `SSet.rightAnodyneExtensions_pushoutObjObjι`
in Tau Ceti), following the proof by Joël Riou and Jack McKoen in Mathlib that it is anodyne
(`SSet.anodyneExtensions_pushoutObjObjι`).

The last vertex of a standard simplex is right anodyne
(`SSet.stdSimplex.rightAnodyneExtensions_const_last`).

Consequently, a monomorphism `i : A ⟶ B` is right anodyne as soon as there is a homotopy from the
identity of `B` to a map into `A` which preserves `A` throughout
(`SSet.rightAnodyneExtensions.of_homotopy`): lifting such a homotopy backwards along a right
fibration solves every lifting problem of `i` against it.

## References

* P. Gabriel and M. Zisman, *Calculus of fractions and homotopy theory*, Ergebnisse der
  Mathematik 35, Springer, 1967, Chapter IV, Section 2.
* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Chapter I, Section 4.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra Simplicial

namespace SSet

open modelCategoryQuillen

/-- The end `Z ⊗ {k}` of the cylinder `Z ⊗ Δ[1]`; it is `ι₀` for `k = 0` and `ι₁` for `k = 1`. -/
private noncomputable def cylinderEnd (Z : SSet.{u}) (k : Fin 2) : Z ⟶ Z ⊗ Δ[1] :=
  lift (𝟙 Z) (const (stdSimplex.obj₀Equiv.symm k))

/-- The end `Z ⊗ {0}` of the cylinder is `ι₀`. -/
private lemma cylinderEnd_zero (Z : SSet.{u}) : cylinderEnd Z 0 = ι₀ := rfl

/-- The end `Z ⊗ {1}` of the cylinder is `ι₁`. -/
private lemma cylinderEnd_one (Z : SSet.{u}) : cylinderEnd Z 1 = ι₁ := rfl

/-- The end `Z ⊗ {k}` of the cylinder factors through `Z ⊗ Λ[1, k]` by a section of the
projection to `Z`. -/
private lemma exists_section_whiskerLeft_horn_one_ι (Z : SSet.{u}) (k : Fin 2) :
    ∃ s : Z ⟶ Z ⊗ (Λ[1, k] : SSet.{u}), s ≫ fst _ _ = 𝟙 Z ∧
      s ≫ Z ◁ Λ[1, k].ι = cylinderEnd Z k :=
  -- Any map to the horn `Λ[1, k]` composes with its inclusion to the constant map at `k`.
  ⟨lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z ≫ horn.ι k (k + 1) (by fin_cases k <;> decide)),
    by simp,
    by simp only [cylinderEnd, lift_whiskerLeft, Category.assoc, horn_one_ι_eq_const, comp_const]⟩

/-- Lifting against the product with the one-dimensional horn suffices to lift against the
corresponding end of the cylinder. -/
private lemma hasLiftingProperty_cylinderEnd (Z : SSet.{u}) (k : Fin 2)
    {E B : SSet.{u}} (p : E ⟶ B) [HasLiftingProperty (Z ◁ Λ[1, k].ι) p] :
    HasLiftingProperty (cylinderEnd Z k) p := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_section_whiskerLeft_horn_one_ι Z k
  refine ⟨fun {f g} sq ↦ ?_⟩
  -- Lift against `Z ⊗ Λ[1, k] ⟶ Z ⊗ Δ[1]` and restrict along the section `s`.
  have sq' : CommSq (fst _ _ ≫ f) (Z ◁ Λ[1, k].ι) p g :=
    ⟨by rw [whiskerLeft_horn_one_ι, ← cylinderEnd, Category.assoc, sq.w, Category.assoc]⟩
  exact ⟨⟨{ l := sq'.lift
            fac_left := by rw [← hs₂, Category.assoc, sq'.fac_left, reassoc_of% hs₁] }⟩⟩

/-- The start `Z ⊗ {0}` of the cylinder `Z ⊗ Δ[1]` is a left anodyne extension. -/
lemma leftAnodyneExtensions_ι₀ (Z : SSet.{u}) :
    leftAnodyneExtensions (ι₀ : Z ⟶ Z ⊗ Δ[1]) := by
  rw [leftAnodyneExtensions_eq_llp]
  intro E B p hp
  have : LeftFibration p := ⟨hp⟩
  have := leftAnodyneExtensions.hasLiftingProperty
    ((leftAnodyneExtensions.horn_ι (n := 1) (i := 0) (by decide)).whiskerLeft Z) p
  simpa only [cylinderEnd_zero] using
    hasLiftingProperty_cylinderEnd Z 0 p

/-- The end `Z ⊗ {1}` of the cylinder `Z ⊗ Δ[1]` is a right anodyne extension. -/
lemma rightAnodyneExtensions_ι₁ (Z : SSet.{u}) :
    rightAnodyneExtensions (ι₁ : Z ⟶ Z ⊗ Δ[1]) := by
  rw [rightAnodyneExtensions_eq_llp]
  intro E B p hp
  have : RightFibration p := ⟨hp⟩
  have := rightAnodyneExtensions.hasLiftingProperty
    ((rightAnodyneExtensions.horn_ι (n := 1) (i := 1) (by decide)).whiskerLeft Z) p
  simpa only [cylinderEnd_one] using
    hasLiftingProperty_cylinderEnd Z 1 p

/-- A right fibration lifts homotopies with prescribed final endpoint. -/
instance RightFibration.hasLiftingProperty_ι₁ {X Y K : SSet.{u}}
    (p : X ⟶ Y) [RightFibration p] :
    HasLiftingProperty (ι₁ : K ⟶ K ⊗ Δ[1]) p :=
  (rightAnodyneExtensions_ι₁ K).hasLiftingProperty p

/-- The end `Z ⊗ {0}` of the cylinder `Z ⊗ Δ[1]` is an anodyne extension. -/
lemma anodyneExtensions_ι₀ (Z : SSet.{u}) : anodyneExtensions (ι₀ : Z ⟶ Z ⊗ Δ[1]) :=
  leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_ι₀ Z)

/-- The end `Z ⊗ {1}` of the cylinder `Z ⊗ Δ[1]` is an anodyne extension. -/
lemma anodyneExtensions_ι₁ (Z : SSet.{u}) : anodyneExtensions (ι₁ : Z ⟶ Z ⊗ Δ[1]) :=
  rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_ι₁ Z)

/-- The inclusion of a vertex into `Δ[1]` is anodyne: it is the horn `Λ[1, j.rev]`. -/
lemma anodyneExtensions_δ (j : Fin 2) :
    anodyneExtensions (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have := horn.isIso_ι_one.{u} j.rev j (by fin_cases j <;> decide)
  rw [← horn.ι_ι j.rev j (by fin_cases j <;> decide)]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
    (anodyneExtensions.horn_ι _)

/-- The inclusion of the vertex `1` into the span `Λ[2, 0]` is anodyne. -/
lemma anodyneExtensions_horn₂₀_vertex_one :
    anodyneExtensions (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ : (Δ[0] : SSet.{u}) ⟶ Λ[2, 0]) :=
  anodyneExtensions.comp_mem _ _ (anodyneExtensions_δ 0)
    (anodyneExtensions.of_isPushout horn₂₀.isPushout (anodyneExtensions_δ 1))

/-- The covering homotopy extension property of `p : X ⟶ Y` when it lifts against the
pushout-product of `i : A ⟶ B` with the horn `Λ[1, k]`: a homotopy `H : B ⊗ Δ[1] ⟶ Y` lifts
along `p`, extending a lift `g` of its restriction to `B ⊗ {k}` and a lift `L` of its restriction
to `A ⊗ Δ[1]` which agree on `A ⊗ {k}`. -/
private lemma exists_lift_cylinderEnd {A B X Y : SSet.{u}} (k : Fin 2) (i : A ⟶ B)
    (p : X ⟶ Y)
    [HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout
      (curriedTensor SSet.{u}) i Λ[1, k].ι).ι p] (H : B ⊗ Δ[1] ⟶ Y) (g : B ⟶ X) (L : A ⊗ Δ[1] ⟶ X)
    (hg : g ≫ p = cylinderEnd B k ≫ H) (hL : L ≫ p = i ▷ Δ[1] ≫ H)
    (hgL : i ≫ g = cylinderEnd A k ≫ L) :
    ∃ L' : B ⊗ Δ[1] ⟶ X, cylinderEnd B k ≫ L' = g ∧ i ▷ Δ[1] ≫ L' = L ∧ L' ≫ p = H := by
  -- Lift against the pushout-product of `i` with the vertex `k` of `Δ[1]`, the
  -- inclusion of `B ⊗ {k} ∪ A ⊗ Δ[1]`, on which `g` and `L` define a map.
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i Λ[1, k].ι
  let φ : P.pt ⟶ X := P.isPushout.desc (fst _ _ ≫ g) L (by
    dsimp
    rw [whiskerLeft_horn_one_ι, ← cylinderEnd, Category.assoc, ← hgL, whiskerRight_fst_assoc])
  have sq : CommSq φ P.ι p H := ⟨P.hom_ext
    (by simp only [φ, IsPushout.inl_desc_assoc, P.inl_ι_assoc, curriedTensor_obj_map,
      whiskerLeft_horn_one_ι, cylinderEnd, Category.assoc, hg])
    (by simp [φ, hL])⟩
  obtain ⟨s, hs₁, hs₂⟩ := exists_section_whiskerLeft_horn_one_ι B k
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · have e : B ◁ Λ[1, k].ι = P.inl ≫ P.ι := P.inl_ι.symm
    -- The end is the composite of the section `s` with `B ⊗ Λ[1, k] ⟶ B ⊗ Δ[1]`.
    rw [← hs₂, e, Category.assoc, Category.assoc, sq.fac_left]
    simp [φ, reassoc_of% hs₁]
  · have e : i ▷ Δ[1] = P.inr ≫ P.ι := P.inr_ι.symm
    rw [e, Category.assoc, sq.fac_left]
    simp [φ]

/-- The covering homotopy extension property of a left fibration `p : X ⟶ Y` with respect to a
monomorphism `i : A ⟶ B`: a homotopy `H : B ⊗ Δ[1] ⟶ Y` lifts along `p`, extending a lift `g` of
its start and a lift `L` of its restriction to `A ⊗ Δ[1]` which agree on `A ⊗ {0}`. -/
theorem exists_lift_cylinder_ι₀_of_mono {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i] (p : X ⟶ Y)
    [LeftFibration p] (H : B ⊗ Δ[1] ⟶ Y) (g : B ⟶ X) (L : A ⊗ Δ[1] ⟶ X) (hg : g ≫ p = ι₀ ≫ H)
    (hL : L ≫ p = i ▷ Δ[1] ≫ H) (hgL : i ≫ g = ι₀ ≫ L) :
    ∃ L' : B ⊗ Δ[1] ⟶ X, ι₀ ≫ L' = g ∧ i ▷ Δ[1] ≫ L' = L ∧ L' ≫ p = H := by
  have := (leftAnodyneExtensions_pushoutObjObjι
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i Λ[1, 0].ι)
    (.horn_ι (by decide))).hasLiftingProperty p
  simpa only [cylinderEnd_zero] using
    exists_lift_cylinderEnd 0 i p H g L
      (by simpa only [cylinderEnd_zero] using hg)
      hL (by simpa only [cylinderEnd_zero] using hgL)

/-- The covering homotopy extension property of a right fibration `p : X ⟶ Y` with respect to a
monomorphism `i : A ⟶ B`, backwards in time: a homotopy `H : B ⊗ Δ[1] ⟶ Y` lifts along `p`,
extending a lift `g` of its end and a lift `L` of its restriction to `A ⊗ Δ[1]` which agree on
`A ⊗ {1}`. -/
theorem exists_lift_cylinder_ι₁_of_mono {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i] (p : X ⟶ Y)
    [RightFibration p] (H : B ⊗ Δ[1] ⟶ Y) (g : B ⟶ X) (L : A ⊗ Δ[1] ⟶ X) (hg : g ≫ p = ι₁ ≫ H)
    (hL : L ≫ p = i ▷ Δ[1] ≫ H) (hgL : i ≫ g = ι₁ ≫ L) :
    ∃ L' : B ⊗ Δ[1] ⟶ X, ι₁ ≫ L' = g ∧ i ▷ Δ[1] ≫ L' = L ∧ L' ≫ p = H := by
  have := (rightAnodyneExtensions_pushoutObjObjι
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i Λ[1, 1].ι)
    (.horn_ι (by decide))).hasLiftingProperty p
  simpa only [cylinderEnd_one] using
    exists_lift_cylinderEnd 1 i p H g L
      (by simpa only [cylinderEnd_one] using hg)
      hL (by simpa only [cylinderEnd_one] using hgL)

/-- A monomorphism `i : A ⟶ B` is right anodyne if there is a homotopy `H` from the identity of `B`
to a map `i ∘ r` with values in `A`, whose restriction to `A` takes values in `A`. -/
lemma rightAnodyneExtensions.of_homotopy {A B : SSet.{u}} {i : A ⟶ B} [Mono i] (H : B ⊗ Δ[1] ⟶ B)
    (h₀ : ι₀ ≫ H = 𝟙 B) (r : B ⟶ A) (hr : ι₁ ≫ H = r ≫ i) (k : A ⊗ Δ[1] ⟶ A)
    (hk : i ▷ Δ[1] ≫ H = k ≫ i) : rightAnodyneExtensions i := by
  rw [rightAnodyneExtensions_eq_llp]
  intro E S p hp
  have : RightFibration p := ⟨hp⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hrk : i ≫ r = ι₁ ≫ k := by
    rw [← cancel_mono i, Category.assoc, Category.assoc, ← hr, ← hk, ι₁_comp_assoc]
  have hk₀ : ι₀ ≫ k = 𝟙 A := by
    rw [← cancel_mono i, Category.assoc, ← hk, ι₀_comp_assoc, h₀, Category.comp_id,
      Category.id_comp]
  -- Lift the homotopy `H ≫ b` backwards from `r ≫ a`, extending `k ≫ a`, and restrict to its start.
  obtain ⟨L, -, hL, hLp⟩ := exists_lift_cylinder_ι₁_of_mono i p (H ≫ b) (r ≫ a) (k ≫ a)
    (by simp [sq.w, reassoc_of% hr]) (by simp [sq.w, reassoc_of% hk]) (by rw [reassoc_of% hrk])
  refine ⟨⟨ι₀ ≫ L, ?_, ?_⟩⟩
  · rw [← ι₀_comp_assoc, hL, reassoc_of% hk₀]
  · rw [Category.assoc, hLp, reassoc_of% h₀]

namespace stdSimplex

/-- The inclusion of the last vertex `Δ[0] ⟶ Δ[n]` is a right anodyne extension since
`contractionLast` preserves this vertex throughout. -/
lemma rightAnodyneExtensions_const_last (n : ℕ) :
    rightAnodyneExtensions
      (SSet.const (obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ (Δ[n] : SSet.{u})) := by
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (obj₀Equiv.symm (Fin.last n))
  have : Mono i := mono_of_mono_fac (stdSimplex.isTerminalObj₀.hom_ext
    (i ≫ stdSimplex.isTerminalObj₀.from Δ[n]) (𝟙 Δ[0]))
  refine rightAnodyneExtensions.of_homotopy (contractionLast n).h (contractionLast n).h₀
    (stdSimplex.isTerminalObj₀.from Δ[n]) ?_ (fst Δ[0] Δ[1]) ?_
  · rw [comp_const]
    exact (contractionLast n).h₁
  · have h : i ▷ Δ[1] = lift (SSet.const (obj₀Equiv.symm (Fin.last n))) (snd Δ[0] Δ[1]) := by
      ext : 1 <;> simp [i, comp_const]
    rw [h, lift_const_last_contractionLast_h, comp_const]

end stdSimplex

end SSet
