/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Separating
public import TauCeti.CategoryTheory.Triangulated.HomotopyLimit
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Compatible towers in the derived category under a bound on the projective dimension

Let `C` be an abelian category with a separating family of objects of projective dimension `< d`.
For modules over a sheaf of rings on a site, the free modules on the objects of a basis whose
cohomological dimension is bounded by `d - 1` are such a family.

Let `L₀ ← L₁ ← ⋯` be a tower in `D(C)` such that `Lₙ` lies in `D^{≥ -n}(C)` and the transition
`Lₙ₊₁ ⟶ Lₙ` is an isomorphism on `Hⁱ` for `i ≥ -n`. We prove that the projection from its homotopy
limit to `Lₙ` is an isomorphism on `Hⁱ` for `i ≥ -n`. Products in `C` need not be exact.

## Main results

* `DerivedCategory.isIso_homologyFunctor_map_of_distTriang_towerDifference`: the statement above.
* `DerivedCategory.exists_distTriang_towerDifference_of_isSeparating`: an object `X` with compatible
  morphisms `X ⟶ Lₙ` that are isomorphisms on `Hⁱ` for `i ≥ -n` is a homotopy limit of the `Lₙ`.
  For the truncations `Lₙ = τ^{≥ -n} X` this is the left completeness of `D(C)`.

## References

* P. Scholze, *Étale cohomology of diamonds*, <https://arxiv.org/abs/1709.07343>, Section 20.
* [The Stacks Project, Tag 0D6P](https://stacks.math.columbia.edu/tag/0D6P).
-/

public section

open CategoryTheory Limits Opposite Pretriangulated

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The fibre of a morphism `Y ⟶ Z` with `Y` in `D^{≥ m - 1}` and `Z` in `D^{≥ m}` that is an
isomorphism on `Hⁱ` for `i ≥ m` is concentrated in degree `m - 1`. -/
private lemma isGE_and_isLE_of_distTriang {W Y Z : DerivedCategory C} {a : W ⟶ Y} {t : Y ⟶ Z}
    {b : Z ⟶ W⟦(1 : ℤ)⟧} (hT : Triangle.mk a t b ∈ distTriang (DerivedCategory C)) (m : ℤ)
    [Y.IsGE (m - 1)] [Z.IsGE m] (ht : ∀ i, m ≤ i → IsIso ((homologyFunctor C i).map t)) :
    W.IsGE (m - 1) ∧ W.IsLE (m - 1) := by
  have key (i : ℤ) (h₁ : Epi ((homologyFunctor C (i - 1)).map t))
      (h₂ : (homologyFunctor C i).map a = 0) : IsZero ((homologyFunctor C i).obj W) :=
    (HomologySequence.exact₁ _ hT (i - 1) i (by lia)).isZero_X₂
      ((HomologySequence.epi_homologyMap_mor₂_iff _ hT (i - 1) i (by lia)).1 h₁) h₂
  refine ⟨(isGE_iff _ _).2 fun i hi ↦ key i ?_ ?_, (isLE_iff _ _).2 fun i hi ↦ key i ?_ ?_⟩
  · exact ((Z.isZero_of_isGE m (i - 1) (by lia)).epi _)
  · exact (Y.isZero_of_isGE (m - 1) i hi).eq_of_tgt _ _
  · rcases (show m ≤ i by lia).eq_or_lt with rfl | hi'
    · exact (Z.isZero_of_isGE m (m - 1) (by lia)).epi _
    · have := ht (i - 1) (by lia)
      infer_instance
  · have := ht i (by lia)
    have : Mono ((homologyFunctor C i).map t) := inferInstance
    exact (HomologySequence.mono_homologyMap_mor₂_iff _ hT i).1 this

variable {P : ObjectProperty C} (hP : P.IsSeparating) (d : ℕ)
  (hd : ∀ S, P S → HasProjectiveDimensionLT S d)
  (F : ℕᵒᵖ ⥤ DerivedCategory C) [HasProduct fun n : ℕ ↦ F.obj (op n)]
  (hF : ∀ n : ℕ, (F.obj (op n)).IsGE (-n))

include hP hd hF

/-- **Cohomology of the homotopy limit of a compatible tower.** Let `C` have a separating family
`P` of objects of projective dimension `< d`. Let `F` be a tower in `D(C)` with `Fₙ` in `D^{≥ -n}`
whose transitions `Fₙ₊₁ ⟶ Fₙ` are isomorphisms on `Hⁱ` for `i ≥ -n`, and let
`L ⟶ ∏ₙ Fₙ ⟶ ∏ₙ Fₙ ⟶ L⟦1⟧` be a distinguished triangle whose second map is the
product–difference map. Then `L ⟶ Fₙ` is an isomorphism on `Hⁱ` for `i ≥ -n`. -/
theorem isIso_homologyFunctor_map_of_distTriang_towerDifference
    (hF' : ∀ (n : ℕ) (i : ℤ), -n ≤ i →
      IsIso ((homologyFunctor C i).map (F.map (homOfLE (Nat.le_add_right n 1)).op)))
    {L : DerivedCategory C} {ι : L ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n)}
    {δ : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ L⟦(1 : ℤ)⟧}
    (hL : Triangle.mk ι F.towerDifference δ ∈ distTriang (DerivedCategory C))
    (n : ℕ) (i : ℤ) (hi : -n ≤ i) :
    IsIso ((homologyFunctor C i).map (ι ≫ Pi.π _ n)) := by
  -- It suffices to treat all large indices, since the transitions are isomorphisms on `Hⁱ`.
  suffices H : ∀ k : ℕ, d - i ≤ k → IsIso ((homologyFunctor C i).map (ι ≫ Pi.π _ k)) by
    rcases le_total (d - i) n with hn | hn
    · exact H n hn
    · have hk : n ≤ (d - i).toNat := by lia
      induction hk using Nat.decreasingInduction with
      | self => exact H _ (by lia)
      | of_succ j hj ih =>
        have := ih (by lia) (by lia)
        have := hF' j i hi
        have hc := (F.comp_towerDifference_eq_zero_iff ι).1 (comp_distTriang_mor_zero₁₂ _ hL) j
        rw [← hc, ← Category.assoc, Functor.map_comp]
        infer_instance
  intro k hk
  obtain ⟨K, a, b, hK⟩ := distinguished_cocone_triangle₁ (ι ≫ Pi.π _ k)
  have hzero (m : ℤ) (hm : i ≤ m) : IsZero ((homologyFunctor C m).obj K) := by
    refine isZero_homologyFunctor_obj_of_isSeparating hP fun S hS ↦
      F.hom_eq_zero_of_distTriang_towerDifference hL (fun r hr ↦ ?_) hK
    obtain ⟨Z, a', b', hZ⟩ :=
      distinguished_cocone_triangle₁ (F.map (homOfLE (Nat.le_add_right r 1)).op)
    have := hF r
    have : (F.obj (op (r + 1))).IsGE (-r - 1) := by
      convert hF (r + 1) using 1
      push_cast
      ring
    obtain ⟨_, _⟩ := isGE_and_isLE_of_distTriang hZ (-r) (hF' r)
    have := hd S hS
    exact ⟨Z, a', b', hZ, singleFunctor_hom_eq_zero_of_hasProjectiveDimensionLT S d
      (p := -r - 1) (by lia)⟩
  have : Mono ((homologyFunctor C i).map (ι ≫ Pi.π _ k)) :=
    (HomologySequence.mono_homologyMap_mor₂_iff _ hK i).2 ((hzero i le_rfl).eq_of_src _ _)
  have : Epi ((homologyFunctor C i).map (ι ≫ Pi.π _ k)) :=
    (HomologySequence.epi_homologyMap_mor₂_iff _ hK i (i + 1) rfl).2
      ((hzero (i + 1) (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- **Left completeness under a bound on the projective dimension.** Let `C` have a separating
family `P` of objects of projective dimension `< d`. Let `F` be a tower in `D(C)` with `Fₙ` in
`D^{≥ -n}`, and let `c` be a cone over `F` whose projections to `Fₙ` are isomorphisms on `Hⁱ` for
`i ≥ -n`. Then the vertex of `c` is a homotopy limit of `F`: its projections are the first map of a
distinguished triangle whose second map is the product–difference map. -/
theorem exists_distTriang_towerDifference_of_isSeparating (c : Cone F)
    (hc : ∀ (n : ℕ) (i : ℤ), -n ≤ i → IsIso ((homologyFunctor C i).map (c.π.app (op n)))) :
    ∃ δ : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ c.pt⟦(1 : ℤ)⟧,
      Triangle.mk (Pi.lift fun n : ℕ ↦ c.π.app (op n)) F.towerDifference δ ∈
        distTriang (DerivedCategory C) := by
  have hF' (n : ℕ) (i : ℤ) (hi : -n ≤ i) :
      IsIso ((homologyFunctor C i).map (F.map (homOfLE (Nat.le_add_right n 1)).op)) := by
    have h := hc n i hi
    rw [← c.w (homOfLE (Nat.le_add_right n 1)).op, Functor.map_comp] at h
    have := hc (n + 1) i (by lia)
    exact IsIso.of_isIso_comp_left ((homologyFunctor C i).map (c.π.app (op (n + 1)))) _
  obtain ⟨L, ι, δ, hL⟩ := distinguished_cocone_triangle₁ F.towerDifference
  obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₂ _ hL _ (F.lift_π_app_towerDifference c)
  dsimp at φ hφ
  have : IsIso φ := (isIso_iff C φ).2 fun i ↦ by
    have hi := hc (-i).toNat i (by lia)
    have := isIso_homologyFunctor_map_of_distTriang_towerDifference hP d hd F hF hF' hL
      (-i).toNat i (by lia)
    have h : φ ≫ ι ≫ Pi.π _ (-i).toNat = c.π.app (op (-i).toNat) := by
      rw [← Category.assoc, ← hφ, Pi.lift_comp_π]
    rw [← h, Functor.map_comp] at hi
    exact IsIso.of_isIso_comp_right _ ((homologyFunctor C i).map (ι ≫ Pi.π _ (-i).toNat))
  refine ⟨δ ≫ (inv φ)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hL _ ?_⟩
  exact Triangle.isoMk _ _ (asIso φ) (Iso.refl _) (Iso.refl _) (by simpa using hφ) (by simp)
    (by simp)

end DerivedCategory
