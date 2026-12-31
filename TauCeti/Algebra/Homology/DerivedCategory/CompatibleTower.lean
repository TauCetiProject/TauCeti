/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Generator.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.Triangulated.HomotopyLimit
import TauCeti.Algebra.Homology.DerivedCategory.Separating
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Functor.InverseSystem

/-!
# Compatible towers in the derived category under a bound on the projective dimension

Let `C` be an abelian category with a separating family of objects of projective dimension `< d`.
For modules over a sheaf of rings on a site, the free modules on the objects of a basis whose
cohomological dimension is bounded by `d - 1` are such a family.

Let `L₀ ← L₁ ← ⋯` be a tower in `D(C)` such that the transition `Lₙ₊₁ ⟶ Lₙ` is an isomorphism on
`Hⁱ` for `i ≥ -n`. We prove that the projection from its homotopy limit to `Lₙ` is an isomorphism on
`Hⁱ` for `i ≥ -n`. The main case is a tower with `Lₙ` in `D^{≥ -n}(C)` whose transitions induce
`τ^{≥ -n} Lₙ₊₁ ≅ Lₙ`. Products in `C` need not be exact.

## Main results

* `DerivedCategory.isIso_homologyFunctor_map_of_distTriang_towerDifference`: the statement above.
* `DerivedCategory.isIso_descTruncGE_of_distTriang_towerDifference`: in the main case above,
  the projection from the homotopy limit `L` induces `τ^{≥ -n} L ≅ Lₙ`.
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

variable {P : ObjectProperty C} (hP : P.IsSeparating) (d : ℕ)
  (hd : ∀ S, P S → HasProjectiveDimensionLT S d)
  (F : ℕᵒᵖ ⥤ DerivedCategory C) [HasProduct fun n : ℕ ↦ F.obj (op n)]

include hP hd

/-- **Cohomology of the homotopy limit of a compatible tower.** Let `C` have a separating family
`P` of objects of projective dimension `< d`. Let `F` be a tower in `D(C)` whose transitions
`Fₙ₊₁ ⟶ Fₙ` are isomorphisms on `Hⁱ` for `i ≥ -n`, and let
`L ⟶ ∏ₙ Fₙ ⟶ ∏ₙ Fₙ ⟶ L⟦1⟧` be a distinguished triangle whose second map is the
product–difference map. Then `L ⟶ Fₙ` is an isomorphism on `Hⁱ` for `i ≥ -n`. -/
theorem isIso_homologyFunctor_map_of_distTriang_towerDifference
    (hF : ∀ (n : ℕ) (i : ℤ), -n ≤ i →
      IsIso ((homologyFunctor C i).map (F.map (homOfLE (Nat.le_add_right n 1)).op)))
    {L : DerivedCategory C} {ι : L ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n)}
    {δ : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ L⟦(1 : ℤ)⟧}
    (hL : Triangle.mk ι F.towerDifference δ ∈ distTriang (DerivedCategory C))
    (n : ℕ) (i : ℤ) (hi : -n ≤ i) :
    IsIso ((homologyFunctor C i).map (ι ≫ Pi.π _ n)) := by
  -- It suffices to treat all large indices, since the transitions are isomorphisms on `Hⁱ`.
  suffices H : ∀ k : ℕ, d - i ≤ k → IsIso ((homologyFunctor C i).map (ι ≫ Pi.π _ k)) by
    let k := max n (d - i).toNat
    have hn : n ≤ k := le_max_left _ _
    have := H k (by dsimp [k]; lia)
    have ht : IsIso ((homologyFunctor C i).map (F.map (homOfLE hn).op)) :=
      Functor.map_homOfLE_op_mem (F := F ⋙ homologyFunctor C i)
        (MorphismProperty.isomorphisms C) hn fun m hm _ ↦ hF m i (by lia)
    have hc := (Functor.coneOfTowerDifference ι (comp_distTriang_mor_zero₁₂ _ hL)).w
      (homOfLE hn).op
    have hkn : (ι ≫ Pi.π _ k) ≫ F.map (homOfLE hn).op = ι ≫ Pi.π _ n := by
      simpa using hc
    rw [← hkn, Functor.map_comp]
    infer_instance
  intro k hk
  obtain ⟨K, a, b, hK⟩ := distinguished_cocone_triangle₁ (ι ≫ Pi.π _ k)
  have hzero (m : ℤ) (hm : i ≤ m) : IsZero ((homologyFunctor C m).obj K) := by
    refine isZero_homologyFunctor_obj_of_isSeparating hP fun S hS ↦
      F.hom_eq_zero_of_distTriang_towerDifference hL (fun r hr ↦ ?_) hK
    obtain ⟨Z, a', b', hZ⟩ :=
      distinguished_cocone_triangle₁ (F.map (homOfLE (Nat.le_add_right r 1)).op)
    have := hF r (-r) le_rfl
    have : Z.IsLE (-r) :=
      isLE_obj₁_of_epi_of_isIso _ hZ (by dsimp; infer_instance) fun i hi ↦ hF r i hi.le
    have := hd S hS
    exact ⟨Z, a', b', hZ, singleFunctor_hom_eq_zero_of_hasProjectiveDimensionLT S d
      (p := -r) (by lia)⟩
  exact ((homologyFunctor C 0).homologySequenceComposableArrows₅_exact _ hK i
    (i + 1) rfl).isIso_map' 0 (by decide)
    ((hzero i le_rfl).eq_of_src _ _) ((hzero (i + 1) (by lia)).eq_of_tgt _ _)

/-- Let `C` have a separating family of objects of projective dimension `< d`. Suppose each
stage `Fₙ` of a tower in `D(C)` lies in degrees at least `-n` and each transition induces
`τ^{≥ -n} Fₙ₊₁ ≅ Fₙ`. If `L ⟶ ∏ₙ Fₙ ⟶ ∏ₙ Fₙ ⟶ L⟦1⟧` is a distinguished triangle with
second map the product–difference map, then the projection induces `τ^{≥ -n} L ≅ Fₙ`. -/
theorem isIso_descTruncGE_of_distTriang_towerDifference
    [∀ n : ℕ, TStructure.t.IsGE (F.obj (op n)) (-(n : ℤ))]
    (hF : ∀ n : ℕ, IsIso (TStructure.t.descTruncGE
      (F.map (homOfLE (Nat.le_add_right n 1)).op) (-(n : ℤ))))
    {L : DerivedCategory C} {ι : L ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n)}
    {δ : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ L⟦(1 : ℤ)⟧}
    (hL : Triangle.mk ι F.towerDifference δ ∈ distTriang (DerivedCategory C))
    (n : ℕ) : IsIso (TStructure.t.descTruncGE (ι ≫ Pi.π _ n) (-(n : ℤ))) :=
  (isIso_descTruncGE_iff _ _).mpr
    (isIso_homologyFunctor_map_of_distTriang_towerDifference hP d hd F
      (fun r ↦ (isIso_descTruncGE_iff _ _).mp (hF r)) hL n)

/-- **Left completeness under a bound on the projective dimension.** Let `C` have a separating
family `P` of objects of projective dimension `< d`. Let `F` be a tower in `D(C)`, and let `c`
be a cone over `F` whose projections to `Fₙ` are isomorphisms on `Hⁱ` for `i ≥ -n`. Then the vertex
of `c` is a homotopy limit of `F`: its projections are the first map of a distinguished triangle
whose second map is the product–difference map. -/
theorem exists_distTriang_towerDifference_of_isSeparating (c : Cone F)
    (hc : ∀ (n : ℕ) (i : ℤ), -n ≤ i → IsIso ((homologyFunctor C i).map (c.π.app (op n)))) :
    ∃ δ : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ c.pt⟦(1 : ℤ)⟧,
      Triangle.mk (Pi.lift fun n : ℕ ↦ c.π.app (op n)) F.towerDifference δ ∈
        distTriang (DerivedCategory C) := by
  have hF (n : ℕ) (i : ℤ) (hi : -n ≤ i) :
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
    have := isIso_homologyFunctor_map_of_distTriang_towerDifference hP d hd F hF hL
      (-i).toNat i (by lia)
    have h : φ ≫ ι ≫ Pi.π _ (-i).toNat = c.π.app (op (-i).toNat) := by
      rw [← Category.assoc, ← hφ, Pi.lift_comp_π]
    rw [← h, Functor.map_comp] at hi
    exact IsIso.of_isIso_comp_right _ ((homologyFunctor C i).map (ι ≫ Pi.π _ (-i).toNat))
  refine ⟨δ ≫ (inv φ)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hL _ ?_⟩
  exact Triangle.isoMk _ _ (asIso φ) (Iso.refl _) (Iso.refl _) (by simpa using hφ) (by simp)
    (by simp)

end DerivedCategory
