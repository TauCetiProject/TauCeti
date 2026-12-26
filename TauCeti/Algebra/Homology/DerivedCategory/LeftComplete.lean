/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Product
public import TauCeti.CategoryTheory.Preadditive.Tower.Difference
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.ShortComplex.Limit
import TauCeti.CategoryTheory.Preadditive.Tower.Lim

/-!
# Left completeness of the derived category

Let `C` be an abelian category in which countable products exist and are exact. Every object `K` of
the derived category `D(C)` is the derived limit of its truncations `τ^{≥ -n} K`: there is a
distinguished triangle `K ⟶ ∏ₙ τ^{≥ -n} K ⟶ ∏ₙ τ^{≥ -n} K ⟶ K⟦1⟧`, whose second map is the
product–difference map `1 - s` of the tower of truncations
(`CategoryTheory.Functor.towerDifference`).

## Main definitions

* `DerivedCategory.truncGETower`, `DerivedCategory.truncGETowerCone`: the tower of the truncations
  `τ^{≥ -n} K`, and the cone over it with vertex `K`.

## Main results

* `DerivedCategory.exists_distinguished_of_eventually_isIso`: the same triangle for a cone with
  vertex `K` over a tower in `D(C)` whose projections, in each cohomological degree, are
  isomorphisms from some index on. Countable products in `C` are assumed to be exact.
* `DerivedCategory.exists_distinguished_truncGE`: the triangle of the truncations `τ^{≥ -n} K`,
  under the same assumption on `C`.

The assumption holds for sheaves of modules on a replete topos, by `TauCeti.countableAB4Star_sheaf`.

If products indexed by `J` are exact in `C`, the homology functors of `D(C)` preserve them; this is
an instance.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  Proposition 3.3.3.
* [Stacks: Derived Categories, Definition 13.34.1,
  Tag 08TC](https://stacks.math.columbia.edu/tag/08TC)
-/

public section

noncomputable section

open CategoryTheory Limits Pretriangulated Opposite

universe w' w v u

namespace DerivedCategory

section Tower

variable {D : Type*} [Category* D] [Preadditive D] [HasLimitsOfShape (Discrete ℕ) D]
  {A : Type*} [Category* A] [Abelian A] [HasLimitsOfShape (Discrete ℕ) A]
  (H : D ⥤ A) {F : ℕᵒᵖ ⥤ D} {c : Cone F} {N : ℕ}

/-- An additive functor which preserves countable products identifies the product–difference map of
a tower with the one of the image tower. -/
private lemma exists_iso_map_towerDifference [H.Additive] [PreservesLimitsOfShape (Discrete ℕ) H]
    (F : ℕᵒᵖ ⥤ D) :
    ∃ e : H.obj (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ≅ ∏ᶜ fun n : ℕ ↦ (F ⋙ H).obj (op n),
      (∀ n : ℕ, e.hom ≫ Pi.π (fun n : ℕ ↦ (F ⋙ H).obj (op n)) n =
        H.map (Pi.π (fun n : ℕ ↦ F.obj (op n)) n)) ∧
      H.map F.towerDifference ≫ e.hom = e.hom ≫ (F ⋙ H).towerDifference := by
  obtain ⟨e, he⟩ : ∃ e : H.obj (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ≅ ∏ᶜ fun n : ℕ ↦ (F ⋙ H).obj (op n),
      ∀ n : ℕ, e.hom ≫ Pi.π (fun n : ℕ ↦ (F ⋙ H).obj (op n)) n =
        H.map (Pi.π (fun n : ℕ ↦ F.obj (op n)) n) :=
    ⟨PreservesProduct.iso H _, fun n ↦ piComparison_comp_π H _ n⟩
  refine ⟨e, he, Pi.hom_ext _ _ fun n ↦ ?_⟩
  have hl : (H.map F.towerDifference ≫ e.hom) ≫ Pi.π (fun n : ℕ ↦ (F ⋙ H).obj (op n)) n =
      H.map (F.towerDifference ≫ Pi.π (fun n : ℕ ↦ F.obj (op n)) n) := by
    rw [Category.assoc, he, H.map_comp]
  rw [hl, Functor.towerDifference_π, H.map_sub, H.map_comp, Category.assoc,
    Functor.towerDifference_π, Preadditive.comp_sub, he, ← Category.assoc e.hom, he,
    Functor.comp_map]

variable {H}

omit [Preadditive D] [HasLimitsOfShape (Discrete ℕ) D] [Abelian A]
  [HasLimitsOfShape (Discrete ℕ) A] in
/-- If the projections of a cone become isomorphisms from index `N` on, so do the transitions. -/
private lemma isIso_comp_map_succ (hN : ∀ n, N ≤ n → IsIso (H.map (c.π.app (op n)))) {n : ℕ}
    (hn : N ≤ n) : IsIso ((F ⋙ H).map (homOfLE (Nat.le_add_right n 1)).op) := by
  have := hN n hn
  have := hN (n + 1) (by lia)
  have h : H.map (c.π.app (op (n + 1))) ≫ (F ⋙ H).map (homOfLE (Nat.le_add_right n 1)).op =
      H.map (c.π.app (op n)) := by rw [Functor.comp_map, ← H.map_comp, c.w]
  exact IsIso.of_isIso_fac_left h

omit [Preadditive D] [HasLimitsOfShape (Discrete ℕ) D] in
/-- If the projections of a cone become isomorphisms from index `N` on, its image is a limit. -/
private lemma nonempty_isLimit_mapCone (hN : ∀ n, N ≤ n → IsIso (H.map (c.π.app (op n)))) :
    Nonempty (IsLimit (H.mapCone c)) := by
  have hL := (F ⋙ H).isLimitTowerLimCone
  have : IsIso ((F ⋙ H).towerLimCone.π.app (op N)) :=
    (F ⋙ H).isIso_towerLimCone_π_app N fun _ hm ↦ isIso_comp_map_succ hN hm
  have : IsIso (H.map (c.π.app (op N))) := hN N le_rfl
  have h : hL.lift (H.mapCone c) ≫ (F ⋙ H).towerLimCone.π.app (op N) = H.map (c.π.app (op N)) :=
    hL.fac (H.mapCone c) (op N)
  have : IsIso (hL.lift (H.mapCone c)) := IsIso.of_isIso_fac_right h
  exact ⟨IsLimit.ofPointIso hL⟩

variable [H.Additive] [PreservesLimitsOfShape (Discrete ℕ) H]

/-- If the projections of a cone over `F` become isomorphisms from index `N` on, then the image of
the product–difference map of `F` is an epimorphism. -/
private lemma epi_map_towerDifference (hN : ∀ n, N ≤ n → IsIso (H.map (c.π.app (op n)))) :
    Epi (H.map F.towerDifference) := by
  obtain ⟨e, -, hd⟩ := exists_iso_map_towerDifference H F
  have : IsSplitEpi (F ⋙ H).towerDifference :=
    Functor.isSplitEpi_towerDifference_of_le N
      (fun n hn ↦
        have := isIso_comp_map_succ hN hn
        inv ((F ⋙ H).map (homOfLE (Nat.le_add_right n 1)).op))
      fun n hn ↦
        have := isIso_comp_map_succ hN hn
        IsIso.inv_hom_id _
  rw [(Iso.eq_comp_inv e).2 hd]
  infer_instance

/-- Let `f` be killed by the product–difference map of `F` and become a monomorphism. If the
projections of a cone over `F` become isomorphisms from index `N` on, then so does each
factorization `φ` through `f` of the map from the vertex to the product. -/
private lemma isIso_map_of_comp_eq_lift (hN : ∀ n, N ≤ n → IsIso (H.map (c.π.app (op n))))
    {P : D} {φ : c.pt ⟶ P} {f : P ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n)}
    (hφ : φ ≫ f = Pi.lift fun n : ℕ ↦ c.π.app (op n)) (hf : f ≫ F.towerDifference = 0)
    [Mono (H.map f)] : IsIso (H.map φ) := by
  obtain ⟨e, he, hd⟩ := exists_iso_map_towerDifference H F
  obtain ⟨hc⟩ := nonempty_isLimit_mapCone hN
  -- the image of the vertex is a kernel of the product–difference map of the image tower
  have hk := Functor.isLimitKernelForkOfIsLimit hc
  have hφe : H.map φ ≫ H.map f ≫ e.hom = Pi.lift fun n : ℕ ↦ (H.mapCone c).π.app (op n) :=
    Pi.hom_ext _ _ fun n ↦ by
      rw [Category.assoc, Category.assoc, he, ← H.map_comp, ← H.map_comp, reassoc_of% hφ]
      simp
  have : Mono (Pi.lift fun n : ℕ ↦ (H.mapCone c).π.app (op n)) := mono_of_isLimit_fork hk
  have : Mono (H.map φ) := mono_of_mono_fac hφe
  have hz : (H.map f ≫ e.hom) ≫ (F ⋙ H).towerDifference = 0 := by
    rw [Category.assoc, ← hd, ← Category.assoc, ← H.map_comp, hf, H.map_zero, zero_comp]
  obtain ⟨s, hs⟩ : ∃ s : H.obj P ⟶ H.obj c.pt,
      s ≫ H.map φ ≫ H.map f ≫ e.hom = H.map f ≫ e.hom := by
    obtain ⟨s, hs⟩ := KernelFork.IsLimit.lift' hk _ hz
    exact ⟨s, (congrArg (s ≫ ·) hφe).trans hs⟩
  have : IsSplitEpi (H.map φ) := ⟨⟨s, by
    rw [← cancel_mono (H.map f ≫ e.hom), Category.assoc, hs, Category.id_comp]⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end Tower

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- When products indexed by `J` are exact in `C`, the homology functors of the derived category
preserve them. -/
instance {J : Type w'} [HasLimitsOfShape (Discrete J) C] [HasExactLimitsOfShape (Discrete J) C]
    (n : ℤ) : PreservesLimitsOfShape (Discrete J) (homologyFunctor C n) where
  preservesLimit {G} := by
    -- represent the diagram by complexes, and compute its product degreewise
    let K : Discrete J ⥤ CochainComplex C ℤ := Discrete.functor fun j ↦ Q.objPreimage (G.obj ⟨j⟩)
    let e : K ⋙ Q ≅ G := Discrete.natIso fun j ↦ Q.objObjPreimageIso (G.obj j)
    have : PreservesLimitsOfShape (Discrete J) (Q ⋙ homologyFunctor C n) :=
      preservesLimitsOfShape_of_natIso (homologyFunctorFactors C n).symm
    have : PreservesLimit (K ⋙ Q) (homologyFunctor C n) :=
      preservesLimit_of_preserves_limit_cone (isLimitOfPreserves Q (limit.isLimit K))
        (isLimitOfPreserves (Q ⋙ homologyFunctor C n) (limit.isLimit K))
    exact preservesLimit_of_iso_diagram _ e

/-- The tower `⋯ ⟶ τ^{≥ -(n+1)} K ⟶ τ^{≥ -n} K ⟶ ⋯ ⟶ τ^{≥ 0} K` of the truncations of an object of
the derived category. -/
abbrev truncGETower (K : DerivedCategory C) : ℕᵒᵖ ⥤ DerivedCategory C :=
  Functor.ofOpSequence (X := fun n : ℕ ↦ (TStructure.t.truncGE (-n : ℤ)).obj K) fun n ↦
    (TStructure.t.natTransTruncGEOfLE (-(n + 1 : ℕ) : ℤ) (-n) (by lia)).app K

/-- The cone over the tower of truncations of `K`, with vertex `K` and the projections
`K ⟶ τ^{≥ -n} K`. -/
abbrev truncGETowerCone (K : DerivedCategory C) : Cone (truncGETower K) where
  pt := K
  π := NatTrans.ofOpSequence (fun n ↦ (TStructure.t.truncGEπ (-n : ℤ)).app K) fun n ↦
    by
    simp only [truncGETower, Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.id_comp _).trans (TStructure.t.π_natTransTruncGEOfLE_app _ _ _ K).symm

variable [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]

/-- **Derived limits of eventually constant towers.** Let `c` be a cone over a tower `F` in the
derived category. If in each degree `i` the projections of `c` are isomorphisms on cohomology from
some index on, then the vertex of `c` is the derived limit of the tower: it is the first term of a
distinguished triangle on the product–difference map `1 - s` of `∏ₙ Fₙ`. Countable products in `C`
are assumed to be exact. -/
theorem exists_distinguished_of_eventually_isIso {F : ℕᵒᵖ ⥤ DerivedCategory C} (c : Cone F)
    (h : ∀ i : ℤ, ∃ N, ∀ n, N ≤ n → IsIso ((homologyFunctor C i).map (c.π.app (op n)))) :
    ∃ δ : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ c.pt⟦(1 : ℤ)⟧,
      Triangle.mk (Pi.lift fun n : ℕ ↦ c.π.app (op n)) F.towerDifference δ ∈
        distTriang (DerivedCategory C) := by
  -- compare the vertex with the fibre `P` of the product–difference map
  obtain ⟨P, f, δ, hT⟩ := distinguished_cocone_triangle₁ F.towerDifference
  obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₂ _ hT (Pi.lift fun n : ℕ ↦ c.π.app (op n))
    (F.lift_π_app_towerDifference c)
  dsimp at φ hφ
  have : IsIso φ := (isIso_iff C φ).2 fun i ↦ by
    obtain ⟨N, hN⟩ := h i
    obtain ⟨M, hM⟩ := h (i - 1)
    have : Mono ((homologyFunctor C i).map f) :=
      (HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i (by lia)).2
        ((HomologySequence.epi_homologyMap_mor₂_iff _ hT (i - 1) i (by lia)).1
          (epi_map_towerDifference hM))
    exact isIso_map_of_comp_eq_lift hN hφ.symm (comp_distTriang_mor_zero₁₂ _ hT)
  exact ⟨δ ≫ (inv φ)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (asIso φ) (Iso.refl _) (Iso.refl _) (by simp [← hφ]) (by simp) (by simp))⟩

/-- **Left completeness of the derived category.** If countable products are exact in `C`, every
object `K` of the derived category is the derived limit of its truncations `τ^{≥ -n} K`: it is the
first term of a distinguished triangle on the product–difference map `1 - s` of
`∏ₙ τ^{≥ -n} K`. -/
theorem exists_distinguished_truncGE (K : DerivedCategory C) :
    ∃ δ : (∏ᶜ fun n : ℕ ↦ (truncGETower K).obj (op n)) ⟶ K⟦(1 : ℤ)⟧,
      Triangle.mk (Pi.lift fun n : ℕ ↦ (truncGETowerCone K).π.app (op n))
        (truncGETower K).towerDifference δ ∈ distTriang (DerivedCategory C) :=
  exists_distinguished_of_eventually_isIso (truncGETowerCone K) fun i ↦
    ⟨(-i).toNat, fun n hn ↦ isIso_homologyFunctor_map_truncGEπ_app K (n := -n) (by lia)⟩

end DerivedCategory
