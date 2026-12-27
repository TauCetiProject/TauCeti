/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Product
public import TauCeti.CategoryTheory.Preadditive.Tower.Difference
public import TauCeti.CategoryTheory.Triangulated.TStructure.TruncGETower
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant
import TauCeti.CategoryTheory.Preadditive.Tower.Lim

/-!
# Objects of the derived category as derived limits of their truncations

Let `C` be an abelian category in which countable products exist and are exact. Every object `K` of
the derived category `D(C)` is the derived limit of its truncations `τ^{≥ -n} K`: there is a
distinguished triangle `K ⟶ ∏ₙ τ^{≥ -n} K ⟶ ∏ₙ τ^{≥ -n} K ⟶ K⟦1⟧`, whose second map is the
product–difference map `1 - s` of the tower of truncations
(`CategoryTheory.Functor.towerDifference`).

This is the statement `K ≅ R lim τ^{≥ -n} K`. It is a consequence of the left completeness of `D(C)`
in the sense of Bhatt and Scholze, which says more: that `K ↦ {τ^{≥ -n} K}` is an equivalence from
`D(C)` to its left completion. That equivalence is not a result of this file.

## Main results

* `DerivedCategory.exists_distTriang_towerDifference_truncGETower`: the triangle of the truncations
  `τ^{≥ -n} K`, when countable products in `C` are exact.
* `DerivedCategory.exists_distTriang_towerDifference_of_eventually_isIso`: under the same assumption
  on `C`, the same triangle for a cone with vertex `K` over a tower in `D(C)` whose projections, in
  each cohomological degree, are isomorphisms from some index on.

The assumption holds for sheaves of `R`-modules, for a fixed ring `R`, on a replete topos, by
`TauCeti.countableAB4Star_sheaf`.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015), cf.
  Definition 3.3.1 and Proposition 3.3.3, which proves the equivalence for a replete topos.
* [Stacks: Derived Categories, Definition 13.34.1,
  Tag 08TC](https://stacks.math.columbia.edu/tag/08TC)
-/

public section

noncomputable section

open CategoryTheory Limits Pretriangulated Opposite

universe w v u

namespace DerivedCategory

section Tower

variable {D : Type*} [Category* D] [Preadditive D] [HasLimitsOfShape (Discrete ℕ) D]
  {A : Type*} [Category* A] [Abelian A] [HasLimitsOfShape (Discrete ℕ) A]
  {H : D ⥤ A} [H.Additive] [PreservesLimitsOfShape (Discrete ℕ) H]
  {F : ℕᵒᵖ ⥤ D} {c : Cone F} {N : ℕ}

/-- If the tower `F ⋙ H` is eventually constant, then the image under `H` of the product–difference
map of `F` is an epimorphism. -/
private lemma epi_map_towerDifference (hF : (F ⋙ H).IsEventuallyConstantTo (op N)) :
    Epi (H.map F.towerDifference) := by
  have : IsSplitEpi (F ⋙ H).towerDifference :=
    Functor.isSplitEpi_towerDifference_of_le N
      (fun n hn ↦ (hF.isoMap (homOfLE (Nat.le_add_right n 1)).op ⟨(homOfLE hn).op⟩).inv)
      fun n hn ↦ hF.isoMap_inv_hom_id _ _
  rw [(IsIso.eq_comp_inv _).2 (Functor.map_towerDifference_comp_piComparison H F)]
  infer_instance

/-- Let `f` be killed by the product–difference map of `F` and become a monomorphism under `H`. If
the image of the cone `c` is a limit, then `H` carries each factorization `φ` through `f` of the map
from the vertex to the product to an isomorphism. -/
private lemma isIso_map_of_comp_eq_lift (hc : IsLimit (H.mapCone c))
    {P : D} {φ : c.pt ⟶ P} {f : P ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n)}
    (hφ : φ ≫ f = Pi.lift fun n : ℕ ↦ c.π.app (op n)) (hf : f ≫ F.towerDifference = 0)
    [Mono (H.map f)] : IsIso (H.map φ) := by
  let e := piComparison H fun n : ℕ ↦ F.obj (op n)
  -- the image of the vertex is a kernel of the product–difference map of the image tower
  have hk := Functor.isLimitKernelForkOfIsLimit hc
  have hφe : H.map φ ≫ H.map f ≫ e = Pi.lift fun n : ℕ ↦ (H.mapCone c).π.app (op n) := by
    rw [← H.map_comp_assoc, hφ]
    exact map_lift_piComparison H _ _ _
  have : Mono (Pi.lift fun n : ℕ ↦ (H.mapCone c).π.app (op n)) := mono_of_isLimit_fork hk
  have : Mono (H.map φ) := mono_of_mono_fac hφe
  have hz : (H.map f ≫ e) ≫ (F ⋙ H).towerDifference = 0 := by
    rw [Category.assoc, ← Functor.map_towerDifference_comp_piComparison, ← H.map_comp_assoc, hf]
    simp
  obtain ⟨s, hs⟩ := KernelFork.IsLimit.lift' hk _ hz
  replace hs : s ≫ H.map φ ≫ H.map f ≫ e = H.map f ≫ e := (congrArg (s ≫ ·) hφe).trans hs
  have : IsSplitEpi (H.map φ) := ⟨⟨s, by
    rw [← cancel_mono (H.map f ≫ e), Category.assoc, hs, Category.id_comp]⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end Tower

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]

/-- **Derived limits of eventually constant towers.** Let `c` be a cone over a tower `F` in the
derived category. If in each degree `i` the projections of `c` are isomorphisms on cohomology from
some index on, then the vertex of `c` is the derived limit of the tower: it is the first term of a
distinguished triangle on the product–difference map `1 - s` of `∏ₙ Fₙ`. Countable products in `C`
are assumed to be exact. -/
theorem exists_distTriang_towerDifference_of_eventually_isIso {F : ℕᵒᵖ ⥤ DerivedCategory C}
    (c : Cone F)
    (h : ∀ i : ℤ, ∃ N, ∀ n, N ≤ n → IsIso ((homologyFunctor C i).map (c.π.app (op n)))) :
    ∃ δ : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ c.pt⟦(1 : ℤ)⟧,
      Triangle.mk (Pi.lift fun n : ℕ ↦ c.π.app (op n)) F.towerDifference δ ∈
        distTriang (DerivedCategory C) := by
  have hF (i : ℤ) : ∃ N, (F ⋙ homologyFunctor C i).IsEventuallyConstantTo (op N) ∧
      IsIso (((homologyFunctor C i).mapCone c).π.app (op N)) := by
    obtain ⟨N, hN⟩ := h i
    exact ⟨N, ((homologyFunctor C i).mapCone c).isEventuallyConstantTo
      fun j f ↦ hN j.unop (leOfHom f.unop), hN N le_rfl⟩
  -- compare the vertex with the fibre `P` of the product–difference map
  obtain ⟨P, f, δ, hT⟩ := distinguished_cocone_triangle₁ F.towerDifference
  obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₂ _ hT (Pi.lift fun n : ℕ ↦ c.π.app (op n))
    (F.lift_π_app_towerDifference c)
  dsimp at φ hφ
  have : IsIso φ := (isIso_iff C φ).2 fun i ↦ by
    obtain ⟨N, hN, _⟩ := hF i
    obtain ⟨M, hM, -⟩ := hF (i - 1)
    have : Mono ((homologyFunctor C i).map f) :=
      (HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i (by lia)).2
        ((HomologySequence.epi_homologyMap_mor₂_iff _ hT (i - 1) i (by lia)).1
          (epi_map_towerDifference hM))
    exact isIso_map_of_comp_eq_lift (hN.isLimitOfIsIso _) hφ.symm
      (comp_distTriang_mor_zero₁₂ _ hT)
  exact ⟨δ ≫ (inv φ)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (asIso φ) (Iso.refl _) (Iso.refl _) (by simp [← hφ]) (by simp) (by simp))⟩

/-- **Every object is the derived limit of its truncations.** If countable products are exact in
`C`, every object `K` of the derived category is the derived limit of its truncations `τ^{≥ -n} K`:
it is the first term of a distinguished triangle on the product–difference map `1 - s` of
`∏ₙ τ^{≥ -n} K`. -/
theorem exists_distTriang_towerDifference_truncGETower (K : DerivedCategory C) :
    ∃ δ : (∏ᶜ fun n : ℕ ↦ (TStructure.t.truncGETower K).obj (op n)) ⟶ K⟦(1 : ℤ)⟧,
      Triangle.mk (Pi.lift fun n : ℕ ↦ (TStructure.t.truncGETowerCone K).π.app (op n))
        (TStructure.t.truncGETower K).towerDifference δ ∈ distTriang (DerivedCategory C) :=
  exists_distTriang_towerDifference_of_eventually_isIso (TStructure.t.truncGETowerCone K) fun i ↦
    ⟨(-i).toNat, fun n hn ↦ isIso_homologyFunctor_map_truncGEπ_app K (n := -n) (by lia)⟩

end DerivedCategory
