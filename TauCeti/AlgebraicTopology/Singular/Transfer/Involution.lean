/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coinvariants
public import TauCeti.AlgebraicTopology.Singular.Transfer.Relative
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The transfer exact sequence of a double covering with `ℤ/2` coefficients

Let a group `G` with two elements act on `E` with `p : E ⟶ B` the quotient covering map, and let
`A ⊆ B`. With coefficients in `ℤ/2` the relative transfer and `p_*` form a short exact sequence of
relative singular chains

`0 ⟶ C(B, A) ⟶ C(E, p⁻¹ A) ⟶ C(B, A) ⟶ 0`,

which splits in every degree. Its long exact homology sequence shows that, when the homology of
`(E, p⁻¹ A)` vanishes below degree `n`, every linear form on `Hₙ(E, p⁻¹ A)` which is invariant
under the deck transformation is the composite of `p_*` with a linear form on `Hₙ(B, A)`.

## Main results

* `IsQuotientCoveringMap.exists_comp_singularHomologyMap_eq`: descent of an invariant linear form on
  the homology of the total space.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.G, and the proof of Proposition 2B.6 for the transfer exact sequence with `ℤ/2`
  coefficients.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti.TopCat
open scoped Simplicial

namespace IsQuotientCoveringMap

variable {E B : TopCat.{0}} {p : E ⟶ B} {G : Type*} [Group G] [MulAction G E]
  (hG : IsQuotientCoveringMap p G) (A : Set B) {g : G} (hg : g ≠ 1) (huniv : ∀ x : G, x = 1 ∨ x = g)

local notation "𝔽₂" => ModuleCat.of ℤ (ZMod 2)

/-- The action of `g` on the singular simplices of `E`. -/
private def smulSimplex {n : SimplexCategoryᵒᵖ} (g : G) (τ : (TopCat.toSSet.obj E).obj n) :
    (TopCat.toSSet.obj E).obj n :=
  haveI := hG.toContinuousConstSMul
  (TopCat.toSSet.map (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)).app n τ

/-- A chosen lift of a singular simplex of `B`. -/
private def liftSimplex {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj B).obj n) :
    (TopCat.toSSet.obj E).obj n :=
  (hG.toSSet_map_app_surjective n σ).choose

private theorem map_liftSimplex {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj B).obj n) :
    (TopCat.toSSet.map p).app n (hG.liftSimplex σ) = σ :=
  (hG.toSSet_map_app_surjective n σ).choose_spec

private theorem map_smulSimplex {n : SimplexCategoryᵒᵖ} (g : G)
    (τ : (TopCat.toSSet.obj E).obj n) :
    (TopCat.toSSet.map p).app n (hG.smulSimplex g τ) = (TopCat.toSSet.map p).app n τ :=
  (hG.toSSet_map_app_eq_iff _ _).2 ⟨g, rfl⟩

include huniv in
private theorem eq_liftSimplex_or {n : SimplexCategoryᵒᵖ} (τ : (TopCat.toSSet.obj E).obj n) :
    τ = hG.liftSimplex ((TopCat.toSSet.map p).app n τ) ∨
      τ = hG.smulSimplex g (hG.liftSimplex ((TopCat.toSSet.map p).app n τ)) := by
  obtain ⟨x, hx⟩ := (hG.toSSet_map_app_eq_iff τ (hG.liftSimplex
    ((TopCat.toSSet.map p).app n τ))).1 (hG.map_liftSimplex _).symm
  have := hG.toContinuousConstSMul
  have hτ : hG.smulSimplex x (hG.liftSimplex ((TopCat.toSSet.map p).app n τ)) = τ := hx
  rcases huniv x with rfl | rfl
  · exact Or.inl (hτ.symm.trans (simplexMap_injective (ContinuousMap.ext fun z ↦ one_smul G _)))
  · exact Or.inr hτ.symm

include hg in
private theorem smulSimplex_liftSimplex_ne {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj B).obj n) :
    hG.smulSimplex g (hG.liftSimplex σ) ≠ hG.liftSimplex σ := by
  intro h
  let z : SimplexCategory.toTop.{0}.obj n.unop := Classical.arbitrary _
  have hz := congrArg (fun s ↦ simplexMap s z) h
  exact hg (hG.isCancelSMul.right_cancel _ _ _ (hz.trans (one_smul G _).symm))

/-- The section of `p_*` on absolute chains given by the chosen lifts. -/
private def liftChain (n : ℕ) :
    ((TopCat.toSSet.obj B).chainComplex 𝔽₂).X n ⟶ ((TopCat.toSSet.obj E).chainComplex 𝔽₂).X n :=
  ((TopCat.toSSet.obj B).isColimitChainComplexXCofan 𝔽₂ n).desc
    (Cofan.mk _ fun σ ↦ (TopCat.toSSet.obj E).ιChainComplex (hG.liftSimplex σ))

open Classical in
/-- The retraction of the transfer on absolute chains: a chosen lift goes to `0`, the other lift
to its image. -/
private def dropChain (n : ℕ) :
    ((TopCat.toSSet.obj E).chainComplex 𝔽₂).X n ⟶ ((TopCat.toSSet.obj B).chainComplex 𝔽₂).X n :=
  ((TopCat.toSSet.obj E).isColimitChainComplexXCofan 𝔽₂ n).desc
    (Cofan.mk _ fun τ ↦ if τ = hG.liftSimplex ((TopCat.toSSet.map p).app _ τ) then 0
      else (TopCat.toSSet.obj B).ιChainComplex ((TopCat.toSSet.map p).app _ τ))

private theorem ι_liftChain {n : ℕ} (σ : (TopCat.toSSet.obj B) _⦋n⦌) :
    (TopCat.toSSet.obj B).ιChainComplex σ ≫ hG.liftChain n =
      (TopCat.toSSet.obj E).ιChainComplex (hG.liftSimplex σ) :=
  ((TopCat.toSSet.obj B).isColimitChainComplexXCofan 𝔽₂ n).fac _ ⟨σ⟩

open Classical in
private theorem ι_dropChain {n : ℕ} (τ : (TopCat.toSSet.obj E) _⦋n⦌) :
    (TopCat.toSSet.obj E).ιChainComplex τ ≫ hG.dropChain n =
      if τ = hG.liftSimplex ((TopCat.toSSet.map p).app _ τ) then 0
      else (TopCat.toSSet.obj B).ιChainComplex ((TopCat.toSSet.map p).app _ τ) :=
  ((TopCat.toSSet.obj E).isColimitChainComplexXCofan 𝔽₂ n).fac _ ⟨τ⟩

include hg huniv in
/-- The transfer of a simplex is the sum of its two lifts. -/
private theorem ι_singularTransfer [Finite G] {n : ℕ} (σ : (TopCat.toSSet.obj B) _⦋n⦌) :
    (TopCat.toSSet.obj B).ιChainComplex σ ≫
        (hG.isCoveringMap.singularTransfer hG.finite_fiber 𝔽₂).f n =
      (TopCat.toSSet.obj E).ιChainComplex (hG.liftSimplex σ) +
        (TopCat.toSSet.obj E).ιChainComplex (hG.smulSimplex g (hG.liftSimplex σ)) := by
  classical
  have := Fintype.ofFinite G
  have := hG.toContinuousConstSMul
  have hdeg {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : G → (K ⟶ L)) :
      (∑ x, f x).f n = ∑ x, (f x).f n :=
    map_sum (AddMonoidHom.mk' (fun φ : K ⟶ L ↦ φ.f n) fun _ _ ↦ rfl) f Finset.univ
  have h := congrArg (fun φ ↦ (TopCat.toSSet.obj E).ιChainComplex (hG.liftSimplex σ) ≫
    HomologicalComplex.Hom.f φ n) (hG.chainComplexMap_comp_singularTransfer 𝔽₂)
  simp only [hdeg, Preadditive.comp_sum, HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc,
    map_liftSimplex, SSet.ι_chainComplexMap_f] at h
  refine h.trans ((Fintype.sum_eq_add (1 : G) g hg.symm fun x hx ↦
    absurd (huniv x) (not_or.2 hx)).trans (congrArg (· + _) (congrArg _ ?_)))
  exact simplexMap_injective (ContinuousMap.ext fun z ↦ one_smul G _)

private theorem liftChain_comp_map (n : ℕ) :
    hG.liftChain n ≫ (SSet.chainComplexMap (TopCat.toSSet.map p) 𝔽₂).f n = 𝟙 _ := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [reassoc_of% hG.ι_liftChain σ, SSet.ι_chainComplexMap_f, Category.comp_id,
    hG.map_liftSimplex]

include hg huniv in
private theorem transfer_comp_dropChain [Finite G] (n : ℕ) :
    (hG.isCoveringMap.singularTransfer hG.finite_fiber 𝔽₂).f n ≫ hG.dropChain n = 𝟙 _ := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  have hmap : (TopCat.toSSet.map p).app _ (hG.smulSimplex g (hG.liftSimplex σ)) = σ :=
    (hG.map_smulSimplex g _).trans (hG.map_liftSimplex σ)
  rw [reassoc_of% hG.ι_singularTransfer hg huniv σ, Preadditive.add_comp, hG.ι_dropChain,
    hG.ι_dropChain, hG.map_liftSimplex, hmap, ite_eq_left rfl,
    ite_eq_right (hG.smulSimplex_liftSimplex_ne hg σ), zero_add, Category.comp_id]

private theorem add_self_eq_zero' {N : ModuleCat.{0} ℤ} (f : 𝔽₂ ⟶ N) : f + f = 0 := by
  ext x
  rw [ModuleCat.hom_add, LinearMap.add_apply, ← map_add, CharTwo.add_self_eq_zero, map_zero]
  rfl

include hg huniv in
private theorem map_comp_liftChain_add [Finite G] (n : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map p) 𝔽₂).f n ≫ hG.liftChain n +
      hG.dropChain n ≫ (hG.isCoveringMap.singularTransfer hG.finite_fiber 𝔽₂).f n = 𝟙 _ := by
  classical
  refine SSet.chainComplex_hom_ext fun τ ↦ ?_
  rw [Preadditive.comp_add, SSet.ι_chainComplexMap_f_assoc, hG.ι_liftChain,
    reassoc_of% hG.ι_dropChain τ, Category.comp_id]
  by_cases h : τ = hG.liftSimplex ((TopCat.toSSet.map p).app _ τ)
  · rw [ite_eq_left h, zero_comp, add_zero, ← h]
  · have h' := (hG.eq_liftSimplex_or huniv τ).resolve_left h
    rw [ite_eq_right h, hG.ι_singularTransfer hg huniv, ← h', ← add_assoc,
      add_self_eq_zero', zero_add]

/-- The chains of the chosen lift of a simplex of `A` lie in `p⁻¹ A`, and the retraction of the
transfer carries the chains of `p⁻¹ A` into those of `A`. -/
private theorem comp_liftChain_comp_π (n : ℕ) :
    (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset A)).hom 𝔽₂).f n ≫
      hG.liftChain n ≫ ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ 𝔽₂).f n = 0 := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [SSet.ι_chainComplexMap_f_assoc, comp_zero]
  refine ((reassoc_of% hG.ι_liftChain _) _).trans ?_
  set τ := hG.liftSimplex ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).hom.app _ σ) with hτ
  have hmem : Set.range (TopCat.toSSetObjEquiv _ _ τ) ⊆ p ⁻¹' A := by
    rintro _ ⟨z, rfl⟩
    have h := congrArg (fun s ↦ TopCat.toSSetObjEquiv _ _ s z)
      (hG.map_liftSimplex ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).hom.app _ σ))
    rw [← hτ] at h
    change p (TopCat.toSSetObjEquiv _ _ τ z) ∈ A
    exact h ▸ (TopCat.toSSetObjEquiv _ _ σ z).property
  exact (TopPair.ofSubset (p ⁻¹' A)).ιChainComplex_comp_singularChainComplexπ_eq_zero 𝔽₂ τ
    fun _ hy ↦ ⟨⟨_, hmem hy⟩, rfl⟩

private theorem comp_dropChain_comp_π (n : ℕ) :
    (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' A))).hom 𝔽₂).f n ≫
      hG.dropChain n ≫ ((TopPair.ofSubset A).singularChainComplexπ 𝔽₂).f n = 0 := by
  classical
  refine SSet.chainComplex_hom_ext fun τ ↦ ?_
  rw [SSet.ι_chainComplexMap_f_assoc, comp_zero]
  refine ((reassoc_of% hG.ι_dropChain _) _).trans ?_
  set τ' := (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' A))).hom.app _ τ
  split_ifs
  · exact zero_comp
  refine (TopPair.ofSubset A).ιChainComplex_comp_singularChainComplexπ_eq_zero 𝔽₂ _ ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨⟨_, (TopCat.toSSetObjEquiv _ _ τ z).property⟩, rfl⟩

/-- The relative transfer in degree `n`, on chains of `E` modulo `p⁻¹ A`. -/
private theorem π_comp_pairTransfer [Finite G] (n : ℕ) :
    ((TopPair.ofSubset A).singularChainComplexπ 𝔽₂).f n ≫
        (hG.isCoveringMap.singularPairTransfer hG.finite_fiber A 𝔽₂).f n =
      (hG.isCoveringMap.singularTransfer hG.finite_fiber 𝔽₂).f n ≫
        ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ 𝔽₂).f n := by
  exact HomologicalComplex.congr_hom
    (IsCoveringMap.singularChainComplexπ_comp_singularPairTransfer hG.isCoveringMap
      hG.finite_fiber A 𝔽₂) n

/-- The chosen lifts on relative chains. -/
private def relativeLift (n : ℕ) :
    ((TopPair.ofSubset A).singularChainComplex 𝔽₂).X n ⟶
      ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplex 𝔽₂).X n :=
  ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).isColimitCokernelCoforkChainComplexX 𝔽₂ n).desc
    (CokernelCofork.ofπ (f := (SSet.chainComplexMap
        (TopPair.toSSetPair.obj (TopPair.ofSubset A)).hom 𝔽₂).f n)
      (hG.liftChain n ≫ ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ 𝔽₂).f n)
      (hG.comp_liftChain_comp_π A n))

/-- The retraction of the relative transfer. -/
private def relativeDrop (n : ℕ) :
    ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplex 𝔽₂).X n ⟶
      ((TopPair.ofSubset A).singularChainComplex 𝔽₂).X n :=
  ((TopPair.toSSetPair.obj
      (TopPair.ofSubset (p ⁻¹' A))).isColimitCokernelCoforkChainComplexX 𝔽₂ n).desc
    (CokernelCofork.ofπ (f := (SSet.chainComplexMap
        (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' A))).hom 𝔽₂).f n)
      (hG.dropChain n ≫ ((TopPair.ofSubset A).singularChainComplexπ 𝔽₂).f n)
      (hG.comp_dropChain_comp_π A n))

private theorem π_relativeLift (n : ℕ) :
    ((TopPair.ofSubset A).singularChainComplexπ 𝔽₂).f n ≫ hG.relativeLift A n =
      hG.liftChain n ≫ ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ 𝔽₂).f n :=
  Cofork.IsColimit.π_desc
    ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).isColimitCokernelCoforkChainComplexX 𝔽₂ n)

private theorem π_relativeDrop (n : ℕ) :
    ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ 𝔽₂).f n ≫ hG.relativeDrop A n =
      hG.dropChain n ≫ ((TopPair.ofSubset A).singularChainComplexπ 𝔽₂).f n :=
  Cofork.IsColimit.π_desc ((TopPair.toSSetPair.obj
    (TopPair.ofSubset (p ⁻¹' A))).isColimitCokernelCoforkChainComplexX 𝔽₂ n)

/-- `p_*` on relative chains is induced by `p_*` on absolute chains. -/
private theorem π_comp_map (n : ℕ) :
    ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ 𝔽₂).f n ≫
        (TopPair.singularChainComplexMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) 𝔽₂).f n =
      (SSet.chainComplexMap (TopCat.toSSet.map p) 𝔽₂).f n ≫
        ((TopPair.ofSubset A).singularChainComplexπ 𝔽₂).f n :=
  HomologicalComplex.congr_hom
    (TopPair.singularChainComplexπ_ofSubsetMap_naturality p (Set.mapsTo_preimage p A) 𝔽₂).symm n

/-- Twice the identity of the relative singular chains with `ℤ/2` coefficients vanishes. -/
private theorem id_add_id_singularChainComplex (P : TopPair.{0}) :
    𝟙 (P.singularChainComplex (ModuleCat.of ℤ (ZMod 2))) + 𝟙 _ = 0 := by
  refine (cancel_epi (P.singularChainComplexπ (ModuleCat.of ℤ (ZMod 2)))).1 ?_
  ext m : 1
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [comp_zero, Preadditive.comp_add, Category.comp_id, HomologicalComplex.add_f_apply,
    Preadditive.comp_add, HomologicalComplex.zero_f, comp_zero]
  exact add_self_eq_zero' _

include hg huniv in
/-- The relative transfer followed by `p_*` vanishes, since it is multiplication by `2`. -/
private theorem pairTransfer_comp_map [Finite G] :
    hG.isCoveringMap.singularPairTransfer hG.finite_fiber A 𝔽₂ ≫
      TopPair.singularChainComplexMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) 𝔽₂ = 0 := by
  have h2 : Nat.card G = 2 :=
    (Nat.card_eq_two_iff' (1 : G)).2 ⟨g, hg, fun x hx ↦ (huniv x).resolve_left hx⟩
  rw [hG.isCoveringMap.singularPairTransfer_comp_singularChainComplexMap hG.finite_fiber A 𝔽₂
      fun b ↦ (hG.natCard_fiber b).trans h2, two_nsmul]
  exact id_add_id_singularChainComplex _

include hg huniv in
/-- The chosen lifts and their retraction split the transfer sequence in every degree. -/
private def transferSplitting [Finite G] (n : ℕ) :
    ((ShortComplex.mk _ _ (hG.pairTransfer_comp_map A hg huniv)).map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n)).Splitting where
  r := hG.relativeDrop A n
  s := hG.relativeLift A n
  f_r := by
    refine (cancel_epi (((TopPair.ofSubset A).singularChainComplexπ 𝔽₂).f n)).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hG.relativeDrop A n)
      (hG.π_comp_pairTransfer A n)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hG.π_relativeDrop A n)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hG.transfer_comp_dropChain hg huniv n)).trans ?_)
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  s_g := by
    refine (cancel_epi (((TopPair.ofSubset A).singularChainComplexπ 𝔽₂).f n)).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hG.π_relativeLift A n)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (π_comp_map (p := p) A n)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hG.liftChain_comp_map n)).trans ?_)
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  id := by
    refine (cancel_epi (((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ 𝔽₂).f n)).1 ?_
    have h1 : ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ 𝔽₂).f n ≫
          hG.relativeDrop A n ≫ (hG.isCoveringMap.singularPairTransfer hG.finite_fiber A 𝔽₂).f n =
        (hG.dropChain n ≫ (hG.isCoveringMap.singularTransfer hG.finite_fiber 𝔽₂).f n) ≫
          ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ 𝔽₂).f n := by
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hG.π_relativeDrop A n)).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hG.π_comp_pairTransfer A n)).trans
        (Category.assoc _ _ _).symm)
    have h2 : ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ 𝔽₂).f n ≫
          (TopPair.singularChainComplexMap
            (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) 𝔽₂).f n ≫ hG.relativeLift A n =
        ((SSet.chainComplexMap (TopCat.toSSet.map p) 𝔽₂).f n ≫ hG.liftChain n) ≫
          ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ 𝔽₂).f n := by
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (π_comp_map (p := p) A n)).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hG.π_relativeLift A n)).trans
        (Category.assoc _ _ _).symm)
    refine (Preadditive.comp_add _ _ _ _ _ _).trans ((congrArg₂ (· + ·) h1 h2).trans ?_)
    exact (Preadditive.add_comp _ _ _ _ _ _).symm.trans ((congrArg (· ≫ _)
      ((add_comm _ _).trans (hG.map_comp_liftChain_add hg huniv n))).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- When the homology of the middle term of a short exact sequence `0 ⟶ D ⟶ C ⟶ D ⟶ 0` of chain
complexes vanishes below `n`, the second map is surjective on homology in degree `n`. -/
private theorem epi_homologyMap_of_isZero {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    {t : D ⟶ C} {q : C ⟶ D} {h : t ≫ q = 0} (hS : (ShortComplex.mk t q h).ShortExact) {n : ℕ}
    (hvan : ∀ i < n, IsZero (C.homology i)) : Epi (HomologicalComplex.homologyMap q n) := by
  have hepi : Epi (HomologicalComplex.homologyMap q 0) := by
    have : Epi (q.f 0) := (hS.map_of_exact (HomologicalComplex.eval _ _ 0)).epi_g
    exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (by simp)
  have hbase : ∀ i < n, IsZero (D.homology i) := by
    intro i
    induction i with
    | zero => exact fun hi ↦ IsZero.of_epi (HomologicalComplex.homologyMap q 0) (hvan 0 hi)
    | succ j ih =>
      intro hi
      exact (hS.homology_exact₃ (j + 1) j rfl).isZero_of_both_zeros
        ((hvan (j + 1) hi).eq_of_src _ _) ((ih (by omega)).eq_of_tgt _ _)
  rcases n with _ | m
  · exact hepi
  · exact (hS.homology_exact₃ (m + 1) m rfl).epi_f ((hbase m (by omega)).eq_of_tgt _ _)

/-- For a group `{1, g}`, the transfer of `p_*` of a relative chain is the chain plus its image
under `g`. -/
private theorem map_comp_pairTransfer_eq_add [Finite G] (hg : g ≠ 1)
    (huniv : ∀ x : G, x = 1 ∨ x = g) :
    haveI := hG.toContinuousConstSMul
    TopPair.singularChainComplexMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) 𝔽₂ ≫
        hG.isCoveringMap.singularPairTransfer hG.finite_fiber A 𝔽₂ =
      𝟙 _ + TopPair.singularChainComplexMap (TopPair.ofSubsetMap
        (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) (hG.mapsTo_smul_preimage A g)) 𝔽₂ := by
  classical
  have := hG.toContinuousConstSMul
  have := Fintype.ofFinite G
  have hone : TopPair.singularChainComplexMap (TopPair.ofSubsetMap
      (TopCat.ofHom ⟨((1 : G) • ·), continuous_const_smul (1 : G)⟩)
        (hG.mapsTo_smul_preimage A 1)) 𝔽₂ = 𝟙 _ := by
    have key (f : E ⟶ E) (hf : Set.MapsTo f (p ⁻¹' A) (p ⁻¹' A)) (h : f = 𝟙 E) :
        TopPair.ofSubsetMap f hf = 𝟙 _ := by
      subst h
      exact TopPair.ofSubsetMap_id _
    rw [key _ _ (TopCat.ext fun e ↦ one_smul G e), TopPair.singularChainComplexMap_id]
  refine (hG.singularChainComplexMap_comp_singularPairTransfer A 𝔽₂).trans ?_
  rw [Fintype.sum_eq_add (1 : G) g hg.symm fun x hx ↦ absurd (huniv x) (not_or.2 hx)]
  exact congrArg (· + _) hone

/-- **Descent of invariant linear forms along a double covering.** Let `G = {1, g}` act freely on
`E` with quotient `p : E ⟶ B`, and let `A ⊆ B`. If the homology of `(E, p⁻¹ A)` with `ℤ/2`
coefficients vanishes below degree `n`, every morphism out of `Hₙ(E, p⁻¹ A)` which is invariant
under `g` factors through `p_*`. -/
theorem exists_comp_singularHomologyMap_eq [Finite G] (hg : g ≠ 1)
    (huniv : ∀ x : G, x = 1 ∨ x = g) {n : ℕ}
    (hvan : ∀ i < n, IsZero ((TopPair.ofSubset (p ⁻¹' A)).singularHomology 𝔽₂ i))
    {M : ModuleCat.{0} ℤ} (φ : (TopPair.ofSubset (p ⁻¹' A)).singularHomology 𝔽₂ n ⟶ M)
    (hφ : haveI := hG.toContinuousConstSMul
      TopPair.singularHomologyMap (TopPair.ofSubsetMap
        (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) (hG.mapsTo_smul_preimage A g)) 𝔽₂ n ≫
          φ = φ) :
    ∃ Λ : (TopPair.ofSubset A).singularHomology 𝔽₂ n ⟶ M,
      TopPair.singularHomologyMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) 𝔽₂ n ≫ Λ =
        φ := by
  have := hG.toContinuousConstSMul
  have hS := HomologicalComplex.shortExact_of_degreewise_shortExact
    (ShortComplex.mk _ _ (hG.pairTransfer_comp_map A hg huniv))
    fun m ↦ (hG.transferSplitting A hg huniv m).shortExact
  set t := hG.isCoveringMap.singularPairTransfer hG.finite_fiber A 𝔽₂
  set q := TopPair.singularChainComplexMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) 𝔽₂
  have hsurj : Epi (HomologicalComplex.homologyMap q n) := epi_homologyMap_of_isZero hS hvan
  have htφ : HomologicalComplex.homologyMap t n ≫ φ = 0 := by
    refine (cancel_epi (HomologicalComplex.homologyMap q n)).1 ?_
    rw [comp_zero, ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
      hG.map_comp_pairTransfer_eq_add A hg huniv, HomologicalComplex.homologyMap_add,
      HomologicalComplex.homologyMap_id, Preadditive.add_comp, Category.id_comp]
    refine (congrArg (φ + ·) hφ).trans ?_
    have h := congrArg (HomologicalComplex.homologyMap · n)
      (id_add_id_singularChainComplex (TopPair.ofSubset (p ⁻¹' A)))
    rw [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id,
      HomologicalComplex.homologyMap_zero] at h
    have h' := congrArg (· ≫ φ) h
    simp only [Preadditive.add_comp, Category.id_comp, zero_comp] at h'
    exact h'
  have : Epi (ShortComplex.mk (HomologicalComplex.homologyMap t n)
    (HomologicalComplex.homologyMap q n) (by
      rw [← HomologicalComplex.homologyMap_comp,
        show t ≫ q = 0 from hG.pairTransfer_comp_map A hg huniv,
        HomologicalComplex.homologyMap_zero])).g := hsurj
  exact ⟨(hS.homology_exact₂ n).desc φ htφ, (hS.homology_exact₂ n).g_desc φ htφ⟩

end IsQuotientCoveringMap
