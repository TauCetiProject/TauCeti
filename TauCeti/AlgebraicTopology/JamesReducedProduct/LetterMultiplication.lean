/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Homology
import TauCeti.AlgebraicTopology.JamesReducedProduct.Colimit

/-!
# The homology of the James reduced product and multiplication by a letter

Let `X` be a space whose basepoint `x₀` is closed and has a neighbourhood deforming into it, and let
`k` be a commutative ring. Multiplication by a letter is a continuous map
`μ : k(J X × X) → J X`, `(w, x) ↦ w * x`, from the product with its compactly generated topology
(`TauCeti.JamesReducedProduct.mulLetter`). This file shows that every class of positive degree in
the homology of `J X` is of the form `μ_* d`, where `d` vanishes in the homology of the first factor
`J X` (`TauCeti.JamesReducedProduct.map_mulLetter_ker_fst_eq_top`).

The proof climbs the word-length filtration `J_r X`.

* Every class in the homology of `J X` comes from a stage
  (`TauCeti.JamesReducedProduct.exists_singularHomologyMap_subtypeVal_filtration_eq`), because this
  homology is the colimit of that of the stages.
* The homology of `J_(r+1) X` maps onto that of the pair `(J_(r+1) X, J_r X)`, and this remains
  true after taking the product with any space
  (`TauCeti.JamesReducedProduct.epi_singularHomologyπ_prodLeft_filtrationPair`). The products are
  what makes the induction on `r` work, because `(J_(r+2) X, J_(r+1) X)` has the homology of the
  product of `(J_(r+1) X, J_r X)` with `(X, x₀)`.
* So a class of `J_(r+1) X` is the sum of a class of `J_r X` and the image of a class `y` under the
  multiplication `k(J_r X × X) → J_(r+1) X`. The class `y` minus the image of its first component
  under `w ↦ (w, x₀)` vanishes in the first factor, and this changes `μ_* y` by a class of `J_r X`.

## Main declarations

* `TauCeti.JamesReducedProduct.mulLetter`: multiplication by a letter.
* `TauCeti.JamesReducedProduct.exists_singularHomologyMap_subtypeVal_filtration_eq`: homology
  classes come from a stage of the filtration.
* `TauCeti.JamesReducedProduct.epi_singularHomologyπ_prodLeft_filtrationPair`: the homology of a
  stage maps onto its homology relative to the previous stage.
* `TauCeti.JamesReducedProduct.map_mulLetter_ker_fst_eq_top`: classes of positive degree are
  products.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 3.2, 3.C and 4.J.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Set Topology

universe u

namespace TauCeti.JamesReducedProduct

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-! ### Homology classes come from a stage of the filtration -/

/-- **Every homology class of `J X` comes from a stage `J_r X` of the word-length filtration**, when
a neighbourhood of the basepoint deforms into it. -/
theorem exists_singularHomologyMap_subtypeVal_filtration_eq (k : Type u) [Ring k]
    (hN : Nonempty (NeighborhoodDeformation ({x₀} : Set X))) (n : ℕ)
    (c : ((singularChains k).obj (.of (JamesReducedProduct X x₀))).homology n) :
    ∃ r y, ContinuousMap.singularHomologyMap k n (.subtypeVal (filtration X x₀ r)) y = c := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} k)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  exact Concrete.isColimit_exists_rep _
    (isColimitSingularHomologyFiltration X x₀ hN (ModuleCat.of k k) n) c

/-! ### The homology of a stage maps onto the relative homology -/

section Epi

variable (k : Type u) [CommRing k] (h : IsClosed ({x₀} : Set X))
  (hN : Nonempty (NeighborhoodDeformation ({x₀} : Set X)))

include h hN

/-- The induction step from the pair `(J_(r+1) X, J_r X)` to its product with `(X, x₀)`. -/
private theorem epi_singularHomologyπ_prodLeft_filtrationProdPair_of_filtrationPair (r n : ℕ)
    (ih : ∀ Z : TopCat.{u},
      Epi (((filtrationPair X x₀ r).prodLeft Z).singularHomologyπ (ModuleCat.of k k) n))
    (Z : TopCat.{u}) :
    Epi (((filtrationProdPair X x₀ r).prodLeft Z).singularHomologyπ (ModuleCat.of k k) n) := by
  -- the point `x₀` is a retract of `X`
  have hr : (TopPair.ofSubset (X := .of X) {x₀}).map ≫
      TopCat.ofHom (.const X (⟨x₀, rfl⟩ : ({x₀} : Set X))) = 𝟙 _ :=
    TopCat.ext fun x ↦ Subtype.ext x.property.symm
  have hrange : range (filtrationPair X x₀ r).map =
      {w : filtration X x₀ (r + 1) | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ r} :=
    TopPair.range_ofSubset_map
  have key := TopPair.epi_singularHomologyπ_prodLeft_prodSubspace (ModuleCat.of k k)
    (P := filtrationPair X x₀ r) hr
    (hrange ▸ (isClosed_filtration h r).preimage continuous_subtypeVal)
    (hrange ▸ filtrationNeighborhoodDeformation h hN.some r) ih Z
  rwa [TopPair.prodSubspace_ofSubset] at key

/-- The induction step from the pair `(J_(r+1) X, J_r X)` to its compactly generated product with
`(X, x₀)`. -/
private theorem epi_singularHomologyπ_prodLeft_filtrationProdLetterPair_of_filtrationPair (r n : ℕ)
    (ih : ∀ Z : TopCat.{u},
      Epi (((filtrationPair X x₀ r).prodLeft Z).singularHomologyπ (ModuleCat.of k k) n))
    (Z : TopCat.{u}) :
    Epi (((filtrationProdLetterPair X x₀ r).prodLeft Z).singularHomologyπ
      (ModuleCat.of k k) n) := by
  have key := TopPair.epi_singularHomologyπ_prodLeft_generatedBy (ModuleCat.of k k)
    (fun K : CompHaus.{u} ↦ K) (filtrationProdSubspace X x₀ r) Z
    (epi_singularHomologyπ_prodLeft_filtrationProdPair_of_filtrationPair k h hN r n ih Z)
  rw [filtrationProdLetterPair, filtrationProdCounit_eq_ofHom]
  exact key

/-- **The homology of `J_(r+1) X` maps onto its homology relative to `J_r X`**, and this remains
true after taking the product with any space `Z`. -/
theorem epi_singularHomologyπ_prodLeft_filtrationPair (r : ℕ) (Z : TopCat.{u}) (n : ℕ) :
    Epi (((filtrationPair X x₀ r).prodLeft Z).singularHomologyπ (ModuleCat.of k k) n) := by
  induction r generalizing Z with
  | zero =>
    -- `J_0 X` is a point, so it is a retract of `J_1 X`
    let ρ : (filtrationPair X x₀ 0).fst ⟶ (filtrationPair X x₀ 0).snd :=
      TopCat.ofHom (.const _ ⟨⟨1, one_mem_filtration _⟩, one_mem_filtration _⟩)
    have hρ : (filtrationPair X x₀ 0).map ≫ ρ = 𝟙 _ := by
      refine TopCat.ext fun w ↦ Subtype.ext (Subtype.ext ?_)
      have hw : ((w.val : filtration X x₀ (0 + 1)) : JamesReducedProduct X x₀) = 1 := by
        simpa using w.property
      exact hw.symm
    exact (TopPair.singularHomologySplittingOfRetraction _ (Z ◁ ρ)
      ((whiskerLeft_comp _ _ _).symm.trans ((congrArg (Z ◁ ·) hρ).trans (whiskerLeft_id _ _)))
        n).epi_g
  | succ r ih =>
    have := TopPair.isIso_singularHomologyMap_prodLeftMap k (𝟙 Z) (filtrationMulLetterPair X x₀ r)
      (fun _ ↦ inferInstance) (isIso_singularHomologyMap_filtrationMulLetterPair _ h hN r) n
    exact TopPair.epi_singularHomologyπ_of_epi_singularHomologyMap _ _
      (epi_singularHomologyπ_prodLeft_filtrationProdLetterPair_of_filtrationPair k h hN r n ih Z)
      this.epi_of_iso

/-- Every class of `J_(r+1) X` is, relative to `J_r X`, the image of a class under multiplication by
a letter. -/
private theorem exists_singularHomologyπ_filtrationMulLetter_eq (r n : ℕ)
    (c : ((singularChains k).obj (.of (filtration X x₀ (r + 1)))).homology n) :
    ∃ y, (filtrationPair X x₀ r).singularHomologyπ (ModuleCat.of k k) n
      (ContinuousMap.singularHomologyMap k n (filtrationMulLetter X x₀ r) y) =
        (filtrationPair X x₀ r).singularHomologyπ (ModuleCat.of k k) n c := by
  cases r with
  | zero =>
    -- multiplication by a letter is a homeomorphism `k(J_0 X × X) → J_1 X`
    have hmul : IsHomeomorph (filtrationMulLetter X x₀ 0) := by
      refine isHomeomorph_iff_isQuotientMap_injective.2
        ⟨isQuotientMap_filtrationMulLetter h 0, fun z z' hz ↦ ?_⟩
      have h₁ (z : filtrationProdLetter X x₀ 0) :
          ((WithGeneratedByTopology.equiv z).1 : JamesReducedProduct X x₀) = 1 := by
        simpa using (WithGeneratedByTopology.equiv z).1.property
      replace hz := congrArg Subtype.val hz
      rw [coe_filtrationMulLetter, coe_filtrationMulLetter, h₁, h₁, one_mul, one_mul,
        letter_inj] at hz
      exact WithGeneratedByTopology.equiv.injective
        (Prod.ext (Subtype.ext ((h₁ z).trans (h₁ z').symm)) hz)
    exact ⟨ContinuousMap.singularHomologyMap k n hmul.homeomorph.symm.toContinuousMap c,
      congrArg _ (hmul.homeomorph.singularHomologyMap_apply_symm_apply c)⟩
  | succ r =>
    let e : (filtrationProdLetterPair X x₀ r).prodLeft (.of PUnit.{u + 1}) ≅
        filtrationProdLetterPair X x₀ r :=
      TopPair.isoOfHomeomorph (Homeomorph.punitProd _) fun _ ↦ TopPair.mem_range_prodLeft_map
    have h₁ := (TopPair.epi_singularHomologyπ_iff_of_iso (ModuleCat.of k k) e).1
      (epi_singularHomologyπ_prodLeft_filtrationProdLetterPair_of_filtrationPair k h hN r n
        (fun Z ↦ epi_singularHomologyπ_prodLeft_filtrationPair k h hN r Z n) _)
    have h₂ := isIso_singularHomologyMap_filtrationMulLetterPair (ModuleCat.of k k) h hN r n
    obtain ⟨z, hz⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 h₂).2
      ((filtrationPair X x₀ (r + 1)).singularHomologyπ (ModuleCat.of k k) n c)
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 h₁ z
    have h₃ := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality
      (filtrationMulLetterPair X x₀ r) (ModuleCat.of k k) n) y
    rw [TopPair.ofSubsetMap_fst] at h₃
    exact ⟨y, h₃.trans hz⟩

end Epi

/-! ### Multiplication by a letter -/

variable (X x₀) in
/-- The product `k(J X × X)` of the James reduced product and the space of letters, with its
compactly generated topology. -/
abbrev prodLetter : Type u :=
  WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (JamesReducedProduct X x₀ × X)

variable (X x₀) in
/-- The multiplication `(w, x) ↦ w * x` of a word by a letter, as a continuous map
`k(J X × X) → J X`. -/
def mulLetter : C(prodLetter X x₀, JamesReducedProduct X x₀) where
  toFun z := (WithGeneratedByTopology.equiv z).1 * letter (WithGeneratedByTopology.equiv z).2
  continuous_toFun := by
    have h : Continuous (WithGeneratedByTopology.equiv : prodLetter X x₀ → _) :=
      WithGeneratedByTopology.continuous_equiv
    exact JamesReducedProduct.continuous_mul (continuous_fst.comp h)
      (continuous_letter (continuous_snd.comp h))

@[simp]
theorem mulLetter_apply (z : prodLetter X x₀) :
    mulLetter X x₀ z =
      (WithGeneratedByTopology.equiv z).1 * letter (WithGeneratedByTopology.equiv z).2 :=
  (rfl)

open ContinuousMap in
/-- Modulo the images of the classes on `k(J X × X)` which vanish on the first factor,
multiplication by a letter induces the same map on homology as the projection to that factor. -/
private theorem mulLetter_sub_fst_mem (k : Type u) [Ring k] {n : ℕ}
    (z : ((singularChains k).obj (.of (prodLetter X x₀))).homology n) :
    singularHomologyMap k n (mulLetter X x₀) z -
        singularHomologyMap k n (.comp .fst (WithGeneratedByTopology.counit _ _)) z ∈
      (singularHomologyMap k n (.comp .fst (WithGeneratedByTopology.counit _ _) :
        C(prodLetter X x₀, JamesReducedProduct X x₀))).ker.map
          (singularHomologyMap k n (mulLetter X x₀)) := by
  -- `s w = (w, x₀)` is a section of both maps
  let s : C(JamesReducedProduct X x₀, prodLetter X x₀) :=
    (ContinuousMap.prodMk (.id _) (.const _ x₀)).toGeneratedBy _
  let p : C(prodLetter X x₀, JamesReducedProduct X x₀) :=
    .comp .fst (WithGeneratedByTopology.counit _ _)
  have hs (w) : WithGeneratedByTopology.equiv (s w) = (w, x₀) := by simp [s]
  have hps : p.comp s = .id _ := by ext1 w; simp [p, hs]
  have hms : (mulLetter X x₀).comp s = .id _ := by ext1 w; simp [hs]
  refine ⟨z - singularHomologyMap k n s (singularHomologyMap k n p z), LinearMap.mem_ker.2 ?_, ?_⟩
  · rw [map_sub, ← singularHomologyMap_comp p s, hps, singularHomologyMap_id, sub_self]
  · rw [map_sub, ← singularHomologyMap_comp (mulLetter X x₀) s, hms, singularHomologyMap_id]

open ContinuousMap in
/-- The images in `J X` of a class `y` on `k(J_r X × X)` under multiplication by a letter and under
the projection to `J_r X` differ by a product of a class which vanishes on the first factor. -/
private theorem singularHomologyMap_filtrationMulLetter_sub_mem (k : Type u) [Ring k] {r n : ℕ}
    (y : ((singularChains k).obj (.of (filtrationProdLetter X x₀ r))).homology n) :
    singularHomologyMap k n (.subtypeVal (filtration X x₀ (r + 1)))
          (singularHomologyMap k n (filtrationMulLetter X x₀ r) y) -
        singularHomologyMap k n (.subtypeVal (filtration X x₀ r))
          (singularHomologyMap k n (.comp .fst (WithGeneratedByTopology.counit _ _)) y) ∈
      (singularHomologyMap k n (.comp .fst (WithGeneratedByTopology.counit _ _) :
        C(prodLetter X x₀, JamesReducedProduct X x₀))).ker.map
          (singularHomologyMap k n (mulLetter X x₀)) := by
  -- the inclusion `k(J_r X × X) → k(J X × X)`
  let l : C(filtrationProdLetter X x₀ r, prodLetter X x₀) :=
    ((ContinuousMap.prodMap (.subtypeVal (filtration X x₀ r)) (.id X)).comp
      (WithGeneratedByTopology.counit _ _)).toGeneratedBy _
  have hl (w) : WithGeneratedByTopology.equiv (l w) =
      (((WithGeneratedByTopology.equiv w).1 : JamesReducedProduct X x₀),
        (WithGeneratedByTopology.equiv w).2) := by
    simp [l, Prod.map]
  have hfst : (ContinuousMap.fst.comp (WithGeneratedByTopology.counit _ _)).comp l =
      (ContinuousMap.subtypeVal (filtration X x₀ r)).comp
        (.comp .fst (WithGeneratedByTopology.counit _ _)) := by
    ext1 w
    simp [hl]
  have hmul : (mulLetter X x₀).comp l =
      (ContinuousMap.subtypeVal (filtration X x₀ (r + 1))).comp (filtrationMulLetter X x₀ r) := by
    ext1 w
    simp [hl]
  have h := mulLetter_sub_fst_mem k (singularHomologyMap k n l y)
  rwa [← singularHomologyMap_comp, ← singularHomologyMap_comp, hfst, hmul,
    singularHomologyMap_comp, singularHomologyMap_comp] at h

open ContinuousMap in
/-- **Classes of positive degree on `J X` are products**: if the basepoint of `X` is closed and a
neighbourhood of it deforms into it, multiplication by a letter `k(J X × X) → J X` maps the classes
on `k(J X × X)` which vanish on the first factor onto the homology of `J X` in degree `n + 1`. -/
theorem map_mulLetter_ker_fst_eq_top (k : Type u) [CommRing k] (h : IsClosed ({x₀} : Set X))
    (hN : Nonempty (NeighborhoodDeformation ({x₀} : Set X))) (n : ℕ) :
    (singularHomologyMap k (n + 1) (.comp .fst (WithGeneratedByTopology.counit _ _) :
        C(prodLetter X x₀, JamesReducedProduct X x₀))).ker.map
      (singularHomologyMap k (n + 1) (mulLetter X x₀)) = ⊤ := by
  let D : Submodule k
      (((singularChains k).obj (.of (JamesReducedProduct X x₀))).homology (n + 1)) :=
    (singularHomologyMap k (n + 1) (.comp .fst (WithGeneratedByTopology.counit _ _) :
      C(prodLetter X x₀, JamesReducedProduct X x₀))).ker.map
        (singularHomologyMap k (n + 1) (mulLetter X x₀))
  suffices ∀ r c, singularHomologyMap k (n + 1) (.subtypeVal (filtration X x₀ r)) c ∈ D by
    refine Submodule.eq_top_iff'.2 fun c ↦ ?_
    obtain ⟨r, c, rfl⟩ := exists_singularHomologyMap_subtypeVal_filtration_eq k hN (n + 1) c
    exact this r c
  intro r
  induction r with
  | zero =>
    intro c
    -- `J_0 X` is a point
    have : Unique (filtration X x₀ 0) :=
      ⟨⟨⟨1, one_mem_filtration 0⟩⟩, fun w ↦ Subtype.ext (by simpa using w.property)⟩
    have := ModuleCat.subsingleton_of_isZero (isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of k k) (TopCat.of (filtration X x₀ 0)) n.succ_ne_zero)
    rw [show c = 0 from Subsingleton.elim (α := ((singularHomologyFunctor (ModuleCat.{u} k)
      (n + 1)).obj (ModuleCat.of k k)).obj (.of (filtration X x₀ 0))) c 0, map_zero]
    exact D.zero_mem
  | succ r ih =>
    intro c
    -- `c` is the sum of the image of a class `y` under multiplication and a class of `J_r X`
    obtain ⟨y, hy⟩ := exists_singularHomologyπ_filtrationMulLetter_eq k h hN r (n + 1) c
    obtain ⟨c', hc'⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((filtrationPair X x₀ r).singularHomology_exact_space (ModuleCat.of k k) (n + 1))
      (c - singularHomologyMap k (n + 1) (filtrationMulLetter X x₀ r) y)
      ((map_sub _ _ _).trans (sub_eq_zero.2 hy.symm))
    have h₁ : singularHomologyMap k (n + 1) (.subtypeVal (filtration X x₀ (r + 1)))
        (c - singularHomologyMap k (n + 1) (filtrationMulLetter X x₀ r) y) ∈ D := by
      let ρ : C({w : filtration X x₀ (r + 1) | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ r},
        filtration X x₀ r) := ⟨fun w ↦ ⟨w.val, w.property⟩, by fun_prop⟩
      refine mem_of_eq_of_mem ?_ (ih (singularHomologyMap k (n + 1) ρ c'))
      -- both sides are the image of `c'` under the inclusion of `J_r X` in `J X`
      exact (congrArg _ hc'.symm).trans <|
        (singularHomologyMap_comp (.subtypeVal (filtration X x₀ (r + 1))) (.subtypeVal _) c').symm
          |>.trans (singularHomologyMap_comp (.subtypeVal (filtration X x₀ r)) ρ c')
    have h₂ := singularHomologyMap_filtrationMulLetter_sub_mem k y
    have h₃ := D.add_mem h₁ (D.add_mem h₂ (ih (singularHomologyMap k (n + 1)
      (.comp .fst (WithGeneratedByTopology.counit _ _)) y)))
    rwa [sub_add_cancel, ← map_add, sub_add_cancel] at h₃

end TauCeti.JamesReducedProduct
