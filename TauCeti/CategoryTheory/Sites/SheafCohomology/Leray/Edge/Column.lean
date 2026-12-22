/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.ColumnEdge
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Degeneration
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.SpectralSequence

/-!
# The edge map of the Leray spectral sequence onto the column `p = 0`

Let `pb : Sheaf J Ab ⥤ Sheaf K Ab` be an exact functor between categories of abelian sheaves on
sites `(C, J)` and `(D, K)` with right adjoint `pf`, and `c : ℤ_K ≅ pb ℤ_J` an isomorphism of
constant sheaves; for a morphism of sites, `pb = f⁻¹` and `pf = f_*`. For an abelian sheaf `F`
on `(D, K)`, the Leray spectral sequence `E₂^{p,q} = Hᵖ(C, Rᵠ f_* F) ⇒ H^{p+q}(D, F)`
(`CategoryTheory.Functor.leraySpectralSequence`) is first quadrant, so no differential reaches
the column `p = 0`, and in total degree `n` it has the edge map

`Hⁿ(D, F) ↠ E_∞^{0,n} ↪ E₂^{0,n} ≅ H⁰(C, Rⁿ f_* F)`

(Stacks, Lemma 21.14.5 (0732)). This file defines it (`CategoryTheory.Sheaf.H.lerayColumnEdge`) as
the edge map `CategoryTheory.Abelian.SpectralObject.abutmentToFirstPageX` of the Leray spectral
object, read through the identification of the abutment with `Hⁿ(D, F)` and of `E₂^{0,n}` with
`H⁰(C, Rⁿ f_* F)`, and proves that it is natural in `F`. Together with the edge map
`Hⁿ(C, f_* F) ⟶ Hⁿ(D, F)` from the bottom row (`CategoryTheory.Sheaf.H.lerayEdge`), it gives an
exact sequence

`Hⁿ(C, f_* F) ⟶ Hⁿ(D, F) ⟶ H⁰(C, Rⁿ f_* F)`

for `n ≥ 1` as soon as `H^{n-q}(C, R^q f_* F) = 0` for `0 < q < n`
(`CategoryTheory.Sheaf.H.exact_lerayEdge_lerayColumnEdge`). In degree `1` the condition is empty:
the image of `H¹(C, f_* F)` in `H¹(D, F)` is the kernel of `H¹(D, F) ⟶ H⁰(C, R¹ f_* F)`, as in
the five-term exact sequence of the Leray spectral sequence.

## Main declarations

* `CategoryTheory.Sheaf.H.lerayColumnEdge`: the edge map `Hⁿ(D, F) ⟶ H⁰(C, Rⁿ f_* F)`.
* `CategoryTheory.Sheaf.H.lerayColumnEdge_naturality`: naturality in `F`.
* `CategoryTheory.Sheaf.H.exact_lerayEdge_lerayColumnEdge`: exactness of
  `Hⁿ(C, f_* F) ⟶ Hⁿ(D, F) ⟶ H⁰(C, Rⁿ f_* F)` under the vanishing of the terms in between.
* `CategoryTheory.Sheaf.H.lerayColumnEdge_injective`: under the same vanishing, the edge map onto
  the column `p = 0` is injective when `Hⁿ(C, f_* F)` vanishes.

## References

* [Stacks Project, Lemma 21.14.5 (Tag 0732)](https://stacks.math.columbia.edu/tag/0732).
-/

public section

open CategoryTheory Functor DerivedCategory Abelian.SpectralObject ComposableArrows Limits

namespace CategoryTheory.Sheaf.H

open TauCeti.CategoryTheory

universe v w

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{v})]
  [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] [HasExt.{w} (Sheaf K AddCommGrpCat.{v})]
  {pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}}
  [PreservesFiniteLimits pb]
  {pf : Sheaf K AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{v}} [pf.Additive] (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
    pb.obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))

omit [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] [HasExt.{w} (Sheaf K AddCommGrpCat.{v})] in
/-- The Leray spectral object is first quadrant, so `H^m(q + 1 ≤ ⊤)` vanishes for `m ≤ q`: these
are the vanishing conditions of the edge map onto the column `p = 0` in total degree `q`. -/
private lemma isZero_leraySpectralObject_H (F : Sheaf K AddCommGrpCat.{v}) {m q : ℤ} (h : m ≤ q) :
    IsZero (((pf.leraySpectralObject F).H m).obj
      (mk₁ (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤)))) :=
  isZero₂_of_isFirstQuadrant _ _ _ _ _ (WithBotTop.coe_lt_coe.2 (by lia))

/-- **The edge map of the Leray spectral sequence onto the column `p = 0`.** In total degree `n`,
the map `Hⁿ(D, F) ⟶ H⁰(C, Rⁿ f_* F)`: the identification of `Hⁿ(D, F)` with the abutment of the
Leray spectral object, followed by its edge map `abutmentToFirstPageX` to `E₂^{0,n}` and by the
identification of `E₂^{0,n}` with `H⁰(C, Rⁿ f_* F)`. By `abutmentToEInfty_EInftyToFirstPageX`,
the edge map `abutmentToFirstPageX` is the projection onto `E_∞^{0,n}` followed by the embedding
of `E_∞^{0,n}` into `E₂^{0,n}`. -/
noncomputable def lerayColumnEdge (F : Sheaf K AddCommGrpCat.{v}) (n : ℕ) :
    (Sheaf.functorH K n).obj F ⟶ (Sheaf.functorH J 0).obj ((pf.rightDerived n).obj F) :=
  (pf.leraySpectralObjectCohomologyAbutmentIso adj c F n).inv ≫
    (pf.leraySpectralObject F).abutmentToFirstPageX (((0 : ℕ) : ℤ), ((n : ℕ) : ℤ)) n (by simp)
      (isZero_leraySpectralObject_H F (by lia)) (isZero_leraySpectralObject_H F le_rfl) ≫
    (pf.leraySpectralSequenceSecondPageXIso F 0 n).hom

/-- The Leray column edge map is the generic edge map, transported through the abutment and
second-page identifications. -/
lemma lerayColumnEdge_def (F : Sheaf K AddCommGrpCat.{v}) (n : ℕ) :
    lerayColumnEdge adj c F n =
      (pf.leraySpectralObjectCohomologyAbutmentIso adj c F n).inv ≫
        (pf.leraySpectralObject F).abutmentToFirstPageX (((0 : ℕ) : ℤ), ((n : ℕ) : ℤ)) n (by simp)
          (isZero₂_of_isFirstQuadrant _ _ _ _ _ (WithBotTop.coe_lt_coe.2 (by lia)))
          (isZero₂_of_isFirstQuadrant _ _ _ _ _ (WithBotTop.coe_lt_coe.2 (by lia))) ≫
        (pf.leraySpectralSequenceSecondPageXIso F 0 n).hom := (rfl)

/-- **Naturality of the edge map onto the column `p = 0`** in the coefficient sheaf. -/
@[reassoc]
lemma lerayColumnEdge_naturality {F G : Sheaf K AddCommGrpCat.{v}} (φ : F ⟶ G) (n : ℕ) :
    (Sheaf.functorH K n).map φ ≫ lerayColumnEdge adj c G n =
      lerayColumnEdge adj c F n ≫ (Sheaf.functorH J 0).map ((pf.rightDerived n).map φ) := by
  have hab : (Sheaf.functorH K n).map φ ≫
      (pf.leraySpectralObjectCohomologyAbutmentIso adj c G n).inv =
      (pf.leraySpectralObjectCohomologyAbutmentIso adj c F n).inv ≫
        (((leraySpectralObjectFunctor pf).map φ).hom n).app
          (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) := by
    rw [Iso.comp_inv_eq, Category.assoc,
      leraySpectralObjectCohomologyAbutmentIso_hom_naturality, Iso.inv_hom_id_assoc]
  rw [lerayColumnEdge_def, lerayColumnEdge_def, ← Category.assoc ((Sheaf.functorH K n).map φ), hab,
    Category.assoc, abutmentToFirstPageX_naturality_assoc,
    leraySpectralSequenceSecondPageXIso_hom_naturality]
  · simp only [Category.assoc]
  -- the vanishing conditions of the edge map of `F`, as in `lerayColumnEdge`
  exacts [isZero_leraySpectralObject_H F (by lia), isZero_leraySpectralObject_H F le_rfl]

attribute [local instance] isGE_rightDerivedFunctor_obj_singleFunctor_obj in
/-- **Exactness of `Hⁿ(C, f_* F) ⟶ Hⁿ(D, F) ⟶ H⁰(C, Rⁿ f_* F)`.** For `n ≥ 1`, if
`H^{n-q}(C, R^q f_* F)` vanishes for `0 < q < n`, the image of the edge map
`Hⁿ(C, f_* F) ⟶ Hⁿ(D, F)` from the bottom row (`lerayEdge`) is the kernel of the edge map
`Hⁿ(D, F) ⟶ H⁰(C, Rⁿ f_* F)` onto the column `p = 0` (`lerayColumnEdge`). In degree `n = 1` the
vanishing condition is empty. -/
theorem exact_lerayEdge_lerayColumnEdge [pb.Additive] [PreservesFiniteColimits pb]
    (F : Sheaf K AddCommGrpCat.{v}) {n : ℕ}
    (hn : 0 < n)
    (hF : ∀ q : ℕ, 0 < q → q < n → Subsingleton (H ((pf.rightDerived q).obj F) (n - q))) :
    Function.Exact (lerayEdge adj c.hom F n) (lerayColumnEdge adj c F n).hom := by
  have : PreservesLimits pf := adj.rightAdjoint_preservesLimits
  have hn' : ((0 : ℕ) : ℤ) < ((n : ℕ) : ℤ) := by lia
  have h₀ := isZero_leraySpectralObject_H (pf := pf) F (m := (n : ℤ) - 1) (q := n) (by lia)
  have h₁ := isZero_leraySpectralObject_H (pf := pf) F (m := (n : ℤ)) (q := n) le_rfl
  have hF₀ : IsZero ((pf.leraySpectralObject F).abutmentFiltration ((0 : ℕ) : ℤ) n) :=
    isZero_abutmentFiltration _
      (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj _ _ (a := 0) _ _ le_rfl)
  -- the generic exactness, since `E₂^{n-q,q} = H^{n-q}(C, R^q f_* F)` vanishes for `0 < q < n`
  have hgen := (pf.leraySpectralObject F).EInftyToAbutment_abutmentToFirstPageX_exact
    (((0 : ℕ) : ℤ), ((n : ℕ) : ℤ)) n (by simp) h₀ h₁ ((0 : ℕ) : ℤ) hF₀ hn' fun s hs hs' ↦ by
      lift s to ℕ using (by lia) with q
      rw [← Int.natCast_sub (by lia : q ≤ n)]
      exact pf.isZero_leraySpectralSequence_page_two_X F _ q
        (@AddCommGrpCat.isZero_of_subsingleton _ (hF q (by lia) (by lia)))
  -- the bottom edge map is `τ₁ : Hⁿ(C, f_* F) ⟶ E₂^{n,0} ↠ E_∞^{n,0}`, followed by the embedding
  -- of `E_∞^{n,0}` into the abutment and the identification of the abutment (`ofHom_lerayEdge`)
  let τ₁ : (Sheaf.functorH J n).obj (pf.obj F) ⟶
      (pf.leraySpectralObject F).EInfty ((0 : ℕ) : ℤ) n :=
    (Sheaf.functorH J n).map (pf.toRightDerivedZero.app F) ≫
      (pf.leraySpectralSequenceSecondPageXIso F n 0).inv ≫
      (pf.leraySpectralObject F).spectralSequencePageXToEInfty 2 le_rfl
        ((n : ℤ), ((0 : ℕ) : ℤ)) n rfl
        (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj _ _ (a := 0) _ _
          (by simp))
  let B : (Sheaf.functorH J n).obj (pf.obj F) ⟶ (Sheaf.functorH K n).obj F :=
    τ₁ ≫ (pf.leraySpectralObject F).EInftyToAbutment _ n hF₀ ≫
      (pf.leraySpectralObjectCohomologyAbutmentIso adj c F n).hom
  have hB : AddCommGrpCat.ofHom (lerayEdge adj c.hom F n) = B :=
    (ofHom_lerayEdge adj c F n).trans (by simp only [B, τ₁, Category.assoc]; rfl)
  have hz : B ≫ lerayColumnEdge adj c F n = 0 := by
    simp only [B, lerayColumnEdge_def, Category.assoc, Iso.hom_inv_id_assoc,
      EInftyToAbutment_abutmentToFirstPageX_assoc _ (((0 : ℕ) : ℤ), ((n : ℕ) : ℤ)) _ _ _ _ _ _
        hn', zero_comp, comp_zero]
  -- the sequence `Hⁿ(C, f_* F) ⟶ Hⁿ(D, F) ⟶ H⁰(C, Rⁿ f_* F)` maps to the generic sequence
  -- `E_∞^{n,0} ⟶ H^n ⟶ E₂^{0,n}` by the epimorphism `τ₁` and the identifications of the
  -- abutment and of `E₂^{0,n}`
  let ψ : ShortComplex.mk B (lerayColumnEdge adj c F n) hz ⟶
      ShortComplex.mk _ _ ((pf.leraySpectralObject F).EInftyToAbutment_abutmentToFirstPageX
        (((0 : ℕ) : ℤ), ((n : ℕ) : ℤ)) n (by simp) h₀ h₁ ((0 : ℕ) : ℤ) hF₀ hn') :=
    ShortComplex.homMk τ₁ (pf.leraySpectralObjectCohomologyAbutmentIso adj c F n).inv
      (pf.leraySpectralSequenceSecondPageXIso F 0 n).inv
      (by simp only [B, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      (by simp only [lerayColumnEdge_def, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  have : Epi ψ.τ₁ := by simp only [ψ, τ₁, ShortComplex.homMk_τ₁]; infer_instance
  have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (Iso.inv _))
  have : Mono ψ.τ₃ := inferInstanceAs (Mono (Iso.inv _))
  have hS := (ShortComplex.ab_exact_iff_function_exact _).1
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2 hgen)
  rwa [show ⇑(lerayEdge adj c.hom F n) = ⇑(ConcreteCategory.hom B) from
    funext (ConcreteCategory.congr_hom hB)]

/-- **The edge map onto the column `p = 0` is injective when `Hⁿ(C, f_* F)` vanishes.** If
`H^{n-q}(C, R^q f_* F)` vanishes for `0 < q < n` and `Hⁿ(C, f_* F) = 0`, then the edge map
`Hⁿ(D, F) ⟶ H⁰(C, Rⁿ f_* F)` is injective. In degrees `n ≤ 1` only the vanishing of
`Hⁿ(C, f_* F)` is needed. -/
theorem lerayColumnEdge_injective (F : Sheaf K AddCommGrpCat.{v}) {n : ℕ}
    (hF : ∀ q : ℕ, 0 < q → q < n → Subsingleton (H ((pf.rightDerived q).obj F) (n - q)))
    (h : Subsingleton (H (pf.obj F) n)) :
    Function.Injective (lerayColumnEdge adj c F n).hom := by
  have := pb.additive_of_preserves_binary_products
  have := adj.leftAdjoint_preservesColimits
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- in degree zero the edge map `H⁰(C, f_* F) ⟶ H⁰(D, F)` is bijective, so `H⁰(D, F) = 0`
    have : Subsingleton ((functorH K 0).obj F) :=
      (lerayEdge_zero_bijective adj c.hom F).2.subsingleton
    exact Function.injective_of_subsingleton _
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (exact_lerayEdge_lerayColumnEdge adj c F hn hF x).1 hx
    rw [Subsingleton.elim y 0]
    exact map_zero _

end CategoryTheory.Sheaf.H
