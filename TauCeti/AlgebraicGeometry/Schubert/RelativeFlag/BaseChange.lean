/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Forget

import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski

/-!
# Arbitrary base change of flag bundles

For a quasi-coherent sheaf `E` on a scheme `X` and a morphism `f : Y ⟶ X`, the flag bundle
of `f^* E` with quotient ranks `q : Fin n → ℕ` is the fibre product of `E.flagBundle q` with
`Y` over `X`. The same holds for the Grassmannian, using the one-step flag. Each projection
to a Grassmannian and each forgetful map gives a cartesian square. The list may be empty
or have repeated ranks.

The inverse image of an affine open `U` need not be affine. Over any affine open
`V ≤ f ⁻¹ᵁ U`, the comparison is induced by the base change `Γ(E, U) → Γ(f^* E, V)`.
Shrinking either open preserves this comparison, so it glues along the cover by such pairs.

## Main definitions and results

The following comparison maps belong to `AlgebraicGeometry.Scheme.Hom`.

* `pullbackFlagBundleChartHom` compares the flag schemes of the modules of sections over
  an affine pair. Its description by `IsBaseChange.flagSchemeHom` is
  `pullbackFlagBundleChartHom_eq`. Its effects on the structure map, each projection and
  forgetting steps are `pullbackFlagBundleChartHom_toSpec`,
  `pullbackFlagBundleChartHom_flagSchemeπ` and `pullbackFlagBundleChartHom_flagSchemeForget`.
* `pullbackFlagBundleHom` compares the flag bundles. It agrees with the chart comparison
  by `flagBundleι_pullbackFlagBundleHom`, and `isPullback_pullbackFlagBundleHom` identifies
  the flag bundle of the pullback with the fibre product.
* `pullbackGrassmannianHom`, `grassmannianι_pullbackGrassmannianHom` and
  `isPullback_pullbackGrassmannianHom` give the corresponding comparison for Grassmannians.
* `isPullback_pullbackFlagBundleHom_flagBundleπ` and
  `isPullback_pullbackFlagBundleHom_flagBundleForget` give the cartesian squares for
  projection to any step and for restriction along any monotone map of indices.

## Source

For arbitrary base change see A. Grothendieck and J. Dieudonné, *Éléments de géométrie
algébrique I* (Springer, 1971), (9.9.4.1), p. 398. For forgetting all but a subsequence see
(9.9.8), p. 399. Here the index map may be any monotone map, so steps can also be repeated.

Adapted from `Grassmannians.Refinement.GlobalPullback` in Richard Eager's unpublished Lean
formalization of Grassmannians. The cover by affine pairs follows the comparison for
relative Proj in `TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic`. The pullback argument
over affine opens follows `AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHom`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

open Modules AffineZariskiSite

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
  {n : ℕ} (q : Fin n → ℕ) {U U' : X.affineOpens} {V V' : Y.affineOpens}

/-- The comparison from the flag scheme over the affine open `V` of `Y` to the flag scheme
over the affine open `U` of `X`. -/
def pullbackFlagBundleChartHom (h : V.val ≤ f ⁻¹ᵁ U.val) :
    flagBundleChart ((Modules.pullback f).obj E) q V ⟶ flagBundleChart E q U :=
  letI := (f.appLE U.val V.val h).hom.toAlgebra
  letI := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
  haveI := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
  (f.isBaseChange_pullbackSectionsLE E U.property V.property h (fun _ ↦ rfl)
    ((f.pullbackSectionsLE E U.val V.val h).toLinearMapOfCompHom fun _ _ ↦ rfl)
    (fun _ ↦ by rw [LinearMap.coe_toLinearMapOfCompHom])).flagSchemeHom q

/-- The comparison over an affine pair is the flag scheme morphism induced by pullback of sections,
with scalars acting via `f.appLE`. -/
theorem pullbackFlagBundleChartHom_eq (h : V.val ≤ f ⁻¹ᵁ U.val) :
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    letI := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
    haveI := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
    f.pullbackFlagBundleChartHom E q h =
      (f.isBaseChange_pullbackSectionsLE E U.property V.property h (fun _ ↦ rfl)
        ((f.pullbackSectionsLE E U.val V.val h).toLinearMapOfCompHom fun _ _ ↦ rfl)
        (fun _ ↦ by rw [LinearMap.coe_toLinearMapOfCompHom])).flagSchemeHom q :=
  (rfl)

/-- The flag scheme over `V` is the base change of the flag scheme over `U` along the
morphism of spectra induced by pullback of regular functions. -/
theorem isPullback_pullbackFlagBundleChartHom (h : V.val ≤ f ⁻¹ᵁ U.val) :
    IsPullback (f.pullbackFlagBundleChartHom E q h)
      (flagScheme Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val) q).hom
      (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom
      (Spec.map (f.appLE U.val V.val h)) := by
  let := (f.appLE U.val V.val h).hom.toAlgebra
  let := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
  have := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
  rw [pullbackFlagBundleChartHom_eq]
  have hspec : Spec.algebraMap Γ(X, U.val) Γ(Y, V.val) = Spec.map (f.appLE U.val V.val h) := by
    rw [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  rw [← hspec]
  apply IsBaseChange.isPullback_flagSchemeHom

/-- The comparison of flag schemes lies over the pullback of regular functions. -/
@[reassoc (attr := simp)]
theorem pullbackFlagBundleChartHom_toSpec (h : V.val ≤ f ⁻¹ᵁ U.val) :
    f.pullbackFlagBundleChartHom E q h ≫ (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom =
      (flagScheme Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val) q).hom ≫
        Spec.map (f.appLE U.val V.val h) :=
  (f.isPullback_pullbackFlagBundleChartHom E q h).w

/-- On each step the comparison over an affine pair is the Grassmannian comparison induced
by pulling back sections from `U` to `V`. -/
@[reassoc (attr := simp)]
theorem pullbackFlagBundleChartHom_flagSchemeπ (h : V.val ≤ f ⁻¹ᵁ U.val) (i : Fin n) :
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    letI := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
    haveI := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
    f.pullbackFlagBundleChartHom E q h ≫ flagSchemeπ Γ(X, U.val) Γ(E, U.val) q i =
      flagSchemeπ Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val) q i ≫
        (f.isBaseChange_pullbackSectionsLE E U.property V.property h (fun _ ↦ rfl)
          ((f.pullbackSectionsLE E U.val V.val h).toLinearMapOfCompHom fun _ _ ↦ rfl)
          (fun _ ↦ by rw [LinearMap.coe_toLinearMapOfCompHom])).grassmannianSchemeHom (q i) := by
  let := (f.appLE U.val V.val h).hom.toAlgebra
  let := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
  have := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
  rw [pullbackFlagBundleChartHom_eq, IsBaseChange.flagSchemeHom_π]

/-- Restricting the source chart to a smaller affine open `V'` of `Y` gives the comparison
for `V'` and `U`. -/
@[reassoc (attr := simp)]
theorem flagBundleChartMap_pullbackFlagBundleChartHom (h : V.val ≤ f ⁻¹ᵁ U.val)
    (k : V'.val ≤ V.val) :
    flagBundleChartMap ((Modules.pullback f).obj E) q k ≫ f.pullbackFlagBundleChartHom E q h =
      f.pullbackFlagBundleChartHom E q (k.trans h) := by
  let F := (Modules.pullback f).obj E
  let := (f.appLE U.val V.val h).hom.toAlgebra
  let := (f.appLE U.val V'.val (k.trans h)).hom.toAlgebra
  let := restrictionAlgebra k
  let := Module.compHom Γ(F, V.val) (f.appLE U.val V.val h).hom
  let := Module.compHom Γ(F, V'.val) (f.appLE U.val V'.val (k.trans h)).hom
  let := Modules.restrictionModule F k
  have := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ(F, V.val)
  have := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V'.val) Γ(F, V'.val)
  have := Modules.isScalarTower_restriction F k
  have : IsScalarTower Γ(X, U.val) Γ(Y, V.val) Γ(Y, V'.val) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (f.appLE_map h (homOfLE k).op).symm)
  rw [flagBundleChartMap_eq, pullbackFlagBundleChartHom_eq, pullbackFlagBundleChartHom_eq]
  apply IsBaseChange.flagSchemeHom_comp
  intro s
  rw [Modules.sectionsRestrictionLinearMap_apply, LinearMap.coe_toLinearMapOfCompHom,
    LinearMap.coe_toLinearMapOfCompHom]
  exact f.presheaf_map_pullbackSectionsLE E U.val V.val h (homOfLE k) s

/-- Composing with the inclusion of the chart over `U'` into the chart over `U` gives the
comparison for `V` and the larger affine open `U` of `X`. -/
@[reassoc (attr := simp)]
theorem pullbackFlagBundleChartHom_flagBundleChartMap (h : V.val ≤ f ⁻¹ᵁ U'.val)
    (k : U'.val ≤ U.val) :
    f.pullbackFlagBundleChartHom E q h ≫ flagBundleChartMap E q k =
      f.pullbackFlagBundleChartHom E q (h.trans (Set.preimage_mono k)) := by
  let F := (Modules.pullback f).obj E
  let := (f.appLE U'.val V.val h).hom.toAlgebra
  let := (f.appLE U.val V.val (h.trans (Set.preimage_mono k))).hom.toAlgebra
  let := restrictionAlgebra k
  let := Module.compHom Γ(F, V.val) (f.appLE U'.val V.val h).hom
  let := Module.compHom Γ(F, V.val) (f.appLE U.val V.val (h.trans (Set.preimage_mono k))).hom
  let := Modules.restrictionModule E k
  have := IsScalarTower.of_compHom Γ(X, U'.val) Γ(Y, V.val) Γ(F, V.val)
  have := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ(F, V.val)
  have := Modules.isScalarTower_restriction E k
  have : IsScalarTower Γ(X, U.val) Γ(X, U'.val) Γ(Y, V.val) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (f.map_appLE h (homOfLE k).op).symm)
  rw [flagBundleChartMap_eq, pullbackFlagBundleChartHom_eq, pullbackFlagBundleChartHom_eq]
  apply IsBaseChange.flagSchemeHom_comp
  intro s
  rw [Modules.sectionsRestrictionLinearMap_apply, LinearMap.coe_toLinearMapOfCompHom,
    LinearMap.coe_toLinearMapOfCompHom]
  exact f.pullbackSectionsLE_map E U.val V.val (h.trans (Set.preimage_mono k)) (homOfLE k) h s

/-! ### Gluing along affine pairs -/

private abbrev flagPairCover (F : Y.Modules) [F.IsQuasicoherent] : (F.flagBundle q).OpenCover where
  -- Use the affine pairs with inclusion of opens in both components. The small affine
  -- site's order would instead require a basic open in each component.
  I₀ := {p : Y.affineOpens × X.affineOpens // p.1.val ≤ f ⁻¹ᵁ p.2.val}
  X p := F.flagBundleChart q p.val.1
  f p := F.flagBundleι q p.val.1
  mem₀ := by
    rw [presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨⟨⟨V, U⟩, h⟩, hp⟩ := f.isOpenCover_affinePair.exists_mem (flagBundleToBase F q x)
    -- The site and the ordinary affine opens share an underlying subtype.
    have hx : x ∈ (F.flagBundleι q ⟨V.val, V.property⟩).opensRange := by
      rw [← flagBundleToBase_preimage]
      exact hp
    exact ⟨⟨(V, U), h⟩, hx⟩

private instance (F : Y.Modules) [F.IsQuasicoherent] : (f.flagPairCover q F).LocallyDirected where
  trans h := flagBundleChartMap F q (leOfHom h).1
  trans_id i := flagBundleChartMap_self F q i.val.1
  trans_comp hij hjk := (flagBundleChartMap_comp F q _ _).symm
  w h := flagBundleChartMap_flagBundleι F q _
  directed {i j} x := by
    let a := F.flagBundleι q i.val.1
    let b := F.flagBundleι q j.val.1
    let z := (pullback.fst a b ≫ a) x
    have hab : z ∈ Set.range (pullback.fst a b ≫ a) := ⟨x, rfl⟩
    rw [IsOpenImmersion.range_pullback_to_base_of_left] at hab
    obtain ⟨hi, hj⟩ : z ∈ a.opensRange ∧ z ∈ b.opensRange := hab
    rw [← flagBundleToBase_preimage] at hi hj
    obtain ⟨s, t, hst, hs⟩ := exists_basicOpen_le_affine_inter i.val.1.property
      j.val.1.property (F.flagBundleToBase q z) ⟨hi, hj⟩
    -- Refine in the small affine site, then use the two underlying inclusions.
    let V : Y.AffineZariskiSite := i.val.1
    obtain ⟨k, hk, -, hki, hkj⟩ := f.exists_affinePair_le (i := ⟨(V, i.val.2), i.property⟩)
      (j := ⟨(j.val.1, j.val.2), j.property⟩) (V.basicOpen_le s) ⟨t, hst.symm⟩ hs
    let l : (f.flagPairCover q F).I₀ := ⟨(k.val.1, k.val.2), k.property⟩
    have hli : l ≤ i := ⟨toOpens_mono hki.1, toOpens_mono hki.2⟩
    have hlj : l ≤ j := ⟨toOpens_mono hkj.1, toOpens_mono hkj.2⟩
    have hz : z ∈ (F.flagBundleι q l.val.1).opensRange := by
      rw [← flagBundleToBase_preimage]
      exact hk
    obtain ⟨y, hy⟩ := hz
    refine ⟨l, homOfLE hli, homOfLE hlj, y, ?_⟩
    apply (pullback.fst a b ≫ a).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc, flagBundleChartMap_flagBundleι]
    exact hy
  property_trans h := isOpenImmersion_flagBundleChartMap F q _

private lemma flagPair_compatible
    {i j : (f.flagPairCover q ((Modules.pullback f).obj E)).I₀} (h : i ≤ j) :
    flagBundleChartMap ((Modules.pullback f).obj E) q h.1 ≫
        f.pullbackFlagBundleChartHom E q j.property ≫ E.flagBundleι q j.val.2 =
      f.pullbackFlagBundleChartHom E q i.property ≫ E.flagBundleι q i.val.2 := by
  rw [flagBundleChartMap_pullbackFlagBundleChartHom_assoc,
    ← flagBundleChartMap_flagBundleι E q h.2,
    pullbackFlagBundleChartHom_flagBundleChartMap_assoc]

/-- The flag bundle of the pullback maps to the flag bundle of the original sheaf over `f`. -/
def pullbackFlagBundleHom : ((Modules.pullback f).obj E).flagBundle q ⟶ E.flagBundle q :=
  (f.flagPairCover q ((Modules.pullback f).obj E)).glueMorphismsOfLocallyDirected
    (fun p ↦ f.pullbackFlagBundleChartHom E q p.property ≫ E.flagBundleι q p.val.2)
    fun h ↦ f.flagPair_compatible E q (leOfHom h)

/-- On the chart over `V` the global comparison is the comparison of flag schemes followed
by the inclusion of the chart over `U`. -/
@[reassoc]
theorem flagBundleι_pullbackFlagBundleHom (h : V.val ≤ f ⁻¹ᵁ U.val) :
    flagBundleι ((Modules.pullback f).obj E) q V ≫ f.pullbackFlagBundleHom E q =
      f.pullbackFlagBundleChartHom E q h ≫ E.flagBundleι q U :=
  -- The cover leg at `(V, U, h)` is `flagBundleι` at `V`, and its transition is
  -- `flagBundleChartMap` along inclusion in the first component.
  (f.flagPairCover q ((Modules.pullback f).obj E)).map_glueMorphismsOfLocallyDirected _
    (fun h ↦ f.flagPair_compatible E q (leOfHom h)) ⟨(V, U), h⟩

/-- **Arbitrary base change for flag bundles.** The flag bundle of the pullback is the fibre
product of the flag bundle of `E` with `Y` over `X`. -/
theorem isPullback_pullbackFlagBundleHom :
    IsPullback (flagBundleToBase ((Modules.pullback f).obj E) q)
      (f.pullbackFlagBundleHom E q) f (flagBundleToBase E q) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ f.affinePairCover.openCover fun i ↦ ?_
  obtain ⟨⟨V, U⟩, h⟩ := i
  have hchart := (isPullback_flagBundleι_fromSpec ((Modules.pullback f).obj E) q V).flip
  have H := (f.isPullback_pullbackFlagBundleChartHom E q h).flip.paste_vert
    (isPullback_flagBundleι_fromSpec E q U)
  rw [← f.flagBundleι_pullbackFlagBundleHom E q h,
    IsAffineOpen.SpecMap_appLE_fromSpec f U.property V.property h] at H
  -- Replace the source chart by the canonical pullback along the cover arrow
  -- `V.property.fromSpec`. Its two projections are the legs of `hchart`.
  dsimp only [Scheme.Cover.pullbackHom, Precoverage.ZeroHypercover.pullback₁_toPreZeroHypercover,
    PreZeroHypercover.pullback₁_f, Scheme.AffineOpenCover.openCover_f, affinePairCover_f]
  exact H.of_iso hchart.isoPullback (.refl _) (.refl _) (.refl _)
    ((Category.comp_id _).trans hchart.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans (hchart.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (by simp)

@[reassoc (attr := simp)]
theorem pullbackFlagBundleHom_toBase :
    f.pullbackFlagBundleHom E q ≫ flagBundleToBase E q =
      flagBundleToBase ((Modules.pullback f).obj E) q ≫ f :=
  (f.isPullback_pullbackFlagBundleHom E q).w.symm

/-! ### Forgetting steps -/

variable {m : ℕ} {e : Fin m → Fin n} (he : Monotone e)

/-- Over an affine pair, forgetting after comparison equals comparison after forgetting. -/
@[reassoc (attr := simp)]
theorem pullbackFlagBundleChartHom_flagSchemeForget (h : V.val ≤ f ⁻¹ᵁ U.val) :
    f.pullbackFlagBundleChartHom E q h ≫ (flagSchemeForget Γ(X, U.val) Γ(E, U.val) q he).left =
      (flagSchemeForget Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val) q he).left ≫
        f.pullbackFlagBundleChartHom E (q ∘ e) h := by
  let := (f.appLE U.val V.val h).hom.toAlgebra
  let := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
  have := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
  rw [pullbackFlagBundleChartHom_eq, pullbackFlagBundleChartHom_eq,
    IsBaseChange.flagSchemeHom_comp_flagSchemeForget]

/-- Pullback and forgetting steps commute over arbitrary schemes. -/
@[reassoc (attr := simp)]
theorem pullbackFlagBundleHom_flagBundleForget :
    f.pullbackFlagBundleHom E q ≫ flagBundleForget E q he =
      flagBundleForget ((Modules.pullback f).obj E) q he ≫ f.pullbackFlagBundleHom E (q ∘ e) := by
  refine f.flagBundle_hom_ext_of_affinePairs fun V U h ↦ ?_
  rw [f.flagBundleι_pullbackFlagBundleHom_assoc E q h, flagBundleι_flagBundleForget,
    pullbackFlagBundleChartHom_flagSchemeForget_assoc, flagBundleι_flagBundleForget_assoc,
    f.flagBundleι_pullbackFlagBundleHom E (q ∘ e) h]

/-- The forgetful morphism of flag bundles commutes with arbitrary change of base. -/
theorem isPullback_pullbackFlagBundleHom_flagBundleForget :
    IsPullback (f.pullbackFlagBundleHom E q)
      (flagBundleForget ((Modules.pullback f).obj E) q he)
      (flagBundleForget E q he) (f.pullbackFlagBundleHom E (q ∘ e)) := by
  refine IsPullback.of_bot ?_ (f.pullbackFlagBundleHom_flagBundleForget E q he)
    (f.isPullback_pullbackFlagBundleHom E (q ∘ e)).flip
  rw [flagBundleForget_toBase, flagBundleForget_toBase]
  exact (f.isPullback_pullbackFlagBundleHom E q).flip

/-! ### Projections to Grassmannians -/

/-- The base-change comparison of relative Grassmannians. For one-step flags the projection
to the Grassmannian is an isomorphism, so we can transport the flag comparison along it. -/
def pullbackGrassmannianHom (d : ℕ) :
    ((Modules.pullback f).obj E).grassmannian d ⟶ E.grassmannian d :=
  inv (flagBundleπ ((Modules.pullback f).obj E) (fun _ : Fin 1 ↦ d) 0) ≫
    f.pullbackFlagBundleHom E (fun _ : Fin 1 ↦ d) ≫ E.flagBundleπ (fun _ : Fin 1 ↦ d) 0

/-- Pullback followed by projection to the `i`th step equals projection followed by pullback
of the corresponding Grassmannian. -/
@[reassoc (attr := simp)]
theorem pullbackFlagBundleHom_flagBundleπ (i : Fin n) :
    f.pullbackFlagBundleHom E q ≫ E.flagBundleπ q i =
      flagBundleπ ((Modules.pullback f).obj E) q i ≫ f.pullbackGrassmannianHom E (q i) := by
  let e : Fin 1 → Fin n := fun _ ↦ i
  have h : Monotone e := monotone_const
  rw [← flagBundleForget_flagBundleπ E q h 0, ← flagBundleForget_flagBundleπ
    ((Modules.pullback f).obj E) q h 0, Category.assoc,
    pullbackFlagBundleHom_flagBundleForget_assoc, pullbackGrassmannianHom]
  -- The singleton list `q ∘ e` is constant at `q i`.
  simp only [Function.comp_def, e, IsIso.hom_inv_id_assoc]

/-- **Arbitrary base change for relative Grassmannians.** The relative Grassmannian of
the pullback is the fibre product of the relative Grassmannian of `E` with `Y` over `X`. -/
theorem isPullback_pullbackGrassmannianHom (d : ℕ) :
    IsPullback (grassmannianToBase ((Modules.pullback f).obj E) d)
      (f.pullbackGrassmannianHom E d) f (grassmannianToBase E d) := by
  let r : Fin 1 → ℕ := fun _ ↦ d
  refine (f.isPullback_pullbackFlagBundleHom E r).of_iso
    (asIso (flagBundleπ ((Modules.pullback f).obj E) r 0)) (.refl _)
    (asIso (flagBundleπ E r 0)) (.refl _) ?_ ?_ ?_ ?_
  · simp [r]
  · exact f.pullbackFlagBundleHom_flagBundleπ E r 0
  · simp
  · simp [r]

@[reassoc (attr := simp)]
theorem pullbackGrassmannianHom_toBase (d : ℕ) :
    f.pullbackGrassmannianHom E d ≫ grassmannianToBase E d =
      grassmannianToBase ((Modules.pullback f).obj E) d ≫ f :=
  (f.isPullback_pullbackGrassmannianHom E d).w.symm

/-- The comparison of relative Grassmannians over affine opens is the comparison of the
Grassmannians of the modules of sections induced by pullback from `U` to `V`. -/
@[reassoc]
theorem grassmannianι_pullbackGrassmannianHom (d : ℕ) (h : V.val ≤ f ⁻¹ᵁ U.val) :
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    letI := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
    haveI := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
    grassmannianι ((Modules.pullback f).obj E) d V ≫ f.pullbackGrassmannianHom E d =
      (f.isBaseChange_pullbackSectionsLE E U.property V.property h (fun _ ↦ rfl)
        ((f.pullbackSectionsLE E U.val V.val h).toLinearMapOfCompHom fun _ _ ↦ rfl)
        (fun _ ↦ by rw [LinearMap.coe_toLinearMapOfCompHom])).grassmannianSchemeHom d ≫
        E.grassmannianι d U := by
  let := (f.appLE U.val V.val h).hom.toAlgebra
  let := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
  have := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
  -- The single projection from the flag scheme over `V` is an isomorphism, and after
  -- precomposition we can use the formula for the flag comparison.
  let r : Fin 1 → ℕ := fun _ ↦ d
  rw [← cancel_epi (flagSchemeπ Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val) r 0),
    ← flagBundleι_flagBundleπ_assoc ((Modules.pullback f).obj E) r V 0,
    ← pullbackFlagBundleHom_flagBundleπ, flagBundleι_pullbackFlagBundleHom_assoc f E r h,
    flagBundleι_flagBundleπ, pullbackFlagBundleChartHom_flagSchemeπ_assoc]

/-- Projection to each Grassmannian commutes with arbitrary base change. -/
theorem isPullback_pullbackFlagBundleHom_flagBundleπ (i : Fin n) :
    IsPullback (f.pullbackFlagBundleHom E q)
      (flagBundleπ ((Modules.pullback f).obj E) q i)
      (flagBundleπ E q i) (f.pullbackGrassmannianHom E (q i)) := by
  refine IsPullback.of_bot ?_ (f.pullbackFlagBundleHom_flagBundleπ E q i)
    (f.isPullback_pullbackGrassmannianHom E (q i)).flip
  rw [flagBundleπ_toBase, flagBundleπ_toBase]
  exact (f.isPullback_pullbackFlagBundleHom E q).flip

end AlgebraicGeometry.Scheme.Hom
end
