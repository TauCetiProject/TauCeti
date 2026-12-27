/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.StructurePresheaf
public import TauCeti.Topology.Category.TopCommRingCat.Sheaf

import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sections of `𝒪_𝒳` over the image of a wandering open

Let `q : 𝒴 → 𝒳 = 𝒴 / φ^ℤ` be the projection onto the Frobenius orbit space, and let `𝒪_𝒳` be its
structure presheaf, whose sections over `U ⊆ 𝒳` are the Frobenius-invariant sections of `𝒪_𝒴`
over `q⁻¹U` (`TauCeti.FarguesFontaine.spaXPresheaf`). An open `V ⊆ 𝒴` *wanders* when it meets none
of its nontrivial integer Frobenius translates `φ⁻ᵏ V`; the Frobenius windows `U_n` and `V_n`, and
hence all their open subsets, wander. This file shows that over the image of a wandering open,
`𝒪_𝒳` is computed by `𝒪_𝒴`:

```text
𝒪_𝒳(q V) ≅ 𝒪_𝒴(V),
```

as complete separated topological rings, by restriction, provided `𝒪_𝒴` is a sheaf. The preimage
`q⁻¹(q V)` is the disjoint union of the translates `φ⁻ᵏ V`
(`TauCeti.FarguesFontaine.quotientMap_preimage_image` and
`TauCeti.FarguesFontaine.pairwise_disjoint_preimage_zpow`), and Frobenius carries the sections over
one translate isomorphically onto those over the next. So a Frobenius-invariant section over
`q⁻¹(q V)` is determined by its restriction to `V`, and every section over `V` is such a
restriction, glued from its Frobenius transports to the translates. The topologies agree because
the topology of a sheaf of topological rings is induced from the product over a cover
(`TauCeti.TopCommRingCat.isInducing_restrictionMap_of_isSheafFor`).

Together with the open embeddings of the windows into `𝒳`, this identifies the restriction of
`𝒪_𝒳` to the image of a window with the restriction of `𝒪_𝒴` to the window, on sections.

## Main definitions

* `TauCeti.FarguesFontaine.spaXPresheafRestrict` : the restriction `𝒪_𝒳(q V) → 𝒪_𝒴(V)`.
* `TauCeti.FarguesFontaine.spaXRingSheafRestrict` and
  `TauCeti.FarguesFontaine.pushforwardSpaYRingSheafRestrict` : the restrictions to `𝒪_𝒴(V)` from the
  sections over `q V` of the sheaves of rings `spaXRingSheaf` and `pushforwardSpaYRingSheaf`.

## Main results

* `TauCeti.FarguesFontaine.isIso_spaXPresheafRestrict` : for a wandering open `V`, restriction
  `𝒪_𝒳(q V) → 𝒪_𝒴(V)` is an isomorphism of complete separated topological rings when `𝒪_𝒴` is a
  sheaf.
* `TauCeti.FarguesFontaine.isIso_spaXPresheafRestrict_of_subset_windowU` and its `V` analogue :
  the same for every open subset of a Frobenius window.
* `TauCeti.FarguesFontaine.exists_isUnit_pushforwardSpaYPresheafFrobenius_eq_mul` : for a wandering
  open `V` and a unit `c` of `𝒪_𝒳(q V)` there is a unit `u` of `𝒪_𝒴(q⁻¹(q V))` with `φ u = c * u`
  that restricts to `1` on `V`, when `𝒪_𝒴` is a sheaf.

## References

* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017 notes, §3.1.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Chapter 1.
-/

public section

noncomputable section

universe v

namespace TauCeti.FarguesFontaine

open CategoryTheory CategoryTheory.Limits Opposite _root_.TopologicalSpace Topology
open TauCeti.Huber TauCeti.ValuationSpectrum _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R] [TopologicalSpace (WittVector p R)]
  [CharP R p] [PerfectRing R p] {ϖ : R}

/-! ### Frobenius translates -/

section Translate

variable (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))

/-- The integer Frobenius translate `φ⁻ᵏ V = {v | φᵏ v ∈ V}` of an open `V ⊆ 𝒴`. -/
private def translate (V : Opens (spaY p ϖ)) (k : ℤ) : Opens (spaY p ϖ) :=
  ⟨⇑(frobeniusHomeomorph hI ^ k) ⁻¹' V, (frobeniusHomeomorph hI ^ k).continuous.isOpen_preimage _
    V.isOpen⟩

private theorem translate_zero (V : Opens (spaY p ϖ)) : translate hI V 0 = V :=
  Opens.ext <| Set.ext fun v ↦ by simp [translate, Homeomorph.one_apply]

private theorem translate_add_one (V : Opens (spaY p ϖ)) (k : ℤ) :
    translate hI V (k + 1) = (Opens.map (frobeniusTopHom hI)).obj (translate hI V k) :=
  Opens.ext <| by
    rw [Opens.map_coe]
    ext v
    simp [translate, zpow_add_one, Homeomorph.mul_apply]

/-- The image `q V` of an open `V ⊆ 𝒴` in `𝒳`, an open since `q` is an open map. -/
private abbrev quotientImage (V : Opens (spaY p ϖ)) : Opens (spaX hI) :=
  (IsOpenMap.functor (f := quotientTopHom hI) (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V

/-- The open subset `q⁻¹(q V)` of `𝒴`, over which the sections of `𝒪_𝒳` on `q V` live. -/
private abbrev saturation (V : Opens (spaY p ϖ)) : Opens (spaY p ϖ) :=
  (Opens.map (quotientTopHom hI)).obj (quotientImage hI V)

private theorem translate_le_saturation (V : Opens (spaY p ϖ)) (k : ℤ) :
    translate hI V k ≤ saturation hI V := fun v hv ↦ ⟨_, hv, quotientMap_zpow hI k v⟩

private theorem saturation_le_iSup_translate (V : Opens (spaY p ϖ)) :
    saturation hI V ≤ ⨆ k, translate hI V k := fun v hv ↦ by
  have : v ∈ quotientMap hI ⁻¹' (quotientMap hI '' V) := hv
  rw [quotientMap_preimage_image] at this
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp this
  exact Opens.mem_iSup.mpr ⟨k, hk⟩

private theorem le_saturation (V : Opens (spaY p ϖ)) : V ≤ saturation hI V :=
  fun v hv ↦ ⟨v, hv, rfl⟩

end Translate

/-! ### Sections over a wandering open -/

section Wandering

variable [IsTopologicalRing (WittVector p R)] (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))

/-- Restriction from `q⁻¹(q V)` to a Frobenius translate of `V`. -/
private abbrev restrictTranslate (V : Opens (spaY p ϖ)) (k : ℤ) :
    (spaYPresheaf P ϖ).obj (op (saturation hI V)) ⟶
      (spaYPresheaf P ϖ).obj (op (translate hI V k)) :=
  (spaYPresheaf P ϖ).map (homOfLE (translate_le_saturation hI V k)).op

/-- Frobenius identifies the sections over consecutive translates of `V`. -/
private def stepIso (V : Opens (spaY p ϖ)) (k l : ℤ) (hkl : l = k + 1) :
    (spaYPresheaf P ϖ).obj (op (translate hI V k)) ≅
      (spaYPresheaf P ϖ).obj (op (translate hI V l)) :=
  asIso ((spaYPresheafFrobenius P hI).app (op (translate hI V k))) ≪≫
    (spaYPresheaf P ϖ).mapIso (eqToIso (congrArg op (hkl ▸ translate_add_one hI V k).symm))

/-- **Frobenius on `q⁻¹(q V)` shifts the translates of `V`**: restricting the Frobenius image of a
section to `φ⁻ˡ V` is applying Frobenius to its restriction to `φ⁻ᵏ V`, for `l = k + 1`. -/
private theorem pushforwardSpaYPresheafFrobenius_comp_restrictTranslate (V : Opens (spaY p ϖ))
    (k l : ℤ) (hkl : l = k + 1) :
    (pushforwardSpaYPresheafFrobenius P hI).app
        (op (quotientImage hI V)) ≫
        restrictTranslate P hI V l =
      restrictTranslate P hI V k ≫ (stepIso P hI V k l hkl).hom := by
  rw [pushforwardSpaYPresheafFrobenius_app, stepIso, Iso.trans_hom, asIso_hom, ← Category.assoc,
    restrictTranslate, (spaYPresheafFrobenius P hI).naturality]
  simp only [Category.assoc, TopCat.Presheaf.pushforward_obj_map, Functor.mapIso_hom,
    ← Functor.map_comp]
  congr 2

/-- The composite of the Frobenius steps, identifying the sections over `V` with those over its
`k`-th Frobenius translate. -/
private def translateIso (V : Opens (spaY p ϖ)) (k : ℤ) :
    (spaYPresheaf P ϖ).obj (op V) ≅ (spaYPresheaf P ϖ).obj (op (translate hI V k)) :=
  Int.inductionOn' (motive := fun k ↦
      (spaYPresheaf P ϖ).obj (op V) ≅ (spaYPresheaf P ϖ).obj (op (translate hI V k))) k 0
    ((spaYPresheaf P ϖ).mapIso (eqToIso (congrArg op (translate_zero hI V).symm)))
    (fun k _ e ↦ e ≪≫ stepIso P hI V k (k + 1) rfl)
    (fun k _ e ↦ e ≪≫ (stepIso P hI V (k - 1) k (by omega)).symm)

private theorem translateIso_zero (V : Opens (spaY p ϖ)) :
    translateIso P hI V 0 =
      (spaYPresheaf P ϖ).mapIso (eqToIso (congrArg op (translate_zero hI V).symm)) :=
  Int.inductionOn'_self

private theorem translateIso_add_one (V : Opens (spaY p ϖ)) (k l : ℤ) (hkl : l = k + 1) :
    translateIso P hI V l = translateIso P hI V k ≪≫ stepIso P hI V k l hkl := by
  rcases le_or_gt 0 k with hk | hk
  · subst hkl
    exact Int.inductionOn'_add_one hk
  · obtain rfl : k = l - 1 := by omega
    have h : translateIso P hI V (l - 1) =
        translateIso P hI V l ≪≫ (stepIso P hI V (l - 1) l (by omega)).symm :=
      Int.inductionOn'_sub_one (by omega)
    rw [h, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- **An invariant section is determined by its restriction to `V`**: its restriction to each
Frobenius translate of `V` is the Frobenius transport of its restriction to `V`. -/
private theorem spaXPresheafι_app_comp_restrictTranslate (V : Opens (spaY p ϖ)) (k : ℤ) :
    (spaXPresheafι P hI).app
        (op (quotientImage hI V)) ≫
        restrictTranslate P hI V k =
      (spaXPresheafι P hI).app
          (op (quotientImage hI V)) ≫
        (spaYPresheaf P ϖ).map (homOfLE (le_saturation hI V)).op ≫ (translateIso P hI V k).hom := by
  -- invariant sections are moved one translate along by Frobenius
  have hstep (k l : ℤ) (hkl : l = k + 1) : (spaXPresheafι P hI).app (op (quotientImage hI V)) ≫
      restrictTranslate P hI V l = (spaXPresheafι P hI).app (op (quotientImage hI V)) ≫
        restrictTranslate P hI V k ≫ (stepIso P hI V k l hkl).hom := by
    rw [← pushforwardSpaYPresheafFrobenius_comp_restrictTranslate, ← Category.assoc,
      ← NatTrans.comp_app, spaXPresheafι_comp_pushforwardSpaYPresheafFrobenius]
  induction k using Int.induction_on with
  | zero =>
    rw [translateIso_zero, Functor.mapIso_hom, eqToIso.hom, ← Functor.map_comp]
    congr 2
  | succ k ih =>
    rw [hstep k (k + 1) rfl, reassoc_of% ih, translateIso_add_one P hI V k (k + 1) rfl,
      Iso.trans_hom]
  | pred k ih =>
    rw [← cancel_mono (stepIso P hI V (-k - 1) (-k) (by omega)).hom, Category.assoc,
      ← hstep, ih, Category.assoc, Category.assoc, ← Iso.trans_hom,
      ← translateIso_add_one]

/-- When `𝒪_𝒴` is a sheaf, the sections over `q⁻¹(q V)` carry the topology induced by their
restrictions to the Frobenius translates of `V`, which cover `q⁻¹(q V)`. -/
private theorem isInducing_restrictTranslate (h : (spaYPresheaf P ϖ).IsSheaf)
    (V : Opens (spaY p ϖ)) :
    IsInducing fun (s : (spaYPresheaf P ϖ).obj (op (saturation hI V))) (k : ℤ) ↦
      (restrictTranslate P hI V k).hom.val s := by
  have hO : Presheaf.IsSheaf (Opens.grothendieckTopology _)
      (spaYPresheaf P ϖ ⋙ TopCommRingCat.isCompleteSeparated.ι) :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ h
  let S := Sieve.ofArrows (translate hI V) fun k ↦ homOfLE (translate_le_saturation hI V k)
  have hS : S ∈ Opens.grothendieckTopology _ (saturation hI V) := fun v hv ↦ by
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (saturation_le_iSup_translate hI V hv)
    exact ⟨_, homOfLE (translate_le_saturation hI V k), Sieve.ofArrows_mk _ _ k, hk⟩
  exact (TopCommRingCat.isInducing_restrictionMap_ofArrows_iff _ _ _).mp
    (TopCommRingCat.isInducing_restrictionMap_of_isSheafFor _ S.arrows fun E ↦ hO E S hS)

/-- The sheaf of sets underlying `𝒪_𝒴`. -/
private abbrev spaYTypeSheaf (h : (spaYPresheaf P ϖ).IsSheaf) :
    TopCat.Sheaf (Type v) (TopCat.of (spaY p ϖ)) :=
  ⟨(spaYPresheaf P ϖ ⋙ TopCommRingCat.isCompleteSeparated.ι) ⋙ forget _root_.TopCommRingCat,
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ (Presheaf.isSheaf_comp_of_isSheaf _ _ _ h)⟩

/-- When `𝒪_𝒴` is a sheaf, sections over `q⁻¹(q V)` agree as soon as they agree on the Frobenius
translates of `V`, which cover `q⁻¹(q V)`. -/
private theorem restrictTranslate_ext (h : (spaYPresheaf P ϖ).IsSheaf) {V : Opens (spaY p ϖ)}
    {s t : (spaYPresheaf P ϖ).obj (op (saturation hI V))}
    (hst : ∀ k, (restrictTranslate P hI V k).hom.val s = (restrictTranslate P hI V k).hom.val t) :
    s = t := by
  -- the restriction maps of `spaYTypeSheaf` are those of `𝒪_𝒴`
  exact (spaYTypeSheaf P h).eq_of_locally_eq' (translate hI V) (saturation hI V)
    (fun k ↦ homOfLE (translate_le_saturation hI V k)) (saturation_le_iSup_translate hI V) _ _ hst

/-- When `𝒪_𝒴` is a sheaf and `V` wanders, every family of sections over the Frobenius translates of
`V` glues to a section over `q⁻¹(q V)`, as the translates are disjoint. -/
private theorem exists_restrictTranslate_eq (h : (spaYPresheaf P ϖ).IsSheaf)
    {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V)
    (sf : ∀ k, (spaYPresheaf P ϖ).obj (op (translate hI V k))) :
    ∃ s, ∀ k, (restrictTranslate P hI V k).hom.val s = sf k := by
  let G := spaYTypeSheaf P h
  have hcompat : TopCat.Presheaf.IsCompatible G.obj (translate hI V) sf := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · congr 3
    -- distinct translates are disjoint, and a sheaf has a single section over `⊥`
    have hbot : translate hI V i ⊓ translate hI V j ≤ ⨆ e : Empty, Empty.elim e := by
      rw [iSup_of_empty, le_bot_iff]
      exact Opens.ext
        (Set.disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_preimage_zpow hI hV hij))
    exact G.eq_of_locally_eq' (fun e : Empty ↦ Empty.elim e) _ (fun e ↦ e.elim) hbot _ _
      fun e ↦ e.elim
  obtain ⟨s, hs, -⟩ := G.existsUnique_gluing' (translate hI V) (saturation hI V)
    (fun k ↦ homOfLE (translate_le_saturation hI V k)) (saturation_le_iSup_translate hI V) sf
    hcompat
  -- `G` is the presheaf of sets underlying `𝒪_𝒴`, so its restriction maps are those of `𝒪_𝒴`
  exact ⟨s, hs⟩

/-- Restriction to `V` factors through restriction to the translate `φ⁰ V`. -/
private theorem map_homOfLE_le_saturation (V : Opens (spaY p ϖ)) :
    (spaYPresheaf P ϖ).map (homOfLE (le_saturation hI V)).op = restrictTranslate P hI V 0 ≫
      (spaYPresheaf P ϖ).map (eqToHom (congrArg op (translate_zero hI V))) := by
  rw [← Functor.map_comp]
  congr 2

/-- **Gluing the Frobenius transports.** When `𝒪_𝒴` is a sheaf and `V` wanders, every section `y`
over `V` is the restriction of a Frobenius-invariant section over `q⁻¹(q V)`: its Frobenius
transports to the translates of `V` are compatible, as the translates are disjoint, and glue to an
invariant section. -/
private theorem exists_spaXPresheafι_app_comp_eq (h : (spaYPresheaf P ϖ).IsSheaf)
    {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V)
    (y : (spaYPresheaf P ϖ).obj (op V)) :
    ∃ x, ((spaXPresheafι P hI).app (op (quotientImage hI V)) ≫
      (spaYPresheaf P ϖ).map (homOfLE (le_saturation hI V)).op).hom.val x = y := by
  obtain ⟨s, hs⟩ := exists_restrictTranslate_eq P hI h hV
    fun k ↦ (translateIso P hI V k).hom.hom.val y
  -- the glued section is Frobenius-invariant, as Frobenius shifts the transports
  have hinv : ((pushforwardSpaYPresheafFrobenius P hI).app (op (quotientImage hI V))).hom.val s =
      s := by
    refine restrictTranslate_ext P hI h fun l ↦ ?_
    have hstep := congrArg (fun m ↦ m.hom.val s)
      (pushforwardSpaYPresheafFrobenius_comp_restrictTranslate P hI V (l - 1) l (by omega))
    have hτ := congrArg (fun e ↦ e.hom.hom.val y) (translateIso_add_one P hI V (l - 1) l (by omega))
    exact hstep.trans <| (congrArg (stepIso P hI V (l - 1) l (by omega)).hom.hom.val
      (hs (l - 1))).trans <| hτ.symm.trans (hs l).symm
  obtain ⟨x, hx⟩ : s ∈ Set.range ((spaXPresheafι P hI).app (op (quotientImage hI V))).hom.val := by
    rw [range_spaXPresheafι_app]
    exact hinv
  refine ⟨x, ?_⟩
  -- restricting to `V = φ⁰ V` recovers `y`
  have e₁ : ((spaYPresheaf P ϖ).mapIso (eqToIso (congrArg op (translate_zero hI V).symm))).hom ≫
      (spaYPresheaf P ϖ).map (eqToHom (congrArg op (translate_zero hI V))) = 𝟙 _ := by
    rw [Functor.mapIso_hom, eqToIso.hom, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id]
  rw [map_homOfLE_le_saturation, ← Category.assoc]
  -- the composite is evaluated one map at a time
  calc ((spaYPresheaf P ϖ).map (eqToHom (congrArg op (translate_zero hI V)))).hom.val
        ((restrictTranslate P hI V 0).hom.val
          (((spaXPresheafι P hI).app (op (quotientImage hI V))).hom.val x)) = _ :=
        by rw [hx, hs 0]; dsimp only; rw [translateIso_zero]; rfl
    _ = y := congrArg (fun m ↦ m.hom.val y) e₁

/-- **Eigenunits over the image of a wandering open.** Suppose that `𝒪_𝒴` is a sheaf, let `V ⊆ 𝒴` be
an open set meeting none of its nontrivial integer Frobenius translates, and let `c` be a unit of
`𝒪_𝒳(q V)`. Then there is a unit `u` of `𝒪_𝒴(q⁻¹(q V))` with `φ u = c * u` that restricts to `1` on
`V`: on the translate `φ⁻ᵏ V` it is `c⁻ᵏ`. -/
theorem exists_isUnit_pushforwardSpaYPresheafFrobenius_eq_mul (h : (spaYPresheaf P ϖ).IsSheaf)
    {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V)
    {c : ((spaXPresheaf P hI).obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))).obj} (hc : IsUnit c) :
    ∃ u : (((TopCat.Presheaf.pushforward _ (quotientTopHom hI)).obj (spaYPresheaf P ϖ)).obj
        (op ((IsOpenMap.functor (f := quotientTopHom hI)
          (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))).obj, IsUnit u ∧
      ((pushforwardSpaYPresheafFrobenius P hI).app _).hom.val u =
        ((spaXPresheafι P hI).app _).hom.val c * u ∧
      ((spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
        (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op).hom.val u = 1 := by
  obtain ⟨c, rfl⟩ := hc
  -- by definition the sections of `q_* 𝒪_𝒴` over `q V` are the ring `𝒪_𝒴(q⁻¹(q V))`
  let φ : ((spaYPresheaf P ϖ).obj (op (saturation hI V))).obj →+*
      ((spaYPresheaf P ϖ).obj (op (saturation hI V))).obj :=
    ((pushforwardSpaYPresheafFrobenius P hI).app (op (quotientImage hI V))).hom.val
  let r (k : ℤ) := (restrictTranslate P hI V k).hom.val
  -- `a` is the image of `c` in `𝒪_𝒴(q⁻¹(q V))`, a unit fixed by Frobenius with all its powers
  let a : ((spaYPresheaf P ϖ).obj (op (saturation hI V))).objˣ := Units.map
    ((spaXPresheafι P hI).app (op (quotientImage hI V))).hom.val.toMonoidHom c
  -- here and below a composite of morphisms of topological rings is evaluated one map at a time,
  -- and `Units.map` on underlying elements, both by definition
  have ha : Units.map φ.toMonoidHom a = a := Units.ext <| congrArg
    (fun m ↦ (m.app (op (quotientImage hI V))).hom.val c)
    (spaXPresheafι_comp_pushforwardSpaYPresheafFrobenius P hI)
  have ha' (m : ℤ) : φ ↑(a ^ m) = ↑(a ^ m) := by
    simpa [-map_zpow] using congrArg Units.val ((map_zpow (Units.map φ.toMonoidHom) a m).trans
      (congrArg (· ^ m) ha))
  obtain ⟨u, hu⟩ := exists_restrictTranslate_eq P hI h hV fun k ↦ r k ↑(a ^ (-k))
  obtain ⟨w, hw⟩ := exists_restrictTranslate_eq P hI h hV fun k ↦ r k ↑(a ^ k)
  have huw : u * w = 1 := restrictTranslate_ext P hI h fun k ↦ by
    refine (map_mul (r k) u w).trans ?_
    rw [show r k u = _ from hu k, show r k w = _ from hw k, ← map_mul, ← Units.val_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  refine ⟨u, .of_mul_eq_one _ huw, restrictTranslate_ext P hI h fun l ↦ ?_, ?_⟩
  · -- Frobenius carries `c⁻ᵏ` on `φ⁻ᵏ V` to `c⁻ᵏ = c * c⁻⁽ᵏ⁺¹⁾` on `φ⁻⁽ᵏ⁺¹⁾ V`
    have hstep (s) : r l (φ s) = (stepIso P hI V (l - 1) l (by omega)).hom.hom.val (r (l - 1) s) :=
      congrArg (fun m ↦ m.hom.val s)
        (pushforwardSpaYPresheafFrobenius_comp_restrictTranslate P hI V (l - 1) l (by omega))
    calc r l (φ u) = r l (φ ↑(a ^ (-(l - 1)))) := by
          rw [hstep, hstep, show r (l - 1) u = _ from hu (l - 1)]
      _ = r l a * r l ↑(a ^ (-l)) := by
          rw [ha', ← map_mul, ← Units.val_mul, ← zpow_one_add]
          congr! 3
          omega
      _ = r l (a * u) := by rw [map_mul, show r l u = _ from hu l]
  · -- on `V = φ⁰ V` the glued section is `c⁰ = 1`
    have h₀ : r 0 u = r 0 1 := (hu 0).trans (by rw [neg_zero, zpow_zero, Units.val_one])
    have hV₀ (s) : ((spaYPresheaf P ϖ).map (homOfLE (le_saturation hI V)).op).hom.val s =
        ((spaYPresheaf P ϖ).map (eqToHom (congrArg op (translate_zero hI V)))).hom.val (r 0 s) :=
      congrArg (fun m ↦ m.hom.val s) (map_homOfLE_le_saturation P hI V)
    exact (hV₀ u).trans <| (congrArg _ h₀).trans <| (hV₀ 1).symm.trans (map_one _)

/-- **Restriction from `𝒪_𝒳(q V)` to `𝒪_𝒴(V)`** for an open `V ⊆ 𝒴`: a section of `𝒪_𝒳` over
the open image `q V` is a Frobenius-invariant section of `𝒪_𝒴` over `q⁻¹(q V) ⊇ V`, and this map
restricts it to `V`. -/
def spaXPresheafRestrict (V : Opens (spaY p ϖ)) :
    (spaXPresheaf P hI).obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)) ⟶ (spaYPresheaf P ϖ).obj (op V) :=
  (spaXPresheafι P hI).app _ ≫
    (spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op

/-- `spaXPresheafRestrict` is the inclusion `𝒪_𝒳(q V) → 𝒪_𝒴(q⁻¹(q V))` followed by restriction
to `V`. -/
theorem spaXPresheafRestrict_def (V : Opens (spaY p ϖ)) :
    spaXPresheafRestrict P hI V = (spaXPresheafι P hI).app _ ≫
      (spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op := (rfl)

/-- **Sections of `𝒪_𝒳` over the image of a wandering open.** Let `V ⊆ 𝒴` be an open set meeting
none of its nontrivial integer Frobenius translates, and suppose that `𝒪_𝒴` is a sheaf. Then
restriction `𝒪_𝒳(q V) → 𝒪_𝒴(V)` is an isomorphism of complete separated topological rings.

Indeed `q⁻¹(q V)` is the disjoint union of the translates `φ⁻ᵏ V`, and a Frobenius-invariant
section over it is the same as a section over `V`, transported to each translate by Frobenius. -/
theorem isIso_spaXPresheafRestrict (h : (spaYPresheaf P ϖ).IsSheaf) {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V) :
    IsIso (spaXPresheafRestrict P hI V) := by
  have hr : spaXPresheafRestrict P hI V = (spaXPresheafι P hI).app (op (quotientImage hI V)) ≫
      (spaYPresheaf P ϖ).map (homOfLE (le_saturation hI V)).op := by
    rw [spaXPresheafRestrict_def]
    congr 3
  -- a section of `𝒪_𝒳(q V)` is determined, topologically too, by its restrictions to the
  -- translates of `V`, which are the Frobenius transports of its restriction to `V`
  have hcomp : (fun y (k : ℤ) ↦ (translateIso P hI V k).hom.hom.val y) ∘
      (spaXPresheafRestrict P hI V).hom.val =
      (fun s (k : ℤ) ↦ (restrictTranslate P hI V k).hom.val s) ∘
        ((spaXPresheafι P hI).app (op (quotientImage hI V))).hom.val := by
    funext x k
    rw [hr]
    exact congrArg (fun m ↦ m.hom.val x) (spaXPresheafι_app_comp_restrictTranslate P hI V k).symm
  have hind : IsInducing (spaXPresheafRestrict P hI V).hom.val :=
    .of_comp (spaXPresheafRestrict P hI V).hom.property
      (continuous_pi fun k ↦ (translateIso P hI V k).hom.hom.property) <| hcomp ▸
      (isInducing_restrictTranslate P hI h V).comp
        (isClosedEmbedding_spaXPresheafι_app P hI _).isInducing
  have := ((TopCommRingCat.isCompleteSeparated_iff _).mp
    ((spaXPresheaf P hI).obj (op (quotientImage hI V))).property).t0Space
  have hsurj : Function.Surjective (spaXPresheafRestrict P hI V).hom.val := fun y ↦ by
    simpa only [hr] using exists_spaXPresheafι_app_comp_eq P hI h hV y
  -- a bijective inducing map is a homeomorphism, so `r` is an isomorphism of topological rings
  have hhomeo : IsHomeomorph (spaXPresheafRestrict P hI V).hom.val :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨⟨hind, hind.injective⟩, hsurj⟩
  have : IsIso ((forget₂ _root_.TopCommRingCat TopCat).map (spaXPresheafRestrict P hI V).hom) :=
    (TopCat.isIso_iff_isHomeomorph _).mpr hhomeo
  have : IsIso (spaXPresheafRestrict P hI V).hom :=
    isIso_of_reflects_iso _ (forget₂ _root_.TopCommRingCat TopCat)
  have : IsIso (TopCommRingCat.isCompleteSeparated.ι.map (spaXPresheafRestrict P hI V)) := this
  exact isIso_of_fully_faithful TopCommRingCat.isCompleteSeparated.ι _

/-- **Sections of `𝒪_𝒳` over the image of an open inside a `U` window.** If `𝒪_𝒴` is a sheaf and
`V ⊆ U_n` is open, restriction `𝒪_𝒳(q V) → 𝒪_𝒴(V)` is an isomorphism of complete separated
topological rings. -/
theorem isIso_spaXPresheafRestrict_of_subset_windowU (h : (spaYPresheaf P ϖ).IsSheaf) (n : ℤ)
    {V : Opens (spaY p ϖ)} (hV : (V : Set (spaY p ϖ)) ⊆ Subtype.val ⁻¹' windowU p ϖ n) :
    IsIso (spaXPresheafRestrict P hI V) :=
  isIso_spaXPresheafRestrict P hI h fun _ hk ↦
    (disjoint_preimage_zpow_windowU hI n hk).mono (Set.preimage_mono hV) hV

/-- **Sections of `𝒪_𝒳` over the image of an open inside a `V` window.** If `𝒪_𝒴` is a sheaf and
`V ⊆ V_n` is open, restriction `𝒪_𝒳(q V) → 𝒪_𝒴(V)` is an isomorphism of complete separated
topological rings. -/
theorem isIso_spaXPresheafRestrict_of_subset_windowV (h : (spaYPresheaf P ϖ).IsSheaf) (n : ℤ)
    {V : Opens (spaY p ϖ)} (hV : (V : Set (spaY p ϖ)) ⊆ Subtype.val ⁻¹' windowV p ϖ n) :
    IsIso (spaXPresheafRestrict P hI V) :=
  isIso_spaXPresheafRestrict P hI h fun _ hk ↦
    (disjoint_preimage_zpow_windowV hI n hk).mono (Set.preimage_mono hV) hV

end Wandering

/-! ### Restriction on the sheaves of rings -/

section RingSheaf

variable [IsTopologicalRing (WittVector p R)] (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  (h : (spaYPresheaf P ϖ).IsSheaf)

/-- Restriction of functions from `q⁻¹(q V)` to `V`, for an open `V ⊆ 𝒴`: the restriction map of
`𝒪_𝒴`, on the sections of `q_* 𝒪_𝒴` over `q V`. -/
def pushforwardSpaYRingSheafRestrict (V : Opens (spaY p ϖ)) :
    (pushforwardSpaYRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)) →+*
      ((spaYPresheaf P ϖ).obj (op V)).obj :=
  ((spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
    (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op).hom.val

/-- `pushforwardSpaYRingSheafRestrict` is the restriction map of `𝒪_𝒴` from `q⁻¹(q V)` to `V`. -/
theorem pushforwardSpaYRingSheafRestrict_apply (V : Opens (spaY p ϖ))
    (s : (pushforwardSpaYRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    pushforwardSpaYRingSheafRestrict P hI h V s =
      ((spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
        (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op).hom.val s :=
  (rfl)

/-- The restriction `spaXPresheafRestrict` from `𝒪_𝒳(q V)` to `𝒪_𝒴(V)`, as a ring homomorphism on
the sections of `spaXRingSheaf`. -/
-- It has a name because maps of modules over sections of `spaXRingSheaf`, such as `twistRestrict`,
-- cannot be semilinear over `(spaXPresheafRestrict P hI V).hom.val` itself: the domain of that map
-- is the same ring only after unfolding `spaXRingSheaf`, which instance search does not do.
def spaXRingSheafRestrict (V : Opens (spaY p ϖ)) :
    (spaXRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)) →+*
      ((spaYPresheaf P ϖ).obj (op V)).obj :=
  (spaXPresheafRestrict P hI V).hom.val

/-- `spaXRingSheafRestrict` is `spaXPresheafRestrict` on sections. -/
theorem spaXRingSheafRestrict_apply (V : Opens (spaY p ϖ))
    (r : (spaXRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    spaXRingSheafRestrict P hI h V r = (spaXPresheafRestrict P hI V).hom.val r :=
  (rfl)

/-- `spaXRingSheafRestrict` is the inclusion of `𝒪_𝒳` into `q_* 𝒪_𝒴` followed by restriction to
`V`. -/
@[simp]
theorem pushforwardSpaYRingSheafRestrict_spaXRingSheafι (V : Opens (spaY p ϖ))
    (r : (spaXRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    pushforwardSpaYRingSheafRestrict P hI h V ((spaXRingSheafι P hI h).hom.app _ r) =
      spaXRingSheafRestrict P hI h V r := by
  rw [pushforwardSpaYRingSheafRestrict_apply, spaXRingSheafι_hom_app_apply,
    spaXRingSheafRestrict_apply, spaXPresheafRestrict_def]
  -- a composite of morphisms of topological rings is evaluated one morphism at a time
  rfl

/-- `pushforwardSpaYRingSheafRestrict` is compatible with shrinking `V`: restricting a function on
`q⁻¹(q V)` to `V` and then to `V' ⊆ V` is restricting it to `q⁻¹(q V')` and then to `V'`. -/
theorem map_pushforwardSpaYRingSheafRestrict {V V' : Opens (spaY p ϖ)} (i : V' ⟶ V)
    (s : (pushforwardSpaYRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    ((spaYPresheaf P ϖ).map i.op).hom.val (pushforwardSpaYRingSheafRestrict P hI h V s) =
      pushforwardSpaYRingSheafRestrict P hI h V' ((pushforwardSpaYRingSheaf P hI h).obj.map
        ((IsOpenMap.functor (f := quotientTopHom hI)
          (isOpenQuotientMap_quotientMap hI).isOpenMap).map i).op s) := by
  let W := IsOpenMap.functor (f := quotientTopHom hI) (isOpenQuotientMap_quotientMap hI).isOpenMap
  let adj := IsOpenMap.adjunction (f := quotientTopHom hI)
    (isOpenQuotientMap_quotientMap hI).isOpenMap
  rw [pushforwardSpaYRingSheafRestrict_apply, pushforwardSpaYRingSheafRestrict_apply,
    pushforwardSpaYRingSheaf_map_apply]
  -- both sides restrict a function on `q⁻¹(q V)` to `V'`
  have e : (spaYPresheaf P ϖ).map (adj.unit.app V).op ≫ (spaYPresheaf P ϖ).map i.op =
      (spaYPresheaf P ϖ).map ((Opens.map (quotientTopHom hI)).map (W.map i)).op ≫
        (spaYPresheaf P ϖ).map (adj.unit.app V').op := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  -- a composite of morphisms of topological rings is evaluated one map at a time, by definition
  exact congrArg (fun m ↦ m.hom.val s) e

/-- `spaXRingSheafRestrict` is compatible with shrinking `V`: restricting a section of `𝒪_𝒳` over
`q V` to `V` and then to `V' ⊆ V` is restricting it to `q V'` and then to `V'`. -/
theorem map_spaXRingSheafRestrict {V V' : Opens (spaY p ϖ)} (i : V' ⟶ V)
    (r : (spaXRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    ((spaYPresheaf P ϖ).map i.op).hom.val (spaXRingSheafRestrict P hI h V r) =
      spaXRingSheafRestrict P hI h V' ((spaXRingSheaf P hI h).obj.map
        ((IsOpenMap.functor (f := quotientTopHom hI)
          (isOpenQuotientMap_quotientMap hI).isOpenMap).map i).op r) := by
  rw [← pushforwardSpaYRingSheafRestrict_spaXRingSheafι, map_pushforwardSpaYRingSheafRestrict,
    ← NatTrans.naturality_apply, pushforwardSpaYRingSheafRestrict_spaXRingSheafι]

end RingSheaf

end TauCeti.FarguesFontaine
