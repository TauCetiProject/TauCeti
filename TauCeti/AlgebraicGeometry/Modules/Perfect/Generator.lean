/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Generator
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Koszul
import TauCeti.AlgebraicGeometry.Modules.Derived.GluingTwoOpens
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
import TauCeti.AlgebraicGeometry.Modules.Perfect.DirectImage
import TauCeti.AlgebraicGeometry.Modules.Perfect.Extension
import TauCeti.CategoryTheory.Retract.Basic

/-!
# A perfect generator of `D_QCoh` on a quasi-compact quasi-separated scheme

An object `G` of `D(𝒪_X)` *generates* `D_QCoh(𝒪_X)` if every `E ∈ D_QCoh(𝒪_X)` with
`Hom(G⟦n⟧, E) = 0` for all integers `n` is zero. This file shows that on a quasi-compact
quasi-separated scheme some perfect object generates `D_QCoh(𝒪_X)`.

* `Scheme.Modules.exists_isPerfect_nonempty_derivedRestrict_iso_biprod_shift_of_isAffineOpen`: let
  opens `U` and `V` cover `X`, with `V` affine and `U ⊓ V` quasi-compact. For every perfect `F` on
  `U`, the object `F ⊞ F⟦1⟧` is the restriction of a perfect object of `D(𝒪_X)`
  (the step across one affine open in the induction behind
  [Stacks, Lemma 36.15.1](https://stacks.math.columbia.edu/tag/09IQ) and Lemma 36.13.11).
* `Scheme.Modules.exists_isPerfect_isZero_of_forall_shift_hom_eq_zero_of_isAffineOpen`: if
  moreover `U ⟶ X` is quasi-compact and `D_QCoh(𝒪_U)` has a perfect generator, so does
  `D_QCoh(𝒪_X)`.
* `Scheme.Modules.exists_isPerfect_isZero_of_forall_shift_hom_eq_zero`: on a quasi-compact
  quasi-separated scheme, `D_QCoh(𝒪_X)` has a perfect generator
  ([Stacks, Theorem 36.15.3](https://stacks.math.columbia.edu/tag/09IS)).

For the first statement, the affine extension result
`Scheme.Modules.exists_isPerfect_nonempty_derivedRestrict_iso_biprod_shift_of_isCompact` extends
`F|_{U ⊓ V} ⊞ F|_{U ⊓ V}⟦1⟧` to a perfect object `P` on `V`, and
`TauCeti.AlgebraicGeometry.Coherent.exists_derivedGluing_two_opens` glues `F ⊞ F⟦1⟧` and `P`
along `U ⊓ V`. For the second, `F` is the generator `G` of `D_QCoh(𝒪_U)`, which is a direct summand
of the restriction of the glued object `Q`. A Koszul object `K` on `V` cuts out the complement of
`V ⊓ U` (`TauCeti.AlgebraicGeometry.Coherent.exists_isPerfect_isZero_derivedRestrict_of_isCompact`),
its total direct image is perfect (`Scheme.Modules.isPerfect_totalDirectImage_obj_iff`), and
`Scheme.isZero_of_forall_shift_totalDirectImage_biprod_hom_eq_zero` shows that the sum of this
direct image and `Q` generates. The theorem then follows by induction on the number of affine opens
covering a quasi-compact open (`AlgebraicGeometry.compact_open_induction_on`).

## References

* [Stacks Project, Section 36.15](https://stacks.math.columbia.edu/tag/09IP).
* A. Bondal and M. van den Bergh, *Generators and representability of functors in commutative and
  noncommutative geometry*, Moscow Math. J. **3** (2003), no. 1, 1–36, Theorem 3.1.1.
-/

public section

open CategoryTheory Limits DerivedCategory TauCeti.AlgebraicGeometry.Coherent
open scoped ZeroObject

universe w₁ w₂ w₃ u

namespace AlgebraicGeometry.Scheme.Modules

section Lemmas

variable {X : Scheme.{u}}

/-- The derived restriction of `A ⊞ A⟦1⟧` along an open immersion `f` is `f^* A ⊞ (f^* A)⟦1⟧`. -/
private noncomputable def derivedRestrictBiprodShiftIso [HasDerivedCategory.{w₁} X.Modules]
    {Y : Scheme.{u}} [HasDerivedCategory.{w₂} Y.Modules] (f : X ⟶ Y) [IsOpenImmersion f]
    (A : DerivedCategory Y.Modules) :
    f.derivedRestrict.obj (A ⊞ A⟦(1 : ℤ)⟧) ≅
      f.derivedRestrict.obj A ⊞ (f.derivedRestrict.obj A)⟦(1 : ℤ)⟧ :=
  have := preservesBinaryBiproduct_of_preservesBiproduct f.derivedRestrict A (A⟦(1 : ℤ)⟧)
  f.derivedRestrict.mapBiprod _ _ ≪≫
    biprod.mapIso (Iso.refl _) ((f.derivedRestrict.commShiftIso (1 : ℤ)).app A)

/-- An object of `D(𝒪_X)` whose restrictions to the two opens of a cover are perfect is perfect. -/
private theorem isPerfect_of_sup_eq_top [HasDerivedCategory.{w₁} X.Modules] {U V : X.Opens}
    (hUV : U ⊔ V = ⊤)
    [HasDerivedCategory.{w₂} U.toScheme.Modules] [HasDerivedCategory.{w₃} V.toScheme.Modules]
    {K : DerivedCategory X.Modules} (hU : isPerfect U (U.ι.derivedRestrict.obj K))
    (hV : isPerfect V (V.ι.derivedRestrict.obj K)) : isPerfect X K := by
  refine (isPerfect_iff_exists_isOpenImmersion K).2 fun x ↦ ?_
  obtain hx | hx : x ∈ U ∨ x ∈ V := by
    simpa using (hUV ▸ TopologicalSpace.Opens.mem_top x : x ∈ U ⊔ V)
  · obtain ⟨W, hW, P, hP, ⟨f⟩⟩ := (isPerfect_iff _).1 hU ⟨x, hx⟩
    let := HasDerivedCategory.standard W.toScheme.Modules
    exact ⟨W, W.ι ≫ U.ι, inferInstance, ⟨⟨⟨x, hx⟩, hW⟩, rfl⟩, P, hP,
      ⟨f ≪≫ (Scheme.Hom.derivedRestrictComp W.ι U.ι _ rfl).app K⟩⟩
  · obtain ⟨W, hW, P, hP, ⟨f⟩⟩ := (isPerfect_iff _).1 hV ⟨x, hx⟩
    let := HasDerivedCategory.standard W.toScheme.Modules
    exact ⟨W, W.ι ≫ V.ι, inferInstance, ⟨⟨⟨x, hx⟩, hW⟩, rfl⟩, P, hP,
      ⟨f ≪≫ (Scheme.Hom.derivedRestrictComp W.ι V.ι _ rfl).app K⟩⟩

end Lemmas

variable {X : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules] {U V : X.Opens}

/-- **Extension of perfect objects across an affine open** (the step across one affine open in the
induction behind Stacks, Lemma 36.15.1, Tag 09IQ, and Lemma 36.13.11). Let opens `U` and `V`
cover `X`, with `V` affine and `U ⊓ V` quasi-compact. For every perfect object `F` of `D(𝒪_U)`, the
object `F ⊞ F⟦1⟧` is the restriction of a perfect object of `D(𝒪_X)`. -/
theorem exists_isPerfect_nonempty_derivedRestrict_iso_biprod_shift_of_isAffineOpen
    (hUV : U ⊔ V = ⊤) (hV : IsAffineOpen V) (hUVc : IsCompact ((U ⊓ V : X.Opens) : Set X))
    [HasDerivedCategory.{w₂} U.toScheme.Modules] {F : DerivedCategory U.toScheme.Modules}
    (hF : isPerfect U F) :
    ∃ P, isPerfect X P ∧ Nonempty (U.ι.derivedRestrict.obj P ≅ F ⊞ F⟦(1 : ℤ)⟧) := by
  have : IsAffine V := hV
  let W := V.ι ⁻¹ᵁ (U ⊓ V)
  let := IsGrothendieckAbelian.hasDerivedCategory V.toScheme.Modules
  let := IsGrothendieckAbelian.hasDerivedCategory W.toScheme.Modules
  let := IsGrothendieckAbelian.hasDerivedCategory (U ⊓ V).toScheme.Modules
  let c := (Scheme.Opens.isoOfLE (inf_le_right : U ⊓ V ≤ V)).inv
  let g : W.toScheme ⟶ U.toScheme :=
    (Scheme.Opens.isoOfLE (inf_le_right : U ⊓ V ≤ V)).hom ≫ X.homOfLE inf_le_left
  -- Extend `F|_W ⊞ F|_W⟦1⟧` from the open `W ≅ U ⊓ V` of the affine scheme `V`.
  obtain ⟨P, hP, ⟨eP⟩⟩ := exists_isPerfect_nonempty_derivedRestrict_iso_biprod_shift_of_isCompact W
    (V.ι.isOpenEmbedding.isInducing.isCompact_preimage' hUVc (by simp))
    (isPerfect_derivedRestrict g hF)
  let eF : (X.homOfLE inf_le_left).derivedRestrict.obj F ≅
      c.derivedRestrict.obj (g.derivedRestrict.obj F) :=
    ((Scheme.Hom.derivedRestrictComp c g _ (by simp [c, g])).app F).symm
  -- Glue `F ⊞ F⟦1⟧` on `U` and `P` on `V` along `U ⊓ V`.
  let φ := derivedRestrictBiprodShiftIso (X.homOfLE inf_le_left) F ≪≫
    biprod.mapIso eF ((shiftFunctor _ (1 : ℤ)).mapIso eF) ≪≫
    (derivedRestrictBiprodShiftIso c _).symm ≪≫ c.derivedRestrict.mapIso eP.symm ≪≫
    (Scheme.Hom.derivedRestrictComp c W.ι _
      (Scheme.Opens.isoOfLE_inv_preimage_ι inf_le_right)).app P
  obtain ⟨K, -, -, α, β, -⟩ := exists_derivedGluing_two_opens U V _ P φ
  refine ⟨K, isPerfect_of_sup_eq_top hUV ((isPerfect U).prop_of_iso α.symm ?_)
    ((isPerfect V).prop_of_iso β.symm hP), ⟨α⟩⟩
  exact (isPerfect U).prop_biprod_of_isClosedUnderBinaryProducts hF
    ((isPerfect U).le_shift 1 F hF)

/-- **Gluing perfect generators across an affine open** (the inductive step of Stacks,
Theorem 36.15.3, Tag 09IS). Let opens `U` and `V` cover `X`, with `V` affine and `U ⟶ X`
quasi-compact. If some perfect object generates `D_QCoh(𝒪_U)`, then some perfect object generates
`D_QCoh(𝒪_X)`. -/
theorem exists_isPerfect_isZero_of_forall_shift_hom_eq_zero_of_isAffineOpen (hUV : U ⊔ V = ⊤)
    (hV : IsAffineOpen V) [QuasiCompact U.ι] [HasDerivedCategory.{u} U.toScheme.Modules]
    {G : DerivedCategory U.toScheme.Modules} (hG : isPerfect U G)
    (hGgen : ∀ N, DQCoh U N → (∀ (n : ℤ) (a : G⟦n⟧ ⟶ N), a = 0) → IsZero N) :
    ∃ P, isPerfect X P ∧ ∀ N, DQCoh X N → (∀ (n : ℤ) (a : P⟦n⟧ ⟶ N), a = 0) → IsZero N := by
  have : IsAffine V := hV
  have hUVc : IsCompact ((U ⊓ V : X.Opens) : Set X) := by
    have h := (QuasiCompact.isCompact_preimage (f := U.ι) _ V.isOpen hV.isCompact).image
      U.ι.continuous
    rwa [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_comm] at h
  obtain ⟨Q, hQ, ⟨eQ⟩⟩ :=
    exists_isPerfect_nonempty_derivedRestrict_iso_biprod_shift_of_isAffineOpen hUV hV hUVc hG
  let W := V.ι ⁻¹ᵁ (V ⊓ U)
  let := IsGrothendieckAbelian.hasDerivedCategory V.toScheme.Modules
  let := IsGrothendieckAbelian.hasDerivedCategory W.toScheme.Modules
  let := IsGrothendieckAbelian.hasDerivedCategory (V ⊓ U).toScheme.Modules
  let c := (Scheme.Opens.isoOfLE (inf_le_left : V ⊓ U ≤ V)).inv
  have hc := Scheme.Opens.isoOfLE_inv_preimage_ι (inf_le_left : V ⊓ U ≤ V)
  -- A Koszul object on `V` cutting out the complement of `V ⊓ U`, moved from `W` to `V ⊓ U`.
  obtain ⟨K, hK, hKW, hKgen⟩ := exists_isPerfect_isZero_derivedRestrict_of_isCompact W
    (V.ι.isOpenEmbedding.isInducing.isCompact_preimage' (by rwa [inf_comm]) (by simp))
  have hK' : IsZero ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).derivedRestrict.obj K) :=
    (c.derivedRestrict.map_isZero hKW).of_iso
      ((Scheme.Hom.derivedRestrictComp c W.ι _ hc).app K).symm
  have hKgen' (N : DerivedCategory V.toScheme.Modules) (hN : DQCoh V N)
      (hNW : IsZero ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).derivedRestrict.obj N))
      (h : ∀ (n : ℤ) (a : K⟦n⟧ ⟶ N), a = 0) : IsZero N :=
    hKgen N hN (IsZero.of_full_of_faithful_of_isZero c.derivedRestrict _
      (hNW.of_iso ((Scheme.Hom.derivedRestrictComp c W.ι _ hc).app N))) h
  -- `G` is a direct summand of `Q|_U ≅ G ⊞ G⟦1⟧`.
  let r : Retract G (U.ι.derivedRestrict.obj Q) :=
    (BinaryBiproduct.bicone G (G⟦(1 : ℤ)⟧)).retract_left.trans (Retract.ofIso eQ.symm)
  exact ⟨_, (isPerfect X).prop_biprod_of_isClosedUnderBinaryProducts
    ((isPerfect_totalDirectImage_obj_iff hUV hK').2 hK) hQ,
    fun _ ↦ Scheme.isZero_of_forall_shift_totalDirectImage_biprod_hom_eq_zero hUV hK' hKgen' r
      hGgen⟩

variable (X) in
/-- **Perfect generators** (Stacks, Theorem 36.15.3, Tag 09IS). On a quasi-compact quasi-separated
scheme `X`, some perfect object `G` generates `D_QCoh(𝒪_X)`: every object of `D_QCoh(𝒪_X)` that
receives no nonzero morphism from a shift of `G` is zero. -/
theorem exists_isPerfect_isZero_of_forall_shift_hom_eq_zero [CompactSpace X]
    [QuasiSeparatedSpace X] :
    ∃ G, isPerfect X G ∧ ∀ N, DQCoh X N → (∀ (n : ℤ) (a : G⟦n⟧ ⟶ N), a = 0) → IsZero N := by
  -- Every quasi-compact open `S`, as a scheme, has a perfect generator.
  have key (S : X.Opens) (hS : IsCompact (S : Set X)) :
      ∀ [HasDerivedCategory.{u} S.toScheme.Modules], ∃ G, isPerfect S G ∧
        ∀ N, DQCoh S N → (∀ (n : ℤ) (a : G⟦n⟧ ⟶ N), a = 0) → IsZero N := by
    refine compact_open_induction_on (P := fun S ↦ ∀ [HasDerivedCategory.{u} S.toScheme.Modules],
      ∃ G, isPerfect S G ∧ ∀ N, DQCoh S N → (∀ (n : ℤ) (a : G⟦n⟧ ⟶ N), a = 0) → IsZero N)
      S hS ?_ ?_
    · intro _
      have : IsEmpty (⊥ : X.Opens).toScheme :=
        ⟨fun x ↦ TopologicalSpace.Opens.mem_bot.1 x.property⟩
      exact ⟨0, (isPerfect_iff _).2 fun x ↦ isEmptyElim x,
        fun N _ _ ↦ isZero_derivedCategory_of_isEmpty N⟩
    · intro S hS T ih _
      -- Cover the scheme `S ⊔ T` by the preimages `A ≅ S` and `B ≅ T`.
      let A := (S ⊔ T).ι ⁻¹ᵁ S
      let B := (S ⊔ T).ι ⁻¹ᵁ (T : X.Opens)
      have hAB : A ⊔ B = ⊤ := by
        rw [← Scheme.Hom.preimage_sup, Scheme.Opens.ι_preimage_self]
      have : IsAffine (T : X.Opens).toScheme := T.property
      have hB : IsAffineOpen B := IsAffine.of_isIso (Scheme.Opens.isoOfLE le_sup_right).hom
      have : CompactSpace S := isCompact_iff_compactSpace.mp hS
      have : CompactSpace A := (Scheme.Opens.isoOfLE le_sup_left).inv.homeomorph.compactSpace
      have : QuasiSeparatedSpace (S ⊔ T).toScheme := quasiSeparatedSpace_of_quasiSeparated (S ⊔ T).ι
      let := IsGrothendieckAbelian.hasDerivedCategory S.toScheme.Modules
      let := IsGrothendieckAbelian.hasDerivedCategory A.toScheme.Modules
      obtain ⟨G, hG, hGgen⟩ := ih
      let e := (Scheme.Opens.isoOfLE (le_sup_left : S ≤ S ⊔ T)).hom
      exact exists_isPerfect_isZero_of_forall_shift_hom_eq_zero_of_isAffineOpen hAB hB
        (isPerfect_derivedRestrict e hG)
        fun N hN h ↦ e.isZero_of_forall_shift_derivedRestrict_hom_eq_zero hGgen hN h
  let := IsGrothendieckAbelian.hasDerivedCategory (⊤ : X.Opens).toScheme.Modules
  obtain ⟨G, hG, hGgen⟩ := key ⊤ isCompact_univ
  let j := X.topIso.inv
  exact ⟨j.derivedRestrict.obj G, isPerfect_derivedRestrict j hG,
    fun N hN h ↦ j.isZero_of_forall_shift_derivedRestrict_hom_eq_zero hGgen hN h⟩

end AlgebraicGeometry.Scheme.Modules
