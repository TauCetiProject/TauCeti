/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.Induction

/-!
# A uniform bound for the cohomological amplitude of total direct images

Let `f : X ⟶ Y` be a quasi-compact quasi-separated morphism of schemes with quasi-compact target.
There is one integer `N ≥ 0`, depending only on `f`, such that for every object `K` of
`D_QCoh(𝒪_X)` whose cohomology sheaves vanish in degrees `> n`, the cohomology sheaves of
`Rf_* K` vanish in degrees `> n + N` (`AlgebraicGeometry.Scheme.Hom.exists_totalDirectImage_isLE`).
The complexes may be unbounded. This bound is what makes the right adjoint of `Rf_*` on
`D_QCoh` send complexes bounded below to complexes bounded below.

The proof follows [Stacks, Lemma 36.4.1](https://stacks.math.columbia.edu/tag/08D5):

* For an affine morphism with affine source, an object of `D_QCoh(𝒪_X)` with cohomology in
  degrees `≤ n` is represented by a complex with quasi-coherent terms vanishing in degrees `> n`
  (`TauCeti.AlgebraicGeometry.Coherent.DQCoh.exists_iso_Q_obj_of_isAffine_of_isLE`), on which
  `Rf_*` is computed by applying `f_*` termwise. So one may take `N = 0`.
* For a cover of `X` by two opens `U` and `V`, the cone `C` of the unit
  `K ⟶ R(U.ι)_* (K|_U)` vanishes on `U`, so `Rf_* C` is the total direct image of `C|_V` along
  `V.ι ≫ f`; on `V`, the cone sits in a triangle with `K|_V` and a total direct image from
  `U ⊓ V`. If `U.ι ≫ f`, `V.ι ≫ f` and `(U ⊓ V).ι ≫ f` have bounds `a`, `b` and `c`, the
  two triangles give the bound `max a (max b c + 1)` for `f`.
* Over an affine target, Mayer–Vietoris induction on the quasi-compact quasi-separated opens of
  the source gives a bound; for a quasi-compact target, take the largest of the bounds over a
  finite affine cover.

## References

* [Stacks Project, Lemma 36.4.1](https://stacks.math.columbia.edu/tag/08D5).
-/

public section

open CategoryTheory Limits DerivedCategory Pretriangulated AlgebraicGeometry Scheme.Modules
  TauCeti TauCeti.AlgebraicGeometry.Coherent

universe w w' u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- **The affine case.** For an affine morphism with affine source, the total direct image of an
object of `D_QCoh` with cohomology in degrees `≤ n` has cohomology in degrees `≤ n`. -/
private theorem totalDirectImage_isLE_of_isAffine [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y) [IsAffine X] [IsAffineHom f]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) (n : ℤ) [K.IsLE n] :
    (f.totalDirectImage.obj K).IsLE n := by
  obtain ⟨P, hP, _, ⟨e⟩⟩ := DQCoh.exists_iso_Q_obj_of_isAffine_of_isLE hK n
  let F := pushforward f
  have := f.isIso_rightDerivedFunctorUnith_pushforward hP
  exact TStructure.t.isLE_of_iso ((quotientCompQhIso Y.Modules).symm.app
    ((F.mapHomologicalComplex (.up ℤ)).obj P) ≪≫
      asIso (F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj P)) ≪≫
      f.totalDirectImage.mapIso ((quotientCompQhIso X.Modules).app P ≪≫ e)) n

/-- **Locality on the target.** If, on the members of an open cover of `Y`, the total direct images
of the restrictions of `K` have cohomology in degrees `≤ m`, so does `Rf_* K`. -/
private theorem totalDirectImage_isLE_of_iSup_eq_top [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y) {κ : Type*} (V : κ → Y.Opens)
    (hV : iSup V = ⊤) {K : DerivedCategory X.Modules} (m : ℤ)
    (h : ∀ k, ((f ∣_ V k).totalDirectImage.obj ((f ⁻¹ᵁ V k).ι.derivedRestrict.obj K)).IsLE m) :
    (f.totalDirectImage.obj K).IsLE m :=
  (isLE_derivedCategory_iff_of_iSup_eq_top V hV _ m).2 fun k ↦
    have : (((f ⁻¹ᵁ V k).ι.derivedRestrict ⋙ (f ∣_ V k).totalDirectImage).obj K).IsLE m := h k
    TStructure.t.isLE_of_iso ((f.restrictTotalDirectImageIso (V k)).symm.app K) m

/-- **The two-open step.** Let `U` and `V` be opens covering `X`. If the total direct images along
`U.ι ≫ f`, `V.ι ≫ f` and `(U ⊓ V).ι ≫ f` raise the upper bound of the cohomology of objects of
`D_QCoh` by at most `a`, `b` and `c`, then the total direct image along `f` raises it by at most
`max a (max b c + 1)`. -/
private theorem totalDirectImage_isLE_of_two_opens [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    {a b c : ℤ}
    (hU : ∀ {K}, DQCoh U K → ∀ n, K.IsLE n → ((U.ι ≫ f).totalDirectImage.obj K).IsLE (n + a))
    (hV : ∀ {K}, DQCoh V K → ∀ n, K.IsLE n → ((V.ι ≫ f).totalDirectImage.obj K).IsLE (n + b))
    (hW : ∀ {K}, DQCoh (U ⊓ V : X.Opens) K → ∀ n, K.IsLE n →
      (((U ⊓ V).ι ≫ f).totalDirectImage.obj K).IsLE (n + c))
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) (n : ℤ) [K.IsLE n] :
    (f.totalDirectImage.obj K).IsLE (n + max a (max b c + 1)) := by
  -- The cone `C` of the unit `K ⟶ R(U.ι)_* (K|_U)` vanishes on `U`.
  let η := U.ι.derivedRestrictAdjunction.unit.app K
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle η
  have hz : IsZero (U.ι.derivedRestrict.obj C) :=
    (Triangle.isZero₃_iff_isIso₁ _ (U.ι.derivedRestrict.map_distinguished _ hT)).2
      (U.ι.isIso_derivedRestrict_map_unit K)
  have := isIso_derivedRestrictAdjunction_unit_app_of_isZero hUV hz
  let l := X.homOfLE (inf_le_left : U ⊓ V ≤ U)
  let r := X.homOfLE (inf_le_right : U ⊓ V ≤ V)
  let F := V.ι.derivedRestrict ⋙ (V.ι ≫ f).totalDirectImage
  have hKU : (U.ι.derivedRestrict.obj K).IsLE n :=
    (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.isLE_obj TStructure.t TStructure.t K n
  have hKV : (V.ι.derivedRestrict.obj K).IsLE n :=
    (Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.isLE_obj TStructure.t TStructure.t K n
  have hKW : (l.derivedRestrict.obj (U.ι.derivedRestrict.obj K)).IsLE n :=
    (Scheme.Modules.restrictFunctor l).mapDerivedCategory.isLE_obj TStructure.t TStructure.t _ n
  -- On `V`, the cone sits in a triangle with `K|_V` and a total direct image from `U ⊓ V`.
  have hC : (F.obj C).IsLE (n + max b c) := by
    have h₁ : (F.obj (U.ι.totalDirectImage.obj (U.ι.derivedRestrict.obj K))).IsLE (n + c) := by
      have := hW (DQCoh.restrict l (DQCoh.restrict U.ι hK)) n hKW
      exact TStructure.t.isLE_of_iso
        ((r.totalDirectImageCompIsoOfIsOpenImmersionOfEq (V.ι ≫ f)
          (by rw [← Category.assoc, X.homOfLE_ι inf_le_right])).app _ ≪≫
          (V.ι ≫ f).totalDirectImage.mapIso ((U.restrictTotalDirectImageIsoInf V).symm.app _)) _
    have : (F.obj K).IsLE (n + b) := hV (DQCoh.restrict V.ι hK) n hKV
    have : ((F.obj K)⟦(1 : ℤ)⟧).IsLE (n + b - 1) := TStructure.t.isLE_shift _ (n + b) 1 _
    exact TStructure.t.isLE₂ _ (rot_of_distTriang _ (F.map_distinguished _ hT)) _
      (TStructure.t.isLE_of_le (F.obj (U.ι.totalDirectImage.obj (U.ι.derivedRestrict.obj K)))
        (n + c) _) (TStructure.t.isLE_of_le ((F.obj K)⟦(1 : ℤ)⟧) (n + b - 1) _)
  have : ((V.ι ≫ f).totalDirectImage.obj (V.ι.derivedRestrict.obj C)).IsLE (n + max b c) := hC
  have hFC : (f.totalDirectImage.obj C).IsLE (n + max b c) :=
    TStructure.t.isLE_of_iso ((V.ι.totalDirectImageCompIsoOfIsOpenImmersion f).app _ ≪≫
      f.totalDirectImage.mapIso (asIso (V.ι.derivedRestrictAdjunction.unit.app C)).symm) _
  have h₃ : (f.totalDirectImage.obj (U.ι.totalDirectImage.obj (U.ι.derivedRestrict.obj K))).IsLE
      (n + a) :=
    have := hU (DQCoh.restrict U.ι hK) n hKU
    TStructure.t.isLE_of_iso ((U.ι.totalDirectImageCompIsoOfIsOpenImmersion f).app _) _
  have : ((f.totalDirectImage.obj C)⟦(-1 : ℤ)⟧).IsLE (n + max b c + 1) :=
    TStructure.t.isLE_shift _ (n + max b c) (-1) _
  exact TStructure.t.isLE₂ _ (inv_rot_of_distTriang _ (f.totalDirectImage.map_distinguished _ hT))
    _ (TStructure.t.isLE_of_le ((f.totalDirectImage.obj C)⟦(-1 : ℤ)⟧) (n + max b c + 1) _)
    (TStructure.t.isLE_of_le
      (f.totalDirectImage.obj (U.ι.totalDirectImage.obj (U.ι.derivedRestrict.obj K))) (n + a) _)

/-- **Affine targets.** Over an affine target, Mayer–Vietoris induction on the quasi-compact
quasi-separated opens of a quasi-compact quasi-separated source gives a uniform bound. -/
private theorem exists_totalDirectImage_isLE_of_isAffine_target
    [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y) [IsAffine Y] [CompactSpace X]
    [QuasiSeparatedSpace X] :
    ∃ N : ℕ, ∀ ⦃K : DerivedCategory X.Modules⦄, DQCoh X K → ∀ n : ℤ, K.IsLE n →
      (f.totalDirectImage.obj K).IsLE (n + N) := by
  let P (U : X.Opens) := ∃ N : ℕ, ∀ {T : Scheme.{u}} (j : T ⟶ X) [IsOpenImmersion j],
    j.opensRange = U → ∀ ⦃L : DerivedCategory T.Modules⦄, DQCoh T L → ∀ n : ℤ, L.IsLE n →
      ((j ≫ f).totalDirectImage.obj L).IsLE (n + N)
  have h : P ⊤ := Scheme.Opens.induction_on_isCompact_isQuasiSeparated ⊤ isCompact_univ
    isQuasiSeparated_univ (P := P)
    (fun U hU ↦ ⟨0, fun j _ hj L hL n _ ↦ by
      have := j.isAffine_of_isAffineOpen_opensRange (hj ▸ hU)
      simpa using totalDirectImage_isLE_of_isAffine (j ≫ f) hL n⟩) (by
    rintro U V - - - ⟨a, hU⟩ ⟨b, hV⟩ ⟨c, hW⟩
    refine ⟨max a (max b c + 1), fun j _ hj L hL n _ ↦ ?_⟩
    let A := j ⁻¹ᵁ U
    let B := j ⁻¹ᵁ V
    have hAB : A ⊔ B = ⊤ := by
      rw [← j.preimage_sup]
      exact j.preimage_eq_top_of_opensRange_le hj.le
    -- The induction hypotheses apply to the preimages, viewed as open subschemes of `X`.
    have range_preimage (W : X.Opens) (hW : W ≤ U ⊔ V) :
        ((j ⁻¹ᵁ W).ι ≫ j).opensRange = W :=
      j.opensRange_preimage_ι_comp_of_le (hW.trans hj.ge)
    have e : j ⁻¹ᵁ (U ⊓ V) = A ⊓ B := j.preimage_inf
    have := totalDirectImage_isLE_of_two_opens (j ≫ f) A B hAB (a := a) (b := b) (c := c)
      (fun hM m hm ↦ by
        rw [← Category.assoc]
        exact hU (A.ι ≫ j) (range_preimage U le_sup_left) hM m hm)
      (fun hM m hm ↦ by
        rw [← Category.assoc]
        exact hV (B.ι ≫ j) (range_preimage V le_sup_right) hM m hm)
      (fun hM m hm ↦ by
        rw [← Category.assoc]
        exact hW ((A ⊓ B).ι ≫ j) (e ▸ range_preimage (U ⊓ V) (inf_le_left.trans le_sup_left))
          hM m hm) hL n
    convert this using 2
    push_cast
    rfl)
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun K hK n hn ↦ by
    simpa using hN (𝟙 X) (Scheme.Hom.opensRange_of_isIso _) hK n hn⟩

/-- **A uniform bound for the cohomological amplitude of total direct images.** For a quasi-compact
quasi-separated morphism `f : X ⟶ Y` with quasi-compact target, there is `N : ℕ` such that for
every object `K` of `D_QCoh(𝒪_X)` whose cohomology sheaves vanish in degrees `> n`, the
cohomology sheaves of `Rf_* K` vanish in degrees `> n + N`. The complexes may be unbounded
([Stacks, Lemma 36.4.1](https://stacks.math.columbia.edu/tag/08D5)). -/
theorem exists_totalDirectImage_isLE [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [CompactSpace Y] :
    ∃ N : ℕ, ∀ ⦃K : DerivedCategory X.Modules⦄, DQCoh X K → ∀ n : ℤ, K.IsLE n →
      (f.totalDirectImage.obj K).IsLE (n + N) := by
  -- A finite affine cover of the quasi-compact target.
  obtain ⟨s, hs⟩ := (TopologicalSpace.Opens.isCompactElement_iff (⊤ : Y.Opens)).2
    isCompact_univ |>.exists_finset_of_le_iSup (fun V : Y.affineOpens ↦ V.val)
      (iSup_affineOpens_eq_top Y).ge
  choose N hN using fun V : Y.affineOpens ↦
    have : IsAffine V.val := V.property
    have : CompactSpace (f ⁻¹ᵁ V.val) := QuasiCompact.compactSpace_of_compactSpace (f ∣_ V.val)
    have : QuasiSeparatedSpace (f ⁻¹ᵁ V.val) := quasiSeparatedSpace_of_quasiSeparated (f ∣_ V.val)
    exists_totalDirectImage_isLE_of_isAffine_target (f ∣_ V.val)
  refine ⟨s.sup N, fun K hK n hn ↦ ?_⟩
  refine totalDirectImage_isLE_of_iSup_eq_top f (fun V : s ↦ V.val.val)
    (top_le_iff.1 (hs.trans_eq (iSup_subtype'' _ _).symm)) _ fun V ↦ ?_
  let W := f ⁻¹ᵁ V.val.val
  have : (W.ι.derivedRestrict.obj K).IsLE n :=
    (Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.isLE_obj TStructure.t TStructure.t K n
  have : ((f ∣_ V.val.val).totalDirectImage.obj (W.ι.derivedRestrict.obj K)).IsLE
      (n + N V.val) :=
    hN V.val (DQCoh.restrict _ hK) n this
  have : N V.val ≤ s.sup N := Finset.le_sup V.property
  exact TStructure.t.isLE_of_le _ (n + N V.val) _ (by lia)

end AlgebraicGeometry.Scheme.Hom
