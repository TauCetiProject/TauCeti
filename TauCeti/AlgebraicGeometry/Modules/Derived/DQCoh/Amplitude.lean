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
  -- Mapping a quotient object unfolds to the quotient of the mapped complex;
  -- `F.rightDerivedFunctor` is definitionally `f.totalDirectImage`.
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
  obtain ⟨T₁, T₂, hT₁, hT₂, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩, ⟨e₄⟩, ⟨e₅⟩⟩ :=
    f.exists_totalDirectImage_two_opens_triangles U V hUV K
  let l := X.homOfLE (inf_le_left : U ⊓ V ≤ U)
  have hKU : (U.ι.derivedRestrict.obj K).IsLE n :=
    (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.isLE_obj TStructure.t TStructure.t K n
  have hKV : (V.ι.derivedRestrict.obj K).IsLE n :=
    (Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.isLE_obj TStructure.t TStructure.t K n
  have hKW : (l.derivedRestrict.obj (U.ι.derivedRestrict.obj K)).IsLE n :=
    (Scheme.Modules.restrictFunctor l).mapDerivedCategory.isLE_obj TStructure.t TStructure.t _ n
  have : T₂.obj₁.IsLE (n + b) :=
    have := hV (DQCoh.restrict V.ι hK) n hKV
    TStructure.t.isLE_of_iso e₄ _
  have : T₂.obj₂.IsLE (n + c) :=
    have := hW (DQCoh.restrict l (DQCoh.restrict U.ι hK)) n hKW
    TStructure.t.isLE_of_iso e₅ _
  have : (T₂.obj₁⟦(1 : ℤ)⟧).IsLE (n + b - 1) :=
    TStructure.t.isLE_shift _ (n + b) 1 _
  have : T₂.obj₃.IsLE (n + max b c) :=
    TStructure.t.isLE₂ _ (rot_of_distTriang _ hT₂) _
      (TStructure.t.isLE_of_le T₂.obj₂ (n + c) _)
      (TStructure.t.isLE_of_le (T₂.obj₁⟦(1 : ℤ)⟧) (n + b - 1) _)
  have : T₁.obj₃.IsLE (n + max b c) := TStructure.t.isLE_of_iso e₃ _
  have : T₁.obj₂.IsLE (n + a) :=
    have := hU (DQCoh.restrict U.ι hK) n hKU
    TStructure.t.isLE_of_iso e₂ _
  have : (T₁.obj₃⟦(-1 : ℤ)⟧).IsLE (n + max b c + 1) :=
    TStructure.t.isLE_shift _ (n + max b c) (-1) _
  have : T₁.obj₁.IsLE (n + max a (max b c + 1)) :=
    TStructure.t.isLE₂ _ (inv_rot_of_distTriang _ hT₁) _
      (TStructure.t.isLE_of_le (T₁.obj₃⟦(-1 : ℤ)⟧) (n + max b c + 1) _)
      (TStructure.t.isLE_of_le T₁.obj₂ (n + a) _)
  exact TStructure.t.isLE_of_iso e₁.symm _

/-- **Affine targets.** Over an affine target, Mayer–Vietoris induction on the quasi-compact
quasi-separated opens of a quasi-compact quasi-separated source gives a uniform bound. -/
private theorem exists_totalDirectImage_isLE_of_isAffine_target
    [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y) [IsAffine Y] [CompactSpace X]
    [QuasiSeparatedSpace X] :
    ∃ N : ℕ, ∀ ⦃K : DerivedCategory X.Modules⦄, DQCoh X K → ∀ n : ℤ, K.IsLE n →
      (f.totalDirectImage.obj K).IsLE (n + N) := by
  let P (N : ℕ) {T : Scheme.{u}} (j : T ⟶ X) :=
    ∀ ⦃L : DerivedCategory T.Modules⦄, DQCoh T L → ∀ n : ℤ, L.IsLE n →
      ((j ≫ f).totalDirectImage.obj L).IsLE (n + N)
  obtain ⟨N, hN⟩ := Scheme.Opens.exists_forall_openImmersion_of_isCompact_isQuasiSeparated ⊤ P
    (fun a b c ↦ max a (max b c + 1)) isCompact_univ isQuasiSeparated_univ
    (fun U hU ↦ ⟨0, fun j _ hj L hL n _ ↦ by
      have := j.isAffine_of_isAffineOpen_opensRange (hj ▸ hU)
      simpa using totalDirectImage_isLE_of_isAffine (j ≫ f) hL n⟩) (by
      intro T j _ A B hAB a b c hA hB hW L hL n _
      have := totalDirectImage_isLE_of_two_opens (j ≫ f) A B hAB (a := a) (b := b) (c := c)
        (fun hM m hm ↦ by simpa only [Category.assoc] using hA hM m hm)
        (fun hM m hm ↦ by simpa only [Category.assoc] using hB hM m hm)
        (fun hM m hm ↦ by simpa only [Category.assoc] using hW hM m hm) hL n
      simpa only [Nat.cast_max, Nat.cast_add, Nat.cast_one] using this)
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
