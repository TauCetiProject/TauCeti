/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Ramification
public import TauCeti.AlgebraicGeometry.PuncturedSpectrum
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Regular
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.FiniteEtale.FiniteNormal
import TauCeti.AlgebraicGeometry.FiniteEtale.HartogsExtension
import TauCeti.AlgebraicGeometry.FiniteEtale.RegularDivisor
import TauCeti.AlgebraicGeometry.FiniteEtale.SpreadingOut
import TauCeti.AlgebraicGeometry.FiniteEtale.ZariskiLocal
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.TamelyRamifiedAlong
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Extending finite étale covers unramified in codimension one

Let `X` be a locally Noetherian scheme and `U` a dense open subscheme such that the local rings of
`X` at the points outside `U` are regular. A finite étale cover of `U` which is unramified over `X`
in codimension one (`AlgebraicGeometry.Scheme.Hom.IsUnramifiedInCodimOne`) is the restriction of a
finite étale cover of `X` (Stacks, Lemma 58.31.2 (0H2W)). In particular, this holds when `U` is the
complement of a regular divisor `D`, that is, an effective Cartier divisor whose local rings are
regular (Stacks, Lemma 58.31.3 (0EYE)): then `U` is dense, and `X` is regular at the points of `D`.

The proof first extends the cover `V` across one codimension-one point `ξ ∉ U` at a time. The proper
generizations of `ξ` lie in the dense open `U`, so `V` restricts to a cover of the punctured
spectrum of the discrete valuation ring `𝒪_{X,ξ}`. This is the restriction of `Spec B` for a finite
normal `𝒪_{X,ξ}`-algebra `B`, which is étale because `V` is unramified at `ξ`, and the resulting
extension of `V` to `Spec 𝒪_{X,ξ}` spreads out to an open neighbourhood of `ξ`. Extending covers is
a Zariski local problem where `X` is normal
(`TauCeti.FiniteEtaleScheme.essImage_pullback_of_openCover`), so `V` extends to the union `X₁` of
all these neighbourhoods. The points outside `X₁` have regular local rings of dimension at least
two, and purity for these
(`TauCeti.FiniteEtaleScheme.essSurj_pullback_ι_of_isRegularLocalRing_stalk_of_two_le_ringKrullDim`)
extends the cover from `X₁` to `X`.

## Main results

* `TauCeti.FiniteEtaleScheme.essImage_pullback_puncturedSpectrum_ι_of_isUnramifiedInCodimOne`: over
  a discrete valuation ring, a finite étale cover of the generic point which is unramified in
  codimension one extends to a finite étale cover of the whole spectrum.
* `TauCeti.FiniteEtaleScheme.essImage_pullback_ι_of_isUnramifiedInCodimOne`: extension across a
  complement of regular points.
* `TauCeti.FiniteEtaleScheme.essImage_pullback_support_compl_ι_of_isUnramifiedInCodimOne`:
  extension across a regular divisor.

## References

* [The Stacks Project, Lemma 58.31.2](https://stacks.math.columbia.edu/tag/0H2W).
* [The Stacks Project, Lemma 58.31.3](https://stacks.math.columbia.edu/tag/0EYE).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

/-- **Extension over a discrete valuation ring.** Let `A` be a discrete valuation ring. A finite
étale cover of the punctured spectrum of `A`, that is, of its generic point, which is unramified
over `Spec A` in codimension one is the restriction of a finite étale cover of `Spec A`. -/
theorem essImage_pullback_puncturedSpectrum_ι_of_isUnramifiedInCodimOne {A : Type u} [CommRing A]
    [IsDomain A] [IsDiscreteValuationRing A]
    (V : FiniteEtaleScheme (IsLocalRing.puncturedSpectrum A).toScheme)
    (hV : V.obj.hom.IsUnramifiedInCodimOne) :
    (pullback (IsLocalRing.puncturedSpectrum A).ι).essImage V := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hU : IsLocalRing.puncturedSpectrum A = PrimeSpectrum.basicOpen π := by
    simpa using IsLocalRing.puncturedSpectrum_eq_iSup_basicOpen A (s := {π})
      (by rw [← hπ.maximalIdeal_eq, (IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical])
  have hπ0 : π ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hπ.ne_zero
  -- `V` is the restriction of `Spec B` for a finite normal `A`-algebra `B`.
  obtain ⟨B, ⟨e⟩⟩ := (IsLocalRing.restrictPuncturedSpec_essSurj (A := A)).mem_essImage V
  let S := B.unop.obj
  obtain ⟨_, _, hnormal, het⟩ := (IsLocalRing.finiteNormalPuncturedEtale_iff A _).mp B.unop.property
  let p := Spec.map (CommRingCat.ofHom (algebraMap A S))
  have : IsFinite p := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr ‹_›)
  -- The restriction of `Spec B` is unramified in codimension one, so `B` is unramified along `π`.
  have hp : (p ∣_ IsLocalRing.puncturedSpectrum A).IsUnramifiedInCodimOne := by
    let i : V.obj.left ≅ p ⁻¹ᵁ IsLocalRing.puncturedSpectrum A :=
      ((finiteEtaleSchemeProperty _).ι ⋙ Over.forget _).mapIso e.symm ≪≫
        pullbackRestrictIsoRestrict p _
    have hi : i.hom ≫ p ∣_ IsLocalRing.puncturedSpectrum A = V.obj.hom := by
      have he : e.inv.hom.left ≫ Limits.pullback.snd p (IsLocalRing.puncturedSpectrum A).ι =
        V.obj.hom := Over.w e.inv.hom
      rw [← he, ← pullbackRestrictIsoRestrict_hom_morphismRestrict]
      exact Category.assoc _ _ _
    rw [← hi] at hV
    exact hV.of_comp i.hom fun ξ _ ↦ inferInstance
  have haS : algebraMap A S π ∈ nonZeroDivisors S :=
    mem_nonZeroDivisors_iff_right.mpr fun s hs ↦ by
      rw [mul_comm, ← Algebra.smul_def] at hs
      exact (smul_eq_zero_iff_right hπ.ne_zero).mp hs
  have : (Ideal.span {π}).IsMaximal := hπ.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal A
  let := Ideal.Quotient.field (Ideal.span {π})
  have hunr : TauCeti.Algebra.IsUnramifiedAlong A S π := by
    rw [hU] at hp
    exact (isUnramifiedInCodimOne_spec_iff hπ0 haS fun Q _ _ ↦ hnormal Q).mp hp
  -- So `B` is étale over `A`, and `Spec B` extends `V`.
  have : Algebra.FormallyEtale A (Localization.Away (algebraMap A S π)) :=
    Algebra.basicOpen_subset_etaleLocus_iff.mp fun Q hQ ↦
      Algebra.mem_etaleLocus_iff.mpr (het Q.asIdeal fun hQm ↦ hQ (Ideal.mem_comap.mp
        (hQm.ge (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π))))
  have : Algebra.Etale A S :=
    TauCeti.Algebra.etale_of_isUnramifiedAlong hπ0 haS (fun Q _ _ ↦ hnormal Q) hunr
  have : Etale p := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  exact ⟨ofHom p, ⟨ObjectProperty.isoMk _ ((finiteEtaleSchemeProperty _).ι.mapIso e)⟩⟩

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {U : X.Opens}

omit [IsLocallyNoetherian X] in
/-- A point outside a retrocompact dense open has codimension at least one. -/
private theorem one_le_coheight_of_notMem [QuasiCompact U.ι] (hU : Dense (U : Set X)) {x : X}
    (hx : x ∉ U) : 1 ≤ Order.coheight x := by
  have := Opens.isDominant_ι hU
  obtain ⟨u, hu⟩ := U.ι.exists_specializes_of_isDominant x
  exact Order.one_le_iff_pos.mpr <| Order.coheight_pos.mpr fun hmax ↦ hx <|
    (Scheme.le_iff_specializes.mp (hmax (Scheme.le_iff_specializes.mpr hu))).mem_open
      U.isOpen u.property

/-- A finite étale cover `V` of a dense open `U`, unramified over `X` in codimension one, extends to
an open `W ⊇ U` containing any given codimension-one point `ξ ∉ U` at which `X` is regular. -/
private theorem exists_essImage_pullback_homOfLE (hU : Dense (U : Set X))
    (hreg : ∀ ξ : CodimensionOnePoint X, (ξ : X) ∉ U → IsRegularLocalRing (X.presheaf.stalk ξ))
    (V : FiniteEtaleScheme U) (hV : V.obj.hom.IsUnramifiedInCodimOne)
    (ξ : CodimensionOnePoint X) (hξ : (ξ : X) ∉ U) :
    ∃ (W : X.Opens) (hW : U ≤ W), (ξ : X) ∈ W ∧ (pullback (X.homOfLE hW)).essImage V := by
  let g := X.fromSpecStalk (ξ : X)
  have := hreg ξ hξ
  -- The proper generizations of `ξ` lie in `U`, so the preimage of `U` in `Spec 𝒪_{X,ξ}` is the
  -- punctured spectrum.
  have hT : g ⁻¹ᵁ U = IsLocalRing.puncturedSpectrum (X.presheaf.stalk (ξ : X)) := by
    refine Scheme.fromSpecStalk_preimage_eq_puncturedSpectrum hξ fun y hy hyξ ↦ ?_
    by_contra hne
    have h1 := one_le_coheight_of_notMem hU hy
    have h2 := Order.coheight_add_one_le (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hyξ)
      fun h ↦ hne (hyξ.antisymm (Scheme.le_iff_specializes.mp h)).eq)
    rw [ξ.property] at h2
    exact absurd ((add_le_add_left h1 1).trans h2) (by norm_num)
  have hclosed (ζ : CodimensionOnePoint (Spec (X.presheaf.stalk (ξ : X))))
      (hζ : (ζ : Spec (X.presheaf.stalk (ξ : X))) ∉ g ⁻¹ᵁ U) : g ζ = ξ := by
    rw [hT] at hζ
    rw [not_not.mp ((IsLocalRing.mem_puncturedSpectrum_iff _ _).not.mp hζ)]
    exact Scheme.fromSpecStalk_closedPoint
  -- The restriction of `V` to the punctured spectrum is unramified in codimension one, so it
  -- extends to `Spec 𝒪_{X,ξ}`.
  have hVT : ((pullback (g ∣_ U)).obj V).obj.hom.IsUnramifiedInCodimOne :=
    hV.baseChange g (fun ζ hζ ↦ by rw [hclosed ζ hζ, ξ.property])
      (fun ζ hζ ↦ by rw [hclosed ζ hζ]; infer_instance) fun ζ _ ↦ inferInstance
  have key {T : (Spec (X.presheaf.stalk (ξ : X))).Opens}
      (hT : T = IsLocalRing.puncturedSpectrum (X.presheaf.stalk (ξ : X)))
      (V' : FiniteEtaleScheme T) (hV' : V'.obj.hom.IsUnramifiedInCodimOne) :
      (pullback T.ι).essImage V' := by
    subst hT
    exact essImage_pullback_puncturedSpectrum_ι_of_isUnramifiedInCodimOne V' hV'
  obtain ⟨Y, ⟨e⟩⟩ := key hT _ hVT
  -- The extension spreads out to a neighbourhood of `ξ`.
  obtain ⟨W, hW, hξW, V', ⟨e'⟩, -⟩ :=
    exists_pullback_iso_of_isPullback_fromSpecStalk (isPullback_morphismRestrict g U) V Y e
  exact ⟨W, hW, hξW, V', ⟨e'⟩⟩

/-- **Extension of finite étale covers across a complement of regular points.** Let `X` be a locally
Noetherian scheme and `U` a dense open subscheme such that the local ring `𝒪_{X,x}` is regular at
every point `x ∉ U`. A finite étale cover of `U` which is unramified over `X` in codimension one is
the restriction of a finite étale cover of `X`. -/
@[stacks 0H2W]
theorem essImage_pullback_ι_of_isUnramifiedInCodimOne (hU : Dense (U : Set X))
    (hreg : ∀ x : X, x ∉ U → IsRegularLocalRing (X.presheaf.stalk x))
    (V : FiniteEtaleScheme U) (hV : V.obj.hom.IsUnramifiedInCodimOne) :
    (pullback U.ι).essImage V := by
  -- Let `X₁` be the union of all opens `W ⊇ U` to which `V` extends.
  let J := {W : X.Opens // ∃ hW : U ≤ W, (pullback (X.homOfLE hW)).essImage V}
  let X₁ : X.Opens := ⨆ W : J, W.val
  have hUX₁ : U ≤ X₁ := le_iSup (fun W : J ↦ W.val)
    ⟨U, le_rfl, V, ⟨eqToIso (by rw [Scheme.homOfLE_rfl]) ≪≫ pullbackId.app V⟩⟩
  let j := X.homOfLE hUX₁
  have : IsDominant j := Opens.isDominant_homOfLE hU hUX₁
  have : QuasiCompact j := by
    have : QuasiCompact (j ≫ X₁.ι) := by rw [X.homOfLE_ι]; infer_instance
    exact .of_comp j X₁.ι
  -- Extension is Zariski local where `X` is normal, so `V` extends to `X₁`.
  have hX₁ : (pullback j).essImage V := by
    refine essImage_pullback_of_openCover (fun (x : X₁.toScheme) hx ↦ ?_)
      (Scheme.Opens.iSupOpenCover fun W : J ↦ W.val) V ?_
    · have hxU : X₁.ι x ∉ U := fun h ↦ by
        obtain ⟨u, hu⟩ := U.range_ι.ge h
        exact hx ⟨u, X₁.ι.injective (by rw [← Scheme.Hom.comp_apply, X.homOfLE_ι, hu])⟩
      have := hreg _ hxU
      exact (X₁.ι.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion x).mp
        ⟨inferInstance, inferInstance⟩
    · rintro ⟨W, hW, V', ⟨e⟩⟩
      let w := X.homOfLE (le_iSup (fun W : J ↦ W.val) ⟨W, hW, V', ⟨e⟩⟩)
      have hfac : Limits.pullback.snd j w = Limits.pullback.fst j w ≫ X.homOfLE hW := by
        rw [← cancel_mono w, ← Limits.pullback.condition, Category.assoc, X.homOfLE_homOfLE]
      exact ⟨V', ⟨eqToIso (congrArg (fun k ↦ (pullback k).obj V') hfac) ≪≫
        (pullbackComp _ _).app V' ≪≫ (pullback _).mapIso e⟩⟩
  obtain ⟨V₁, ⟨e₁⟩⟩ := hX₁
  -- The points outside `X₁` have codimension at least two, so the extension to `X₁` extends to `X`.
  have hdim (x : X) (hx : x ∉ X₁) : 2 ≤ ringKrullDim (X.presheaf.stalk x) := by
    have hxU : x ∉ U := fun h ↦ hx (hUX₁ h)
    have hne : Order.coheight x ≠ 1 := fun h ↦ by
      obtain ⟨W, hW, hxW, hVW⟩ :=
        exists_essImage_pullback_homOfLE hU (fun ξ ↦ hreg ξ) V hV ⟨x, h⟩ hxU
      exact hx (le_iSup (fun W : J ↦ W.val) ⟨W, hW, hVW⟩ hxW)
    have h2 : 1 + 1 ≤ Order.coheight x :=
      Order.add_one_le_of_lt ((one_le_coheight_of_notMem hU hxU).lt_of_ne' hne)
    rw [one_add_one_eq_two] at h2
    exact (WithBot.coe_le_coe.mpr h2).trans_eq (ringKrullDim_stalk_eq_coheight x).symm
  obtain ⟨Y, ⟨e⟩⟩ :=
    (essSurj_pullback_ι_of_isRegularLocalRing_stalk_of_two_le_ringKrullDim X₁
      (fun x hx ↦ hreg x fun h ↦ hx (hUX₁ h)) hdim).mem_essImage V₁
  exact ⟨Y, ⟨eqToIso (congrArg (fun k ↦ (pullback k).obj Y) (X.homOfLE_ι hUX₁).symm) ≪≫
    (pullbackComp _ _).app Y ≪≫ (pullback _).mapIso e ≪≫ e₁⟩⟩

/-- **Extension of finite étale covers across a regular divisor.** Let `X` be a locally Noetherian
scheme and `D` a regular divisor on `X`: an effective Cartier divisor, with ideal sheaf `I`, whose
local rings are regular. A finite étale cover of `X ∖ D` which is unramified over `X` in codimension
one is the restriction of a finite étale cover of `X`. -/
@[stacks 0EYE]
theorem essImage_pullback_support_compl_ι_of_isUnramifiedInCodimOne {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier)
    (hD : ∀ y : I.subscheme, IsRegularLocalRing (I.subscheme.presheaf.stalk y))
    (V : FiniteEtaleScheme I.support.compl) (hV : V.obj.hom.IsUnramifiedInCodimOne) :
    (pullback (Scheme.Opens.ι I.support.compl)).essImage V :=
  essImage_pullback_ι_of_isUnramifiedInCodimOne hI.dense_support_compl
    (fun _ hx ↦ hI.isRegularLocalRing_stalk_of_mem_support hD (not_not.mp hx)) V hV

end TauCeti.FiniteEtaleScheme
