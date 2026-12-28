/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.PreAdicSpace
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.PairEquiv
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Lift

/-!
# Morphisms from affinoid untilts into the period domain `𝒴`

Let `R` be a perfect ring of characteristic `p` with an element `ϖ`, give the Witt vectors `𝕎 R`
the `(p, [ϖ])`-adic topology, and let `𝒴 = D(p) ∩ D([ϖ]) ⊆ Spa(𝕎 R, 𝕎 R)` be the period domain of
the Fargues–Fontaine curve (`TauCeti.FarguesFontaine.spaYPreAdicSpace`). This file describes the
morphisms of pre-adic spaces from an affinoid `Spa(B, B⁺)` into `𝒴`.

A continuous ring homomorphism `g : 𝕎 R →+* B⁺` induces `Spa(B, B⁺) ⟶ Spa(𝕎 R, 𝕎 R)`, and when
`p` and `g [ϖ]` are units of `B` no point of `Spa(B, B⁺)` is sent outside `𝒴`, since no valuation
vanishes on a unit; so the morphism factors through `𝒴` (`TauCeti.FarguesFontaine.spaYComap`).
For complete Hausdorff `B` and `𝕎 R` every morphism `Spa(B, B⁺) ⟶ 𝒴` arises in this way from a
unique `g`, by Huber's description of morphisms into an affinoid and the characterisation of units
of a complete Huber ring as the elements vanishing at no point of its adic spectrum
(`TauCeti.FarguesFontaine.spaYHomEquiv`). Such a morphism can only exist when `p` is a unit of `B`
(`TauCeti.FarguesFontaine.isUnit_natCast_of_hom_spaYPreAdicSpace`): a nonzero ring of
characteristic `p` admits no morphism to `𝒴`.

When `B` is an untilt, a complete uniform Tate ring with tilt `B♭` and integral tilt `B♭⁺`, the
bounded Witt–`θ` correspondence `TauCeti.Perfectoid.uniformTilt.continuousWittVectorHomEquiv`
rewrites the ring homomorphisms `g` as the continuous `f : R →+* B♭⁺` with `f ϖ` a unit of `B♭`,
through `g = θ_B ∘ W(f)` (`TauCeti.FarguesFontaine.spaYHomTiltEquiv`), and the morphism attached
to `f` sends `[x]` to `f(x)♯`. For `R = O_F`, the valuation ring of a perfectoid field `F` of
characteristic `p`, and an untilt `B` over `ℚ_p` of the coordinate ring of an affinoid perfectoid
test space `T`, these `f` are the ring-theoretic form of the maps `T → Spa(F, O_F)`: this is the
first coordinate of the point bijection `𝒴^◇(T) ≃ Hom(T, Spa(F, O_F)) × Spd(ℚ_p)(T)`, for a fixed
untilt of `T`.

## Main definitions

* `TauCeti.FarguesFontaine.spaYComap`: the morphism `Spa(B, B⁺) ⟶ 𝒴` of a continuous
  `g : 𝕎 R →+* B⁺` with `p` and `g [ϖ]` units of `B`.
* `TauCeti.FarguesFontaine.spaYHomEquiv`: morphisms `Spa(B, B⁺) ⟶ 𝒴` are the continuous
  `g : 𝕎 R →+* B⁺` with `g [ϖ]` a unit, when `p` is a unit of `B`.
* `TauCeti.FarguesFontaine.spaYHomTiltEquiv`: for an untilt `B`, morphisms `Spa(B, B⁺) ⟶ 𝒴` are
  the continuous `f : R →+* B♭⁺` with `f ϖ` a unit of `B♭`.

## Main results

* `TauCeti.FarguesFontaine.spaYComap_base_val`: on points, `spaYComap g` is `v ↦ v ∘ g`.
* `TauCeti.FarguesFontaine.spaYComap_comp_ofRestrict`: composed with `𝒴 ⊆ Spa(𝕎 R, 𝕎 R)`,
  `spaYComap g` is the morphism induced by `g`.
* `TauCeti.FarguesFontaine.presentationLimitPreAdicSpacePairComap_comp_spaYComap`: naturality of
  `spaYComap` in the Huber pair `(B, B⁺)`.
* `TauCeti.FarguesFontaine.isUnit_natCast_of_hom_spaYPreAdicSpace`: `p` is a unit of `B` as soon as
  there is a morphism `Spa(B, B⁺) ⟶ 𝒴`.
* `TauCeti.FarguesFontaine.spaYHomEquiv_spaYHomTiltEquiv_symm_apply_teichmuller`: the morphism
  attached to a tilted map `f` sends `[x]` to `f(x)♯`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.1.2 and its proof, and §II.1.17.
* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), Proposition 2.1.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Proposition 7.52 and
  Proposition 8.19.
-/

public section

noncomputable section

universe v

namespace TauCeti.FarguesFontaine

open AlgebraicGeometry _root_.CategoryTheory Opposite _root_.TopologicalSpace Topology
open TauCeti.Huber TauCeti.ValuationSpectrum _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R] {ϖ : R}

/-! ### Morphisms into `𝒴` from ring homomorphisms -/

section Comap

variable [TopologicalSpace (WittVector p R)] [IsTopologicalRing (WittVector p R)]
  (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  {B : Type v} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {T : Pair B} {P' : PairOfDefinition B} (hT : P'.ringOfDefinition ≤ T.plus)
  (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
    (presentationLimitPresheaf P' T.plus))

/-- The morphism `Spa(B, B⁺) ⟶ Spa(𝕎 R, 𝕎 R)` induced by a continuous `g : 𝕎 R →+* B⁺`. -/
private def spaComapOfRingHom (g : WittVector p R →+* T.plus) (hg : Continuous g) :
    presentationLimitPreAdicSpace P' T.plus T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶
      spaPreAdicSpace P hI :=
  presentationLimitPreAdicSpaceComap (P := P) (T.plus.subtype.comp g)
    (continuous_subtypeVal.comp hg) (fun a _ ↦ (g a).property) (fun a _ ↦ hI.isPowerBounded a)
    T.isRingOfIntegralElements.isPowerBounded_of_mem le_top hT hsheaf

private theorem spaComapOfRingHom_base_val (g : WittVector p R →+* T.plus) (hg : Continuous g)
    (x : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT) :
    ((spaComapOfRingHom P hI hT hsheaf g hg).base x : spa (⊤ : Subring (WittVector p R))).val =
      comap (T.plus.subtype.comp g) (x : spa T.plus).val :=
  presentationLimitPreAdicSpaceComap_base_val ..

/-- **The morphism into `𝒴` defined by a ring homomorphism.** Let `(B, B⁺)` be a Huber pair with
sheafy `Spa(B, B⁺)` in which `p` is a unit, and let `g : 𝕎 R →+* B⁺` be continuous with `g [ϖ]` a
unit of `B`. The morphism `Spa(B, B⁺) ⟶ Spa(𝕎 R, 𝕎 R)` induced by `g` factors through the open
`𝒴 = D(p) ∩ D([ϖ])`, as no valuation vanishes on a unit, and `spaYComap g` is the resulting
morphism into `𝒴`. On points it is `v ↦ v ∘ g` (`spaYComap_base_val`). -/
def spaYComap (g : WittVector p R →+* T.plus) (hg : Continuous g)
    (hp : IsUnit (p : B)) (hϖ : IsUnit (g (teichmuller p ϖ) : B)) :
    presentationLimitPreAdicSpace P' T.plus T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶
      spaYPreAdicSpace P hI :=
  -- the inclusion of `𝒴` is typed into `Spa(𝕎 R, 𝕎 R)` rather than into the underlying space of
  -- its pre-adic space, so the open-immersion instance of the inclusion is supplied by hand
  @PreAdicSpace.IsOpenImmersion.lift _ _ _
    ((spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ))
    (PreAdicSpace.IsOpenImmersion.ofRestrict _ _) (spaComapOfRingHom P hI hT hsheaf g hg) (by
      rintro _ ⟨x, rfl⟩
      have hx := spaComapOfRingHom_base_val P hI hT hsheaf g hg x
      exact ⟨⟨_, comap_mem_spaY hp hϖ (hx ▸ Subtype.property _)⟩,
        Subtype.ext ((spaYInclusion_apply_val ϖ _).trans hx.symm)⟩)

/-- **`spaYComap` lifts the comap morphism.** Composing `spaYComap g` with the inclusion
`𝒴 ⊆ Spa(𝕎 R, 𝕎 R)` gives the morphism `Spa(B, B⁺) ⟶ Spa(𝕎 R, 𝕎 R)` induced by `g`; as the
inclusion is a monomorphism, this determines `spaYComap g`. -/
theorem spaYComap_comp_ofRestrict (g : WittVector p R →+* T.plus) (hg : Continuous g)
    (hp : IsUnit (p : B)) (hϖ : IsUnit (g (teichmuller p ϖ) : B)) :
    spaYComap P hI hT hsheaf g hg hp hϖ ≫
        (spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ) =
      presentationLimitPreAdicSpaceComap (P := P) (T.plus.subtype.comp g)
        (continuous_subtypeVal.comp hg) (fun a _ ↦ (g a).property) (fun a _ ↦ hI.isPowerBounded a)
        T.isRingOfIntegralElements.isPowerBounded_of_mem le_top hT hsheaf :=
  @PreAdicSpace.IsOpenImmersion.lift_fac _ _ _ _
    (PreAdicSpace.IsOpenImmersion.ofRestrict _ _) _ _

/-- On points, `spaYComap` is pullback of valuations along `g`. -/
@[simp]
theorem spaYComap_base_val (g : WittVector p R →+* T.plus) (hg : Continuous g)
    (hp : IsUnit (p : B)) (hϖ : IsUnit (g (teichmuller p ϖ) : B))
    (x : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT) :
    ((spaYComap P hI hT hsheaf g hg hp hϖ).base x).val =
      comap (T.plus.subtype.comp g) (x : spa T.plus).val := by
  refine Eq.trans ?_ (spaComapOfRingHom_base_val P hI hT hsheaf g hg x)
  rw [show spaComapOfRingHom P hI hT hsheaf g hg = _ from
    (spaYComap_comp_ofRestrict P hI hT hsheaf g hg hp hϖ).symm]
  -- the point map of a composite is the composite of the point maps by definition
  exact (spaYInclusion_apply_val ϖ _).symm

/-- **Naturality in the source.** Precomposing `spaYComap g` with the morphism
`Spa(C, C⁺) ⟶ Spa(B, B⁺)` induced by a morphism of Huber pairs `ψ : (B, B⁺) → (C, C⁺)` gives the
morphism of `ψ ∘ g`. -/
theorem presentationLimitPreAdicSpacePairComap_comp_spaYComap {C : Type v} [CommRing C]
    [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C] {U : Pair C}
    {P'' : PairOfDefinition C} (hU : P''.ringOfDefinition ≤ U.plus)
    (hsheafU : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa U.plus))
      (presentationLimitPresheaf P'' U.plus))
    (ψ : Pair.Hom T U) (g : WittVector p R →+* T.plus) (hg : Continuous g)
    (hp : IsUnit (p : B)) (hϖ : IsUnit (g (teichmuller p ϖ) : B)) :
    presentationLimitPreAdicSpacePairComap P' P'' hT hU hsheafU ψ ≫
        spaYComap P hI hT hsheaf g hg hp hϖ =
      spaYComap P hI hU hsheafU ((ψ.toRingHom.restrict T.plus U.plus ψ.map_mem_plus).comp g)
        ((ψ.continuous_toRingHom.comp (continuous_subtypeVal.comp hg)).subtype_mk _)
        (by simpa using hp.map ψ.toRingHom) (hϖ.map ψ.toRingHom) := by
  have := PreAdicSpace.IsOpenImmersion.ofRestrict (spaPreAdicSpace P hI)
    (isOpenEmbedding_spaYInclusion p ϖ)
  refine (cancel_mono ((spaPreAdicSpace P hI).ofRestrict
    (isOpenEmbedding_spaYInclusion p ϖ))).mp ?_
  refine (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (spaYComap_comp_ofRestrict ..)).trans <|
      Eq.trans ?_ (spaYComap_comp_ofRestrict ..).symm
  rw [presentationLimitPreAdicSpacePairComap_def]
  exact (presentationLimitPreAdicSpaceComap_comp (P := P) (T.plus.subtype.comp g)
    (continuous_subtypeVal.comp hg) (fun a _ ↦ (g a).property) ψ.toRingHom
    ψ.continuous_toRingHom ψ.map_mem_plus (fun a _ ↦ hI.isPowerBounded a)
    T.isRingOfIntegralElements.isPowerBounded_of_mem
    U.isRingOfIntegralElements.isPowerBounded_of_mem le_top hT hU hsheaf hsheafU).symm.trans
    (presentationLimitPreAdicSpaceComap_congr (RingHom.ext fun _ ↦ rfl) ..)

end Comap

/-! ### Morphisms into `𝒴` are ring homomorphisms -/

section HomEquiv

variable [UniformSpace (WittVector p R)] [IsUniformAddGroup (WittVector p R)]
  [IsTopologicalRing (WittVector p R)] [CompleteSpace (WittVector p R)]
  [T0Space (WittVector p R)]
  (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  {B : Type v} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsHuberRing B]
  {T : Pair B} {P' : PairOfDefinition B} (hT : P'.ringOfDefinition ≤ T.plus)
  (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
    (presentationLimitPresheaf P' T.plus))

/-- The ring homomorphism `𝕎 R → B` of a morphism `Spa(B, B⁺) ⟶ 𝒴`: pullback on global sections
of its composite with the inclusion of `𝒴` into `Spa(𝕎 R, 𝕎 R)`. -/
private def homRingHom
    (f : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶ spaYPreAdicSpace P hI) :
    WittVector p R →+* B :=
  presentationLimitHomRingHom P ⊤ _ le_top P' T.plus _ hT
    (f ≫ (spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ))

private theorem homRingHom_mem_plus
    (f : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶ spaYPreAdicSpace P hI)
    (a : WittVector p R) : homRingHom P hI hT f a ∈ T.plus :=
  have := T.isRingOfIntegralElements.isIntegrallyClosedIn
  presentationLimitHomRingHom_mem_plus P ⊤ _ le_top P' T.plus _ hT
    T.isRingOfIntegralElements.isOpen _ (Subring.mem_top a)

include hsheaf in
/-- A morphism `Spa(B, B⁺) ⟶ 𝒴` is pullback of valuations along its ring homomorphism. -/
private theorem comap_homRingHom
    (f : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶ spaYPreAdicSpace P hI)
    (x : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT) :
    comap (homRingHom P hI hT f) (x : spa T.plus).val = (f.base x).val := by
  have h := presentationLimitPreAdicSpaceComap_presentationLimitHomRingHom P ⊤ _ le_top P' T.plus
    _ hT hsheaf (f ≫ (spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ))
    (fun a _ ↦ homRingHom_mem_plus P hI hT f a)
  have h' := congrArg (fun k ↦ (k.base x : spa (⊤ : Subring (WittVector p R))).val) h
  -- the point map of a composite is the composite of the point maps by definition
  refine Eq.trans ?_ (h'.trans (spaYInclusion_apply_val ϖ _))
  exact (presentationLimitPreAdicSpaceComap_base_val ..).symm

include hsheaf in
private theorem isUnit_homRingHom
    (f : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶ spaYPreAdicSpace P hI)
    {a : WittVector p R} (ha : ∀ v ∈ spaY p ϖ, a ∉ v.supp) : IsUnit (homRingHom P hI hT f a) := by
  refine (isUnit_iff_forall_mem_spa_notMem_supp T.plus
    T.isRingOfIntegralElements.le_powerBoundedSubring _).mpr fun v hv ↦ ?_
  have h := ha _ ((comap_homRingHom P hI hT hsheaf f ⟨v, hv⟩).symm ▸ (f.base ⟨v, hv⟩).property)
  rwa [supp_comap, Ideal.mem_comap] at h

include hsheaf in
/-- **Characteristic `p` is excluded**: if a complete Huber pair `(B, B⁺)` with sheafy
`Spa(B, B⁺)` admits a morphism `Spa(B, B⁺) ⟶ 𝒴`, then `p` is a unit of `B`. In particular a
nonzero ring of characteristic `p` admits none. -/
theorem isUnit_natCast_of_hom_spaYPreAdicSpace
    (f : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶ spaYPreAdicSpace P hI) :
    IsUnit (p : B) := by
  simpa using isUnit_homRingHom P hI hT hsheaf f (a := p)
    fun v hv ↦ ((mem_spaY_iff p ϖ v).mp hv).2.1

/-- **Morphisms into `𝒴` are ring homomorphisms.** Let `(B, B⁺)` be a complete Hausdorff Huber
pair with sheafy `Spa(B, B⁺)` in which `p` is a unit, and give `𝕎 R` a complete Hausdorff
`(p, [ϖ])`-adic topology. Morphisms of pre-adic spaces `Spa(B, B⁺) ⟶ 𝒴` correspond to continuous
ring homomorphisms `g : 𝕎 R →+* B⁺` with `g [ϖ]` a unit of `B`. A morphism goes to pullback on
global sections of its composite with `𝒴 ⊆ Spa(𝕎 R, 𝕎 R)`; the inverse is `spaYComap`. -/
def spaYHomEquiv (hp : IsUnit (p : B)) :
    (presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶ spaYPreAdicSpace P hI) ≃
      {g : WittVector p R →+* T.plus // Continuous g ∧ IsUnit (g (teichmuller p ϖ) : B)} where
  toFun f := ⟨(homRingHom P hI hT f).codRestrict T.plus (homRingHom_mem_plus P hI hT f),
    (continuous_presentationLimitHomRingHom ..).subtype_mk _,
    isUnit_homRingHom P hI hT hsheaf f fun v hv ↦ ((mem_spaY_iff p ϖ v).mp hv).2.2⟩
  invFun g := spaYComap P hI hT hsheaf g.val g.property.1 hp g.property.2
  left_inv f := by
    have := PreAdicSpace.IsOpenImmersion.ofRestrict (spaPreAdicSpace P hI)
      (isOpenEmbedding_spaYInclusion p ϖ)
    refine (cancel_mono ((spaPreAdicSpace P hI).ofRestrict
      (isOpenEmbedding_spaYInclusion p ϖ))).mp ?_
    refine (spaYComap_comp_ofRestrict ..).trans ?_
    refine Eq.trans ?_ (presentationLimitPreAdicSpaceComap_presentationLimitHomRingHom P ⊤ _
      le_top P' T.plus _ hT hsheaf _ fun a _ ↦ homRingHom_mem_plus P hI hT f a)
    exact presentationLimitPreAdicSpaceComap_congr (RingHom.ext fun _ ↦ rfl) ..
  right_inv g := by
    refine Subtype.ext (RingHom.ext fun a ↦ Subtype.ext ?_)
    have h := presentationLimitHomRingHom_presentationLimitPreAdicSpaceComap P ⊤
      (fun a _ ↦ hI.isPowerBounded a) le_top P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT (T.plus.subtype.comp g.val)
      (continuous_subtypeVal.comp g.property.1) (fun a _ ↦ (g.val a).property) hsheaf
    exact (congrArg (fun k ↦ presentationLimitHomRingHom P ⊤ _ le_top P' T.plus _ hT k a)
      (spaYComap_comp_ofRestrict P hI hT hsheaf g.val g.property.1 hp g.property.2)).trans
        (RingHom.congr_fun h a)

/-- The inverse of `spaYHomEquiv` is `spaYComap`. -/
@[simp]
theorem spaYHomEquiv_symm_apply (hp : IsUnit (p : B))
    (g : {g : WittVector p R →+* T.plus // Continuous g ∧ IsUnit (g (teichmuller p ϖ) : B)}) :
    (spaYHomEquiv P hI hT hsheaf hp).symm g =
      spaYComap P hI hT hsheaf g.val g.property.1 hp g.property.2 :=
  (rfl)

/-- The ring homomorphism of `spaYComap g` is `g`. -/
@[simp]
theorem spaYHomEquiv_spaYComap (hp : IsUnit (p : B)) (g : WittVector p R →+* T.plus)
    (hg : Continuous g) (hϖ : IsUnit (g (teichmuller p ϖ) : B)) :
    spaYHomEquiv P hI hT hsheaf hp (spaYComap P hI hT hsheaf g hg hp hϖ) = ⟨g, hg, hϖ⟩ :=
  (spaYHomEquiv P hI hT hsheaf hp).apply_symm_apply ⟨g, hg, hϖ⟩

/-- `spaYHomEquiv` is pullback on global sections of the composite with the inclusion of `𝒴` into
`Spa(𝕎 R, 𝕎 R)`. -/
theorem coe_spaYHomEquiv_apply (hp : IsUnit (p : B))
    (f : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶ spaYPreAdicSpace P hI)
    (a : WittVector p R) :
    ((spaYHomEquiv P hI hT hsheaf hp f).val a : B) = presentationLimitHomRingHom P ⊤ _ le_top P'
      T.plus _ hT (f ≫ (spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ)) a :=
  (rfl)

/-- On points, a morphism `Spa(B, B⁺) ⟶ 𝒴` is pullback of valuations along the ring homomorphism
`spaYHomEquiv` attaches to it. -/
theorem comap_spaYHomEquiv_apply (hp : IsUnit (p : B))
    (f : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶ spaYPreAdicSpace P hI)
    (x : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT) :
    comap (T.plus.subtype.comp (spaYHomEquiv P hI hT hsheaf hp f).val) (x : spa T.plus).val =
      (f.base x).val :=
  comap_homRingHom P hI hT hsheaf f x

end HomEquiv

/-! ### Morphisms from an untilt into `𝒴` are tilted maps -/

section Tilt

open TauCeti.Perfectoid TauCeti.Perfectoid.uniformTilt

variable [TopologicalSpace R] [CharP R p] [PerfectRing R p] (hk : IsAdic (Ideal.span {ϖ}))
  [UniformSpace (WittVector p R)] [IsUniformAddGroup (WittVector p R)]
  [IsTopologicalRing (WittVector p R)] [CompleteSpace (WittVector p R)]
  [T0Space (WittVector p R)]
  (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  {B : Type v} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [Fact (IsTopologicallyNilpotent (p : B))] [Nontrivial B]
  {T : Pair B} {P' : PairOfDefinition B} (hT : P'.ringOfDefinition ≤ T.plus)
  (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
    (presentationLimitPresheaf P' T.plus))

/-- **Morphisms from an untilt into `𝒴` are tilted maps.** Let `R` be a perfect ring of
characteristic `p` with its `ϖ`-adic topology, and `(B, B⁺)` a nonzero complete Hausdorff uniform
Tate pair with sheafy `Spa(B, B⁺)` in which `p` is a topologically nilpotent unit, with tilt `B♭`
and integral tilt `B♭⁺`. Morphisms `Spa(B, B⁺) ⟶ 𝒴` correspond to continuous ring homomorphisms
`f : R →+* B♭⁺` with `f ϖ` a unit of `B♭`. The morphism attached to `f` is defined by
`θ_B ∘ W(f) : 𝕎 R → B⁺`, which sends `[x]` to `f(x)♯`
(`spaYHomEquiv_spaYHomTiltEquiv_symm_apply_teichmuller`). -/
def spaYHomTiltEquiv (hp : IsUnit (p : B)) :
    (presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶ spaYPreAdicSpace P hI) ≃
      {f : R →+* plusSubring p T.isRingOfIntegralElements //
        Continuous f ∧ IsUnit (f ϖ : uniformTilt p B)} :=
  (spaYHomEquiv P hI hT hsheaf hp).trans (continuousWittVectorHomEquiv _ hk hI).symm

/-- `spaYHomTiltEquiv` is the inverse bounded Witt–`θ` correspondence applied to the ring
homomorphism `spaYHomEquiv` attaches to a morphism. -/
theorem spaYHomTiltEquiv_apply (hp : IsUnit (p : B))
    (g : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶ spaYPreAdicSpace P hI) :
    spaYHomTiltEquiv hk P hI hT hsheaf hp g =
      (continuousWittVectorHomEquiv _ hk hI).symm (spaYHomEquiv P hI hT hsheaf hp g) :=
  (rfl)

/-- **The inverse of `spaYHomTiltEquiv`**: the morphism attached to a tilted map `f` is
`spaYComap` of the continuous map `θ_B ∘ W(f)`
(`TauCeti.Perfectoid.uniformTilt.coe_continuousWittVectorHomEquiv_apply`,
`TauCeti.Perfectoid.uniformTilt.wittVectorHomEquiv_apply`). -/
@[simp]
theorem spaYHomTiltEquiv_symm_apply (hp : IsUnit (p : B))
    (f : {f : R →+* plusSubring p T.isRingOfIntegralElements //
      Continuous f ∧ IsUnit (f ϖ : uniformTilt p B)}) :
    (spaYHomTiltEquiv hk P hI hT hsheaf hp).symm f =
      spaYComap P hI hT hsheaf (continuousWittVectorHomEquiv _ hk hI f).val
        (continuousWittVectorHomEquiv _ hk hI f).property.1 hp
        (continuousWittVectorHomEquiv _ hk hI f).property.2 :=
  (rfl)

/-- The ring homomorphism of the morphism `Spa(B, B⁺) ⟶ 𝒴` attached to a tilted map `f` is
`θ_B ∘ W(f)`. -/
theorem spaYHomEquiv_spaYHomTiltEquiv_symm (hp : IsUnit (p : B))
    (f : {f : R →+* plusSubring p T.isRingOfIntegralElements //
      Continuous f ∧ IsUnit (f ϖ : uniformTilt p B)}) :
    spaYHomEquiv P hI hT hsheaf hp ((spaYHomTiltEquiv hk P hI hT hsheaf hp).symm f) =
      continuousWittVectorHomEquiv _ hk hI f := by
  rw [spaYHomTiltEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- **The inverse formula on Teichmüller representatives.** The ring homomorphism of the morphism
`Spa(B, B⁺) ⟶ 𝒴` attached to a tilted map `f` sends `[x]` to `f(x)♯`. -/
theorem spaYHomEquiv_spaYHomTiltEquiv_symm_apply_teichmuller (hp : IsUnit (p : B))
    (f : {f : R →+* plusSubring p T.isRingOfIntegralElements //
      Continuous f ∧ IsUnit (f ϖ : uniformTilt p B)}) (x : R) :
    (spaYHomEquiv P hI hT hsheaf hp ((spaYHomTiltEquiv hk P hI hT hsheaf hp).symm f)).val
        (teichmuller p x) = plusSharp p T.isRingOfIntegralElements (f.val x) := by
  rw [spaYHomEquiv_spaYHomTiltEquiv_symm, coe_continuousWittVectorHomEquiv_apply,
    wittVectorHomEquiv_apply_teichmuller]

/-- The tilted map of a morphism `g : Spa(B, B⁺) ⟶ 𝒴` is the map whose value at `x` has sharp the
image of `[x]` under the ring homomorphism of `g`. -/
@[simp]
theorem plusSharp_spaYHomTiltEquiv_apply (hp : IsUnit (p : B))
    (g : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶ spaYPreAdicSpace P hI) (x : R) :
    plusSharp p T.isRingOfIntegralElements ((spaYHomTiltEquiv hk P hI hT hsheaf hp g).val x) =
      (spaYHomEquiv P hI hT hsheaf hp g).val (teichmuller p x) := by
  rw [spaYHomTiltEquiv, Equiv.trans_apply, coe_continuousWittVectorHomEquiv_symm_apply,
    plusSharp_wittVectorHomEquiv_symm_apply]

end Tilt

end TauCeti.FarguesFontaine
