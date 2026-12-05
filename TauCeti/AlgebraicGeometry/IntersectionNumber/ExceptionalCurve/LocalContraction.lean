/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.InfinitesimalFiberSections
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Blowup
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Cohomology
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.GradedSections
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.LocalRing
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction
import TauCeti.AlgebraicGeometry.Blowup.Ample
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IdealSheaf.Localization
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Localization
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.RingTheory.AdicCompletion.IdealFiltration

/-!
# The local ring at a contracted exceptional curve

Let `R` be a Noetherian local ring with maximal ideal `𝔪`, and let `f : X ⟶ Spec R` be a proper
morphism identifying global functions, which is an isomorphism off the closed point and whose
scheme-theoretic closed fibre `E = f⁻¹(𝔪)` is an exceptional curve of the first kind. Write
`Jₙ ⊆ R` for the ideal of functions whose pullback vanishes on the thickening `nE`.

The ideal of `E` is ample, because the lift of `f` to the blowup of `Spec R` at `𝔪` is finite
(`IsExceptionalCurveOfFirstKind.isAmple_of_support_compl_le_isoLocus`). Hence conormal sections
lift to `X`, and products of global functions give `𝔪ⁿ + Jₙ₊₁ = Jₙ`. Compatible functions on all
thickenings detect elements of the `𝔪`-adic completion of `R`, so `Jₙ = 𝔪ⁿ` for every `n`
(`IsExceptionalCurveOfFirstKind.comap_sections_pow_eq_maximalIdeal_pow`). Pullback therefore
identifies `R ⧸ 𝔪ⁿ` with the ring of functions on `nE`
(`IsExceptionalCurveOfFirstKind.quotientMaximalIdealPowRingEquiv`). Comparing lengths with the
thickenings of the projective line shows that `R` is a regular local ring of dimension two
(`IsExceptionalCurveOfFirstKind.isRegularLocalRing_and_ringKrullDim_eq_two_of_isoLocus`).

Globally, let `f : X ⟶ Y` be a contraction (`TauCeti.AlgebraicGeometry.IsContraction`) to a
locally Noetherian scheme, an isomorphism off a closed point `p`, whose scheme-theoretic fibre over
`p` is an exceptional curve of the first kind. Flat base change to `Spec 𝒪_{Y,p}` reduces to the
local statement, so `𝒪_{Y,p}` is a regular local ring of dimension two
(`IsExceptionalCurveOfFirstKind.isRegularLocalRing_stalk_and_ringKrullDim_eq_two`). This is the
regularity half of Castelnuovo's contraction theorem: the point to which an exceptional curve of
the first kind contracts is a regular point.

## References

* [The Stacks Project, Lemma 54.16.3](https://stacks.math.columbia.edu/tag/0C2K) and
  [Lemma 54.16.4](https://stacks.math.columbia.edu/tag/0C2L).
* Adapted from
  [QPainleve's local filtration of an exceptional contraction](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/LocalFiltration.lean)
  (Apache-2.0), with the exceptional thickenings in place of fibre products and lengths in place
  of dimensions over a ground field.
* The regularity step is adapted from
  [QPainleve's completed stalk of an exceptional contraction](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/CompletedStalk.lean)
  (Apache-2.0), with lengths over `R` in place of dimensions over a ground field.
-/

public section

open CategoryTheory Limits IsLocalRing Opposite
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

section Ample

variable {X Y : Scheme.{u}} {E : X.IdealSheafData} {I : Y.IdealSheafData}

/-- **The ideal of a contracted exceptional curve is ample.** Let `f : X ⟶ Y` be a proper
morphism to an affine locally Noetherian scheme which is an isomorphism off `V(I)`, and such that
the inverse image of `I` is an exceptional curve of the first kind `E`. Then the ideal sheaf
`𝒪_X(-E)` is ample on `X`. -/
theorem isAmple_of_support_compl_le_isoLocus [IsAffine Y] [IsLocallyNoetherian Y]
    (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Y) [IsProper f] (hI : I.comap f = E)
    (hU : I.support.compl ≤ f.isoLocus) :
    (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf).IsAmple := by
  let H : (I.comap f).IsEffectiveCartier := hI.symm ▸ hE.isEffectiveCartier
  let g := I.blowupLift f H
  have : IsFinite g := hE.isFinite_blowupLift f hI hU
  -- The exceptional ideal of the blowup of the affine scheme `Y` is ample.
  have hA : (LineBundleClass.mk
      I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf).IsAmple :=
    (LineBundleClass.isRelativelyAmple_iff_isAmple I.blowupToBase _).mp
      (I.isRelativelyAmple_comap_blowupToBase_iff.mpr inferInstance)
  have hcomap : (I.comap I.blowupToBase).comap g = E := by
    rw [← comap_comp, I.blowupLift_blowupToBase, hI]
  have hg := I.isEffectiveCartier_comap_blowupToBase.pullback_mk_toInvertibleSheaf
    (hcomap.symm ▸ hE.isEffectiveCartier)
  rw [LineBundleClass.mk_toInvertibleSheaf_congr _ hE.isEffectiveCartier hcomap] at hg
  exact hg ▸ hA.pullback g

end Ample

section Local

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {X : Scheme.{u}} {E : X.IdealSheafData} (hE : E.IsExceptionalCurveOfFirstKind)
variable (f : X ⟶ Spec (.of R)) [IsProper f] [IsIso f.appTop]

local notation "𝔪" => maximalIdeal R
local notation "𝔫" =>
  ofIdealTop (Ideal.map (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of R))))
    (maximalIdeal R))
local notation "φ" =>
  CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of R)) ≫ Scheme.Hom.appTop f)

include hE

omit [IsNoetherianRing R] [IsProper f] [IsIso f.appTop] in
/-- Functions in the maximal ideal of the base pull back to functions vanishing on `E`, and the
constant function `1` does not vanish on the nonempty curve `E`. -/
private lemma comap_sections_eq_maximalIdeal (hI : (𝔫).comap f = E) :
    (E.sections ⊤).comap φ = 𝔪 := by
  symm
  refine (maximalIdeal.isMaximal R).eq_of_le ?_ fun r hr ↦ ?_
  · rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_comap, map_one,
      E.one_mem_sections_iff_le_support_compl]
    intro h
    obtain ⟨κ, _, e, -⟩ := hE.exists_iso
    let x := E.subschemeι (e.hom (Classical.arbitrary _))
    have hx : x ∈ (E.support : Set X) := E.range_subschemeι ▸ Set.mem_range_self _
    exact h (Set.mem_univ x) hx
  · rw [Ideal.mem_comap, CommRingCat.hom_comp, RingHom.comp_apply, ← hI]
    have hs : (Scheme.ΓSpecIso (.of R)).inv r ∈ (𝔫).sections ⊤ := by
      rw [sections_ofIdealTop_top]
      exact Ideal.mem_map_of_mem _ hr
    exact (𝔫).app_mem_sections_comap f hs

omit [IsIso f.appTop] in
/-- The ideal of the exceptional curve has no first cohomology after squaring, so every section of
the conormal bundle of `E` lifts to a function vanishing on `E`. -/
private lemma surjective_pullbackSections (hI : (𝔫).comap f = E)
    (hU : (𝔫).support.compl ≤ f.isoLocus) :
    Function.Surjective (E.subschemeι.pullbackSections E.sheaf ⊤) := by
  have hA := hE.isAmple_of_support_compl_le_isoLocus f hI hU
  apply E.surjective_pullbackSections_sheaf_of_subsingleton_cohomology_one
  rw [← pow_two]
  exact hE.subsingleton_cohomology_succ_ideal_pow_of_isAmple f hA 2 0

/-- The ideals `Jₙ` of base functions vanishing on the thickenings `nE` satisfy
`𝔪ⁿ + Jₙ₊₁ = Jₙ`. -/
private lemma maximalIdeal_pow_sup_comap_sections_pow_succ (hI : (𝔫).comap f = E)
    (hU : (𝔫).support.compl ≤ f.isoLocus) (n : ℕ) :
    𝔪 ^ n ⊔ ((E ^ (n + 1)).sections ⊤).comap φ = ((E ^ n).sections ⊤).comap φ := by
  -- Pullback along the ring isomorphism `R ≃+* Γ(X, ⊤)` preserves sums and powers of ideals.
  let e := (asIso ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop)).commRingCatIsoToRingEquiv
  have he : (e : R →+* Γ(X, ⊤)) = φ := by
    rw [Iso.commRingCatIsoToRingEquiv_toRingHom, asIso_hom]
  rw [← hE.sections_pow_sup_sections_pow (Nat.le_succ n) (hE.surjective_pullbackSections f hI hU),
    ← hE.comap_sections_eq_maximalIdeal f hI, ← he]
  simp only [Ideal.comap_coe, ← Ideal.map_symm, Ideal.map_sup, Ideal.map_pow]

/-- An element of the `𝔪`-adic completion of `R` whose residue modulo `𝔪ⁿ` comes from a function
vanishing on `nE` for every `n` is zero: compatible functions on the thickenings of `E` detect
elements of the completion. -/
private lemma eq_zero_of_forall_evalₐ_mem (hI : (𝔫).comap f = E) (a : AdicCompletion 𝔪 R)
    (ha : ∀ n, AdicCompletion.evalₐ 𝔪 n a ∈
      (((E ^ n).sections ⊤).comap φ).map (Ideal.Quotient.mk (𝔪 ^ n))) :
    a = 0 := by
  subst hI
  have : IsSchemeTheoreticallyDominant f :=
    (isSchemeTheoreticallyDominant_iff_appTop_injective f).mpr
      (ConcreteCategory.bijective_of_isIso f.appTop).injective
  apply f.completionToInfinitesimalFiberSections_injective 𝔪
  rw [map_zero]
  refine Concrete.limit_ext _ _ _ fun ⟨n⟩ ↦ ?_
  rw [map_zero, ← CommRingCat.comp_apply, f.completionToInfinitesimalFiberSections_π]
  obtain ⟨r, hr, hra⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
    (ha (n + 1))
  let x := (Scheme.ΓSpecIso (.of R)).inv r
  -- The residue of `r` on the `n`-th affine thickening of the closed point is the pullback of `r`.
  have hx : (Scheme.ΓSpecIso (.of (R ⧸ 𝔪 ^ (n + 1)))).inv (Ideal.Quotient.mk _ r) =
      ((AdicThickeningSystem.spfToSpec 𝔪).app n).appTop x := by
    rw [AdicThickeningSystem.spfToSpec_app]
    have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Ideal.Quotient.mk (𝔪 ^ (n + 1))))) r
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    exact h
  -- The pullback square at level `n` turns this into the restriction of the pullback of `r`.
  have hw := ConcreteCategory.congr_hom
    (congrArg Scheme.Hom.appTop (f.isPullback_infinitesimalFiberToSpec 𝔪 n).w) x
  simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at hw
  -- The `n`-th level of `spf 𝔪` is `Spec (R ⧸ 𝔪 ^ (n + 1))` only up to unfolding, so the
  -- composite in `completionToInfinitesimalFiberSections_π` cannot be split by rewriting.
  change ((f.infinitesimalFiberToSpec 𝔪).app n).appTop
    ((Scheme.ΓSpecIso (.of (R ⧸ 𝔪 ^ (n + 1)))).inv (AdicCompletion.evalₐ 𝔪 (n + 1) a)) = 0
  rw [← hra, hx]
  rw [formalCompletion.toScheme_def] at hw
  -- Both sides of `hw` are the restriction of `φ r`, with `appTop` the map at the top open.
  exact hw.symm.trans ((mem_sections_iff _).mp hr)

/-- **Functions vanishing on the thickenings of a contracted exceptional curve.** Let `R` be a
Noetherian local ring and `f : X ⟶ Spec R` a proper morphism identifying global functions, which
is an isomorphism off the closed point and whose closed fibre is an exceptional curve of the first
kind `E`. A function on `Spec R` pulls back to a function vanishing on the thickening `nE` exactly
when it lies in `𝔪ⁿ`. -/
theorem comap_sections_pow_eq_maximalIdeal_pow (hI : (𝔫).comap f = E)
    (hU : (𝔫).support.compl ≤ f.isoLocus) (n : ℕ) :
    ((E ^ n).sections ⊤).comap ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom = 𝔪 ^ n :=
  Ideal.eq_pow_of_sup_succ_of_adicCompletion 𝔪 _
    (hE.maximalIdeal_pow_sup_comap_sections_pow_succ f hI hU)
    (hE.eq_zero_of_forall_evalₐ_mem f hI) n

private lemma surjective_appTop_subschemeι_comp (hI : (𝔫).comap f = E)
    (hU : (𝔫).support.compl ≤ f.isoLocus) (n : ℕ) :
    Function.Surjective ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫
      (E ^ n).subschemeι.appTop).hom := by
  have hA := hE.isAmple_of_support_compl_le_isoLocus f hI hU
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.coe_comp, RingHom.coe_comp]
  exact (hE.appTop_subschemeι_pow_surjective_of_isAmple f hA n).comp
    ((ConcreteCategory.bijective_of_isIso f.appTop).surjective.comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).surjective)

private lemma ker_appTop_subschemeι_comp (hI : (𝔫).comap f = E)
    (hU : (𝔫).support.compl ≤ f.isoLocus) (n : ℕ) :
    RingHom.ker ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ (E ^ n).subschemeι.appTop).hom =
      𝔪 ^ n := by
  rw [← hE.comap_sections_pow_eq_maximalIdeal_pow f hI hU n, ← Category.assoc,
    CommRingCat.hom_comp, ← RingHom.comap_ker]
  ext r
  rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker, mem_sections_iff]
  -- `Scheme.Hom.appTop` is `Scheme.Hom.app` at the top open.
  exact Iff.rfl

/-- **The thickenings of a contracted exceptional curve.** In the situation of
`comap_sections_pow_eq_maximalIdeal_pow`, pullback identifies `R ⧸ 𝔪ⁿ` with the ring of functions
on the thickening `nE`. -/
noncomputable def quotientMaximalIdealPowRingEquiv (hI : (𝔫).comap f = E)
    (hU : (𝔫).support.compl ≤ f.isoLocus) (n : ℕ) :
    R ⧸ 𝔪 ^ n ≃+* Γ((E ^ n).subscheme, ⊤) :=
  (Ideal.quotEquivOfEq (hE.ker_appTop_subschemeι_comp f hI hU n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (hE.surjective_appTop_subschemeι_comp f hI hU n))

/-- The identification of `R ⧸ 𝔪ⁿ` with the functions on `nE` is pullback of functions. -/
@[simp]
theorem quotientMaximalIdealPowRingEquiv_mk (hI : (𝔫).comap f = E)
    (hU : (𝔫).support.compl ≤ f.isoLocus) (n : ℕ) (r : R) :
    hE.quotientMaximalIdealPowRingEquiv f hI hU n (Ideal.Quotient.mk _ r) =
      (E ^ n).subschemeι.appTop (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) := by
  rw [quotientMaximalIdealPowRingEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, CommRingCat.comp_apply, CommRingCat.comp_apply]

/-- **Castelnuovo's contraction is regular.** Let `R` be a Noetherian local ring and
`f : X ⟶ Spec R` a proper morphism identifying global functions, which is an isomorphism off the
closed point and whose scheme-theoretic closed fibre is an exceptional curve of the first kind.
Then `R` is a regular local ring of dimension two. -/
theorem isRegularLocalRing_and_ringKrullDim_eq_two_of_isoLocus (hI : (𝔫).comap f = E)
    (hU : (𝔫).support.compl ≤ f.isoLocus) :
    IsRegularLocalRing R ∧ ringKrullDim R = 2 := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  refine hE.isRegularLocalRing_and_ringKrullDim_eq_two_of_quotient_equiv R fun n ↦ ?_
  let Z := (E ^ (n + 1)).subscheme
  let : Algebra R Γ(Z, ⊤) := ((Z.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  -- The base ring acts on functions on `Z` through pullback along `Z ⟶ X ⟶ Spec R`.
  have halg (r : R) : algebraMap R Γ(Z, ⊤) r =
      hE.quotientMaximalIdealPowRingEquiv f hI hU (n + 1) (Ideal.Quotient.mk _ r) := by
    rw [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_top,
      CommRingCat.hom_ofHom, baseRingToGlobalSections_apply, over_eq_subschemeι_comp,
      quotientMaximalIdealPowRingEquiv_mk, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    -- The structure morphism `X ↘ Spec R` is `f` by the choice of `Over` instance above.
    rfl
  let e : (R ⧸ 𝔪 ^ (n + 1)) ≃ₐ[R] Γ(Z, ⊤) :=
    AlgEquiv.ofCommutes (hE.quotientMaximalIdealPowRingEquiv f hI hU (n + 1))
      fun r ↦ (halg r).symm
  exact e.toLinearEquiv.trans ((structureSheafSectionsBaseLinearEquiv R Z).symm.trans
    ((cohomologyZeroBaseLinearEquiv R Z _).symm.trans
      (trivialCohomologyBaseLinearEquiv R Z 0).symm))

end Local

section Global

variable {X Y : Scheme.{u}} {E : X.IdealSheafData} [IsLocallyNoetherian Y]

/-- **The point to which an exceptional curve contracts is regular.** Let `f : X ⟶ Y` be a
contraction to a locally Noetherian scheme which is an isomorphism off a closed point `p` and whose
scheme-theoretic fibre over `p` is an exceptional curve of the first kind. Then the local ring of
`Y` at `p` is regular of dimension two. -/
theorem isRegularLocalRing_stalk_and_ringKrullDim_eq_two (hE : E.IsExceptionalCurveOfFirstKind)
    (f : X ⟶ Y) [IsContraction f] {p : Y} (hp : IsClosed ({p} : Set Y))
    (hF : (Y.fromSpecResidueField p).ker.comap f = E)
    (hU : (Y.fromSpecResidueField p).ker.support.compl ≤ f.isoLocus) :
    IsRegularLocalRing (Y.presheaf.stalk p) ∧ ringKrullDim (Y.presheaf.stalk p) = 2 := by
  let g := pullback.snd f (Y.fromSpecStalk p)
  have : IsIso g.appTop := IsContraction.isIso_app (f := g) ⊤
  -- The ideal of the closed point of the local spectrum is generated by the maximal ideal.
  have hK : (Spec.map (Y.residue p)).ker = ofIdealTop (Ideal.map
      (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of (Y.presheaf.stalk p)))))
      (maximalIdeal (Y.presheaf.stalk p))) := by
    rw [Scheme.Hom.ker_Spec_map]
    congr 2
    exact IsLocalRing.ker_residue
  have hsp (x : X) (hx : x ∈ (E.support : Set X)) : f x ⤳ p := by
    rw [← hF, f.coe_support_comap_ker_fromSpecResidueField hp] at hx
    rw [Set.mem_preimage.mp hx]
  have hE' := hE.comap_pullback_fst_fromSpecStalk f hsp
  refine hE'.isRegularLocalRing_and_ringKrullDim_eq_two_of_isoLocus g ?_ ?_
  · rw [← hK, f.comap_ker_residue_pullback_snd_fromSpecStalk hp, hF]
  · rw [← hK]
    exact f.support_ker_residue_compl_le_isoLocus_pullback_snd_fromSpecStalk hp hU

end Global

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
