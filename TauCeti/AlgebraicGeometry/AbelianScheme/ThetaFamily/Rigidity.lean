/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.ThetaFamily.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.ClassLawsRigidity
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.UnramifiedKernel
import TauCeti.AlgebraicGeometry.AbelianScheme.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.SectionLift.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Rigidity of objects of theta families

An object `x` of a theta family over a local ring `B` has *spanning coordinates* if every global
function on its abelian scheme comes from `B` and its coordinates span the global sections of its
line bundle; an object is *rigid* if its pull-backs to Noetherian local rings have
spanning coordinates. For an object with spanning coordinates:
* a section in the kernel of the pairing of the line bundle that is killed by a power of a prime
  `p` not invertible in `B`, after restriction to some nonempty scheme, is the unit section;
* a homomorphism to a second object over the same point of `Spec 𝓞_E` that commutes with `β`,
  carries level points to level points and respects the pairings forces the two objects to be
  equal, and an endomorphism with these properties is the identity.

## Main definitions

* `TauCeti.PELData.ThetaFamily.Object.HasSpanningCoords`: spanning coordinates.
* `TauCeti.PELData.ThetaFamily.Object.IsRigid`: rigid objects, whose pull-backs to Noetherian
  local rings have spanning coordinates.

## Main results

* `TauCeti.PELData.ThetaFamily.Object.isRigid_iff_span_range_coordinate_eq_top`: over a field,
  rigidity is equivalent to spanning by the coordinates over that field.
* `TauCeti.PELData.ThetaFamily.Object.HasSpanningCoords.eq_one_of_mem_pairingKernel`
* `TauCeti.PELData.ThetaFamily.Object.HasSpanningCoords.eq_of_hom`
* `TauCeti.PELData.ThetaFamily.Object.HasSpanningCoords.eq_id_of_hom`

## References

* Adapted from `New.ThetaObject.HasSpanningCoords` and
  `New.ThetaObject.HasSpanningCoords.eq_and_comp_toFamily_eq_of_hom` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry NumberField TauCeti.AlgebraicGeometry

open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace TauCeti.PELData.ThetaFamily.Object

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type u} [Fintype n] {D : PELData E Φ φ₀ n} {S : Scheme.{u}}
  {τ : S ⟶ Spec (.of (𝓞 E))} {X : D.ThetaFamily S τ}

/-- An object over a local ring `B` has *spanning coordinates* if every global function on its
abelian scheme comes from `B` and its coordinates span the global sections of its line bundle;
these are the two conditions of rigidity. -/
structure HasSpanningCoords {B : Type u} [CommRing B] (x : X.Object (Spec (.of B))) : Prop where
  /-- Every global function on the abelian scheme comes from `B`. -/
  surjective_baseRingToGlobalSections : Function.Surjective
    (Scheme.Modules.baseRingToGlobalSections B x.datum.toOver.left)
  /-- The coordinates span the global sections. -/
  span_eq_top : Submodule.span B (Set.range x.datum.coordinate) = ⊤

/-- An object over a ring `R` is *rigid* if its pull-back along every morphism from the
spectrum of a Noetherian local ring has spanning coordinates. -/
def IsRigid {R : Type u} [CommRing R] (x : X.Object (Spec (.of R))) : Prop :=
  ∀ ⦃B : Type u⦄ [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (b : Spec (.of B) ⟶ Spec (.of R)), HasSpanningCoords (X := X) (b ≫ x)

/-- An object is rigid exactly when its pull-backs to all Noetherian local rings have spanning
coordinates. -/
theorem isRigid_iff {R : Type u} [CommRing R] {x : X.Object (Spec (.of R))} :
    x.IsRigid ↔ ∀ ⦃B : Type u⦄ [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
      (b : Spec (.of B) ⟶ Spec (.of R)), HasSpanningCoords (X := X) (b ≫ x) :=
  Iff.rfl

/-- The pull-back of a rigid object to a Noetherian local ring has spanning coordinates. -/
theorem IsRigid.hasSpanningCoords {R : Type u} [CommRing R] {x : X.Object (Spec (.of R))}
    (hx : x.IsRigid) {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (b : Spec (.of B) ⟶ Spec (.of R)) : HasSpanningCoords (X := X) (b ≫ x) :=
  hx b

/-- Spanning by the coordinates of a theta-family object is preserved by flat base change. -/
private theorem span_range_coordinate_eq_top_pullback {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] [Module.Flat R B] (x : X.Object (Spec (.of R)))
    (hx : Submodule.span R (Set.range x.datum.coordinate) = ⊤) :
    Submodule.span B (Set.range
      (Object.datum (X := X) (Spec.algebraMap R B ≫ x)).coordinate) = ⊤ := by
  let b := Spec.algebraMap R B
  let y : X.Object (Spec (.of B)) := b ≫ x
  let f := X.toThetaDatum.toOver.hom
  -- By definition of `ThetaDatum.baseChange`, the structure maps of `x.datum` and `y.datum` are the
  -- pullback projections `pullback.snd f x` and `pullback.snd f (b ≫ x)`.
  let g : y.datum.toOver.left ⟶ x.datum.toOver.left :=
    (pullbackLeftPullbackSndIso f x b).inv ≫ pullback.fst _ _
  have hg : IsPullback g y.datum.toOver.hom x.datum.toOver.hom b :=
    Scheme.Hom.isPullback_pullbackLeftPullbackSndIso_inv_fst f x b
  obtain ⟨lift, hlift, hcoord⟩ := x.exists_isSectionLift_pullback (X := X) b
  let : x.datum.toOver.left.Over (Spec (.of R)) := ⟨x.datum.toOver.hom⟩
  let : y.datum.toOver.left.Over (Spec (.of B)) := ⟨y.datum.toOver.hom⟩
  have := QuasiCompact.compactSpace_of_compactSpace x.datum.toOver.hom
  have := quasiSeparatedSpace_of_quasiSeparated x.datum.toOver.hom
  have he : lift ∘ x.datum.coordinate = y.datum.coordinate := funext hcoord
  have hspan := hlift.span_range_comp_eq_top_of_isPullback (R := R) (B := B) hg hx
  exact he ▸ hspan

/-- A theta-family object over a field is rigid exactly when its coordinates span the global
sections of its line bundle over that field. -/
theorem isRigid_iff_span_range_coordinate_eq_top {K : Type u} [Field K]
    (x : X.Object (Spec (.of K))) :
    x.IsRigid ↔ Submodule.span K (Set.range x.datum.coordinate) = ⊤ := by
  constructor
  · intro hx
    have h : x.HasSpanningCoords := Category.id_comp x ▸ hx (𝟙 (Spec (.of K)))
    exact h.span_eq_top
  · intro hx B _ _ _ b
    let y : X.Object (Spec (.of B)) := b ≫ x
    let : Algebra K B := (Spec.preimage b).hom.toAlgebra
    have hb : Spec.map (CommRingCat.ofHom (algebraMap K B)) = b := by
      rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
    exact ⟨y.datum.toAbelianScheme.baseRingToGlobalSections_bijective.surjective,
      hb ▸ span_range_coordinate_eq_top_pullback (B := B) x hx⟩

/-- The projective map of the coordinates of an object over `Spec B` is a monomorphism, as the
coordinates separate points. -/
theorem mono_projectiveMap {B : Type u} [CommRing B] (x : X.Object (Spec (.of B))) :
    Mono (x.datum.lineBundle.projectiveMap x.datum.coordinate
      (Scheme.Modules.baseRingToGlobalSections B x.datum.toOver.left)
      x.separatesPointsOver.iSup_nonvanishingLocus_eq_top) := by
  have hB : ((Scheme.ΓSpecIso (.of B)).inv ≫ x.datum.toOver.hom.appTop).hom =
      Scheme.Modules.baseRingToGlobalSections B x.datum.toOver.left :=
    (congrArg CommRingCat.Hom.hom
      (Scheme.Modules.ofHom_baseRingToGlobalSections B x.datum.toOver.left)).symm
  rw [← hB]
  exact (InvertibleSheaf.separatesPointsOver_iff_mono_projectiveMap
    x.separatesPointsOver.iSup_nonvanishingLocus_eq_top).1 x.separatesPointsOver

/-- **Sections in the pairing kernel are trivial**. Let `x` be an object over a local
ring `B` with spanning coordinates, and `p` a prime that is not invertible in `B`. A section `y` of
the abelian scheme of `x` in the kernel of the pairing of its line bundle, whose restriction to some
nonempty scheme over `Spec B` is killed by a power of `p`, is the unit section. -/
theorem HasSpanningCoords.eq_one_of_mem_pairingKernel {B : Type u} [CommRing B] [IsLocalRing B]
    {x : X.Object (Spec (.of B))} (hx : x.HasSpanningCoords)
    {y : 𝟙_ (Over (Spec (.of B))) ⟶ x.datum.toOver}
    (hy : y ∈ LineBundleClass.pairingKernel (LineBundleClass.mk x.datum.lineBundle)
      (𝟙_ (Over (Spec (.of B)))))
    {p : ℕ} (hp : p.Prime) (hpB : ¬ IsUnit (p : B)) {k : ℕ} {W : Over (Spec (.of B))}
    [Nonempty W.left] (q : W ⟶ 𝟙_ (Over (Spec (.of B)))) (hq : (q ≫ y) ^ p ^ k = 1) : y = 1 := by
  obtain ⟨c, hc⟩ := x.exists_isThetaStructure
  -- the projective map of the coordinates is a monomorphism, an instance argument below
  have := x.mono_projectiveMap
  exact hc.eq_one_of_mem_pairingKernel_of_comp_prime_pow_eq_one hx.span_eq_top
    hx.surjective_baseRingToGlobalSections (fun s ↦ mul_comm _ _) hy hp hpB q hq

/-- **Rigidity of objects**. Let `x₁`, `x₂` be objects of a theta family over a
local ring `B` with the same structure map to `Spec 𝓞_E`, and let `x₁` have spanning coordinates.
If a homomorphism `j` from the abelian scheme of `x₁` to that of `x₂` commutes with `β`, carries
the level points of `x₁` to those of `x₂` and the pairing of the line bundle of `x₁` to that of
`x₂`, then `x₁ = x₂`. -/
theorem HasSpanningCoords.eq_of_hom {B : Type u} [CommRing B] [IsLocalRing B]
    {x₁ x₂ : X.Object (Spec (.of B))} (hx : x₁.HasSpanningCoords) (hτ : x₁ ≫ τ = x₂ ≫ τ)
    (j : x₁.datum.toOver ⟶ x₂.datum.toOver) [IsMonHom j]
    (hj : (x₁.datum.action D.beta).asHom.hom.hom.hom ≫ j =
      j ≫ (x₂.datum.action D.beta).asHom.hom.hom.hom)
    (hz : ∀ l, (x₁.datum.levelPoint l).toMul ≫ j = (x₂.datum.levelPoint l).toMul)
    (hpair : ∀ ⦃T : Over (Spec (.of B))⦄ (y y' : T ⟶ x₁.datum.toOver),
      LineBundleClass.pairing (LineBundleClass.mk x₁.datum.lineBundle) y y' =
        LineBundleClass.pairing (LineBundleClass.mk x₂.datum.lineBundle) (y ≫ j) (y' ≫ j)) :
    x₁ = x₂ := by
  obtain ⟨c₁, hc₁⟩ := x₁.exists_isThetaStructure
  obtain ⟨c₂, hc₂⟩ := x₂.exists_isThetaStructure
  obtain ⟨e, a, ha, he⟩ := x₁.hasClassLaws.exists_pullback_iso_of_pairing_eq x₂.hasClassLaws hc₁ hc₂
    hx.span_eq_top hx.surjective_baseRingToGlobalSections D.odd_natCard_dualTorsion j hj (fun s ↦ by
      rw [ThetaDatum.dualLevelPoint_apply, ThetaDatum.dualLevelPoint_apply]; exact hz _) hpair
  refine X.isThetaFamily.eq_of_isLevelCoordinates x₁ x₂ hτ fun l ↦ ?_
  obtain ⟨v, hv⟩ := Scheme.Hom.exists_isHomogeneousCoordinates_of_isLocalRing
    (x₁.datum.levelPoint l).toMul.left x₁.datum.lineBundle x₁.datum.coordinate
  refine ⟨v, isLevelCoordinates_of_isHomogeneousCoordinates x₁ l hv,
    isLevelCoordinates_of_isHomogeneousCoordinates x₂ l ?_⟩
  -- the unit `a` pulled back to `Spec B`
  let u : Γ(Spec (.of B), ⊤)ˣ := (ha.map (x₁.datum.levelPoint l).toMul.left.appTop.hom).unit
  -- homogeneous coordinates `u * v` of the level point of `x₁` for the sections `e (j^* X₂ s)`
  have hw (s : D.dualTorsion) : hv.eval (e.hom.app ⊤ (j.left.pullbackSectionsLE _ ⊤ ⊤
      j.left.preimage_top.ge (x₂.datum.coordinate s))) = u * v s := by
    rw [he, Scheme.Modules.base_smul_globalSections, hv.eval_smul, hv.eval_section]
    -- `u` is the image of the unit `a` under the pull-back of global functions
    rfl
  have h1 := hv.isHomogeneousCoordinates_eval fun s ↦ e.hom.app ⊤ (j.left.pullbackSectionsLE _ ⊤ ⊤
    j.left.preimage_top.ge (x₂.datum.coordinate s))
  simp only [hw] at h1
  rw [Scheme.Hom.isHomogeneousCoordinates_iso_hom_app_iff] at h1
  have h2 := Scheme.Hom.IsHomogeneousCoordinates.of_isSectionLift
    (Scheme.Hom.isSectionLift_of_iso j.left (Iso.refl _)) h1
  rw [← Over.comp_left, hz] at h2
  simpa only [Units.inv_mul_cancel_left] using h2.units_mul u⁻¹

/-- **Endomorphisms of rigid objects**. Let `x` be an object over a local ring `B`
with spanning coordinates. An endomorphism `j` of its abelian scheme that commutes with `β`, fixes
the level points and preserves the pairing of the line bundle is the identity. -/
theorem HasSpanningCoords.eq_id_of_hom {B : Type u} [CommRing B] [IsLocalRing B]
    {x : X.Object (Spec (.of B))} (hx : x.HasSpanningCoords)
    (j : x.datum.toOver ⟶ x.datum.toOver) [IsMonHom j]
    (hj : (x.datum.action D.beta).asHom.hom.hom.hom ≫ j =
      j ≫ (x.datum.action D.beta).asHom.hom.hom.hom)
    (hz : ∀ l, (x.datum.levelPoint l).toMul ≫ j = (x.datum.levelPoint l).toMul)
    (hpair : ∀ ⦃T : Over (Spec (.of B))⦄ (y y' : T ⟶ x.datum.toOver),
      LineBundleClass.pairing (LineBundleClass.mk x.datum.lineBundle) y y' =
        LineBundleClass.pairing (LineBundleClass.mk x.datum.lineBundle) (y ≫ j) (y' ≫ j)) :
    j = 𝟙 _ := by
  obtain ⟨c, hc⟩ := x.exists_isThetaStructure
  obtain ⟨e, a, ha, he⟩ := x.hasClassLaws.exists_pullback_iso_of_pairing_eq x.hasClassLaws hc hc
    hx.span_eq_top hx.surjective_baseRingToGlobalSections D.odd_natCard_dualTorsion j hj (fun s ↦ by
      rw [ThetaDatum.dualLevelPoint_apply]; exact hz _) hpair
  have := x.mono_projectiveMap
  -- `j` preserves the coordinates up to the unit `a`, so it preserves their projective map
  have key := x.datum.lineBundle.comp_projectiveMap_eq_of_pullback_iso _
    (Scheme.Modules.baseRingToGlobalSections B _)
    x.separatesPointsOver.iSup_nonvanishingLocus_eq_top j.left
    (RingHom.ext fun r ↦ j.left.appTop_baseRingToGlobalSections r) e ha he
  exact Over.OverMorphism.ext ((cancel_mono _).1 (key.trans (Category.id_comp _).symm))

end TauCeti.PELData.ThetaFamily.Object
