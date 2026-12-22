/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Maps between scheme-theoretic fibres under base change

A commutative square of families induces a map between the fibres over corresponding points.
It commutes with the inclusions into the total spaces and with the induced residue-field map.
For a cartesian square of families, the square over residue fields is the pullback square of
`AlgebraicGeometry.isPullback_fiberToSpecResidueField_of_isPullback`.
For an affine scalar extension, the fibre at a prime of the extended base can also be
read directly as scalar extension of the original scheme to that prime's residue field.

Over an affine open `U` of the base and a prime `p` of `Γ(S, U)`, pulling back the
restricted family along `Spec κ(p)` gives the scheme-theoretic fibre over `hU.fromSpec p`.
`Scheme.Hom.isPullback_pullback_fst_comp_ι_fromSpecResidueField` describes the square with the
original family.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isPullback_fiber_pullback_fst`: the fibre of a base change
  is the base change of the original morphism to the residue field of the chosen point.
* `AlgebraicGeometry.Scheme.Hom.isPullback_fiber_pullback_fst_over_spec`: the same square
  over the spectrum of a commutative ring, with the bottom map induced by the algebra map.
* `AlgebraicGeometry.Scheme.Hom.ker_stalkMap_le_map_maximalIdeal_of_isPullback`: in a cartesian
  square with `g : Y' ⟶ Y` a preimmersion, the functions at `g' x'` which vanish on `X'` lie in the
  ideal of the fibre of `f`, which is contained in `X'`. It uses the lifts
  `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_fromSpecResidueField` of points of the image of a
  preimmersion.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

section AffineOpen

variable {X S : Scheme.{u}} (f : X ⟶ S) {U : S.Opens} (hU : IsAffineOpen U)

/-- The fibre over a prime of the affine open `U` forms a Cartesian square with `f` and
the residue-field point of `S` corresponding to that prime. The projections use the
inclusion of the preimage of `U` into `X` and the residue-field comparison isomorphism. -/
theorem isPullback_pullback_fst_comp_ι_fromSpecResidueField (p : PrimeSpectrum Γ(S, U)) :
    let r := f ∣_ U ≫ hU.isoSpec.hom
    let a := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))
    IsPullback (pullback.fst r a ≫ (f ⁻¹ᵁ U).ι)
      (pullback.snd r a ≫ (hU.specResidueFieldIso p).inv) f
      (S.fromSpecResidueField (hU.fromSpec p)) := by
  intro r a
  exact ((IsPullback.of_hasPullback r a).paste_horiz
    (hU.isPullback_morphismRestrict_isoSpec f)).of_iso
    (Iso.refl _) (Iso.refl _) (hU.specResidueFieldIso p).symm (Iso.refl _)
    (by simp) (by simp) (by simp) (hU.specResidueFieldIso_inv_comp_fromSpecResidueField p).symm

end AffineOpen

variable {X Y S : Scheme.{u}}

/-- Every scheme-theoretic fibre of a quasi-separated morphism is quasi-separated. -/
instance quasiSeparatedSpace_fiber {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiSeparated f] (s : S) : QuasiSeparatedSpace (f.fiber s) := by
  have : QuasiSeparated (f.fiberToSpecResidueField s) :=
    inferInstanceAs (QuasiSeparated (pullback.snd f (S.fromSpecResidueField s)))
  exact quasiSeparatedSpace_of_quasiSeparated (f.fiberToSpecResidueField s)

/-- The fibre of a base change of `f : X ⟶ S` over a point `y` of the new base `Y`
is the base change of `f` along `Spec κ(y) ⟶ Y ⟶ S`. -/
theorem isPullback_fiber_pullback_fst (p : Y ⟶ S) (f : X ⟶ S) (y : Y) :
    IsPullback ((pullback.fst p f).fiberι y ≫ pullback.snd p f)
      ((pullback.fst p f).fiberToSpecResidueField y) f (Y.fromSpecResidueField y ≫ p) :=
  (IsPullback.of_hasPullback (pullback.fst p f) (Y.fromSpecResidueField y)).paste_horiz
    (IsPullback.of_hasPullback p f).flip

/-- Over an affine base `Spec R`, the fibre of a base change at `y` is the base change of `f`
along the spectrum map of the canonical `R`-algebra structure on the residue field. -/
theorem isPullback_fiber_pullback_fst_over_spec {R : Type u} [CommRing R]
    [Y.Over (Spec (CommRingCat.of R))] (f : X ⟶ Spec (CommRingCat.of R)) (y : Y) :
    IsPullback ((pullback.fst (Y ↘ Spec (CommRingCat.of R)) f).fiberι y ≫
        pullback.snd (Y ↘ Spec (CommRingCat.of R)) f)
      ((pullback.fst (Y ↘ Spec (CommRingCat.of R)) f).fiberToSpecResidueField y) f
      (Spec.map (CommRingCat.ofHom (algebraMap R (Y.residueField y)))) := by
  have h := isPullback_fiber_pullback_fst (Y ↘ Spec (CommRingCat.of R)) f y
  rw [Scheme.fromSpecResidueField_comp_over] at h
  exact h

section Preimmersion

open IsLocalRing

variable {X' Y' : Scheme.{u}}

/-- A preimmersion lifts the inclusion of any point of its image. -/
theorem exists_comp_eq_fromSpecResidueField (g : Y' ⟶ Y) [IsPreimmersion g] {y : Y} {y' : Y'}
    (h : g y' = y) : ∃ s : Spec (Y.residueField y) ⟶ Y', s ≫ g = Y.fromSpecResidueField y := by
  subst h
  refine ⟨Spec.map (inv (g.residueFieldMap y')) ≫ Y'.fromSpecResidueField y', ?_⟩
  rw [Category.assoc, ← g.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc,
    IsIso.hom_inv_id, Spec.map_id, Category.id_comp]

/-- A morphism from the spectrum of a local ring factors through the local ring of any point equal
to the image of the closed point. -/
theorem exists_eq_specMap_comp_fromSpecStalk {A : CommRingCat.{u}} [IsLocalRing A]
    (l : Spec A ⟶ X) {x : X} (h : l (closedPoint A) = x) :
    ∃ φ : X.presheaf.stalk x ⟶ A, l = Spec.map φ ≫ X.fromSpecStalk x := by
  subst h
  exact ⟨_, (Scheme.Spec_stalkClosedPointTo_fromSpecStalk l).symm⟩

/-- In a cartesian square with `g` a preimmersion, a function on `X` at `g' x'` which vanishes on
`X'` lies in the ideal `𝔪_{f x} 𝒪_{X,x}` of the fibre of `f` through `x = g' x'`: that fibre is
contained in `X'`. -/
theorem ker_stalkMap_le_map_maximalIdeal_of_isPullback {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {g : Y' ⟶ Y} [IsPreimmersion g] (H : IsPullback g' f' f g) (x' : X') :
    RingHom.ker (g'.stalkMap x').hom ≤
      (maximalIdeal (Y.presheaf.stalk (f (g' x')))).map (f.stalkMap (g' x')).hom := by
  have : IsPreimmersion g' := MorphismProperty.of_isPullback H.flip ‹_›
  set J := (maximalIdeal (Y.presheaf.stalk (f (g' x')))).map (f.stalkMap (g' x')).hom
  have : Nontrivial (X.presheaf.stalk (g' x') ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top _).ne
  have : IsLocalRing (X.presheaf.stalk (g' x') ⧸ J) :=
    .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let A : CommRingCat.{u} := .of (X.presheaf.stalk (g' x') ⧸ J)
  have : IsLocalRing A := ‹_›
  let q : X.presheaf.stalk (g' x') ⟶ A := CommRingCat.ofHom (Ideal.Quotient.mk J)
  -- The infinitesimal fibre `Spec A` of `f` at `g' x'` maps to `Y` through the point `f (g' x')`.
  -- The residue field `κ(f (g' x'))` is by definition the quotient of the stalk by its maximal
  -- ideal, and `Y.residue` is the quotient map, so `ψ` is defined with `Ideal.Quotient.lift` and
  -- `hψ` holds by definition.
  let ψ : Y.residueField (f (g' x')) ⟶ A := CommRingCat.ofHom <|
    Ideal.Quotient.lift _ (q.hom.comp (f.stalkMap (g' x')).hom) fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  have hψ : Y.residue (f (g' x')) ≫ ψ = f.stalkMap (g' x') ≫ q := by
    ext a
    rfl
  obtain ⟨s, hs⟩ := exists_comp_eq_fromSpecResidueField g (y := f (g' x')) (y' := f' x')
    congr($(H.w) x').symm
  have hw : (Spec.map q ≫ X.fromSpecStalk (g' x')) ≫ f = (Spec.map ψ ≫ s) ≫ g := by
    rw [Category.assoc, Category.assoc, hs, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc, ← hψ, Spec.map_comp_assoc, fromSpecResidueField]
  -- So it lifts to `X'`, and the lift is centred at `x'`.
  have hl := H.lift_fst _ _ hw
  have hc : H.lift _ _ hw (closedPoint A) = x' := by
    refine g'.isEmbedding.injective ?_
    refine congr($hl (closedPoint A)).trans ?_
    have : IsLocalHom q.hom := .of_surjective _ Ideal.Quotient.mk_surjective
    exact congr(X.fromSpecStalk (g' x') $(comap_closedPoint q.hom)).trans
      Scheme.fromSpecStalk_closedPoint
  obtain ⟨φ, hφ⟩ := exists_eq_specMap_comp_fromSpecStalk _ hc
  rw [hφ, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc,
    cancel_mono] at hl
  intro a ha
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  have := congr($(Spec.map_injective hl) a)
  rw [CommRingCat.comp_apply, show g'.stalkMap x' a = 0 from ha, map_zero] at this
  exact this.symm

end Preimmersion

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.CommSq

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
  {g : S' ⟶ S} {g' : X' ⟶ X}

/-- The canonical map between residue-field fibres in a commutative square. -/
def fiberBaseChangeMap (H : CommSq g' f' f g) (s' : S') :
    f'.fiber s' ⟶ f.fiber (g s') :=
  pullback.map f' (S'.fromSpecResidueField s') f (S.fromSpecResidueField (g s'))
    g' (Spec.map (g.residueFieldMap s')) g H.w.symm (by simp)

/-- The fibre comparison is the map induced on the two defining fibre pullbacks. -/
theorem fiberBaseChangeMap_def (H : CommSq g' f' f g) (s' : S') :
    fiberBaseChangeMap H s' =
      pullback.map f' (S'.fromSpecResidueField s') f (S.fromSpecResidueField (g s'))
        g' (Spec.map (g.residueFieldMap s')) g H.w.symm (by simp) := by rfl

/-- The fibre comparison preserves the map to the original total space. -/
@[reassoc (attr := simp)]
lemma fiberBaseChangeMap_comp_fiberι (H : CommSq g' f' f g) (s' : S') :
    fiberBaseChangeMap H s' ≫ f.fiberι (g s') = f'.fiberι s' ≫ g' :=
  pullback.lift_fst _ _ _

/-- The fibre comparison lies over the induced map of residue fields. -/
@[reassoc (attr := simp)]
lemma fiberBaseChangeMap_comp_fiberToSpecResidueField (H : CommSq g' f' f g) (s' : S') :
    fiberBaseChangeMap H s' ≫ f.fiberToSpecResidueField (g s') =
      f'.fiberToSpecResidueField s' ≫ Spec.map (g.residueFieldMap s') :=
  pullback.lift_snd _ _ _

/-- The induced square of fibres over the residue fields is a pullback. -/
theorem _root_.CategoryTheory.IsPullback.isPullback_fiberBaseChangeMap
    (H : IsPullback g' f' f g) (s' : S') :
    IsPullback (H.toCommSq.fiberBaseChangeMap s') (f'.fiberToSpecResidueField s')
      (f.fiberToSpecResidueField (g s')) (Spec.map (g.residueFieldMap s')) := by
  rw [fiberBaseChangeMap_def]
  exact isPullback_fiberToSpecResidueField_of_isPullback H s'

end CategoryTheory.CommSq

namespace CategoryTheory.IsPullback

/-- The residue fibre of a scalar extension is a scalar extension of the original scheme. -/
theorem isPullback_residueFiber {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {C X : Scheme.{u}} {g : X ⟶ C} {f : X ⟶ Spec (.of R)} {c : C ⟶ Spec (.of k)}
    (hX : IsPullback g f c (Spec.algebraMap k R)) (p : PrimeSpectrum R) :
    IsPullback (pullback.fst f (Spec.algebraMap R p.asIdeal.ResidueField) ≫ g)
      (pullback.snd f (Spec.algebraMap R p.asIdeal.ResidueField)) c
      (Spec.algebraMap k p.asIdeal.ResidueField) := by
  simpa only [Spec.algebraMap_comp_algebraMap] using
    (IsPullback.of_hasPullback f (Spec.algebraMap R p.asIdeal.ResidueField)).paste_horiz hX

end CategoryTheory.IsPullback
