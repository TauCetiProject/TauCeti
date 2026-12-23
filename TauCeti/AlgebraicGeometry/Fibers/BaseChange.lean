/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Fibers.Basic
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
* `CategoryTheory.CommSq.fiberBaseChangeMap`: the map between the fibres in a commutative square,
  with `CategoryTheory.CommSq.fiberι_fiberBaseChangeMap_apply`, its effect on points, and
  `CategoryTheory.CommSq.image_fiberι_preimage_fiberBaseChangeMap`, the points over a given one.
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

/-- The fibre comparison sends a point `w` of the fibre of `f'` over `s'` to the point of the fibre
of `f` over `g s'` whose image in `X` is that of `w` under `g'`. -/
@[simp]
lemma fiberι_fiberBaseChangeMap_apply (H : CommSq g' f' f g) (s' : S') (w : f'.fiber s') :
    f.fiberι (g s') (H.fiberBaseChangeMap s' w) = g' (f'.fiberι s' w) := by
  rw [← Scheme.Hom.comp_apply, fiberBaseChangeMap_comp_fiberι, Scheme.Hom.comp_apply]

/-- The points of the fibre of `f'` over `s'` that the fibre comparison sends to `z` are, in `X'`,
the points over `s'` whose image under `g'` is the image of `z` in `X`. -/
lemma image_fiberι_preimage_fiberBaseChangeMap (H : CommSq g' f' f g) (s' : S')
    (z : f.fiber (g s')) :
    f'.fiberι s' '' (H.fiberBaseChangeMap s' ⁻¹' {z}) =
      g' ⁻¹' {f.fiberι (g s') z} ∩ f' ⁻¹' {s'} := by
  ext x'
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(H.fiberι_fiberBaseChangeMap_apply s' w).symm.trans (congrArg _ hw),
      f'.apply_fiberι s' w⟩
  · obtain ⟨w, rfl⟩ : x' ∈ Set.range (f'.fiberι s') := f'.range_fiberι s' ▸ h2
    exact ⟨w, (f.fiberι (g s')).isEmbedding.injective
      ((H.fiberι_fiberBaseChangeMap_apply s' w).trans h1), rfl⟩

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
