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
import TauCeti.AlgebraicGeometry.Fibers.Basic
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic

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
original family. `Scheme.Hom.exists_isPullback_preimageOverAffineOpen_of_field` is the analogue for
a point of `U` with values in any field.

## Main declarations

* `CategoryTheory.IsPullback.isPullback_fiber`: a fibre of a Cartesian base change is the
  pullback of the original morphism along the composite residue-field point.
* `AlgebraicGeometry.Scheme.Hom.isPullback_fiber_pullback_fst_over_spec`: the same square
  over the spectrum of a commutative ring, with the bottom map induced by the algebra map.
* `AlgebraicGeometry.Scheme.Hom.isPullback_fiberι_over_spec`: the fibre over a point of an
  affine spectrum is the base change along the residue-field algebra map inducing the
  canonical morphism.
* `CategoryTheory.CommSq.fiberBaseChangeMap`: the map between the fibres in a commutative square,
  with `CategoryTheory.CommSq.fiberι_fiberBaseChangeMap_apply`, its effect on points, and
  `CategoryTheory.CommSq.image_fiberι_preimage_fiberBaseChangeMap`, the points over a given one.
* `AlgebraicGeometry.Scheme.Hom.ker_stalkMap_le_map_maximalIdeal_of_isPullback`: in a cartesian
  square with `g : Y' ⟶ Y` a preimmersion, the functions at `g' x'` which vanish on `X'` lie in the
  ideal of the fibre of `f`, which is contained in `X'`.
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

/-- A point `b` of an affine open `U` with values in a field `K`, lying over the prime `p` of
`Γ(S, U)`, makes `K` an algebra over `Γ(S, U)` and over `κ(p)`, compatibly, such that the base
change of `f` along `b` is the base change of `f⁻¹ U ⟶ Spec Γ(S, U)` to `K`. -/
theorem exists_isPullback_preimageOverAffineOpen_of_field (p : PrimeSpectrum Γ(S, U)) {K : Type u}
    [Field K] {b : Spec (.of K) ⟶ S} (hb : b (IsLocalRing.closedPoint K) = hU.fromSpec p) :
    let := f.preimageOverAffineOpen hU
    ∃ (_ : Algebra Γ(S, U) K) (_ : Algebra p.asIdeal.ResidueField K)
      (_ : IsScalarTower Γ(S, U) p.asIdeal.ResidueField K)
      (j : pullback f b ⟶ (f ⁻¹ᵁ U).toScheme), j ≫ (f ⁻¹ᵁ U).ι = pullback.fst f b ∧
        IsPullback j (pullback.snd f b) ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) K))) := by
  intro _
  obtain ⟨c, hc⟩ : ∃ c, c ≫ S.fromSpecResidueField (hU.fromSpec p) = b :=
    hb ▸ ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S b⟩
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (c ≫ (hU.specResidueFieldIso p).hom)
  let _ : Algebra p.asIdeal.ResidueField K := ψ.hom.toAlgebra
  let _ : Algebra Γ(S, U) K := (ψ.hom.comp (algebraMap _ p.asIdeal.ResidueField)).toAlgebra
  have hbU : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) K)) ≫ hU.fromSpec = b := by
    simp only [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom,
      Spec.map_comp, hψ, Category.assoc, hU.specResidueFieldIso_hom_comp_fromSpec p, hc]
  have HU : IsPullback (f ⁻¹ᵁ U).ι ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) f hU.fromSpec :=
    f.preimageOverAffineOpen_over hU ▸ hU.isPullback_morphismRestrict_isoSpec f
  subst hbU
  exact ⟨inferInstance, inferInstance, .of_algebraMap_eq fun _ ↦ rfl, _, HU.lift_fst _ _ _,
    (IsPullback.of_hasPullback f _).of_right' HU⟩

end AffineOpen

variable {X Y S : Scheme.{u}}

/-- Every scheme-theoretic fibre of a quasi-separated morphism is quasi-separated. -/
instance quasiSeparatedSpace_fiber {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiSeparated f] (s : S) : QuasiSeparatedSpace (f.fiber s) := by
  have : QuasiSeparated (f.fiberToSpecResidueField s) :=
    inferInstanceAs (QuasiSeparated (pullback.snd f (S.fromSpecResidueField s)))
  exact quasiSeparatedSpace_of_quasiSeparated (f.fiberToSpecResidueField s)

/-- In a Cartesian square of families, the fibre over `y` of the changed family is the
pullback of the original family along `Spec κ(y) ⟶ Y ⟶ B`. -/
theorem _root_.CategoryTheory.IsPullback.isPullback_fiber {B : Scheme.{u}}
    {p : S ⟶ X} {q : S ⟶ Y} {f : X ⟶ B} {g : Y ⟶ B}
    (H : IsPullback p q f g) (y : Y) :
    IsPullback (q.fiberι y ≫ p) (q.fiberToSpecResidueField y) f (Y.fromSpecResidueField y ≫ g) :=
  (IsPullback.of_hasPullback q (Y.fromSpecResidueField y)).paste_horiz H

/-- For a Cartesian square over `Spec R`, taking a residue fibre on the base change
gives a Cartesian square over the canonical map `Spec κ(y) ⟶ Spec R`. -/
theorem _root_.CategoryTheory.IsPullback.isPullback_fiber_over_spec
    {R : Type u} [CommRing R] [Y.Over (Spec (.of R))]
    {p : S ⟶ X} {q : S ⟶ Y} {f : X ⟶ Spec (.of R)}
    (H : IsPullback p q f (Y ↘ Spec (.of R))) (y : Y) :
    IsPullback (q.fiberι y ≫ p) (q.fiberToSpecResidueField y) f
      (Spec.map (CommRingCat.ofHom (algebraMap R (Y.residueField y)))) := by
  have h := H.isPullback_fiber y
  rw [Scheme.fromSpecResidueField_comp_over] at h
  exact h

/-- Over an affine base `Spec R`, the fibre of a base change at `y` is the base change of `f`
along the spectrum map of the canonical `R`-algebra structure on the residue field. -/
theorem isPullback_fiber_pullback_fst_over_spec {R : Type u} [CommRing R]
    [Y.Over (Spec (CommRingCat.of R))] (f : X ⟶ Spec (CommRingCat.of R)) (y : Y) :
    IsPullback ((pullback.fst (Y ↘ Spec (CommRingCat.of R)) f).fiberι y ≫
        pullback.snd (Y ↘ Spec (CommRingCat.of R)) f)
      ((pullback.fst (Y ↘ Spec (CommRingCat.of R)) f).fiberToSpecResidueField y) f
      (Spec.map (CommRingCat.ofHom (algebraMap R (Y.residueField y)))) :=
  ((IsPullback.of_hasPullback (Y ↘ Spec (CommRingCat.of R)) f).flip)
    |>.isPullback_fiber_over_spec y

/-- The fibre of `Y ⟶ Spec R` at `s` is the base change along the spectrum map of a
residue-field algebra map `R ⟶ κ(s)` that induces the canonical morphism `Spec κ(s) ⟶ Spec R`. -/
theorem isPullback_fiberι_over_spec {R : Type u} [CommRing R] {Y : Scheme.{u}}
    [Y.Over (Spec (.of R))] (s : Spec (.of R)) [Algebra R ((Spec (.of R)).residueField s)]
    (he : Spec.map (CommRingCat.ofHom (algebraMap R ((Spec (.of R)).residueField s))) =
      (Spec (.of R)).fromSpecResidueField s) :
    letI := (Y ↘ Spec (.of R)).fiberOverSpecResidueField s
    IsPullback ((Y ↘ Spec (.of R)).fiberι s)
      ((Y ↘ Spec (.of R)).fiber s ↘ Spec (.of ((Spec (.of R)).residueField s)))
      (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R ((Spec (.of R)).residueField s)))) := by
  rw [he]
  exact IsPullback.of_hasPullback _ _

section Preimmersion

open IsLocalRing

variable {X' Y' : Scheme.{u}}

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
  have hx : g (f' x') = f (g' x') := by
    rw [← Scheme.Hom.comp_apply, ← H.w, Scheme.Hom.comp_apply]
  obtain ⟨s, hs⟩ := Scheme.Hom.exists_comp_eq_fromSpecResidueField g hx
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
  obtain ⟨φ, hφ⟩ := Scheme.exists_eq_SpecMap_comp_fromSpecStalk _ hc
  rw [hφ, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc,
    cancel_mono] at hl
  intro a ha
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  have ha₀ : g'.stalkMap x' a = 0 := RingHom.mem_ker.mp ha
  have := congr($(Spec.map_injective hl) a)
  rw [CommRingCat.comp_apply, ha₀, map_zero] at this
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
