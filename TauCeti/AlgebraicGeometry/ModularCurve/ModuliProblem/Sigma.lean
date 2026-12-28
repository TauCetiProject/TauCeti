/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Coproduct
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rep
import Mathlib.CategoryTheory.RepresentedBy
import TauCeti.AlgebraicGeometry.Limits.Sigma
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Relative representability of coproducts of representable moduli problems

Let `𝒬 i` be a family of relatively representable moduli problems over `Ell/B`, and suppose that
`𝒬 i` is represented by an object `U i` of `Ell/B`. This file shows that the moduli problem
represented by the coproduct `∐ U i` in `Ell/B` is relatively representable, and that over
`X = (E/S)` it is represented by the disjoint union over `S` of the schemes representing the `𝒬 i`
(`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.sigma`). An arrow from an elliptic curve `E/S`
to `∐ U i` is a decomposition of `S` into open and closed subschemes `S i` with a `𝒬 i`-structure on
the restriction of `E` to `S i`.

Hence the problem represented by `∐ U i` is étale over `Ell/B` if all `𝒬 i` are, and it is
surjective over `Ell/B` if the `𝒬 i` are jointly surjective. In this way moduli problems which are
surjective only over parts of `B` are combined into one which is surjective over `Ell/B`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.sigma`: the problem represented by `∐ U i` is
  relatively representable by the disjoint unions of the representing schemes.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.sigmaRepresentableBy_homEquiv`: the structure
  classified by a point of the `i`-th member of the disjoint union.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.hasProperty_sigma`: properties local on the
  source pass to the coproduct.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.hasProperty_surjective_sigma`: a jointly
  surjective family has a surjective coproduct.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.hasProperty_quasiCompact_sigma`: a finite
  family of quasi-compact problems has a quasi-compact coproduct.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 4.2–4.4 and 7.1.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

variable {B : Scheme.{u}} {ι : Type u} {Q : ι → ModuliProblem B} (D : ∀ i, (Q i).RelRepData)
  {U : ι → EllObj B} (R : ∀ i, (Q i).RepresentableBy (U i)) (X : EllObj B)

private theorem map_sigmaOverι_base (i : ι) :
    (X.baseChangeFunctor.map (Scheme.sigmaOverι (fun i ↦ (D i).rep X) i)).base =
      Sigma.ι (fun i ↦ ((D i).rep X).left) i :=
  (EllObj.baseChangeFunctor_map_base _ _).trans (Over.homMk_left _ _)

/-- The arrow to `U i` classifying the universal `Q i`-structure over `(D i).rep X`. -/
private noncomputable def universalArrow (i : ι) :
    X.baseChangeFunctor.obj ((D i).rep X) ⟶ U i :=
  (R i).homEquiv.symm ((D i).universal X)

private theorem homEquiv_comp_universalArrow {Z : EllObj B} (i : ι)
    (l : Z ⟶ X.baseChangeFunctor.obj ((D i).rep X)) :
    (R i).homEquiv (l ≫ universalArrow D R X i) = (Q i).map l.op ((D i).universal X) := by
  rw [(R i).homEquiv_comp, universalArrow, Equiv.apply_symm_apply]

/-- The universal arrow to `EllObj.sigma U` from a base change of `X`: over the member
`(D i).rep X` of the disjoint union it is `universalArrow`. -/
private noncomputable def sigmaUniversal :
    X.baseChangeFunctor.obj (Scheme.sigmaOver fun i ↦ (D i).rep X) ⟶ EllObj.sigma U :=
  have := EllObj.isIso_sigmaDesc_baseChangeFunctor_map_sigmaOverι fun i ↦ (D i).rep X
  inv (EllObj.sigmaDesc fun i ↦
      X.baseChangeFunctor.map (Scheme.sigmaOverι (fun i ↦ (D i).rep X) i)) ≫
    EllObj.sigmaDesc fun i ↦ universalArrow D R X i ≫ EllObj.sigmaι U i

private theorem map_sigmaOverι_comp_sigmaUniversal (i : ι) :
    X.baseChangeFunctor.map (Scheme.sigmaOverι (fun i ↦ (D i).rep X) i) ≫ sigmaUniversal D R X =
      universalArrow D R X i ≫ EllObj.sigmaι U i := by
  have := EllObj.isIso_sigmaDesc_baseChangeFunctor_map_sigmaOverι fun i ↦ (D i).rep X
  rw [sigmaUniversal, ← EllObj.sigmaι_sigmaDesc
    (fun i ↦ X.baseChangeFunctor.map (Scheme.sigmaOverι (fun i ↦ (D i).rep X) i)) i, Category.assoc,
    IsIso.hom_inv_id_assoc, EllObj.sigmaι_sigmaDesc]

/-- An arrow to the base change of `X` to `∐ (D i).rep X` whose composite with `sigmaUniversal`
factors through `U i` factors through the base change of `X` to `(D i).rep X`. -/
private theorem exists_eq_comp_map_sigmaOverι {Z : EllObj B} {i : ι}
    (k : Z ⟶ X.baseChangeFunctor.obj (Scheme.sigmaOver fun i ↦ (D i).rep X)) (b : Z ⟶ U i)
    (h : k ≫ sigmaUniversal D R X = b ≫ EllObj.sigmaι U i) :
    ∃ l, l ≫ X.baseChangeFunctor.map (Scheme.sigmaOverι (fun i ↦ (D i).rep X) i) = k ∧
      l ≫ universalArrow D R X i = b := by
  have hc : (sigmaUniversal D R X).base =
      Limits.Sigma.map fun i ↦ (universalArrow D R X i).base := by
    refine Sigma.hom_ext _ _ fun j ↦ ?_
    have := congrArg EllObj.Hom.base (map_sigmaOverι_comp_sigmaUniversal D R X j)
    rw [EllObj.comp_base, EllObj.comp_base, EllObj.sigmaι_base, map_sigmaOverι_base] at this
    exact this.trans
      (Sigma.ι_map (fun i ↦ (universalArrow D R X i).base) j).symm
  have hb := congrArg EllObj.Hom.base h
  rw [EllObj.comp_base, EllObj.comp_base, EllObj.sigmaι_base, hc] at hb
  have sq := isPullback_sigmaι_sigmaι_sigmaMap (fun i ↦ (universalArrow D R X i).base) i
  let l := EllObj.Hom.lift (X.baseChangeFunctor.map (Scheme.sigmaOverι (fun i ↦ (D i).rep X) i)) k
    (sq.lift b.base k.base hb.symm) (by rw [map_sigmaOverι_base]; exact sq.lift_snd _ _ _)
  have hl : l ≫ X.baseChangeFunctor.map (Scheme.sigmaOverι (fun i ↦ (D i).rep X) i) = k :=
    EllObj.Hom.lift_comp _ _ _ _
  exact ⟨l, hl, (cancel_mono (EllObj.sigmaι U i)).mp (by
    rw [Category.assoc, ← map_sigmaOverι_comp_sigmaUniversal, reassoc_of% hl, h])⟩

/-- Arrows to the base change of `X` to `∐ (D i).rep X` are determined by their composites with the
projection to `X` and with `sigmaUniversal`. -/
private theorem hom_ext_sigmaUniversal {Z : EllObj B}
    {k k' : Z ⟶ X.baseChangeFunctor.obj (Scheme.sigmaOver fun i ↦ (D i).rep X)}
    (h : k ≫ X.baseChangeFunctorHom _ = k' ≫ X.baseChangeFunctorHom _)
    (h' : k ≫ sigmaUniversal D R X = k' ≫ sigmaUniversal D R X) : k = k' := by
  obtain ⟨Y, e, b, hb⟩ := EllObj.exists_iso_sigma_comp_eq (k ≫ sigmaUniversal D R X)
  rw [← cancel_epi e.hom]
  refine EllObj.sigma_hom_ext fun i ↦ ?_
  obtain ⟨l, hl, hlb⟩ := exists_eq_comp_map_sigmaOverι D R X (EllObj.sigmaι Y i ≫ e.hom ≫ k) (b i)
    (by simpa using hb i)
  obtain ⟨l', hl', hlb'⟩ := exists_eq_comp_map_sigmaOverι D R X (EllObj.sigmaι Y i ≫ e.hom ≫ k')
    (b i) (by simpa [← h'] using hb i)
  rw [← hl, ← hl']
  congr 1
  refine (D i).hom_ext_universal ?_ ?_
  · have := congrArg (EllObj.sigmaι Y i ≫ e.hom ≫ ·) h
    simp only [← Category.assoc] at this hl hl'
    rw [← hl, ← hl'] at this
    simpa using this
  · rw [← homEquiv_comp_universalArrow D R, ← homEquiv_comp_universalArrow D R, hlb, hlb']

/-- Arrows to `X` and to `EllObj.sigma U` lift to the base change of `X` to `∐ (D i).rep X`. -/
private theorem exists_comp_sigmaUniversal_eq {Z : EllObj B} (f : Z ⟶ X) (a : Z ⟶ EllObj.sigma U) :
    ∃ k : Z ⟶ X.baseChangeFunctor.obj (Scheme.sigmaOver fun i ↦ (D i).rep X),
      k ≫ X.baseChangeFunctorHom _ = f ∧ k ≫ sigmaUniversal D R X = a := by
  obtain ⟨Y, e, b, hb⟩ := EllObj.exists_iso_sigma_comp_eq a
  let l (i : ι) := (D i).classify (EllObj.sigmaι Y i ≫ e.hom ≫ f) ((R i).homEquiv (b i))
  have hl (i : ι) : l i ≫ universalArrow D R X i = b i := (R i).homEquiv.injective <| by
    rw [homEquiv_comp_universalArrow, map_classify_universal]
  refine ⟨e.inv ≫ EllObj.sigmaDesc fun i ↦
    l i ≫ X.baseChangeFunctor.map (Scheme.sigmaOverι (fun i ↦ (D i).rep X) i), ?_, ?_⟩
  · rw [Category.assoc, Iso.inv_comp_eq]
    refine EllObj.sigma_hom_ext fun i ↦ ?_
    rw [EllObj.sigmaι_sigmaDesc_assoc, Category.assoc,
      EllObj.baseChangeFunctor_map_baseChangeFunctorHom, classify_comp_baseChangeFunctorHom]
  · rw [Category.assoc, Iso.inv_comp_eq]
    refine EllObj.sigma_hom_ext fun i ↦ ?_
    rw [EllObj.sigmaι_sigmaDesc_assoc, Category.assoc, map_sigmaOverι_comp_sigmaUniversal,
      reassoc_of% hl i, hb]

/-- Arrows from a base change of `X` to `EllObj.sigma U` are classified by points of
`∐ (D i).rep X`. -/
private theorem bijective_map_comp_sigmaUniversal (T : Over X.base) :
    Function.Bijective fun t : T ⟶ Scheme.sigmaOver fun i ↦ (D i).rep X ↦
      (⟨X.baseChangeFunctor.map t ≫ sigmaUniversal D R X⟩ :
        ULift.{u + 1} (X.baseChangeFunctor.obj T ⟶ EllObj.sigma U)) := by
  refine ⟨fun t t' h ↦ ?_, fun ⟨a⟩ ↦ ?_⟩
  · have := hom_ext_sigmaUniversal D R X (k := X.baseChangeFunctor.map t)
      (k' := X.baseChangeFunctor.map t')
      (by simp only [EllObj.baseChangeFunctor_map_baseChangeFunctorHom]) (congrArg ULift.down h)
    exact Over.OverMorphism.ext <| (EllObj.baseChangeFunctor_map_base _ t).symm.trans <|
      (congrArg EllObj.Hom.base this).trans (EllObj.baseChangeFunctor_map_base _ t')
  · obtain ⟨k, hk, hka⟩ := exists_comp_sigmaUniversal_eq D R X (X.baseChangeFunctorHom T) a
    have hkb := congrArg EllObj.Hom.base hk
    rw [EllObj.comp_base, EllObj.baseChangeFunctorHom_base,
      EllObj.baseChangeFunctorHom_base] at hkb
    have hk' : X.baseChangeFunctor.map
        (Over.homMk k.base hkb : T ⟶ Scheme.sigmaOver fun i ↦ (D i).rep X) = k :=
      EllObj.hom_ext_of_comp (X.baseChangeFunctorHom _)
        ((EllObj.baseChangeFunctor_map_baseChangeFunctorHom _).trans hk.symm)
        ((EllObj.baseChangeFunctor_map_base _ _).trans (Over.homMk_left _ _))
    exact ⟨Over.homMk k.base hkb, congrArg ULift.up
      ((congrArg (· ≫ sigmaUniversal D R X) hk').trans hka)⟩

/-- The disjoint union over `S` of the schemes representing the `Q i` over `X = (E/S)` represents
the fibre over `X` of the problem represented by the coproduct of the `U i`. The structures
classified by points are given by `sigmaRepresentableBy_homEquiv`. -/
noncomputable def sigmaRepresentableBy :
    (fibre (yoneda.obj (EllObj.sigma U) ⋙ uliftFunctor.{u + 1}) X).RepresentableBy
      (Scheme.sigmaOver fun i ↦ (D i).rep X) :=
  -- the values and restriction maps of `fibre` are those of the moduli problem by definition, so
  -- `bijective_map_comp_sigmaUniversal` is the condition that `sigmaUniversal` be universal
  Functor.IsRepresentedBy.representableBy (x := ⟨sigmaUniversal D R X⟩)
    ⟨bijective_map_comp_sigmaUniversal D R X _⟩

/-- A point `t` of the `i`-th member of the disjoint union classifies the arrow to `EllObj.sigma U`
which factors through the arrow to `U i` attached to the `Q i`-structure classified by `t`. -/
theorem sigmaRepresentableBy_homEquiv {i : ι} {T : Over X.base} (t : T ⟶ (D i).rep X) :
    (sigmaRepresentableBy D R X).homEquiv (t ≫ Scheme.sigmaOverι (fun i ↦ (D i).rep X) i) =
      ⟨(R i).homEquiv.symm (((D i).representableBy X).homEquiv t) ≫ EllObj.sigmaι U i⟩ := by
  have h : X.baseChangeFunctor.map t ≫ universalArrow D R X i =
      (R i).homEquiv.symm (((D i).representableBy X).homEquiv t) :=
    (Equiv.eq_symm_apply _).mpr <|
      (homEquiv_comp_universalArrow D R X i _).trans (map_baseChangeFunctor_map_universal _ t)
  -- by definition, the restriction maps of `fibre` are those of the problem: composition of arrows
  refine (Functor.IsRepresentedBy.representableBy_homEquiv_apply _ _).trans (congrArg ULift.up ?_)
  simp [← h, map_sigmaOverι_comp_sigmaUniversal]

/-- **The moduli problem represented by a coproduct is relatively representable.** If `Q i` is
relatively representable and represented by `U i`, then the problem represented by the coproduct of
the `U i` is represented over `X = (E/S)` by the disjoint union over `S` of the schemes representing
the `Q i`. -/
-- Exposed since `sigma_representableBy` equates terms whose types agree only by unfolding `sigma`.
@[expose, simps rep]
noncomputable def sigma :
    RelRepData (yoneda.obj (EllObj.sigma U) ⋙ uliftFunctor.{u + 1}) where
  rep X := Scheme.sigmaOver fun i ↦ (D i).rep X
  representableBy := sigmaRepresentableBy D R

/-- The disjoint union represents the fibre over `X` by `sigmaRepresentableBy`. -/
theorem sigma_representableBy : (sigma D R).representableBy X = sigmaRepresentableBy D R X :=
  (rfl)

variable {D}

/-- A property of morphisms which is local on the source holds for the problem represented by a
coproduct if it holds for the members of the family. -/
theorem hasProperty_sigma {W : MorphismProperty Scheme.{u}} [IsZariskiLocalAtSource W]
    (h : ∀ i, (D i).HasProperty W) : (sigma D R).HasProperty W :=
  (hasProperty_iff _).mpr fun X ↦ by
    rw [sigma_rep]
    exact IsZariskiLocalAtSource.sigmaDesc fun i ↦ (hasProperty_iff _).mp (h i) X

/-- The problem represented by a coproduct is surjective over `Ell/B` if the members of the family
are jointly surjective. -/
theorem hasProperty_surjective_sigma
    (h : ∀ (X : EllObj B) (s : X.base), ∃ i, s ∈ Set.range ((D i).rep X).hom) :
    (sigma D R).HasProperty @Surjective :=
  (hasProperty_iff _).mpr fun X ↦ by
    rw [sigma_rep]
    exact Surjective.sigmaDesc_of_union_range_eq_univ
      (Set.eq_univ_of_forall fun s ↦ Set.mem_iUnion.mpr (h X s))

/-- The problem represented by a finite coproduct is quasi-compact over `Ell/B` if the members of
the family are. -/
theorem hasProperty_quasiCompact_sigma [Finite ι] (h : ∀ i, (D i).HasProperty @QuasiCompact) :
    (sigma D R).HasProperty @QuasiCompact :=
  (hasProperty_iff _).mpr fun X ↦ by
    rw [sigma_rep]
    let 𝒰 := sigmaOpenCover fun i ↦ ((D i).rep X).left
    -- by definition, `𝒰` has the index type of the family and consists of the inclusions
    have : Finite 𝒰.I₀ := inferInstanceAs (Finite ι)
    have h𝒰 (i : ι) : 𝒰.f i ≫ (Scheme.sigmaOver fun i ↦ (D i).rep X).hom = ((D i).rep X).hom :=
      Over.w (Scheme.sigmaOverι (fun i ↦ (D i).rep X) i)
    exact QuasiCompact.of_openCover _ 𝒰 fun i ↦
      (congrArg QuasiCompact (h𝒰 i)).mpr ((hasProperty_iff _).mp (h i) X)

end TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData
