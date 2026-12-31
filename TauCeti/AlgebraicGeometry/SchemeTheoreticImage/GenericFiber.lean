/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Image
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Closures of closed subschemes of the generic fibre

Let `p : X ⟶ S` be a morphism of schemes and `ι : X_η ⟶ X` the base change of a morphism
`j : η ⟶ S`, typically the generic point `Spec K(S) ⟶ S` of an integral scheme, so that `X_η` is
the generic fibre of `X`. The closure in `X` of a closed subscheme `V(J)` of `X_η` is its
scheme-theoretic image `V(J.map ι)`. This file proves the three properties that make the closure
the canonical model of `V(J)` over `S`.

* *Generic fibre.* When `j` is a quasi-compact flat monomorphism, the generic fibre of the closure
  is `V(J)` again, with its full scheme structure:
  `AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_flat_of_mono`, applied to `ι`.
* *Flat closed subschemes are closures.* When `j` is quasi-compact and scheme-theoretically
  dominant, a closed subscheme `V(I)` of `X` flat over `S` is the closure of its own generic fibre
  (`AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_isPullback_of_flat`), because the generic
  fibre of a flat scheme is scheme-theoretically dense in it. So the closure is the only `S`-flat
  closed subscheme with generic fibre `V(J)`, once it is itself flat
  (`AlgebraicGeometry.Scheme.IdealSheafData.eq_map_iff_comap_eq_of_isPullback`).
* *Flatness.* When `S` is integral with valuation rings as stalks (for instance a Dedekind
  scheme, whose stalks are fields and discrete valuation rings) and `j` is its generic point, the
  closure is flat over `S` (`AlgebraicGeometry.Scheme.Hom.flat_imageι_comp_of_valuationRing`,
  applied to `V(J) ⟶ X_η ⟶ X`): the sections of the closure embed into sections of `V(J)`, on
  which the nonzero sections of `S` act invertibly through the function field.

*Images of morphisms.* If a morphism `f` of schemes over a ring `R` becomes a closed immersion after
extension of scalars to a flat `R`-algebra `K`, for instance the fraction field of a domain, then
its source and its scheme-theoretic image have the same scalar extension to `K`
(`TauCeti.isIso_genericFiberMapOfHom_toImage`).

On points, a prime of `𝒪_{X,x}` over the zero ideal of `𝒪_{S,p x}` is a generization of `x` in the
generic fibre (`AlgebraicGeometry.Scheme.fromSpecStalk_mem_range_of_comap_stalkMap_eq_bot`).

Together the three properties say that the closure is the unique `S`-flat closed subscheme of `X`
with generic fibre `V(J)` (`AlgebraicGeometry.Scheme.IdealSheafData.existsUnique_flat_comap_eq`).
Its formation commutes with flat base change by
`AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_isPullback_of_flat`, and on affine opens it
is the contraction of ideals described by `AlgebraicGeometry.Scheme.IdealSheafData.ideal_map`.

*Change of the base.* Let `g : T ⟶ S` be a morphism from another integral scheme, `X' = X ×_S T`,
and `γ` a map from the generic fibre of `X'` over `T` to `X_η` compatible with the projection
`X' ⟶ X`; for dominant `g` it exists and is unique
(`TauCeti.AlgebraicGeometry.existsUnique_comp_eq_comp_of_isPullback`). Over a base `S` whose
stalks are valuation rings, the closure of the inverse image of `V(J)` along `γ` is the base change
of the closure of `V(J)`, whether or not `g` is flat
(`AlgebraicGeometry.Scheme.IdealSheafData.map_comap_eq_comap_map_of_isPullback` and
`AlgebraicGeometry.Scheme.IdealSheafData.exists_isPullback_subschemeι_map_comap`): the base change
of the closure is flat over `T`, with generic fibre the inverse image of `V(J)`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §2.5, pp. 55–56 (schematic closures over a Dedekind base).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, §4.3
  (flatness over Dedekind schemes).
* The Stacks Project, Tag 0AUW (torsion-free modules over a Dedekind domain are flat).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X S Xη : Scheme.{u}} {p : X ⟶ S} {ι : Xη ⟶ X}

namespace Scheme

/-- For a point `x` of `X` and a prime `P` of `𝒪_{X,x}` lying over the zero ideal of `𝒪_{S,p x}`,
the generization of `x` corresponding to `P` lies in the generic fibre of `p`. -/
theorem fromSpecStalk_mem_range_of_comap_stalkMap_eq_bot [IsIntegral S]
    {q : Xη ⟶ Spec S.functionField} (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (x : X) (P : Spec (X.presheaf.stalk x))
    (hP : (PrimeSpectrum.asIdeal P).comap (p.stalkMap x).hom = ⊥) :
    X.fromSpecStalk x P ∈ Set.range ι := by
  rw [Scheme.Pullback.range_fst_of_isPullback h, Set.mem_preimage, range_fromSpecStalk,
    Set.mem_ofPred_eq, ← Scheme.Hom.comp_apply, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    Scheme.Hom.comp_apply]
  have hP' : Spec.map (p.stalkMap x) P = genericPoint (Spec (S.presheaf.stalk (p x))) := by
    rw [Spec.map_apply, genericPoint_eq_bot_of_affine]
    refine PrimeSpectrum.ext ((PrimeSpectrum.comap_asIdeal _ P).trans ?_)
    rwa [PrimeSpectrum.asIdeal_bot]
  rw [hP', isDominant_iff_genericPoint_eq.mp inferInstance]

namespace IdealSheafData

section Base

variable {η : Scheme.{u}} {j : η ⟶ S} {q : Xη ⟶ η}

/-- **A flat closed subscheme is the closure of its generic fibre.** Let `ι : X_η ⟶ X` be the base
change of a quasi-compact, scheme-theoretically dominant `j : η ⟶ S` along `p : X ⟶ S`. If the
closed subscheme `V(I)` of `X` is flat over `S`, then its generic fibre is scheme-theoretically
dense in it, so `V(I)` is the scheme-theoretic image of its generic fibre `V(I.comap ι)`. -/
theorem map_comap_of_isPullback_of_flat (h : IsPullback ι q p j)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] (I : X.IdealSheafData)
    [Flat (I.subschemeι ≫ p)] : (I.comap ι).map ι = I := by
  have hP : IsPullback (pullback.fst ι I.subschemeι ≫ q) (pullback.snd ι I.subschemeι) j
      (I.subschemeι ≫ p) := (IsPullback.of_hasPullback ι I.subschemeι).paste_horiz h.flip
  have := IsSchemeTheoreticallyDominant.of_isPullback hP
  rw [map, ← comapIso_hom_fst, Category.assoc, pullback.condition, Scheme.Hom.ker_comp_of_isIso,
    Scheme.Hom.ker_comp]
  simp [Scheme.Hom.ker_eq_bot]

/-- **Uniqueness of the flat closure.** Let `ι : X_η ⟶ X` be the base change of a flat,
quasi-compact, scheme-theoretically dominant monomorphism `j : η ⟶ S` along `p : X ⟶ S`, such as
the generic point of an integral scheme. A closed subscheme `V(I)` of `X` flat over `S` is the
closure of a closed subscheme `V(J)` of `X_η` exactly when its generic fibre is `V(J)`. -/
theorem eq_map_iff_comap_eq_of_isPullback (h : IsPullback ι q p j) [Flat j] [Mono j]
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] {I : X.IdealSheafData}
    [Flat (I.subschemeι ≫ p)] {J : Xη.IdealSheafData} : I = J.map ι ↔ I.comap ι = J := by
  have : Flat ι := MorphismProperty.of_isPullback h.flip ‹_›
  have : QuasiCompact ι := MorphismProperty.of_isPullback h.flip ‹_›
  have : Mono ι := h.mono_fst_of_mono
  constructor
  · rintro rfl
    exact J.comap_map_of_flat_of_mono ι
  · rintro rfl
    exact (map_comap_of_isPullback_of_flat h I).symm

end Base

variable [IsIntegral S] {q : Xη ⟶ Spec S.functionField}
  (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
include hS

/-- Over an integral scheme `S` whose stalks are valuation rings, for instance a Dedekind scheme,
the closure in `X` of a closed subscheme of the generic fibre of `p : X ⟶ S` is flat over `S`. -/
theorem flat_subschemeι_map_comp (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (J : Xη.IdealSheafData) : Flat ((J.map ι).subschemeι ≫ p) :=
  have : QuasiCompact ι := MorphismProperty.of_isPullback h.flip inferInstance
  Scheme.Hom.flat_imageι_comp_of_valuationRing hS (J.subschemeι ≫ ι) (J.subschemeι ≫ q)
    (by simp [h.w])

/-- **The closure of a generic closed subscheme.** Over an integral scheme `S` whose stalks are
valuation rings, for instance a Dedekind scheme, every closed subscheme `V(J)` of the generic fibre
of `p : X ⟶ S` extends to exactly one closed subscheme of `X` that is flat over `S` and has
generic fibre `V(J)`, namely its closure `V(J.map ι)`. -/
theorem existsUnique_flat_comap_eq (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (J : Xη.IdealSheafData) :
    ∃! I : X.IdealSheafData, Flat (I.subschemeι ≫ p) ∧ I.comap ι = J := by
  have : IsSchemeTheoreticallyDominant (S.fromSpecStalk (genericPoint S)) := .of_isDominant _
  have := flat_subschemeι_map_comp hS h J
  refine ⟨J.map ι, ⟨this, (eq_map_iff_comap_eq_of_isPullback h).1 rfl⟩, ?_⟩
  rintro I ⟨hI, rfl⟩
  exact (map_comap_of_isPullback_of_flat h I).symm

variable {X' T Xη' : Scheme.{u}} {p' : X' ⟶ T} {ι' : Xη' ⟶ X'} {g : T ⟶ S} {g' : X' ⟶ X}
  [IsIntegral T] {q' : Xη' ⟶ Spec T.functionField} {γ : Xη' ⟶ Xη}

/-- **Closures of generic subschemes commute with change of the base.** Let `p : X ⟶ S` be a
morphism to an integral scheme whose stalks are valuation rings, `X' = X ×_S T` its base change to
an integral scheme `T`, and `V(J)` a closed subscheme of the generic fibre of `X`. The closure in
`X'` of the inverse image of `V(J)` in the generic fibre of `X'` is the base change of the closure
of `V(J)` in `X`. -/
theorem map_comap_eq_comap_map_of_isPullback (J : Xη.IdealSheafData)
    (hX : IsPullback g' p' p g) (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (h' : IsPullback ι' q' p' (T.fromSpecStalk (genericPoint T))) (hγ : γ ≫ ι = ι' ≫ g') :
    (J.comap γ).map ι' = (J.map ι).comap g' := by
  have hJ := flat_subschemeι_map_comp hS h J
  have : IsSchemeTheoreticallyDominant (S.fromSpecStalk (genericPoint S)) := .of_isDominant _
  have : IsSchemeTheoreticallyDominant (T.fromSpecStalk (genericPoint T)) := .of_isDominant _
  -- The base change of the closure of `V(J)` is flat over `T`, with generic fibre `V(J.comap γ)`.
  have : Flat (((J.map ι).comap g').subschemeι ≫ p') :=
    MorphismProperty.of_isPullback ((J.map ι).isPullback_subschemeMap_comap p hX) hJ
  refine ((eq_map_iff_comap_eq_of_isPullback h').2 ?_).symm
  rw [← comap_comp, ← hγ, comap_comp, (eq_map_iff_comap_eq_of_isPullback h).1 rfl]

/-- The closure of the base change of `V(J)` is a base change of the closure of `V(J)`, compatibly
with the structure morphisms to `T` and `S`. -/
theorem exists_isPullback_subschemeι_map_comap (J : Xη.IdealSheafData)
    (hX : IsPullback g' p' p g) (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (h' : IsPullback ι' q' p' (T.fromSpecStalk (genericPoint T))) (hγ : γ ≫ ι = ι' ≫ g') :
    ∃ a : ((J.comap γ).map ι').subscheme ⟶ (J.map ι).subscheme,
      IsPullback a (((J.comap γ).map ι').subschemeι ≫ p') ((J.map ι).subschemeι ≫ p) g := by
  rw [map_comap_eq_comap_map_of_isPullback hS J hX h h' hγ]
  exact ⟨_, (J.map ι).isPullback_subschemeMap_comap p hX⟩

/-- If the closure of `V(J)` is locally of finite presentation over `S`, then the closure of its
base change is locally of finite presentation over `T`. -/
theorem locallyOfFinitePresentation_subschemeι_map_comap (J : Xη.IdealSheafData)
    (hX : IsPullback g' p' p g) (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (h' : IsPullback ι' q' p' (T.fromSpecStalk (genericPoint T))) (hγ : γ ≫ ι = ι' ≫ g')
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] :
    LocallyOfFinitePresentation (((J.comap γ).map ι').subschemeι ≫ p') :=
  let ⟨_, ha⟩ := exists_isPullback_subschemeι_map_comap hS J hX h h' hγ
  MorphismProperty.of_isPullback ha inferInstance

end IdealSheafData

end Scheme

end AlgebraicGeometry

open AlgebraicGeometry

namespace TauCeti

/-- **The generic fibre of the image.** Let `f : X ⟶ Y` be a quasi-compact morphism over a ring `R`
and `K` a flat `R`-algebra. If the scalar extension `f_K` is a closed immersion, then the scalar
extension to `K` of the morphism from `X` to the scheme-theoretic image of `f` is an isomorphism. -/
theorem isIso_genericFiberMapOfHom_toImage {X Y : Scheme.{u}} {R K : Type u} [CommRing R]
    [CommRing K] [Algebra R K] [Module.Flat R K] (f : X ⟶ Y) {p : Y ⟶ Spec (.of R)}
    {q : X ⟶ Spec (.of R)} (hf : f ≫ p = q) [QuasiCompact f]
    (hK : IsClosedImmersion (genericFiberMapOfHom R K f hf)) :
    IsIso (genericFiberMapOfHom R K f.toImage ((f.toImage_imageι_assoc p).trans hf)) := by
  -- `f_K` is the composite of `g`, the scalar extension of `X ⟶ f.image`, and of `i`
  let g := genericFiberMapOfHom R K f.toImage ((f.toImage_imageι_assoc p).trans hf)
  let i := genericFiberMapOfHom R K f.imageι (toBase := p) rfl
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr ‹_›)
  have : IsSchemeTheoreticallyDominant g :=
    .of_isPullback (isPullback_genericFiberMapOfHom R K f.toImage _).flip
  have : IsClosedImmersion (g ≫ i) := by
    simpa only [g, i, ← genericFiberMapOfHom_comp, f.toImage_imageι]
  have : IsClosedImmersion i := MorphismProperty.of_isPullback
    (isPullback_genericFiberMapOfHom R K f.imageι rfl).flip inferInstance
  have := IsClosedImmersion.of_comp_isClosedImmersion g i
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr g.ker_eq_bot

end TauCeti
