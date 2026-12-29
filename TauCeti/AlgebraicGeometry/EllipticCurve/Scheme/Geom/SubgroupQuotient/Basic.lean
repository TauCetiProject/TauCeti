/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Translation.BaseChange
import TauCeti.CategoryTheory.Sites.KernelPair
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GlobalSections
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Locus
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.GroupScheme.TranslationQuotient
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# The scheme quotient of an elliptic curve by a finite subgroup scheme

Let `C` be a closed subscheme of an elliptic curve `E`. A quotient of `E` by translations along `C`
(`SubgroupQuotient`) is a finite locally free surjection from `E` whose kernel pair is the
translation relation. It is unique up to unique isomorphism (`SubgroupQuotient.existsUnique_iso`)
and has `C` as its fibre over the origin, and the projection has the same rank as `C`
(`SubgroupQuotient.finrank_π`). Finite presentation, separatedness, properness, smoothness and
geometric connectedness descend along the projection, so over any base the quotient is a smooth
proper curve with geometrically integral fibres. Its formation is compatible with arbitrary base
change: the pullback of a quotient is a quotient of the pulled-back curve
(`SubgroupQuotient.baseChange`), and every quotient of the pulled-back curve is uniquely isomorphic
to it (`SubgroupQuotient.baseChangeIso`). The resulting morphism from a quotient of the pulled-back
curve to the original quotient is `SubgroupQuotient.baseChangeHom`.

If `C` is a finite locally free closed subgroup scheme killed by some `n ≠ 0`, a quotient exists
(`quotientOfSubgroup`): the multiplication map `[n]` is finite and invariant under translation by
`C`, and the invariant functions relative to its target give the quotient scheme. By Deligne's
theorem (`TauCeti.GroupScheme.pow_eq_one_of_finrank_of_mono`) such an `n` always exists when `C` has
constant rank, namely the rank itself. Multiplication by any `n` that kills `C` factors through the
quotient (`SubgroupQuotient.factorMulBy`), and where `n` is invertible the projection is étale
(`SubgroupQuotient.etale_π`).

## References

* K. Česnavičius, *A modular description of `X₀(n)`*, Algebra Number Theory 11 (2017),
  [arXiv:1511.07475](https://arxiv.org/abs/1511.07475): Theorem 2.2.4 constructs the quotient of a
  generalized elliptic curve by a finite locally free subgroup over any base and shows that it
  commutes with base change, and Corollary 2.2.7 gives its universal property.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (I : E.carrier.IdealSheafData)

/-- An fppf quotient, over the base, of an elliptic curve by translations along the closed subscheme
cut out by `I`: a finite locally free surjection whose kernel pair is the translation relation. It
is unique up to unique isomorphism (`SubgroupQuotient.existsUnique_iso`), and it exists when `I`
cuts out a finite locally free subgroup scheme killed by some `n ≠ 0` (`quotientOfSubgroup`). -/
structure SubgroupQuotient where
  /-- The scheme of cosets. -/
  carrier : Scheme.{u}
  /-- The quotient projection. -/
  π : E.carrier ⟶ carrier
  /-- The structure map of the quotient family. -/
  structureMap : carrier ⟶ S
  /-- The quotient projection lies over the base. -/
  π_structureMap : π ≫ structureMap = E.structureMap
  /-- Translation by the subgroup is the kernel pair of the projection. -/
  isKernelPair : IsKernelPair π (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap))
    (E.subschemeTranslation I)
  /-- The projection is finite. -/
  isFinite : IsFinite π
  /-- The projection is flat. -/
  flat : Flat π
  /-- The projection covers its target. -/
  surjective : Surjective π
  /-- The projection is locally of finite presentation. -/
  locallyOfFinitePresentation : LocallyOfFinitePresentation π

attribute [instance] SubgroupQuotient.isFinite SubgroupQuotient.flat SubgroupQuotient.surjective
  SubgroupQuotient.locallyOfFinitePresentation

attribute [reassoc (attr := simp)] SubgroupQuotient.π_structureMap

variable {E I} {n : ℤ}

/-- A chosen scheme of orbits of a finite locally free closed subgroup scheme killed by `n ≠ 0`:
the quotient of `TauCeti.GroupScheme.exists_quotient_of_comp_eq_one` for the finite homomorphism
`[n]`. -/
noncomputable def quotientOfSubgroup [NeZero n]
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))
    [Flat (I.subschemeι ≫ E.structureMap)]
    [LocallyOfFinitePresentation (I.subschemeι ≫ E.structureMap)]
    (h : I.subschemeι ≫ (E.mulBy n).left = I.subschemeι ≫ E.structureMap ≫ E.zero) :
    E.SubgroupQuotient I := by
  have := E.isFinite_mulBy_left (NeZero.ne n)
  -- `C ⟶ S` is finite, since followed by the zero section it is the restriction of `[n]` to `C`
  have : IsFinite ((I.subschemeι ≫ E.structureMap) ≫ E.zero) := by
    rw [Category.assoc, ← h]
    infer_instance
  have : IsFinite (I.subschemeι ≫ E.structureMap) := .of_comp _ E.zero
  let i : Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap :=
    Over.homMk I.subschemeι
  have : Mono i := Over.mono_of_mono_left i
  -- instance search does not reduce the structure map of `Over.mk`
  have : IsFinite (Over.mk (I.subschemeι ≫ E.structureMap)).hom := by simpa only [Over.mk_hom]
  have : Flat (Over.mk (I.subschemeι ≫ E.structureMap)).hom := by simpa only [Over.mk_hom]
  have : LocallyOfFinitePresentation (Over.mk (I.subschemeι ≫ E.structureMap)).hom := by
    simpa only [Over.mk_hom]
  apply Classical.choice
  obtain ⟨grp, hi⟩ := hI
  obtain ⟨Q, p, -, -, -, hk, hf, hfl, hs, hl⟩ := GroupScheme.exists_quotient_of_comp_eq_one i
    (E.mulBy n) (homMk_subschemeι_comp_mulBy_eq_one_iff.mpr h)
  refine ⟨⟨Q.left, p.left, Q.hom, Over.w p, ?_, hf, hfl, hs, hl⟩⟩
  simpa only [Over.forget_map, Over.fst_left, Over.mk_hom, subschemeTranslation_def, i] using
    hk.map (Over.forget S)

namespace SubgroupQuotient

variable (Q : E.SubgroupQuotient I)

/-- The image of the origin in the quotient. -/
def zero : S ⟶ Q.carrier := E.zero ≫ Q.π

/-- The projection sends the origin of the curve to the origin of the quotient. -/
@[reassoc (attr := simp)]
theorem zero_π : E.zero ≫ Q.π = Q.zero := (rfl)

/-- The origin of the quotient is a section of its structure map. -/
@[reassoc (attr := simp)]
theorem zero_structureMap : Q.zero ≫ Q.structureMap = 𝟙 _ := by
  rw [← Q.zero_π, Category.assoc, π_structureMap, E.zero_comp]

/-- The structure morphism of the quotient induces an isomorphism on the sections over
every open of the base. -/
instance isIso_structureMap_app (U : S.Opens) : IsIso (Q.structureMap.app U) := by
  have : IsIso ((Q.π ≫ Q.structureMap).app U) := by rw [π_structureMap]; infer_instance
  have e := ConcreteCategory.bijective_of_isIso ((Q.π ≫ Q.structureMap).app U)
  -- `(Q.π ≫ Q.structureMap).app U` is `Q.structureMap.app U ≫ Q.π.app _` by definition, over the
  -- preimage `Q.π ⁻¹ᵁ Q.structureMap ⁻¹ᵁ U`; rewriting with `Scheme.Hom.comp_app` instead leaves
  -- the opens of the composite mismatched, so state the composite of functions directly
  change Function.Bijective ((Q.π.app _) ∘ Q.structureMap.app U) at e
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨e.1.of_comp, e.2.of_comp_left (Q.π.app_injective _)⟩

/-- The orbit scheme is the coequalizer of the translation relation in schemes. -/
noncomputable def isColimitQuotientCofork :
    IsColimit (Cofork.ofπ Q.π Q.isKernelPair.w :
      Cofork (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap))
        (E.subschemeTranslation I)) :=
  (EffectiveEpi.getStruct Q.π).isColimitCoforkOfIsPullback Q.isKernelPair

/-- Two quotients of an elliptic curve by translations along the same closed subscheme are uniquely
isomorphic, compatibly with the projections. -/
theorem existsUnique_iso (Q' : E.SubgroupQuotient I) :
    ∃! e : Q.carrier ≅ Q'.carrier, Q.π ≫ e.hom = Q'.π := by
  have he : Q.π ≫
      (Q.isColimitQuotientCofork.coconePointUniqueUpToIso Q'.isColimitQuotientCofork).hom = Q'.π :=
    Q.isColimitQuotientCofork.comp_coconePointUniqueUpToIso_hom Q'.isColimitQuotientCofork
      WalkingParallelPair.one
  exact ⟨_, he, fun e he' ↦ Iso.ext ((cancel_epi Q.π).mp (he'.trans he.symm))⟩

/-- The orbit scheme represents the quotient sheaf on the fppf site. -/
noncomputable def isColimitFppfQuotientCofork :
    IsColimit (Cofork.ofπ (Scheme.fppfTopology.yoneda.map Q.π)
      (by rw [← Functor.map_comp, Q.isKernelPair.w, Functor.map_comp]) :
      Cofork (Scheme.fppfTopology.yoneda.map
        (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap)))
        (Scheme.fppfTopology.yoneda.map (E.subschemeTranslation I))) :=
  IsKernelPair.isColimitYonedaCofork Scheme.fppfTopology Q.isKernelPair
    (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage _))

/-- The closed subscheme is the fibre of the projection over the origin of the quotient. -/
theorem isPullback_subschemeι_π :
    IsPullback I.subschemeι (I.subschemeι ≫ E.structureMap) Q.π Q.zero :=
  isPullback_subschemeι_of_isKernelPair (Q := Over.mk Q.structureMap)
    (Over.homMk Q.π Q.π_structureMap) Q.isKernelPair

include Q in
/-- The closed subscheme is finite over the base. -/
theorem isFinite_subschemeι_structureMap : IsFinite (I.subschemeι ≫ E.structureMap) :=
  MorphismProperty.of_isPullback Q.isPullback_subschemeι_π Q.isFinite

include Q in
/-- The closed subscheme is flat over the base. -/
theorem flat_subschemeι_structureMap : Flat (I.subschemeι ≫ E.structureMap) :=
  MorphismProperty.of_isPullback Q.isPullback_subschemeι_π Q.flat

include Q in
/-- The closed subscheme is locally of finite presentation over the base. -/
theorem locallyOfFinitePresentation_subschemeι_structureMap :
    LocallyOfFinitePresentation (I.subschemeι ≫ E.structureMap) :=
  MorphismProperty.of_isPullback Q.isPullback_subschemeι_π Q.locallyOfFinitePresentation

/-- The rank of the projection at a point of the quotient is the rank of the subgroup scheme at
the image of that point in the base. -/
theorem finrank_π (y : Q.carrier) :
    Q.π.finrank y = (I.subschemeι ≫ E.structureMap).finrank (Q.structureMap y) := by
  let p : Over.mk E.structureMap ⟶ Over.mk Q.structureMap := Over.homMk Q.π Q.π_structureMap
  have : IsFinite p.left := Q.isFinite
  have : Flat p.left := Q.flat
  have : Surjective p.left := Q.surjective
  exact GroupScheme.finrank_left_eq_finrank_of_isKernelPair _ p
    (isKernelPair_rightTranslationAlong_of_isKernelPair_left p Q.isKernelPair) y

/-- The structure map of the quotient is locally of finite presentation. -/
instance locallyOfFinitePresentation_structureMap :
    LocallyOfFinitePresentation Q.structureMap := by
  have : Smooth E.structureMap := SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFinitePresentation (Q.π ≫ Q.structureMap) := by
    rw [π_structureMap]
    infer_instance
  -- finite presentation descends along the finite locally free cover `Q.π`
  exact .of_comp_isFinite_flat_surjective Q.π Q.structureMap

/-- The quotient is separated over the base. -/
instance isSeparated_structureMap : IsSeparated Q.structureMap := by
  have : IsSeparated (Q.π ≫ Q.structureMap) := by
    rw [π_structureMap]
    infer_instance
  -- separatedness descends along the universally closed surjection `Q.π`
  exact .of_comp_surjective Q.π Q.structureMap

/-- The inverse image in the curve of the origin of the quotient is the closed subscheme. -/
@[simp]
theorem comap_π_ker_zero : Q.zero.ker.comap Q.π = I := by
  have : IsClosedImmersion Q.zero :=
    Q.zero.isClosedImmersion_of_comp_eq_id (f := Q.structureMap) Q.zero_structureMap
  rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ Q.isPullback_subschemeι_π,
    Scheme.IdealSheafData.ker_subschemeι]

/-- The quotient is proper over the base. -/
instance isProper_structureMap : IsProper Q.structureMap := by
  have : IsProper (Q.π ≫ Q.structureMap) := by
    rw [π_structureMap]
    infer_instance
  exact .of_comp_surjective Q.π Q.structureMap

/-- The quotient is smooth over the base. -/
instance smooth_structureMap : Smooth Q.structureMap := by
  have : Smooth (Q.π ≫ Q.structureMap) := by
    rw [π_structureMap]
    exact SmoothOfRelativeDimension.smooth 1 _
  -- smoothness descends along the finite locally free cover `Q.π`
  exact Smooth.of_comp_surjective Q.π Q.structureMap

/-- The quotient has geometrically integral fibres. -/
instance geometricallyIntegral_structureMap : GeometricallyIntegral Q.structureMap := by
  have : GeometricallyConnected (Q.π ≫ Q.structureMap) := by
    rw [π_structureMap]
    infer_instance
  -- geometric connectedness descends along `Q.π`, and `Q.structureMap` is smooth
  have := GeometricallyConnected.of_comp_surjective Q.π Q.structureMap
  infer_instance

/-- The quotient is a smooth relative curve. -/
instance smoothOfRelativeDimension_structureMap : SmoothOfRelativeDimension 1 Q.structureMap := by
  have : SmoothOfRelativeDimension 1 (Q.π ≫ Q.structureMap) := by
    rw [π_structureMap]
    infer_instance
  -- relative dimension one descends along the finite flat cover `Q.π`
  exact .of_comp_locallyQuasiFinite_flat_surjective Q.π Q.structureMap

section FactorMulBy

/-! ### An integer killing the subgroup

If `n` kills the closed subscheme, then multiplication by `n` factors through the quotient. -/

variable (h : I.subschemeι ≫ (E.mulBy n).left = I.subschemeι ≫ E.structureMap ≫ E.zero)

/-- The map from the quotient to the curve through which multiplication by `n`, an integer killing
the subgroup, factors. -/
noncomputable def factorMulBy : Q.carrier ⟶ E.carrier :=
  Cofork.IsColimit.desc Q.isColimitQuotientCofork (E.mulBy n).left
    (subschemeTranslation_mulBy h).symm

/-- The projection followed by the factoring map is multiplication by `n`. -/
@[reassoc (attr := simp)]
theorem π_factorMulBy : Q.π ≫ Q.factorMulBy h = (E.mulBy n).left :=
  Cofork.IsColimit.π_desc' Q.isColimitQuotientCofork _ _

/-- The map through which multiplication by `n` factors lies over the base. -/
@[reassoc (attr := simp)]
theorem factorMulBy_structureMap : Q.factorMulBy h ≫ E.structureMap = Q.structureMap := by
  apply (cancel_epi Q.π).mp
  rw [π_factorMulBy_assoc, π_structureMap]
  exact Over.w (E.mulBy n)

/-- The map through which multiplication by `n` factors sends the origin of the quotient to the
origin of the curve. -/
@[reassoc (attr := simp)]
theorem zero_factorMulBy : Q.zero ≫ Q.factorMulBy h = E.zero := by
  rw [← zero_π, Category.assoc, π_factorMulBy, E.zero_mulBy_left]

/-- For `n ≠ 0`, the map through which multiplication by `n` factors is finite. -/
instance isFinite_factorMulBy [NeZero n] : IsFinite (Q.factorMulBy h) := by
  have := E.isFinite_mulBy_left (NeZero.ne n)
  have : IsFinite (Q.π ≫ Q.factorMulBy h) := by rwa [π_factorMulBy]
  have : IsProper (Q.factorMulBy h ≫ E.structureMap) := by
    rw [factorMulBy_structureMap]
    infer_instance
  have : IsProper (Q.factorMulBy h) := .of_comp _ E.structureMap
  exact .of_surjective_of_isIntegralHom_comp Q.π (Q.factorMulBy h)

/-- If the closed subscheme is killed by `1`, the projection is an isomorphism. -/
theorem isIso_π_of_subschemeι_comp_mulBy_one
    (h : I.subschemeι ≫ (E.mulBy 1).left = I.subschemeι ≫ E.structureMap ≫ E.zero) :
    IsIso Q.π := by
  -- the projection is a flat surjection, hence an epimorphism, and `factorMulBy` is a left inverse
  have : IsSplitMono Q.π := .mk' ⟨Q.factorMulBy h, by simp⟩
  have : Epi Q.π := Flat.epi_of_flat_of_surjective _
  exact isIso_of_epi_of_isSplitMono Q.π

include h in
/-- Away from the residue characteristics dividing an integer `n` that kills the subgroup, the
quotient projection is étale. -/
theorem etale_π (hn : ∀ s : S, (n : S.residueField s) ≠ 0) : Etale Q.π := by
  have := Q.flat_subschemeι_structureMap
  have := Q.locallyOfFinitePresentation_subschemeι_structureMap
  have := E.etale_subscheme_of_ker_torsionι_le I hn
    (ker_torsionι_le_of_subschemeι_comp_mulBy h)
  exact MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    Q.isKernelPair ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance

end FactorMulBy

section BaseChange

variable {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
  (hg : IsPullback g E'.structureMap E.structureMap f) (h₀ : E'.zero ≫ g = f ≫ E.zero)

/-- The base change of a quotient along a cartesian pointed morphism `g` of elliptic curves over
`f : S' ⟶ S`: the pullback of the scheme of cosets along `f`, with the base change of the
projection. Under `baseChangeIso` its projection is the base-changed projection
(`π_baseChangeIso_hom`). -/
noncomputable def baseChange : E'.SubgroupQuotient (I.comap g) :=
  let π' := pullback.lift (g ≫ Q.π) E'.structureMap (by rw [Category.assoc, π_structureMap, hg.w])
  have hπ : IsPullback g π' Q.π (pullback.fst _ _) :=
    .of_bot_of_comp_eq hg (.of_hasPullback _ _) Q.π_structureMap (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
  { carrier := pullback Q.structureMap f
    π := π'
    structureMap := pullback.snd Q.structureMap f
    π_structureMap := pullback.lift_snd _ _ _
    isKernelPair := isKernelPair_subschemeTranslation_comap hg h₀ I (.of_hasPullback _ _)
      Q.π_structureMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) Q.isKernelPair
    isFinite := MorphismProperty.of_isPullback hπ inferInstance
    flat := MorphismProperty.of_isPullback hπ inferInstance
    surjective := MorphismProperty.of_isPullback hπ inferInstance
    locallyOfFinitePresentation := MorphismProperty.of_isPullback hπ inferInstance }

variable (Q' : E'.SubgroupQuotient (I.comap g))

include hg h₀

/-- The quotient of the pulled-back pair is uniquely isomorphic to the pullback of the
original quotient, compatibly with the projections. -/
theorem existsUnique_baseChangeIso :
    ∃! e : Q'.carrier ≅ pullback Q.structureMap f, Q'.π ≫ e.hom =
      pullback.lift (g ≫ Q.π) E'.structureMap (by rw [Category.assoc, π_structureMap, hg.w]) :=
  Q'.existsUnique_iso (Q.baseChange hg h₀)

/-- Canonical comparison from the quotient of a base change to the base change of the quotient. -/
noncomputable def baseChangeIso : Q'.carrier ≅ pullback Q.structureMap f :=
  (Q.existsUnique_baseChangeIso hg h₀ Q').choose

/-- The comparison is the unique isomorphism carrying the projection of the quotient of the base
change to the base change of the projection. -/
@[reassoc (attr := simp)]
theorem π_baseChangeIso_hom : Q'.π ≫ (Q.baseChangeIso hg h₀ Q').hom =
    pullback.lift (g ≫ Q.π) E'.structureMap (by rw [Category.assoc, π_structureMap, hg.w]) :=
  (Q.existsUnique_baseChangeIso hg h₀ Q').choose_spec.1

/-- The comparison respects the structure morphisms to the new base. -/
@[reassoc (attr := simp)]
theorem baseChangeIso_hom_snd : (Q.baseChangeIso hg h₀ Q').hom ≫ pullback.snd _ _ =
    Q'.structureMap := by
  apply (cancel_epi Q'.π).mp
  rw [π_baseChangeIso_hom_assoc, pullback.lift_snd, π_structureMap]

/-- The quotient of the base change is the pullback of the original quotient along `f`, through the
comparison followed by the first projection. -/
theorem isPullback_baseChangeIso_hom_fst :
    IsPullback ((Q.baseChangeIso hg h₀ Q').hom ≫ pullback.fst _ _) Q'.structureMap
      Q.structureMap f :=
  .of_iso_pullback ⟨by simp [pullback.condition]⟩ (Q.baseChangeIso hg h₀ Q') rfl (by simp)

/-- The comparison carries the map through which multiplication by `n` factors on the quotient of
the base change to the base change of that map on the original quotient. -/
@[reassoc]
theorem baseChangeIso_hom_fst_factorMulBy
    (h : I.subschemeι ≫ (E.mulBy n).left = I.subschemeι ≫ E.structureMap ≫ E.zero) :
    (Q.baseChangeIso hg h₀ Q').hom ≫ pullback.fst _ _ ≫ Q.factorMulBy h =
      Q'.factorMulBy (comap_subschemeι_comp_mulBy hg h₀ h) ≫ g := by
  apply (cancel_epi Q'.π).mp
  rw [π_baseChangeIso_hom_assoc, pullback.lift_fst_assoc, Category.assoc, π_factorMulBy,
    π_factorMulBy_assoc, mulBy_left_comp_of_isPullback hg h₀]

/-- The comparison of quotient schemes carries the zero section of the new family to the
pullback of the original zero section. -/
@[reassoc (attr := simp)]
theorem zero_baseChangeIso_hom :
    Q'.zero ≫ (Q.baseChangeIso hg h₀ Q').hom =
      pullback.lift (f ≫ Q.zero) (𝟙 S') (by simp) := by
  apply pullback.hom_ext
  · simp only [← zero_π, Category.assoc, π_baseChangeIso_hom_assoc, pullback.lift_fst]
    rw [← reassoc_of% h₀]
  · simp

end BaseChange

section BaseChangeHom

/-! ### The morphism from the quotient of a base change

The subgroup of `E'` is given here by any ideal sheaf `I'` equal to `I.comap g`, since the inverse
image of a subgroup often arises in another form, for instance as the subgroup generated by the
base change of a generator. -/

variable {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
  (hg : IsPullback g E'.structureMap E.structureMap f) (h₀ : E'.zero ≫ g = f ≫ E.zero)
  {I' : E'.carrier.IdealSheafData} (hI : I' = I.comap g) (Q' : E'.SubgroupQuotient I')

include hg h₀ hI in
private theorem exists_baseChangeHom : ∃ m : Q'.carrier ⟶ Q.carrier,
    Q'.π ≫ m = g ≫ Q.π ∧ IsPullback m Q'.structureMap Q.structureMap f := by
  subst hI
  exact ⟨(Q.baseChangeIso hg h₀ Q').hom ≫ pullback.fst _ _, by simp,
    Q.isPullback_baseChangeIso_hom_fst hg h₀ Q'⟩

/-- The morphism from a quotient of the base change `E'` of `E` by the inverse image of the subgroup
to the quotient of `E`: the unique morphism compatible with `g` and the two projections
(`π_baseChangeHom`, `eq_baseChangeHom`). -/
noncomputable def baseChangeHom : Q'.carrier ⟶ Q.carrier :=
  (Q.exists_baseChangeHom hg h₀ hI Q').choose

/-- The morphism between the quotients is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem π_baseChangeHom : Q'.π ≫ Q.baseChangeHom hg h₀ hI Q' = g ≫ Q.π :=
  (Q.exists_baseChangeHom hg h₀ hI Q').choose_spec.1

/-- The quotient of the base change is the base change of the quotient, through
`baseChangeHom`. -/
theorem isPullback_baseChangeHom :
    IsPullback (Q.baseChangeHom hg h₀ hI Q') Q'.structureMap Q.structureMap f :=
  (Q.exists_baseChangeHom hg h₀ hI Q').choose_spec.2

/-- A morphism between the quotients which is compatible with the projections is
`baseChangeHom`. -/
theorem eq_baseChangeHom {m : Q'.carrier ⟶ Q.carrier} (hm : Q'.π ≫ m = g ≫ Q.π) :
    m = Q.baseChangeHom hg h₀ hI Q' :=
  (cancel_epi Q'.π).mp (hm.trans (Q.π_baseChangeHom hg h₀ hI Q').symm)

/-- The morphism between the quotients carries the origin to the origin. -/
@[reassoc (attr := simp)]
theorem zero_baseChangeHom : Q'.zero ≫ Q.baseChangeHom hg h₀ hI Q' = f ≫ Q.zero := by
  rw [← zero_π, Category.assoc, π_baseChangeHom, reassoc_of% h₀, zero_π]

/-- The morphism between the quotients is compatible with the maps through which multiplication by
an integer killing the subgroups factors. -/
@[reassoc]
theorem baseChangeHom_factorMulBy
    (h : I.subschemeι ≫ (E.mulBy n).left = I.subschemeι ≫ E.structureMap ≫ E.zero)
    (h' : I'.subschemeι ≫ (E'.mulBy n).left = I'.subschemeι ≫ E'.structureMap ≫ E'.zero) :
    Q.baseChangeHom hg h₀ hI Q' ≫ Q.factorMulBy h = Q'.factorMulBy h' ≫ g := by
  apply (cancel_epi Q'.π).mp
  rw [π_baseChangeHom_assoc, π_factorMulBy, π_factorMulBy_assoc,
    mulBy_left_comp_of_isPullback hg h₀]

end BaseChangeHom

end SubgroupQuotient

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
