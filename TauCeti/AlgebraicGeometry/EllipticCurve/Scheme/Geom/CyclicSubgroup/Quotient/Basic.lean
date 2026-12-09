/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Translation.BaseChange
public import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation.Relative
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GlobalSections
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Locus
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# The scheme quotient of an elliptic curve by a finite subgroup

Let `C` be a finite locally free closed subgroup scheme of an elliptic curve `E` killed by `N > 0`.
Then the multiplication map `[N]` is finite and invariant under translation by `C`. Relative to
its target, the invariant functions give the quotient scheme (`quotientOfSubgroup`). The
projection is finite locally free, and its kernel pair is the translation relation, which makes
its formation compatible with arbitrary base change. A cyclic subgroup of order `N` is such a
subgroup (`IsCyclicSubgroup.quotient`), and then the projection has degree `N`.

Any such quotient has `C` as its fibre over the origin, and that fibre lies in `E[N]`. So where
`N` is invertible the projection is étale, and the quotient is a smooth proper curve with
geometrically integral fibres.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (I : E.carrier.IdealSheafData) (N : ℕ)

/-- An effective quotient of the translation relation of the closed subscheme cut out by `I`,
together with a factorization of multiplication by `N` through it. It exists when `I` cuts out a
finite locally free subgroup scheme killed by `N > 0` (`quotientOfSubgroup`), in particular for a
cyclic subgroup of order `N` (`IsCyclicSubgroup.quotient`), the case the name refers to. -/
structure CyclicQuotient where
  /-- The scheme of cosets. -/
  carrier : Scheme.{u}
  /-- The quotient projection. -/
  π : E.carrier ⟶ carrier
  /-- The map from the quotient through which multiplication by the order factors. -/
  factorMulBy : carrier ⟶ E.carrier
  /-- The maps compose to multiplication by the order. -/
  π_factorMulBy : π ≫ factorMulBy = (E.mulBy N).left
  /-- The intermediate map is affine over the target of multiplication. -/
  isAffineHom_factorMulBy : IsAffineHom factorMulBy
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

attribute [instance] CyclicQuotient.isFinite CyclicQuotient.flat CyclicQuotient.surjective
  CyclicQuotient.locallyOfFinitePresentation CyclicQuotient.isAffineHom_factorMulBy

variable {E I N}

/-- A chosen scheme of orbits of a finite locally free closed subgroup scheme killed by `N > 0`:
a quotient of the translation relation, which exists because the relation is finite locally free
and lies over the target of the finite morphism `[N]`
(`AlgebraicGeometry.Scheme.Hom.exists_quotient_of_affine_over`). -/
noncomputable def quotientOfSubgroup [NeZero N]
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))
    [IsFinite (I.subschemeι ≫ E.structureMap)] [Flat (I.subschemeι ≫ E.structureMap)]
    [LocallyOfFinitePresentation (I.subschemeι ≫ E.structureMap)]
    (hN : I.subschemeι ≫ (E.mulBy N).left = I.subschemeι ≫ E.structureMap ≫ E.zero) :
    E.CyclicQuotient I N := by
  have := isEquivalenceRelation_subschemeTranslation hI
  have := E.isFinite_mulBy_left (Int.natCast_ne_zero.mpr (NeZero.ne N))
  apply Classical.choice
  obtain ⟨Q, q, d, hw, hd, hk, hf, hfl, hs, hl⟩ := Scheme.Hom.exists_quotient_of_affine_over
    (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap)) (E.subschemeTranslation I)
    (E.mulBy N).left (subschemeTranslation_mulBy hN)
  exact ⟨⟨Q, q, d, hw, hd, hk, hf, hfl, hs, hl⟩⟩

/-- A chosen scheme of orbits of a cyclic subgroup of positive order `N`: the quotient of a
finite locally free subgroup scheme killed by `N` (`quotientOfSubgroup`). -/
noncomputable def IsCyclicSubgroup.quotient [NeZero N] (h : E.IsCyclicSubgroup I N) :
    E.CyclicQuotient I N :=
  have := h.isFinite
  have := h.flat
  have := h.locallyOfFinitePresentation
  quotientOfSubgroup h.exists_grpObj_isMonHom h.subschemeι_comp_mulBy

namespace CyclicQuotient

variable (Q : E.CyclicQuotient I N)

/-- The structure map of the quotient family. -/
def structureMap : Q.carrier ⟶ S := Q.factorMulBy ≫ E.structureMap

/-- The quotient projection lies over the base. -/
@[reassoc (attr := simp)]
theorem π_structureMap : Q.π ≫ Q.structureMap = E.structureMap := by
  rw [structureMap, ← Category.assoc, Q.π_factorMulBy]
  exact Over.w (E.mulBy N)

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

/-- The orbit scheme is the coequalizer of the translation relation in schemes: the projection
is an effective epimorphism with the translation relation as kernel pair. -/
noncomputable def isColimitQuotientCofork :
    IsColimit (Cofork.ofπ Q.π Q.isKernelPair.w :
      Cofork (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap))
        (E.subschemeTranslation I)) :=
  (EffectiveEpi.getStruct Q.π).isColimitCoforkOfIsPullback Q.isKernelPair

/-- The orbit scheme represents the quotient sheaf on the fppf site. -/
noncomputable def isColimitFppfQuotientCofork :
    IsColimit (Cofork.ofπ (Scheme.fppfTopology.yoneda.map Q.π)
      (by rw [← Functor.map_comp, Q.isKernelPair.w, Functor.map_comp]) :
      Cofork (Scheme.fppfTopology.yoneda.map
        (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap)))
        (Scheme.fppfTopology.yoneda.map (E.subschemeTranslation I))) :=
  IsKernelPair.isColimitYonedaCofork Scheme.fppfTopology Q.isKernelPair
    (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage _))

/-- The quotient projection by a cyclic subgroup has degree equal to its order. -/
theorem finrank_π_eq (h : E.IsCyclicSubgroup I N) (y : Q.carrier) : Q.π.finrank y = N := by
  obtain ⟨x, rfl⟩ := Q.π.surjective y
  have := h.isFinite
  have := h.flat
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ Q.isKernelPair.flip x,
    Scheme.Hom.finrank_of_isPullback _ _ _ _ (IsPullback.of_hasPullback _ _).flip]
  exact h.finrank_eq _

/-- The closed subscheme is the fibre of the projection over the origin of the quotient. -/
theorem isPullback_subschemeι_π :
    IsPullback I.subschemeι (I.subschemeι ≫ E.structureMap) Q.π Q.zero :=
  isPullback_subschemeι_quotient_zero (Q := Over.mk Q.structureMap)
    (Over.homMk Q.π Q.π_structureMap) Q.isKernelPair

include Q in
/-- The closed subscheme is flat over the base, as a fibre of the projection. -/
theorem flat_subschemeι_structureMap : Flat (I.subschemeι ≫ E.structureMap) :=
  MorphismProperty.of_isPullback Q.isPullback_subschemeι_π Q.flat

include Q in
/-- The closed subscheme is locally of finite presentation over the base, as a fibre of the
projection. -/
theorem locallyOfFinitePresentation_subschemeι_structureMap :
    LocallyOfFinitePresentation (I.subschemeι ≫ E.structureMap) :=
  MorphismProperty.of_isPullback Q.isPullback_subschemeι_π Q.locallyOfFinitePresentation

include Q in
open MonObj in
/-- The closed subscheme lies in the `N`-torsion `E[N]`, since multiplication by `N` factors
through the projection. The order on ideal sheaves reverses containment of the associated
closed subschemes. -/
theorem ker_torsionι_le : (E.torsionι N).left.ker ≤ I := by
  let c : Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap :=
    Over.homMk I.subschemeι
  -- postcomposed with `factorMulBy`, the fibre square over the origin says that `[N]` sends the
  -- closed subscheme to the origin, which `[N]` fixes
  have hw := Q.isPullback_subschemeι_π.w =≫ Q.factorMulBy
  simp only [Category.assoc, Q.π_factorMulBy, ← zero_π, E.zero_mulBy_left] at hw
  have hc : c ≫ E.mulBy N = 1 := Over.OverMorphism.ext (by
    simpa only [c, Over.comp_left, Over.homMk_left, hom_one_left, Over.mk_hom, Category.assoc]
      using hw)
  have hker := (torsionLift c hc).left.le_ker_comp (E.torsionι N).left
  simpa only [← Over.comp_left, torsionLift_torsionι, c, Over.homMk_left,
    Scheme.IdealSheafData.ker_subschemeι] using hker

/-- For `N = 1`, the projection is an isomorphism: it is a flat surjection with a left
inverse. -/
theorem isIso_π_of_one (Q : E.CyclicQuotient I 1) : IsIso Q.π := by
  have : IsSplitMono Q.π := .mk' ⟨Q.factorMulBy, by simpa using Q.π_factorMulBy⟩
  have : Epi Q.π := Flat.epi_of_flat_of_surjective _
  exact isIso_of_epi_of_isSplitMono Q.π

/-- Away from the residue characteristics dividing `N`, the quotient is a finite étale cover. -/
theorem etale (hn : ∀ s : S, (N : S.residueField s) ≠ 0) : Etale Q.π := by
  have := Q.flat_subschemeι_structureMap
  have := Q.locallyOfFinitePresentation_subschemeι_structureMap
  have := E.etale_subscheme_of_ker_torsionι_le I
    (n := (N : ℤ)) (fun s ↦ by simpa using hn s) Q.ker_torsionι_le
  exact MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    Q.isKernelPair ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance

/-- Over a field of characteristic zero every cyclic subgroup gives a finite étale quotient on
every family over that field. The order is positive because it is the degree of the
projection. -/
theorem etale_of_charZero {k : Type u} [Field k] [CharZero k] (b : S ⟶ Spec (.of k))
    (h : E.IsCyclicSubgroup I N) : Etale Q.π := by
  apply Q.etale
  intro s
  have hN : N ≠ 0 := by
    rw [← Q.finrank_π_eq h (Q.π (E.zero s)), Ne, Q.π.finrank_eq_zero_iff_notMem_range, not_not]
    exact ⟨_, rfl⟩
  let φ := (Spec.preimage (S.fromSpecResidueField s ≫ b)).hom
  exact (map_natCast φ N) ▸ ((map_ne_zero (f := φ)).mpr (Nat.cast_ne_zero.mpr hN))

/-- The quotient is finite over the target of multiplication by the order where that order
is invertible. In particular affine opens of the original curve pull back to affine opens. -/
theorem isFinite_factorMulBy (hn : ∀ s : S, (N : S.residueField s) ≠ 0) :
    IsFinite Q.factorMulBy := by
  have := Q.etale hn
  have : IsProper (Q.π ≫ Q.factorMulBy) := Q.π_factorMulBy ▸ inferInstance
  have : LocallyOfFinitePresentation (Q.π ≫ Q.factorMulBy) := by
    rw [Q.π_factorMulBy]
    infer_instance
  have := LocallyOfFinitePresentation.of_comp_surjective Q.π Q.factorMulBy
  exact IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨IsProper.of_comp_surjective Q.π Q.factorMulBy, inferInstance⟩

/-- The quotient of a family by a subgroup killed by an invertible `N` is a smooth relative
curve: relative dimension descends along the étale cover `Q.π`. -/
theorem smoothOfRelativeDimension_structureMap (hn : ∀ s : S, (N : S.residueField s) ≠ 0) :
    SmoothOfRelativeDimension 1 Q.structureMap := by
  have := Q.etale hn
  have : SmoothOfRelativeDimension (0 + 1) (Q.π ≫ Q.structureMap) := by
    rw [π_structureMap, Nat.zero_add]
    infer_instance
  exact .of_comp_surjective (m := 0) Q.π Q.structureMap

/-- The quotient of a family by a subgroup killed by an invertible `N` is proper: properness
descends along the finite cover `Q.π`. -/
theorem isProper_structureMap (hn : ∀ s : S, (N : S.residueField s) ≠ 0) :
    IsProper Q.structureMap := by
  have := Q.smoothOfRelativeDimension_structureMap hn
  have := SmoothOfRelativeDimension.smooth 1 Q.structureMap
  have : IsProper (Q.π ≫ Q.structureMap) := by
    rw [π_structureMap]
    infer_instance
  exact .of_comp_universallyClosed_surjective Q.π Q.structureMap

/-- The quotient of a family by a subgroup killed by an invertible `N` has geometrically
integral fibres: it is smooth, and geometric connectedness descends along the cover `Q.π`. -/
theorem geometricallyIntegral_structureMap (hn : ∀ s : S, (N : S.residueField s) ≠ 0) :
    GeometricallyIntegral Q.structureMap := by
  have := Q.smoothOfRelativeDimension_structureMap hn
  have := SmoothOfRelativeDimension.smooth 1 Q.structureMap
  have : GeometricallyConnected (Q.π ≫ Q.structureMap) := by
    rw [π_structureMap]
    infer_instance
  exact TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_comp_surjective Q.π _

variable {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
  (hg : IsPullback g E'.structureMap E.structureMap f) (h₀ : E'.zero ≫ g = f ≫ E.zero)
  (Q' : E'.CyclicQuotient (I.comap g) N)

include hg h₀

/-- The quotient of the pulled-back pair is uniquely isomorphic to the pullback of the
original quotient, respecting its projection. -/
theorem existsUnique_baseChangeIso :
    ∃! e : Q'.carrier ≅ pullback Q.structureMap f, Q'.π ≫ e.hom =
      pullback.lift (g ≫ Q.π) E'.structureMap (by rw [Category.assoc, π_structureMap, hg.w]) :=
  by
    let H := IsPullback.of_hasPullback Q.structureMap f
    have he : quotientProjectionBaseChange hg H Q.π_structureMap =
        pullback.lift (g ≫ Q.π) E'.structureMap
          (by rw [Category.assoc, π_structureMap, hg.w]) := by
      apply pullback.hom_ext
      · rw [quotientProjectionBaseChange_fst, pullback.lift_fst]
      · rw [quotientProjectionBaseChange_snd, pullback.lift_snd]
    rw [← he]
    exact existsUnique_quotientIso_baseChange hg h₀ I H Q.π_structureMap Q.isKernelPair
      Q'.π Q'.isKernelPair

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

/-- The comparison of quotient schemes carries the zero section of the new family to the
pullback of the original zero section. -/
@[reassoc]
theorem zero_baseChangeIso_hom :
    Q'.zero ≫ (Q.baseChangeIso hg h₀ Q').hom =
      pullback.lift (f ≫ Q.zero) (𝟙 S') (by simp) := by
  apply pullback.hom_ext
  · simp only [← zero_π, Category.assoc, π_baseChangeIso_hom_assoc, pullback.lift_fst]
    rw [← reassoc_of% h₀]
  · simp

end CyclicQuotient

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
