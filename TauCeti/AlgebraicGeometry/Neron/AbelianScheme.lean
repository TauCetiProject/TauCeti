/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
public import TauCeti.AlgebraicGeometry.Neron.Model
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.GroupScheme.WeilExtension.Dedekind
import TauCeti.AlgebraicGeometry.Neron.BaseChange

/-!
# Abelian schemes are Néron models

Let `S` be a connected Dedekind scheme, expressed as an integral, locally Noetherian and normal
scheme of dimension at most one, and let `j : Spec K(S) ⟶ S` be the inclusion of its generic point.
A proper group scheme over `S` has the Néron mapping property relative to `j`. An abelian scheme
is moreover smooth, so it is the Néron model of its generic fibre.

The same holds over a nonempty open `U` of `S`, with the generic point of `S` regarded as a point of
`U`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty.of_isProper_of_grpObj`: proper group schemes
  have the Néron mapping property.
* `TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty.fromSpecStalkOfMem_of_isProper_of_grpObj`:
  proper group schemes over a nonempty open `U` of `S` have the Néron mapping property relative to
  the generic point of `S`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.neronModel`: an abelian scheme as the marked Néron model
  of its generic fibre.
* `TauCeti.AlgebraicGeometry.AbelianScheme.neronModelOpens`: an abelian scheme over `U` as a Néron
  model over `U` of its fibre over the generic point of `S`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.neronModel_extend_mulBy`: multiplication by `n` on
  the generic fibre extends to multiplication by `n`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Proposition 8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] [IsNormalScheme S]

/-- **Proper group schemes over a Dedekind base have the Néron mapping property.** -/
theorem Neron.NeronMappingProperty.of_isProper_of_grpObj (hdim : topologicalKrullDim S ≤ 1)
    (G : Over S) [GrpObj G] [IsProper G.hom] :
    Neron.NeronMappingProperty (S.fromSpecStalk (genericPoint S)) G :=
  Neron.mappingProperty_iff_existsUnique_hom.2 fun _ f (_ : Smooth f) v hv ↦
    existsUnique_hom_of_isProper_of_grpObj hdim f v hv

/-- A proper group scheme over a nonempty open `U` of a connected Dedekind scheme `S` has the Néron
mapping property relative to the generic point of `S`, regarded as a point of `U`. -/
theorem Neron.NeronMappingProperty.fromSpecStalkOfMem_of_isProper_of_grpObj
    (hdim : topologicalKrullDim S ≤ 1) {U : S.Opens} (hU : genericPoint S ∈ U)
    (G : Over U.toScheme) [GrpObj G] [IsProper G.hom] :
    Neron.NeronMappingProperty (U.fromSpecStalkOfMem (genericPoint S) hU) G := by
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have hgen : genericPoint U = ⟨genericPoint S, hU⟩ :=
    Subtype.ext (genericPoint_eq_of_isOpenImmersion U.ι)
  have H := Neron.NeronMappingProperty.of_isProper_of_grpObj
    (U.ι.isEmbedding.isInducing.topologicalKrullDim_le.trans hdim) G
  rw [hgen] at H
  exact H.fromSpecStalkOfMem hU

namespace AbelianScheme

/-- **Abelian schemes are Néron models**: an abelian scheme over a connected Dedekind scheme is the
marked Néron model of its generic fibre (Bosch–Lütkebohmert–Raynaud, *Néron Models*, §1.2,
Proposition 8). -/
@[expose, simps]
noncomputable def neronModel (hdim : topologicalKrullDim S ≤ 1) (A : AbelianScheme S) :
    Neron.NeronModel (S.fromSpecStalk (genericPoint S))
      (A.baseChange (S.fromSpecStalk (genericPoint S))).toOver where
  model := A.toOver
  genericIso := Iso.refl _
  smooth := inferInstance
  isSeparated := inferInstance
  quasiCompact := inferInstance
  mappingProperty := Neron.NeronMappingProperty.of_isProper_of_grpObj hdim A.toOver

/-- An abelian scheme over a nonempty open `U` of a connected Dedekind scheme `S`, whose fibre over
the generic point of `S` is identified with `A`, as a Néron model of `A` over `U`. The body is
exposed so that `(B.neronModelOpens hS e).model` is definitionally `B.toOver`. -/
@[expose, simps]
noncomputable def neronModelOpens (hS : topologicalKrullDim S ≤ 1)
    {A : Over (Spec S.functionField)} {U : S.Opens} {hU : genericPoint S ∈ U} (B : AbelianScheme U)
    (e : (B.baseChange (U.fromSpecStalkOfMem (genericPoint S) hU)).toOver ≅ A) :
    Neron.NeronModel (U.fromSpecStalkOfMem (genericPoint S) hU) A where
  model := B.toOver
  genericIso := e
  smooth := inferInstance
  isSeparated := inferInstance
  quasiCompact := inferInstance
  mappingProperty :=
    Neron.NeronMappingProperty.fromSpecStalkOfMem_of_isProper_of_grpObj hS hU B.toOver

/-- The marked fibre map of an abelian scheme over `U`, as a Néron model over `U`, is the inverse of
the given identification followed by the projection of the base change. -/
@[simp]
theorem neronModelOpens_genericι (hS : topologicalKrullDim S ≤ 1)
    {A : Over (Spec S.functionField)} {U : S.Opens} {hU : genericPoint S ∈ U} (B : AbelianScheme U)
    (e : (B.baseChange (U.fromSpecStalkOfMem (genericPoint S) hU)).toOver ≅ A) :
    (B.neronModelOpens hS e).genericι =
      e.inv.left ≫ pullback.fst B.toOver.hom (U.fromSpecStalkOfMem (genericPoint S) hU) :=
  (B.neronModelOpens hS e).genericIso_inv_left_fst.symm

/-- The map from the generic fibre of an abelian scheme to its Néron model is the projection of the
base change. -/
@[simp]
theorem neronModel_genericι (hdim : topologicalKrullDim S ≤ 1) (A : AbelianScheme S) :
    (A.neronModel hdim).genericι =
      pullback.fst A.toOver.hom (S.fromSpecStalk (genericPoint S)) := by
  -- The marking is the identity, up to the definitional equality of the total space of
  -- `A.baseChange _` with the pullback, so its underlying morphism composes away.
  exact (Category.id_comp _).symm.trans (A.neronModel hdim).genericIso_hom_left_genericι

/-- Multiplication by `n` on the generic fibre of an abelian scheme `A` extends to multiplication by
`n` on `A`. -/
@[simp]
theorem neronModel_extend_mulBy (hdim : topologicalKrullDim S ≤ 1) (A : AbelianScheme S) (n : ℤ) :
    (A.neronModel hdim).extend A.toOver A.smooth
      ((A.baseChange (S.fromSpecStalk (genericPoint S))).mulBy n) = A.mulBy n := by
  refine Eq.symm ((A.neronModel hdim).eq_extend_iff.mpr ?_)
  -- The marking is the identity. `pullback_map_mulBy` identifies the base change of `A` along
  -- the generic point, as an object over `Spec K(S)`, with `(Over.pullback _).obj A.toOver`, which
  -- it is by the definition of `AbelianScheme.baseChange`.
  rw [neronModel_genericIso, Iso.refl_hom]
  exact (Category.comp_id _).trans (A.pullback_map_mulBy _ n)

end AbelianScheme

end TauCeti.AlgebraicGeometry
