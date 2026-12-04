/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.AlgebraicGeometry.Sites.Etale.ConstantSheaf

/-!
# The constant étale sheaf of groups

For a scheme `S` and a group `M`, the locally constant functions `U → M` on étale `S`-schemes form
a sheaf of groups on the small étale site of `S`
(`AlgebraicGeometry.Scheme.etaleLocallyConstantGrpSheaf S M`), with the pointwise group law and
restriction by composition. Its underlying sheaf of sets is
`AlgebraicGeometry.Scheme.etaleLocallyConstantSheaf S` at `M`, which is the constant étale sheaf
with value `M` (`AlgebraicGeometry.Scheme.constantSheafIsoEtaleLocallyConstantSheaf`). It is the
coefficient sheaf of étale torsors under a constant group, for instance `ℤ/2`-torsors.

## Main definitions

* `AlgebraicGeometry.Scheme.etaleLocallyConstantGrpPresheaf S M`: the presheaf of groups
  `U ↦ LocallyConstant U M`.
* `AlgebraicGeometry.Scheme.etaleLocallyConstantGrpSheaf S M`: the same presheaf as a sheaf of
  groups for the small étale topology.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, §2.0, for constant étale sheaves.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u}) (M : Type u) [Group M]

/-- The presheaf of groups on the small étale site of `S` of locally constant functions with values
in the group `M`, `U ↦ LocallyConstant U M` with the pointwise group law. Restriction is
composition with the underlying continuous map. -/
@[expose, implicit_reducible, simps]
def etaleLocallyConstantGrpPresheaf : S.Etaleᵒᵖ ⥤ GrpCat.{u} where
  obj U := GrpCat.of (LocallyConstant U.unop.left M)
  map f := GrpCat.ofHom (LocallyConstant.comapMonoidHom f.unop.left.base.hom)

/-- The underlying presheaf of sets of `etaleLocallyConstantGrpPresheaf S M` is the presheaf of
locally constant functions with values in `M`. -/
def etaleLocallyConstantGrpPresheafCompForgetIso :
    etaleLocallyConstantGrpPresheaf S M ⋙ CategoryTheory.forget GrpCat.{u} ≅
      (etaleLocallyConstantPresheaf S).obj M :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- **Locally constant functions form an étale sheaf of groups.** -/
theorem isSheaf_etaleLocallyConstantGrpPresheaf :
    Presheaf.IsSheaf (smallEtaleTopology S) (etaleLocallyConstantGrpPresheaf S M) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget GrpCat.{u})
    ((Presheaf.isSheaf_of_iso_iff (etaleLocallyConstantGrpPresheafCompForgetIso S M)).2
      (isSheaf_etaleLocallyConstantPresheaf S M))

/-- The constant étale sheaf of groups with value `M`: the sheaf of locally constant functions
`U ↦ LocallyConstant U M` on the small étale site of `S`, with the pointwise group law. Its
underlying sheaf of sets is the constant sheaf, by `constantSheafIsoEtaleLocallyConstantSheaf`. -/
@[expose, implicit_reducible]
def etaleLocallyConstantGrpSheaf : Sheaf (smallEtaleTopology S) GrpCat.{u} :=
  ⟨etaleLocallyConstantGrpPresheaf S M, isSheaf_etaleLocallyConstantGrpPresheaf S M⟩

/-- The sections of `etaleLocallyConstantGrpSheaf S M` over `U` are the locally constant
functions `U → M`. -/
@[simp]
theorem etaleLocallyConstantGrpSheaf_obj_obj (U : S.Etaleᵒᵖ) :
    (etaleLocallyConstantGrpSheaf S M).obj.obj U = GrpCat.of (LocallyConstant U.unop.left M) :=
  (rfl)

/-- Restriction in `etaleLocallyConstantGrpSheaf S M` is composition with the underlying
continuous map. -/
theorem etaleLocallyConstantGrpSheaf_obj_map_apply {U V : S.Etaleᵒᵖ} (f : U ⟶ V)
    (z : LocallyConstant U.unop.left M) :
    (etaleLocallyConstantGrpSheaf S M).obj.map f z = z.comap f.unop.left.base.hom :=
  (rfl)

end AlgebraicGeometry.Scheme
