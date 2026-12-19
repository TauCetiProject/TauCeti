/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens
public import TauCeti.AlgebraicGeometry.Cohomology.PuncturedPlane
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Column
import TauCeti.Topology.Sheaves.Functors

/-!
# The first higher direct image of the punctured plane

Let `R` be a nonzero commutative ring and `f : 𝔸²_R ∖ {0} ⟶ Spec R` the structure morphism of the
punctured plane. It is quasi-compact and quasi-separated (its source is a quasi-compact open of
`𝔸²_R`, `TauCeti.PuncturedAffineSpace.instCompactSpace`), so over the affine base `Spec R` the
global sections of `R¹ f_* 𝒪` are `H¹(𝔸²_R ∖ {0}, 𝒪)`
(`AlgebraicGeometry.Scheme.Hom.higherDirectImageSectionsAddEquiv`), which is nonzero
(`TauCeti.PuncturedAffineSpace.nontrivial_cohomology_one_puncturedPlane`). Hence `R¹ f_* 𝒪 ≠ 0`,
so a quasi-compact quasi-separated morphism to an affine base can have a nonzero first higher
direct image of the structure sheaf.

* `TauCeti.PuncturedAffineSpace.nontrivial_higherDirectImage_one_puncturedPlane`: the global
  sections of `R¹ f_* 𝒪` are nonzero.
* `TauCeti.PuncturedAffineSpace.not_isZero_higherDirectImage_one_puncturedPlane`: `R¹ f_* 𝒪` is
  not the zero module.

The same holds for the direct image `f_*` of abelian sheaves on the small Zariski sites, and then
the Leray spectral sequence `E₂^{p,q} = Hᵖ(Spec R, Rᵠ f_* 𝒪) ⇒ H^{p+q}(𝔸²_R ∖ {0}, 𝒪)`
(`CategoryTheory.Functor.leraySpectralSequence`) has a nonzero term `E₂^{0,1}`. Since `f_* 𝒪` is
quasi-coherent on the affine scheme `Spec R`, `H¹(Spec R, f_* 𝒪) = 0`, so the edge map
`H¹(𝔸²_R ∖ {0}, 𝒪) ⟶ H⁰(Spec R, R¹ f_* 𝒪) = E₂^{0,1}` is injective
(`CategoryTheory.Sheaf.H.lerayColumnEdge_injective`), and its source is nonzero. This holds over
every nonzero ring, in particular for `𝔸²_k ∖ {0} ⟶ Spec k` over a field `k`. A nonzero term on
page two is not evidence of a nonzero differential.

* `TauCeti.PuncturedAffineSpace.nontrivial_H_zero_rightDerived_one_puncturedPlane`:
  `H⁰(Spec R, R¹ f_* 𝒪)` is nonzero for abelian sheaves.
* `TauCeti.PuncturedAffineSpace.not_isZero_rightDerived_one_puncturedPlane`: `R¹ f_* 𝒪` is not the
  zero abelian sheaf.
* `TauCeti.PuncturedAffineSpace.not_isZero_leraySpectralSequence_page_two_X_zero_one`: the term
  `E₂^{0,1}` of the Leray spectral sequence of `f` and `𝒪` is nonzero.

## References

* [Stacks Project, Lemma 21.14.5 (Tag 0732)](https://stacks.math.columbia.edu/tag/0732), for the
  Leray spectral sequence and its edge maps.
* R. Hartshorne, *Algebraic Geometry*, Exercise III.4.3, for `H¹(𝔸²_R ∖ {0}, 𝒪) ≠ 0`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.PuncturedAffineSpace

variable (R : Type u) [CommRing R] [Nontrivial R]

/-- **The punctured plane has a nonzero first higher direct image.** Over a nonzero ring `R`, the
global sections of `R¹ f_* 𝒪` for the structure morphism `f : 𝔸²_R ∖ {0} ⟶ Spec R` are nonzero:
they are `H¹(𝔸²_R ∖ {0}, 𝒪)`. -/
theorem nontrivial_higherDirectImage_one_puncturedPlane :
    Nontrivial Γ(((puncturedAffineSpace R (Fin 2)).hom.higherDirectImage 1).obj
      (SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf), ⊤) := by
  have := nontrivial_cohomology_one_puncturedPlane (R := R)
  let f := (puncturedAffineSpace R (Fin 2)).hom
  let M := SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf
  have e := (f.higherDirectImageSectionsAddEquiv M 1 (isAffineOpen_top (Spec (.of R)))).symm.trans
    (eqToIso (congrArg (cohomologyOn M 1) (Scheme.Hom.preimage_top f)) ≪≫
      cohomologyOnTopIso M 1).addCommGroupIsoToAddEquiv
  exact e.toEquiv.nontrivial

/-- **`R¹ f_* 𝒪 ≠ 0` for the punctured plane.** Over a nonzero ring `R`, the first higher direct
image of the structure sheaf along `f : 𝔸²_R ∖ {0} ⟶ Spec R` is not the zero module. -/
theorem not_isZero_higherDirectImage_one_puncturedPlane :
    ¬ IsZero (((puncturedAffineSpace R (Fin 2)).hom.higherDirectImage 1).obj
      (SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf)) := fun h ↦ by
  have := nontrivial_higherDirectImage_one_puncturedPlane R
  -- `Γ(M, ⊤)` is the value at `⊤` of the abelian presheaf `(Scheme.Modules.toPresheaf _).obj M`.
  exact not_subsingleton _ (AddCommGrpCat.subsingleton_of_isZero (G := Γ(_, ⊤))
    (((Scheme.Modules.toPresheaf _).map_isZero h).obj (.op ⊤)))

section Leray

open TopologicalSpace

/-- **`H⁰(Spec R, R¹ f_* 𝒪) ≠ 0` for the punctured plane, for abelian sheaves.** Over a nonzero
ring `R`, let `f_*` be the direct image of abelian sheaves along the structure morphism
`f : 𝔸²_R ∖ {0} ⟶ Spec R` and `𝒪` the structure sheaf of `𝔸²_R ∖ {0}` as an abelian sheaf. Then
`H⁰(Spec R, R¹ f_* 𝒪)` is nonzero: the edge map `H¹(𝔸²_R ∖ {0}, 𝒪) ⟶ H⁰(Spec R, R¹ f_* 𝒪)` of the
Leray spectral sequence is injective, since `H¹(Spec R, f_* 𝒪) = 0` for the quasi-coherent
`f_* 𝒪` on the affine `Spec R`, and its source is nonzero. -/
theorem nontrivial_H_zero_rightDerived_one_puncturedPlane :
    Nontrivial (Sheaf.H.{u} (((TopCat.Sheaf.pushforward AddCommGrpCat.{u}
      (puncturedAffineSpace R (Fin 2)).hom.base).rightDerived 1).obj
        ((SheafOfModules.toSheaf (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf).obj
          (SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf))) 0) := by
  let f := (puncturedAffineSpace R (Fin 2)).hom
  let 𝒪 := SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf
  have : ((Scheme.Modules.pushforward f).obj 𝒪).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec (.of R)).ringCatSheaf).prop_of_iso
      (f.higherDirectImageZeroIso.app 𝒪)
      (f.isQuasicoherent_higherDirectImage 𝒪 0)
  have : Nontrivial ((Sheaf.functorH _ 1).obj ((SheafOfModules.toSheaf _).obj 𝒪)) :=
    nontrivial_cohomology_one_puncturedPlane (R := R)
  -- the underlying abelian sheaf of `f_* 𝒪` is, by definition, the direct image of the abelian
  -- sheaf of `𝒪` (`TauCeti.AlgebraicGeometry.pushforward_comp_toSheaf`, proved by `rfl`), so the
  -- vanishing of `H¹(Spec R, f_* 𝒪)` applies to the latter
  exact (Sheaf.H.lerayColumnEdge_injective
    ((Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _)
    ((Opens.map f.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).symm
    ((SheafOfModules.toSheaf _).obj 𝒪) (fun q hq hq' ↦ absurd hq' (by lia))
    (Scheme.Modules.subsingleton_cohomology_succ_of_isAffine ((Scheme.Modules.pushforward f).obj 𝒪)
      0)).nontrivial

/-- **`R¹ f_* 𝒪 ≠ 0` for the punctured plane, for abelian sheaves.** Over a nonzero ring `R`, the
first right derived functor of the direct image `f_*` of abelian sheaves along the structure
morphism `f : 𝔸²_R ∖ {0} ⟶ Spec R` does not vanish on the structure sheaf of `𝔸²_R ∖ {0}`. -/
theorem not_isZero_rightDerived_one_puncturedPlane :
    ¬ IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat.{u}
      (puncturedAffineSpace R (Fin 2)).hom.base).rightDerived 1).obj
        ((SheafOfModules.toSheaf (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf).obj
          (SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf))) := fun h ↦ by
  have := nontrivial_H_zero_rightDerived_one_puncturedPlane R
  exact not_subsingleton _ (Sheaf.subsingleton_H_of_isZero h 0)

/-- **The Leray spectral sequence of the punctured plane has a nonzero term `E₂^{0,1}`.** Over a
nonzero ring `R`, for the direct image `f_*` of abelian sheaves along the structure morphism
`f : 𝔸²_R ∖ {0} ⟶ Spec R` and the structure sheaf `𝒪` of `𝔸²_R ∖ {0}`, the term
`E₂^{0,1} = H⁰(Spec R, R¹ f_* 𝒪)` of the Leray spectral sequence
`E₂^{p,q} = Hᵖ(Spec R, Rᵠ f_* 𝒪) ⇒ H^{p+q}(𝔸²_R ∖ {0}, 𝒪)` is nonzero. -/
theorem not_isZero_leraySpectralSequence_page_two_X_zero_one :
    ¬ IsZero (((((TopCat.Sheaf.pushforward AddCommGrpCat.{u}
      (puncturedAffineSpace R (Fin 2)).hom.base).leraySpectralSequence
        ((SheafOfModules.toSheaf (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf).obj
          (SheafOfModules.unit (puncturedAffineSpace R (Fin 2)).left.ringCatSheaf))).page 2).X
            (0, 1) : AddCommGrpCat.{u})) := fun h ↦
  -- `E₂^{0,1}` is `H⁰(Spec R, R¹ f_* 𝒪)`
  @not_subsingleton _ (nontrivial_H_zero_rightDerived_one_puncturedPlane R)
    (AddCommGrpCat.subsingleton_of_isZero
      (h.of_iso (Functor.leraySpectralSequenceSecondPageXIso
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (puncturedAffineSpace R (Fin 2)).hom.base)
        _ 0 1).symm))

end Leray

end TauCeti.PuncturedAffineSpace
