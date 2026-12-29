/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Universal
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.FlatHigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Base change of higher direct images when the later ones are flat

Let `f : X ⟶ Y` be a quasi-compact morphism of schemes with affine diagonal, for instance a
separated one, and `M` a quasi-coherent module on `X`, flat over `Y`. Suppose that on some affine
open cover of `Y`, the sections of `R^j f_* M` on each member are flat over its coordinate ring
for every `j > q`. Then the formation of `R^q f_* M` commutes with every base change `Y' ⟶ Y`.
There is no flatness condition in degree `q`.

As in `TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange`, the comparison
is local on affine opens of the two bases. Here the affine theorem is
`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_of_flat_cohomology`.

Both criteria are adapted from Richard Eager's unpublished Lean formalization of Grassmannians.

## Main results

* `AlgebraicGeometry.Scheme.Hom.HigherDirectImageCommutesWithBaseChange.of_flat_sections`: the case
  where the sections of `R^j f_* M` for `j > q` on each member of an affine cover are flat.
* `AlgebraicGeometry.Scheme.Hom.HigherDirectImageCommutesWithBaseChange.of_isFiniteLocallyFree`: the
  case where `R^j f_* M` is finite locally free for `j > q`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [IsAffineHom (pullback.diagonal f)]
  {M : X.Modules} [M.IsQuasicoherent] {q : ℕ}
  (hM : M.IsFlatOver f)

include hM

/-- **Higher direct images commute with base change when the later ones are flat.** Let `f` be
quasi-compact with affine diagonal and `M` quasi-coherent and flat over the base. If the sections
of `R^j f_* M` over the members of an affine cover are flat for all `j > q`, then the formation of
`R^q f_* M` commutes with every base change. -/
theorem HigherDirectImageCommutesWithBaseChange.of_flat_sections {ι : Type*} (U : ι → Y.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : ⨆ i, U i = ⊤)
    (h : ∀ i j, q < j → Module.Flat Γ(Y, U i) Γ((f.higherDirectImage j).obj M, U i)) :
    f.HigherDirectImageCommutesWithBaseChange M q := by
  have : QuasiSeparated f := ⟨inferInstance⟩
  refine (f.higherDirectImageCommutesWithBaseChange_iff M q).2 fun X' Y' g' f' g H ↦ ?_
  refine H.isIso_higherDirectImageBaseChange_app_of_forall_affineOpens q M U hU
    (g.iSup_preimage_eq_top hcover) fun i V hV hVU ↦ ?_
  let := (g.appLE (U i) V hVU).hom.toAlgebra
  let := f.preimageOverAffineOpen (hU i)
  let := f'.preimageOverAffineOpen hV
  have : IsAffine (U i).toScheme := hU i
  have : CompactSpace (f ⁻¹ᵁ U i) :=
    isCompact_iff_compactSpace.mp (f.isCompact_preimage (hU i).isCompact)
  have : IsAffineHom (pullback.diagonal (f ∣_ U i)) :=
    IsAffineHom.diagonal_of_isPullback (isPullback_morphismRestrict f (U i)).flip
  -- The restriction has affine diagonal over the affine scheme `U i`, hence also absolutely.
  have := (f ∣_ U i).isAffineHom_diagonal_terminal_from
  refine bijective_cohomologyBaseChange_of_flat_cohomology
    (H.isPullback_resLE_preimage (hU i) hV hVU) _
    (fun x ↦ (M.flat_stalk_iff_flat_stalk_pullback_preimageOverAffineOpen f (hU i) x).mp
      (isFlatOver_iff.mp hM _))
    q fun j hj ↦ ?_
  have := h i j hj
  exact Module.Flat.of_linearEquiv ((f.higherDirectImageSectionsLinearEquiv M j (hU i)).trans
    (cohomologyOnTopBaseLinearEquiv ((Scheme.Modules.pullback (f ⁻¹ᵁ U i).ι).obj M)
      Γ(Y, U i) j)).symm

/-- Let `f` be quasi-compact with affine diagonal and `M` quasi-coherent and flat over the base. If
`R^j f_* M` is finite locally free for all `j > q`, then the formation of `R^q f_* M` commutes with
every base change. -/
theorem HigherDirectImageCommutesWithBaseChange.of_isFiniteLocallyFree
    (h : ∀ j, q < j → isFiniteLocallyFree Y ((f.higherDirectImage j).obj M)) :
    f.HigherDirectImageCommutesWithBaseChange M q :=
  have : QuasiSeparated f := ⟨inferInstance⟩
  .of_flat_sections hM (fun U : Y.affineOpens ↦ U.val) (fun U ↦ U.property)
    (iSup_affineOpens_eq_top Y) fun U j hj ↦
      have := (isFiniteLocallyFree_iff_forall_isAffineOpen _).1 (h j hj) U U.property
      have := this.2
      inferInstance

end AlgebraicGeometry.Scheme.Hom
