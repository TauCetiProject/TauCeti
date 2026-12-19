/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Affine
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Flat base change for higher direct images

For a Cartesian square with flat base change, the higher direct images of a
quasi-coherent sheaf under a quasi-compact quasi-separated morphism commute with
base change. The proof uses
`CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app_of_baseAffineCover`.
Flatness gives bijectivity of the canonical cohomology comparison on each affine chart.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3.
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH).
* The canonical comparison follows the approach of
  [Tau Ceti #45755](https://github.com/TauCetiProject/TauCeti/pull/45755)
  by Axel Delaval, Jie Xu and Shitan Xu.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

variable (H : IsPullback g' f' f g) (q : ℕ) [QuasiCompact f] [QuasiSeparated f]
  (M : X.Modules) [M.IsQuasicoherent]

/-- **Flat base change for higher direct images.** Let `g' ≫ f = f' ≫ g` be a cartesian square of
schemes with `g : Y' ⟶ Y` flat and `f : X ⟶ Y` quasi-compact and quasi-separated. For every
quasi-coherent `𝒪_X`-module `M` and every `q`, the base change map
`g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an isomorphism. -/
theorem _root_.CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app [Flat g] :
    IsIso ((higherDirectImageBaseChange H.w q).app M) := by
  let U : Y.affineOpens → Y.Opens := Subtype.val
  let J := Σ i : Y.affineOpens, {V : Y'.affineOpens // (V : Y'.Opens) ≤ g ⁻¹ᵁ U i}
  refine H.isIso_higherDirectImageBaseChange_app_of_baseAffineCover q M (J := J)
    U (fun U ↦ U.property) (fun j ↦ j.2.val.val) (fun j ↦ j.2.val.property)
    (g.iSup_affineOpens_le_preimage_eq_top_of_iSup_eq_top U (iSup_affineOpens_eq_top Y))
    Sigma.fst (fun j ↦ j.2.property) ?_
  rintro ⟨⟨U₀, hU⟩, ⟨⟨V, hV⟩, hVU⟩⟩
  let := (g.appLE U₀ V hVU).hom.toAlgebra
  let := f.preimageOverAffineOpen hU
  let := f'.preimageOverAffineOpen hV
  have : Module.Flat Γ(Y, U₀) Γ(Y', V) :=
    HasRingHomProperty.appLE @Flat g ‹_› ⟨U₀, hU⟩ ⟨V, hV⟩ hVU
  have := f.compactSpace_preimage_of_isAffineOpen hU
  have : QuasiSeparatedSpace (f ⁻¹ᵁ U₀) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (f ⁻¹ᵁ U₀).isOpen).1
      (f.isQuasiSeparated_preimage hU.isQuasiSeparated)
  exact bijective_cohomologyBaseChange
    (H.isPullback_resLE_preimage hU hV hVU)
    ((pullback (f ⁻¹ᵁ U₀).ι).obj M) q

end TauCeti.AlgebraicGeometry
