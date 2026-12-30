/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
import Mathlib.AlgebraicGeometry.Modules.Tilde
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Leray
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Point

/-!
# The stalks and the support of higher direct images

Let `f : X ⟶ Y` be a morphism of schemes and `M` a sheaf of modules on `X`. The higher direct images
`R^q f_* M` are supported in the closure of the image of `f`
(`AlgebraicGeometry.Scheme.Hom.setOf_nontrivial_stalk_higherDirectImage_subset`). If `M` is
quasi-coherent, then for `q > 0` their stalks vanish at each point with a neighbourhood over which
`f` is affine (`AlgebraicGeometry.Scheme.Hom.subsingleton_stalk_higherDirectImage_succ`). So if
`f` is affine over an open containing every point other than `y`, then `R^q f_* M`, for `q > 0`,
vanishes as soon as its global sections do
(`AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_succ_of_isAffineHom_morphismRestrict`).
For `q = 1` these global sections are a quotient of `H¹(X, M)` when `H²(Y, f_* M) = 0`, by the
five-term exact sequence of the Leray spectral sequence, so then `R¹ f_* M` vanishes as soon as
`H¹(X, M)` does
(`AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_one_of_isAffineHom_morphismRestrict`).
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- If the `q`-th higher direct image along the restriction of `f` over an open `U` vanishes, then
so do the stalks of `R^q f_* M` at the points of `U`. -/
private lemma subsingleton_stalk_higherDirectImage_of_isZero (M : X.Modules) (q : ℕ) {U : Y.Opens}
    (h : IsZero (((f ∣_ U).higherDirectImage q).obj (M.restrict (f ⁻¹ᵁ U).ι))) {y : Y}
    (hy : y ∈ U) : Subsingleton (((f.higherDirectImage q).obj M).presheaf.stalk y) := by
  have h0 : IsZero (((f.higherDirectImage q).obj M).restrict U.ι) :=
    h.of_iso ((f.higherDirectImageRestrictIso U q).app M)
  have := (Scheme.Modules.isZero_iff_forall_subsingleton_stalk _).1 h0 ⟨y, hy⟩
  exact (Scheme.Modules.restrictStalkAddEquiv U.ι ((f.higherDirectImage q).obj M)
    ⟨y, hy⟩).symm.injective.subsingleton

/-- The higher direct images of a sheaf of modules along `f` are supported in the closure of the
image of `f`. -/
theorem setOf_nontrivial_stalk_higherDirectImage_subset (M : X.Modules) (q : ℕ) :
    {y : Y | Nontrivial (((f.higherDirectImage q).obj M).presheaf.stalk y)} ⊆
      closure (Set.range f) := by
  intro y hy
  by_contra hyf
  let U : Y.Opens := ⟨(closure (Set.range f))ᶜ, isClosed_closure.isOpen_compl⟩
  have : IsEmpty (f ⁻¹ᵁ U) := ⟨fun x ↦ x.property (subset_closure ⟨x.val, rfl⟩)⟩
  exact (not_nontrivial_iff_subsingleton.2 (f.subsingleton_stalk_higherDirectImage_of_isZero M q
    ((f ∣_ U).isZero_higherDirectImage_of_isEmpty _ q) (U := U) hyf)) hy

/-- If `f` is affine over an open `U`, the stalks of the positive higher direct images of a
quasi-coherent module along `f` vanish at the points of `U`. -/
theorem subsingleton_stalk_higherDirectImage_succ (M : X.Modules) [M.IsQuasicoherent] (q : ℕ)
    {U : Y.Opens} [IsAffineHom (f ∣_ U)] {y : Y} (hy : y ∈ U) :
    Subsingleton (((f.higherDirectImage (q + 1)).obj M).presheaf.stalk y) :=
  f.subsingleton_stalk_higherDirectImage_of_isZero M (q + 1)
    ((f ∣_ U).isZero_higherDirectImage_succ_of_isAffineHom _ q) hy

/-- **Higher direct images along a morphism affine away from one fibre.** Let `f` be affine over
an open `U` of `Y` containing every point other than `y`, and `M` quasi-coherent. For `q > 0`, the
higher direct image `R^q f_* M` vanishes as soon as it has no nonzero global section. -/
theorem isZero_higherDirectImage_succ_of_isAffineHom_morphismRestrict (M : X.Modules)
    [M.IsQuasicoherent] (q : ℕ) {U : Y.Opens} {y : Y} (hU : (U : Set Y)ᶜ ⊆ {y})
    [IsAffineHom (f ∣_ U)] [Subsingleton Γ((f.higherDirectImage (q + 1)).obj M, ⊤)] :
    IsZero ((f.higherDirectImage (q + 1)).obj M) := by
  -- `R^q f_* M` vanishes over `U`, so it is supported at `y`.
  have := Scheme.Modules.isQuasicoherent_restrictFunctor (f ⁻¹ᵁ U).ι M
  exact Scheme.Modules.isZero_of_isZero_restrict_of_compl_subset_singleton _ hU
    (((f ∣_ U).isZero_higherDirectImage_succ_of_isAffineHom _ q).of_iso
      ((f.higherDirectImageRestrictIso U (q + 1)).app M))

/-- **`R¹` along a morphism affine away from one fibre vanishes with `H¹`.** Let `f` be affine over
an open `U` of `Y` containing every point other than `y`, and `M` quasi-coherent with
`H²(Y, f_* M) = 0`. If `H¹(X, M) = 0`, then `R¹ f_* M = 0`. -/
theorem isZero_higherDirectImage_one_of_isAffineHom_morphismRestrict (M : X.Modules)
    [M.IsQuasicoherent] {U : Y.Opens} {y : Y} (hU : (U : Set Y)ᶜ ⊆ {y}) [IsAffineHom (f ∣_ U)]
    [Subsingleton (Cohomology ((Scheme.Modules.pushforward f).obj M) 2)]
    [Subsingleton (Cohomology M 1)] :
    IsZero ((f.higherDirectImage 1).obj M) := by
  -- The global sections of `R¹ f_* M` are a quotient of `H¹(X, M)`, by the Leray five-term
  -- exact sequence.
  have : Subsingleton (Cohomology ((f.higherDirectImage 1).obj M) 0) :=
    (f.lerayFiveTermMap_surjective M).subsingleton
  have : Subsingleton Γ((f.higherDirectImage 1).obj M, ⊤) :=
    (cohomologyZeroEquiv _).symm.injective.subsingleton
  exact f.isZero_higherDirectImage_succ_of_isAffineHom_morphismRestrict M 0 hU

end AlgebraicGeometry.Scheme.Hom
