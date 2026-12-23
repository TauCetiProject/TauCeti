/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame

/-!
# The cohomological dimension of a projective bundle

Let `E` be a quasi-coherent module on an arbitrary scheme `S` and `π : P(E) ⟶ S` its projective
bundle, in the convention where `P(E)` parametrizes line bundle quotients of `E`. This file proves
that `R^q π_*` kills every quasi-coherent sheaf if `E` is locally spanned by at most `q` sections.
For a vector bundle `E` of rank `r ≥ 1` this says that `π` has cohomological dimension at most
`r - 1` on quasi-coherent sheaves. The rank of `E` may vary on `S` and may be zero, and no
Noetherian or separatedness hypothesis is imposed on `S`. The same bounds hold for the composite of
`π` with any affine morphism `X ⟶ P(E)`, for instance for a closed subscheme of `P(E)`.

The statements are local on `S`. Over an affine open `U`, the isomorphism `projectionChartIso`
identifies the preimage of `U` in `P(E)` with `Proj (Sym Γ(E, U))`, which is covered by as many
affine opens as there are sections in a spanning family of `Γ(E, U)`.

## Main results

* `Scheme.Hom.isZero_higherDirectImage_of_card_le_of_isAffineHom_to_projectiveBundle`:
  if `E` is spanned by at most `q` sections over each member of an affine open cover of `S`, then
  `R^q (f ≫ π)_* F = 0` for every affine `f : X ⟶ P(E)` and quasi-coherent sheaf `F` on `X`.
* `Scheme.Hom.isZero_higherDirectImage_of_rank_le_of_isAffineHom_to_projectiveBundle`:
  the case of a vector bundle of rank at most `q`.
* `projectiveBundle.isZero_higherDirectImage_projection_of_rank_le`, in the namespace
  `TauCeti.AlgebraicGeometry.ProjectiveBundles`: the case of a vector bundle for `π` itself.

## References

* [The Stacks Project, Lemma 30.8.4](https://stacks.math.columbia.edu/tag/01XX)
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Recollection 4.5(b), for a vector bundle on a Noetherian scheme and `π` itself.
* D. Quillen, *Higher algebraic K-theory: I*, §8, for the projective bundle of a vector bundle.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules ProjectiveBundles
  ProjectiveBundles.projectiveBundle

variable {S X : Scheme.{u}}

/-- **The cohomological dimension of a projective bundle, for schemes affine over it.** Let `E` be a
quasi-coherent module on `S` which is spanned by at most `q` sections over each member of an affine
open cover of `S`, and `f : X ⟶ P(E)` an affine morphism, for instance a closed immersion. Then the
composite `X ⟶ P(E) ⟶ S` has vanishing `q`-th higher direct images of quasi-coherent sheaves. -/
theorem isZero_higherDirectImage_of_card_le_of_isAffineHom_to_projectiveBundle
    {E : S.Modules} [E.IsQuasicoherent] (f : X ⟶ projectiveBundle S E) [IsAffineHom f]
    {ι : Type*} {U : ι → S.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcover : iSup U = ⊤)
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (v : ∀ i, κ i → Γ(E, U i))
    (hv : ∀ i, Submodule.span Γ(S, U i) (Set.range (v i)) = ⊤)
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ} (hq : ∀ i, Fintype.card (κ i) ≤ q) :
    IsZero (((f ≫ projection S E).higherDirectImage q).obj F) := by
  refine ((f ≫ projection S E).isZero_higherDirectImage_iff_of_iSup_eq_top U hcover F q).mpr
    fun i ↦ ?_
  have : IsAffine (U i).toScheme := hU i
  -- `Γ(E, U i)` is the value of the sections functor by definition
  let w : κ i → (sectionsFunctor (U i)).obj E := v i
  have hw : Submodule.span Γ(S, U i) (Set.range w) = ⊤ := hv i
  have : IsAffineHom (f ∣_ projection S E ⁻¹ᵁ U i) := IsZariskiLocalAtTarget.restrict ‹_› _
  have := isQuasicoherent_restrictFunctor (f ⁻¹ᵁ projection S E ⁻¹ᵁ U i).ι F
  -- the preimage of `U i` in `X` is affine over `Proj (Sym Γ(E, U i))`
  exact (f ∣_ projection S E ⁻¹ᵁ U i ≫ (projectionChartIso (hU i)).hom)
    |>.isZero_higherDirectImage_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
      ((f ≫ projection S E) ∣_ U i) w hw (F.restrict (f ⁻¹ᵁ projection S E ⁻¹ᵁ U i).ι) q (hq i)

/-- **The cohomological dimension of the projective bundle of a vector bundle, for schemes affine
over it.** If `E` has rank at most `q` at every point of `S` and `f : X ⟶ P(E)` is affine, then the
composite `X ⟶ P(E) ⟶ S` has vanishing `q`-th higher direct images of quasi-coherent sheaves. -/
theorem isZero_higherDirectImage_of_rank_le_of_isAffineHom_to_projectiveBundle
    {E : FiniteLocallyFreeSheaf S} (f : X ⟶ projectiveBundle S E.obj) [IsAffineHom f]
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ} (hq : ∀ x, E.rank x ≤ q) :
    IsZero (((f ≫ projection S E.obj).higherDirectImage q).obj F) := by
  obtain ⟨U, hU, hcover, hb⟩ := E.exists_isAffineOpen_iSup_eq_top_basis_sections
  exact f.isZero_higherDirectImage_of_card_le_of_isAffineHom_to_projectiveBundle hU hcover
    (fun x ↦ (hb x).some) (fun x ↦ (hb x).some.span_eq) F (by simpa using hq)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- **The cohomological dimension of the projective bundle of a vector bundle.** If `E` has rank at
most `q` at every point of `S`, then `R^q π_* F = 0` for every quasi-coherent sheaf `F` on
`P(E)`. -/
theorem isZero_higherDirectImage_projection_of_rank_le (E : FiniteLocallyFreeSheaf S)
    (F : (projectiveBundle S E.obj).Modules) [F.IsQuasicoherent] {q : ℕ} (hq : ∀ x, E.rank x ≤ q) :
    IsZero (((projection S E.obj).higherDirectImage q).obj F) := by
  simpa only [Category.id_comp] using
    (𝟙 _ : _ ⟶ projectiveBundle S E.obj)
      |>.isZero_higherDirectImage_of_rank_le_of_isAffineHom_to_projectiveBundle F hq

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
