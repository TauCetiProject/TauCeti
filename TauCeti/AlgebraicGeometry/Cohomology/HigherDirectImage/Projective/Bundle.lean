/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Chart
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame

/-!
# Vanishing of higher direct images along a projective bundle

Let `E` be a quasi-coherent module on an arbitrary scheme `S` and `π : P(E) ⟶ S` its projective
bundle, in the convention where `P(E)` parametrizes line bundle quotients of `E`. This file proves
that `R^q π_*` kills every quasi-coherent sheaf if `E` is locally spanned by at most `q` sections.
For a vector bundle `E` of rank `r ≥ 1` this says that `π` has cohomological dimension at most
`r - 1` on quasi-coherent sheaves. The rank of `E` may vary on `S` and may be zero, and no
Noetherian or separatedness hypothesis is imposed on `S`. The same bounds hold for the composite of
`π` with any affine morphism `X ⟶ P(E)`, for instance for a closed subscheme of `P(E)`.

For a vector bundle `E` and the twisting sheaves `𝒪(n)`, this file proves that `R^q π_* 𝒪(n) = 0`
for `q > 0`, unless `E` has rank `q + 1` at some point and `n ≤ -(q + 1)`. It also proves that
`π_* 𝒪(n) = 0` for `n < 0` if `E` has rank one nowhere.

The statements are local on `S`. Over an affine open `U`, the isomorphism `projectionChartIso`
identifies the preimage of `U` in `P(E)` with `Proj (Sym Γ(E, U))`, which is covered by as many
affine opens as there are sections in a spanning family of `Γ(E, U)`. If `Γ(E, U)` is free, this is
projective space over `Γ(S, U)`, on which the cohomology of `𝒪(n)` is known.

## Main results

* `Scheme.Hom.isZero_restrict_higherDirectImage_of_card_le_of_isAffineHom_to_projectiveBundle`:
  if `E` is spanned by at most `q` sections over an affine open `U`, then `R^q (f ≫ π)_* F` vanishes
  on `U` for every affine `f : X ⟶ P(E)` and quasi-coherent sheaf `F` on `X`.
* `Scheme.Hom.isZero_higherDirectImage_of_card_le_of_isAffineHom_to_projectiveBundle`:
  if `E` is spanned by at most `q` sections over each member of an affine open cover of `S`, then
  `R^q (f ≫ π)_* F = 0` for every affine `f : X ⟶ P(E)` and quasi-coherent sheaf `F` on `X`.
* `Scheme.Hom.isZero_higherDirectImage_of_rank_le_of_isAffineHom_to_projectiveBundle`:
  the case of a vector bundle of rank at most `q`.
* `projectiveBundle.isZero_restrict_higherDirectImage_projection_of_card_le` and
  `projectiveBundle.isZero_higherDirectImage_projection_of_rank_le`, in the namespace
  `TauCeti.AlgebraicGeometry.ProjectiveBundles`: the first statement, and the case of a vector
  bundle, for `π` itself.
* `projectiveBundle.isZero_higherDirectImage_twistingSheaf`: `R^q π_* 𝒪(n) = 0` for `q > 0`,
  provided `-rank E < n` wherever `E` has rank `q + 1`.
* `projectiveBundle.isZero_pushforward_twistingSheaf_of_neg`: `π_* 𝒪(n) = 0` for `n < 0` if `E` has
  rank one nowhere.
* `projectiveBundle.isZero_higherDirectImage_twistingSheaf_of_neg_rank_lt_of_neg`:
  `R^q π_* 𝒪(n) = 0` for all `q` if `n < 0` and `-rank E < n` wherever `E` has nonzero rank.

## References

* [The Stacks Project, Lemma 30.8.4](https://stacks.math.columbia.edu/tag/01XX)
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Recollection 4.5(b), for a vector bundle on a Noetherian scheme and `π` itself, and 4.5(e), for
  the twisting sheaves.
* A. Grothendieck, *EGA III₁*, Proposition 2.1.15, for the twisting sheaves when `E` has constant
  rank.
* D. Quillen, *Higher algebraic K-theory: I*, §8, for the projective bundle of a vector bundle.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules ProjectiveBundles
  ProjectiveBundles.projectiveBundle

variable {S X : Scheme.{u}}

/-- **The cohomological dimension of a projective bundle over an affine open.** Let `E` be a
quasi-coherent module on `S` which is spanned by at most `q` sections over an affine open `U` of
`S`, and `f : X ⟶ P(E)` an affine morphism. Then the `q`-th higher direct images of quasi-coherent
sheaves under the composite `X ⟶ P(E) ⟶ S` vanish on `U`. -/
theorem isZero_restrict_higherDirectImage_of_card_le_of_isAffineHom_to_projectiveBundle
    {E : S.Modules} [E.IsQuasicoherent] (f : X ⟶ projectiveBundle S E) [IsAffineHom f]
    {U : S.Opens} (hU : IsAffineOpen U) {κ : Type*} [Fintype κ] (v : κ → Γ(E, U))
    (hv : Submodule.span Γ(S, U) (Set.range v) = ⊤)
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ} (hq : Fintype.card κ ≤ q) :
    IsZero ((((f ≫ projection S E).higherDirectImage q).obj F).restrict U.ι) := by
  refine ((f ≫ projection S E).higherDirectImageRestrictIso U q |>.app F).isZero_iff.mpr ?_
  have : IsAffine U.toScheme := hU
  -- `Γ(E, U)` is the value of the sections functor by definition
  let w : κ → (sectionsFunctor U).obj E := v
  have hw : Submodule.span Γ(S, U) (Set.range w) = ⊤ := hv
  have : IsAffineHom (f ∣_ projection S E ⁻¹ᵁ U) := IsZariskiLocalAtTarget.restrict ‹_› _
  have := isQuasicoherent_restrictFunctor (f ⁻¹ᵁ projection S E ⁻¹ᵁ U).ι F
  -- the preimage of `U` in `X` is affine over `Proj (Sym Γ(E, U))`
  exact (f ∣_ projection S E ⁻¹ᵁ U ≫ (projectionChartIso hU).hom)
    |>.isZero_higherDirectImage_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
      ((f ≫ projection S E) ∣_ U) w hw (F.restrict (f ⁻¹ᵁ projection S E ⁻¹ᵁ U).ι) q hq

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
    IsZero (((f ≫ projection S E).higherDirectImage q).obj F) :=
  (Scheme.Modules.isZero_iff_of_iSup_eq_top U hcover _).2 fun i ↦
    f.isZero_restrict_higherDirectImage_of_card_le_of_isAffineHom_to_projectiveBundle (hU i) (v i)
      (hv i) F (hq i)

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

/-- **The cohomological dimension of a projective bundle over an affine open.** If the
quasi-coherent module `E` is spanned by at most `q` sections over an affine open `U` of `S`, then
`R^q π_* F` vanishes on `U` for every quasi-coherent sheaf `F` on `P(E)`. -/
theorem isZero_restrict_higherDirectImage_projection_of_card_le {E : S.Modules} [E.IsQuasicoherent]
    {U : S.Opens} (hU : IsAffineOpen U) {κ : Type*} [Fintype κ] (v : κ → Γ(E, U))
    (hv : Submodule.span Γ(S, U) (Set.range v) = ⊤)
    (F : (projectiveBundle S E).Modules) [F.IsQuasicoherent] {q : ℕ} (hq : Fintype.card κ ≤ q) :
    IsZero ((((projection S E).higherDirectImage q).obj F).restrict U.ι) := by
  simpa only [Category.id_comp] using (𝟙 _ : _ ⟶ projectiveBundle S E)
    |>.isZero_restrict_higherDirectImage_of_card_le_of_isAffineHom_to_projectiveBundle hU v hv F hq

/-- **The cohomological dimension of the projective bundle of a vector bundle.** If `E` has rank at
most `q` at every point of `S`, then `R^q π_* F = 0` for every quasi-coherent sheaf `F` on
`P(E)`. -/
theorem isZero_higherDirectImage_projection_of_rank_le (E : FiniteLocallyFreeSheaf S)
    (F : (projectiveBundle S E.obj).Modules) [F.IsQuasicoherent] {q : ℕ} (hq : ∀ x, E.rank x ≤ q) :
    IsZero (((projection S E.obj).higherDirectImage q).obj F) := by
  simpa only [Category.id_comp] using
    (𝟙 _ : _ ⟶ projectiveBundle S E.obj)
      |>.isZero_higherDirectImage_of_rank_le_of_isAffineHom_to_projectiveBundle F hq

section TwistingSheaf

open Scheme.Modules _root_.AlgebraicGeometry.Scheme.Modules

variable (E : FiniteLocallyFreeSheaf S)

/-- If `H^q(Proj (Sym M), 𝒪(n)) = 0` for all free modules `M` over a ring whose rank is a value of
the rank of `E`, then `R^q π_* 𝒪(n) = 0`. -/
private theorem isZero_higherDirectImage_twistingSheaf_of_frames {q : ℕ} {n : ℤ}
    (h : ∀ (x : S) {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M],
      Module.Basis (Fin (E.rank x)) R M → Subsingleton
        (Cohomology (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) n) q)) :
    IsZero (((projection S E.obj).higherDirectImage q).obj (twistingSheaf S E.obj n).obj) := by
  obtain ⟨U, hU, hcover, hb⟩ := E.exists_isAffineOpen_iSup_eq_top_basis_sections
  let F := (twistingSheaf S E.obj n).obj
  refine ((projection S E.obj).isZero_higherDirectImage_iff_of_iSup_eq_top U hcover F q).mpr
    fun x ↦ ?_
  have : IsAffine (U x).toScheme := hU x
  -- `Γ(E, U x)` is the value of the sections functor by definition
  let b : Module.Basis (Fin (E.rank x)) Γ(S, U x) ((sectionsFunctor (U x)).obj E.obj) := (hb x).some
  -- the cohomology of `𝒪(n)` on the preimage of `U x` is computed on the chart over `U x`
  have : Subsingleton (cohomologyOn F q (projection S E.obj ⁻¹ᵁ U x)) := by
    rw [← opensRange_projectionChart (E := E.obj) (hU x)]
    exact (cohomologyOnOpensRangeIso (projectionChart (hU x)) F q).addCommGroupIsoToAddEquiv
      |>.toEquiv.subsingleton_congr.mpr
        ((subsingleton_cohomology_congr ((restrictFunctorIsoPullback _).app F ≪≫
          pullbackProjectionChartTwistingSheafIso (hU x) n) q).mpr (h x b))
  have : Subsingleton (Cohomology (F.restrict (projection S E.obj ⁻¹ᵁ U x).ι) q) :=
    (cohomologyOnOpensRangeIso (projection S E.obj ⁻¹ᵁ U x).ι F q).addCommGroupIsoToAddEquiv
      |>.toEquiv.subsingleton_congr.mp (by rwa [Scheme.Opens.opensRange_ι])
  exact (projection S E.obj ∣_ U x).isZero_higherDirectImage_of_subsingleton_cohomology _ q

/-- **Vanishing of the higher direct images of the twists of a projective bundle.** For `q > 0`, the
sheaf `R^q π_* 𝒪(n)` vanishes, provided `-rank E < n` wherever `E` has rank `q + 1`. In particular
it vanishes for all `n` if `E` has rank `q + 1` nowhere. -/
theorem isZero_higherDirectImage_twistingSheaf {q : ℕ} (hq : q ≠ 0) {n : ℤ}
    (h : ∀ x, E.rank x = q + 1 → -(E.rank x : ℤ) < n) :
    IsZero (((projection S E.obj).higherDirectImage q).obj (twistingSheaf S E.obj n).obj) := by
  refine isZero_higherDirectImage_twistingSheaf_of_frames E fun x R M _ _ _ b ↦ ?_
  rcases lt_trichotomy (E.rank x) (q + 1) with hx | hx | hx
  · exact b.subsingleton_cohomology_proj_of_card_le _ _ (by simpa using hx)
  · exact b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by simpa using h x hx)
      (Nat.pos_of_ne_zero hq)
  · exact b.subsingleton_cohomology_twistingSheaf_of_lt_card n (Nat.pos_of_ne_zero hq)
      (by simpa using hx)

/-- The direct image of a negative twist of a projective bundle vanishes if `E` has rank one
nowhere. Where `E` is a line bundle, `π` is an isomorphism and `π_* 𝒪(n)` is invertible. -/
theorem isZero_pushforward_twistingSheaf_of_neg (hE : ∀ x, E.rank x ≠ 1) {n : ℤ} (hn : n < 0) :
    IsZero ((Scheme.Modules.pushforward (projection S E.obj)).obj
      (twistingSheaf S E.obj n).obj) := by
  refine (((projection S E.obj).higherDirectImageZeroIso).app _).isZero_iff.mp
    (isZero_higherDirectImage_twistingSheaf_of_frames E fun x R M _ _ _ b ↦ ?_)
  rcases Nat.lt_or_ge 1 (E.rank x) with hx | hx
  · have : Nontrivial (Fin (E.rank x)) := Fin.nontrivial_iff_two_le.mpr hx
    exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hn b
  · have := hE x
    exact b.subsingleton_cohomology_proj_of_card_le _ _ (by rw [Fintype.card_fin]; omega)

/-- **The acyclic twists of a projective bundle.** If `n < 0`, and `-rank E < n` at every point
where the rank of `E` is not zero, then `R^q π_* 𝒪(n) = 0` in every degree `q`. No lower bound on
`n` is needed at a point where `E` has rank zero, since the fiber of `P(E)` over it is empty. -/
theorem isZero_higherDirectImage_twistingSheaf_of_neg_rank_lt_of_neg (q : ℕ) {n : ℤ}
    (h : ∀ x, E.rank x ≠ 0 → -(E.rank x : ℤ) < n) (hn : n < 0) :
    IsZero (((projection S E.obj).higherDirectImage q).obj (twistingSheaf S E.obj n).obj) := by
  cases q with
  | zero =>
    exact (((projection S E.obj).higherDirectImageZeroIso).app _).isZero_iff.mpr
      (isZero_pushforward_twistingSheaf_of_neg E
        (fun x hx ↦ by have := h x (by omega); omega) hn)
  | succ q =>
    exact isZero_higherDirectImage_twistingSheaf E q.succ_ne_zero fun x hx ↦ h x (by omega)

end TwistingSheaf

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
