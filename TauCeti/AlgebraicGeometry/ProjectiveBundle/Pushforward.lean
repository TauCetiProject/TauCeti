/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame

/-!
# Direct images of the nonnegative twists of a projective bundle

Let `E` be a quasi-coherent module on a scheme `S` and `π : P(E) = Proj_S (Sym E) ⟶ S` its
projective bundle, in the quotient convention. For `d ≥ 0` there is a canonical morphism

`Symᵈ E ⟶ π_* 𝒪(d)`,

which over an affine open `U` of `S` sends an element `x` of degree `d` of `Sym Γ(E, U)` to the
section of `𝒪(d)` that is the fraction `x / 1` on the chart `Proj (Sym Γ(E, U))`. This file shows
that it is an isomorphism when `E` is a vector bundle, unless `d = 0` and the rank of `E` is zero
somewhere.

The rank of `E` may vary, and rank one is allowed: there `π` is an isomorphism and `𝒪(d)` is the
pullback of `E^{⊗ d}`. Where the rank is zero, `P(E)` is empty, so `π_* 𝒪(d) = 0`. This is `Symᵈ E`
for `d > 0`, but not for `d = 0`, as `Sym⁰ E = 𝒪_S`.

## Main definitions

In the namespace `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle`:

* `symmetricPowerToTwistingSheaf S E h`: the canonical morphism `Symᵈ E ⟶ π_* 𝒪(n)`, for
  `h : d = n`.
* `symmetricPowerIsoPushforwardTwistingSheaf E h hE`: for a vector bundle `E`, the resulting
  isomorphism `Symᵈ E ≅ π_* 𝒪(n)`, when `d ≠ 0` or the rank of `E` is nowhere zero.

## Main results

* `isIso_symmetricPowerToTwistingSheaf_iff`: for a vector bundle `E`, the canonical morphism
  `Symᵈ E ⟶ π_* 𝒪(d)` is an isomorphism exactly when `d ≠ 0` or the rank of `E` is nowhere zero.
* `epi_symmetricPowerToTwistingSheaf`: for a vector bundle `E` of any rank, the canonical morphism
  `Symᵈ E ⟶ π_* 𝒪(d)` is an epimorphism.
* `bijective_symmetricPowerToTwistingSheaf_app_iff_of_basis`: for a quasi-coherent module `E`, it is
  bijective on sections over every affine open `U` for which `Γ(E, U)` has a nonempty basis, finite
  or not. For an empty basis, it is bijective exactly when `d ≠ 0` or `U` is empty.
* `bijective_symmetricPowerToTwistingSheaf_app_iff`: for a quasi-coherent module `E`, it is
  bijective on sections over an affine open `U` exactly when the map `r ↦ r / 1` from the forms of
  degree `d` of `Sym Γ(E, U)` to the global sections of `𝒪(d)` on `Proj (Sym Γ(E, U))` is bijective.
* `symmetricPowerOneIso_inv_app_comp_symmetricPowerToTwistingSheaf`: for `d = 1`, it is adjoint to
  the tautological quotient `π^* E ⟶ 𝒪(1)`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique III*, Proposition 2.1.15.
* [The Stacks Project, Lemma 30.8.4](https://stacks.math.columbia.edu/tag/01XX)
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry

universe u

variable (S : Scheme.{u}) (E : S.Modules) [E.IsQuasicoherent] {d : ℕ} {n : ℤ}

/-- **The canonical morphism `Symᵈ E ⟶ π_* 𝒪(n)`**, for `d = n`, of the projective bundle
`π : P(E) ⟶ S`. Over an affine open `U`, it sends an element `x` of degree `d` of `Sym Γ(E, U)` to
the section of `𝒪(n)` that is `x / 1` on the chart over `U`
(`π_app_symmetricPowerToTwistingSheaf_app`). -/
def symmetricPowerToTwistingSheaf (h : (d : ℤ) = n) :
    Functor.obj (D := S.Modules) (SheafOfModules.symmetricPower S.sheaf d) E ⟶
      (Scheme.Modules.pushforward (projection S E)).obj (twistingSheaf S E n).obj :=
  eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨E, inferInstance⟩ d).symm ≫
    (symAlg S E).relativeProjToTwistingSheaf h

/-- The canonical morphism `Symᵈ E ⟶ π_* 𝒪(n)` is the graded map of the relative `Proj` of `Sym E`,
after identifying `Symᵈ E` with the homogeneous component of `Sym E` of degree `d`. -/
theorem symmetricPowerToTwistingSheaf_def (h : (d : ℤ) = n) :
    symmetricPowerToTwistingSheaf S E h =
      eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨E, inferInstance⟩ d).symm ≫
        (symAlg S E).relativeProjToTwistingSheaf h :=
  (rfl)

/-- **In degree one, the canonical morphism `E ≅ Sym¹ E ⟶ π_* 𝒪(1)` is adjoint to the tautological
quotient** `π^* E ⟶ 𝒪(1)`. -/
@[reassoc]
theorem symmetricPowerOneIso_inv_app_comp_symmetricPowerToTwistingSheaf :
    (SheafOfModules.symmetricPowerOneIso S.sheaf).inv.app E ≫
        symmetricPowerToTwistingSheaf S E Nat.cast_one =
      (Scheme.Modules.pullbackPushforwardAdjunction (projection S E)).homEquiv _ _
        (universalQuotient S E) := by
  rw [homEquiv_universalQuotient, gradedSymmetricAlgebraXOneIso_inv,
    symmetricPowerToTwistingSheaf_def]
  -- the two composites live in `S.Modules` and in `SheafOfModules S.ringCatSheaf`, so
  -- `rw [Category.assoc]` does not apply
  exact (Category.assoc _ _ _).symm

variable {S E}

section Affine

variable {U : S.Opens} (hU : IsAffineOpen U)

include hU

/-- **The canonical morphism `Symᵈ E ⟶ π_* 𝒪(n)` is `x ↦ x / 1` on the charts**: for an element `x`
of degree `d` of `Sym Γ(E, U)`, over an affine open `U`, the section of `Symᵈ E` given by `x` is
sent to the section of `𝒪(n)` that is `x / 1` on the chart `Proj (⨁ m, Γ(Symᵐ E, U))`, where
`⨁ m, Γ(Symᵐ E, U)` is identified with `Sym Γ(E, U)`. -/
-- Not a simp lemma: `Scheme.Modules.pushforward_obj_obj` already rewrites its left-hand side.
theorem π_app_symmetricPowerToTwistingSheaf_app (h : (d : ℤ) = n)
    (x : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj E) d) :
    (((symAlg S E).relativeProjTwistingSheafGlueData n).π ⟨U, hU⟩).app (projection S E ⁻¹ᵁ U)
        ((symmetricPowerToTwistingSheaf S E h).app U
          ((Scheme.Modules.symmetricPowerSectionsIso E hU d).hom x)) =
      Proj.toTwistingSheaf ((symAlg S E).gradedSectionsGrading U) h
        (colimit.ι (symAlg S E).relativeProjGluingData.functor ⟨U, hU⟩ ⁻¹ᵁ (projection S E ⁻¹ᵁ U))
        ⟨gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ hU x,
          (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff ⟨E, inferInstance⟩ hU d _).mpr
            x.property⟩ := by
  rw [symmetricPowerToTwistingSheaf_def]
  -- sections of a composite are computed by definition, so the graded map is applied to the
  -- section of `(Sym E)_d` that the `eqToHom` gives
  refine (CommMon.π_app_relativeProjToTwistingSheaf_app (symAlg S E) h ⟨U, hU⟩ _).trans ?_
  exact congrArg _ (Subtype.ext
    (gradedSymmetricAlgebraSectionsEquiv_homogeneous ⟨E, inferInstance⟩ hU d x).symm)

/-- **The canonical morphism `Symᵈ E ⟶ π_* 𝒪(n)` over an affine open `U`**, for any quasi-coherent
module `E`, is bijective on sections exactly when the map `r ↦ r / 1` from the forms of degree `d`
of `Sym Γ(E, U)` to the global sections of `𝒪(n)` on `Proj (Sym Γ(E, U))` is bijective. -/
theorem bijective_symmetricPowerToTwistingSheaf_app_iff (h : (d : ℤ) = n) :
    Function.Bijective ((symmetricPowerToTwistingSheaf S E h).app U) ↔
      Function.Bijective (Proj.toTwistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
          ((Scheme.Modules.sectionsFunctor U).obj E)) h ⊤) := by
  let F : QuasicoherentSheaf S := ⟨E, inferInstance⟩
  have he : Function.Bijective (Scheme.Modules.Hom.app
      (eqToIso (C := S.Modules) (gradedSymmetricAlgebra_obj_obj_X F d).symm).hom U) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      (Scheme.Modules.Hom.isIso_iff_isIso_app.mp (Iso.isIso_hom _) U)
  have hinv : Function.Bijective (gradedSymmetricAlgebraSectionsGradedHomInv F hU) :=
    ⟨(gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse F hU).injective,
      gradedSymmetricAlgebraSectionsGradedHomInv_surjective F hU⟩
  refine Iff.trans ?_ (((symAlg S E).bijective_relativeProjToTwistingSheaf_app_iff h
    ⟨U, hU⟩).trans (GradedRingHom.bijective_toTwistingSheaf_iff_of_bijective _
      (irrelevant_le_map_gradedSymmetricAlgebraSectionsGradedHomInv F hU) hinv h ⊤).symm)
  -- the map on sections of a composite is by definition the composite of the maps on sections
  exact Function.Bijective.of_comp_iff _ he

/-- **`Symᵈ E ⟶ π_* 𝒪(n)` over an affine open with a frame.** If the sections of the quasi-coherent
module `E` over an affine open `U` have a basis indexed by `κ`, then the canonical morphism is
bijective on sections over `U`, except when `d = 0`, `κ` is empty and `U` is nonempty. In that case
`Sym⁰ E` is `𝒪_S` and the projective bundle is empty over `U`. -/
theorem bijective_symmetricPowerToTwistingSheaf_app_iff_of_basis {κ : Type*}
    (b : Module.Basis κ Γ(S, U) Γ(E, U)) (h : (d : ℤ) = n) :
    Function.Bijective ((symmetricPowerToTwistingSheaf S E h).app U) ↔
      (d = 0 → Nonempty κ ∨ Subsingleton Γ(S, U)) :=
  -- `b` is a basis of `(Scheme.Modules.sectionsFunctor U).obj E`, which is `Γ(E, U)` by definition
  (bijective_symmetricPowerToTwistingSheaf_app_iff hU h).trans
    (b.bijective_toTwistingSheaf_top_iff h)

end Affine

/-- **When `Symᵈ E ⟶ π_* 𝒪(d)` is an isomorphism**, for the projective bundle `π : P(E) ⟶ S` of a
vector bundle `E`: the canonical morphism `Symᵈ E ⟶ π_* 𝒪(n)`, for `d = n`, is an isomorphism
exactly when `d ≠ 0` or the rank of `E` is nowhere zero. The rank may vary. -/
@[stacks 01XX "the direct image, for nonnegative twists"]
theorem isIso_symmetricPowerToTwistingSheaf_iff (E : FiniteLocallyFreeSheaf S)
    (h : (d : ℤ) = n) :
    IsIso (symmetricPowerToTwistingSheaf S E.obj h) ↔ (d = 0 → ∀ x, E.rank x ≠ 0) := by
  -- choose a frame of `E` over an affine neighbourhood `U x` of every point `x`
  choose ι _ hι V hxV t ht using fun x ↦ E.exists_bijective_linearCombination x
  choose U hU hxU hUV using fun x ↦ exists_isAffineOpen_mem_and_subset (hxV x)
  have key (x : S) := bijective_symmetricPowerToTwistingSheaf_app_iff_of_basis (hU x)
    (.ofEquivFun (LinearEquiv.ofBijective _ (ht x (U x) (homOfLE (hUV x)))).symm) h
  have hne (x : S) : Nonempty (ι x) ↔ E.rank x ≠ 0 := by
    rw [← hι x, ← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]
  refine ⟨fun _ hd x ↦ ?_, fun hE ↦ ?_⟩
  · have : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    have hx := (key x).mp (ConcreteCategory.bijective_of_isIso _) hd
    exact (hne x).mp (hx.resolve_right (not_subsingleton _))
  · have : (twistingSheaf S E.obj n).obj.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj _
    exact Scheme.Modules.Hom.isIso_of_bijective_app _ hU
      (top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩)
      fun x ↦ (key x).mpr fun hd ↦ .inl ((hne x).mpr (hE hd x))

/-- The canonical morphism `Symᵈ E ⟶ π_* 𝒪(n)`, for `d = n`, of a vector bundle `E` is an
epimorphism, also for `d = 0` and `E` of rank zero at some points: over a neighbourhood of such a
point the projective bundle is empty. -/
theorem epi_symmetricPowerToTwistingSheaf (E : FiniteLocallyFreeSheaf S) (h : (d : ℤ) = n) :
    Epi (symmetricPowerToTwistingSheaf S E.obj h) := by
  have : (twistingSheaf S E.obj n).obj.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj _
  obtain ⟨U, hU, hcover, hb⟩ := E.exists_isAffineOpen_iSup_eq_top_basis_sections
  refine Scheme.Modules.Hom.epi_of_forall_surjective_app _ hU hcover fun x ↦ ?_
  let W := projection S E.obj ⁻¹ᵁ U x
  by_cases hx : E.rank x = 0
  · -- `Γ(E, U x)` is the value of the sections functor by definition
    have : Subsingleton ((Scheme.Modules.sectionsFunctor (U x)).obj E.obj) :=
      ((hb x).some.reindex (finCongr hx)).equivFun.toEquiv.subsingleton
    have : IsEmpty W.toScheme := Function.isEmpty (projectionChartIso (hU x)).hom
    have := Scheme.Modules.subsingleton_sections_of_isEmpty (twistingSheaf S E.obj n).obj W
    -- the sections of a direct image over `U x` are the sections over `W` by definition
    exact fun y ↦ ⟨0, Subsingleton.elim (α := Γ((twistingSheaf S E.obj n).obj, W)) _ _⟩
  · have : NeZero (E.rank x) := ⟨hx⟩
    exact ((bijective_symmetricPowerToTwistingSheaf_app_iff_of_basis (hU x) (hb x).some h).2
      fun _ ↦ .inl ⟨0⟩).2

/-- **The isomorphism `Symᵈ E ≅ π_* 𝒪(n)`**, for `d = n`, on the projective bundle `π : P(E) ⟶ S` of
a vector bundle `E`, given by the canonical morphism `symmetricPowerToTwistingSheaf`. The source is
the symmetric power of `E` as a vector bundle. For `d = 0` the rank of `E` must be nowhere zero. -/
def symmetricPowerIsoPushforwardTwistingSheaf (E : FiniteLocallyFreeSheaf S) (h : (d : ℤ) = n)
    (hE : d = 0 → ∀ x, E.rank x ≠ 0) :
    ((FiniteLocallyFreeSheaf.symmetricPower S d).obj E).obj ≅
      (Scheme.Modules.pushforward (projection S E.obj)).obj (twistingSheaf S E.obj n).obj :=
  haveI := (isIso_symmetricPowerToTwistingSheaf_iff E h).mpr hE
  eqToIso (FiniteLocallyFreeSheaf.symmetricPower_obj_obj d E) ≪≫
    asIso (symmetricPowerToTwistingSheaf S E.obj h)

/-- The isomorphism `Symᵈ E ≅ π_* 𝒪(n)` is the canonical morphism, after identifying the module
underlying the vector bundle `Symᵈ E` with the symmetric power of the module underlying `E`. -/
@[simp]
theorem symmetricPowerIsoPushforwardTwistingSheaf_hom (E : FiniteLocallyFreeSheaf S)
    (h : (d : ℤ) = n) (hE : d = 0 → ∀ x, E.rank x ≠ 0) :
    (symmetricPowerIsoPushforwardTwistingSheaf E h hE).hom =
      eqToHom (FiniteLocallyFreeSheaf.symmetricPower_obj_obj d E) ≫
        symmetricPowerToTwistingSheaf S E.obj h :=
  (rfl)

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
