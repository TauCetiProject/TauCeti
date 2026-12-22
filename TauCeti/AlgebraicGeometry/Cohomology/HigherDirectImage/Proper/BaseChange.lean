/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Surjective
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Affine
import TauCeti.AlgebraicGeometry.VectorBundle.FreeLocus

/-!
# Cohomology and base change for proper families

Let `f : X ⟶ S` be a proper morphism to a locally Noetherian scheme and `M` a coherent sheaf on `X`
that is flat over `S`. For a point `s` of `S` and a degree `q`, let
`φ^q(s) : R^q f_* M ⊗ κ(s) ⟶ H^q(X_s, M_s)` be the base change map: the map on global sections of
the comparison `higherDirectImageBaseChange` for the inclusion `Spec κ(s) ⟶ S`. The fibre may be
given by any cartesian square over this inclusion.

* If `φ^q(s)` is surjective, then `R^q f_* M` commutes with every base change `T ⟶ S` factoring
  through some open neighbourhood of `s`
  (`exists_isIso_higherDirectImageBaseChange_app_of_surjective`). In particular `φ^q(s)` is an
  isomorphism (`isIso_higherDirectImageBaseChange_fromSpecResidueField_app_of_surjective`), and the
  points where it is surjective form an open set
  (`isOpen_setOf_surjective_higherDirectImageBaseChange_fromSpecResidueField`).
* If `φ^{q+1}(s)` is surjective, then `φ^q(s)` is surjective if and only if `R^{q+1} f_* M` is
  finite locally free near `s`
  (`surjective_higherDirectImageBaseChange_iff_exists_isFiniteLocallyFree_restrict`).
* If `φ^0(s)` is surjective, then `R^0 f_* M` is finite locally free near `s`
  (`exists_isFiniteLocallyFree_restrict_higherDirectImage_zero_of_surjective`).

Over an affine open neighbourhood of `s` these are the statements over a Noetherian ring in
`Cohomology.BaseChange.Surjective`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.11.
* D. Mumford, *Abelian Varieties*, §5.
-/

public section

open CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {s : S}

/-- The inclusion of the residue field of `s` factors through every open neighbourhood of `s`. -/
private lemma top_le_fromSpecResidueField_preimage {V : S.Opens} (hs : s ∈ V) :
    ⊤ ≤ S.fromSpecResidueField s ⁻¹ᵁ V := fun x _ ↦ by
  change S.fromSpecResidueField s x ∈ V
  rwa [Scheme.fromSpecResidueField_apply]

/-- A function on `V` pulls back to a unit on `W` if `W` maps into its basic open. -/
private lemma isUnit_appLE_of_le_preimage_basicOpen {T : Scheme.{u}} (g : T ⟶ S) {V : S.Opens}
    (a : Γ(S, V)) {W : T.Opens} (hWV : W ≤ g ⁻¹ᵁ V) (hW : W ≤ g ⁻¹ᵁ S.basicOpen a) :
    IsUnit (g.appLE V W hWV a) := by
  rw [← g.map_appLE hW (homOfLE (S.basicOpen_le a)).op, CommRingCat.comp_apply]
  exact (RingedSpace.isUnit_res_basicOpen _ a).map (g.appLE (S.basicOpen a) W hW).hom

/-- For an affine open `V` containing `s`, the global functions on `Spec κ(s)` form an algebra over
the residue field of the prime of `Γ(S, V)` corresponding to `s`, compatibly with restriction of
functions along `Spec κ(s) ⟶ S`. -/
private lemma exists_algebra_residueField_primeIdealOf {V : S.Opens} (hV : IsAffineOpen V)
    (hs : s ∈ V) :
    letI := ((S.fromSpecResidueField s).appLE V ⊤
      (top_le_fromSpecResidueField_preimage hs)).hom.toAlgebra
    ∃ _ : Algebra (hV.primeIdealOf ⟨s, hs⟩).asIdeal.ResidueField Γ(Spec (S.residueField s), ⊤),
      IsScalarTower Γ(S, V) (hV.primeIdealOf ⟨s, hs⟩).asIdeal.ResidueField
        Γ(Spec (S.residueField s), ⊤) := by
  let p := hV.primeIdealOf ⟨s, hs⟩
  let g := S.fromSpecResidueField s
  have hle := top_le_fromSpecResidueField_preimage hs
  let φ := g.appLE V ⊤ hle
  have h₀ : p.asIdeal ≤ RingHom.ker φ.hom := fun a ha ↦ by
    have hs' : s ∉ S.basicOpen a := fun h ↦
      (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨s, hs⟩ a).mp h ha
    refine (basicOpen_eq_bot_iff (φ a)).mp ?_
    rw [Scheme.basicOpen_appLE, ← le_bot_iff]
    intro x hx
    refine hs' ?_
    rw [← S.fromSpecResidueField_apply s x]
    exact hx.2
  have h₁ : p.asIdeal.primeCompl ≤ (IsUnit.submonoid _).comap φ.hom := fun a ha ↦
    isUnit_appLE_of_le_preimage_basicOpen g a hle (top_le_fromSpecResidueField_preimage
      ((hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨s, hs⟩ a).mpr ha))
  let := φ.hom.toAlgebra
  let := (Ideal.ResidueField.lift p.asIdeal φ.hom h₀ h₁).toAlgebra
  exact ⟨this, .of_algebraMap_eq fun r ↦ (Ideal.ResidueField.lift_algebraMap _ _ h₀ h₁ r).symm⟩

variable (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S] (M : X.Modules) [M.IsFinitePresentation]
  (hM : ∀ x : X, letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
  {Z : Scheme.{u}} {i : Z ⟶ X} {fs : Z ⟶ Spec (S.residueField s)}
  (H : IsPullback i fs f (S.fromSpecResidueField s))

include hM H

/-- **Cohomology and base change: the comparison is an isomorphism near a point where it is
surjective.** Let `f : X ⟶ S` be a proper morphism to a locally Noetherian scheme and `M` a coherent
sheaf on `X` flat over `S`. If the base change map `R^q f_* M ⊗ κ(s) ⟶ H^q(X_s, M_s)` is surjective,
then `s` has an open neighbourhood `U` such that the base change map of `R^q f_* M` is an
isomorphism for every cartesian square over a morphism `g : T ⟶ S` with image in `U`. -/
theorem exists_isIso_higherDirectImageBaseChange_app_of_surjective (q : ℕ)
    (h : Function.Surjective (((higherDirectImageBaseChange H.w q).app M).app ⊤)) :
    ∃ U : S.Opens, s ∈ U ∧ ∀ {T Y : Scheme.{u}} {g : T ⟶ S} {f' : Y ⟶ T} {g' : Y ⟶ X}
      (H' : IsPullback g' f' f g), g ⁻¹ᵁ U = ⊤ →
        IsIso ((higherDirectImageBaseChange H'.w q).app M) := by
  obtain ⟨V, hV, hs, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  let := f.preimageOverAffineOpen hV
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hV hM
  have hle := top_le_fromSpecResidueField_preimage hs
  have hsurj :=
    (H.surjective_higherDirectImageBaseChange_app_app_iff_surjective_cohomologyBaseChange q M hV
      (isAffineOpen_top _) hle).1 h
  let := ((S.fromSpecResidueField s).appLE V ⊤ hle).hom.toAlgebra
  let := fs.preimageOverAffineOpen (isAffineOpen_top _)
  obtain ⟨_, _⟩ := exists_algebra_residueField_primeIdealOf hV hs
  obtain ⟨a, ha, hbij⟩ := exists_notMem_forall_bijective_cohomologyBaseChange _ hN hfin
    (hV.primeIdealOf ⟨s, hs⟩) (H.isPullback_resLE_preimage hV (isAffineOpen_top _) hle) hsurj
  refine ⟨S.basicOpen a, ?_, fun {T Y g f' g'} H' hg ↦ ?_⟩
  · exact (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨s, hs⟩ a).mpr ha
  refine H'.isIso_higherDirectImageBaseChange_app_of_forall_affineOpens q M (fun _ : Unit ↦ V)
    (fun _ ↦ hV) ?_ fun _ W hW hWV ↦ ?_
  · rw [iSup_const, ← top_le_iff, ← hg]
    exact g.preimage_mono (S.basicOpen_le a)
  let := (g.appLE V W hWV).hom.toAlgebra
  let := f'.preimageOverAffineOpen hW
  exact hbij Γ(T, W) (isUnit_appLE_of_le_preimage_basicOpen g a hWV (le_top.trans hg.ge)) _ _
    (H'.isPullback_resLE_preimage hV hW hWV)

/-- If the base change map `R^q f_* M ⊗ κ(s) ⟶ H^q(X_s, M_s)` is surjective, it is an
isomorphism, for a proper morphism `f : X ⟶ S` to a locally Noetherian scheme and a coherent sheaf
`M` on `X` flat over `S`. -/
theorem isIso_higherDirectImageBaseChange_fromSpecResidueField_app_of_surjective (q : ℕ)
    (h : Function.Surjective (((higherDirectImageBaseChange H.w q).app M).app ⊤)) :
    IsIso ((higherDirectImageBaseChange H.w q).app M) := by
  obtain ⟨U, hs, hU⟩ :=
    f.exists_isIso_higherDirectImageBaseChange_app_of_surjective M hM H q h
  exact hU H (top_unique (top_le_fromSpecResidueField_preimage hs))

omit H in
/-- For a proper morphism `f : X ⟶ S` to a locally Noetherian scheme and a coherent sheaf `M` on `X`
flat over `S`, the points `s` at which the base change map `R^q f_* M ⊗ κ(s) ⟶ H^q(X_s, M_s)` is
surjective form an open subset of `S`. -/
theorem isOpen_setOf_surjective_higherDirectImageBaseChange_fromSpecResidueField (q : ℕ) :
    IsOpen {s : S | Function.Surjective (((higherDirectImageBaseChange
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).w q).app M).app ⊤)} := by
  refine isOpen_iff_forall_mem_open.mpr fun s h ↦ ?_
  obtain ⟨U, hs, hU⟩ := f.exists_isIso_higherDirectImageBaseChange_app_of_surjective M hM
    (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) q h
  refine ⟨U, fun t ht ↦ ?_, U.isOpen, hs⟩
  have := hU (IsPullback.of_hasPullback f (S.fromSpecResidueField t))
    (top_unique (top_le_fromSpecResidueField_preimage ht))
  exact (ConcreteCategory.bijective_of_isIso (((higherDirectImageBaseChange
    (IsPullback.of_hasPullback f (S.fromSpecResidueField t)).w q).app M).app ⊤)).surjective

omit H in
/-- Over an affine open `V` containing `s`, the higher direct image `R^q f_* M` is finite locally
free near `s` exactly when the cohomology of `f ⁻¹ᵁ V` is free at the prime corresponding to `s`. -/
private lemma exists_isFiniteLocallyFree_restrict_higherDirectImage_iff {V : S.Opens}
    (hV : IsAffineOpen V) (hs : s ∈ V) (q : ℕ) :
    letI := f.preimageOverAffineOpen hV
    (∃ U : S.Opens, s ∈ U ∧
      isFiniteLocallyFree U.toScheme (((f.higherDirectImage q).obj M).restrict U.ι)) ↔
      hV.primeIdealOf ⟨s, hs⟩ ∈
        Module.freeLocus Γ(S, V) (Cohomology ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj M) q) := by
  let := f.preimageOverAffineOpen hV
  obtain ⟨_, _, _, -, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hV hM
  let e := (f.higherDirectImageSectionsLinearEquiv M q hV).trans
    (cohomologyOnTopBaseLinearEquiv ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj M) Γ(S, V) q)
  have := hfin q
  have : Module.Finite Γ(S, V) Γ((f.higherDirectImage q).obj M, V) := Module.Finite.equiv e.symm
  have := Module.finitePresentation_of_finite Γ(S, V) Γ((f.higherDirectImage q).obj M, V)
  rw [← Module.freeLocus_congr e, ← ((f.higherDirectImage q).obj
    M).exists_isFiniteLocallyFree_restrict_iff_mem_freeLocus hV, hV.fromSpec_primeIdealOf]

/-- The relation between surjectivity of the base change maps at `s` and local freeness near `s`.
The two parts are the next two theorems. Both are read on an affine open neighbourhood of `s`. -/
private lemma surjective_iff_and_exists_isFiniteLocallyFree_restrict :
    (∀ q, Function.Surjective (((higherDirectImageBaseChange H.w (q + 1)).app M).app ⊤) →
      (Function.Surjective (((higherDirectImageBaseChange H.w q).app M).app ⊤) ↔
        ∃ U : S.Opens, s ∈ U ∧ isFiniteLocallyFree U.toScheme
          (((f.higherDirectImage (q + 1)).obj M).restrict U.ι))) ∧
    (Function.Surjective (((higherDirectImageBaseChange H.w 0).app M).app ⊤) →
      ∃ U : S.Opens, s ∈ U ∧
        isFiniteLocallyFree U.toScheme (((f.higherDirectImage 0).obj M).restrict U.ι)) := by
  obtain ⟨V, hV, hs, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  let := f.preimageOverAffineOpen hV
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hV hM
  have hle := top_le_fromSpecResidueField_preimage hs
  have hsurj (n : ℕ) :=
    H.surjective_higherDirectImageBaseChange_app_app_iff_surjective_cohomologyBaseChange n M hV
      (isAffineOpen_top _) hle
  let := ((S.fromSpecResidueField s).appLE V ⊤ hle).hom.toAlgebra
  let := fs.preimageOverAffineOpen (isAffineOpen_top _)
  obtain ⟨_, _⟩ := exists_algebra_residueField_primeIdealOf hV hs
  have H₀ := H.isPullback_resLE_preimage hV (isAffineOpen_top _) hle
  have hfree := f.exists_isFiniteLocallyFree_restrict_higherDirectImage_iff M hM hV hs
  exact ⟨fun q h ↦ ((hsurj q).trans (surjective_cohomologyBaseChange_iff_mem_freeLocus _ hN hfin
      (hV.primeIdealOf ⟨s, hs⟩) H₀ ((hsurj (q + 1)).1 h))).trans (hfree (q + 1)).symm,
    fun h ↦ (hfree 0).2 (mem_freeLocus_cohomology_zero_of_surjective_cohomologyBaseChange _ hN hfin
      (hV.primeIdealOf ⟨s, hs⟩) H₀ ((hsurj 0).1 h))⟩

/-- **Cohomology and base change: surjectivity in the previous degree.** Let `f : X ⟶ S` be a proper
morphism to a locally Noetherian scheme and `M` a coherent sheaf on `X` flat over `S`. If the base
change map `R^{q+1} f_* M ⊗ κ(s) ⟶ H^{q+1}(X_s, M_s)` is surjective, then
`R^q f_* M ⊗ κ(s) ⟶ H^q(X_s, M_s)` is surjective if and only if `R^{q+1} f_* M` is finite locally
free on some open neighbourhood of `s`. -/
theorem surjective_higherDirectImageBaseChange_iff_exists_isFiniteLocallyFree_restrict (q : ℕ)
    (h : Function.Surjective (((higherDirectImageBaseChange H.w (q + 1)).app M).app ⊤)) :
    Function.Surjective (((higherDirectImageBaseChange H.w q).app M).app ⊤) ↔
      ∃ U : S.Opens, s ∈ U ∧
        isFiniteLocallyFree U.toScheme (((f.higherDirectImage (q + 1)).obj M).restrict U.ι) :=
  (f.surjective_iff_and_exists_isFiniteLocallyFree_restrict M hM H).1 q h

/-- **Cohomology and base change in degree zero.** Let `f : X ⟶ S` be a proper morphism to a locally
Noetherian scheme and `M` a coherent sheaf on `X` flat over `S`. If the base change map
`R^0 f_* M ⊗ κ(s) ⟶ H^0(X_s, M_s)` is surjective, then `R^0 f_* M` is finite locally free on some
open neighbourhood of `s`. -/
theorem exists_isFiniteLocallyFree_restrict_higherDirectImage_zero_of_surjective
    (h : Function.Surjective (((higherDirectImageBaseChange H.w 0).app M).app ⊤)) :
    ∃ U : S.Opens, s ∈ U ∧
      isFiniteLocallyFree U.toScheme (((f.higherDirectImage 0).obj M).restrict U.ι) :=
  (f.surjective_iff_and_exists_isFiniteLocallyFree_restrict M hM H).2 h

end AlgebraicGeometry.Scheme.Hom
