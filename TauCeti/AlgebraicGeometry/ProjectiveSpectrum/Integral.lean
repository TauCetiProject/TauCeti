/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Reducedness and integrality of `Proj`

For an `ℕ`-graded ring `A`, this file shows that `Proj A` is a reduced scheme when `A` is a reduced
ring, and that it is an integral scheme when `A` is an integral domain whose irrelevant ideal is
nonzero, that is, when `A` has a nonzero homogeneous element of positive degree.

## Main results

* `AlgebraicGeometry.Proj.isReduced`: `Proj A` is reduced if `A` is reduced.
* `AlgebraicGeometry.Proj.isIntegral_of_isDomain`: `Proj A` is integral if `A` is a domain with
  nonzero irrelevant ideal.
* `AlgebraicGeometry.Proj.dense_basicOpen_of_isDomain`: if `A` is a domain, the standard open of
  a nonzero element is dense.
* `AlgebraicGeometry.Proj.map_awayToSection_mk_eq_iff`: if `A` is a domain, two fractions agree on a
  nonempty open if and only if their cross products agree.

## References

* Stacks Project, Tag 01M3 (Proj of a graded ring).

## Provenance

Adapted from AINTLIB (`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit
`c3415f32a313e19ace43e05479aeaa0d56ca287a`, file
`projects/ModularCurves/ModularCurves/ForMathlib/ProjIntegral.lean`, declaration
`AlgebraicGeometry.Proj.isIntegral_of_isDomain`. Here reducedness is a separate instance for `Proj`
of any reduced graded ring rather than of a domain, and the positivity hypothesis is phrased as
the nonvanishing of the irrelevant ideal.
-/

public section

open CategoryTheory HomogeneousLocalization

namespace AlgebraicGeometry.Proj

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜]

/-- `Proj A` of a reduced graded ring `A` is a reduced scheme. -/
instance isReduced [_root_.IsReduced A] : IsReduced (Proj 𝒜) :=
  -- each standard chart `Spec A_{(f)}` is reduced
  have (i : _) : IsReduced ((affineOpenCover 𝒜).openCover.X i) :=
    inferInstanceAs (IsReduced (Spec (.of (Away 𝒜 _))))
  .of_openCover _ (affineOpenCover 𝒜).openCover

-- `Proj A` of a graded domain `A` with nonzero irrelevant ideal, that is, with a nonzero
-- homogeneous element of positive degree, is irreducible.
private theorem irreducibleSpace_of_isDomain [IsDomain A]
    (h : HomogeneousIdeal.irrelevant 𝒜 ≠ ⊥) : IrreducibleSpace (Proj 𝒜) :=
  -- the zero ideal is a relevant homogeneous prime lying below every point, hence a generic point
  (irreducibleSpace_def _).mpr <| IsGenericPoint.isIrreducible <| Set.eq_univ_of_forall fun y ↦
    (ProjectiveSpectrum.le_iff_mem_closure 𝒜 ⟨⊥, Ideal.isPrime_bot, mt le_bot_iff.mp h⟩ y).mp
      (bot_le (a := y.asHomogeneousIdeal))

/-- In `Proj A` of a graded domain `A`, the standard open `D₊(f)` of a nonzero element `f` is
dense: it contains the zero ideal, which lies below every point. -/
theorem dense_basicOpen_of_isDomain [IsDomain A] {f : A} (hf : f ≠ 0) :
    Dense (basicOpen 𝒜 f : Set (Proj 𝒜)) := by
  refine fun y ↦ ?_
  have h : HomogeneousIdeal.irrelevant 𝒜 ≠ ⊥ := fun h ↦
    ProjectiveSpectrum.not_irrelevant_le (𝒜 := 𝒜) y (h ▸ bot_le)
  let x : ProjectiveSpectrum 𝒜 := ⟨⊥, Ideal.isPrime_bot, mt le_bot_iff.mp h⟩
  have hx : x ∈ (basicOpen 𝒜 f : Set (Proj 𝒜)) :=
    (mem_basicOpen 𝒜 f x).mpr (by simpa [x, ← HomogeneousIdeal.mem_iff] using hf)
  exact closure_mono (Set.singleton_subset_iff.mpr hx)
    ((ProjectiveSpectrum.le_iff_mem_closure 𝒜 x y).mp (bot_le (a := y.asHomogeneousIdeal)))

/-- `Proj A` of a graded domain `A` with nonzero irrelevant ideal, that is, with a nonzero
homogeneous element of positive degree, is an integral scheme. -/
theorem isIntegral_of_isDomain [IsDomain A] (h : HomogeneousIdeal.irrelevant 𝒜 ≠ ⊥) :
    IsIntegral (Proj 𝒜) :=
  -- an irreducible reduced scheme is integral; reducedness is the instance `Proj.isReduced`
  have := irreducibleSpace_of_isDomain 𝒜 h
  isIntegral_of_irreducibleSpace_of_isReduced _

section Fractions

universe u

variable {A : Type u} {σ : Type*} [CommRing A] [IsDomain A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- **Equality of fractions on a nonempty open.** On a nonempty open contained in `D₊(f)` and in
`D₊(f')`, the functions `g / fⁿ` and `g' / f'ⁿ'` on `Proj` of a graded domain agree if and only if
`fⁿ g' = f'ⁿ' g`. -/
theorem map_awayToSection_mk_eq_iff {f f' : A} {d d' : ℕ} (hf : f ∈ 𝒜 d) (hf' : f' ∈ 𝒜 d')
    (n n' : ℕ) (g g' : A) (hg : g ∈ 𝒜 (n • d)) (hg' : g' ∈ 𝒜 (n' • d')) {V : (Proj 𝒜).Opens}
    [Nonempty V] (hV : V ≤ basicOpen 𝒜 f) (hV' : V ≤ basicOpen 𝒜 f') :
    (Proj 𝒜).presheaf.map (homOfLE hV).op (awayToSection 𝒜 f (Away.mk 𝒜 hf n g hg)) =
        (Proj 𝒜).presheaf.map (homOfLE hV').op (awayToSection 𝒜 f' (Away.mk 𝒜 hf' n' g' hg')) ↔
      f ^ n * g' = f' ^ n' * g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty V›
    have hx := congrArg (fun s : Γ(Proj 𝒜, V) ↦ (s.val x).val) h
    replace hx := (val_awayToSection_mk_apply hf n g hg ⟨x.val, hV x.property⟩).symm.trans
      (hx.trans (val_awayToSection_mk_apply hf' n' g' hg' ⟨x.val, hV' x.property⟩))
    obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp hx)
    exact (mul_left_cancel₀ (fun h0 ↦ c.property (by rw [h0]; exact Ideal.zero_mem _)) hc).symm
  · have := congrArg ((Proj 𝒜).presheaf.map (homOfLE (le_inf hV hV')).op)
      (map_awayToSection_mk_eq_map_awayToSection_mk hf hf' n n' g g' hg hg' h)
    simpa only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] using this

end Fractions

end AlgebraicGeometry.Proj
